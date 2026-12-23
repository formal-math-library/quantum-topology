/-
The dilaton equation for the sums over graphs.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.NewPoint
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Shift
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.SplitSums

/-!
# The dilaton equation along the edges

Suppose that one more point of a vertex, carrying a fixed vector `u` and one class `ψ`, pushes
forward to `2g - 2 + n` times the vertex.  Then the same holds for the sum over graphs with any
number of edges: cut at an edge, the point lies on one of the sides, and the numbers of the sides
add up to the number of the curve.

Route: induction on the number of edges through the recursion of `graphCoeff`.

## Main definitions

* `StableMappingClass.Recon.ForgetGlueFacts M`: forgetting the new point commutes with gluing.
* `StableMappingClass.Recon.dilatonCoeff`: a sum over graphs with `u` and `ψ` at one more point.
* `StableMappingClass.Recon.SatisfiesDilaton`: its push-forward is `2g - 2 + n` times the sum.

## Main results

* `GluingCalculus.satisfiesDilaton`: the equation for every number of edges, from the vertices.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- Push-forward through a map which is composed with one that keeps the integrals. -/
theorem IsPushforward.descend {X X' Y Z : Type 1} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Z] {f : C(X, Y)} {F : C(Y, Z)} {h : C(X', X)}
    {f' : C(X', Z)} (hf : (F.comp f).comp h = f')
    {I : ComplexCohomology X →ₗ[ℂ] ℂ} {I' : ComplexCohomology X' →ₗ[ℂ] ℂ}
    {J : ComplexCohomology Y →ₗ[ℂ] ℂ} {K : ComplexCohomology Z →ₗ[ℂ] ℂ}
    (hI : ∀ x, I' (ComplexCohomology.pullback h x) = I x)
    {y : ComplexCohomology X} {w : ComplexCohomology Y} {z : ComplexCohomology Z}
    (hw : IsPushforward f I J y w) (hz : IsPushforward f' I' K (ComplexCohomology.pullback h y) z) :
    IsPushforward F J K w z := fun γ => by
  subst hf
  rw [hz, hw, ← hI, map_mul (ComplexCohomology.pullback h)]
  simp only [ComplexCohomology.pullback, singularCohomologyRingMap_map]

variable (M : ModuliIntersectionData.{1})

/-- **Forgetting the new point commutes with gluing**: as maps where the side of the point stays
stable, and as push-forward of a product along forgetting in one factor. -/
structure ForgetGlueFacts : Prop extends RelabelFacts M where
  /-- Separating gluing. -/
  glueSep : ∀ g n g₁ n₁ g₂ n₂ (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (hs : 2 < 2 * g + n)
    (hs₂ : 2 < 2 * g₂ + (n₂ + 1)), 2 < 2 * g₁ + (n₁ + 1) →
    (M.forget hs).comp (glueSepRight M h h') =
      (M.glueSep h h').hom.comp ((ContinuousMap.id _).prodMap (M.forget hs₂))
  /-- Non-separating gluing. -/
  glueNonsep : ∀ g g' n (h : g' + 1 = g) (hs : 2 < 2 * g + n) (hs' : 2 < 2 * g' + (n + 2)),
    (M.forget hs).comp (glueNonsepNew M (n := n) h) =
      (M.glueNonsep (n := n) h).hom.comp (M.forget hs')
  /-- A cross product. -/
  pairClass : ∀ g₁ n₁ g₂ n₂, 2 < 2 * g₁ + n₁ → ∀ (h₂ : 2 < 2 * g₂ + n₂)
    (a : ComplexCohomology (M.space g₁ n₁)) (b : ComplexCohomology (M.space g₂ (n₂ + 1)))
    (b' : ComplexCohomology (M.space g₂ n₂)),
    IsPushforward (M.forget h₂) (M.integral g₂ (n₂ + 1)) (M.integral g₂ n₂) b b' →
    IsPushforward ((ContinuousMap.id _).prodMap (M.forget h₂)) (pairIntegral M g₁ n₁ g₂ (n₂ + 1))
      (pairIntegral M g₁ n₁ g₂ n₂) (pairClass a b) (pairClass a b')

variable {r : ℕ} (E : ℕ × Fin r → ℕ × Fin r → ℂ)
  (c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)) (u : ℕ × Fin r → ℂ)

/-- A sum over graphs with one more point, which carries the numbers `u` and one class `ψ`. -/
def dilatonCoeff (K N g n : ℕ) (p : Fin n → ℕ × Fin r) : ComplexCohomology (M.space g (n + 1)) :=
  M.psiClass (Fin.last n) *
    ∑ x ∈ Finset.range K ×ˢ univ, u x • graphCoeff M E c N g (n + 1) (Fin.snoc p x)

/-- **The dilaton equation** for the graphs with `N` edges. -/
def SatisfiesDilaton (N : ℕ) : Prop :=
  ∀ g n (h : 2 < 2 * g + n) (p : Fin n → ℕ × Fin r) K, 3 * g + n - 1 ≤ K →
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (dilatonCoeff M E c u K N g n p) ((2 * (g : ℂ) - 2 + n) • graphCoeff M E c N g n p)

section Labels

variable {M} {g n g₁ n₁ g₂ n₂ : ℕ}

/-- The new point labelled last is the extension of the labels. -/
theorem labelPerm_addPoint (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    labelPerm (addPoint e) = extendPerm (labelPerm e) := by
  have hn := card_labels e
  refine Equiv.ext fun i => ?_
  obtain ⟨j, rfl⟩ := ((finSumFinEquiv (m := n₁) (n := n₂ + 1)).trans
    (finCongr (show n₁ + (n₂ + 1) = n + 1 by omega))).surjective i
  have hl : labelPerm (addPoint e)
      ((finSumFinEquiv.trans (finCongr (show n₁ + (n₂ + 1) = n + 1 by omega))) j) =
      addPoint e j := by
    rw [labelPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hr : ∀ k, labelPerm e ((finSumFinEquiv.trans (finCongr hn)) k) = e k := fun k => by
    rw [labelPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [hl]
  rcases j with k | k
  · rw [addPoint_inl, ← hr (.inl k)]
    refine (Eq.trans ?_ (extendPerm_castSucc _ _)).symm
    exact congrArg _ (Fin.ext (by simp))
  · induction k using Fin.lastCases with
    | last =>
      rw [show Fin.last n₂ = Fin.natAdd n₂ (0 : Fin 1) from Fin.ext rfl, addPoint_inr_natAdd,
        show Fin.natAdd n (0 : Fin 1) = Fin.last n from Fin.ext rfl]
      refine (Eq.trans ?_ (extendPerm_last (labelPerm e))).symm
      exact congrArg _ (Fin.ext (by simp; omega))
    | cast k =>
      rw [show k.castSucc = Fin.castAdd 1 k from rfl, addPoint_inr_castAdd, ← hr (.inr k)]
      refine (Eq.trans ?_ (extendPerm_castSucc _ _)).symm
      exact congrArg _ (Fin.ext (by simp))

end Labels

variable {M} {E c u}

namespace GluingCalculus

variable (C : GluingCalculus M) (H : IntersectionFacts M) (hG : ForgetGlueFacts M)
  (hc : IsVertexClass c) (hE : ∀ x y, E x y = E y x) {g n : ℕ}

include hG in
/-- Forgetting the new point of a labelled separating gluing. -/
theorem forget_comp_labelGlue_addPoint {g₁ n₁ g₂ n₂ : ℕ} (hg : g₁ + g₂ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h : 2 < 2 * g + n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    ((M.forget h).comp (labelGlue M hg (addPoint e))).comp
        ((M.relabel (g := g₁) (1 : Equiv.Perm (Fin (n₁ + 1)))).hom.prodMap
          (M.relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom) =
      (labelGlue M hg e).comp ((ContinuousMap.id _).prodMap (M.forget h₂)) := by
  rw [labelGlue, labelGlue, labelPerm_addPoint, ← ContinuousMap.comp_assoc, hG.forget_relabel,
    M.relabel_one]
  simp only [ContinuousMap.comp_assoc]
  exact congrArg _ (hG.glueSep g n g₁ n₁ g₂ n₂ hg (card_labels e) h h₂ h₁)

include C H hc hE

/-- The class with the new point in the last place but one. -/
theorem pullback_swap_psiClass_mul (K N : ℕ) (h : 2 < 2 * g + (n + 1)) (q : Fin n → ℕ × Fin r)
    (y : ℕ × Fin r) :
    ComplexCohomology.pullback
        (M.relabel (g := g) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom
        (M.psiClass (Fin.last n).castSucc *
          ∑ x ∈ Finset.range K ×ˢ univ, u x •
            graphCoeff M E c N g (n + 2) (Fin.snoc (Fin.snoc q x : Fin (n + 1) → ℕ × Fin r) y)) =
      dilatonCoeff M E c u K N g (n + 1) (Fin.snoc q y) := by
  rw [map_mul, map_sum, C.relabel g (n + 2) (by omega), Equiv.symm_swap, Equiv.swap_apply_left,
    dilatonCoeff]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [map_smul, C.pullback_relabel_graphCoeff H hc hE N (by omega), snoc_snoc_comp_swap]

variable {N : ℕ} (ih : ∀ a ≤ N, SatisfiesDilaton M E c u a)

include ih hG

/-- One labelled node: the side of the new point gives its number, and zero when it is a sphere
with three points. -/
theorem isPushforward_forget_labelPush {g₁ n₁ g₂ n₂ : ℕ} (hg : g₁ + g₂ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h : 2 < 2 * g + n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (p : Fin n → ℕ × Fin r) {K : ℕ} (hK : 3 * g + n - 1 ≤ K) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) * ∑ x ∈ Finset.range K ×ˢ univ, u x • labelPush M hg (addPoint e)
        (edgePair M E c K E N (Fin.snoc p x) g₁ n₁ g₂ (n₂ + 1) (addPoint e)))
      ((2 * (g₂ : ℂ) - 1 + n₂) • labelPush M hg e (edgePair M E c K E N p g₁ n₁ g₂ n₂ e)) := by
  have hn := card_labels e
  have h₂' : 2 < 2 * g₂ + (n₂ + 1 + 1) := by omega
  let Q : ℕ × Fin r → ℕ × Fin r → ℕ × Fin r →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1 + 1)) := fun x v w =>
    ∑ a : Fin (N + 1), pairClass
      (graphCoeff M E c a g₁ (n₁ + 1) (Fin.snoc (fun i => p (e (.inl i))) v))
      (graphCoeff M E c (N - a) g₂ (n₂ + 1 + 1)
        (Fin.snoc (Fin.snoc (fun i => p (e (.inr i))) x : Fin (n₂ + 1) → ℕ × Fin r) w))
  have hQ : ∀ x, edgePair M E c K E N (Fin.snoc p x) g₁ n₁ g₂ (n₂ + 1) (addPoint e) =
      pairSum K E (Q x) := fun x => by
    rw [edgePair]
    refine pairSum_congr K E fun v w => Finset.sum_congr rfl fun a _ => ?_
    rw [snoc_addPoint_inr]
    refine congrArg (fun q => pairClass
      (graphCoeff M E c (a : ℕ) g₁ (n₁ + 1) (Fin.snoc q v)) _) (funext fun i => ?_)
    rw [addPoint_inl, show Fin.castAdd 1 (e (.inl i)) = (e (.inl i)).castSucc from rfl,
      Fin.snoc_castSucc]
  have hlast : Fin.last n = addPoint e (.inr (Fin.last n₂)) := by
    rw [show Fin.last n₂ = Fin.natAdd n₂ (0 : Fin 1) from Fin.ext rfl, addPoint_inr_natAdd]
    exact Fin.ext rfl
  simp only [hQ]
  simp only [← map_smul (labelPush M hg (addPoint e))]
  rw [← map_sum, C.psiClass_mul_labelPush H hg (addPoint e) h₁ h₂', hlast,
    C.pullback_labelGlue_psiClass_inr hg (addPoint e) h₁ h₂']
  refine IsPushforward.descend (forget_comp_labelGlue_addPoint hG hg e h h₁ h₂)
    (C.pairIntegral_relabel g₁ (n₁ + 1) g₂ (n₂ + 1 + 1) h₁ h₂' _ _)
    (C.isPushforward_labelPush hg (addPoint e) h₁ h₂' _) ?_
  rw [← map_smul]
  refine IsPushforward.comp ?_ (C.isPushforward_labelPush hg e h₁ h₂ _)
  rw [edgePair, ← pairSum_smul]
  have hleft : ∀ x : ℕ × Fin r,
      ComplexCohomology.pullback (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) ×
          M.space g₂ (n₂ + 1 + 1), M.space g₂ (n₂ + 1 + 1)))
        (M.psiClass (Fin.last n₂).castSucc) * pairSum K E (Q x) =
      pairSum K E fun v w => ∑ a : Fin (N + 1), pairClass
        (graphCoeff M E c a g₁ (n₁ + 1) (Fin.snoc (fun i => p (e (.inl i))) v))
        (M.psiClass (Fin.last n₂).castSucc * graphCoeff M E c (N - a) g₂ (n₂ + 1 + 1)
          (Fin.snoc (Fin.snoc (fun i => p (e (.inr i))) x : Fin (n₂ + 1) → ℕ × Fin r) w)) :=
    fun x => by
      rw [← LinearMap.mulLeft_apply (R := ℂ), map_pairSum]
      refine pairSum_congr K E fun v w => ?_
      rw [LinearMap.mulLeft_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ =>
        pullSnd_mul_pairClass (C.isEvenClass_graphCoeff H hc hE _ h₁ _) _ _
  rw [Finset.mul_sum]
  simp only [mul_smul_comm, hleft]
  simp only [← pairSum_smul, ← pairSum_sum, map_pairSum]
  refine IsPushforward.sum fun v _ => IsPushforward.sum fun w _ => IsPushforward.smul _ ?_
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm, map_sum]
  refine IsPushforward.sum fun a _ => ?_
  have hlin : ∀ (A : ComplexCohomology (M.space g₁ (n₁ + 1))) (s : ℂ)
      (B : ComplexCohomology (M.space g₂ (n₂ + 1))), s • pairClass A B = pairClass A (s • B) :=
    fun A s B => by rw [pairClass, pairClass, map_smul, mul_smul_comm]
  have hlin' : ∀ (A : ComplexCohomology (M.space g₁ (n₁ + 1)))
      (f : ℕ × Fin r → ComplexCohomology (M.space g₂ (n₂ + 1 + 1))),
      ∑ x ∈ Finset.range K ×ˢ univ, u x • pairClass A (M.psiClass (Fin.last n₂).castSucc * f x) =
        pairClass A (M.psiClass (Fin.last n₂).castSucc *
          ∑ x ∈ Finset.range K ×ˢ univ, u x • f x) :=
    fun A f => by
      simp only [pairClass, Finset.mul_sum, map_sum, mul_smul_comm, map_smul]
  rw [hlin', pullback_prodMap_pairClass, M.relabel_one, C.pullback_swap_psiClass_mul H hc hE K
    (N - a) h₂ _ w, hlin]
  have hid : ∀ x : ComplexCohomology (M.space g₁ (n₁ + 1)), ComplexCohomology.pullback
      (TopCat.Hom.hom (CategoryTheory.CategoryStruct.id (M.space g₁ (n₁ + 1)))) x = x :=
    fun x => AlgHom.congr_fun (singularCohomologyRingMap_id ℂ) x
  rw [hid]
  refine hG.pairClass g₁ (n₁ + 1) g₂ (n₂ + 1) h₁ h₂ _ _ _ ?_
  have := ih (N - a) (by omega) g₂ (n₂ + 1) h₂ (Fin.snoc (fun i => p (e (.inr i))) w) K
    (by omega)
  rwa [show 2 * (g₂ : ℂ) - 2 + ((n₂ + 1 : ℕ) : ℂ) = 2 * (g₂ : ℂ) - 1 + n₂ by push_cast; ring]
    at this

omit hG ih hc hE in
/-- A new point alone with a node and a leg: its class `ψ` is zero. -/
theorem psiClass_mul_labelPush_eq_zero {g₁ n₁ g₂ n₂ : ℕ} (hg : g₁ + g₂ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1 + 1)) (h₂' : ¬ 2 < 2 * g₂ + (n₂ + 1))
    (y : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1 + 1))) :
    M.psiClass (Fin.last n) * labelPush M hg (addPoint e) y = 0 := by
  have hlast : Fin.last n = addPoint e (.inr (Fin.last n₂)) := by
    rw [show Fin.last n₂ = Fin.natAdd n₂ (0 : Fin 1) from Fin.ext rfl, addPoint_inr_natAdd]
    exact Fin.ext rfl
  rw [hlast, C.psiClass_mul_labelPush H hg (addPoint e) h₁ h₂,
    C.pullback_labelGlue_psiClass_inr hg (addPoint e) h₁ h₂,
    H.eq_zero_of_isPureDegree h₂ (⟨_, rfl⟩ : IsPureDegree 2 (M.psiClass _)) (by omega), map_zero,
    zero_mul, map_zero]

/-- All separating nodes. -/
theorem isPushforward_forget_sum_splitPush (h : 2 < 2 * g + n) (p : Fin n → ℕ × Fin r) {K : ℕ}
    (hK : 3 * g + n - 1 ≤ K) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) * ∑ x ∈ Finset.range K ×ˢ univ, u x • ∑ s : Split g (n + 1),
        splitPush M s (edgePair M E c K E N (Fin.snoc p x) s.genusFst s.legs.card s.genusSnd
          s.legsᶜ.card (splitLabel s)))
      ((2 * (g : ℂ) - 2 + n) • ∑ s : Split g n, splitPush M s
        (edgePair M E c K E N p s.genusFst s.legs.card s.genusSnd s.legsᶜ.card
          (splitLabel s))) := by
  classical
  have hY : ∀ {m : ℕ} (q : Fin m → ℕ × Fin r),
      IsPairFamily M (g := g) (fun g₁ n₁ g₂ n₂ _ e => edgePair M E c K E N q g₁ n₁ g₂ n₂ e) :=
    fun q => isPairFamily_edgePair N
      (fun a _ g m hs σ q => C.pullback_relabel_graphCoeff H hc hE a hs σ q)
      (fun a _ g m hs q => C.isEvenClass_graphCoeff H hc hE a hs q) K hE q
  let S : Split g n → ComplexCohomology (M.space g n) := fun s => splitPush M s
    (edgePair M E c K E N p s.genusFst s.legs.card s.genusSnd s.legsᶜ.card (splitLabel s))
  let w : Split g n → ℂ := fun s => 2 * (s.genusSnd : ℂ) - 1 + s.legsᶜ.card
  -- exchanging the sides of a split
  let φ : Split g n → Split g n := fun s =>
    Split.ofLabel (show s.genusSnd + s.genusFst = g by have := s.genus_eq; omega)
      ((Equiv.sumComm _ _).trans (splitLabel s)) s.stable_snd s.stable_fst
  have hS : ∀ s, S (φ s) = S s := fun s => by
    have hg' : s.genusSnd + s.genusFst = g := by have := s.genus_eq; omega
    refine (C.labelPush_eq_splitPush H (hY p) hg' _ s.stable_snd s.stable_fst).symm.trans ?_
    rw [(hY p).swap _ _ _ _ s.genus_eq hg' (splitLabel s) s.stable_fst s.stable_snd]
    exact C.labelPush_swap H _ _ _ s.stable_fst s.stable_snd _
  have hφ : Function.Bijective φ := by
    refine Finite.injective_iff_bijective.1 fun s t hst => ?_
    have hg₂ : s.genusSnd = t.genusSnd := congrArg Split.genusFst hst
    refine Split.ext' (by have := s.genus_eq; have := t.genus_eq; omega) fun i => ?_
    have hi := Finset.ext_iff.1 (congrArg Split.legs hst) i
    simp only [φ, Split.mem_legs_ofLabel, isLeft_sumComm_trans_symm, Bool.not_eq_true',
      ← Bool.not_eq_true, not_iff_not, isLeft_splitLabel_symm] at hi
    exact hi
  -- the new point on a side which stays stable
  let T := {t : LegSplit g n 0 1 // 2 < 2 * t.genusSnd + (t.legsᶜ.card + 1)}
  let ι : T ≃ Split g n :=
    { toFun := fun t => ⟨t.1.genusFst, t.1.genusSnd, t.1.legs, t.1.genus_eq, t.1.stable_fst, t.2⟩
      invFun := fun s => ⟨⟨s.genusFst, s.genusSnd, s.legs, s.genus_eq, s.stable_fst,
        by have := s.stable_snd; omega⟩, s.stable_snd⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfin : ∑ t : T, w (ι t) • S (ι t) = ∑ s, w s • S s := ι.sum_comp fun s => w s • S s
  have hnum : (2 : ℂ) • ∑ s, w s • S s = (2 * (g : ℂ) - 2 + n) • ∑ s, S s := by
    have hw : ∑ s, w (φ s) • S s = ∑ s, w s • S s :=
      Fintype.sum_bijective φ hφ _ _ fun s => by rw [hS]
    rw [two_smul]
    nth_rewrite 1 [← hw]
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← add_smul]
    refine congrArg (· • S s) ?_
    have hg' : (s.genusFst : ℂ) + s.genusSnd = g := by exact_mod_cast s.genus_eq
    have hn' : (s.legs.card : ℂ) + s.legsᶜ.card = n := by exact_mod_cast s.card_add_card_compl
    have hc1 : (φ s).legsᶜ.card = s.legs.card := by
      have h1 := (φ s).card_add_card_compl
      have h2 := s.card_add_card_compl
      have h3 : (φ s).legs.card = s.legsᶜ.card := by simp [φ, Split.ofLabel]
      omega
    simp only [w, hc1, show (φ s).genusSnd = s.genusFst from rfl]
    linear_combination (2 : ℂ) * hg' + hn'
  rw [← hnum, ← hfin]
  simp only [C.sum_splitPush_addOne H (hY _)]
  simp only [← smul_comm (2 : ℂ), ← Finset.smul_sum, mul_smul_comm]
  refine IsPushforward.smul _ ?_
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  rw [← Finset.sum_subset
    (Finset.subset_univ (univ.filter fun t : LegSplit g n 0 1 =>
      2 < 2 * t.genusSnd + (t.legsᶜ.card + 1)))
    fun t _ ht => by
      simp only [← map_smul, ← map_sum]
      exact C.psiClass_mul_labelPush_eq_zero H t.genus_eq t.label t.stable_fst t.stable_snd
        (by simpa using ht) _]
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  refine IsPushforward.sum fun t _ => ?_
  have e : labelPush M t.1.genus_eq t.1.label (edgePair M E c K E N p t.1.genusFst t.1.legs.card
      t.1.genusSnd t.1.legsᶜ.card t.1.label) = S (ι t) := by
    have hl : splitLabel (ι t) = t.1.label := Equiv.ext fun i => by
      rcases i with i | i <;> simp [splitLabel, Split.label, LegSplit.label, ι]
    rw [← hl]
    rfl
  rw [← e]
  exact C.isPushforward_forget_labelPush H hG hc hE ih t.1.genus_eq t.1.label h t.1.stable_fst t.2 p
    hK

/-- The non-separating node. -/
theorem isPushforward_forget_loopPush {g' : ℕ} (hg : g' + 1 = g) (h : 2 < 2 * g + n)
    (p : Fin n → ℕ × Fin r) {K : ℕ} (hK : 3 * g + n - 1 ≤ K) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) * ∑ x ∈ Finset.range K ×ˢ univ, u x •
        loopPush M hg (edgeLoop M E c K E N (Fin.snoc p x) g'))
      ((2 * (g : ℂ) - 2 + n) • loopPush M hg (edgeLoop M E c K E N p g')) := by
  have hs : 2 < 2 * g' + (n + 2) := by omega
  have hs' : 2 < 2 * g' + (n + 1 + 2) := by omega
  simp only [← map_smul (loopPush M hg)]
  rw [← map_sum, C.psiClass_mul_loopPush H hg hs']
  refine IsPushforward.descend (hG.glueNonsep g g' n hg h hs)
    (C.integral_relabel g' (n + 3) hs' _) (C.isPushforward_loopPush hg hs' _) ?_
  refine IsPushforward.comp ?_ (C.isPushforward_loopPush hg hs _)
  have hscal : (2 * (g : ℂ) - 2 + n) = 2 * (g' : ℂ) - 2 + ((n + 2 : ℕ) : ℂ) := by
    have : (g' : ℂ) + 1 = g := by exact_mod_cast hg
    push_cast
    linear_combination -(2 : ℂ) * this
  rw [hscal, Finset.mul_sum, edgeLoop, ← pairSum_smul]
  simp only [edgeLoop, ← LinearMap.mulLeft_apply (R := ℂ)]
  simp only [LinearMap.mulLeft_apply, ← pairSum_smul, ← pairSum_sum, map_pairSum]
  refine IsPushforward.sum fun a _ => IsPushforward.sum fun b _ => IsPushforward.smul _ ?_
  have hd : ComplexCohomology.pullback
      (M.relabel (g := g') (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))).hom
      (∑ x ∈ Finset.range K ×ˢ univ, u x • (M.psiClass (Fin.last n).castSucc.castSucc *
        graphCoeff M E c N g' (n + 1 + 2)
          (Fin.snoc (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) a :
            Fin (n + 2) → ℕ × Fin r) b))) =
      dilatonCoeff M E c u K N g' (n + 2)
        (Fin.snoc (Fin.snoc p a : Fin (n + 1) → ℕ × Fin r) b) := by
    rw [map_sum, dilatonCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, map_mul, C.relabel g' (n + 3) hs', C.pullback_relabel_graphCoeff H hc hE N hs',
      snoc_snoc_snoc_comp_cycleIcc, mul_smul_comm]
    refine congrArg (fun i => u x • (M.psiClass i * _)) ?_
    rw [Equiv.symm_apply_eq, Fin.cycleIcc_of_last (Fin.le_last _)]
  simp only [mul_smul_comm, hd]
  exact ih N le_rfl g' (n + 2) hs _ K (by omega)

omit ih in
/-- **The dilaton equation for every number of edges.** -/
theorem satisfiesDilaton (h₀ : SatisfiesDilaton M E c u 0) : ∀ N, SatisfiesDilaton M E c u N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases N with _ | N
  · exact h₀
  intro g n h p K hK
  have ih' : ∀ a ≤ N, SatisfiesDilaton M E c u a := fun a ha => ih a (by omega)
  have hne : ((N : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero N
  suffices e : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (((N : ℂ) + 1) • dilatonCoeff M E c u K (N + 1) g n p)
      (((N : ℂ) + 1) • ((2 * (g : ℂ) - 2 + n) • graphCoeff M E c (N + 1) g n p)) by
    simpa [smul_smul, inv_mul_cancel_left₀ hne, inv_mul_cancel₀ hne] using
      IsPushforward.smul ((N : ℂ) + 1)⁻¹ e
  rw [smul_comm _ (2 * (g : ℂ) - 2 + n), dilatonCoeff, ← mul_smul_comm, Finset.smul_sum,
    C.graphCoeff_succ_of_le H hc hE N h (show 3 * g + n - 2 ≤ K by omega)]
  simp only [smul_comm ((N : ℂ) + 1),
    C.graphCoeff_succ_of_le H hc hE N (show 2 < 2 * g + (n + 1) by omega)
      (show 3 * g + (n + 1) - 2 ≤ K by omega), boundaryPush]
  simp only [smul_comm _ (1 / 2 : ℂ), ← Finset.smul_sum, mul_smul_comm]
  refine IsPushforward.smul _ ?_
  simp only [smul_add, Finset.sum_add_distrib, mul_add]
  refine IsPushforward.add (C.isPushforward_forget_sum_splitPush H hG hc hE ih' h p hK) ?_
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact IsPushforward.sum fun z _ =>
    C.isPushforward_forget_loopPush H hG hc hE ih' z.2 h p hK

end GluingCalculus

end StableMappingClass.Recon
