/-
The forms of the changed subfamilies, turned near the diagonal.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.FamilyPieces
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ChangedExtension
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.DiagonalNonzero
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.Split
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.Turn
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.MemberTubes
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.TubeCutoff

/-!
# The turned changed forms

For every subfamily of members the changed form of a split propagator plus one exact form for
each changed member, supported near the diagonal in the neighbourhood of the member, is a closed
antisymmetric form off the changed cores.  Near the diagonal and the lines at infinity it is the
solid angle of the direction map turned by the members plus a smooth form which vanishes on these
three.  It is the changed form where one point is on a small changed solid torus and the other far
from it and at pairs of points of two members, and it depends only on the state of the members at
the two points.

## Main definitions and results

* `Manifold3.KKT.changedSign`: the coefficients of a subfamily.
* `Manifold3.KKT.exists_memberTurnForm`: the turn of one member.
* `Manifold3.KKT.exists_turnedForms`: **the forms and direction maps**.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]

/-- A form which is zero near a point has no differential there. -/
theorem extDeriv_eq_zero_of_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ}
    {ξ : (x : N) → TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ} {p : N} (h : ∀ᶠ q in 𝓝 p, ξ q = 0) :
    extDeriv I ξ p = 0 := by
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 h
  rw [extDeriv_congr_of_eqOn (η' := (0 : ℝ) • ξ) hWo
    (fun q hq => by rw [hW q hq, Pi.smul_apply, zero_smul]) hpW, Manifold.extDeriv_smul]
  exact zero_smul ℝ (extDeriv I ξ p)

variable {A : Type*} [Fintype A] {c : A → ℝ} {K : A → A → ℝ}
  {φ ψ φ' ψ' : A → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The changed form depends only on the one-forms with coefficient other than zero. -/
theorem changedForm_congr_of_ne_zero
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ b, c b ≠ 0 → φ' b = φ b ∧ ψ' b = ψ b) :
    changedForm η c K φ' ψ' = changedForm η c K φ ψ := by
  funext p
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [changedForm_apply, changedForm_apply]
  congr 1
  · refine congrArg (η p v - ·) (Finset.sum_congr rfl fun b _ => ?_)
    by_cases hb : c b = 0
    · simp [hb]
    · rw [(h b hb).1, (h b hb).2]
  · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    by_cases hb : c b = 0
    · simp [hb]
    by_cases hb' : c b' = 0
    · simp [hb']
    · rw [(h b hb).1, (h b' hb').1]

omit [IsManifold (𝓡 3) ∞ M] in
/-- What is added to a form to change it vanishes along the lines. -/
theorem pullback_changedForm_zero_of_line {f : M → M × M} {y : M}
    (hf : (∀ u : E₃, (show E₃ × E₃ from mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 3)) f y u).1 = 0) ∨
      ∀ u : E₃, (show E₃ × E₃ from mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 3)) f y u).2 = 0) :
    pullback (𝓡 3) ((𝓡 3).prod (𝓡 3)) f (changedForm 0 c K φ ψ) y = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (pullback_apply _ _ _ _).trans ?_
  have hz : ∀ (ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) x,
      ν x ![(0 : E₃)] = 0 := fun ν x => ContinuousMultilinearMap.map_coord_zero _ 0 rfl
  have hc : ∀ α' β' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      crossWedge α' β' (f y) (fun i => mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 3)) f y (v i)) = 0 :=
    fun α' β' => by
    refine (crossWedge_apply _ _).trans ?_
    rcases hf with hf | hf
    · rw [hf (v 0), hf (v 1), hz]
      ring
    · rw [hf (v 0), hf (v 1), hz]
      ring
  refine (changedForm_apply _ _).trans ?_
  simp [hc]

omit [IsManifold (𝓡 3) ∞ M] in
/-- It vanishes on the diagonal for a symmetric matrix. -/
theorem pullback_changedForm_zero_of_diag (hK : ∀ a b, K a b = K b a) (x : M) :
    pullback (𝓡 3) ((𝓡 3).prod (𝓡 3)) (fun x : M => (x, x)) (changedForm 0 c K φ ψ) x = 0 := by
  have h1 := changedForm_swap (η := 0) (s := c) (φ := φ) (ψ := ψ) hK (p := (x, x))
    (by ext v; simp [pullback_apply])
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hd : ∀ u : E₃, (show E₃ × E₃ from
      mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 3)) (fun x : M => (x, x)) x u) = (u, u) := fun u => by
    rw [mfderiv_prodMk (f := fun x : M => x) (g := fun x : M => x)
      mdifferentiableAt_id mdifferentiableAt_id,
      show mfderiv (𝓡 3) (𝓡 3) (fun x : M => x) x = _ from mfderiv_id]
    rfl
  have h2 := congrArg (fun B : TangentSpace ((𝓡 3).prod (𝓡 3)) (x, x) [⋀^Fin 2]→L[ℝ] ℝ =>
    B fun i => (v i, v i)) h1
  have h3 : changedForm 0 c K φ ψ (x, x) (fun i => (v i, v i)) =
      -changedForm 0 c K φ ψ (x, x) fun i => (v i, v i) := by
    refine Eq.trans ?_ h2
    refine Eq.trans ?_ (pullback_apply _ _ _ _).symm
    exact congrArg (changedForm 0 c K φ ψ (x, x))
      (funext fun i => (mfderiv_pairSwap_apply (x, x) (v i, v i)).symm)
  rw [pullback_apply]
  refine Eq.trans (congrArg (changedForm 0 c K φ ψ (x, x)) (funext fun i => hd (v i))) ?_
  show changedForm 0 c K φ ψ (x, x) (fun i => (v i, v i)) = 0
  linarith

end Manifold

namespace Manifold3.KKT

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

/-- The coefficients of the members in a subfamily. -/
def changedSign {k : ℕ} (σ : Fin k × Fin 3 → ℝ) (s : Finset (Fin k)) (b : Fin k × Fin 3) : ℝ :=
  if b.1 ∈ s then σ b else 0

variable {M : BordismB.ClosedOrientedManifold 3} {k : ℕ}
  {S : Fin k → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {U O : Fin k → Set M.carrier}
  {e : E₃ → M.carrier} {r : ℝ} {τ : (p : M.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {S₀ β : (p : M.carrier × M.carrier) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ}
  {G : M.carrier × M.carrier → E₃} {N : Set (M.carrier × M.carrier)}

/-- The neighbourhood of a member less the large ball at infinity. -/
def turnRegion (O : Fin k → Set M.carrier) (e : E₃ → M.carrier) (r : ℝ) (i : Fin k) :
    Set M.carrier :=
  O i \ e '' closedBall 0 (r / 2)

/-- The turn is smooth off the cores of its member. -/
theorem contMDiffOn_turn (D : MemberTurns κ U τ) (i : Fin k) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (D.turn i) (coresOn (memberTubes κ) (memberSet S {i}))ᶜ :=
  fun x hx => (D.contMDiffAt_turn i x fun c t he => hx
    (mem_coresOn.2
      ⟨⟨i, c⟩, mem_memberSet.2 (Finset.mem_singleton_self i), t, he⟩)).contMDiffWithinAt

open Classical in
/-- The direction map of a subfamily: turned by its members in their regions. -/
def turnedMap (O : Fin k → Set M.carrier) (e : E₃ → M.carrier) (r : ℝ) (D : MemberTurns κ U τ)
    (G : M.carrier × M.carrier → E₃) (s : Finset (Fin k)) (p : M.carrier × M.carrier) : E₃ :=
  if ∃ i ∈ s, p.1 ∈ turnRegion O e r i ∧ p.2 ∈ turnRegion O e r i then
    turnedDirection G (D.product s) p
  else G p

variable {P : GluedFamily κ O} {D : MemberTurns κ U τ}

/-- Where no region holds both points the direction map is not turned. -/
theorem turnedMap_eq_self {s : Finset (Fin k)} {p : M.carrier × M.carrier}
    (hp : ∀ i ∈ s, p.1 ∉ turnRegion O e r i ∨ p.2 ∉ turnRegion O e r i) :
    turnedMap O e r D G s p = G p := by
  classical
  exact if_neg fun ⟨i, hi, h1, h2⟩ => (hp i hi).elim (fun hn => hn h1) fun hn => hn h2

/-- Nor where both points are outside the supports. -/
theorem turnedMap_eq_self_of_notMem (hD : D.support = P.support) {s : Finset (Fin k)}
    {p : M.carrier × M.carrier} (hp : ∀ i ∈ s, p.1 ∉ P.support i ∧ p.2 ∉ P.support i) :
    turnedMap O e r D G s p = G p := by
  classical
  by_cases hex : ∃ i ∈ s, p.1 ∈ turnRegion O e r i ∧ p.2 ∈ turnRegion O e r i
  · rw [turnedMap, if_pos hex]
    exact turnedDirection_eq_self G (D.product_eq_one fun i hi => hD ▸ (hp i hi).1)
      (D.product_eq_one fun i hi => hD ▸ (hp i hi).2)
  · exact if_neg hex

/-- On the region of a member of the subfamily the product is the turn of the member. -/
theorem product_eq_turn_nbhd (hD : D.support = P.support) {s : Finset (Fin k)} {i : Fin k}
    (hi : i ∈ s) {x : M.carrier} (hx : x ∈ O i) : D.product s x = D.turn i x :=
  Finset.prod_eq_single i (fun j _ hj => D.turn_eq_one j x fun hc =>
      Set.disjoint_left.1 (P.disjoint_nbhd hj) (P.support_subset j (hD ▸ hc)) hx)
    fun hn => absurd hi hn

/-- In the region of a member the direction map is turned by it. -/
theorem turnedMap_eq_turn (hD : D.support = P.support) {s : Finset (Fin k)} {i : Fin k}
    (hi : i ∈ s) {p : M.carrier × M.carrier} (h1 : p.1 ∈ turnRegion O e r i)
    (h2 : p.2 ∈ turnRegion O e r i) :
    turnedMap O e r D G s p = turnedDirection G (D.turn i) p := by
  classical
  rw [turnedMap, if_pos ⟨i, hi, h1, h2⟩]
  simp only [turnedDirection, meanTurn, product_eq_turn_nbhd hD hi h1.1,
    product_eq_turn_nbhd hD hi h2.1]

/-- The direction map depends only on the states of the members at the two points. -/
theorem turnedMap_congr (hD : D.support = P.support) {s t : Finset (Fin k)}
    {p : M.carrier × M.carrier}
    (hp : ∀ i, (i ∈ s ↔ i ∈ t) ∨ (p.1 ∉ P.support i ∧ p.2 ∉ P.support i)) :
    turnedMap O e r D G s p = turnedMap O e r D G t p := by
  classical
  set R := turnRegion O e r
  have hdis : ∀ {i j : Fin k} {x : M.carrier}, x ∈ R i → x ∈ R j → i = j := fun hi hj =>
    by_contra fun hne => Set.disjoint_left.1 (P.disjoint_nbhd hne) hi.1 hj.1
  have key : ∀ s t : Finset (Fin k),
      (∀ i, (i ∈ s ↔ i ∈ t) ∨ (p.1 ∉ P.support i ∧ p.2 ∉ P.support i)) →
      ∀ i ∈ s, p.1 ∈ R i → p.2 ∈ R i → turnedMap O e r D G s p = turnedMap O e r D G t p := by
    intro s t hp i hi h1 h2
    rw [turnedMap_eq_turn hD hi h1 h2]
    by_cases hit : i ∈ t
    · rw [turnedMap_eq_turn hD hit h1 h2]
    · have hout := (hp i).resolve_left fun hiff => hit (hiff.1 hi)
      rw [turnedMap_eq_self fun j hj => Or.inl fun hj1 => hit (hdis hj1 h1 ▸ hj),
        turnedDirection_eq_self G (D.turn_eq_one i _ (hD ▸ hout.1))
          (D.turn_eq_one i _ (hD ▸ hout.2))]
  by_cases hs : ∃ i ∈ s, p.1 ∈ R i ∧ p.2 ∈ R i
  · obtain ⟨i, hi, h1, h2⟩ := hs
    exact key s t hp i hi h1 h2
  · by_cases ht : ∃ i ∈ t, p.1 ∈ R i ∧ p.2 ∈ R i
    · obtain ⟨i, hi, h1, h2⟩ := ht
      exact (key t s (fun j => (hp j).imp Iff.symm id) i hi h1 h2).symm
    · rw [turnedMap, turnedMap, if_neg hs, if_neg ht]

/-- The direction map changes sign with the exchange. -/
theorem turnedMap_swap (hG : ∀ p : M.carrier × M.carrier, G p.swap = -G p) (s : Finset (Fin k))
    (p : M.carrier × M.carrier) :
    turnedMap O e r D G s p.swap = -turnedMap O e r D G s p := by
  classical
  by_cases hs : ∃ i ∈ s, p.1 ∈ turnRegion O e r i ∧ p.2 ∈ turnRegion O e r i
  · rw [turnedMap, turnedMap, if_pos hs, if_pos (hs.imp fun i hi => ⟨hi.1, hi.2.2, hi.2.1⟩),
      turnedDirection_swap hG]
  · rw [turnedMap, turnedMap, if_neg hs,
      if_neg fun hc => hs (hc.imp fun i hi => ⟨hi.1, hi.2.2, hi.2.1⟩), hG]

variable (hS : ∀ i, (S i).IsSurgeryTube (U i) (κ i))
  (hU : Pairwise fun i j => Disjoint (U i) (U j))
include hS hU

/-- The closed solid tori of the members are closed, and those of a smaller radius lie in the
interior of those of a larger one. -/
theorem isClosed_memberTorus_and_subset_interior (c : memberCores S) {ρ ρ' : ℝ} (hρ : ρ < ρ')
    (hρ' : ρ' ≤ 1) :
    IsClosed (memberTubes κ c '' (univ ×ˢ closedBall (0 : ℂ) ρ)) ∧
      memberTubes κ c '' (univ ×ˢ closedBall (0 : ℂ) ρ) ⊆
        interior (memberTubes κ c '' (univ ×ˢ closedBall (0 : ℂ) ρ')) := by
  obtain ⟨n, f, L, T, hT, -, -⟩ := exists_memberTube hS hU
  have he : ∀ A : Set ℂ, A ⊆ closedBall 0 1 →
      memberTubes κ c '' (univ ×ˢ A) = T (f.symm c) '' (univ ×ˢ A) := fun A hA =>
    image_congr fun q hq => by
      rw [hT (f.symm c) q.1 q.2 (mem_closedBall_zero_iff.1 (hA hq.2)), Equiv.apply_symm_apply]
  rw [he _ (closedBall_subset_closedBall (hρ.le.trans hρ')),
    he _ (closedBall_subset_closedBall hρ')]
  exact ⟨T.isClosed_image_closedBall _ ρ,
    (image_mono (prod_mono subset_rfl (closedBall_subset_ball hρ))).trans
      (interior_maximal (image_mono (prod_mono subset_rfl ball_subset_closedBall))
        (T.isOpenMap _ _ (isOpen_univ.prod isOpen_ball)))⟩

/-- **The turn of one member**, supported near the diagonal in its region and away from the pairs
of a point of a small solid torus and a point far from it. -/
theorem exists_memberTurnForm (P : GluedFamily κ O) (D : MemberTurns κ U τ)
    (hD : D.support = P.support) (h : SplitPropagator M.orientation e r τ S₀ β G N) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : 2 * ρ < 1) (i : Fin k) :
    ∃ (N' : Set (M.carrier × M.carrier))
      (ξ : (p : M.carrier × M.carrier) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ),
      IsOpen N' ∧
      (∀ x ∈ turnRegion O e r i, x ∉ coresOn (memberTubes κ) (memberSet S {i}) → (x, x) ∈ N') ∧
      (∀ q ∈ N', q.1 ∈ turnRegion O e r i ∧ q.2 ∈ turnRegion O e r i) ∧
      (∀ q ∈ N', ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ (turnedDirection G (D.turn i)) q) ∧
      (∀ x ∈ turnRegion O e r i, x ∉ coresOn (memberTubes κ) (memberSet S {i}) → ∀ v : E₃,
        mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => turnedDirection G (D.turn i) (x, y)) x
          (turnFraming τ (D.turn i) x v) = v) ∧
      IsSmoothFormOn I₂ {p | p.1 ≠ p.2} ξ ∧ pullback I₂ I₂ Prod.swap ξ = -ξ ∧
      (∀ q : M.carrier × M.carrier, q.1 ≠ q.2 →
        (q.1 ∉ turnRegion O e r i ∨ q.2 ∉ turnRegion O e r i ∨
          (q.1 ∉ P.support i ∧ q.2 ∉ P.support i) ∨
          ∃ c : memberCores S, q.1 ∈ memberTubes κ c '' (univ ×ˢ ball (0 : ℂ) ρ) ∧
            q.2 ∉ memberTubes κ c '' (univ ×ˢ closedBall (0 : ℂ) (2 * ρ))) →
        extDeriv I₂ ξ q = 0) ∧
      ∀ q ∈ N', q.1 ≠ q.2 → directionAngle I₂ (turnedDirection G (D.turn i)) q =
        directionAngle I₂ G q + extDeriv I₂ ξ q := by
  classical
  set X := coresOn (memberTubes κ) (memberSet S {i})
  have hXc : IsClosed X := (P.gluing {i}).isClosed_cores
  have hr := h.standard.2.1
  have hball : IsClosed (e '' closedBall (0 : E₃) (r / 2)) :=
    h.standard.1.isClosed_image_closedBall (by linarith [h.standard.2.2.1])
  set A := turnRegion O e r i
  have hA : IsOpen A := (P.isOpen_nbhd i).sdiff hball
  have hAe : ∀ x ∈ A, x ≠ e 0 := fun x hx he =>
    hx.2 (he ▸ mem_image_of_mem e (mem_closedBall_self (by linarith)))
  set Cl : memberCores S → ℝ → Set M.carrier := fun c s =>
    memberTubes κ c '' (univ ×ˢ closedBall (0 : ℂ) s) with hCl
  set Z : Set (M.carrier × M.carrier) := ⋃ c, Cl c ρ ×ˢ (interior (Cl c (2 * ρ)))ᶜ
  have hZc : IsClosed Z := isClosed_iUnion_of_finite fun c =>
    (isClosed_memberTorus_and_subset_interior hS hU c (show ρ < 2 * ρ by linarith) hρ1.le).1.prod
      isOpen_interior.isClosed_compl
  set W : Set (M.carrier × M.carrier) := (Z ∪ Prod.swap ⁻¹' Z)ᶜ
  have hW : IsOpen W := (hZc.union (hZc.preimage continuous_swap)).isOpen_compl
  have hWd : ∀ x : M.carrier, (x, x) ∈ W := fun x => by
    have hz : (x, x) ∉ Z := fun hz => by
      obtain ⟨c, h1, h2⟩ := mem_iUnion.1 hz
      exact h2 ((isClosed_memberTorus_and_subset_interior hS hU c
        (show ρ < 2 * ρ by linarith) hρ1.le).2 h1)
    exact fun hz' => hz'.elim hz hz
  set R : Set (M.carrier × M.carrier) := interior {p | p.1 ≠ p.2 → G p ≠ 0} ∩
    {p | p.1 ≠ e 0 ∧ p.2 ≠ e 0}
  have hR : IsOpen R := isOpen_interior.inter
    ((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))
  have hG0 : ∀ x, G (x, x) = 0 := h.decomposition.apply_self
  have hRd : ∀ x ∈ A \ X, (x, x) ∈ R := fun x hx => ⟨mem_interior_iff_mem_nhds.2
    (eventually_ne_zero_of_mfderiv (τ := τ)
      (h.decomposition.contMDiffAt (x, x) (hAe x hx.1) (hAe x hx.1)) (Eventually.of_forall hG0)
      (h.decomposition.mfderiv_diag x (hAe x hx.1))), hAe x hx.1, hAe x hx.1⟩
  have hKA : IsClosed (P.support i) := (P.isCompact_support i).isClosed
  obtain ⟨N', ξ, hN', hNsub, hNd, -, hGs, -, hGd, -, hξ, hξs, hξW, hξO, hξne, hξK, hξe⟩ :=
    exists_turn (τ := τ) (G := G) (Φ := D.turn i) (hA.sdiff hXc) hKA hW (fun x _ => hWd x) hR hRd
      (fun p hp => h.decomposition.contMDiffAt p hp.2.1 hp.2.2) h.apply_swap
      (fun x hx => h.decomposition.mfderiv_diag x (hAe x hx.1))
      (fun p hp hne _ _ => interior_subset (s := {p : M.carrier × M.carrier | p.1 ≠ p.2 → G p ≠ 0})
        hp.1 hne)
      ((contMDiffOn_turn D i).mono fun x hx => hx.2) (fun x _ => D.norm_turn i x)
      (fun x hx => D.turn_eq_one i x (hD ▸ hx))
  refine ⟨N', ξ, hN', fun x hx hxX => hNd x ⟨hx, hxX⟩,
    fun q hq => ⟨(hNsub hq).2.1.1, (hNsub hq).2.2.1⟩, hGs, fun x hx hxX => hGd x ⟨hx, hxX⟩, hξ,
    hξs, fun q hne hq => extDeriv_eq_zero_of_eventually ?_, hξe⟩
  rcases hq with h1 | h1 | h1 | ⟨c, h1, h2⟩
  · exact hξne q hne (Or.inl fun hc => h1 hc.1)
  · exact hξne q hne (Or.inr fun hc => h1 hc.1)
  · filter_upwards [(hKA.isOpen_compl.prod hKA.isOpen_compl).mem_nhds h1] with z hz
    exact hξK z hz.1 hz.2
  · obtain ⟨n, f, L, T, hT, -, -⟩ := exists_memberTube hS hU
    have he : ∀ s ≤ (1 : ℝ), ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) s,
        memberTubes κ c q = T (f.symm c) q := fun s hs q hq => by
      rw [hT (f.symm c) q.1 q.2 ((mem_closedBall_zero_iff.1 hq.2).trans hs),
        Equiv.apply_symm_apply]
    have ho : IsOpen (memberTubes κ c '' (univ ×ˢ ball (0 : ℂ) ρ)) := by
      rw [image_congr fun q hq => he ρ (by linarith) q ⟨hq.1, ball_subset_closedBall hq.2⟩]
      exact T.isOpenMap _ _ (isOpen_univ.prod isOpen_ball)
    have hc : IsClosed (Cl c (2 * ρ)) := by
      rw [hCl]
      simp only
      rw [image_congr fun q hq => he (2 * ρ) hρ1.le q hq]
      exact T.isClosed_image_closedBall _ _
    filter_upwards [(ho.prod hc.isOpen_compl).mem_nhds ⟨h1, h2⟩] with z hz
    refine hξW z fun hzW => hzW (Or.inl (mem_iUnion.2 ⟨c, ?_, fun hi => hz.2 (interior_subset hi)⟩))
    exact image_mono (prod_mono subset_rfl ball_subset_closedBall) hz.1

/-- **The turned changed forms**, one for each subfamily, with their direction maps. -/
theorem exists_turnedForms (P : GluedFamily κ O) (D : MemberTurns κ U τ)
    (hD : D.support = P.support) (heK : ∀ i w, e w ∉ P.support i)
    (h : SplitPropagator M.orientation e r τ S₀ β G N) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 2 * ρ < 1)
    {σ : Fin k × Fin 3 → ℝ} {K : Fin k × Fin 3 → Fin k × Fin 3 → ℝ} (hK : ∀ a b, K a b = K b a)
    {φ ψ : Fin k × Fin 3 → (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hφ0 : ∀ b, ∀ y ∉ P.support b.1, φ b y = 0)
    (hφ : ∀ b, ∀ y ∉ coresOn (memberTubes κ) (memberSet S {b.1}),
      IsSmoothFormOn (𝓡 3) {y} (φ b) ∧ extDeriv (𝓡 3) (φ b) y = 0)
    (hψ : ∀ b, ∀ y ∉ coresOn (memberTubes κ) (memberSet S {b.1}),
      IsSmoothFormOn (𝓡 3) {y} (ψ b) ∧ extDeriv (𝓡 3) (ψ b) y = 0) :
    ∃ (α : Finset (Fin k) →
        (p : M.carrier × M.carrier) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ)
      (H : Finset (Fin k) → M.carrier × M.carrier → E₃),
      -- closed antisymmetric forms off the cores
      (∀ s, IsSmoothFormOn I₂
        (finiteComplement (memberTubes κ) (memberSet S s) (e 0) ×ˢ
          finiteComplement (memberTubes κ) (memberSet S s) (e 0) \ {q | q.1 = q.2}) (α s)) ∧
      (∀ s, ∀ q ∈ finiteComplement (memberTubes κ) (memberSet S s) (e 0) ×ˢ
          finiteComplement (memberTubes κ) (memberSet S s) (e 0) \ {q | q.1 = q.2},
        extDeriv I₂ (α s) q = 0 ∧ pullback I₂ I₂ Prod.swap (α s) q = -α s q) ∧
      -- the changed form where a point is on a small changed torus and the other far from it
      (∀ s, ∀ c ∈ memberSet S s, ∀ (θ : ℝ) (z : ℂ), z ≠ 0 → ‖z‖ < ρ →
        ∀ y ∈ farRegion (memberTubes κ) (memberSet S s) (e 0) ρ c,
          α s (memberTubes κ c (θ, z), y) =
            changedForm (S₀ + β) (changedSign σ s) K φ ψ (memberTubes κ c (θ, z), y)) ∧
      -- and at pairs of points of two members
      (∀ s i j, i ≠ j → ∀ x ∈ O i, ∀ y ∈ O j,
        α s (x, y) = changedForm (S₀ + β) (changedSign σ s) K φ ψ (x, y)) ∧
      -- locality
      (∀ s t (p : M.carrier × M.carrier), p.1 ≠ p.2 →
        (∀ i, (i ∈ s ↔ i ∈ t) ∨ (p.1 ∉ P.support i ∧ p.2 ∉ P.support i)) →
          α s p = α t p) ∧
      (∀ s t (p : M.carrier × M.carrier),
        (∀ i, (i ∈ s ↔ i ∈ t) ∨ (p.1 ∉ P.support i ∧ p.2 ∉ P.support i)) →
          H s p = H t p) ∧
      -- the direction maps
      (∀ s (p : M.carrier × M.carrier), H s p.swap = -H s p) ∧
      (∀ s (x y : M.carrier), x ∈ e '' Metric.ball 0 (r / 16) ∨ y ∈ e '' Metric.ball 0 (r / 16) →
        H s (x, y) = invertedEndField e r y - invertedEndField e r x) ∧
      (∀ s, ∀ x ∈ finiteComplement (memberTubes κ) (memberSet S s) (e 0), ∀ v : E₃,
        mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => H s (x, y)) x (turnFraming τ (D.product s) x v) = v) ∧
      -- local decompositions at the diagonal and the lines at infinity off the cores
      ∀ s (p : M.carrier × M.carrier), p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 →
        p.1 ∉ coresOn (memberTubes κ) (memberSet S s) →
        p.2 ∉ coresOn (memberTubes κ) (memberSet S s) →
        ∃ (V : Set (M.carrier × M.carrier))
          (γ : (q : M.carrier × M.carrier) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
          IsOpen V ∧ p ∈ V ∧
          (∀ q ∈ V, q.1 ∉ coresOn (memberTubes κ) (memberSet S s) ∧
            q.2 ∉ coresOn (memberTubes κ) (memberSet S s)) ∧
          (∀ q ∈ V, q.1 ≠ e 0 → q.2 ≠ e 0 → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ (H s) q) ∧
          IsSmoothFormOn I₂ V γ ∧
          (∀ q ∈ V, q ∈ finitePairs e → α s q = directionAngle I₂ (H s) q + γ q) ∧
          (∀ y, (e 0, y) ∈ V → pullback (𝓡 3) I₂ (fun y : M.carrier => (e 0, y)) γ y = 0) ∧
          (∀ x, (x, e 0) ∈ V → pullback (𝓡 3) I₂ (fun x : M.carrier => (x, e 0)) γ x = 0) ∧
          ∀ x, (x, x) ∈ V → pullback (𝓡 3) I₂ (fun x : M.carrier => (x, x)) γ x = 0 := by
  classical
  set R := turnRegion O e r
  choose N' ξ hN' hN'd hN'R hTs hTd hξ hξs hξ0 hξe using fun i =>
    exists_memberTurnForm hS hU P D hD h hρ hρ1 i
  have hr := h.standard.2.1
  have hRO : ∀ i, R i ⊆ O i := fun i => sdiff_subset
  have hKR : ∀ i, P.support i ⊆ R i := fun i x hx =>
    ⟨P.support_subset i hx, fun ⟨w, _, hw⟩ => heK i w (hw ▸ hx)⟩
  have hdis : ∀ {i j : Fin k} {x : M.carrier}, x ∈ R i → x ∈ R j → i = j := fun hi hj =>
    by_contra fun hne => Set.disjoint_left.1 (P.disjoint_nbhd hne) (hRO _ hi) (hRO _ hj)
  set H := turnedMap O e r D G
  set η := S₀ + β with hη
  set cs := changedSign σ
  set φ' : Finset (Fin k) → Fin k × Fin 3 →
      (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
    fun s b => if b.1 ∈ s then φ b else 0 with hφ'
  set ψ' : Finset (Fin k) → Fin k × Fin 3 →
      (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
    fun s b => if b.1 ∈ s then ψ b else 0 with hψ'
  set F₀ : Finset (Fin k) → Set M.carrier := fun s =>
    (coresOn (memberTubes κ) (memberSet S s))ᶜ
  have hF₀ : ∀ s, IsOpen (F₀ s) := fun s => (P.gluing s).isClosed_cores.isOpen_compl
  have hcore : ∀ {s : Finset (Fin k)} {b : Fin k × Fin 3} {y}, b.1 ∈ s → y ∈ F₀ s →
      y ∉ coresOn (memberTubes κ) (memberSet S {b.1}) := fun hb hy hc => hy (coresOn_mono
    (fun c hc' => mem_memberSet.2 (Finset.mem_singleton.1 (mem_memberSet.1 hc') ▸ hb)) hc)
  have hφs : ∀ s b, IsSmoothFormOn (𝓡 3) (F₀ s) (φ' s b) ∧
      ∀ y ∈ F₀ s, extDeriv (𝓡 3) (φ' s b) y = 0 := fun s b => by
    by_cases hb : b.1 ∈ s
    · simp only [hφ', if_pos hb]
      exact ⟨fun y hy => (hφ b y (hcore hb hy)).1 y rfl, fun y hy => (hφ b y (hcore hb hy)).2⟩
    · simp only [hφ', if_neg hb]
      exact ⟨isSmoothFormOn_zero, fun y _ =>
        extDeriv_eq_zero_of_eventually (Eventually.of_forall fun _ => rfl)⟩
  have hψs : ∀ s b, IsSmoothFormOn (𝓡 3) (F₀ s) (ψ' s b) ∧
      ∀ y ∈ F₀ s, extDeriv (𝓡 3) (ψ' s b) y = 0 := fun s b => by
    by_cases hb : b.1 ∈ s
    · simp only [hψ', if_pos hb]
      exact ⟨fun y hy => (hψ b y (hcore hb hy)).1 y rfl, fun y hy => (hψ b y (hcore hb hy)).2⟩
    · simp only [hψ', if_neg hb]
      exact ⟨isSmoothFormOn_zero, fun y _ =>
        extDeriv_eq_zero_of_eventually (Eventually.of_forall fun _ => rfl)⟩
  have hchg : ∀ s, changedForm η (cs s) K φ ψ = changedForm η (cs s) K (φ' s) (ψ' s) := fun s =>
    (changedForm_congr_of_ne_zero η fun b hb => by
      have hbs : b.1 ∈ s := by_contra fun hn => hb (if_neg hn)
      simp only [hφ', hψ', if_pos hbs, and_self]).symm
  set C : Finset (Fin k) → (p : M.carrier × M.carrier) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ :=
    fun s => changedForm 0 (cs s) K (φ' s) (ψ' s) with hC
  have hsplit : ∀ s, changedForm η (cs s) K φ ψ = η + C s := fun s => by
    rw [hchg s, hC]
    unfold changedForm
    abel_nf
  have hC0 : ∀ s, IsSmoothFormOn I₂ (F₀ s ×ˢ F₀ s) (C s) := fun s =>
    isSmoothFormOn_changedForm (hF₀ s) subset_rfl isSmoothFormOn_zero (fun b => (hφs s b).1)
      fun b => (hψs s b).1
  set α : Finset (Fin k) → (p : M.carrier × M.carrier) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ :=
    fun s => changedForm η (cs s) K φ ψ + ∑ i ∈ s, extDeriv I₂ (ξ i) with hα
  have hαp : ∀ s p, α s p = changedForm η (cs s) K φ ψ p + ∑ i ∈ s, extDeriv I₂ (ξ i) p :=
    fun s p => by simp only [hα, Pi.add_apply, Finset.sum_apply]
  have hα0 : ∀ s p, (∀ i ∈ s, extDeriv I₂ (ξ i) p = 0) →
      α s p = changedForm η (cs s) K φ ψ p := fun s p hp => by
    rw [hαp, Finset.sum_eq_zero hp, add_zero]
  set W : Finset (Fin k) → Set (M.carrier × M.carrier) := fun s =>
    finiteComplement (memberTubes κ) (memberSet S s) (e 0) ×ˢ
      finiteComplement (memberTubes κ) (memberSet S s) (e 0) \ {q | q.1 = q.2} with hWdef
  have hWf : ∀ s, W s ⊆ finitePairs e := fun s q hq =>
    ⟨hq.2, fun he => hq.1.1 (Or.inr he), fun he => hq.1.2 (Or.inr he)⟩
  have hWF : ∀ s, W s ⊆ F₀ s ×ˢ F₀ s := fun s q hq =>
    ⟨fun hc => hq.1.1 (Or.inl hc), fun hc => hq.1.2 (Or.inl hc)⟩
  have hηs : IsSmoothFormOn I₂ (finitePairs e) η :=
    h.smoothOn_singular.add (h.smooth.isSmoothFormOn _)
  have hdη : ∀ q ∈ finitePairs e, extDeriv I₂ η q = 0 := fun q hq => by
    rw [hη, h.smoothOn_singular.extDeriv_add (h.smooth.isSmoothFormOn _) hq, h.extDeriv_smooth q hq,
      add_neg_cancel]
  have hηa : pullback I₂ I₂ Prod.swap η = -η := by
    rw [hη, pullback_add, h.swap_singular, h.swap_smooth, neg_add]
  have hne : IsOpen {q : M.carrier × M.carrier | q.1 ≠ q.2} :=
    isOpen_ne_fun continuous_fst continuous_snd
  have hdξs : ∀ i, IsSmoothFormOn I₂ {q : M.carrier × M.carrier | q.1 ≠ q.2} (extDeriv I₂ (ξ i)) :=
    fun i => (hξ i).extDeriv hne
  refine ⟨α, H, fun s => ?_, fun s q hq => ⟨?_, ?_⟩, fun s c hc θ z hz hzρ y hy => ?_,
    fun s i j hij x hx y hy => ?_, fun s t p hne' hp => ?_, fun s t p hp => ?_, fun s p => ?_,
    fun s x y hxy => ?_, fun s x hx v => ?_, fun s p hp hp1 hp2 => ?_⟩
  · show IsSmoothFormOn I₂ (W s) (changedForm η (cs s) K φ ψ + _)
    rw [hsplit s]
    exact ((hηs.mono (hWf s)).add ((hC0 s).mono (hWF s))).add
      (isSmoothFormOn_sum _ fun i _ => (hdξs i).mono fun q hq => hq.2)
  · have hs1 : IsSmoothFormOn I₂ (W s) (changedForm η (cs s) K φ ψ) := by
      rw [hsplit s]
      exact (hηs.mono (hWf s)).add ((hC0 s).mono (hWF s))
    rw [hα]
    simp only
    rw [hs1.extDeriv_add (isSmoothFormOn_sum _ fun i _ => (hdξs i).mono fun q hq => hq.2) hq,
      extDeriv_sum_apply _ (fun i _ => (hdξs i).mono fun q (hq : q ∈ W s) => hq.2) hq, hchg s,
      extDeriv_changedForm (hF₀ s) (hWF s) (hηs.mono (hWf s)) (fun b => (hφs s b).1)
        (fun b => (hψs s b).1) (fun b => (hφs s b).2) (fun b => (hψs s b).2) hq (hdη q (hWf s hq)),
      zero_add]
    exact Finset.sum_eq_zero fun i _ => extDeriv_extDeriv_apply hne (hξ i) hq.2
  · rw [hα]
    simp only
    rw [pullback_add, Pi.add_apply, changedForm_swap hK (congrFun hηa q), Pi.add_apply,
      Finset.sum_apply, neg_add]
    refine congrArg (fun A : TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ =>
      -changedForm η (cs s) K φ ψ q + A) ?_
    have hone' : ∀ i, pullback I₂ I₂ Prod.swap (extDeriv I₂ (ξ i)) q = -extDeriv I₂ (ξ i) q :=
      fun i => by
        rw [← (hξ i).extDeriv_pullback hne (fun z _ => contMDiff_swap z)
          (fun z (hz : z.1 ≠ z.2) => Ne.symm hz) hq.2, hξs i, ← neg_one_smul ℝ (ξ i),
          Manifold.extDeriv_smul, Pi.smul_apply, neg_one_smul]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, Finset.sum_apply]
    refine (ContinuousAlternatingMap.sum_apply _ _).trans ?_
    rw [← Finset.sum_neg_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (ContinuousAlternatingMap.sum_apply _ _).symm
    exact (pullback_apply _ _ q v).symm.trans
      (congrArg (fun A : TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ => A v) (hone' i))
  · refine hα0 s _ fun i _ => hξ0 i _ (fun he => hy.2 ⟨(θ, z), ?_, he⟩)
      (Or.inr (Or.inr (Or.inr ⟨c, ⟨(θ, z), ⟨mem_univ _, mem_ball_zero_iff.2 hzρ⟩, rfl⟩, ?_⟩)))
    · exact (show ‖z‖ ≤ 2 * ρ by linarith)
    · rintro ⟨q, ⟨-, hq⟩, he⟩
      exact hy.2 ⟨q, mem_closedBall_zero_iff.1 hq, he⟩
  · refine hα0 s _ fun l _ => hξ0 l _ (fun he => ?_) ?_
    · exact Set.disjoint_left.1 (P.disjoint_nbhd hij) hx ((show x = y from he) ▸ hy)
    · by_cases hl : l = i
      · subst hl
        exact Or.inr (Or.inl fun hc => Set.disjoint_left.1 (P.disjoint_nbhd hij) (hRO _ hc) hy)
      · exact Or.inl fun hc => Set.disjoint_left.1 (P.disjoint_nbhd hl) (hRO _ hc) hx
  · have hout : ∀ i, ¬(i ∈ s ↔ i ∈ t) → extDeriv I₂ (ξ i) p = 0 := fun i hi =>
      hξ0 i p hne' (Or.inr (Or.inr (Or.inl ((hp i).resolve_left hi))))
    rw [hαp, hαp]
    congr 1
    · refine ContinuousAlternatingMap.ext fun v => ?_
      rw [changedForm_apply, changedForm_apply]
      have hz : ∀ b : Fin k × Fin 3, cs s b = cs t b ∨ (φ b p.1 = 0 ∧ φ b p.2 = 0) := fun b =>
        (hp b.1).imp (fun hiff => by simp only [cs, changedSign, hiff])
          fun ho => ⟨hφ0 b _ ho.1, hφ0 b _ ho.2⟩
      congr 1
      · refine congrArg (η p v - ·) (Finset.sum_congr rfl fun b _ => ?_)
        rcases hz b with hb | hb
        · rw [hb]
        · simp [crossWedge_apply, hb.1, hb.2]
      · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
        rcases hz b with hb | hb
        · rcases hz b' with hb' | hb'
          · rw [hb, hb']
          · simp [crossWedge_apply, hb'.2]
        · simp [crossWedge_apply, hb.1]
    · rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := s) (s₂ := t))
          fun i hi hn => hout i fun hiff => hn (Finset.mem_inter.2 ⟨hi, hiff.1 hi⟩),
        ← Finset.sum_subset (Finset.inter_subset_right (s₁ := s) (s₂ := t))
          fun i hi hn => hout i fun hiff => hn (Finset.mem_inter.2 ⟨hiff.2 hi, hi⟩)]
  · exact turnedMap_congr hD hp
  · exact turnedMap_swap h.apply_swap s p
  · show turnedMap O e r D G s (x, y) = _
    rw [turnedMap_eq_self (s := s) (p := (x, y)) fun i _ => hxy.imp (fun hb hc => hc.2 (image_mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hb))
      fun hb hc => hc.2 (image_mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hb),
      h.decomposition.apply_eq x y hxy]
  · have hxc : x ∈ F₀ s := fun hc => hx (Or.inl hc)
    have hxe : x ≠ e 0 := fun he => hx (Or.inr he)
    by_cases hin : ∃ i ∈ s, x ∈ R i
    · obtain ⟨i, hi, hxi⟩ := hin
      have hxX : x ∉ coresOn (memberTubes κ) (memberSet S {i}) :=
        hcore (b := (i, 0)) hi hxc
      have hev : (fun y => H s (x, y)) =ᶠ[𝓝 x] fun y => turnedDirection G (D.turn i) (x, y) :=
        eventually_of_mem (((P.isOpen_nbhd i).sdiff (h.standard.1.isClosed_image_closedBall
          (by linarith [h.standard.2.2.1]))).mem_nhds hxi)
          fun y hy => turnedMap_eq_turn hD hi hxi hy
      rw [hev.mfderiv_eq, turnFraming, product_eq_turn_nbhd hD hi (hRO i hxi)]
      exact hTd i x hxi hxX v
    · simp only [not_exists, not_and] at hin
      have hev : (fun y => H s (x, y)) =ᶠ[𝓝 x] fun y => G (x, y) :=
        Eventually.of_forall fun y => turnedMap_eq_self fun i hi => Or.inl (hin i hi)
      rw [hev.mfderiv_eq, turnFraming_of_eq_one
        (D.product_eq_one fun i hi hc => hin i hi (hKR i (hD ▸ hc)))]
      exact h.decomposition.mfderiv_diag x hxe v
  · -- the decompositions
    have hF2 : IsOpen (F₀ s ×ˢ F₀ s) := (hF₀ s).prod (hF₀ s)
    have hpF : p ∈ F₀ s ×ˢ F₀ s := ⟨hp1, hp2⟩
    have hpN : p ∈ N := h.decomposition.mem p hp
    have hγ : IsSmoothFormOn I₂ (F₀ s ×ˢ F₀ s) (β + C s) :=
      (h.smooth.isSmoothFormOn _).add (hC0 s)
    have hpull : (∀ y, pullback (𝓡 3) I₂ (fun y : M.carrier => (e 0, y)) (β + C s) y = 0) ∧
        (∀ x, pullback (𝓡 3) I₂ (fun x : M.carrier => (x, e 0)) (β + C s) x = 0) ∧
        ∀ x, pullback (𝓡 3) I₂ (fun x : M.carrier => (x, x)) (β + C s) x = 0 := by
      refine ⟨fun y => ?_, fun x => ?_, fun x => ?_⟩
      · rw [pullback_add, Pi.add_apply, h.decomposition.pullback_left,
          pullback_changedForm_zero_of_line (f := fun y : M.carrier => (e 0, y)) (y := y)
            (Or.inl fun u => by rw [mfderiv_prod_right]; rfl),
          Pi.zero_apply, add_zero]
      · rw [pullback_add, Pi.add_apply, h.decomposition.pullback_right,
          pullback_changedForm_zero_of_line (f := fun x : M.carrier => (x, e 0)) (y := x)
            (Or.inr fun u => by rw [mfderiv_prod_left]; rfl),
          Pi.zero_apply, add_zero]
      · rw [pullback_add, Pi.add_apply, h.decomposition.pullback_diag,
          pullback_changedForm_zero_of_diag hK x, Pi.zero_apply,
          add_zero]
    obtain ⟨hpl, hpr, hpd⟩ := hpull
    have main : ∀ V : Set (M.carrier × M.carrier), IsOpen V → p ∈ V → V ⊆ N ∩ F₀ s ×ˢ F₀ s →
        (∀ q ∈ V, q.1 ≠ e 0 → q.2 ≠ e 0 → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ (H s) q) →
        (∀ q ∈ V, q ∈ finitePairs e → directionAngle I₂ (H s) q =
          directionAngle I₂ G q + ∑ i ∈ s, extDeriv I₂ (ξ i) q) →
        ∃ (V : Set (M.carrier × M.carrier))
          (γ : (q : M.carrier × M.carrier) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
          IsOpen V ∧ p ∈ V ∧
          (∀ q ∈ V, q.1 ∉ coresOn (memberTubes κ) (memberSet S s) ∧
            q.2 ∉ coresOn (memberTubes κ) (memberSet S s)) ∧
          (∀ q ∈ V, q.1 ≠ e 0 → q.2 ≠ e 0 → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ (H s) q) ∧
          IsSmoothFormOn I₂ V γ ∧
          (∀ q ∈ V, q ∈ finitePairs e → α s q = directionAngle I₂ (H s) q + γ q) ∧
          (∀ y, (e 0, y) ∈ V → pullback (𝓡 3) I₂ (fun y : M.carrier => (e 0, y)) γ y = 0) ∧
          (∀ x, (x, e 0) ∈ V → pullback (𝓡 3) I₂ (fun x : M.carrier => (x, e 0)) γ x = 0) ∧
          ∀ x, (x, x) ∈ V → pullback (𝓡 3) I₂ (fun x : M.carrier => (x, x)) γ x = 0 := by
      intro V hV hpV hVs hVH hVe
      refine ⟨V, β + C s, hV, hpV, fun q hq => (hVs hq).2, hVH,
        hγ.mono fun q hq => (hVs hq).2, fun q hq hqf => ?_, fun y _ => hpl y, fun x _ => hpr x,
        fun x _ => hpd x⟩
      rw [hαp, hsplit s, hVe q hq hqf, Pi.add_apply, hη, Pi.add_apply, Pi.add_apply,
        h.singular_eq (hVs hq).1 hqf]
      abel
    by_cases hin : p.1 = p.2 ∧ ∃ i ∈ s, p.1 ∈ R i
    · obtain ⟨hpe, i, hi, hpi⟩ := hin
      have hpN' : p ∈ N' i := by
        have := hN'd i p.1 hpi (hcore (b := (i, 0)) hi hp1)
        rwa [show (p.1, p.1) = p from Prod.ext rfl hpe] at this
      have hev : ∀ q ∈ N' i, H s =ᶠ[𝓝 q] turnedDirection G (D.turn i) := fun q hq =>
        eventually_of_mem ((hN' i).mem_nhds hq) fun z hz =>
          turnedMap_eq_turn hD hi (hN'R i z hz).1 (hN'R i z hz).2
      refine main (N' i ∩ (N ∩ F₀ s ×ˢ F₀ s)) ((hN' i).inter (h.decomposition.isOpen.inter hF2))
        ⟨hpN', hpN, hpF⟩ inter_subset_right
        (fun q hq _ _ => (hTs i q hq.1).congr_of_eventuallyEq (hev q hq.1)) fun q hq hqf => ?_
      rw [directionAngle_congr (hev q hq.1), hξe i q hq.1 hqf.1]
      refine congrArg (_ + ·) (Finset.sum_eq_single (f := fun j => extDeriv I₂ (ξ j) q) i
        (fun j _ hj => ?_) fun hn => absurd hi hn).symm
      exact hξ0 j q hqf.1 (Or.inl fun hc => hj (hdis hc (hN'R i q hq.1).1))
    · suffices hV : ∃ V : Set (M.carrier × M.carrier), IsOpen V ∧ p ∈ V ∧ ∀ q ∈ V,
          H s q = G q ∧ (q.1 ≠ q.2 → ∀ i ∈ s, extDeriv I₂ (ξ i) q = 0) by
        obtain ⟨V, hV, hpV, hVq⟩ := hV
        have hev : ∀ q ∈ V, H s =ᶠ[𝓝 q] G := fun q hq =>
          eventually_of_mem (hV.mem_nhds hq) fun z hz => (hVq z hz).1
        refine main (V ∩ (N ∩ F₀ s ×ˢ F₀ s)) (hV.inter (h.decomposition.isOpen.inter hF2))
          ⟨hpV, hpN, hpF⟩ inter_subset_right
          (fun q hq h1 h2 => (h.decomposition.contMDiffAt q h1 h2).congr_of_eventuallyEq
            (hev q hq.1)) fun q hq hqf => ?_
        rw [directionAngle_congr (hev q hq.1), Finset.sum_eq_zero ((hVq q hq.1).2 hqf.1), add_zero]
      set B := e '' ball (0 : E₃) (r / 16)
      have hB : IsOpen B := h.standard.isOpen_image_ball (by linarith)
      have hBR : ∀ i, ∀ x ∈ B, x ∉ R i := fun i x hx hc => hc.2 (image_mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hx)
      have he0 : e 0 ∈ B := mem_image_of_mem e (mem_ball_self (by positivity))
      rcases hp with hd | h1 | h2
      · have hout : ∀ i ∈ s, p.1 ∉ P.support i := fun i hi hc =>
          hin ⟨hd, i, hi, hKR i hc⟩
        set Kc := (⋃ i ∈ s, P.support i)ᶜ
        have hKc : IsOpen Kc :=
          (isClosed_biUnion_finset fun i _ => (P.isCompact_support i).isClosed).isOpen_compl
        have hmem : ∀ x, x ∈ Kc → ∀ i ∈ s, x ∉ P.support i := fun x hx i hi hc =>
          hx (mem_biUnion hi hc)
        have hpK : p.1 ∈ Kc := fun hc => by
          obtain ⟨i, hi, hc⟩ := mem_iUnion₂.1 hc
          exact hout i hi hc
        refine ⟨Kc ×ˢ Kc, hKc.prod hKc, ⟨hpK, hd ▸ hpK⟩, fun q hq =>
          ⟨turnedMap_eq_self_of_notMem hD fun i hi => ⟨hmem _ hq.1 i hi, hmem _ hq.2 i hi⟩,
            fun hne i hi => hξ0 i q hne (Or.inr (Or.inr (Or.inl
              ⟨hmem _ hq.1 i hi, hmem _ hq.2 i hi⟩)))⟩⟩
      · refine ⟨B ×ˢ univ, hB.prod isOpen_univ, ⟨h1 ▸ he0, mem_univ _⟩, fun q hq =>
          ⟨turnedMap_eq_self fun i _ => Or.inl (hBR i _ hq.1),
            fun hne i _ => hξ0 i q hne (Or.inl (hBR i _ hq.1))⟩⟩
      · refine ⟨univ ×ˢ B, isOpen_univ.prod hB, ⟨mem_univ _, h2 ▸ he0⟩, fun q hq =>
          ⟨turnedMap_eq_self fun i _ => Or.inr (hBR i _ hq.2),
            fun hne i _ => hξ0 i q hne (Or.inr (Or.inl (hBR i _ hq.2)))⟩⟩

end Manifold3.KKT

end
