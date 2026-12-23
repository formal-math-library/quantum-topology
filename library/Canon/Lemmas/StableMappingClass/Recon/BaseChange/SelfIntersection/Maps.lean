/-
A sphere or two spheres inserted in a node.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetSquare
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.PsiGluing
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Calculus

/-!
# Spheres in a node

A separating node with a sphere carrying a new point in it is glued with the new point on either
side.  A non-separating node with two such spheres is a chain of three nodes; cutting between the
spheres gives a curve with two branches and two new points, a composite of two sections, which
forgets to the curve it comes from.

Route: both sides of each equation are presented by the curve and the spheres, up to regrouping
them and the symmetry of the three-pointed sphere.

## Main definitions

* `StableMappingClass.Recon.middleSphere`: the sphere in a separating node.
* `StableMappingClass.Recon.loopGlue`, `middleCut`, `doubleSphere`: gluing two branches which
  come before the two new points, the cut between the spheres, and the two spheres in a
  non-separating node.

## Main results

* `glueSepRight_comp_sectionMap`, `forget_comp_middleSphere`.
* `forget_forget_comp_middleCut`, `forget_forget_comp_doubleSphere`.
-/

open Function Set Topology AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g g' g₁ g₂ m n n₁ n₂ : ℕ}

section Surfaces

variable {X Y X' Y' : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  [TopologicalSpace X'] [ChartedSpace ℂ X'] [RiemannSurface X']
  [TopologicalSpace Y'] [ChartedSpace ℂ Y'] [RiemannSurface Y']

/-- Biholomorphisms of the summands give one of the disjoint unions. -/
theorem exists_biholomorph_sumCongr (a : RiemannSurface.Biholomorph X X')
    (b : RiemannSurface.Biholomorph Y Y') :
    ∃ f : RiemannSurface.Biholomorph (X ⊕ Y) (X' ⊕ Y'),
      ⇑f.toEquiv = Sum.map a.toEquiv b.toEquiv :=
  exists_biholomorph_of_bijective
    (mdifferentiable_sumElim
      (((ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero).comp a.mdifferentiable_toFun)
      (((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero).comp b.mdifferentiable_toFun))
    ((biholHomeomorph a).sumCongr (biholHomeomorph b)).isOpenEmbedding
    (a.toEquiv.sumCongr b.toEquiv).bijective

/-- **The symmetry of the three-pointed sphere**: every permutation of its points comes from a
biholomorphism. -/
theorem exists_biholomorph_mark_perm (S : StableNodalCurve 0 3) (σ : Equiv.Perm (Fin 3)) :
    ∃ φ : RiemannSurface.Biholomorph S.carrier S.carrier,
      ∀ j, φ.toEquiv (S.mark j) = S.mark (σ j) := by
  have := subsingleton_moduli_zero_three
  obtain ⟨D, -, hD⟩ := exists_presented_relabelMap (isPresented_self S) σ
  obtain ⟨φ, -, hφ⟩ := hD.of_mk_eq (Subsingleton.elim _ (StableNodalCurve.Moduli.mk S))
  exact ⟨φ, fun j => (congrArg (fun k => φ.toEquiv (S.mark k))
    (σ.symm_apply_apply j).symm).trans (hφ (σ j)).symm⟩

/-- The marks of two branches and two new points after those of a curve. -/
def liftMarks (c : Fin n → X) (u v a b : X) : Fin (n + 4) → X :=
  Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc c u) v) a) b

/-- The branches go to the last labels and the new points take their places. -/
theorem exists_presented_loop {D : StableNodalCurve g' (n + 4)} {P : Set (Sym2 X)}
    {c : Fin n → X} {u v a b : X} (hD : IsPresented D P (liftMarks c u v a b))
    (h : g' + 1 = g) :
    ∃ R, glueNonsepMap (n := n + 2) h (relabelMap g' (pairExchange n) (.mk D)) = .mk R ∧
      IsPresented R (P ∪ {s(u, v)}) (Fin.snoc (Fin.snoc c a) b) := by
  obtain ⟨D', k₁, p₁⟩ := exists_presented_relabelMap hD (pairExchange n)
  obtain ⟨R, k₂, p₂⟩ := exists_presented_glueNonsepMap (n := n + 2) p₁ h
  refine ⟨R, k₁ ▸ k₂, ?_⟩
  have e : ∀ (x y : Fin (n + 4)), pairExchange n y = x → (pairExchange n).symm x = y :=
    fun x y hxy => by rw [← hxy, Equiv.symm_apply_apply]
  have e₁ : (pairExchange n).symm (Fin.last (n + 2)).castSucc =
      (Fin.last n).castSucc.castSucc.castSucc :=
    e _ _ (by simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff])
  have e₂ : (pairExchange n).symm (Fin.last (n + 3)) = (Fin.last (n + 1)).castSucc.castSucc :=
    e _ _ (by simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff])
  have e₃ : (pairExchange n).symm (Fin.last n).castSucc.castSucc.castSucc =
      (Fin.last (n + 2)).castSucc :=
    e _ _ (by simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff])
  have e₄ : (pairExchange n).symm (Fin.last (n + 1)).castSucc.castSucc = Fin.last (n + 3) :=
    e _ _ (by simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff])
  have e₅ : ∀ j : Fin n, (pairExchange n).symm j.castSucc.castSucc.castSucc.castSucc =
      j.castSucc.castSucc.castSucc.castSucc := fun j =>
    e _ _ (symm_swap_mul_swap_apply (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)))
  obtain ⟨f, hf, hm⟩ := p₂
  refine ⟨f, ?_, fun j => (hm j).trans (congrArg f.toEquiv ?_)⟩
  · rw [← hf, e₁, e₂]
    simp [liftMarks]
  · dsimp only
    induction j using Fin.lastCases with
    | last => rw [e₄]; simp [liftMarks]
    | cast j =>
      induction j using Fin.lastCases with
      | last => rw [e₃]; simp [liftMarks]
      | cast j => rw [e₅]; simp [liftMarks]

/-- Two sections at one curve, presented. -/
theorem exists_presented_two_sections {C : StableNodalCurve g' (m + 1)}
    {S : StableNodalCurve 0 3} (hS : S.nodePairs = ∅) (i : Fin (m + 1)) (j : Fin (m + 2)) :
    ∃ D, moduliSection g' (m := m + 1) j (.mk S) (moduliSection g' i (.mk S) (.mk C)) = .mk D ∧
      IsPresented D (Sym2.map (fun x => Sum.inl (Sum.inl x)) '' C.nodePairs ∪
          {s(Sum.inl (Sum.inl (C.mark i)), Sum.inl (Sum.inr (S.mark 2)))} ∪
          {s(Sum.inl (update (Fin.snoc (fun k => Sum.inl (C.mark k)) (Sum.inr (S.mark 1)) :
              Fin (m + 2) → C.carrier ⊕ S.carrier) i.castSucc (Sum.inr (S.mark 0)) j),
            Sum.inr (S.mark 2))})
        (update (Fin.snoc (fun k => Sum.inl
            (update (Fin.snoc (fun k => Sum.inl (C.mark k)) (Sum.inr (S.mark 1)) :
              Fin (m + 2) → C.carrier ⊕ S.carrier) i.castSucc (Sum.inr (S.mark 0)) k))
            (Sum.inr (S.mark 1)) : Fin (m + 3) → (C.carrier ⊕ S.carrier) ⊕ S.carrier)
          j.castSucc (Sum.inr (S.mark 0))) := by
  obtain ⟨D₁, k₁, p₁⟩ :=
    exists_presented_moduliSection (isPresented_self C) (isPresented_self S) i
  obtain ⟨D₂, k₂, p₂⟩ := exists_presented_moduliSection (m := m + 1) p₁ (isPresented_self S) j
  refine ⟨D₂, k₁ ▸ k₂, ?_⟩
  simpa only [hS, image_empty, union_empty, image_union, image_singleton, ← image_comp, comp_def,
    Sym2.map_map, Sym2.map_mk] using p₂

end Surfaces

section Lifts

variable {C : StableNodalCurve g' (n + 2)} {S : StableNodalCurve 0 3} (hS : S.nodePairs = ∅)
include hS

/-- **The cut between the spheres**, presented. -/
theorem exists_presented_lift_middle :
    ∃ D, moduliSection g' (m := n + 2) (Fin.last (n + 1)).castSucc (.mk S)
        (moduliSection g' (m := n + 1) (Fin.last n).castSucc (.mk S) (.mk C)) = .mk D ∧
      IsPresented D
        (Sym2.map (fun x => Sum.inl (Sum.inl x)) '' C.nodePairs ∪
          {s(Sum.inl (Sum.inl (C.mark (Fin.last n).castSucc)), Sum.inl (Sum.inr (S.mark 2))),
            s(Sum.inl (Sum.inl (C.mark (Fin.last (n + 1)))), Sum.inr (S.mark 2))})
        (liftMarks (fun k => Sum.inl (Sum.inl (C.mark k.castSucc.castSucc)))
          (Sum.inl (Sum.inr (S.mark 0))) (Sum.inr (S.mark 0)) (Sum.inl (Sum.inr (S.mark 1)))
          (Sum.inr (S.mark 1))) := by
  obtain ⟨D, k₁, e, he, hm⟩ := exists_presented_two_sections (C := C) hS (Fin.last n).castSucc
    (Fin.last (n + 1)).castSucc
  refine ⟨D, k₁, e, ?_, fun j => (hm j).trans (congrArg e.toEquiv ?_)⟩
  · rw [← he]
    congr 1
    simp [Fin.ext_iff, pair_comm]
  · induction j using Fin.lastCases with
    | last => simp [update_apply, Fin.ext_iff, liftMarks]
    | cast j =>
      induction j using Fin.lastCases with
      | last => simp [update_apply, Fin.ext_iff, liftMarks]
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp [update_apply, Fin.ext_iff, liftMarks]
        | cast j =>
          induction j using Fin.lastCases with
          | last => simp [update_apply, Fin.ext_iff, liftMarks]
          | cast j =>
            have := j.isLt
            simp [update_apply, Fin.ext_iff, liftMarks, this.ne, (show (j : ℕ) ≠ n + 1 by omega)]

end Lifts

/-- **A sphere in a separating node glued from either side.** -/
theorem glueSepMap_moduliSection_last (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (hl : n₁ + 1 + n₂ = n + 1) (hr : n₁ + (n₂ + 1) = n + 1) (q : StableNodalCurve.Moduli 0 3)
    (x : StableNodalCurve.Moduli g₁ (n₁ + 1)) (y : StableNodalCurve.Moduli g₂ (n₂ + 1)) :
    glueSepMap h hr (x, relabelMap g₂ (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))
        (moduliSection g₂ (Fin.last n₂) q y)) =
      relabelMap g (Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last n))⁻¹
        (glueSepMap h hl (relabelMap g₁ (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))
          (moduliSection g₁ (Fin.last n₁) q x), y)) := by
  obtain ⟨S, hS, -, -⟩ := exists_threePointedSphere
  have := subsingleton_moduli_zero_three
  obtain rfl := Subsingleton.elim q (.mk S)
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  set c : Equiv.Perm (Fin (n + 1)) := Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last n) with hc
  obtain ⟨B₁, k₁, p₁⟩ :=
    exists_presented_moduliSection (isPresented_self B) (isPresented_self S) (Fin.last n₂)
  obtain ⟨B₂, k₂, p₂⟩ := exists_presented_relabelMap p₁
    (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))
  obtain ⟨R, k₃, p₃⟩ := exists_presented_glueSepMap (isPresented_self A) p₂ h hr
  obtain ⟨A₁, k₄, p₄⟩ :=
    exists_presented_moduliSection (isPresented_self A) (isPresented_self S) (Fin.last n₁)
  obtain ⟨A₂, k₅, p₅⟩ := exists_presented_relabelMap p₄
    (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))
  obtain ⟨L₁, k₆, p₆⟩ := exists_presented_glueSepMap p₅ (isPresented_self B) h hl
  obtain ⟨L, k₇, p₇⟩ := exists_presented_relabelMap p₆ c⁻¹
  rw [k₁, k₂, k₃, k₄, k₅, k₆, k₇]
  obtain ⟨φ, hφ⟩ := exists_biholomorph_mark_perm S (Equiv.swap 0 2)
  obtain ⟨u, hu⟩ := exists_biholomorph_sumCongr (biholRefl B.carrier) φ
  obtain ⟨f, hf⟩ := exists_biholomorph_sumCongr (biholRefl A.carrier) u
  obtain ⟨a, ha⟩ := exists_biholomorph_sumAssoc A.carrier B.carrier S.carrier
  obtain ⟨s, hs⟩ := exists_biholomorph_sumRightComm A.carrier S.carrier B.carrier
  have h0 : φ.toEquiv (S.mark 0) = S.mark 2 := hφ 0
  have h1 : φ.toEquiv (S.mark 1) = S.mark 1 := hφ 1
  have h2 : φ.toEquiv (S.mark 2) = S.mark 0 := hφ 2
  refine (p₃.map f).mk_eq ((p₇.map s).map a) ?_ fun j => ?_
  · simp [hS, hf, hu, ha, hs, h0, h2, biholRefl, update_apply, Equiv.swap_apply_right,
      ← image_comp, comp_def, Sym2.map_map, image_union, image_insert_eq,
      Sym2.eq_swap]
    grind
  · simp only [Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_swap]
    induction j using Fin.lastCases with
    | last =>
      rw [hc, Fin.cycleIcc_of_last (Fin.le_last _),
        show finSumFinEquiv.symm (Fin.cast hl.symm (⟨n₁, by omega⟩ : Fin (n + 1))) =
          Sum.inl (Fin.last n₁) by rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp),
        show finSumFinEquiv.symm (Fin.cast hr.symm (Fin.last n)) = Sum.inr (Fin.last n₂) by
          rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp)]
      simp [hf, hu, ha, hs, h1, biholRefl, update_apply, Fin.ext_iff]
    | cast j =>
      have hv := cycleIcc_apply_val (⟨n₁, by omega⟩ : Fin (n + 1)) (Fin.last n)
        j.castSucc (Fin.castSucc_lt_last j)
      rw [← hc] at hv
      obtain ⟨j, rfl⟩ : ∃ j', Fin.cast h' j' = j := ⟨Fin.cast h'.symm j, Fin.ext rfl⟩
      induction j using Fin.addCases with
      | left k =>
        rw [show finSumFinEquiv.symm (Fin.cast hl.symm
            (c (Fin.cast h' (Fin.castAdd n₂ k)).castSucc)) = Sum.inl k.castSucc by
          rw [Equiv.symm_apply_eq]; ext; simp at hv ⊢; omega,
          show finSumFinEquiv.symm (Fin.cast hr.symm (Fin.cast h' (Fin.castAdd n₂ k)).castSucc) =
            Sum.inl k by rw [Equiv.symm_apply_eq]; ext; simp]
        have := k.isLt
        simp [hf, ha, hs, biholRefl, update_apply, Fin.ext_iff, Equiv.swap_apply_def, this.ne,
          (show (k : ℕ) ≠ n₁ + 1 by omega)]
      | right k =>
        rw [show finSumFinEquiv.symm (Fin.cast hl.symm
            (c (Fin.cast h' (Fin.natAdd n₁ k)).castSucc)) = Sum.inr k by
          rw [Equiv.symm_apply_eq]; ext; simp at hv ⊢; omega,
          show finSumFinEquiv.symm (Fin.cast hr.symm (Fin.cast h' (Fin.natAdd n₁ k)).castSucc) =
            Sum.inr k.castSucc by rw [Equiv.symm_apply_eq]; ext; simp]
        have := k.isLt
        simp [hf, hu, ha, hs, biholRefl, update_apply, Fin.ext_iff, Equiv.swap_apply_def, this.ne,
          (show (k : ℕ) ≠ n₂ + 1 by omega)]

/-- The exchange of the pairs is two moves of a new point past the branches. -/
theorem pairExchange_eq_mul_extendPerm (n : ℕ) :
    (pairExchange n : Equiv.Perm (Fin (n + 4))) =
      Fin.cycleIcc (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 3)) *
        extendPerm (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))) := by
  refine Equiv.ext fun j => Fin.ext ?_
  rw [Equiv.Perm.mul_apply]
  induction j using Fin.lastCases with
  | last =>
    rw [extendPerm_last, Fin.cycleIcc_of_last (Fin.le_last _)]
    simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff]
  | cast j =>
    rw [extendPerm_castSucc, cycleIcc_apply_val _ _ _ (Fin.castSucc_lt_last _), Fin.val_castSucc]
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.cycleIcc_of_last (Fin.le_last _)]
      simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff]
    | cast j =>
      rw [cycleIcc_apply_val _ _ _ (Fin.castSucc_lt_last _)]
      have := j.isLt
      simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs at * <;> simp_all <;> omega

section Data

variable (M : ModuliIntersectionData.{1})

/-- **The sphere in a separating node**, with the new point on it. -/
def middleSphere (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (pt : M.space 0 3) :
    C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g (n + 1)) :=
  (glueSepLeft M h h').comp ((sectionMap M (Fin.last n₁) pt).prodMap (ContinuousMap.id _))

/-- Non-separating gluing of the two branches labelled before two new points. -/
def loopGlue (h : g' + 1 = g) : C(M.space g' (n + 4), M.space g (n + 2)) :=
  (M.glueNonsep (n := n + 2) h).hom.comp (M.relabel (g := g') (pairExchange n)).hom

/-- **The cut between two spheres** inserted between the branches of a curve. -/
def middleCut (pt : M.space 0 3) : C(M.space g' (n + 2), M.space g' (n + 4)) :=
  (sectionMap M (m := n + 2) (Fin.last (n + 1)).castSucc pt).comp
    (sectionMap M (m := n + 1) (Fin.last n).castSucc pt)

/-- **Two spheres in a non-separating node**, with the new points on them. -/
def doubleSphere (h : g' + 1 = g) (pt : M.space 0 3) :
    C(M.space g' (n + 2), M.space g (n + 2)) :=
  (loopGlue M h).comp (middleCut M pt)

variable {M}

/-- **The sphere glued from the other side.** -/
theorem glueSepRight_comp_sectionMap (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (pt : M.space 0 3) :
    (glueSepRight M h h').comp
        ((ContinuousMap.id _).prodMap (sectionMap M (Fin.last n₂) pt)) =
      middleSphere M h h' pt := by
  obtain ⟨e, hr, hs, -, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  refine ContinuousMap.ext fun ⟨x, y⟩ => (e g (n + 1)).injective ?_
  show e g (n + 1) (M.glueSep (g₁ := g₁) (n₁ := n₁) (g₂ := g₂) (n₂ := n₂ + 1) (n := n + 1) h
      (by omega) (x, M.relabel _ (sectionMap M _ pt y))) =
    e g (n + 1) (M.relabel _ (M.glueSep (g₁ := g₁) (n₁ := n₁ + 1) (g₂ := g₂) (n₂ := n₂)
      (n := n + 1) h (by omega) (M.relabel _ (sectionMap M _ pt x), y)))
  rw [hs, hr, hsec, hr, hs, hr, hsec]
  exact glueSepMap_moduliSection_last h h' (by omega) (by omega) _ _ _

/-- **Forgetting the sphere gives the gluing back.** -/
theorem forget_comp_middleSphere (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (hs : 2 < 2 * g + n) (hs₁ : 2 < 2 * g₁ + (n₁ + 1)) (pt : M.space 0 3) :
    (M.forget hs).comp (middleSphere M h h' pt) = (M.glueSep h h').hom := by
  have := subsingleton_space_zero_three hM
  refine ContinuousMap.ext fun ⟨x, y⟩ => ?_
  refine (DFunLike.congr_fun (forget_comp_glueSepLeft M hM h h' hs hs₁)
    (sectionMap M (Fin.last n₁) pt x, y)).trans ?_
  exact congrArg (M.glueSep h h')
    (Prod.ext (DFunLike.congr_fun (forget_comp_sectionMap hM hs₁ _ pt) x) rfl)

/-- **Forgetting both new points undoes the cut.** -/
theorem forget_forget_comp_middleCut (hM : M.IsDeligneMumford) (hs' : 2 < 2 * g' + (n + 2))
    (pt : M.space 0 3) :
    (M.forget hs').comp ((M.forget (show 2 < 2 * g' + (n + 3) by omega)).comp
      (middleCut M pt)) = ContinuousMap.id _ := by
  have := subsingleton_space_zero_three hM
  have hs'' : 2 < 2 * g' + (n + 2 + 1) := by omega
  exact ContinuousMap.ext fun x => (congrArg (M.forget hs')
    (DFunLike.congr_fun (forget_comp_sectionMap hM hs'' _ pt) _)).trans
      (DFunLike.congr_fun (forget_comp_sectionMap hM hs' _ pt) x)

/-- **Forgetting both new points of the two spheres gives the gluing back.** -/
theorem forget_forget_comp_doubleSphere (hM : M.IsDeligneMumford) (h : g' + 1 = g)
    (hs : 2 < 2 * g + n) (hs' : 2 < 2 * g' + (n + 2)) (pt : M.space 0 3) :
    (M.forget hs).comp ((M.forget (show 2 < 2 * g + (n + 1) by omega)).comp
      (doubleSphere M h pt)) = (M.glueNonsep (n := n) h).hom := by
  have := subsingleton_space_zero_three hM
  have key : (M.forget (show 2 < 2 * g + (n + 1) by omega)).comp (loopGlue M (n := n) h) =
      (glueNonsepNew M h).comp (M.forget (show 2 < 2 * g' + (n + 3) by omega)) := by
    have hl : loopGlue M (n := n) h = (glueNonsepNew M (n := n + 1) h).comp (M.relabel (g := g')
        (extendPerm (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))))).hom := by
      rw [loopGlue, glueNonsepNew, ContinuousMap.comp_assoc, relabel_hom_comp,
        ← pairExchange_eq_mul_extendPerm]
    rw [hl, ← ContinuousMap.comp_assoc, forget_comp_glueNonsepNew M hM h _ (by omega),
      ContinuousMap.comp_assoc, forget_comp_relabel_extendPerm hM (by omega)]
    rfl
  refine ContinuousMap.ext fun x => ?_
  refine (congrArg (M.forget hs) (DFunLike.congr_fun key (middleCut M pt x))).trans ?_
  refine (DFunLike.congr_fun (forget_comp_glueNonsepNew M hM h hs hs') _).trans ?_
  exact congrArg (M.glueNonsep h)
    (DFunLike.congr_fun (forget_forget_comp_middleCut hM hs' pt) x)

end Data

end StableMappingClass.Recon
