/-
The sections of the forgetful maps under relabelling and forgetting, on Deligne–Mumford data.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetLaws
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.RelabelIntegral

/-!
# Laws of the sections

Gluing a sphere at the last point commutes with relabelling the other points, so relabelling
carries sections to sections and, keeping the integrals, cotangent classes to cotangent classes.
The section at the last point does not see the order of its two points, and every section is a
right inverse of forgetting.

## Main results

* `relabelFacts_of_isDeligneMumford`: integrals and forgetting under relabelling.
* `pullback_relabel_psiClass`: relabelling permutes the cotangent classes.
* `forget_comp_sectionMap`: sections are right inverses.
* `pullback_relabel_sectionClass_last`: the class of the last section is symmetric.
-/

open Function Set AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- The extension of a product. -/
theorem extendPerm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    extendPerm (σ * τ) = extendPerm σ * extendPerm τ := by
  refine Equiv.ext fun i => ?_
  induction i using Fin.lastCases with
  | last => simp [extendPerm_last]
  | cast i => simp [extendPerm_castSucc]

/-- The extension of a transposition. -/
theorem extendPerm_swap {n : ℕ} (a b : Fin n) :
    extendPerm (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
  refine Equiv.ext fun i => ?_
  induction i using Fin.lastCases with
  | last => rw [extendPerm_last, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne'
      (Fin.castSucc_lt_last b).ne']
  | cast i => rw [extendPerm_castSucc, (Fin.castSucc_injective n).swap_apply]

/-- A permutation fixing the last point is an extension. -/
theorem exists_eq_extendPerm {m : ℕ} (τ : Equiv.Perm (Fin (m + 1)))
    (h : τ (Fin.last m) = Fin.last m) : ∃ τ₀ : Equiv.Perm (Fin m), τ = extendPerm τ₀ := by
  have hne : ∀ i : Fin m, τ i.castSucc ≠ Fin.last m := fun i hi =>
    (Fin.castSucc_lt_last i).ne (τ.injective (hi.trans h.symm))
  refine ⟨Equiv.ofBijective (fun i => (τ i.castSucc).castPred (hne i))
    (Finite.injective_iff_bijective.1 fun i j hij => Fin.castSucc_injective m
      (τ.injective (Fin.castPred_inj.1 hij))), Equiv.ext fun i => ?_⟩
  induction i using Fin.lastCases with
  | last => rw [extendPerm_last, h]
  | cast i => rw [extendPerm_castSucc, Equiv.ofBijective_apply, Fin.castSucc_castPred]

/-- The block permutation on the first block. -/
theorem blockPerm_castAdd {m k : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin k)) (i : Fin m) :
    (finSumFinEquiv.trans (finCongr rfl)).permCongr (σ.sumCongr τ) (Fin.castAdd k i) =
      Fin.castAdd k (σ i) := by
  simp [Equiv.permCongr_apply]

/-- The block permutation on the second block. -/
theorem blockPerm_natAdd {m k : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    (finSumFinEquiv.trans (finCongr rfl)).permCongr (σ.sumCongr τ) (Fin.natAdd m j) =
      Fin.natAdd m (τ j) := by
  simp [Equiv.permCongr_apply]

variable (M : ModuliIntersectionData.{1})

/-- Gluing the sphere `pt` at the last point. -/
def glueSphere (g m : ℕ) (pt : M.space 0 3) : C(M.space g (m + 1), M.space g (m + 2)) :=
  (M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl).hom.comp
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ pt))

variable {M} {g m : ℕ}

/-- Two relabellings in succession. -/
theorem relabel_hom_comp {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (M.relabel (g := g) σ).hom.comp (M.relabel (g := g) τ).hom =
      (M.relabel (g := g) (σ * τ)).hom := by
  rw [M.relabel_mul]
  rfl

/-- A section is the gluing of a sphere between two relabellings. -/
theorem sectionMap_eq (i : Fin (m + 1)) (pt : M.space 0 3) :
    sectionMap M (g := g) i pt =
      (M.relabel (g := g) (extendPerm (Equiv.swap i (Fin.last m)))).hom.comp
        ((glueSphere M g m pt).comp (M.relabel (g := g) (Equiv.swap i (Fin.last m))).hom) := by
  rw [extendPerm_swap]
  rfl

variable [Subsingleton (M.space 0 3)]

/-- Gluing the sphere commutes with relabelling the other points. -/
theorem glueSphere_comp_relabel (pt : M.space 0 3) (τ₀ : Equiv.Perm (Fin m)) :
    (glueSphere M g m pt).comp (M.relabel (g := g) (extendPerm τ₀)).hom =
      (M.relabel (g := g) (extendPerm (extendPerm τ₀))).hom.comp (glueSphere M g m pt) := by
  have key := M.relabel_glueSep (g := g) (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (n := m + 2)
    (Nat.add_zero g) rfl τ₀ 1
  have hperm : (finSumFinEquiv.trans (finCongr rfl)).permCongr
      (τ₀.sumCongr (1 : Equiv.Perm (Fin 2))) = extendPerm (extendPerm τ₀) := by
    refine Equiv.ext fun i => ?_
    induction i using Fin.addCases with
    | left i =>
      rw [blockPerm_castAdd, show (Fin.castAdd 2 i : Fin (m + 2)) = i.castSucc.castSucc from rfl,
        extendPerm_castSucc, extendPerm_castSucc]
      rfl
    | right j =>
      rw [blockPerm_natAdd, Equiv.Perm.one_apply]
      fin_cases j
      · refine Eq.trans ?_ (congrArg (extendPerm (extendPerm τ₀))
          (show (Fin.last m).castSucc = Fin.natAdd m (⟨0, _⟩ : Fin 2) from Fin.ext (by simp)))
        rw [extendPerm_castSucc, extendPerm_last]
        exact Fin.ext (by simp)
      · refine Eq.trans ?_ (congrArg (extendPerm (extendPerm τ₀))
          (show Fin.last (m + 1) = Fin.natAdd m (⟨1, _⟩ : Fin 2) from Fin.ext (by simp)))
        rw [extendPerm_last]
        exact Fin.ext (by simp)
  rw [hperm] at key
  refine ContinuousMap.ext fun x => ?_
  refine Eq.trans ?_ (DFunLike.congr_fun (congrArg TopCat.Hom.hom key) (x, pt))
  exact congrArg (M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl)
    (Prod.ext rfl (Subsingleton.elim _ _))

/-- The section at the last point does not see the order of its two points. -/
theorem relabel_swap_comp_sectionMap_last (pt : M.space 0 3) :
    (M.relabel (g := g) (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))).hom.comp
      (sectionMap M (Fin.last m) pt) = sectionMap M (g := g) (Fin.last m) pt := by
  have key := M.relabel_glueSep (g := g) (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (n := m + 2)
    (Nat.add_zero g) rfl 1 (Equiv.swap 0 1)
  have hperm : (finSumFinEquiv.trans (finCongr rfl)).permCongr
      ((1 : Equiv.Perm (Fin m)).sumCongr (Equiv.swap (0 : Fin 2) 1)) =
        Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) := by
    refine Equiv.ext fun i => ?_
    induction i using Fin.addCases with
    | left i =>
      rw [blockPerm_castAdd, Equiv.Perm.one_apply, Equiv.swap_apply_of_ne_of_ne
        (Fin.ne_of_lt (show (Fin.castAdd 2 i : Fin (m + 2)).val < _ by simp))
        (Fin.ne_of_lt (show (Fin.castAdd 2 i : Fin (m + 2)).val < _ by simp))]
    | right j =>
      rw [blockPerm_natAdd]
      fin_cases j
      · refine Eq.trans ?_ (congrArg (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))
          (show (Fin.last m).castSucc = Fin.natAdd m (⟨0, _⟩ : Fin 2) from Fin.ext (by simp)))
        rw [Equiv.swap_apply_left]
        exact Fin.ext (by simp)
      · refine Eq.trans ?_ (congrArg (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))
          (show Fin.last (m + 1) = Fin.natAdd m (⟨1, _⟩ : Fin 2) from Fin.ext (by simp)))
        rw [Equiv.swap_apply_right]
        exact Fin.ext (by simp)
  rw [hperm] at key
  rw [sectionMap_eq, Equiv.swap_self, ← Equiv.Perm.one_def,
    show extendPerm (1 : Equiv.Perm (Fin (m + 1))) = 1 by
      simp [extendPerm, Equiv.Perm.one_def],
    M.relabel_one, M.relabel_one]
  refine ContinuousMap.ext fun x => ?_
  refine (DFunLike.congr_fun (congrArg TopCat.Hom.hom key) (x, pt)).symm.trans ?_
  refine congrArg (M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl)
    (Prod.ext ?_ (Subsingleton.elim _ _))
  show (M.relabel (g := g) _) x = x
  rw [Equiv.Perm.sumCongr_one, show finSumFinEquiv.permCongr (1 : Equiv.Perm (Fin m ⊕ Fin 1)) = 1
    from Equiv.ext fun y => by simp [Equiv.permCongr_apply], M.relabel_one]
  rfl

/-- **Relabelling carries sections to sections.** -/
theorem relabel_comp_sectionMap (σ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1))
    (pt : M.space 0 3) :
    (M.relabel (g := g) (extendPerm σ)).hom.comp (sectionMap M i pt) =
      (sectionMap M (σ i) pt).comp (M.relabel (g := g) σ).hom := by
  obtain ⟨τ₀, hτ⟩ := exists_eq_extendPerm
    (Equiv.swap (σ i) (Fin.last m) * σ * Equiv.swap i (Fin.last m))
    (by simp [Equiv.swap_apply_right, Equiv.swap_apply_left])
  have hsplit : Equiv.swap (σ i) (Fin.last m) * σ = extendPerm τ₀ * Equiv.swap i (Fin.last m) := by
    rw [← hτ, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hE : extendPerm σ * extendPerm (Equiv.swap i (Fin.last m)) =
      extendPerm (Equiv.swap (σ i) (Fin.last m)) * extendPerm (extendPerm τ₀) := by
    rw [← extendPerm_mul, ← extendPerm_mul, ← hτ]
    simp [← mul_assoc]
  rw [sectionMap_eq, sectionMap_eq, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
    relabel_hom_comp (Equiv.swap (σ i) (Fin.last m)) σ, hsplit,
    ← relabel_hom_comp (extendPerm τ₀), ← ContinuousMap.comp_assoc (glueSphere M g m pt),
    glueSphere_comp_relabel, ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc,
    ← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc,
    relabel_hom_comp, relabel_hom_comp, hE]

omit [Subsingleton (M.space 0 3)] in
/-- Pulling back along a relabelling and then along its inverse. -/
theorem pullback_relabel_inv {n : ℕ} (τ : Equiv.Perm (Fin n))
    (x : ComplexCohomology (M.space g n)) :
    ComplexCohomology.pullback (M.relabel (g := g) τ).hom
      (ComplexCohomology.pullback (M.relabel (g := g) τ⁻¹).hom x) = x := by
  rw [singularCohomologyRingMap_map, relabel_hom_comp, inv_mul_cancel, M.relabel_one,
    TopCat.hom_id, singularCohomologyRingMap_id]
  rfl

/-- **Relabelling permutes the cotangent classes**, as it keeps the integrals. -/
theorem pullback_relabel_psiClass (hM : M.IsDeligneMumford) (hR : RelabelFacts M)
    (hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
      (∀ c, M.integral g n (a * c) = 0) → a = 0)
    (pt : M.space 0 3) {n : ℕ} (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (M.psiClass i) =
      M.psiClass (σ.symm i) := by
  obtain _ | m := n
  · exact i.elim0
  obtain ⟨D, hD, hψ⟩ := exists_sectionClass hM h i pt
  obtain ⟨D', hD', hψ'⟩ := exists_sectionClass hM h (σ.symm i) pt
  have hcomm := relabel_comp_sectionMap (g := g) σ (σ.symm i) pt
  rw [Equiv.apply_symm_apply] at hcomm
  have heq : D' = ComplexCohomology.pullback (M.relabel (g := g) (extendPerm σ)).hom D := by
    refine IsPushforward.unique (hpair g (m + 2) (by omega)) hD' fun c => ?_
    conv_lhs => rw [← pullback_relabel_inv (extendPerm σ) c, ← map_mul,
      hR.integral_relabel g (m + 2) (by omega), hD, one_mul,
      ← hR.integral_relabel g (m + 1) h σ, singularCohomologyRingMap_map, ← hcomm,
      ← singularCohomologyRingMap_map, pullback_relabel_inv]
    rw [one_mul]
  rw [hψ, hψ', heq, map_neg, singularCohomologyRingMap_map, singularCohomologyRingMap_map, hcomm]

/-- **The class of the last section is symmetric in its two points.** -/
theorem pullback_relabel_sectionClass_last (hR : RelabelFacts M) (h : 2 < 2 * g + (m + 1))
    (hpair : ∀ a : ComplexCohomology (M.space g (m + 2)),
      (∀ c, M.integral g (m + 2) (a * c) = 0) → a = 0)
    (pt : M.space 0 3) {D : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M (Fin.last m) pt) (M.integral g (m + 1)) (M.integral g (m + 2))
      1 D) :
    ComplexCohomology.pullback
      (M.relabel (g := g) (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))).hom D = D := by
  refine IsPushforward.unique hpair (fun c => ?_) hD
  conv_lhs => rw [← pullback_relabel_inv
    (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))) c, ← map_mul,
    hR.integral_relabel g (m + 2) (by omega), hD, Equiv.swap_inv, singularCohomologyRingMap_map,
    relabel_swap_comp_sectionMap_last]

omit [Subsingleton (M.space 0 3)] in
/-- Forgetting commutes with relabelling the points which stay. -/
theorem forget_comp_relabel_extendPerm (hM : M.IsDeligneMumford) {n : ℕ} (h : 2 < 2 * g + n)
    (σ : Equiv.Perm (Fin n)) :
    (M.forget h).comp (M.relabel (g := g) (extendPerm σ)).hom =
      (M.relabel (g := g) σ).hom.comp (M.forget h) := by
  obtain ⟨e, hr, -, -, hf, -⟩ := exists_moduliHomeomorph hM
  refine ContinuousMap.ext fun x => (e g n).injective ?_
  show e g n (M.forget h (M.relabel (extendPerm σ) x)) = e g n (M.relabel σ (M.forget h x))
  rw [hf, hr, hr, hf, forgetClass_relabelMap_extendPerm]

omit [Subsingleton (M.space 0 3)] in
/-- **Integrals and forgetting under relabelling.** -/
theorem relabelFacts_of_isDeligneMumford (hM : M.IsDeligneMumford) : RelabelFacts M where
  integral_relabel _ _ h σ x := integral_pullback_relabel hM h σ x
  forget_relabel _ _ h σ := forget_comp_relabel_extendPerm hM h σ

/-- **Sections are right inverses of forgetting.** -/
theorem forget_comp_sectionMap (hM : M.IsDeligneMumford)
    (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3) :
    (M.forget h).comp (sectionMap M i pt) = ContinuousMap.id _ := by
  obtain ⟨B, hB, hBc, hB0⟩ := exists_threePointedSphere
  obtain ⟨e, hr, hs, -, hf, -⟩ := exists_moduliHomeomorph hM
  refine ContinuousMap.ext fun x => (e g (m + 1)).injective ?_
  rw [sectionMap_eq]
  show e g (m + 1) (M.forget h (M.relabel (extendPerm (Equiv.swap i (Fin.last m)))
    (M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl
      (M.relabel (Equiv.swap i (Fin.last m)) x, pt)))) = e g (m + 1) x
  rw [hf, hr, hs, forgetClass_relabelMap_extendPerm, Subsingleton.elim pt ((e 0 3).symm (.mk B)),
    Homeomorph.apply_symm_apply]
  obtain ⟨C, hC⟩ := exists_mk_eq (e g (m + 1) (M.relabel (Equiv.swap i (Fin.last m)) x))
  rw [← hC, forgetClass_glueSepMap_sphere h C hB hBc hB0, hC, hr, ← relabelMap_mul,
    Equiv.swap_mul_self, relabelMap_one]

end StableMappingClass.Recon
