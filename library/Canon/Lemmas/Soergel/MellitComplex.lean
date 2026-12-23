import Canon.Lemmas.Supplements.Mellit.AlternatingMaps
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.MellitEvaluation

/-!
# Mellit's homology without the last variable

On a complex of modules over `R ⊗_{R^S} R` every element is balanced. The values of an alternating
map on the basis `e_1, …, e_{n-1}` of `V` are then arbitrary, so Mellit's Hochschild cohomology is
the Hochschild cohomology of the same complex with the last variable forgotten, and the same holds
for the triply graded homology.

## Main results

* `Soergel.BimoduleComplex.mellitHochschildCohomologyEquiv`: on a complex of modules over
  `R ⊗_{R^S} R`, Mellit's Hochschild cohomology is the Hochschild cohomology with respect to all
  the variables but the last one.
* `Soergel.mellitHHHEquiv`: the same for Mellit's triply graded homology.
* `Soergel.mellitHHH_subsingleton_of_neg`, `Soergel.mellitHHH_subsingleton_of_gt`: on every
  complex Mellit's homology lives in the Hochschild degrees from `0` to `n - 1`.
-/

namespace Soergel

open Supplements

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

variable (M : BimoduleComplex k n)
  (hM : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f)

/-- The cochains on `V` as the Koszul cochains of the complex with the last variable forgotten:
a cochain is sent to its values on the increasing tuples of basis vectors. -/
noncomputable def mellitCochainEquiv : M.MellitCochains ≃ₗ[k]
    (Finset (Fin (n - 1)) → (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))).carrier) :=
  LinearEquiv.ofBijective M.mellitEval ⟨M.mellitEval_injective, M.mellitEval_surjective hM⟩

/-- The Koszul differential of all the variables but the last one is the differential of the
cochains on `V`. -/
theorem koszulD_mellitCochainEquiv (φ : M.MellitCochains) :
    (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))).koszulD ((M.mellitCochainEquiv hM) φ) =
      (M.mellitCochainEquiv hM) (M.mellitD φ) := by
  funext I
  exact (koszulD_apply (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))) (M.mellitEval φ) I).trans
    (M.mellitEval_mellitD_apply φ I).symm

/-- The cochains on `V` of given degrees correspond to the Koszul cochains of the same degrees. -/
theorem map_mellitCochain (a j b : ℤ) :
    (M.mellitCochain a j b).map (M.mellitCochainEquiv hM).toLinearMap =
      (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))).hochschildCochain a j b := by
  have key := fun φ => M.mellitEval_mem_hochschildCochain_iff φ a j b
  ext ψ
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact (key φ).mpr hφ
  · intro hψ
    refine ⟨(M.mellitCochainEquiv hM).symm ψ, (key _).mp ?_,
      (M.mellitCochainEquiv hM).apply_symm_apply ψ⟩
    change (M.mellitCochainEquiv hM) ((M.mellitCochainEquiv hM).symm ψ) ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact hψ

/-- The cocycles on `V` correspond to the Koszul cocycles. -/
theorem map_mellitCocycle (a j b : ℤ) :
    (M.mellitCocycle a j b).map (M.mellitCochainEquiv hM).toLinearMap =
      (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))).hochschildCocycle a j b := by
  unfold mellitCocycle hochschildCocycle
  rw [Submodule.map_inf _ (M.mellitCochainEquiv hM).injective, M.map_mellitCochain hM,
    map_ker_of_comm (M.mellitCochainEquiv hM) (M.mellitCochainEquiv hM) M.mellitD _
      (M.koszulD_mellitCochainEquiv hM)]

/-- The coboundaries on `V` correspond to the Koszul coboundaries. -/
theorem map_mellitCoboundary (a j b : ℤ) :
    (M.mellitCoboundary a j b).map (M.mellitCochainEquiv hM).toLinearMap =
      (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))).hochschildCoboundary a j b := by
  unfold mellitCoboundary hochschildCoboundary
  rw [← M.map_mellitCochain hM, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext φ : 1
  exact ((M.koszulD_mellitCochainEquiv hM) φ).symm

/-- Mellit's Hochschild cohomology is the Hochschild cohomology with respect to all the variables
but the last one. -/
noncomputable def mellitHochschildCohomologyEquiv (a j b : ℤ) :
    M.mellitHochschildCohomology a j b ≃ₗ[k]
      (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))).hochschildCohomology a j b :=
  subquotientEquiv (M.mellitCochainEquiv hM) _ _ _ _ (M.map_mellitCocycle hM a j b)
    (M.map_mellitCoboundary hM a j b)

/-- The comparison of the two Hochschild cohomologies commutes with the maps induced by the
differential of the complex. -/
theorem hochschildMap_mellitHochschildCohomologyEquiv (a j b b' : ℤ) (h : b + 1 = b')
    (x : M.mellitHochschildCohomology a j b) :
    (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))).hochschildMap a j b b' h
        (M.mellitHochschildCohomologyEquiv hM a j b x) =
      M.mellitHochschildCohomologyEquiv hM a j b' (M.mellitHochschildMap a j b b' h x) := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

end BimoduleComplex

/-- The inclusion of a group of Mellit's Hochschild cohomology, as the cohomology of the complex of
alternating maps on `V`, into the complex of these groups. -/
noncomputable def mellitLof (M : BimoduleComplex k n) (a j b : ℤ) :
    M.mellitHochschildCohomology a j b →ₗ[k] (M.mellitComplex j).carrier :=
  DirectSum.lof k (ℤ × ℤ) (fun p => Mellit.hochschildCohomology M p.1 j p.2) (a, b) ∘ₗ
    (Mellit.cohomologyEquiv M a j b).toLinearMap

/-- The differential of Mellit's complex is the map induced by the differential of `M`. -/
theorem mellitComplex_d_mellitLof (M : BimoduleComplex k n) (a j b b' : ℤ) (h : b + 1 = b')
    (x : M.mellitHochschildCohomology a j b) :
    (M.mellitComplex j).d (mellitLof M a j b x) =
      mellitLof M a j b' (M.mellitHochschildMap a j b b' h x) := by
  subst h
  change (DirectSum.toModule k (ℤ × ℤ) _ fun p : ℤ × ℤ =>
      DirectSum.lof k (ℤ × ℤ) (fun p => Mellit.hochschildCohomology M p.1 j p.2) (p.1, p.2 + 1) ∘ₗ
        Mellit.hochschildMap M p.1 j p.2 (p.2 + 1) rfl)
    (DirectSum.lof k (ℤ × ℤ) (fun p => Mellit.hochschildCohomology M p.1 j p.2) (a, b)
      (Mellit.cohomologyEquiv M a j b x)) = _
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, Mellit.hochschildMap_cohomologyEquiv]
  rfl

/-- The inclusion is injective. -/
theorem mellitLof_injective (M : BimoduleComplex k n) (a j b : ℤ) :
    Function.Injective (mellitLof M a j b) :=
  (Internal.lof_injective (k := k) (fun p : ℤ × ℤ => Mellit.hochschildCohomology M p.1 j p.2)
    (a, b)).comp (Mellit.cohomologyEquiv M a j b).injective

/-- Over the polynomial ring in no variables every element is central. -/
theorem center_mellitComplex (M : BimoduleComplex k n) (a j b : ℤ) :
    (M.mellitComplex j).center a b = LinearMap.range (mellitLof M a j b) := by
  ext x
  rw [BimoduleComplex.mem_center]
  constructor
  · rintro ⟨⟨y, rfl⟩, -⟩
    obtain ⟨x, rfl⟩ := (Mellit.cohomologyEquiv M a j b).surjective y
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨_, rfl⟩, fun i => i.elim0⟩

/-- Mellit's triply graded homology is the kernel of the map induced on Mellit's Hochschild
cohomology by the differential out of a homological degree, modulo the image of the map into
it. -/
noncomputable def mellitHHHHomologyEquiv (M : BimoduleComplex k n) (a j b : ℤ) :
    mellitHHH M a j b ≃ₗ[k]
      (↥(LinearMap.ker (M.mellitHochschildMap a j b (b + 1) rfl)) ⧸
        (LinearMap.range (M.mellitHochschildMap a j (b - 1) b (sub_add_cancel b 1))).submoduleOf
          (LinearMap.ker (M.mellitHochschildMap a j b (b + 1) rfl))) := by
  let F : ↥(LinearMap.ker (M.mellitHochschildMap a j b (b + 1) rfl)) →ₗ[k]
      ↥((M.mellitComplex j).center a b ⊓ LinearMap.ker (M.mellitComplex j).d) :=
    ((mellitLof M a j b).comp (Submodule.subtype _)).codRestrict _ fun x => by
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [center_mellitComplex]
        exact LinearMap.mem_range_self _ _
      · rw [LinearMap.mem_ker, LinearMap.comp_apply,
          mellitComplex_d_mellitLof M a j b (b + 1) rfl, Submodule.subtype_apply,
          LinearMap.mem_ker.mp x.2, map_zero]
  have hF : Function.Bijective F := by
    refine ⟨fun x y h => Subtype.ext (mellitLof_injective M a j b (congrArg Subtype.val h)), ?_⟩
    rintro ⟨v, hv⟩
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
    rw [center_mellitComplex] at hv1
    obtain ⟨x, rfl⟩ := hv1
    rw [LinearMap.mem_ker, mellitComplex_d_mellitLof M a j b (b + 1) rfl] at hv2
    exact ⟨⟨x, LinearMap.mem_ker.mpr
      (mellitLof_injective M a j (b + 1) (hv2.trans (map_zero _).symm))⟩, rfl⟩
  refine (HHH.zeroEquiv (M.mellitComplex j) a b).trans
    (Submodule.Quotient.equiv _ _ (LinearEquiv.ofBijective F hF) ?_).symm
  ext ⟨v, hv⟩
  constructor
  · rintro ⟨x, hx, hxv⟩
    obtain ⟨y, hy⟩ := hx
    refine ⟨mellitLof M a j (b - 1) y, ?_, ?_⟩
    · rw [center_mellitComplex]
      exact LinearMap.mem_range_self _ _
    · rw [mellitComplex_d_mellitLof M a j (b - 1) b (sub_add_cancel b 1), hy]
      exact congrArg Subtype.val hxv
  · rintro ⟨w, hw, hwv⟩
    rw [center_mellitComplex] at hw
    obtain ⟨y, rfl⟩ := hw
    rw [mellitComplex_d_mellitLof M a j (b - 1) b (sub_add_cancel b 1)] at hwv
    obtain ⟨x, hx⟩ := hF.2 ⟨v, hv⟩
    refine ⟨x, ⟨y, mellitLof_injective M a j b ?_⟩, hx⟩
    exact hwv.trans (congrArg Subtype.val hx).symm

/-- On a complex of modules over `R ⊗_{R^S} R` Mellit's triply graded homology is the triply
graded homology with respect to all the variables but the last one. -/
noncomputable def mellitHHHEquiv (M : BimoduleComplex k n)
    (hM : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric →
      BimoduleComplex.lact M f = BimoduleComplex.ract M f) (a j b : ℤ) :
    mellitHHH M a j b ≃ₗ[k] HHH (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))) a j b :=
  (mellitHHHHomologyEquiv M a j b).trans
    (subquotientEquiv (M.mellitHochschildCohomologyEquiv hM a j b) _ _ _ _
      (map_ker_of_comm (M.mellitHochschildCohomologyEquiv hM a j b)
        (M.mellitHochschildCohomologyEquiv hM a j (b + 1)) _ _
        (M.hochschildMap_mellitHochschildCohomologyEquiv hM a j b (b + 1) rfl))
      (map_range_of_comm (M.mellitHochschildCohomologyEquiv hM a j (b - 1))
        (M.mellitHochschildCohomologyEquiv hM a j b) _ _
        (M.hochschildMap_mellitHochschildCohomologyEquiv hM a j (b - 1) b
          (sub_add_cancel b 1))))

/-- Mellit's triply graded homology vanishes in a tridegree without cochains. -/
theorem mellitHHH_subsingleton_of_cochain (M : BimoduleComplex k n) {a j b : ℤ}
    (h : M.mellitCochain a j b = ⊥) : Subsingleton (mellitHHH M a j b) := by
  have hZ : ∀ φ : M.mellitCocycle a j b, φ = 0 := fun φ => Subtype.ext <| by
    have := (Submodule.mem_inf.mp φ.2).1
    rw [h, Submodule.mem_bot] at this
    exact this
  have : Subsingleton (M.mellitCocycle a j b) := ⟨fun x y => by rw [hZ x, hZ y]⟩
  have : Subsingleton (M.mellitHochschildCohomology a j b) :=
    (Submodule.mkQ_surjective ((M.mellitCoboundary a j b).submoduleOf
      (M.mellitCocycle a j b))).subsingleton
  have : Subsingleton (LinearMap.ker (M.mellitHochschildMap a j b (b + 1) rfl)) := inferInstance
  have := (Submodule.mkQ_surjective ((LinearMap.range
    (M.mellitHochschildMap a j (b - 1) b (sub_add_cancel b 1))).submoduleOf
      (LinearMap.ker (M.mellitHochschildMap a j b (b + 1) rfl)))).subsingleton
  exact (mellitHHHHomologyEquiv M a j b).toEquiv.subsingleton

/-- Mellit's triply graded homology vanishes in negative Hochschild degrees. -/
theorem mellitHHH_subsingleton_of_neg (M : BimoduleComplex k n) (a : ℤ) {j : ℤ} (hj : j < 0)
    (b : ℤ) : Subsingleton (mellitHHH M a j b) :=
  mellitHHH_subsingleton_of_cochain M
    (M.mellitCochain_eq_bot a j b (BimoduleComplex.hochschildCochain_eq_bot_of_neg _ a hj b))

/-- Mellit's triply graded homology vanishes in Hochschild degrees larger than the number of
variables less one, the dimension of `V`. -/
theorem mellitHHH_subsingleton_of_gt (M : BimoduleComplex k n) (a : ℤ) {j : ℤ}
    (hj : ((n - 1 : ℕ) : ℤ) < j) (b : ℤ) : Subsingleton (mellitHHH M a j b) :=
  mellitHHH_subsingleton_of_cochain M
    (M.mellitCochain_eq_bot a j b (BimoduleComplex.hochschildCochain_eq_bot_of_gt _ a hj b))

end Soergel
