/-
The cotangent class on four-pointed spheres is the class of the section.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Final
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetLifts
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.PsiComparison

/-!
# The cotangent class on four-pointed spheres

On five-pointed spheres the difference of the classes of the two sections is supported where the
points `1` and `2` are split off alone, so it is a multiple of the class of that image and does
not see the order of the last two points.  Read after exchanging them, its restriction to the
upper section is the class of the section, and read directly it is the cotangent class.

## Main results

* `pullback_relabel_sectionClass`: relabelling carries classes of sections to those of sections.
* `psiClass_castSucc_zero_four`: `ψ = D` on four-pointed spheres.
-/

open AlgebraicTopology DirectSum Set Topology Function
open StableMappingClass.Moduli ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g m : ℕ}

/-- **Relabelling carries classes of sections to classes of sections.** -/
theorem pullback_relabel_sectionClass (hM : M.IsDeligneMumford) (h : 2 < 2 * g + (m + 1))
    (σ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) (pt : M.space 0 3)
    {D D' : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M (σ i) pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D)
    (hD' : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D') :
    ComplexCohomology.pullback (M.relabel (g := g) (extendPerm σ)).hom D = D' := by
  have := subsingleton_space_zero_three hM
  have hR := relabelFacts_of_isDeligneMumford hM
  refine (IsPushforward.unique (fun x => eq_zero_of_integral_mul hM (by omega)) hD'
    fun c => ?_).symm
  conv_lhs => rw [← pullback_relabel_inv (extendPerm σ) c, ← map_mul,
    hR.integral_relabel g (m + 2) (by omega), hD, one_mul,
    ← hR.integral_relabel g (m + 1) h σ, singularCohomologyRingMap_map,
    ← relabel_comp_sectionMap, ← singularCohomologyRingMap_map, pullback_relabel_inv]
  rw [one_mul]

/-- The common preimage on five-pointed spheres, relabelled, is in the image of a section. -/
theorem relabel_mem_range_sectionMap (hM : M.IsDeligneMumford) (pt : M.space 0 3)
    {z : M.space 0 5}
    (hp : M.forget (show 2 < 2 * 0 + 4 by omega) z ∈ range (sectionMap M (m := 2) 0 pt))
    (hp' : forgetPenultimate M (show 2 < 2 * 0 + 4 by omega) z ∈
      range (sectionMap M (m := 2) 0 pt)) :
    (M.relabel (g := 0) (Equiv.swap (2 : Fin 5) 4)).hom z ∈
      range (sectionMap M (m := 3) 1 pt) := by
  obtain ⟨e, hr, hf, hsec, -⟩ := exists_moduliHomeomorph_forget hM
  have hmem : ∀ {y : M.space 0 4}, y ∈ range (sectionMap M (m := 2) 0 pt) →
      e 0 4 y ∈ range (moduliSection 0 (0 : Fin 3) (e 0 3 pt)) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (hsec 0 2 0 pt a).symm⟩
  have h₁ := hmem hp
  have h₂ := hmem hp'
  rw [hf] at h₁
  rw [show forgetPenultimate M (show 2 < 2 * 0 + 4 by omega) z =
    M.forget (show 2 < 2 * 0 + 4 by omega) (M.relabel _ z) from rfl, hf, hr] at h₂
  obtain ⟨x, hx⟩ := mem_range_oppositeSection (e 0 3 pt) (e 0 5 z) h₁ h₂
  refine ⟨(e 0 4).symm x, (e 0 5).injective ?_⟩
  show e 0 5 (sectionMap M 1 pt _) = e 0 5 (M.relabel _ z)
  rw [hsec, hr, Homeomorph.apply_symm_apply, ← hx, ← relabelMap_mul, Equiv.swap_mul_self,
    relabelMap_one]

/-- The base case at the first point. -/
theorem psiClass_zero_four_first (hM : M.IsDeligneMumford) (pt : M.space 0 3)
    (D : ComplexCohomology (M.space 0 4))
    (hD : IsPushforward (sectionMap M (g := 0) (m := 2) 0 pt) (M.integral 0 3) (M.integral 0 4)
      1 D) :
    M.psiClass (g := 0) (0 : Fin 3).castSucc = D := by
  have h : 2 < 2 * 0 + (2 + 1) := by omega
  have h' : 2 < 2 * 0 + (2 + 2) := by omega
  have := subsingleton_space_zero_three hM
  obtain ⟨D', hD', hψ'⟩ := exists_sectionClass hM h' (0 : Fin 3).castSucc pt
  obtain ⟨u, hu, hrel⟩ := exists_difference_supported hM h (0 : Fin 3) pt hD hD'
  set π : Equiv.Perm (Fin 5) := Equiv.swap 2 4
  set σ : Equiv.Perm (Fin 5) := Equiv.swap (Fin.last 3).castSucc (Fin.last 4)
  set s' := sectionMap M (g := 0) (m := 3) (0 : Fin 3).castSucc pt
  -- the difference is a multiple of the class of the opposite image
  set v := singularCocycleMap ℂ ℂ 2 (M.relabel (g := 0) π).hom u
  have hv : IsRelCocycleOn (range (sectionMap M (g := 0) (m := 3) 1 pt)) univ v.1 := by
    refine ⟨fun τ hτ => ?_, fun τ _ => by rw [mem_singularCocycles_iff.1 v.2]; rfl⟩
    rw [coe_singularCocycleMap, singularCochainMap_apply]
    refine hrel.1 _ fun t => ⟨mem_univ _, fun hmem => (hτ t).2 ?_⟩
    rw [toMap_toSSet_map] at hmem
    have := relabel_mem_range_sectionMap hM pt hmem.2 hmem.1
    rwa [relabel_relabel, Equiv.swap_mul_self, relabel_one_apply] at this
  obtain ⟨D₁, hD₁, -⟩ := exists_sectionClass hM (show 2 < 2 * 0 + (3 + 1) by omega) (1 : Fin 4) pt
  obtain ⟨l, hl⟩ := exists_isPushforward_forget_smul_one hM
    (show 2 < 2 * 0 + (3 + 1) by omega) (Submodule.Quotient.mk v)
  have hv1 := eq_smul_sectionClass hM (by omega) 1 pt hD₁ hv hl
  have hu1 : ComplexCohomology.of 2 (Submodule.Quotient.mk u) =
      l • ComplexCohomology.pullback (M.relabel (g := 0) π).hom D₁ := by
    rw [← map_smul, ← hv1, show ComplexCohomology.of 2 (Submodule.Quotient.mk v) =
      ComplexCohomology.pullback (M.relabel (g := 0) π).hom
        (ComplexCohomology.of 2 (Submodule.Quotient.mk u)) from
      ((singularCohomologyRingMap_of ℂ _ 2 _).trans
        (congrArg _ (singularCohomologyB.map_mk ℂ ℂ 2 _ u))).symm]
    conv_rhs => enter [2]; rw [← show π⁻¹ = π from Equiv.swap_inv _ _]
    exact (pullback_relabel_inv π _).symm
  -- so it does not see the order of the last two points
  have hperm : π * σ = extendPerm (Equiv.swap (2 : Fin 4) 3) * π := by
    rw [extendPerm_swap]
    decide
  have hsym : ComplexCohomology.pullback (M.relabel (g := 0) σ).hom
      (ComplexCohomology.of 2 (Submodule.Quotient.mk u)) =
        ComplexCohomology.of 2 (Submodule.Quotient.mk u) := by
    rw [hu1, map_smul, singularCohomologyRingMap_map, relabel_hom_comp, hperm,
      ← relabel_hom_comp, ← singularCohomologyRingMap_map,
      pullback_relabel_sectionClass hM (by omega) (Equiv.swap (2 : Fin 4) 3) 1 pt hD₁ hD₁]
  -- both readings
  obtain ⟨T', rfl, hT'⟩ := exists_supported_sectionClass hM h' (0 : Fin 3).castSucc pt hD'
  have hdisj : ∀ x, (M.relabel (g := 0) σ).hom (s' x) ∈ (range s')ᶜ := fun x hmem => by
    obtain ⟨e, hr, -, hsec, -⟩ := exists_moduliHomeomorph_forget hM
    obtain ⟨a, ha⟩ := hmem
    refine disjoint_left.1 (disjoint_range_moduliSection h (0 : Fin 3) (e 0 3 pt))
      ⟨e 0 4 a, (hsec 0 3 _ pt a).symm.trans (congrArg (e 0 5) ha)⟩ ⟨e 0 4 x, ?_⟩
    show relabelMap 0 σ _ = e 0 5 (M.relabel (g := 0) σ (s' x))
    rw [hr, hsec]
  have h1 : ComplexCohomology.pullback s' (ComplexCohomology.of 2 (Submodule.Quotient.mk u)) =
      M.psiClass (g := 0) (0 : Fin 3).castSucc := by
    obtain ⟨D₀, hD₀, hψ₀⟩ := exists_sectionClass hM h (0 : Fin 3) pt
    obtain rfl : D₀ = D :=
      IsPushforward.unique (fun x => eq_zero_of_integral_mul hM h') hD₀ hD
    have h0 : ComplexCohomology.pullback (sectionMap M (0 : Fin 3) pt) D₀ = 0 := by
      rw [← neg_eq_zero, ← hψ₀, psiClass_eq_zero_of_subsingleton]
    rw [hu, map_sub, singularCohomologyRingMap_map,
      forgetPenultimate_comp_sectionMap hM h, ← singularCohomologyRingMap_map, hψ',
      h0, map_zero, zero_sub]
  have h2 : ComplexCohomology.pullback s' (ComplexCohomology.of 2 (Submodule.Quotient.mk u)) =
      D := by
    rw [← hsym, singularCohomologyRingMap_map, hu, map_sub, singularCohomologyRingMap_map,
      show (forgetPenultimate M h').comp ((M.relabel (g := 0) σ).hom.comp s') =
        ContinuousMap.id _ from ContinuousMap.ext fun x => ?_, singularCohomologyRingMap_id,
      pullback_of_mk_eq_zero (hT'.1.mono fun y hy => ⟨mem_univ _, hy⟩) hdisj, sub_zero]
    · rfl
    show M.forget h' ((M.relabel (g := 0) σ).hom ((M.relabel (g := 0) σ).hom (s' x))) = x
    rw [relabel_relabel, Equiv.swap_mul_self, relabel_one_apply]
    exact DFunLike.congr_fun (forget_comp_sectionMap hM h' _ pt) x
  exact h1.symm.trans h2

/-- **The cotangent class on four-pointed spheres** is the class of the section. -/
theorem psiClass_castSucc_zero_four (hM : M.IsDeligneMumford) (i : Fin 3) (pt : M.space 0 3)
    (D : ComplexCohomology (M.space 0 4))
    (hD : IsPushforward (sectionMap M (g := 0) (m := 2) i pt) (M.integral 0 3) (M.integral 0 4)
      1 D) :
    M.psiClass (g := 0) i.castSucc = D := by
  have := subsingleton_space_zero_three hM
  obtain ⟨D₀, hD₀, -⟩ := exists_sectionClass hM (show 2 < 2 * 0 + (2 + 1) by omega) (0 : Fin 3) pt
  set τ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have hi : τ 0 = i := Equiv.swap_apply_left _ _
  have key := pullback_relabel_sectionClass hM (by omega) τ 0 pt (hi.symm ▸ hD) hD₀
  have hψ := pullback_relabel_psiClass hM (relabelFacts_of_isDeligneMumford hM)
    (fun _ _ hs _ hx => eq_zero_of_integral_mul hM hs hx) pt (show 2 < 2 * 0 + 4 by omega)
    (extendPerm τ) i.castSucc
  rw [show (extendPerm τ).symm i.castSucc = (0 : Fin 3).castSucc from
    (Equiv.symm_apply_eq _).2 (by rw [extendPerm_castSucc, hi]),
    psiClass_zero_four_first hM pt D₀ hD₀, ← key] at hψ
  have := congrArg (ComplexCohomology.pullback (M.relabel (g := 0) (extendPerm τ)⁻¹).hom) hψ
  rwa [singularCohomologyRingMap_map, singularCohomologyRingMap_map, relabel_hom_comp,
    mul_inv_cancel, M.relabel_one, TopCat.hom_id, singularCohomologyRingMap_id] at this

end StableMappingClass.Recon
