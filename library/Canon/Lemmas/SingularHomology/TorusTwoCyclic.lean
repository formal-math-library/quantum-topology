/-
The second integral homology of the torus is cyclic.
-/
import Canon.Lemmas.SingularHomology.CircleProductBound
import Canon.Lemmas.SingularHomology.HurewiczCircle
import Canon.Lemmas.SingularHomology.SphereHomology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The second homology of the torus is cyclic

The torus is covered by two cylinders that meet in two cylinders. The cylinders have no second
homology, so the boundary map embeds the second homology of the torus in the first homology of
the intersection, and its image comes from the first homology of one of the two parts.

## Main results

* `SingularHomology.exists_generator_homologyTwo_torus`: a generator.
-/

open CategoryTheory AlgebraicTopology Set Topology

noncomputable section

namespace SingularHomology

/-- The homology of the product with a contractible subset is that of the other factor, through
the projection, with integer coefficients. -/
theorem bijective_map_fst_univ_prod (X : Type) [TopologicalSpace X] {Z : Type}
    [TopologicalSpace Z] (J : Set Z) [ContractibleSpace J] (n : ℕ) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ
        (ULift.{0} ℤ))).map
      (TopCat.ofHom (⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩ :
        C(((univ : Set X) ×ˢ J : Set (X × Z)), X)))).hom := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit J
  let h : ContinuousMap.HomotopyEquiv (((univ : Set X) ×ˢ J : Set (X × Z))) X :=
    ((Homeomorph.Set.prod (univ : Set X) J).toHomotopyEquiv.trans
      ((Homeomorph.Set.univ X).toHomotopyEquiv.prodCongr e)).trans
      (Homeomorph.prodPUnit X).toHomotopyEquiv
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) n h).bijective

/-- The circle has no homology in the degrees above one. -/
theorem subsingleton_singularHomology_circle {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0}
        ℤ))).obj
      (TopCat.of Circle)) := by
  let h : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
      simp [Submonoid.unitSphere]
  have := subsingleton_singularHomology_sphere (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := n) (d :=
      1) (by omega) (by omega)
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) n
      h.toHomotopyEquiv).toEquiv.subsingleton

/-- The second homology of the product of two circles is cyclic. -/
theorem exists_generator_homologyTwo_torus :
    ∃ e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (Circle × Circle)), ∀ y, ∃ n : ℤ, n • e = y := by
  let c : ℝ → UnitAddCircle := fun t => (t : UnitAddCircle)
  let W : Set ℝ → Set (Circle × UnitAddCircle) := fun s => (univ : Set Circle) ×ˢ (c '' s)
  have hW : ∀ a b : ℝ, IsOpen (W (Ioo a b)) := fun a b =>
    isOpen_univ.prod (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
  have hcQ : ∀ {s t : ℝ}, c s = c t ↔ ∃ m : ℤ, (m : ℝ) = s - t := by
    intro s t
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp [zsmul_eq_mul, eq_comm]
  have hint : ∀ {m : ℤ}, -1 < (m : ℝ) → (m : ℝ) < 0 → False := fun h1 h2 => by
    have : -1 < _ := Int.cast_lt.1 (by simpa using h1 : ((-1 : ℤ) : ℝ) < _)
    have := Int.cast_lt.1 (by simpa using h2 : _ < ((0 : ℤ) : ℝ))
    omega
  have hC : IsCoverSquare (W (Ioo 0 (1 / 2)) ∪ W (Ioo (-(1 / 2)) 0)) (W (Ioo 0 1))
      (W (Ioo (-(1 / 2)) (1 / 2))) univ := by
    refine ⟨hW _ _, hW _ _, ?_, eq_univ_iff_forall.2 fun ⟨x, y⟩ => ?_⟩
    · ext ⟨x, y⟩
      simp only [W, mem_inter_iff, mem_union, mem_prod, mem_univ, true_and, mem_image, mem_Ioo]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
        rcases lt_trichotomy t 0 with h | rfl | h
        · exact Or.inr ⟨t, ⟨ht.1, h⟩, hts⟩
        · obtain ⟨m, hm⟩ := hcQ.1 hts
          exact absurd (by linarith [hs.2]) fun h1 => hint (m := m) h1 (by linarith [hs.1])
        · exact Or.inl ⟨t, ⟨h, ht.2⟩, hts⟩
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨⟨t, ⟨ht.1, by linarith⟩, rfl⟩, t, ⟨by linarith, ht.2⟩, rfl⟩
        · exact ⟨⟨t + 1, ⟨by linarith, by linarith⟩, hcQ.2 ⟨1, by simp⟩⟩,
            t, ⟨ht.1, by linarith⟩, rfl⟩
    · obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) 1, c t = y := by
        obtain ⟨⟨t, ht⟩, rfl⟩ := (AddCircle.equivIco (1 : ℝ) 0).symm.surjective y
        exact ⟨t, by simpa using ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with h | h
      · exact Or.inr ⟨mem_univ _, t, ⟨by linarith, by linarith⟩, rfl⟩
      · exact Or.inl ⟨mem_univ _, t, ⟨h, ht.2⟩, rfl⟩
  have hD : IsCoverSquare (∅ : Set (Circle × UnitAddCircle)) (W (Ioo 0 (1 / 2)))
      (W (Ioo (-(1 / 2)) 0)) (W (Ioo 0 (1 / 2)) ∪ W (Ioo (-(1 / 2)) 0)) := by
    refine ⟨hW _ _, hW _ _, eq_empty_iff_forall_notMem.2 ?_, rfl⟩
    rintro ⟨x, y⟩ ⟨⟨-, s, hs, rfl⟩, -, t, ht, hts⟩
    obtain ⟨m, hm⟩ := hcQ.1 hts
    exact hint (m := m) (by linarith [ht.1, hs.2]) (by linarith [ht.2, hs.1])
  have arc : ∀ a b : ℝ, a < b → b ≤ a + 1 → ContractibleSpace (c '' Ioo a b) := fun a b h h' =>
    contractibleSpace_image_Ioo h h'
  have i₀ := arc 0 (1 / 2) (by norm_num) (by norm_num)
  have i₁ := arc 0 1 (by norm_num) (by norm_num)
  have i₂ := arc (-(1 / 2)) (1 / 2) (by norm_num) (by norm_num)
  have i₃ := arc (-(1 / 2)) 0 (by norm_num) (by norm_num)
  have hbij := bijective_map_fst_univ_prod Circle (Z := UnitAddCircle)
  have hH2 := subsingleton_singularHomology_circle le_rfl
  have hU2 : Subsingleton (subspaceHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) (W (Ioo 0 1)) 2) :=
    (LinearEquiv.ofBijective _ (hbij (c '' Ioo (0 : ℝ) 1) 2)).toEquiv.subsingleton
  have hV2 : Subsingleton (subspaceHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) (W (Ioo (-(1 / 2)) (1 /
      2))) 2) :=
    (LinearEquiv.ofBijective _ (hbij (c '' Ioo (-(1 / 2) : ℝ) (1 / 2)) 2)).toEquiv.subsingleton
  have hinj := hC.bd_injective (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
  have hAU : Function.Bijective
      (subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) (hD.left_subset.trans hC.subset_left) 1)
          := by
    refine (Function.Bijective.of_comp_iff' (hbij (c '' Ioo (0 : ℝ) 1) 1) _).1 ?_
    have hJ := hbij (c '' Ioo (0 : ℝ) (1 / 2)) 1
    have e : subspaceInclusion (hD.left_subset.trans hC.subset_left) ≫
        TopCat.ofHom (⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩ :
          C(W (Ioo 0 1), Circle)) =
        TopCat.ofHom (⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩ :
          C(W (Ioo 0 (1 / 2)), Circle)) := rfl
    have := congrArg
      (fun φ => ⇑(((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0}
          ℤ))).map φ).hom) e
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.coe_comp] at this
    erw [this]
    exact hJ
  -- the image of the boundary map comes from the first homology of one part
  let iB := subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) (hD.right_subset.trans
      hC.subset_left) 1
  let g : subspaceHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) (W (Ioo (-(1 / 2)) 0)) 1 →ₗ[ℤ]
      subspaceHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) (W (Ioo 0 (1 / 2)) ∪ W (Ioo (-(1 / 2)) 0)) 1
          :=
    (subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) hD.left_subset 1).comp
        ((LinearEquiv.ofBijective _ hAU).symm.toLinearMap.comp iB) -
      subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) hD.right_subset 1
  have hrange : ∀ x, ∃ b, g b = hC.bd (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 x := by
    intro x
    have : IsEmpty ((∅ : Set (Circle × UnitAddCircle)) : Type) := isEmpty_coe_sort.2 rfl
    have hz : Subsingleton (subspaceHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) (∅ : Set (Circle ×
        UnitAddCircle)) 0) :=
      (singularHomologyZeroLinearEquivOfTotallyDisconnected (ModuleCat.of ℤ (ULift.{0} ℤ))
          _).toEquiv.subsingleton
    obtain ⟨a, b, hab⟩ := (hD.bd_eq_zero_iff (ModuleCat.of ℤ (ULift.{0} ℤ)) 0 (hC.bd (ModuleCat.of
        ℤ (ULift.{0} ℤ)) 1 x)).1 (Subsingleton.elim _ _)
    have h0 := hC.incl_left_bd (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 x
    rw [← hab, map_sub, subspaceHomologyIncl_incl, subspaceHomologyIncl_incl, sub_eq_zero] at h0
    refine ⟨b, ?_⟩
    have ha : (LinearEquiv.ofBijective _ hAU).symm (iB b) = a := by
      rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
      exact h0.symm
    simp only [g, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ha]
    exact hab
  -- which is cyclic
  let eB : subspaceHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) (W (Ioo (-(1 / 2)) 0)) 1 ≃ₗ[ℤ] ℤ :=
    (LinearEquiv.ofBijective _ (hbij (c '' Ioo (-(1 / 2) : ℝ) 0) 1)).trans
      (Hurewicz.homologyOneLinearEquivOfMulEquiv ULift.moduleEquiv
        (Circle.fundamentalGroupEquiv 1) |>.trans
        (AddEquiv.additiveMultiplicative (G := ℤ)).toIntLinearEquiv)
  let I : Submodule ℤ ℤ := ((LinearMap.range (hC.bd (ModuleCat.of ℤ (ULift.{0} ℤ)) 1)).comap g).map
      eB.toLinearMap
  obtain ⟨b₀, hb₀⟩ := (inferInstance : I.IsPrincipal)
  have hmem : eB.symm b₀ ∈ (LinearMap.range (hC.bd (ModuleCat.of ℤ (ULift.{0} ℤ)) 1)).comap g := by
    have : b₀ ∈ I := hb₀ ▸ Submodule.mem_span_singleton_self b₀
    obtain ⟨b, hb, hbe⟩ := this
    rwa [show eB.symm b₀ = b by rw [← hbe]; exact eB.symm_apply_apply b]
  obtain ⟨x₀, hx₀⟩ := hmem
  have hgen : ∀ x, ∃ n : ℤ, n • x₀ = x := by
    intro x
    obtain ⟨b, hb⟩ := hrange x
    have : eB b ∈ I := ⟨b, ⟨x, hb.symm⟩, rfl⟩
    rw [hb₀, Submodule.mem_span_singleton] at this
    obtain ⟨n, hn⟩ := this
    refine ⟨n, hinj ?_⟩
    rw [map_zsmul, hx₀, ← hb, ← map_zsmul]
    congr 1
    apply eB.injective
    rw [map_zsmul, eB.apply_symm_apply, hn]
  let h : Circle × Circle ≃ₜ ((univ : Set (Circle × UnitAddCircle)) : Type) :=
    ((Homeomorph.refl Circle).prodCongr (AddCircle.homeomorphCircle one_ne_zero).symm).trans
      (Homeomorph.Set.univ _).symm
  let Φ := singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      h.toHomotopyEquiv
  refine ⟨Φ.symm x₀, fun y => ?_⟩
  obtain ⟨n, hn⟩ := hgen (Φ y)
  exact ⟨n, Φ.injective (by rw [map_zsmul, Φ.apply_symm_apply, hn])⟩

end SingularHomology
