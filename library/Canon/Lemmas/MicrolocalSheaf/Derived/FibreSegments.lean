import Canon.Lemmas.MicrolocalSheaf.Derived.BaseChange
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkPlus
import Canon.Lemmas.MicrolocalSheaf.Segment

/-!
# Transposition along maps with segments as fibres

Let `q : Z ⟶ Y` be closed on a closed set `S` that meets every fibre in a segment. If
`φ : q^* A ⟶ B` is invertible on the stalks at the points of `S` and `B` has no stalks off `S`,
then the transpose `A ⟶ Rq_* B` is invertible.

## Main results

* `TopCat.Sheaf.Microlocal.isIso_homEquiv_of_segments`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace TopCat.Sheaf.Microlocal

open CohomologicalSystem SheafComplex

variable {R : Type u} [Ring R] {X Y Z : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

section Derived

variable [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- An object with zero derived stalk has cohomology sheaves with zero stalks. -/
theorem isZero_stalk_homology {x : X} {G : DPlus R X} (h : IsZero ((stalkPlus R x).obj G)) (n : ℤ) :
    IsZero ((moduleStalk R x).obj ((DerivedCategory.Plus.homologyFunctor _ n).obj G)) :=
  (Functor.map_isZero (DerivedCategory.homologyFunctor _ n) h).of_iso
    (((moduleStalk R x).mapDerivedHomologyIso n).app G.obj).symm

/-- A morphism invertible on a derived stalk is invertible on the stalks of the cohomology
sheaves. -/
theorem isIso_stalk_homology {x : X} {G G' : DPlus R X} {f : G ⟶ G'}
    (h : IsIso ((stalkPlus R x).map f)) (n : ℤ) :
    IsIso ((moduleStalk R x).map ((DerivedCategory.Plus.homologyFunctor _ n).map f)) := by
  have : IsIso ((DerivedCategory.homologyFunctor _ n).map ((stalkPlus R x).map f)) := inferInstance
  exact (NatIso.isIso_map_iff ((moduleStalk R x).mapDerivedHomologyIso n) f.hom).1 this

end Derived

/-- A chain map invertible on the stalk of a cohomology sheaf is a quasi-isomorphism of stalks in
that degree. -/
theorem quasiIsoAt_stalk_of_isIso {x : X} {K L : HomotopyCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)}
    (f : K ⟶ L) (φ : K.obj.as ⟶ L.obj.as)
    (hf : f.hom = (HomotopyCategory.quotient _ _).map φ) {n : ℤ}
    (h : IsIso ((moduleStalk R x).map
      ((DerivedCategory.Plus.homologyFunctor _ n).map (DerivedCategory.Plus.Qh.map f)))) :
    QuasiIsoAt (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) n := by
  have h₁ : IsIso ((moduleStalk R x).map ((DerivedCategory.homologyFunctor _ n).map
      (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map φ)))) := hf ▸ h
  have h₂ := (NatIso.isIso_map_iff (Functor.isoWhiskerRight
    (DerivedCategory.homologyFunctorFactorsh (TopCat.Sheaf (ModuleCat.{u} R) X) n)
      (moduleStalk R x)) _).1 h₁
  have h₃ := (NatIso.isIso_map_iff (Functor.isoWhiskerRight
    (HomotopyCategory.homologyFunctorFactors (TopCat.Sheaf (ModuleCat.{u} R) X) _ n)
      (moduleStalk R x)) φ).1 h₂
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (NatIso.isIso_map_iff ((moduleStalk R x).mapHomologicalComplexHomologyIso n) φ).2 h₃

/-- **Transposition along segments.** If `φ : q^* A ⟶ B` is invertible on stalks at a closed set
`S`, on which `q` is closed and which meets every fibre in a segment, and `B` has no stalks off
`S`, the transpose of `φ` is invertible. -/
theorem isIso_homEquiv_of_segments [T2Space Z] {q : Z ⟶ Y} {S : Set Z} (hS : IsClosed S)
    (hq : IsClosedMap (S.domRestrict q))
    (hfib : ∀ y, ∃ (γ : C(ℝ, Z)) (p r : ℝ), p ≤ r ∧ (∀ t, q (γ t) = y) ∧
      Set.InjOn γ (Set.Icc p r) ∧ S ∩ q ⁻¹' {y} = γ '' Set.Icc p r)
    {A : DPlus R Y} {B : DPlus R Z} (φ : (inverseImagePlus R q).obj A ⟶ B)
    (hB : ∀ n, ∀ z ∉ S,
      IsZero ((moduleStalk R z).obj ((DerivedCategory.Plus.homologyFunctor _ n).obj B)))
    (hφ : ∀ n, ∀ z ∈ S,
      IsIso ((moduleStalk R z).map ((DerivedCategory.Plus.homologyFunctor _ n).map φ))) :
    IsIso ((directImageAdjunction R q).homEquiv A B φ) := by
  obtain ⟨K₀, hK₀, ⟨eA⟩⟩ := exists_injective_model A
  obtain ⟨K, hK, ⟨eB⟩⟩ := exists_injective_model B
  let φ' := (inverseImagePlus R q).map eA.hom ≫ φ ≫ eB.inv
  obtain ⟨f, hf⟩ := (pullbackPushforwardAdjunction (ModuleCat.{u} R) q).exists_eq_homEquiv_symm
    hK φ'
  have e : (directImageAdjunction R q).homEquiv _ _ φ' = DerivedCategory.Plus.Qh.map f ≫
      (pushforward (ModuleCat.{u} R) q).rightDerivedFunctorPlusUnit.app K :=
    (Equiv.eq_symm_apply _).1
      (((pullbackPushforwardAdjunction (ModuleCat.{u} R) q).derivedPlus_homEquiv_symm hK f).trans
        hf.symm).symm
  suffices h : IsIso (DerivedCategory.Plus.Qh.map f) by
    have := (pushforward (ModuleCat.{u} R) q).isIso_rightDerivedUnit_of_injective hK
    have h' : IsIso ((directImageAdjunction R q).homEquiv _ _ φ') := e ▸ inferInstance
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at h'
    have := IsIso.of_isIso_comp_left eA.hom
      ((directImageAdjunction R q).homEquiv A B φ ≫ (directImagePlus R q).map eB.inv)
    exact IsIso.of_isIso_comp_right _ ((directImagePlus R q).map eB.inv)
  obtain ⟨v, hv⟩ := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map_surjective f.hom
  obtain ⟨n₀, hn₀⟩ := exists_forall_lt_isZero K₀
  obtain ⟨m₀, hm₀⟩ := exists_forall_lt_isZero K
  have hflK : ∀ i, (K.obj.as.X i).IsFlasque := fun i ↦
    haveI := hK i; MicrolocalSheaf.isFlasque_of_injective _
  have hflK₀ : ∀ i, (K₀.obj.as.X i).IsFlasque := fun i ↦
    haveI := hK₀ i; MicrolocalSheaf.isFlasque_of_injective _
  have hpt : ∀ j, ∀ z ∈ S, (sectionsComparison v hflK₀ hn₀ hflK hm₀).GermInjective {z} j {q z} ∧
      (sectionsComparison v hflK₀ hn₀ hflK hm₀).GermSurjective {z} j {q z} := by
    intro j z hz
    rw [← quasiIsoAt_stalkComparison_iff, quasiIsoAt_stalkComparison_adjunct_iff]
    refine quasiIsoAt_stalk_of_isIso _ _ (adjunct_hom q f v hv.symm) ?_
    have hφ' : IsIso ((moduleStalk R z).map ((DerivedCategory.Plus.homologyFunctor _ j).map φ')) := by
      have := hφ j z hz
      simp only [φ', Functor.map_comp]
      infer_instance
    rw [hf, Functor.map_comp, Functor.map_comp] at hφ'
    exact IsIso.of_isIso_comp_left ((moduleStalk R z).map ((DerivedCategory.Plus.homologyFunctor _ j).map
      ((pullback (ModuleCat.{u} R) q).mapDerivedPlusFactors.hom.app K₀))) _
  refine (isIso_Qh_map_iff f v hv.symm).2
    (quasiIso_of_germBijective hflK₀ hn₀ hflK hm₀ hS hq (fun z hz k ↦ exactAt_stalk_of_isZero
      ((hB k z hz).of_iso ((moduleStalk R z).mapIso
        ((DerivedCategory.Plus.homologyFunctor _ k).mapIso eB)))) fun i y ↦ ?_)
  obtain ⟨γ, p, r, hpr, hγ, hinj, hSy⟩ := hfib y
  have h := Comparison.germBijective_segment (φ := sectionsComparison v hflK₀ hn₀ hflK hm₀) hγ hpr
    hinj (fun j t ht ↦ by
      have hzS : γ t ∈ S := (hSy.symm.subset ⟨t, ht, rfl⟩).1
      simpa only [hγ t] using hpt j (γ t) hzS) i
  have e' : ∀ {W : Set Z}, γ '' Set.Icc p r ∩ q ⁻¹' {y} ⊆ W ↔ S ∩ q ⁻¹' {y} ⊆ W := by
    intro W
    rw [← hSy, Set.inter_assoc, Set.inter_self]
  refine ⟨fun V hV a W hW hLW ha ↦ h.1 V hV a W hW (e'.2 hLW) ha, fun W hW b ↦ ?_⟩
  obtain ⟨V, hV, a, W', h₁, h₂, h₃, h₄⟩ := h.2 W (e'.2 hW) b
  exact ⟨V, hV, a, W', h₁, h₂, e'.1 h₃, h₄⟩

end TopCat.Sheaf.Microlocal
