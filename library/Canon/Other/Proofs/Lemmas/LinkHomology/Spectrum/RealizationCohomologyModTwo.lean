import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.KhovanovClasses
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RelativeCochains
import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovSpectrum

/-!
# Cohomology modulo two of a Khovanov spectrum

The cube complex of a Khovanov functor computes the chains of the realisation modulo those at the
base point, so the cohomology modulo two of the Khovanov spectrum of a planar diagram in a quantum
degree is its Khovanov homology over the field with two elements in that degree.
-/

noncomputable section

open scoped Classical

namespace Canon.LinkHomology

namespace RealizationCohomology

open ElementComplex

section Cochains

variable {X : Type} [TopologicalSpace X] {x₀ : X} {q : ℕ}

/-- A cochain modulo two as a homomorphism on the chains modulo those at the base point. -/
def offBaseValues (x₀ : X) (q : ℕ) :
    (SingularSimplex X q → ZMod 2) →ₗ[ZMod 2] ((OffBase x₀ q →₀ ℤ) →+ ZMod 2) where
  toFun f := ofValues fun σ => f σ.1
  map_add' f g := Finsupp.addHom_ext fun σ t => by simp [ofValues_single]
  map_smul' c f := Finsupp.addHom_ext fun σ t => by simp [ofValues_single, mul_left_comm]

/-- A homomorphism on the chains modulo those at the base point as a based cochain. -/
def offBaseExtend (a : (OffBase x₀ q →₀ ℤ) →+ ZMod 2) : SingularSimplex X q → ZMod 2 :=
  fun σ => if h : σ = ContinuousMap.const _ x₀ then 0 else a (Finsupp.single ⟨σ, h⟩ 1)

theorem offBaseExtend_mem (a : (OffBase x₀ q →₀ ℤ) →+ ZMod 2) :
    offBaseExtend a ∈ basedCochains X x₀ q :=
  dif_pos rfl

theorem offBaseValues_extend (a : (OffBase x₀ q →₀ ℤ) →+ ZMod 2) :
    offBaseValues x₀ q (offBaseExtend a) = a :=
  Finsupp.addHom_ext fun σ t => by
    show ofValues _ _ = _
    rw [ofValues_single, offBaseExtend, dif_neg σ.2, ← map_zsmul, Finsupp.smul_single_one]

theorem eq_of_offBaseValues_eq {f g : SingularSimplex X q → ZMod 2}
    (hf : f ∈ basedCochains X x₀ q) (hg : g ∈ basedCochains X x₀ q)
    (h : offBaseValues x₀ q f = offBaseValues x₀ q g) : f = g := by
  funext σ
  by_cases hσ : σ = ContinuousMap.const _ x₀
  · rw [hσ, (mem_basedCochains X x₀).1 hf, (mem_basedCochains X x₀).1 hg]
  · simpa [offBaseValues, ofValues_single] using DFunLike.congr_fun h (Finsupp.single ⟨σ, hσ⟩ 1)

theorem offBaseValues_part {f : SingularSimplex X q → ZMod 2} (hf : f ∈ basedCochains X x₀ q)
    (c : singularChains X q) :
    offBaseValues x₀ q f (offBasePart x₀ q c) = evalChain f c := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (offBaseValues x₀ q f).comp (offBasePart x₀ q)) (g := evalChain f) fun σ => ?_) c
  rw [AddMonoidHom.comp_apply, evalChain_toChain, offBasePart, evalChain_toChain]
  split_ifs with h
  · rw [map_zero, h, (mem_basedCochains X x₀).1 hf]
  · show ofValues _ _ = _
    rw [ofValues_single, one_zsmul]

/-- The coboundary is dual to the boundary of chains modulo those at the base point. -/
theorem offBaseValues_boundary {f : SingularSimplex X q → ZMod 2}
    (hf : f ∈ basedCochains X x₀ q) :
    (offBaseValues x₀ q f).comp (offBaseBoundary x₀ q) =
      offBaseValues x₀ (q + 1) (modTwoCoboundary X q f) := by
  refine Finsupp.addHom_ext fun σ t => ?_
  show offBaseValues x₀ q f (offBasePart x₀ q _) = ofValues _ _
  rw [AddMonoidHom.comp_apply, offBaseValues_part hf, ModTwoCochain.evalChain_singularBoundary,
    ofValues_single, offBaseLift, ofValues_single, map_zsmul, evalChain_toChain]

theorem mem_modTwoCocycles_iff {f : SingularSimplex X q → ZMod 2} :
    f ∈ modTwoCocycles X x₀ q ↔ f ∈ basedCochains X x₀ q ∧
      ∀ b, offBaseValues x₀ q f ((offBaseComplex x₀).d (q + 1) q b) = 0 := by
  rw [modTwoCocycles, Submodule.mem_inf, LinearMap.mem_ker]
  refine and_congr_right fun hf => ⟨fun h b => ?_, fun h => ?_⟩
  · rw [ofBasis_d, ← AddMonoidHom.comp_apply, offBaseValues_boundary hf, h, map_zero]
    rfl
  · refine eq_of_offBaseValues_eq (modTwoCoboundary_mem_basedCochains X x₀ hf) (zero_mem _) ?_
    refine AddMonoidHom.ext fun b => ?_
    rw [← offBaseValues_boundary hf, map_zero, AddMonoidHom.comp_apply, ← ofBasis_d]
    exact h b

theorem mem_modTwoCoboundaries_iff {f : SingularSimplex X q → ZMod 2}
    (hf : f ∈ basedCochains X x₀ q) :
    f ∈ modTwoCoboundaries X x₀ q ↔ ∃ a : (OffBase x₀ (q - 1) →₀ ℤ) →+ ZMod 2,
      offBaseValues x₀ q f = a.comp ((offBaseComplex x₀).d q (q - 1)) := by
  rcases q with - | q
  · rw [modTwoCoboundaries, Submodule.mem_bot]
    refine ⟨fun h => ⟨0, ?_⟩, fun ⟨a, ha⟩ => eq_of_offBaseValues_eq hf (zero_mem _) ?_⟩
    · rw [h, map_zero]
      rfl
    · rw [map_zero, ha, (offBaseComplex x₀).shape 0 0 (by omega), AddMonoidHom.comp_zero]
  · rw [modTwoCoboundaries, Submodule.mem_map, Nat.add_sub_cancel]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨offBaseValues x₀ q c, AddMonoidHom.ext fun y => ?_⟩
      rw [AddMonoidHom.comp_apply, ofBasis_d, ← AddMonoidHom.comp_apply, offBaseValues_boundary hc]
    · rintro ⟨a, ha⟩
      refine ⟨offBaseExtend a, offBaseExtend_mem a, eq_of_offBaseValues_eq
        (modTwoCoboundary_mem_basedCochains X x₀ (offBaseExtend_mem a)) hf ?_⟩
      rw [← offBaseValues_boundary (offBaseExtend_mem a), offBaseValues_extend, ha]
      exact AddMonoidHom.ext fun y => congrArg a (ofBasis_d q y).symm

variable (x₀ q) in
/-- The class of a cocycle modulo two on the chains modulo those at the base point. -/
def offBaseClassMap :
    modTwoCocycles X x₀ q →+ (offBaseComplex x₀).CochainClasses (ZMod 2) q :=
  (QuotientAddGroup.mk' _).comp
    (((offBaseValues x₀ q).toAddMonoidHom.comp
      (modTwoCocycles X x₀ q).subtype.toAddMonoidHom).codRestrict _
        fun f => mem_cocycles.2 (mem_modTwoCocycles_iff.1 f.2).2)

theorem offBaseClassMap_surjective : Function.Surjective (offBaseClassMap x₀ q) := fun c => by
  obtain ⟨⟨a, ha⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  exact ⟨⟨offBaseExtend a, mem_modTwoCocycles_iff.2
    ⟨offBaseExtend_mem a, by rw [offBaseValues_extend]; exact mem_cocycles.1 ha⟩⟩,
    congrArg (QuotientAddGroup.mk' _) (Subtype.ext (offBaseValues_extend a))⟩

theorem ker_offBaseClassMap : (offBaseClassMap x₀ q).ker =
    ((modTwoCoboundaries X x₀ q).comap (modTwoCocycles X x₀ q).subtype).toAddSubgroup := by
  refine AddSubgroup.ext fun f => ?_
  rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
    Submodule.subtype_apply, mem_modTwoCoboundaries_iff (mem_modTwoCocycles_iff.1 f.2).1]
  exact (QuotientAddGroup.eq_zero_iff _).trans
    (AddSubgroup.mem_addSubgroupOf.trans mem_coboundaries)

variable (x₀ q) in
/-- The reduced cohomology modulo two in a degree is the cochain classes modulo two of the chains
modulo those at the base point. -/
def cohomologyModTwoClassesEquiv :
    (modTwoCocycles X x₀ q ⧸ (modTwoCoboundaries X x₀ q).comap (modTwoCocycles X x₀ q).subtype) ≃+
      (offBaseComplex x₀).CochainClasses (ZMod 2) q :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_offBaseClassMap.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ offBaseClassMap_surjective)

end Cochains

end RealizationCohomology

open RealizationCohomology in
/-- The cohomology modulo two of the Khovanov spectrum of a planar diagram in a quantum degree is
its Khovanov homology over the field with two elements in that degree. -/
theorem nonempty_cohomologyModTwo_khovanovSpectrum_equiv {D : LinkDiagram} (hD : D.IsPlanar)
    {j : ℤ} {F : BurnsideCubeFunctor D.numCrossings} {P : Bool}
    (hF : IsKhovanovFunctor D {j} F P) {k : ℕ} (hk : D.numCrossings < k)
    (r : SpatialRefinement F k) (i : ℤ) :
    Nonempty ((khovanovSpectrum hF r).cohomologyModTwo i ≃ₗ[ZMod 2]
      khovanovHomology (ZMod 2) D i j) := by
  have hshift : i + (khovanovSpectrum hF r).shift = i + D.numNegative + k := by
    show i + ((k : ℤ) + D.numNegative) = _
    ring
  show Nonempty (reducedCohomologyModTwo _ _ (i + (khovanovSpectrum _ r).shift) ≃ₗ[ZMod 2] _)
  rw [hshift]
  rcases hm : i + D.numNegative + k with m | m
  · obtain ⟨e⟩ := nonempty_classes_addEquiv (ZMod 2) hF hD (by omega) r hm.symm
    let e' := (cohomologyModTwoClassesEquiv (base r) m).trans e
    exact ⟨e'.toLinearEquiv fun c x => ZMod.map_smul e' c x⟩
  · have := subsingleton_khovanovHomology (ZMod 2) (j := j) (D := D) (i := i) (by omega)
    exact ⟨LinearEquiv.ofLinearMap 0 0 (LinearMap.ext fun x => Subsingleton.elim _ _)
      (LinearMap.ext fun x => Subsingleton.elim (α := PUnit) _ _)⟩

end Canon.LinkHomology

end
