import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.TargetCharts

/-!
# Sections of a twist along maps of families of bundles

Where the twisted bundles of a family of torsors have no first cohomology their sections are a
vector bundle on the parameters: they commute with change of the parameters, and their rank is the
length of the frames.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.mapSections`

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.span_range_mapSections`
* `ClassicalLanglands.BunG.TwoChartTorsor.rankAtStalk_ker_cechBase`
-/

noncomputable section

universe u

open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)
open SatakeTheory.CoarseFunctor.Joint (IsFrameLength)
open TensorProduct

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {n a : ℕ} {c : Fin n → Fin n → H}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {f : R →ₐ[k] R'} {m : ℤ}

variable (c m) in
/-- The map of the sections of a twist along a map of families. -/
def Hom.mapSections (h : Hom f T T') :
    LinearMap.ker (T.cechBase c m) →ₛₗ[f.toRingHom] LinearMap.ker (T'.cechBase c m) where
  toFun x := ⟨h.mapPair x.1, by
    rw [LinearMap.mem_ker, T'.cechBase_apply, h.cech_mapPair, ← T.cechBase_apply,
      LinearMap.mem_ker.1 x.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add h.mapPair x.1 y.1)
  map_smul' r x := Subtype.ext (Prod.ext
    ((h.hom₀.mapRows_smul _ x.1.1).trans (by simp; rfl))
    ((h.hom₁.mapRows_smul _ x.1.2).trans (by simp; rfl)))

/-- **The sections of a twist commute with change of the parameters**: those of a family span those
of another one along a map. -/
theorem Hom.span_range_mapSections (h : Hom f T T') (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c m)) :
    Submodule.span R' (Set.range (h.mapSections c m)) = ⊤ := by
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algHom f
  obtain ⟨e, he⟩ := Hom.exists_sectionsEquiv (h : Hom (IsScalarTower.toAlgHom k R R') T T') hc hT
  refine top_unique fun y _ ↦ ?_
  obtain ⟨z, rfl⟩ := e.surjective y
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using add_mem (hx trivial) (hy trivial)
  | tmul s x =>
    have hs : e (s ⊗ₜ x) = s • h.mapSections c m x := Subtype.ext (he s x)
    rw [hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- **The sections of a twist have the length of a frame as their rank.** -/
theorem rankAtStalk_ker_cechBase (hc : FDComod.IsComatrix (k := k) c)
    (ha : IsFrameLength C c m a) (hT : Function.Surjective (T.cech c (m - 1)))
    (q : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (LinearMap.ker (T.cechBase c m)) q = a := by
  have hT' : Function.Surjective (T.cech c m) := surjective_cech_mono hT (by omega)
  obtain ⟨_, _⟩ := T.finite_projective_sections hc hT'
  obtain ⟨s, hs, hframe⟩ := ha T hT
  obtain ⟨g, hg, hgq⟩ : ∃ g ∈ s, g ∉ q.asIdeal := by
    by_contra! h
    exact q.isPrime.ne_top (top_unique (hs ▸ Ideal.span_le.2 h))
  let K := q.asIdeal.ResidueField
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R K)
  obtain ⟨v, hv⟩ := hframe g hg h
    (IsUnit.mk0 _ fun h0 ↦ hgq (Ideal.algebraMap_residueField_eq_zero.1 h0))
  obtain ⟨hinj, hrange⟩ := T'.isFrame_iff.1 hv
  obtain ⟨e, -⟩ := h.exists_sectionsEquiv hc hT'
  rw [Module.rankAtStalk_eq, LinearEquiv.finrank_eq (e ≪≫ₗ (LinearEquiv.ofInjective _ hinj ≪≫ₗ
    LinearEquiv.ofEq _ _ hrange).symm), Module.finrank_fin_fun]

end ClassicalLanglands.BunG.TwoChartTorsor

end
