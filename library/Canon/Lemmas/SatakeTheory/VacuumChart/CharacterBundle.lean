import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.BundleMaps
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusLines
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusOrder

/-!
# The line bundles of the characters of a family of torsors of a split torus

The functions of a weight on a family of torsors of a split torus on a curve are a line bundle on
the curve. The line bundles of a basis of the characters determine the family, and over a domain
they are arbitrary.

## Main definitions

* `SatakeTheory.CoarseFunctor.characterBundle`: the line bundle of a character.
* `SatakeTheory.CoarseFunctor.characterMap`: the map of the line bundles of a map of families.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_hom_of_characterBundle`: **maps of families from maps of line
  bundles**.
* `SatakeTheory.CoarseFunctor.exists_characterBundle_iso`: **families with given line bundles**.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.Picard.TwoChartCurve (Bundle)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

namespace SatakeTheory.CoarseFunctor

section Weight

variable {k Λ B B' : Type u} [Field k] [AddCommGroup Λ] [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B'] {ψ : B →ₐ[k] B'} {U : AffineTorsor k (AddMonoidAlgebra k Λ) B}
  {V : AffineTorsor k (AddMonoidAlgebra k Λ) B'} (f : AffineTorsor.Hom ψ U V) (χ : Λ)

/-- The map of the functions of a weight of a map of torsors. -/
def mapWeight : torusWeight U χ →+ torusWeight V χ :=
  (f.toAlgHom.toLinearMap.toAddMonoidHom.comp (torusWeight U χ).subtype.toAddMonoidHom).codRestrict
    (torusWeight V χ) fun x ↦ map_mem_torusWeight f x.2

/-- The map of the functions of a weight is semilinear. -/
theorem mapWeight_smul (a : B) (x : torusWeight U χ) :
    mapWeight f χ (a • x) = ψ a • mapWeight f χ x := by
  refine Subtype.ext ((congrArg f.toAlgHom (Algebra.smul_def a (x : U))).trans ?_)
  rw [map_mul, f.map_algebraMap, ← Algebra.smul_def]
  rfl

/-- The image of the functions of a weight generates. -/
theorem span_range_mapWeight : Submodule.span B' (Set.range (mapWeight f χ)) = ⊤ := by
  let P : V →+ torusWeight V χ := (weightPart V.coaction χ).toAddMonoidHom.codRestrict
    (torusWeight V χ) (coact_weightPart V.coaction χ)
  have hP (z : V) : P z ∈ Submodule.span B' (Set.range (mapWeight f χ)) := by
    induction z using f.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | mul b a =>
      have ha : a ∈ ⨆ χ, torusWeight U χ := by rw [iSup_torusWeight]; trivial
      induction ha using Submodule.iSup_induction' with
      | zero => rw [map_zero, mul_zero, map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add, mul_add, map_add]; exact add_mem hx hy
      | mem φ a ha =>
        rw [← Algebra.smul_def]
        have h := Submodule.smul_mem (torusWeight V φ) b (map_mem_torusWeight f ha)
        by_cases hφ : φ = χ
        · subst hφ
          rw [show P (b • f.toAlgHom a) = b • mapWeight f φ ⟨a, ha⟩ from
            Subtype.ext (weightPart_eq_self h)]
          exact Submodule.smul_mem _ b (Submodule.subset_span ⟨_, rfl⟩)
        · rw [show P (b • f.toAlgHom a) = 0 from Subtype.ext (weightPart_eq_zero hφ h)]
          exact zero_mem _
  exact top_unique fun y _ ↦ (Subtype.ext (weightPart_eq_self y.2) : P y = y) ▸ hP y

/-- Maps of torsors from semilinear maps of modules identified with the functions of the weights of
a basis. -/
theorem exists_torusHom_of_equiv {ι : Type*} (b : Module.Basis ι ℤ Λ) {M N : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module B (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module B' (N i)] (e : ∀ i, M i ≃ₗ[B] torusWeight U (b i))
    (e' : ∀ i, N i ≃ₗ[B'] torusWeight V (b i)) (g : ∀ i, M i →+ N i)
    (hg : ∀ i s x, g i (s • x) = ψ s • g i x)
    (hspan : ∀ i, Submodule.span B' (Set.range (g i)) = ⊤) :
    ∃ f : AffineTorsor.Hom ψ U V, ∀ i x, f.toAlgHom (e i x) = e' i (g i x) := by
  obtain ⟨f, hf⟩ := exists_torusHom b (ψ := ψ) (U := U) (V := V)
    (fun i ↦ ((e' i).toLinearMap.toAddMonoidHom.comp (g i)).comp
      (e i).symm.toLinearMap.toAddMonoidHom)
    (fun i s x ↦ (congrArg (e' i) ((congrArg (g i) (map_smul (e i).symm s x)).trans
      (hg i s _))).trans (map_smul (e' i) _ _)) fun i ↦ by
        refine top_unique ?_
        rw [← LinearEquiv.range (e' i), LinearMap.range_eq_map, ← hspan, ← Submodule.span_image]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨e i x, congrArg (fun x ↦ e' i (g i x)) ((e i).symm_apply_apply x)⟩
  exact ⟨f, fun i x ↦ (hf i (e i x)).trans
    (congrArg (fun x ↦ (e' i (g i x) : V)) ((e i).symm_apply_apply x))⟩

end Weight

variable {k Λ R R' : Type u} [Field k] [AddCommGroup Λ] [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {C : TwoChartCurve k} (U : TwoChartTorsor (AddMonoidAlgebra k Λ) C R) (χ : Λ)

/-- The line bundle of a character on a family of torsors of a split torus. -/
def characterBundle : C.Bundle R :=
  .ofRestrictions (mapWeight U.ι₀ χ) (mapWeight U.ι₁ χ) (mapWeight_smul U.ι₀ χ)
    (mapWeight_smul U.ι₁ χ) (span_range_mapWeight U.ι₀ χ) (span_range_mapWeight U.ι₁ χ)

variable {U} {V : TwoChartTorsor (AddMonoidAlgebra k Λ) C R'} {φ : R →ₐ[k] R'}

/-- A map of families of torsors gives maps of the line bundles of characters. -/
def characterMap (h : TwoChartTorsor.Hom φ U V) :
    Bundle.SemilinearMap φ (characterBundle U χ) (characterBundle V χ) where
  map₀ := mapWeight h.hom₀ χ
  map₁ := mapWeight h.hom₁ χ
  map := mapWeight h.homOverlap χ
  map_smul₀ := mapWeight_smul h.hom₀ χ
  map_smul₁ := mapWeight_smul h.hom₁ χ
  map_smul := mapWeight_smul h.homOverlap χ
  map_ι₀ p := Subtype.ext (DFunLike.congr_fun h.comm₀ p.1)
  map_ι₁ p := Subtype.ext (DFunLike.congr_fun h.comm₁ p.1)
  span₀ := span_range_mapWeight h.hom₀ χ
  span₁ := span_range_mapWeight h.hom₁ χ

/-- **Maps of families of torsors of a split torus** exist if the line bundles of the characters of
a basis have maps. -/
theorem nonempty_hom_of_characterBundle {ι : Type*} (b : Module.Basis ι ℤ Λ)
    (e : ∀ i, Bundle.SemilinearMap φ (characterBundle U (b i)) (characterBundle V (b i))) :
    Nonempty (TwoChartTorsor.Hom φ U V) := by
  obtain ⟨f₀, h₀⟩ := exists_torusHom b (U := U.P₀) (V := V.P₀) (fun i ↦ (e i).map₀)
    (fun i ↦ (e i).map_smul₀) fun i ↦ (e i).span₀
  obtain ⟨f₁, h₁⟩ := exists_torusHom b (U := U.P₁) (V := V.P₁) (fun i ↦ (e i).map₁)
    (fun i ↦ (e i).map_smul₁) fun i ↦ (e i).span₁
  obtain ⟨f, h⟩ := exists_torusHom b (U := U.P) (V := V.P) (fun i ↦ (e i).map)
    (fun i ↦ (e i).map_smul) fun i ↦ (e i).span_range
  refine ⟨⟨f₀.toAlgHom, f₁.toAlgHom, f.toAlgHom, f₀.map_algebraMap, f₁.map_algebraMap,
    f.map_algebraMap, f₀.isEquivariant, f₁.isEquivariant, f.isEquivariant,
    algHom_ext_of_torusWeight b (fun s ↦ ?_) fun i x hx ↦ ?_,
    algHom_ext_of_torusWeight b (fun s ↦ ?_) fun i x hx ↦ ?_⟩⟩
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, U.ι₀.map_algebraMap, f.map_algebraMap,
      f₀.map_algebraMap, V.ι₀.map_algebraMap]
    exact congrArg _ (TwoChartCurve.paramMap_res₀ φ s)
  · exact (h i (mapWeight U.ι₀ (b i) ⟨x, hx⟩)).trans ((congrArg Subtype.val
      ((e i).map_ι₀ ⟨x, hx⟩)).trans (congrArg V.ι₀.toAlgHom (h₀ i ⟨x, hx⟩).symm))
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, U.ι₁.map_algebraMap, f.map_algebraMap,
      f₁.map_algebraMap, V.ι₁.map_algebraMap]
    exact congrArg _ (TwoChartCurve.paramMap_res₁ φ s)
  · exact (h i (mapWeight U.ι₁ (b i) ⟨x, hx⟩)).trans ((congrArg Subtype.val
      ((e i).map_ι₁ ⟨x, hx⟩)).trans (congrArg V.ι₁.toAlgHom (h₁ i ⟨x, hx⟩).symm))

/-- **Line bundles are those of the characters of a basis** on a family of torsors of a split torus,
if the charts are domains. -/
theorem exists_characterBundle_iso [IsDomain (R ⊗[k] C.A₀)] [IsDomain (R ⊗[k] C.A₁)]
    [IsDomain (R ⊗[k] C.A)] {ι : Type*} (b : Module.Basis ι ℤ Λ) (L : ι → C.Bundle R) :
    ∃ U : TwoChartTorsor (AddMonoidAlgebra k Λ) C R,
      ∀ i, Nonempty (Bundle.Iso (characterBundle U (b i)) (L i)) := by
  obtain ⟨U₀, e₀⟩ := exists_torusTorsor (k := k) (S := R ⊗[k] C.A₀) b fun i ↦ (L i).M₀
  obtain ⟨U₁, e₁⟩ := exists_torusTorsor (k := k) (S := R ⊗[k] C.A₁) b fun i ↦ (L i).M₁
  obtain ⟨V, e⟩ := exists_torusTorsor (k := k) (S := R ⊗[k] C.A) b fun i ↦ (L i).M
  replace e₀ i := (e₀ i).some
  replace e₁ i := (e₁ i).some
  replace e i := (e i).some
  obtain ⟨f₀, h₀⟩ := exists_torusHom_of_equiv (ψ := (C.res₀ R).restrictScalars k) b e₀ e
    (fun i ↦ (L i).ι₀.toAddMonoidHom) (fun i ↦ (L i).map_smul₀)
    fun i ↦ (L i).isLocalChart₀.span_range
  obtain ⟨f₁, h₁⟩ := exists_torusHom_of_equiv (ψ := (C.res₁ R).restrictScalars k) b e₁ e
    (fun i ↦ (L i).ι₁.toAddMonoidHom) (fun i ↦ (L i).map_smul₁)
    fun i ↦ (L i).isLocalChart₁.span_range
  exact ⟨⟨U₀, U₁, V, f₀, f₁⟩, fun i ↦ ⟨Bundle.Iso.symm ⟨e₀ i, e₁ i, e i,
    fun p ↦ Subtype.ext (h₀ i p).symm, fun p ↦ Subtype.ext (h₁ i p).symm⟩⟩⟩

end SatakeTheory.CoarseFunctor
