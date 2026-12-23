import Canon.Lemmas.LanglandsSatake.Fibre.TransportDegrees
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LevelGrading
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.SystemWeights

/-!
# The weight grading of cohomology on the Satake category

For fundamental classes the transition maps of cohomology carry weight `l` onto weight `l`. So
the parts of weight `l` decompose the cohomology of every object, and those with
`⟨2ρ, l⟩ = e` make up the part of degree `e`.

## Main results

* `LanglandsSatake.map_mem_closureWeightPart`: functoriality.
* `LanglandsSatake.weightGrading`: the grading of cohomology by weights.
* `LanglandsSatake.isInternal_closureWeightPart`: the decomposition.
* `LanglandsSatake.biSup_closureWeightPart_eq`: the parts of one degree.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.StableSystemCat AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement

open scoped DirectSum

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

/-- A decomposition passes along a bijective linear map. -/
private theorem isInternal_of_map_eq {R M N ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [DecidableEq ι] {f : M →ₗ[R] N} (hf : Function.Bijective f)
    {W : ι → Submodule R M} {T : ι → Submodule R N} (h : ∀ i, (W i).map f = T i)
    (hW : DirectSum.IsInternal W) : DirectSum.IsInternal T := by
  obtain rfl : (fun i => (W i).map f) = T := funext h
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hW ⊢
  refine ⟨(iSupIndep_map_orderIso_iff
    (Submodule.orderIsoMapComap (LinearEquiv.ofBijective f hf))).2 hW.1, ?_⟩
  rw [← Submodule.map_iSup, hW.2, Submodule.map_top, LinearMap.range_eq_top.2 hf.2]

/-- A bijective map that respects two gradings carries the pieces onto one another. -/
private theorem map_part_eq {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Bijective f)
    {S : ι → Submodule R M} {T : ι → Submodule R N} (hS : ⨆ i, S i = ⊤) (hT : iSupIndep T)
    (h : ∀ i, ∀ u ∈ S i, f u ∈ T i) (i : ι) : (S i).map f = T i := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (h i)) fun z hz => ?_
  obtain ⟨u, rfl⟩ := hf.2 z
  exact Submodule.mem_map_of_mem (mem_part_of_map_mem hf.1 hS hT h hz)

section Precomp

universe t w v u'

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {D : Type u'} [Category D]
  {k : Type t} [Field k] {H : ∀ n, C n ⥤ ModuleCat.{t} k}
  {τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)} (G : D ⥤ StableSystemCat R F)

/-- Maps preserve germs in natural subspaces, read in a functor equal to the composite. -/
private theorem map_mem_of_eq_germsInPrecomp (W : ∀ n, ∀ M : C n, Submodule k ((H n).obj M))
    (hmap : ∀ n {M M' : C n} (f : M ⟶ M') {x : (H n).obj M}, x ∈ W n M →
      ((H n).map f).hom x ∈ W n M')
    {K : D ⥤ ModuleCat.{t} k} {T : ∀ A : D, Submodule k (K.obj A)}
    (hT : (⟨K, T⟩ : Σ K : D ⥤ ModuleCat.{t} k, ∀ A : D, Submodule k (K.obj A)) =
      ⟨G ⋙ descend (R := R) H τ, fun A =>
        germsInPrecomp H τ G A fun n => W n (StableSystem.obj (G.obj A) n)⟩)
    {A B : D} (f : A ⟶ B) {z : K.obj A} (hz : z ∈ T A) : (K.map f).hom z ∈ T B := by
  cases hT
  exact descendMorphism_mem_germsIn (G.map f) ⟨0, fun n _ g _ hx => hmap n g hx⟩ hz

end Precomp

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

/-- Maps of objects preserve the parts of each weight. -/
theorem map_mem_closureWeightPart {A B : ρ.SatakeCategory P} (f : A ⟶ B) (l : X →+ ℤ)
    {z : (ρ.cohomology P γ).obj A} (hz : z ∈ ρ.closureWeightPart P γ A l) :
    ((ρ.cohomology P γ).map f).hom z ∈ ρ.closureWeightPart P γ B l :=
  map_mem_of_eq_germsInPrecomp (R := k)
    (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (H := fun n => totalPointPushforward (ρ.latticeAmbient n k)) (τ := ρ.levelTransition γ)
    (D := ρ.SatakeCategory P) (ρ.IsSatakeSystem P).ι (fun n M => ρ.closureWeightsTotal P n l M)
    (fun n _ _ f _ hx => map_mem_closureWeightsTotal ρ P n l f hx) (K := ρ.cohomology P γ)
    (T := fun A => ρ.closureWeightPart P γ A l) (by exact rfl) f hz

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hG hγ

/-- The parts of each weight are those of a level. -/
private theorem exists_forall_map_closureWeightsTotal (A : ρ.SatakeCategory P) :
    ∃ n, ∃ hn : StableSystem.start A.obj ≤ n, ρ.IsSatakeModule P n (StableSystem.obj A.obj n) ∧
      ∀ l : X →+ ℤ, (ρ.closureWeightsTotal P n l (StableSystem.obj A.obj n)).map
        (cohomologyLevel γ A hn) = ρ.closureWeightPart P γ A l := by
  obtain ⟨a, ha⟩ := A.property
  exact ⟨max a (StableSystem.start A.obj), le_max_right _ _, ha _ (le_max_left _ _),
    map_closureWeightsTotal_cohomologyLevel hG P ρ γ hγ A _
      fun n hn => ha n ((le_max_left _ _).trans hn)⟩

/-- **The weights decompose cohomology.** -/
theorem isInternal_closureWeightPart [DecidableEq (X →+ ℤ)] (A : ρ.SatakeCategory P) :
    DirectSum.IsInternal fun l => ρ.closureWeightPart P γ A l := by
  obtain ⟨n, hn, hA, h⟩ := exists_forall_map_closureWeightsTotal ρ P γ hG hγ A
  exact isInternal_of_map_eq (bijective_cohomologyLevel P ρ γ hγ A hn) h
    (isInternal_closureWeightsTotal ρ P hG hA)

/-- **The grading of cohomology by weights.** -/
def weightGrading : (ρ.cohomology P γ).Grading (X →+ ℤ) where
  part A l := ρ.closureWeightPart P γ A l
  independent A := by
    classical exact (isInternal_closureWeightPart ρ P γ hG hγ A).submodule_iSupIndep
  iSup_eq_top A := by
    classical exact (isInternal_closureWeightPart ρ P γ hG hγ A).submodule_iSup_eq_top
  map_mem := fun {A B} f {l z} hz => map_mem_closureWeightPart ρ P γ f l hz

/-- **The weights of one degree make up its part.** -/
theorem biSup_closureWeightPart_eq (A : ρ.SatakeCategory P) (e : ℤ) :
    ⨆ (l : X →+ ℤ) (_ : l P.twoRho = e), ρ.closureWeightPart P γ A l =
      (ρ.cohomologyGrading P γ).part A e := by
  obtain ⟨n, hn, hA, h⟩ := exists_forall_map_closureWeightsTotal ρ P γ hG hγ A
  simp only [← h, ← Submodule.map_iSup]
  rw [biSup_closureWeightsTotal_eq ρ P hG hA e]
  exact map_part_eq (bijective_cohomologyLevel P ρ γ hγ A hn)
    ((totalPointPushforwardGrading (ρ.latticeAmbient n k)).iSup_eq_top _)
    ((ρ.cohomologyGrading P γ).independent _)
    (fun e u hu => cohomologyLevel_mem_cohomologyGrading ρ γ A hn e hu) e

end SatakePackage.LanglandsSatake

end
