import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.MainEquivalence.ContractingChart
import Mathlib.RingTheory.FiniteType

/-!
# Open parts are cut out

An open part of a prestack in groupoids is given on points over algebras of finite type by the
complement of the zeros of an ideal.  Such an ideal has finitely many generators.  So if each point
over a reduced algebra comes from one of finite type, then the open part and the points that avoid
it are cut out by finitely many functions.

## Main results

* `DerivedGeometry.ClassicalPrestack.IsOpenPart.cutOut`.
-/

universe u

open CategoryTheory LanglandsTheory.Kashiwara

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] [IsNoetherianRing k] {X : ClassicalPrestack k}

/-- **Open parts are cut out**, if points over reduced algebras come from points over algebras of
finite type. -/
theorem IsOpenPart.cutOut {U : ObjectProperty X.obj} (hU : X.IsOpenPart U)
    (hX : ∀ a : X.obj, IsReduced (X.p.obj a) →
      ∃ x : X.obj, Algebra.FiniteType k (X.p.obj x) ∧ Nonempty (x ⟶ a)) :
    CutOut X (avoiding X {a | U a}) {a | U a} := by
  classical
  intro a ha
  obtain ⟨x, hx, ⟨f⟩⟩ := hX a ha
  obtain ⟨I, hI⟩ := hU.exists_ideal x
  have := Algebra.FiniteType.isNoetherianRing k (X.p.obj x)
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian I
  have hs {b : X.obj} (φ : a ⟶ b) : U b ↔
      Ideal.span ((X.p.map φ).hom '' (s.image (X.p.map f).hom : Finset (X.p.obj a))) = ⊤ := by
    rw [hI b (f ≫ φ), Ideal.submodule_span_eq, Ideal.map_span, Finset.coe_image, Set.image_image,
      X.p.map_comp]
    rfl
  refine ⟨s.image (X.p.map f).hom, fun b φ hb => ⟨⟨fun h y hy => ?_, fun h c ψ hc hUc => ?_⟩, hs φ⟩⟩
  · by_contra hy0
    let z := (X.p.map φ).hom y
    let π : X.p.obj b ⟶ CommAlgCat.of k (Localization.Away z) :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj b) (Localization.Away z))
    obtain ⟨c, χ, hχ⟩ := X.exists_lift b π
    have hc : X.p.obj c = _ := IsHomLift.codomain_eq X.p π χ
    have hz : IsUnit ((X.p.map χ).hom z) := by
      rw [IsHomLift.fac' X.p π χ]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away z) z).map
        (eqToHom hc.symm).hom
    have : Nontrivial (X.p.obj c) := by
      rw [hc]
      refine not_subsingleton_iff_nontrivial.1 fun hz0 => hy0 ?_
      obtain ⟨n, hn⟩ := (IsLocalization.subsingleton_iff (M := Submonoid.powers z)).1 hz0
      exact eq_zero_of_pow_eq_zero hn
    refine h c χ this ((hs (φ ≫ χ)).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ?_) hz))
    exact ⟨y, hy, by rw [X.p.map_comp]; rfl⟩
  · have h0 := (hs (φ ≫ ψ)).1 hUc
    refine one_ne_zero (α := X.p.obj c) (Ideal.mem_bot.1 ?_)
    rw [← Ideal.eq_top_iff_one, ← top_le_iff, ← h0, Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [X.p.map_comp]
    exact (congrArg (X.p.map ψ).hom (h y hy)).trans (map_zero _)

end DerivedGeometry.ClassicalPrestack
