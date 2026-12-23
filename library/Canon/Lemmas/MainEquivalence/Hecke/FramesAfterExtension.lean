import Canon.Lemmas.MainEquivalence.Hecke.PointCharts
import Canon.Lemmas.SatakeTheory.Existence.Spinor.CurveCoordinate

/-!
# Frames of bundles after an extension of the parameters

Let a bundle on a curve and finitely many points of the curve depend on parameters in a domain.
After an extension of the domain the bundle has frames on the discs at the points, and the points
lie in affine opens with coordinates.

## Main results

* `SatakeTheory.MainEquivalence.exists_frames_of_injective`: frames.
* `SatakeTheory.MainEquivalence.exists_coordinates_of_isUnit`: coordinates.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k} [IsDomain S] {J : Type*} [Finite J]
  (y : J → (testScheme S ⟶ X))

/-- **Bundles have frames on discs** after an extension of the parameters and every further change
of them. -/
theorem exists_frames_of_injective [CharZero k] [Algebra.FiniteType k S] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H]
    (L : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme S)) :
    ∃ (T : CommAlgCat.{u} k) (f : S ⟶ T), IsDomain T ∧ Algebra.FiniteType k T ∧
      Function.Injective f.hom ∧ ∀ {T' : CommAlgCat.{u} k} (g : T ⟶ T') {j : J}
        {x : testScheme T' ⟶ X}, testHom (f ≫ g) ≫ y j = x →
          ∃ l : testScheme (functionsFunctor.obj (pointDisc x)) ⟶ L.tot,
            l ≫ L.proj = pointDiscι x ≫ X ◁ testHom (f ≫ g) := by
  classical
  let D : PuncturedDiscData X := ⟨S, (Set.finite_range y).toFinset, ∅, Finset.empty_subset _⟩
  obtain ⟨b, hb⟩ := exists_isDiscToCurve D
  obtain ⟨W, ι, hι, hι', h⟩ := LanglandsTheory.exists_section_after_smooth_cover D rfl (L.pullback b)
  obtain ⟨p, hp⟩ := hι' ⊥
  let q : W ⟶ .of k (W ⧸ p.asIdeal) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k p.asIdeal)
  have hW : Algebra.FiniteType k W := by
    have h₁ : (algebraMap k S).FiniteType := RingHom.finiteType_algebraMap.2 inferInstance
    have h₂ : ι.hom.toRingHom.FiniteType := .of_finitePresentation hι.finitePresentation
    exact RingHom.finiteType_algebraMap.1 (ι.hom.comp_algebraMap ▸ h₂.comp h₁)
  refine ⟨_, ι ≫ q, Ideal.Quotient.isDomain _, .of_surjective (Ideal.Quotient.mkₐ k p.asIdeal)
    Ideal.Quotient.mk_surjective, (injective_iff_map_eq_zero _).2 fun a ha => ?_,
    fun {T'} g {j x} hx => ?_⟩
  · have h₁ : ι.hom a ∈ p.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 ha
    exact (congrArg (a ∈ PrimeSpectrum.asIdeal ·) hp).mp h₁
  · let φ : D ⟶ pointDisc x :=
      { map := (ι ≫ q) ≫ g
        exists_eq z hz := ⟨y j, by simp [D], hx.trans (Finset.mem_singleton.1 hz).symm⟩
        mem_punctured z hz := (Finset.notMem_empty z hz).elim }
    obtain ⟨s, hs⟩ := h (pointDisc x) φ rfl (q ≫ g) (Category.assoc _ _ _).symm
    have h₁ := hb.functionsTestHom_comp φ
    have h₂ := (isDiscToCurve_pointDiscι x).comp_testHom ((ι ≫ q) ≫ g)
    rw [Category.id_comp] at h₁
    rw [Category.comp_id] at h₂
    exact ⟨s ≫ L.pullbackFst b, (Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
      (L.pullbackFst_proj b)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ b) hs).trans (discToCurve_eq h₁ h₂))))⟩

omit [IsAlgClosed k] in
/-- **Points of the curve lie in affine opens with coordinates** where a function on the parameters
is invertible. -/
theorem exists_coordinates_of_isUnit {U : X.left.Opens} (hy : ∀ j, (y j).left ⁻¹ᵁ U ≠ ⊥) :
    ∃ g : S, g ≠ 0 ∧ ∀ j, ∃ (V : X.left.Opens) (s : Γ(X.left, V)), IsAffineOpen V ∧
      IsCoordinate X.hom s ∧ V ≤ U ∧ ∀ {T : CommAlgCat.{u} k} (f : S ⟶ T), IsUnit (f.hom g) →
        ⊤ ≤ (testHom f ≫ y j).left ⁻¹ᵁ V := by
  let η : PrimeSpectrum S := ⊥
  have hV (j : J) : ∃ (V : X.left.Opens) (s : Γ(X.left, V)), IsAffineOpen V ∧
      IsCoordinate X.hom s ∧ V ≤ U ∧ η ∈ (y j).left ⁻¹ᵁ V := by
    obtain ⟨q, hq⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 (hy j)
    obtain ⟨V, hV, hV', s, hs⟩ := exists_isCoordinate X.hom ((y j).left η)
    obtain ⟨W, hW, hW', h⟩ := exists_isAffineOpen_mem_and_subset (U := V ⊓ U) (x := (y j).left η)
      ⟨hV, ((PrimeSpectrum.le_iff_specializes η q).1 bot_le).mem_open ((y j).left ⁻¹ᵁ U).2 hq⟩
    exact ⟨W, _, hW, hs.res hV' hW fun _ h' => (h h').1, fun _ h' => (h h').2, hW'⟩
  choose V s hV hs hVU hηV using hV
  obtain ⟨_, ⟨g, rfl⟩, hg, h⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_iInter.2 hηV : η ∈ ⋂ j, ((y j).left ⁻¹ᵁ V j).1)
      (isOpen_iInter_of_finite fun j => ((y j).left ⁻¹ᵁ V j).2)
  refine ⟨g, hg, fun j => ⟨V j, s j, hV j, hs j, hVU j, fun {T} f hf (q : PrimeSpectrum T) _ => ?_⟩⟩
  exact Set.mem_iInter.1 (h (a := PrimeSpectrum.comap f.hom.toRingHom q)
    fun h' => q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h' hf)) j

end SatakeTheory.MainEquivalence

end
