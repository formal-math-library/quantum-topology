import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationExamples
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SpectralMaps
import Canon.StatementNotions.WebsterWilliamson.FiltrationSpectralSequence
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Spectral objects under triangulated functors

A triangulated functor takes the spectral object of a filtration to another one. If a homological
functor factors through it, then both have the same spectral sequence.

## Main results

* `WebsterWilliamson.SpectralObject.exists_triangulated_inverse`
* `WebsterWilliamson.SpectralObject.nonempty_page_iso`
-/

open CategoryTheory Limits ComposableArrows Triangulated

noncomputable section

namespace WebsterWilliamson.SpectralObject

/-- Maps of spectral objects whose components are isomorphisms. -/
theorem nonempty_iso_of_forall {A ι : Type*} [Category* A] [Abelian A] [Category* ι]
    {X X' : Abelian.SpectralObject A ι} (e : ∀ n, X.H n ≅ X'.H n)
    (h : ∀ (n₀ n₁ : ℤ) (hn₁ : n₀ + 1 = n₁) {i j k : ι} (f : i ⟶ j) (g : j ⟶ k),
      X.δ f g n₀ n₁ hn₁ ≫ (e n₁).hom.app (mk₁ f) =
        (e n₀).hom.app (mk₁ g) ≫ X'.δ f g n₀ n₁ hn₁) : Nonempty (X ≅ X') :=
  ⟨{ hom := { hom n := (e n).hom, comm n₀ n₁ hn₁ _ _ _ f g := h n₀ n₁ hn₁ f g }
     inv :=
      { hom n := (e n).inv
        comm n₀ n₁ hn₁ _ _ _ f g := by
          rw [← cancel_epi ((e n₀).hom.app (mk₁ g)), ← reassoc_of% h n₀ n₁ hn₁ f g]
          simp }
     hom_inv_id := Abelian.SpectralObject.Hom.ext (funext fun n ↦ (e n).hom_inv_id)
     inv_hom_id := Abelian.SpectralObject.Hom.ext (funext fun n ↦ (e n).inv_hom_id) }⟩

variable {C D : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* D] [HasZeroObject D]
  [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]

instance [G.Faithful] {ι : Type*} [Category* ι] : (G.mapTriangulatedSpectralObject ι).Faithful where
  map_injective h := SpectralObject.hom_ext (NatTrans.ext (funext fun D ↦
    G.map_injective (congr_app (congrArg (·.hom) h) D)))

instance [G.Full] [G.Faithful] {ι : Type*} [Category* ι] :
    (G.mapTriangulatedSpectralObject ι).Full where
  map_surjective {W W'} α := by
    let f (D : ComposableArrows ι 1) : G.obj (W.ω₁.obj D) ⟶ G.obj (W'.ω₁.obj D) := α.hom.app D
    have h₁ {D D'} (g : D ⟶ D') : G.map (W.ω₁.map g) ≫ f D' = f D ≫ G.map (W'.ω₁.map g) :=
      α.hom.naturality g
    have h₂ {i j k : ι} (g : i ⟶ j) (h : j ⟶ k) :
        (G.map (W.δ g h) ≫ (G.commShiftIso (1 : ℤ)).hom.app _) ≫ (f (mk₁ g))⟦(1 : ℤ)⟧' =
          f (mk₁ h) ≫ G.map (W'.δ g h) ≫ (G.commShiftIso (1 : ℤ)).hom.app _ := α.comm g h
    refine ⟨⟨⟨fun D ↦ G.preimage (f D), fun X Y g ↦ G.map_injective ?_⟩,
      fun g h ↦ G.map_injective ?_⟩, ?_⟩
    · simpa using h₁ g
    · rw [← cancel_mono ((G.commShiftIso (1 : ℤ)).hom.app _)]
      simpa using h₂ g h
    · ext D
      exact G.map_preimage (f D)

/-- The inverse of a triangulated equivalence is triangulated. -/
theorem exists_triangulated_inverse [G.IsEquivalence] :
    ∃ (G' : D ⥤ C) (_ : G'.CommShift ℤ), G'.IsTriangulated ∧ G'.IsEquivalence ∧
      Nonempty (G' ⋙ G ≅ 𝟭 D) ∧ Nonempty (G ⋙ G' ≅ 𝟭 C) := by
  obtain ⟨e, rfl⟩ : ∃ e : C ≌ D, e.functor = G := ⟨G.asEquivalence, rfl⟩
  let := e.commShiftInverse ℤ
  have := e.commShift_of_functor ℤ
  have : e.IsTriangulated := .mk' _ ‹_›
  exact ⟨e.inverse, _, inferInstance, inferInstance, ⟨e.counitIso⟩, ⟨e.unitIso.symm⟩⟩

variable {A : Type*} [Category* A] [Abelian A] {H : C ⥤ A} {H' : D ⥤ A} [H.IsHomological]
  [H'.IsHomological]

/-- A homological functor that factors through a triangulated functor has the same values on a
spectral object as the second factor has on the image. -/
theorem nonempty_mapHomologicalFunctor_iso {ι : Type*} [Category* ι] (W : SpectralObject C ι)
    (e : H ≅ G ⋙ H') :
    letI := Functor.ShiftSequence.tautological H ℤ
    letI := Functor.ShiftSequence.tautological H' ℤ
    Nonempty (W.mapHomologicalFunctor H ≅
      (W.mapTriangulatedFunctor G).mapHomologicalFunctor H') := by
  let := Functor.ShiftSequence.tautological H ℤ
  let := Functor.ShiftSequence.tautological H' ℤ
  let ε (n : ℤ) : shiftFunctor C n ⋙ H ≅ G ⋙ shiftFunctor D n ⋙ H' :=
    Functor.isoWhiskerLeft (shiftFunctor C n) e ≪≫ Functor.isoWhiskerRight (G.commShiftIso n) H'
  have hε (n : ℤ) (X : C) :
      (ε n).hom.app X = e.hom.app (X⟦n⟧) ≫ H'.map ((G.commShiftIso n).hom.app X) := rfl
  refine nonempty_iso_of_forall (fun n ↦ Functor.isoWhiskerLeft W.ω₁ (ε n))
    fun n₀ n₁ h i j k f g ↦ ?_
  have h₁ : (W.mapHomologicalFunctor H).δ f g n₀ n₁ h =
      H.map ((W.δ f g)⟦n₀⟧' ≫ (shiftFunctorAdd' C 1 n₀ n₁ (by lia)).inv.app _) := by
    rw [H.map_comp]
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  have h₂ : ((W.mapTriangulatedFunctor G).mapHomologicalFunctor H').δ f g n₀ n₁ h =
      H'.map ((G.map (W.δ f g) ≫ (G.commShiftIso (1 : ℤ)).hom.app _)⟦n₀⟧' ≫
        (shiftFunctorAdd' D 1 n₀ n₁ (by lia)).inv.app _) := by
    rw [H'.map_comp]
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  have key : H.map ((W.δ f g)⟦n₀⟧' ≫ (shiftFunctorAdd' C 1 n₀ n₁ (by lia)).inv.app _) ≫
      (ε n₁).hom.app (W.ω₁.obj (mk₁ f)) = (ε n₀).hom.app (W.ω₁.obj (mk₁ g)) ≫
        H'.map ((G.map (W.δ f g) ≫ (G.commShiftIso (1 : ℤ)).hom.app _)⟦n₀⟧' ≫
          (shiftFunctorAdd' D 1 n₀ n₁ (by lia)).inv.app _) := by
    rw [hε, hε, Category.assoc, ← H'.map_comp, ← map_comp_commShiftIso G]
    refine (e.hom.naturality_assoc _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (H'.map_comp _ _).symm
  exact ((congrArg (· ≫ _) h₁).trans key).trans (congrArg (_ ≫ ·) h₂.symm)

/-- A homological functor that factors through a triangulated functor has the same spectral sequence
for a filtration as the second factor has for the image. -/
theorem nonempty_page_iso (W : SpectralObject C EInt) (e : H ≅ G ⋙ H') (r : ℤ) (pq : ℤ × ℤ)
    (hr : 1 ≤ r := by lia) :
    letI := Functor.ShiftSequence.tautological H ℤ
    letI := Functor.ShiftSequence.tautological H' ℤ
    Nonempty ((((W.mapHomologicalFunctor H).spectralSequence
        Abelian.SpectralObject.coreE₁).page r).X pq ≅
      ((((W.mapTriangulatedFunctor G).mapHomologicalFunctor H').spectralSequence
        Abelian.SpectralObject.coreE₁).page r).X pq) :=
  (nonempty_mapHomologicalFunctor_iso G W e).map
    (spectralSequenceFunctor Abelian.SpectralObject.coreE₁ ⋙
      SpectralSequence.pageFunctor _ _ _ r ⋙ HomologicalComplex.eval _ _ pq).mapIso

/-- Isomorphic filtrations have isomorphic spectral sequences. -/
theorem nonempty_spectralSequence_iso {C A : Type*}
    [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A] (H : C ⥤ A)
    [H.IsHomological] {W W' : Triangulated.SpectralObject C EInt} (e : Nonempty (W ≅ W')) :
    letI := Functor.ShiftSequence.tautological H ℤ
    Nonempty ((W.mapHomologicalFunctor H).spectralSequence Abelian.SpectralObject.coreE₁ ≅
      (W'.mapHomologicalFunctor H).spectralSequence Abelian.SpectralObject.coreE₁) := by
  let := Functor.ShiftSequence.tautological H ℤ
  exact e.map (mapHomological H EInt ⋙
    spectralSequenceFunctor Abelian.SpectralObject.coreE₁).mapIso

/-- The spectral object is a finite filtration of `K`. After a common shift, `K` and the graded
pieces have the property `P`. The graded piece `i` has the property `Q i`. -/
def IsFiltration (P : ObjectProperty C) (Q : ℤ → ObjectProperty C) (K : C)
    (W : SpectralObject C EInt) : Prop :=
  Nonempty (W.quotient (bot_le : ⊥ ≤ ⊤) ≅ K) ∧
    (∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) ∧
    (∃ d : ℤ, P (K⟦d⟧) ∧ ∀ i, P ((W.graded i)⟦d⟧)) ∧ ∀ i, Q i (W.graded i)

variable {P : ObjectProperty C} {Q : ℤ → ObjectProperty C} {P' : ObjectProperty D}
  {Q' : ℤ → ObjectProperty D} {K : C} {K' : D}

theorem nonempty_graded_iso {W W' : SpectralObject C EInt} (e : W ≅ W') (i : ℤ) :
    Nonempty (W.graded i ≅ W'.graded i) :=
  ⟨e.hom.hom.app _, e.inv.hom.app _, congr_app (congrArg (·.hom) e.hom_inv_id) _,
    congr_app (congrArg (·.hom) e.inv_hom_id) _⟩

/-- An object with the property `Q v` has a filtration with only one graded piece. -/
theorem IsFiltration.exists_single [P.IsClosedUnderIsomorphisms]
    [∀ i, (Q i).IsClosedUnderIsomorphisms] (h₀ : ∀ X, IsZero X → ∀ i, P X ∧ Q i X) {v d : ℤ}
    (h : P (K⟦d⟧)) (h' : Q v K) :
    ∃ W : SpectralObject C EInt, IsFiltration P Q K W ∧ Nonempty (W.graded v ≅ K) ∧
      ∀ i ≠ v, IsZero (W.graded i) := by
  obtain ⟨W, hK, hW, ⟨e⟩, hi⟩ := WebsterWilliamson.SpectralObject.exists_single K v
  refine ⟨W, ⟨hK, hW, ⟨d, h, fun i ↦ ?_⟩, fun i ↦ ?_⟩, ⟨e⟩, hi⟩
  · obtain rfl | hv := eq_or_ne i v
    · exact P.prop_of_iso ((shiftFunctor C d).mapIso e.symm) h
    · exact (h₀ _ ((shiftFunctor C d).map_isZero (hi i hv)) 0).1
  · obtain rfl | hv := eq_or_ne i v
    · exact (Q i).prop_of_iso e.symm h'
    · exact (h₀ _ (hi i hv) i).2

/-- A triangulated functor takes filtrations to filtrations. -/
theorem IsFiltration.map [P'.IsClosedUnderIsomorphisms] {W : SpectralObject C EInt}
    (h : IsFiltration P Q K W) (hP : ∀ X, P X → P' (G.obj X))
    (hQ : ∀ i X, Q i X → Q' i (G.obj X)) (e : G.obj K ≅ K') :
    IsFiltration P' Q' K' (W.mapTriangulatedFunctor G) := by
  obtain ⟨⟨e'⟩, ⟨a, b, ha, hb⟩, ⟨d, hd, hd'⟩, h⟩ := h
  exact ⟨⟨G.mapIso e' ≪≫ e⟩, ⟨a, b, fun i hi ↦ G.map_isZero (ha i hi),
    fun i hi ↦ G.map_isZero (hb i hi)⟩, ⟨d, P'.prop_of_iso
      ((G.commShiftIso d).app K ≪≫ (shiftFunctor D d).mapIso e) (hP _ hd),
    fun i ↦ P'.prop_of_iso ((G.commShiftIso d).app _) (hP _ (hd' i))⟩, fun i ↦ hQ i _ (h i)⟩

/-- For an equivalence of triangulated categories, the inverse takes filtrations to filtrations. -/
theorem IsFiltration.exists_inverse [G.IsEquivalence] [P.IsClosedUnderIsomorphisms]
    [P'.IsClosedUnderIsomorphisms] [∀ i, (Q' i).IsClosedUnderIsomorphisms]
    (hP : ∀ X, P' (G.obj X) ↔ P X) (hQ : ∀ i X, Q' i (G.obj X) ↔ Q i X) (e : G.obj K ≅ K') :
    ∃ (G' : D ⥤ C) (_ : G'.CommShift ℤ) (_ : G'.IsTriangulated), G'.IsEquivalence ∧
      Nonempty (G' ⋙ G ≅ 𝟭 D) ∧ ∀ {W : SpectralObject D EInt},
        IsFiltration P' Q' K' W → IsFiltration P Q K (W.mapTriangulatedFunctor G') := by
  obtain ⟨G', _, _, hG', ⟨i⟩, ⟨i'⟩⟩ := exists_triangulated_inverse G
  exact ⟨G', _, ‹_›, hG', ⟨i⟩, fun h ↦ h.map G' (fun X hX ↦ (hP _).1
    (P'.prop_of_iso (i.app X).symm hX)) (fun j X hX ↦ (hQ j _).1
      ((Q' j).prop_of_iso (i.app X).symm hX)) (G'.mapIso e.symm ≪≫ i'.app K)⟩

/-- A triangulated functor takes an object with a filtration to another one. -/
theorem IsFiltration.exists_map [P'.IsClosedUnderIsomorphisms] {R : SpectralObject C EInt → Prop}
    (h : ∃ W, IsFiltration P Q K W ∧ R W) (hP : ∀ X, P X → P' (G.obj X))
    (hQ : ∀ i X, Q i X → Q' i (G.obj X)) (e : Nonempty (G.obj K ≅ K')) :
    ∃ W, IsFiltration P' Q' K' W :=
  ⟨_, h.choose_spec.1.map G hP hQ e.some⟩

section Equivalence

variable [G.IsEquivalence] [P.IsClosedUnderIsomorphisms] [P'.IsClosedUnderIsomorphisms]
  [∀ i, (Q' i).IsClosedUnderIsomorphisms] (hP : ∀ X, P' (G.obj X) ↔ P X)
  (hQ : ∀ i X, Q' i (G.obj X) ↔ Q i X) (e : Nonempty (G.obj K ≅ K')) {Q₀ : ℤ → ObjectProperty C}
  (hK : ∀ {W W'}, IsFiltration P Q K W → IsFiltration P Q₀ K W' → Nonempty (W ≅ W'))

include hP hQ e hK

/-- An equivalence keeps the property that an object has only one filtration. -/
theorem IsFiltration.nonempty_iso {R : SpectralObject C EInt → Prop}
    (h₀ : ∃ W, IsFiltration P Q₀ K W ∧ R W) {W W' : SpectralObject D EInt}
    (h : IsFiltration P' Q' K' W) (h' : IsFiltration P' Q' K' W') : Nonempty (W ≅ W') := by
  obtain ⟨G', _, _, _, -, hG⟩ := IsFiltration.exists_inverse G hP hQ e.some
  obtain ⟨W₀, h₀, -⟩ := h₀
  obtain ⟨i⟩ := hK (hG h) h₀
  obtain ⟨i'⟩ := hK (hG h') h₀
  exact ⟨(G'.mapTriangulatedSpectralObject EInt).preimageIso (i ≪≫ i'.symm)⟩

/-- If an object has the property `Q₀ v`, then its only filtration has one graded piece. -/
theorem IsFiltration.isZero_graded [∀ i, (Q₀ i).IsClosedUnderIsomorphisms]
    (h₀ : ∀ X, IsZero X → ∀ i, P X ∧ Q₀ i X) (hQ₀ : ∀ i X, Q₀ i X → Q i X) {v d : ℤ}
    (hd : P (K⟦d⟧)) (hv : Q₀ v K) {W : SpectralObject D EInt} (h : IsFiltration P' Q' K' W) :
    Nonempty (W.graded v ≅ K') ∧ ∀ j ≠ v, IsZero (W.graded j) := by
  obtain ⟨W₀, hW₀, ⟨e₀⟩, hi⟩ := IsFiltration.exists_single h₀ hd hv
  obtain ⟨e'⟩ := IsFiltration.nonempty_iso G hP hQ e hK (R := fun _ ↦ True)
    ⟨W₀, hW₀, trivial⟩ h
      (hW₀.map G (fun X ↦ (hP X).2) (fun i X hX ↦ (hQ i X).2 (hQ₀ i X hX)) e.some)
  exact ⟨(nonempty_graded_iso e' v).map (· ≪≫ G.mapIso e₀ ≪≫ e.some),
    fun j hj ↦ (G.map_isZero (hi j hj)).of_iso (nonempty_graded_iso e' j).some⟩

/-- Let an equivalence identify two homological functors, and let an object have only one
filtration. Then both functors have the same spectral sequence for this filtration. -/
theorem IsFiltration.nonempty_page_equiv (η : Nonempty (H ≅ G ⋙ H')) {R : Type*} [CommRing R]
    (T : A ⥤ ModuleCat R) {M : Type*} [AddCommGroup M] [Module R M] {r : ℤ} {pq : ℤ × ℤ}
    (hr : 1 ≤ r)
    (h₀ : letI := Functor.ShiftSequence.tautological H ℤ
      ∃ W, IsFiltration P Q₀ K W ∧ Nonempty (T.obj ((((W.mapHomologicalFunctor H).spectralSequence
        Abelian.SpectralObject.coreE₁).page r).X pq) ≃ₗ[R] M))
    {W : SpectralObject D EInt} (hW : IsFiltration P' Q' K' W) :
    letI := Functor.ShiftSequence.tautological H' ℤ
    Nonempty (T.obj ((((W.mapHomologicalFunctor H').spectralSequence
      Abelian.SpectralObject.coreE₁).page r).X pq) ≃ₗ[R] M) := by
  obtain ⟨G', _, _, _, ⟨i⟩, hG⟩ := IsFiltration.exists_inverse G hP hQ e.some
  obtain ⟨η⟩ := η
  obtain ⟨W', hW', ⟨f⟩⟩ := h₀
  obtain ⟨e'⟩ := nonempty_spectralSequence_iso H (hK (hG hW) hW')
  obtain ⟨p⟩ := nonempty_page_iso G' W ((Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight i.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft G' η.symm) r pq
  exact ⟨(T.mapIso (p ≪≫ (SpectralSequence.pageFunctor _ _ _ r ⋙
    HomologicalComplex.eval _ _ pq).mapIso e')).toLinearEquiv.trans f⟩

end Equivalence

end WebsterWilliamson.SpectralObject
