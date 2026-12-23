import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConeFunctor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedSteps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Postnikov

/-!
# Graded pieces for a sequence of localisations

Localisations `A ⟶ 𝟭 ⟶ C` of a triangulated category are applied one after the other, and each of
them contributes either its part `C` or its part `A`. Every object of the category then has a
complex, built by mapping cones, whose terms are the graded pieces of a finite filtration of the
result.

## Main results

* `WebsterWilliamson.IsFiltered.right`, `WebsterWilliamson.IsFiltered.left`: the step of a
  localisation.
* `WebsterWilliamson.IsFiltered.isGradedComplex`: the conclusion.
-/

open CategoryTheory Limits Pretriangulated ZeroObject

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {K K' : CochainComplex D ℤ} {F F' : D}

theorem IsPostnikov.of_iso (h : IsPostnikov K F) (e : K ≅ K') (i : F ≅ F') : IsPostnikov K' F' := by
  obtain ⟨S, v, u, w, hT, hd, hb, a, ha⟩ := h
  let E (p : ℤ) : K'.X p ≅ K.X p := (HomologicalComplex.eval D _ p).mapIso e.symm
  refine ⟨S, fun p ↦ v p ≫ e.hom.f p, fun p ↦ e.inv.f p ≫ u p, w,
    fun p ↦ distTriang_of_iso (E p) (hT p), fun p ↦ ?_, hb, a, fun p hp ↦
      ⟨(ha p hp).1.of_iso (E p), (ha p hp).2.map fun j ↦ j ≪≫ (shiftFunctor D p).mapIso i⟩⟩
  rw [Category.assoc, reassoc_of% (hd p), ← e.hom.comm]
  exact (E p).hom_inv_id_assoc _

/-- A filtration of an object and its complex may be shifted. -/
theorem IsPostnikov.shift_neg_one (h : IsPostnikov K F) :
    IsPostnikov (K⟦(-1 : ℤ)⟧) (F⟦(-1 : ℤ)⟧) := by
  obtain ⟨S, v, u, w, hT, hd, ⟨b, hb⟩, a, ha⟩ := h
  have hu (p q : ℤ) (hq : p + 1 = q) : ∃ (u : K.X p ⟶ S q) (w : S q ⟶ (S p)⟦(1 : ℤ)⟧),
      Triangle.mk (v p) u w ∈ distTriang D ∧ u ≫ v q = -K.d p q := by
    subst hq
    exact ⟨-u p, -w p, distTriang_neg (hT p), by simp [hd]⟩
  choose u' w' h₁ h₂ using fun p ↦ hu (p + -1) (p + 1 + -1) (by lia)
  exact ⟨fun p ↦ S (p + -1), fun p ↦ v (p + -1), u', w', h₁, fun p ↦ (h₂ p).trans (by simp),
    ⟨b + 1, fun p hp ↦ hb _ (by lia)⟩, a, fun p hp ↦ ⟨(ha _ (by lia)).1, (ha _ (by lia)).2.map
      fun i ↦ i ≪≫ (shiftFunctorAdd' D (-1) p (p + -1) (by lia)).app F⟩⟩

/-- An object has the filtration with one step. -/
theorem isPostnikov_single (F : D) :
    IsPostnikov ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).obj F) F := by
  let K := (HomologicalComplex.single D (ComplexShape.up ℤ) 0).obj F
  have hK (p : ℤ) (hp : p ≠ 0) : IsZero (K.X p) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 F p hp
  obtain ⟨S, hS, hS'⟩ : ∃ S : ℤ → D, (∀ p ≤ 0, Nonempty (S p ≅ F⟦p⟧)) ∧ ∀ p > 0, IsZero (S p) :=
    ⟨fun p ↦ if p ≤ 0 then F⟦p⟧ else 0, fun p hp ↦ ⟨eqToIso (if_pos hp)⟩,
      fun p hp ↦ (isZero_zero D).of_iso (eqToIso (if_neg hp.not_ge))⟩
  obtain ⟨i⟩ := hS 0 le_rfl
  let v₀ : S 0 ≅ K.X 0 := i ≪≫ (shiftFunctorZero D ℤ).app F ≪≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F).symm
  obtain ⟨v, hv⟩ : ∃ v : ∀ p, S p ⟶ K.X p, IsIso (v 0) :=
    ⟨fun p ↦ if h : p = 0 then eqToHom (by rw [h]) ≫ v₀.hom ≫ eqToHom (by rw [h]) else 0, by
      beta_reduce
      rw [dif_pos rfl]
      infer_instance⟩
  have hu (p : ℤ) : ∃ (u : K.X p ⟶ S (p + 1)) (w : S (p + 1) ⟶ (S p)⟦(1 : ℤ)⟧),
      Triangle.mk (v p) u w ∈ distTriang D ∧ u ≫ v (p + 1) = K.d p (p + 1) := by
    rcases lt_trichotomy p 0 with hp | rfl | hp
    · obtain ⟨i⟩ := hS p hp.le
      obtain ⟨j⟩ := hS (p + 1) hp
      exact ⟨0, (j ≪≫ (shiftFunctorAdd' D p 1 (p + 1) rfl).app F ≪≫
        (shiftFunctor D (1 : ℤ)).mapIso i.symm).hom,
        (Triangle.distinguished_iff_of_isZero₂ _ (hK p hp.ne)).2 (Iso.isIso_hom _),
        (hK p hp.ne).eq_of_src _ _⟩
    · exact ⟨0, 0, (Triangle.distinguished_iff_of_isZero₃ _ (hS' _ zero_lt_one)).2 hv,
        (hK (0 + 1) (by simp)).eq_of_tgt _ _⟩
    · exact ⟨0, 0, (Triangle.distinguished_iff_of_isZero₁ _ (hS' p hp)).2
        (isIso_of_isZero _ (hK p hp.ne') (hS' _ (by lia))), (hK p hp.ne').eq_of_src _ _⟩
  choose u w h₁ h₂ using hu
  exact ⟨S, v, u, w, h₁, h₂, ⟨1, fun p hp ↦ hS' p (by lia)⟩, -1, fun p hp ↦
    ⟨hK p (by lia), hS p (by lia)⟩⟩

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open StatementNotions.WebsterWilliamson

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- An operation on complexes that commutes with cones and with the shift by `-1`. -/
def CommutesWithCones (V : CochainComplex D ℤ ⥤ CochainComplex D ℤ) : Prop :=
  (∀ {F G : D ⥤ CochainComplex D ℤ} (φ : F ⟶ G),
    Nonempty (coneFunctor (Functor.whiskerRight φ V) ≅ coneFunctor φ ⋙ V)) ∧
  Nonempty (shiftFunctor _ (-1 : ℤ) ⋙ V ≅ V ⋙ shiftFunctor _ (-1 : ℤ))

/-- The functor `W` to complexes comes from an operation on complexes that is compatible with cones
and that sends the graded pieces of a filtration of `F` to those of a filtration of `H F`. -/
def IsFiltered (H : D ⥤ D) (W : D ⥤ CochainComplex D ℤ) : Prop :=
  ∃ V : CochainComplex D ℤ ⥤ CochainComplex D ℤ, CommutesWithCones V ∧
    Nonempty (W ≅ HomologicalComplex.single D (ComplexShape.up ℤ) 0 ⋙ V) ∧
    ∀ K F, IsPostnikov K F → IsPostnikov (V.obj K) (H.obj F)

variable {H : D ⥤ D} {W : D ⥤ CochainComplex D ℤ}

theorem IsFiltered.isGradedComplex (h : IsFiltered H W) (E : D) :
    IsGradedComplex (H.obj E) (W.obj E) := by
  obtain ⟨V, -, ⟨e⟩, hV⟩ := h
  obtain ⟨S, v, u, w, hT, hd, ⟨b, hb⟩, a, ha⟩ :=
    (hV _ _ (isPostnikov_single E)).of_iso (e.app E).symm (Iso.refl _)
  obtain ⟨i⟩ := (ha a le_rfl).2
  exact isGradedComplex_of_steps S v u w hT hd a b (fun p hp ↦ (ha p hp.le).1) hb i

theorem isFiltered_single : IsFiltered (𝟭 D) (HomologicalComplex.single D (ComplexShape.up ℤ) 0) :=
  ⟨𝟭 _, ⟨fun _ ↦ ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩, fun _ _ h ↦ h⟩

theorem CommutesWithCones.comp {V V' : CochainComplex D ℤ ⥤ CochainComplex D ℤ}
    (h : CommutesWithCones V) (h' : CommutesWithCones V') : CommutesWithCones (V ⋙ V') := by
  obtain ⟨i⟩ := h.2
  obtain ⟨i'⟩ := h'.2
  refine ⟨fun φ ↦ ?_, ⟨Functor.isoWhiskerRight i V' ≪≫ Functor.isoWhiskerLeft V i'⟩⟩
  obtain ⟨e⟩ := h.1 φ
  obtain ⟨e'⟩ := h'.1 (Functor.whiskerRight φ V)
  exact ⟨e' ≪≫ Functor.isoWhiskerRight e V'⟩

theorem commutesWithCones_shift : CommutesWithCones (shiftFunctor (CochainComplex D ℤ) (-1 : ℤ)) :=
  ⟨fun φ ↦ ⟨coneShiftIso φ (-1)⟩, ⟨Iso.refl _⟩⟩

theorem commutesWithCones_letterFunctor {a b : D ⥤ D} [a.Additive] [b.Additive] (t : a ⟶ b) :
    CommutesWithCones (letterFunctor t) :=
  ⟨fun φ ↦ ⟨coneLetterIso t φ⟩, ⟨shiftLetterIso t (-1)⟩⟩

section Step

variable {a b : D ⥤ D} [a.Additive] [b.Additive] (t : a ⟶ b)

theorem nonempty_coneFunctor_iso {V : CochainComplex D ℤ ⥤ CochainComplex D ℤ}
    (hV : CommutesWithCones V)
    (e : W ≅ HomologicalComplex.single D (ComplexShape.up ℤ) 0 ⋙ V) :
    Nonempty (coneFunctor (Functor.whiskerRight t W) ≅
      HomologicalComplex.single D (ComplexShape.up ℤ) 0 ⋙ letterFunctor t ⋙ V) := by
  obtain ⟨i⟩ := hV.1 (Functor.whiskerRight t (HomologicalComplex.single D (ComplexShape.up ℤ) 0))
  let j : coneFunctor (Functor.whiskerRight t W) ≅ coneFunctor (Functor.whiskerRight
      (Functor.whiskerRight t (HomologicalComplex.single D (ComplexShape.up ℤ) 0)) V) :=
    coneFunctorIso (Functor.isoWhiskerLeft a e) (Functor.isoWhiskerLeft b e)
      fun E ↦ e.hom.naturality (t.app E)
  exact ⟨j ≪≫ i ≪≫ Functor.isoWhiskerRight (singleLetterIso t) V⟩

/-- The step of a localisation whose quotient part is taken. -/
theorem IsFiltered.cone (h : IsFiltered H W) {H₀ : D ⥤ D} (h₀ : ∀ K F, IsPostnikov K F →
    IsPostnikov ((letterFunctor t).obj K) (H₀.obj F)) :
    IsFiltered (H₀ ⋙ H) (coneFunctor (Functor.whiskerRight t W)) := by
  obtain ⟨V, hV, ⟨e⟩, hV'⟩ := h
  exact ⟨letterFunctor t ⋙ V, (commutesWithCones_letterFunctor t).comp hV,
    nonempty_coneFunctor_iso t hV e, fun K F hK ↦ hV' _ _ (h₀ K F hK)⟩

/-- The step of a localisation whose part with support is taken. -/
theorem IsFiltered.fibre (h : IsFiltered H W) {H₀ : D ⥤ D} (h₀ : ∀ K F, IsPostnikov K F →
    IsPostnikov ((letterFunctor t).obj K) ((H₀.obj F)⟦(1 : ℤ)⟧)) :
    IsFiltered (H₀ ⋙ H) (coneFunctor (Functor.whiskerRight t W) ⋙ shiftFunctor _ (-1 : ℤ)) := by
  obtain ⟨V, hV, ⟨e⟩, hV'⟩ := h
  obtain ⟨i⟩ := nonempty_coneFunctor_iso t hV e
  obtain ⟨j⟩ := hV.2
  exact ⟨letterFunctor t ⋙ shiftFunctor _ (-1 : ℤ) ⋙ V,
    (commutesWithCones_letterFunctor t).comp (commutesWithCones_shift.comp hV),
    ⟨Functor.isoWhiskerRight i _ ≪≫ Functor.isoWhiskerLeft
      (HomologicalComplex.single D (ComplexShape.up ℤ) 0 ⋙ letterFunctor t) j.symm⟩,
    fun K F hK ↦ hV' _ _ ((h₀ K F hK).shift_neg_one.of_iso (Iso.refl _)
      ((shiftFunctorCompIsoId D 1 (-1) (by lia)).app _))⟩

end Step

section Localisation

variable [IsTriangulated D] {A C : D ⥤ D} [A.CommShift ℤ] [A.IsTriangulated] [C.CommShift ℤ]
  [C.IsTriangulated] {b : D ⥤ D} [b.Additive] (e : b ≅ 𝟭 D)

/-- The step of a localisation `A ⟶ 𝟭 ⟶ C` whose quotient part is taken. The identity functor is
given up to isomorphism. -/
theorem IsFiltered.right (h : IsFiltered H W) (t : A ⟶ b) {η : 𝟭 D ⟶ C}
    (hη : IsLocalisation (t ≫ e.hom) η) :
    IsFiltered (C ⋙ H) (coneFunctor (Functor.whiskerRight t W)) := by
  refine h.cone t fun K F hK ↦ (hη.isPostnikov_right hK).of_iso ?_ (Iso.refl _)
  let φ : A.mapHomologicalComplex (ComplexShape.up ℤ) ⟶ 𝟭 _ :=
    { app := toComplex (t ≫ e.hom)
      naturality _ _ f := by ext p; exact (t ≫ e.hom).naturality (f.f p) }
  exact ((coneFunctorIso (φ' := φ) (Iso.refl _) (NatIso.mapHomologicalComplex e _ ≪≫
    Functor.mapHomologicalComplexIdIso D (ComplexShape.up ℤ)) fun K ↦ by
      ext p; exact (congrArg _ (Category.comp_id _)).trans (Category.id_comp _).symm).app K).symm

/-- The step of a localisation `A ⟶ 𝟭 ⟶ C` whose part with support is taken. The identity functor is
given up to isomorphism. -/
theorem IsFiltered.left (h : IsFiltered H W) (t : b ⟶ C) {τ : A ⟶ 𝟭 D}
    (hτ : IsLocalisation τ (e.inv ≫ t)) :
    IsFiltered (A ⋙ H) (coneFunctor (Functor.whiskerRight t W) ⋙ shiftFunctor _ (-1 : ℤ)) := by
  refine h.fibre t fun K F hK ↦ (hτ.isPostnikov_left hK).of_iso ?_ (Iso.refl _)
  let φ : 𝟭 _ ⟶ C.mapHomologicalComplex (ComplexShape.up ℤ) :=
    { app := fromComplex (e.inv ≫ t)
      naturality _ _ f := by ext p; exact (e.inv ≫ t).naturality (f.f p) }
  exact (coneFunctorIso (φ := φ) ((Functor.mapHomologicalComplexIdIso D (ComplexShape.up ℤ)).symm ≪≫
    NatIso.mapHomologicalComplex e.symm _) (Iso.refl _) fun K ↦ by
      ext p
      exact (Category.comp_id _).trans (congrArg (· ≫ _) (Category.id_comp _).symm)).app K

end Localisation

end WebsterWilliamson
