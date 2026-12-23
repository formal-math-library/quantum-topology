import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ImageSquares
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibrewiseEquivalences
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EquivalentParts

/-!
# Lifts of images after equivalences

A functor between categories cofibred in groupoids over operations and algebras maps the objects of
the first one to those of the second one with a lift of their image.  After functors that are
equivalences over each operation this is an embedded part as before.

## Main results

* `MainEquivalence.exists_liftedSquare`: lifts through equivalences of morphisms of prestacks.
* `MainEquivalence.PointArrows.isPointEquivalence_fibreFunctor`: equivalences over an operation.
* `MainEquivalence.PointArrows.isEmbeddedPart_toImageLifts_iff`: embedded parts.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

/-- **Morphisms of morphisms of prestacks lift through equivalences** of these. -/
theorem exists_liftedSquare {k : Type u} [CommRing k] {P P' Q Z Z' Y : ClassicalPrestack k}
    {Φ : Z.toBasedCategory ⥤ᵇ P.toBasedCategory} {Φ' : Z'.toBasedCategory ⥤ᵇ P'.toBasedCategory}
    {e : P.toBasedCategory ⥤ᵇ P'.toBasedCategory} {e' : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory}
    (he : IsPointEquivalence e) (he' : IsPointEquivalence e') (γ : Φ.comp e ⟶ e'.comp Φ')
    {Ψ : Y.toBasedCategory ⥤ᵇ Q.toBasedCategory} {f : Q.toBasedCategory ⥤ᵇ P'.toBasedCategory}
    {f' : Y.toBasedCategory ⥤ᵇ Z'.toBasedCategory} (δ : Ψ.comp f ⟶ f'.comp Φ') :
    ∃ (i : Q.toBasedCategory ⥤ᵇ P.toBasedCategory) (i' : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory),
      Nonempty (i.comp e ⟶ f) ∧ Nonempty (i'.comp e' ⟶ f') ∧
        Nonempty (Ψ.comp i ⟶ i'.comp Φ) := by
  obtain ⟨i, ⟨α⟩⟩ := he.exists_lift f
  obtain ⟨i', ⟨α'⟩⟩ := he'.exists_lift f'
  exact ⟨i, i', ⟨α⟩, ⟨α'⟩, he.nonempty_hom_of_comp (A := Ψ.comp i) (B := i'.comp Φ)
    (BasedCategory.whiskerLeft Ψ α ≫ δ ≫ BasedCategory.whiskerRight (invTransformation α') Φ' ≫
      BasedCategory.whiskerLeft i' (invTransformation γ))⟩

/-- A morphism equivalent to another one is an embedded part exactly if that one is. -/
theorem isEmbeddedPart_iff_of_equivalence {k : Type u} [Field k] [CharZero k]
    {P P' Z Z' : ClassicalPrestack k} {Φ : Z.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {Φ' : Z'.toBasedCategory ⥤ᵇ P'.toBasedCategory} {e : P.toBasedCategory ⥤ᵇ P'.toBasedCategory}
    {e' : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory} (he : IsPointEquivalence e)
    (he' : IsPointEquivalence e') (γ : Φ.comp e ⟶ e'.comp Φ') :
    IsEmbeddedPart Φ ↔ IsEmbeddedPart Φ' := by
  have hid {X : ClassicalPrestack k} : IsPointEquivalence (BasedFunctor.id X.toBasedCategory) :=
    ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩
  refine ⟨fun h => ?_, fun h => h.of_equivalence he he' γ⟩
  obtain ⟨i, i', ⟨α⟩, ⟨α'⟩, ⟨δ⟩⟩ := exists_liftedSquare he he' γ
    (f := BasedFunctor.id _) (f' := BasedFunctor.id _) (𝟙 Φ')
  exact h.of_equivalence (he.of_comp_hom hid α) (he'.of_comp_hom hid α') δ

namespace PointArrows

variable {k : Type u} [Field k] {B B' : Type (u + 1)} [Category.{0} B] [Category.{0} B']
  {J : B ⥤ B'} {ρ σ : B} {C C' D D' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  [Category.{u} D] [Category.{u} D'] {p : C ⥤ B × CommAlgCat.{u} k}
  {p' : C' ⥤ B × CommAlgCat.{u} k} {q : D ⥤ B' × CommAlgCat.{u} k}
  {q' : D' ⥤ B' × CommAlgCat.{u} k}
  {hp : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hp' : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {hr : ∀ (a : C') {d : B × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ}
  {hr' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g}
  {hq : ∀ (a : D) {d : B' × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : D) (φ : a ⟶ b), q.IsHomLift f φ}
  {hq' : ∀ {a b c : D} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {hs : ∀ (a : D') {d : B' × CommAlgCat.{u} k} (f : q'.obj a ⟶ d),
    ∃ (b : D') (φ : a ⟶ b), q'.IsHomLift f φ}
  {hs' : ∀ {a b c : D'} (φ : a ⟶ b) (g : a ⟶ c) (w : q'.obj b ⟶ q'.obj c),
    q'.map φ ≫ w = q'.map g → ∃! χ : b ⟶ c, q'.map χ = w ∧ φ ≫ χ = g}
  {R : C ⥤ C'} {hR : R ⋙ p' = p} {S : D ⥤ D'} {hS : S ⋙ q' = q}
  {I : C ⥤ D} {hI : I ⋙ q = p ⋙ J.prod (𝟭 _)} {I' : C' ⥤ D'} {hI' : I' ⋙ q' = p' ⋙ J.prod (𝟭 _)}

/-- **Fully faithful functors that reach every object over an operation** are equivalences over
it. -/
theorem isPointEquivalence_fibreFunctor [J.Faithful]
    (h₁ : ∀ x y, Function.Bijective (I.map : (x ⟶ y) → _))
    (h₂ : ∀ y, (q.obj y).1 = J.obj ρ → ∃ x, (p.obj x).1 = ρ ∧ I.obj x = y) :
    IsPointEquivalence (fibreFunctor I J hI hp hp' hq hq' ρ) where
  bijective_map x y := by
    refine ⟨fun f g h => Subtype.ext ((h₁ _ _).1 (congrArg Subtype.val h)), fun g => ?_⟩
    obtain ⟨f, hf⟩ := (h₁ _ _).2 g.1
    refine ⟨⟨f, IsHomLift.of_fac' _ _ _ x.2 y.2 (J.map_injective ?_)⟩, Subtype.ext hf⟩
    have h := (fst_map_functor I J hI f).symm.trans ((congrArg (fun m => (q.map m).1) hf).trans
      (fiber_map_fst q g))
    have key : ∀ {x y z w : B'} {m : y ⟶ z} (e₁ : x = y) (e₂ : z = w) (e₃ : x = w) (e : y = z),
        eqToHom e₁ ≫ m ≫ eqToHom e₂ = eqToHom e₃ → m = eqToHom e := by
      rintro _ _ _ _ m rfl rfl _ _ h
      simpa using h
    exact (key _ _ _ (congrArg J.obj (x.2.trans y.2.symm)) h).trans (by simp [eqToHom_map])
  reachesPoints y := by
    obtain ⟨y, hy⟩ := y
    obtain ⟨x, hx, rfl⟩ := h₂ y hy
    exact ⟨⟨x, hx⟩, 𝟙 _, IsHomLift.id rfl⟩

/-- **Objects are an embedded part of those of a second category with a lift of their image**
exactly if this holds after functors that are equivalences over the operations. -/
theorem isEmbeddedPart_toImageLifts_iff [CharZero k] {o : ρ ⟶ σ} (h : R ⋙ I' = I ⋙ S)
    (h₁ : ∀ τ, IsPointEquivalence (fibreFunctor I J hI hp hp' hq hq' τ))
    (h₂ : ∀ τ, IsPointEquivalence (fibreFunctor I' J hI' hr hr' hs hs' τ)) :
    IsEmbeddedPart (toImageLifts hp hp' hr hr' R hR o) ↔
      IsEmbeddedPart (toImageLifts hq hq' hs hs' S hS (J.map o)) :=
  isEmbeddedPart_iff_of_equivalence (isPointEquivalence_imageLiftsMap (h₂ ρ) (h₁ σ) (h₂ σ)) (h₁ ρ)
    (toImageLiftsOver o (fibreSquare (eqToHom h) fun c => ⟨congrArg q'.obj (Functor.congr_obj h c),
      (congrArg q'.map (eqToHom_app h c)).trans (eqToHom_map _ _)⟩)
        fun _ => (eqToHom h).naturality _)

end PointArrows

end MainEquivalence

end
