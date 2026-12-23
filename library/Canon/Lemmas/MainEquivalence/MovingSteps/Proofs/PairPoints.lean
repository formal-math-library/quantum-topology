import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BackLiftEquivalence
import Canon.Lemmas.MainEquivalence.Isogeny.TransportMaps

/-!
# Pairs of objects with maps to a third one

In a category cofibred in groupoids over operations and algebras, two objects with maps to a third
one over two maps of operations have isomorphic images, so they are a point of the fibre product.

## Main definitions

* `MainEquivalence.pairPoint`: the point, with `MainEquivalence.pairPointHom`.
-/

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
  LanglandsTheory.Hecke

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {ρ σ : B} {f : ρ ⟶ σ}

omit [CommRing k] in
/-- Maps that commute with isomorphisms to a third object commute with their composite. -/
theorem comp_trans_symm_eq {D : Type*} [Category* D] {x x' y y' b b' : D} {F : x ⟶ x'} {G : y ⟶ y'}
    {s : x ≅ b} {s' : x' ≅ b'} {t : y ≅ b} {t' : y' ≅ b'} {z : b ⟶ b'}
    (e₀ : F ≫ s'.hom = s.hom ≫ z) (e₁ : G ≫ t'.hom = t.hom ≫ z) :
    F ≫ (s' ≪≫ t'.symm).hom = (s ≪≫ t.symm).hom ≫ G := by
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, reassoc_of% e₀, Category.assoc,
    Iso.cancel_iso_hom_left, Iso.comp_inv_eq, Category.assoc, e₁, Iso.inv_hom_id_assoc]

omit [CommRing k] in
/-- Composites of isomorphisms over identities lie over identities. -/
theorem isHomLift_comp_symm {D E : Type*} [Category* D] [Category* E] {q : D ⥤ E} {R R' : E}
    (e : R' = R) {x y b : D} {s : x ≅ b} {t : y ≅ b} (h : q.IsHomLift (𝟙 R) s.hom)
    (h' : q.IsHomLift (𝟙 R') t.hom) : q.IsHomLift (𝟙 R) (s ≪≫ t.symm).hom := by
  subst e
  have := IsHomLift.lift_id_inv q R' t
  exact IsHomLift.comp_lift_id_right' (p := q) (𝟙 R') s.hom R' t.inv

section

variable {a : (operationFibre p hlift hfac ρ).obj} {b : (operationFibre p hlift hfac σ).obj}
  {n : a.1 ⟶ b.1}

/-- The image of an object over a map of operations is any object that it maps to, over the
identity of the algebra. -/
theorem exists_imageIso (hn : IsMapOver p f n) :
    ∃ t : (operationTransport p hlift hfac f).obj a ≅ b,
      transportHom p hlift f a ≫ t.hom.1 = n ∧
        (operationFibre p hlift hfac σ).p.IsHomLift (𝟙 (p.obj a.1).2) t.hom := by
  obtain ⟨χ, ⟨hχ, h⟩, -⟩ := (isMapOver_transportHom hlift f a).existsUnique_factor hfac
    (hn.congr (Category.comp_id f).symm)
  obtain ⟨χ', hχ', h₁, h₂⟩ := hχ.exists_inverse hfac
  obtain ⟨_, _, e, hχ⟩ := hχ
  obtain ⟨_, _, e', hχ'⟩ := hχ'
  have hl {x y : (operationFibre p hlift hfac σ).obj} {m : x.1 ⟶ y.1}
      (h : (p.map m).1 = eqToHom x.2 ≫ 𝟙 σ ≫ eqToHom y.2.symm) :
      (p ⋙ CategoryTheory.Prod.fst _ _).IsHomLift (𝟙 σ) m :=
    IsHomLift.of_fac' _ _ _ x.2 y.2 h
  refine ⟨⟨⟨χ, hl (congrArg Prod.fst hχ)⟩, ⟨χ', hl (congrArg Prod.fst hχ')⟩, Subtype.ext h₁,
    Subtype.ext h₂⟩, h, IsHomLift.of_fac' _ _ _ (transportObj_snd p hlift f a).symm
      (e.symm.trans (transportObj_snd p hlift f a).symm) ((congrArg Prod.snd hχ).trans ?_)⟩
  simp
  exact (eqToHom_trans _ _).symm

end

variable {ρ₀ ρ₁ : B} {f₀ : ρ₀ ⟶ σ} {f₁ : ρ₁ ⟶ σ} {a₀ a₀' : (operationFibre p hlift hfac ρ₀).obj}
  {a₁ a₁' : (operationFibre p hlift hfac ρ₁).obj} {b b' : (operationFibre p hlift hfac σ).obj}
  {n₀ : a₀.1 ⟶ b.1} {n₁ : a₁.1 ⟶ b.1} {n₀' : a₀'.1 ⟶ b'.1} {n₁' : a₁'.1 ⟶ b'.1}
  (h₀ : IsMapOver p f₀ n₀) (h₁ : IsMapOver p f₁ n₁) (h₀' : IsMapOver p f₀ n₀')
  (h₁' : IsMapOver p f₁ n₁')

/-- **Two objects with maps to a third one** as a point of the fibre product. -/
def pairPoint : FiberProductPoint (operationTransport p hlift hfac f₀)
    (operationTransport p hlift hfac f₁) where
  fst := a₀
  snd := a₁
  iso := (exists_imageIso h₀).choose ≪≫ (exists_imageIso h₁).choose.symm
  isHomLift := by
    have e : (p.obj a₁.1).2 = (p.obj a₀.1).2 := by
      obtain ⟨_, _, e₀, _⟩ := h₀
      obtain ⟨_, _, e₁, _⟩ := h₁
      exact e₁.trans e₀.symm
    exact isHomLift_comp_symm e (exists_imageIso h₀).choose_spec.2
      (exists_imageIso h₁).choose_spec.2

/-- Maps of the objects that commute with the maps to the third one give maps of the points. -/
def pairPointHom (g₀ : a₀ ⟶ a₀') (g₁ : a₁ ⟶ a₁') (z : b ⟶ b') (w₀ : g₀.1 ≫ n₀' = n₀ ≫ z.1)
    (w₁ : g₁.1 ≫ n₁' = n₁ ≫ z.1) : pairPoint h₀ h₁ ⟶ pairPoint h₀' h₁' where
  fst := g₀
  snd := g₁
  w := by
    have e₀ := operationTransport_map_comp_eq (exists_imageIso h₀).choose_spec.1
      (exists_imageIso h₀').choose_spec.1 w₀
    have e₁ := operationTransport_map_comp_eq (exists_imageIso h₁).choose_spec.1
      (exists_imageIso h₁').choose_spec.1 w₁
    exact comp_trans_symm_eq e₀ e₁

end MainEquivalence
