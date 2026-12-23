import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.MainEquivalence.MovingDivisors.PairsOver

/-!
# Universal pairs

A pair of points of two prestacks over a third one is universal among the pairs under a given one if
its second point is universal. Over an affine scheme these are given by pushouts of algebras.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_fiberProductMap`
* `SatakeTheory.MainEquivalence.existsUnique_map_affineBase`
-/

noncomputable section

universe u

open CategoryTheory Opposite
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

/-- A morphism lifts only one morphism between two objects. -/
theorem eq_of_isHomLift_isHomLift {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D} {R S : D}
    {f g : R ⟶ S} {a b : C} {φ : a ⟶ b} (hf : p.IsHomLift f φ) (hg : p.IsHomLift g φ) : f = g :=
  (IsHomLift.fac p f φ).trans (IsHomLift.fac p g φ).symm

variable {k : Type u} [CommRing k]

/-- Morphisms after another one are determined by their composites and maps of algebras. -/
theorem hom_ext_of_isHomLift {P : ClassicalPrestack k} {a b c : P.obj} (φ : a ⟶ b) {χ χ' : b ⟶ c}
    {R S : CommAlgCat.{u} k} {w : R ⟶ S} (h : P.p.IsHomLift w χ) (h' : P.p.IsHomLift w χ')
    (e : φ ≫ χ = φ ≫ χ') : χ = χ' :=
  (P.existsUnique_factor φ (φ ≫ χ') (P.p.map χ') (P.p.map_comp _ _).symm).unique
    ⟨(IsHomLift.fac' P.p w χ).trans (IsHomLift.fac' P.p w χ').symm, e⟩ ⟨rfl, rfl⟩

/-- Squares of morphisms over one map of algebras, after a square. -/
theorem square_of_isHomLift {P : ClassicalPrestack k} {a a' a₁ b b' b₁ : P.obj} {p : a ⟶ a'}
    {q : a' ⟶ a₁} {r : b ⟶ b'} {s : b' ⟶ b₁} {i : a ⟶ b} {i' : a' ⟶ b'} {i₁ : a₁ ⟶ b₁}
    {R S T T' : CommAlgCat.{u} k} {w : R ⟶ S} (hq : P.p.IsHomLift w q) (hs : P.p.IsHomLift w s)
    (hi : P.p.IsHomLift (𝟙 T) i') (hi' : P.p.IsHomLift (𝟙 T') i₁) (h : p ≫ i' = i ≫ r)
    (h' : (p ≫ q) ≫ i₁ = i ≫ r ≫ s) : q ≫ i₁ = i' ≫ s := by
  refine hom_ext_of_isHomLift p (IsHomLift.comp_lift_id_right' P.p w q T' i₁)
    (IsHomLift.comp_lift_id_left' P.p T i' w s) ?_
  rw [← Category.assoc, h', reassoc_of% h]

/-- **Universal pairs** come from universal points of the second prestack. -/
theorem existsUnique_fiberProductMap {X Y Y' V : ClassicalPrestack k}
    {F : X.toBasedCategory ⥤ᵇ V.toBasedCategory} {G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {H : Y'.toBasedCategory ⥤ᵇ Y.toBasedCategory} {g : (fiberProduct F G).obj}
    {x : (fiberProduct F (H.comp G)).obj} (m : g ⟶ (fiberProductMap F G H).obj x)
    (hm : ∀ z (h : g.snd ⟶ H.obj z), ∃! χ : x.snd ⟶ z, m.snd ≫ H.map χ = h)
    (z : (fiberProduct F (H.comp G)).obj) (h : g ⟶ (fiberProductMap F G H).obj z) :
    ∃! χ : x ⟶ z, m ≫ (fiberProductMap F G H).map χ = h := by
  obtain ⟨χ₂, h₂, hu⟩ := hm z.snd h.snd
  let w : X.p.obj x.fst ⟶ X.p.obj z.fst :=
    eqToHom x.base_eq.symm ≫ Y'.p.map χ₂ ≫ eqToHom z.base_eq
  have hw₂ : Y'.p.IsHomLift w χ₂ := inferInstance
  have hw : Y.p.IsHomLift w (H.map χ₂) := H.preserves_isHomLift w χ₂
  have e : X.p.map m.fst ≫ w = X.p.map h.fst :=
    eq_of_isHomLift_isHomLift (h₂ ▸ @IsHomLift.comp _ _ _ _ Y.p _ _ _ _ _ _ (X.p.map m.fst) w m.snd
      (H.map χ₂) (FiberProductPoint.isHomLift_snd m) hw) (FiberProductPoint.isHomLift_snd h)
  obtain ⟨χ₁, ⟨hχ, h₁⟩, hu'⟩ := X.existsUnique_factor m.fst h.fst w e
  have hw₁ : X.p.IsHomLift w χ₁ := hχ ▸ .map χ₁
  have sq : F.map χ₁ ≫ z.iso.hom = x.iso.hom ≫ G.map (H.map χ₂) :=
    square_of_isHomLift (F.preserves_isHomLift w χ₁) (G.preserves_isHomLift w (H.map χ₂))
      x.isHomLift z.isHomLift m.w ((congrArg (· ≫ z.iso.hom) ((F.map_comp _ _).symm.trans
        (congrArg F.map h₁))).trans (h.w.trans (congrArg (g.iso.hom ≫ ·)
          ((congrArg G.map h₂.symm).trans (G.map_comp _ _)))))
  refine ⟨⟨χ₁, χ₂, sq⟩, FiberProductPoint.Hom.ext h₁ h₂, fun χ hχ => ?_⟩
  have e₂ : χ.snd = χ₂ := hu _ (congrArg FiberProductPoint.Hom.snd hχ)
  exact FiberProductPoint.Hom.ext (hu' _ ⟨eq_of_isHomLift_isHomLift
    (e₂ ▸ FiberProductPoint.isHomLift_snd χ) hw₂, congrArg FiberProductPoint.Hom.fst hχ⟩) e₂

/-- **Universal points of affine schemes** are given by pushouts of algebras. -/
theorem existsUnique_map_affineBase {S A : CommAlgCat.{u} k} {f : S ⟶ A}
    {H : (affineBase A).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (hH : H = ofFunctorMap (coyoneda.map f.op)) {s : (affineBase S).obj} {v : (affineBase A).obj}
    (μ : s ⟶ H.obj v)
    (h : IsPushout (s.2 : S ⟶ s.1) f ((affineBase S).p.map μ ≫ eqToHom (H.w_obj v)) (v.2 : A ⟶ v.1))
    (z : (affineBase A).obj) (ν : s ⟶ H.obj z) : ∃! χ : v ⟶ z, μ ≫ H.map χ = ν := by
  subst hH
  replace h : IsPushout (s.2 : S ⟶ s.1) f μ.1 (v.2 : A ⟶ v.1) :=
    Eq.mp (congrArg (fun t : s.1 ⟶ v.1 => IsPushout (s.2 : S ⟶ s.1) f t (v.2 : A ⟶ v.1))
      (Category.comp_id μ.1)) h
  have e : (s.2 : S ⟶ s.1) ≫ ν.1 = f ≫ (z.2 : A ⟶ z.1) := ν.2
  refine ⟨⟨h.desc ν.1 z.2 e, h.inr_desc _ _ _⟩, Subtype.ext (h.inl_desc _ _ _), fun χ hχ => ?_⟩
  refine Subtype.ext (h.hom_ext ?_ ?_)
  · exact (congrArg Subtype.val hχ).trans (h.inl_desc _ _ _).symm
  · exact χ.2.trans (h.inr_desc _ _ _).symm

end SatakeTheory.MainEquivalence

end
