import Canon.DerivedGeometry.CrystalComparison
import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.InverseImageTensor.HorizontalUniversal

/-!
# Inverse images and tensor products of complexes of D-modules

On smooth schemes over a field of characteristic zero the tuples of complexes of D-modules with
K-flat underlying complexes have coCartesian maps over all maps of schemes and of pointed finite
sets: the tensor products of inverse images with the product connection.

## Main results

* `DerivedGeometry.DModuleTuple.isStronglyCocartesian_forget`: these are the inverse images and
  tensor products of the underlying complexes.
-/

universe u

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open _root_.AlgebraicGeometry CategoryTheory Opposite
open _root_.AlgebraicGeometry.Scheme (ComplexMultilinearMap KFlatTuple)

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

namespace DModuleTuple

open _root_.DerivedGeometry.DModuleTuple

/-- On smooth schemes, a map of tuples of D-modules with universal components is strongly
coCartesian. -/
theorem isStronglyCocartesian_of_isUniversal (hP : ∀ X, P X → Smooth X.hom)
    {A B : DModuleTuple P} (φ : A ⟶ B) (hφ : ∀ j, (φ.1.map j).IsUniversal) :
    (proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map φ) φ where
  toIsHomLift := IsHomLift.map (proj.{u} (P := P)) φ
  universal_property' {C} h ψ hψ := by
    have := hP _ A.base.property
    have := hP _ B.base.property
    have := hP _ C.base.property
    have hφ' := KFlatTuple.isStronglyCocartesian_of_isUniversal φ.1 hφ
    let h' : (KFlatTuple.proj.{u} (P := P)).obj B.toKFlatTuple ⟶
        (KFlatTuple.proj.{u} (P := P)).obj C.toKFlatTuple := h
    have e : (KFlatTuple.proj.{u} (P := P)).map φ.1 ≫ h' =
        (KFlatTuple.proj.{u} (P := P)).map ψ.1 :=
      IsHomLift.eq_of_isHomLift (proj.{u} (P := P)) ((proj.{u} (P := P)).map φ ≫ h) ψ
    have : (KFlatTuple.proj.{u} (P := P)).IsHomLift
        ((KFlatTuple.proj.{u} (P := P)).map φ.1 ≫ h') ψ.1 := by
      rw [e]
      exact IsHomLift.map (KFlatTuple.proj.{u} (P := P)) ψ.1
    obtain ⟨χ, ⟨hχ, hfac⟩, huniq⟩ :=
      hφ'.universal_property' (b' := C.toKFlatTuple) h' ψ.1
    have hcomp : IsHorizontal (A := A) (B := C) (φ.1 ≫ χ) := by rw [hfac]; exact ψ.2
    let χ' : B ⟶ C := ⟨χ, fun l => isHorizontalMultilinear_of_comp
      (X := A.base.obj) (Y := B.base.obj) (Z := C.base.obj)
      (f := φ.1.base) (g := χ.base) (N := (C.complex l).obj)
      (K := fun i : {i : Fin A.arity // (φ.1.index i).bind χ.index = some l} => (A.complex i.1).obj)
      (M := fun j : {j : Fin B.arity // χ.index j = some l} => (B.complex j.1).obj)
      (fun j => (B.complex j.1).property) (KFlatTuple.fiberEquiv φ.1.index χ.index l)
      (fun _ _ _ h => h) _ (fun j => hφ j.1) (fun j => φ.2 j.1) (χ.map l) (hcomp l)⟩
    have eh : h' = (KFlatTuple.proj.{u} (P := P)).map χ :=
      IsHomLift.eq_of_isHomLift (KFlatTuple.proj.{u} (P := P)) h' χ
    refine ⟨χ', ⟨?_, Subtype.ext hfac⟩, fun χ'' hχ'' => Subtype.ext (huniq χ''.1 ⟨?_, ?_⟩)⟩
    · rw [show h = (proj.{u} (P := P)).map χ' from eh]
      exact IsHomLift.map (proj.{u} (P := P)) χ'
    · have := hχ''.1
      rw [show h' = (KFlatTuple.proj.{u} (P := P)).map χ''.1 from
        IsHomLift.eq_of_isHomLift (proj.{u} (P := P)) h χ'']
      exact IsHomLift.map (KFlatTuple.proj.{u} (P := P)) χ''.1
    · exact congrArg Subtype.val hχ''.2

/-- Over every map of schemes and of pointed finite sets there is a map of tuples of D-modules
with universal components, up to an equality of the targets. -/
theorem exists_hom_isUniversal (hP : ∀ X, P X → Smooth X.hom) (A : DModuleTuple P)
    {b : P.FullSubcategoryᵒᵖ × InfinityCat.FinPtd.{u + 1}}
    (g : (proj.{u} (P := P)).obj A ⟶ b) :
    ∃ (B : DModuleTuple P) (h : (proj.{u} (P := P)).obj B = b) (φ : A ⟶ B),
      (proj.{u} (P := P)).map φ ≫ eqToHom h = g ∧ ∀ j, (φ.1.map j).IsUniversal := by
  obtain ⟨⟨X⟩, ⟨n⟩⟩ := b
  obtain ⟨f, α, hf, hα⟩ : ∃ (f : X.obj ⟶ A.base.obj) (α : Fin A.arity → Option (Fin n)),
      f = g.1.unop.hom ∧ α = g.2 := ⟨_, _, rfl, rfl⟩
  have := hP _ A.base.property
  have := hP _ X.property
  have key : ∀ j : Fin n, ∃ (L : (isKFlatDModuleComplex X.obj).FullSubcategory)
      (u : ComplexMultilinearMap f.left
        (fun a : {a : Fin A.arity // α a = some j} =>
          (forgetActionComplex A.base.obj).obj (A.complex a.1).obj)
        ((forgetActionComplex X.obj).obj L.obj)),
      u.IsUniversal ∧ IsHorizontalMultilinear
        (K := fun a : {a : Fin A.arity // α a = some j} => (A.complex a.1).obj) u := fun j => by
    obtain ⟨L, u, hL, hu, hu'⟩ := exists_isUniversal_horizontal f
      (fun a : {a : Fin A.arity // α a = some j} => (A.complex a.1).obj)
      fun a => (A.complex a.1).property
    obtain ⟨K, rfl⟩ : ∃ K : (isKFlatDModuleComplex X.obj).FullSubcategory, K.obj = L :=
      ⟨⟨L, hL⟩, rfl⟩
    exact ⟨K, u, hu, hu'⟩
  choose L u hu hu' using key
  -- as components of a variable tuple the types agree literally
  obtain ⟨B, rfl, rfl, hB⟩ : ∃ B : DModuleTuple P, B.base = X ∧ B.arity = n ∧ HEq B.complex L :=
    ⟨⟨X, n, L⟩, rfl, rfl, HEq.rfl⟩
  obtain rfl := eq_of_heq hB
  exact ⟨B, rfl, ⟨⟨f, α, u⟩, hu'⟩, (Category.comp_id _).trans
    (Prod.ext (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ hf)) hα), hu⟩

/-- Over every map of schemes and of pointed finite sets there is a map of tuples of D-modules
with universal components. -/
theorem exists_lift_isUniversal (hP : ∀ X, P X → Smooth X.hom) (A : DModuleTuple P)
    {b : P.FullSubcategoryᵒᵖ × InfinityCat.FinPtd.{u + 1}}
    (g : (proj.{u} (P := P)).obj A ⟶ b) :
    ∃ (L : Fin b.2.card → (isKFlatDModuleComplex b.1.unop.obj).FullSubcategory)
      (φ : A ⟶ ⟨b.1.unop, b.2.card, L⟩),
      (proj.{u} (P := P)).map φ = g ∧ ∀ j, (φ.1.map j).IsUniversal := by
  obtain ⟨B, h, φ, hφ, hu⟩ := exists_hom_isUniversal hP A g
  obtain ⟨L, rfl⟩ : ∃ L, B = ⟨b.1.unop, b.2.card, L⟩ := by subst h; exact ⟨B.complex, rfl⟩
  exact ⟨L, φ, (Category.comp_id _).symm.trans hφ, hu⟩

/-- On smooth schemes, strongly coCartesian maps of tuples of D-modules have strongly coCartesian
underlying maps: inverse images and tensor products of D-modules are those of the underlying
complexes. -/
theorem isStronglyCocartesian_forget (hP : ∀ X, P X → Smooth X.hom) {A B : DModuleTuple P}
    (φ : A ⟶ B)
    [(proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map φ) φ] :
    (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((KFlatTuple.proj.{u} (P := P)).map φ.1) φ.1 := by
  obtain ⟨L, φ₁, hφ₁, hu⟩ := exists_lift_isUniversal hP A ((proj.{u} (P := P)).map φ)
  let p := proj.{u} (P := P)
  have h₁ : p.IsStronglyCocartesian (p.map φ) φ₁ := by
    have h₀ := isStronglyCocartesian_of_isUniversal hP φ₁ hu
    have e : p.map φ₁ = p.map φ := hφ₁
    rw [← e]
    exact h₀
  let χ := Functor.IsCocartesian.codomainUniqueUpToIso p (p.map φ) φ₁ φ
  have hfac : φ₁ ≫ χ.hom = φ := Functor.IsCocartesian.fac p (p.map φ) φ₁ φ
  have := KFlatTuple.isStronglyCocartesian_of_isUniversal φ₁.1 hu
  let χ₁ := χ.hom.1
  have : IsIso χ₁ := (DModuleTuple.forget.mapIso χ).isIso_hom
  have e : φ.1 = φ₁.1 ≫ χ₁ := (congrArg Subtype.val hfac).symm
  rw [e, Functor.map_comp]
  have : (KFlatTuple.proj.{u} (P := P)).IsHomLift
      ((KFlatTuple.proj.{u} (P := P)).map χ₁) χ₁ := IsHomLift.map _ _
  infer_instance

end DModuleTuple

end SatakeTheory.RankOne.DerivedGeometry
