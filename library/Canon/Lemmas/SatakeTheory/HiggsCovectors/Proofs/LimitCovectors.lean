import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.RationalCovectors
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Limits of covectors of crystals

Let a covector of a crystal on which a noetherian ring acts have values in a complete ring.  Then
its reduction modulo the ideal of a point over the constants is a covector of the crystal.

## Main result

* `SatakeTheory.MainEquivalence.exists_isExtension_of_isAdicComplete`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

/-- Maps to a quotient of a complete algebra lift along formally smooth maps. -/
private theorem exists_retraction {k : Type u} [CommRing k] {A B C : Type u} [CommRing A]
    [CommRing B] [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C] {b : A →ₐ[k] B}
    (hb : b.toRingHom.FormallySmooth) {p : A →ₐ[k] C} (hp : Function.Surjective p)
    (h : IsAdicComplete (RingHom.ker p.toRingHom) A) (t : B →ₐ[k] C) (ht : t.comp b = p) :
    ∃ r : B →ₐ[k] A, r.comp b = AlgHom.id k A ∧ p.comp r = t := by
  let := b.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (b.commutes r).symm
  have : Algebra.FormallySmooth A B := hb
  let e : (A ⧸ RingHom.ker p.toRingHom) ≃+* C := RingHom.quotientKerEquivOfSurjective hp
  have he (a : A) : e.symm (p a) = Ideal.Quotient.mk _ a := e.symm_apply_eq.2 rfl
  let f : B →ₐ[A] A ⧸ RingHom.ker p.toRingHom :=
    { e.symm.toRingHom.comp t.toRingHom with
      commutes' := fun a => (congrArg e.symm (DFunLike.congr_fun ht a)).trans (he a) }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨g.restrictScalars k, AlgHom.ext fun a => g.commutes a, AlgHom.ext fun x => ?_⟩
  have h1 : Ideal.Quotient.mk (RingHom.ker p.toRingHom) (g x) = e.symm (t x) :=
    DFunLike.congr_fun hg x
  exact e.symm.injective ((he (g x)).trans h1)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Y : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh Y.deRham)}
  {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K] {α : K →ₐ[k] End F}

/-- **Limits of covectors are covectors**: a family of covectors over a complete ring whose general
member belongs to a crystal has a special member that does, if it is a point over the constants with
a smooth chart. -/
theorem exists_isExtension_of_isAdicComplete (hY : Y.HasFibreProducts)
    (hα : ∀ ⦃x : Y.obj⦄ (ξ : Covector x), IsCovectorOf α ξ → ξ.IsIsotropic) {w : Y.obj}
    [Algebra.Smooth k (Y.p.obj w)] (hw : Y.HasInfinitesimalLifting w) {n : ℕ}
    (c : CoordinateSystem k (Y.p.obj w) (Fin n)) {x y z : Y.obj} {ξ : Covector x}
    (hξ : IsCovectorOf α ξ) {m : y ⟶ x} (hm : Function.Injective (Y.p.map m).hom) {η : Covector y}
    (hη : η.IsExtension m ξ) (p : y ⟶ z) (hz : Function.Bijective (algebraMap k (Y.p.obj z)))
    (hp : IsAdicComplete (RingHom.ker (Y.p.map p).hom.toRingHom) (Y.p.obj y)) (h : w ⟶ z) :
    ∃ ζ : Covector z, IsConstantCovectorOf α ζ ∧ η.IsExtension p ζ := by
  have hcp (b : Y.obj) : ∃ (v : Y.obj) (m : w ⟶ v) (n : b ⟶ v),
      ∀ ⦃y : Y.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g := by
    obtain ⟨v, m, n, h, -⟩ := hY w b
    exact ⟨v, m, n, fun _ f g => h f g⟩
  -- the chart has a point over the complete ring that lifts `h`
  obtain ⟨g, rfl⟩ : ∃ g : w ⟶ y, g ≫ p = h := by
    obtain ⟨v, a, b, hv⟩ := hcp y
    obtain ⟨t, ⟨ha, hb⟩, -⟩ := hv h p
    have hp' : Function.Surjective (Y.p.map p).hom := fun c => by
      obtain ⟨s, rfl⟩ := hz.2 c
      exact ⟨algebraMap k _ s, (Y.p.map p).hom.commutes s⟩
    obtain ⟨r, hr, hr'⟩ := exists_retraction
      (formallySmooth_of_coproduct hw a b fun _ f g => hv f g) hp' hp (Y.p.map t).hom (by
        rw [← hb, Functor.map_comp]
        rfl)
    obtain ⟨r', hr₁, hr₂⟩ := Y.exists_factor b (𝟙 y) (CommAlgCat.ofHom r) (by
      rw [CategoryTheory.Functor.map_id]
      exact CommAlgCat.hom_ext hr.symm)
    have h₁ : r' ≫ p = t := Y.hom_ext_of_factor b (by
      rw [Functor.map_comp, hr₁]
      exact CommAlgCat.hom_ext hr') (by rw [← Category.assoc, hr₂, Category.id_comp, hb])
    exact ⟨a ≫ r', by rw [Category.assoc, h₁, ha]⟩
  have h₁ : ξ.coordinates c (g ≫ m) = fun l => (Y.p.map m).hom (η.coordinates c g l) :=
    funext fun l => hη g _ _ fun a => by rw [Functor.map_comp]; rfl
  have h₂ (f : MvPolynomial (Fin n) (Y.p.obj w)) {y' : Y.obj} (q : y ⟶ y') :
      f.eval₂ (Y.p.map (g ≫ q)).hom.toRingHom (fun l => (Y.p.map q).hom (η.coordinates c g l)) =
        (Y.p.map q).hom (f.eval₂ (Y.p.map g).hom.toRingHom (η.coordinates c g)) := by
    rw [Functor.map_comp]
    exact (MvPolynomial.eval₂_comp_left (Y.p.map q).hom.toRingHom _ _ f).symm
  obtain ⟨ζ, hζ, h₃⟩ := exists_coordinates_eq hY hα hw c (g ≫ m) hξ hz (g ≫ p)
    (η := fun l => (Y.p.map p).hom (η.coordinates c g l)) fun f hf => by
      rw [h₁, h₂] at hf
      rw [h₂, hm (hf.trans (map_zero _).symm), map_zero]
  exact ⟨ζ, hζ, Covector.isExtension_of_coordinates c hw hcp g p fun l => congrFun h₃ l⟩

end SatakeTheory.MainEquivalence

end
