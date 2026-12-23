import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.MainEquivalence.Kernels.Products
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ReachedPoints

/-!
# Crystals on products with a prestack that is reached smooth locally

Let a morphism `G : A ⟶ B` of prestacks in groupoids be fully faithful on morphisms into non-zero
reduced algebras, and let it reach every point over a reduced algebra smooth locally. Then its
product with any prestack has both properties, so crystals on `B × Z` are those on `A × Z`.

## Main results

* `SatakeTheory.MainEquivalence.bijective_timesMap_map`: morphisms of the product.
* `SatakeTheory.MainEquivalence.exists_timesMap_hom`: the points that it reaches.
* `SatakeTheory.MainEquivalence.isEquivalence_dmodPullback_timesMap_of_reached`: crystals.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsTheory.BunPicard (exists_prod_point)

namespace SatakeTheory.MainEquivalence

/-- Morphisms of the two components over one map of algebras form a morphism of a product. -/
theorem exists_prod_hom_of_isHomLift {k : Type u} [CommRing k] {A B : ClassicalPrestack k}
    {P Q : (A.prod B).obj} {R S : CommAlgCat.{u} k} (f : R ⟶ S) (φ : P.fst ⟶ Q.fst)
    (ψ : P.snd ⟶ Q.snd) (hφ : A.p.IsHomLift f φ) (hψ : B.p.IsHomLift f ψ) :
    ∃ m : P ⟶ Q, m.fst = φ ∧ m.snd = ψ := by
  refine ⟨⟨φ, ψ, ?_⟩, rfl, rfl⟩
  let i (c : (A.prod B).obj) : A.p.obj c.fst ⟶ B.p.obj c.snd := c.iso.hom
  have hi (c) : i c = eqToHom c.base_eq.symm := LanglandsTheory.prodPoint_iso_hom c
  have key : A.p.map φ ≫ i Q = i P ≫ B.p.map ψ := by
    rw [hi, hi, IsHomLift.fac' A.p f φ, IsHomLift.fac' B.p f ψ]
    simp
  exact key

section Products

variable {k : Type u} [Field k] {A B : ClassicalPrestack k}
  (G : A.toBasedCategory ⥤ᵇ B.toBasedCategory) (Z : ClassicalPrestack k)

/-- The product with a prestack is fully faithful where the morphism is. -/
theorem bijective_timesMap_map (P P' : (A.prod Z).obj) (hff : Function.Bijective
    (G.map : (P.fst ⟶ P'.fst) → (G.obj P.fst ⟶ G.obj P'.fst))) : Function.Bijective
      ((timesMap G Z).map : (P ⟶ P') → ((timesMap G Z).obj P ⟶ (timesMap G Z).obj P')) := by
  refine ⟨fun m m' e => ?_, fun m => ?_⟩
  · have e₁ : G.map m.fst = G.map m'.fst := congrArg (prodFst B Z).map e
    have e₂ : m.snd = m'.snd := congrArg (prodSnd B Z).map e
    exact FiberProductPoint.Hom.ext (hff.1 e₁) e₂
  · obtain ⟨a, ha⟩ := hff.2 m.fst
    obtain ⟨n, h₁, h₂⟩ := exists_prod_hom_of_isHomLift (P := P) (Q := P') (B.p.map m.fst) a m.snd
      ((G.isHomLift_iff _ a).1 (ha ▸ IsHomLift.map B.p (G.map a)))
      (FiberProductPoint.isHomLift_snd m)
    exact ⟨n, FiberProductPoint.Hom.ext ((congrArg G.map h₁).trans ha) h₂⟩

variable {G}
  (hG : ∀ x : B.obj, IsReduced (B.p.obj x) → ∀ p : PrimeSpectrum (B.p.obj x),
    ∃ (y : B.obj) (m : x ⟶ y), (∃ z, Nonempty (G.obj z ⟶ y)) ∧
      (B.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (B.p.map m).hom.toRingHom))

include hG

/-- The product with a prestack reaches the points smooth locally if the morphism does. -/
theorem exists_timesMap_hom (x : (B.prod Z).obj) (hx : IsReduced ((B.prod Z).p.obj x))
    (p : PrimeSpectrum ((B.prod Z).p.obj x)) :
    ∃ (y : (B.prod Z).obj) (m : x ⟶ y), (∃ z, Nonempty ((timesMap G Z).obj z ⟶ y)) ∧
      ((B.prod Z).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((B.prod Z).p.map m).hom.toRingHom) := by
  obtain ⟨y, m, ⟨a, ⟨g⟩⟩, hm, hp⟩ := hG x.fst hx p
  obtain ⟨a₁, φ, hφ⟩ := A.exists_lift a (eqToHom (G.w_obj a).symm ≫ B.p.map g)
  obtain ⟨z₁, ψ, hψ⟩ := Z.exists_lift x.snd (eqToHom x.base_eq ≫ B.p.map m)
  rw [IsHomLift.lift_eqToHom_comp_iff] at hφ hψ
  have := (G.isHomLift_iff (B.p.map g) φ).2 hφ
  have := B.isStronglyCocartesian_of_isHomLift (B.p.map g) (G.map φ)
  obtain ⟨θ, hθ⟩ : ∃ θ : G.obj a₁ ⟶ y, B.p.IsHomLift (𝟙 (B.p.obj y)) θ :=
    ⟨Functor.IsCocartesian.map B.p (B.p.map g) (G.map φ) g, inferInstance⟩
  have hz : Z.p.obj z₁ = B.p.obj y := IsHomLift.codomain_eq Z.p (B.p.map m) ψ
  have ha : A.p.obj a₁ = B.p.obj y := IsHomLift.codomain_eq A.p (B.p.map g) φ
  obtain ⟨R, rfl, rfl⟩ := exists_prod_point y z₁ hz
  obtain ⟨c, rfl, hc⟩ := exists_prod_point a₁ R.snd (hz.trans ha.symm)
  obtain ⟨n, rfl, -⟩ := exists_prod_hom_of_isHomLift (P := x) (Q := R) (B.p.map m) m ψ
    (IsHomLift.map B.p m) hψ
  obtain ⟨v, -⟩ := exists_prod_hom_of_isHomLift (P := (timesMap G Z).obj c) (Q := R)
    (𝟙 (B.p.obj R.fst)) θ (eqToHom hc) hθ (IsHomLift.eqToHom_codomain_lift_id hc hz)
  exact ⟨R, n, ⟨c, ⟨v⟩⟩, hm, hp⟩

end Products

variable {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k}
  (G : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
  (hff : ∀ z z' : A.obj, IsReduced (A.p.obj z') → Nontrivial (A.p.obj z') →
    Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
  (hG : ∀ x : B.obj, IsReduced (B.p.obj x) → ∀ p : PrimeSpectrum (B.p.obj x),
    ∃ (y : B.obj) (m : x ⟶ y), (∃ z, Nonempty (G.obj z ⟶ y)) ∧
      (B.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (B.p.map m).hom.toRingHom))

include hff hG

/-- **Crystals with parameters are those on a prestack that reaches the points smooth locally.** -/
theorem isEquivalence_dmodPullback_timesMap_of_reached (Z : ClassicalPrestack k) :
    InfinityCat.IsEquivalence (dmodPullback (timesMap G Z)) :=
  isEquivalence_dmodPullback_of_reached _
    (fun P P' h h' => bijective_timesMap_map G Z P P' (hff _ _ h h')) (exists_timesMap_hom Z hG)

end SatakeTheory.MainEquivalence
