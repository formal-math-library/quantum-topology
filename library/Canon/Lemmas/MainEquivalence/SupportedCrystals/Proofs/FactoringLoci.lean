import Canon.Lemmas.MainEquivalence.Isogeny.TransportMaps
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClosedLifts

/-!
# Loci at which maps over a map of operations factor

Let finitely many functions decide whether a map of images along a map of operations comes from one
of objects.  Then the points at which a morphism over this map factors through another are a cut-out
locus.

## Main results

* `MainEquivalence.HasClosedLifts.cutOut_of_maps`
-/

universe u v

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke
open LanglandsTheory.Kashiwara (CutOut avoiding)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {ρ σ : B} {f : ρ ⟶ σ} {Q : ClassicalPrestack k}

/-- Maps through the inverses of natural isomorphisms are natural. -/
private theorem comp_comp_of_inverse {D : Type*} [Category D] {x x' y y' b b' : D} {u : x ⟶ x'}
    {v : y ⟶ y'} {z : b ⟶ b'} {t : x ⟶ b} {t' : x' ⟶ b'} {s : y ⟶ b} {s' : y' ⟶ b'} {r : b ⟶ y}
    {r' : b' ⟶ y'} (h : u ≫ t' = t ≫ z) (h' : v ≫ s' = s ≫ z) (hr : r ≫ s = 𝟙 _)
    (hr' : s' ≫ r' = 𝟙 _) : u ≫ t' ≫ r' = (t ≫ r) ≫ v := by
  rw [reassoc_of% h, Category.assoc, ← Category.comp_id v, ← hr', reassoc_of% h', reassoc_of% hr]

/-- A composite with an inverse in terms of the isomorphism. -/
private theorem eq_comp_iff_of_inverse {D : Type*} [Category D] {x y b : D} {u : x ⟶ y} {t : x ⟶ b}
    {s : y ⟶ b} {r : b ⟶ y} (h : s ≫ r = 𝟙 _) (h' : r ≫ s = 𝟙 _) : u = t ≫ r ↔ u ≫ s = t := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e, Category.assoc, h', Category.comp_id]
  · rw [← e, Category.assoc, h, Category.comp_id]

/-- **The points at which a map over a map of operations factors through another** are cut out. -/
theorem HasClosedLifts.cutOut_of_maps (h : HasClosedLifts (operationTransport p hlift hfac f))
    (Y Y' : Q.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory)
    (Z : Q.obj → (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ)
    {n : ∀ q, (Y.obj q).1 ⟶ (Z q).1} {m : ∀ q, (Y'.obj q).1 ⟶ (Z q).1}
    (hn : ∀ q, (p.map (n q)).1 = eqToHom (Y.obj q).2 ≫ f ≫ eqToHom (Z q).2.symm)
    (hm : ∀ q, (p.map (m q)).1 = eqToHom (Y'.obj q).2 ≫ f ≫ eqToHom (Z q).2.symm)
    (hm' : ∀ q, IsIso (p.map (m q)).2)
    (nat : ∀ {q q' : Q.obj} (l : q ⟶ q'), ∃ z : Z q ⟶ Z q',
      (Y.map l).1 ≫ n q' = n q ≫ z.1 ∧ (Y'.map l).1 ≫ m q' = m q ≫ z.1) :
    CutOut Q {q | ∃ w : Y.obj q ⟶ Y'.obj q, w.1 ≫ m q = n q}
      (avoiding Q {q | ∃ w : Y.obj q ⟶ Y'.obj q, w.1 ≫ m q = n q}) := by
  let U := operationTransport p hlift hfac f
  choose t ht using fun q => exists_transportHom_comp_eq hlift hfac (n q) (hn q)
  choose s hs using fun q => exists_transportHom_comp_eq hlift hfac (m q) (hm q)
  have hs' (q : Q.obj) : ∃ s' : Z q ⟶ transportObj p hlift f (Y'.obj q), s q ≫ s' = 𝟙 _ ∧
      s' ≫ s q = 𝟙 _ := by
    let D := operationFibre p hlift hfac σ
    have := D.isStronglyCocartesian (s q)
    have : IsIso (D.p.map (s q)) := by
      have := hm' q
      exact isIso_map_of_transportHom_comp (hs q)
    have : IsIso (s q) :=
      Functor.IsStronglyCocartesian.isIso_of_base_isIso D.p (D.p.map (s q)) (s q)
    exact ⟨inv (s q), IsIso.hom_inv_id (s q), IsIso.inv_hom_id (s q)⟩
  choose s' h₁ h₂ using hs'
  have hθ {q q' : Q.obj} (l : q ⟶ q') : U.map (Y.map l) ≫ t q' ≫ s' q' =
      (t q ≫ s' q) ≫ U.map (Y'.map l) := by
    obtain ⟨z, hz, hz'⟩ := nat l
    exact comp_comp_of_inverse (operationTransport_map_comp_eq (ht q) (ht q') hz)
      (operationTransport_map_comp_eq (hs q) (hs q') hz') (h₂ q) (h₁ q')
  have hw (q : Q.obj) (w : Y.obj q ⟶ Y'.obj q) : U.map w = t q ≫ s' q ↔ w.1 ≫ m q = n q := by
    have e := transportHom_comp_map_comp (l := w) (hs q)
    exact (eq_comp_iff_of_inverse (h₁ q) (h₂ q)).trans
      ⟨fun h => e.symm.trans ((congrArg (fun x : transportObj p hlift f (Y.obj q) ⟶ Z q =>
        transportHom p hlift f (Y.obj q) ≫ x.1) h).trans (ht q)),
        fun h => transportObj_hom_ext hlift hfac (e.trans (h.trans (ht q).symm))⟩
  have e : {q | ∃ w : Y.obj q ⟶ Y'.obj q, U.map w = t q ≫ s' q} =
      {q | ∃ w : Y.obj q ⟶ Y'.obj q, w.1 ≫ m q = n q} := Set.ext fun q => exists_congr (hw q)
  exact e ▸ h.cutOut Y Y' (fun q => t q ≫ s' q) hθ

end MainEquivalence
