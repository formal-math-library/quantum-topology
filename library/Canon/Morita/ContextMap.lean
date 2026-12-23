/-
Inverses and composites of morphisms of Morita contexts.
-/
import Canon.Lemmas.Morita.Context
import Canon.Lemmas.Morita.Ext
import Canon.Morita.ContextOps

/-!
# Inverses and composites of morphisms of Morita contexts

Taking the inverse of a Morita context and composing two Morita contexts are functorial in
morphisms of Morita contexts.

## Main definitions

* `Morita.Context.symmMap p : c.symm ⟶ c'.symm` for `p : c ⟶ c'`.
* `Morita.Context.compMap p q : c.comp d ⟶ c'.comp d'` for `p : c ⟶ c'` and `q : d ⟶ d'`.
* `Morita.Context.compIso p q : c.comp d ≅ c'.comp d'` for isomorphisms `p` and `q`.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A B C : Alg2.{u} k}

/-- A morphism `(f, g)` of Morita contexts preserves the pairing `η⁻¹`:
`η'⁻¹ ∘ (f ⊗ g) = η⁻¹`. -/
theorem Hom.comp_unit_inv {c c' : Context A B} (p : c ⟶ c') :
    p.f ▷ c.N ≫ c'.M ◁ p.g ≫ c'.unit.inv = c.unit.inv := by
  rw [← cancel_epi c.unit.hom, Iso.hom_inv_id, ← Category.assoc, ← Category.assoc,
    Category.assoc c.unit.hom, p.unit_comp, Iso.hom_inv_id]

/-- The morphism `(g, f) : c⁻¹ ⟶ c'⁻¹` between the inverses given by a morphism
`(f, g) : c ⟶ c'` of Morita contexts. -/
def symmMap {c c' : Context A B} (p : c ⟶ c') : c.symm ⟶ c'.symm :=
  homMk (c := c.symm) (c' := c'.symm) p.g p.f p.comp_counit p.comp_unit_inv

@[simp]
theorem symmMap_f {c c' : Context A B} (p : c ⟶ c') : Hom.f (symmMap p) = p.g :=
  rfl

@[simp]
theorem symmMap_g {c c' : Context A B} (p : c ⟶ c') : Hom.g (symmMap p) = p.f :=
  rfl

@[simp]
theorem symmMap_id (c : Context A B) : symmMap (𝟙 c) = 𝟙 c.symm :=
  rfl

@[simp]
theorem symmMap_comp {c c' c'' : Context A B} (p : c ⟶ c') (q : c' ⟶ c'') :
    symmMap (p ≫ q) = symmMap p ≫ symmMap q :=
  rfl

theorem compMap_unit_inv {c c' : Context A B} {d d' : Context B C} (p : c ⟶ c') (q : d ⟶ d') :
    (q.f ▷ c.M ≫ d'.M ◁ p.f) ▷ (c.comp d).N ≫
        (c'.comp d').M ◁ (p.g ▷ d.N ≫ c'.N ◁ q.g) ≫ (c'.comp d').unit.inv =
      (c.comp d).unit.inv := by
  refine Alg2.hom₂_ext₂₂ fun (m' : d.M.carrier) (m : c.M.carrier) (n : c.N.carrier)
    (n' : d.N.carrier) => ?_
  show (compUnitInv c' d').hom (tmul (d'.M ≫ c'.M).str (c'.N ≫ d'.N).str
      (tmul d'.M.str c'.M.str (q.f m') (p.f m)) (tmul c'.N.str d'.N.str (p.g n) (q.g n'))) =
    (compUnitInv c d).hom (tmul (d.M ≫ c.M).str (c.N ≫ d.N).str (tmul d.M.str c.M.str m' m)
      (tmul c.N.str d.N.str n n'))
  rw [compUnitInv_hom_tmul, compUnitInv_hom_tmul, p.unit_inv_apply, ← Alg2.map_lsmul,
    q.unit_inv_apply]

theorem compMap_counit {c c' : Context A B} {d d' : Context B C} (p : c ⟶ c') (q : d ⟶ d') :
    (p.g ▷ d.N ≫ c'.N ◁ q.g) ▷ (c.comp d).M ≫
        (c'.comp d').N ◁ (q.f ▷ c.M ≫ d'.M ◁ p.f) ≫ (c'.comp d').counit.hom =
      (c.comp d).counit.hom := by
  refine Alg2.hom₂_ext₂₂ fun (n : c.N.carrier) (n' : d.N.carrier) (m' : d.M.carrier)
    (m : c.M.carrier) => ?_
  show (compCounit c' d').hom (tmul (c'.N ≫ d'.N).str (d'.M ≫ c'.M).str
      (tmul c'.N.str d'.N.str (p.g n) (q.g n')) (tmul d'.M.str c'.M.str (q.f m') (p.f m))) =
    (compCounit c d).hom (tmul (c.N ≫ d.N).str (d.M ≫ c.M).str (tmul c.N.str d.N.str n n')
      (tmul d.M.str c.M.str m' m))
  rw [compCounit_hom_tmul, compCounit_hom_tmul, q.counit_apply, ← Alg2.map_lsmul,
    p.counit_apply]

/-- The composite of two morphisms of Morita contexts: for `p = (f, g) : c ⟶ c'` between `A`
and `B` and `q = (f', g') : d ⟶ d'` between `B` and `C`, the morphism
`(f' ⊗ f, g ⊗ g') : c.comp d ⟶ c'.comp d'`. -/
def compMap {c c' : Context A B} {d d' : Context B C} (p : c ⟶ c') (q : d ⟶ d') :
    c.comp d ⟶ c'.comp d' :=
  homMk (c := c.comp d) (c' := c'.comp d') (q.f ▷ c.M ≫ d'.M ◁ p.f) (p.g ▷ d.N ≫ c'.N ◁ q.g)
    (compMap_unit_inv p q) (compMap_counit p q)

@[simp]
theorem compMap_f_tmul {c c' : Context A B} {d d' : Context B C} (p : c ⟶ c') (q : d ⟶ d')
    (m' : d.M.carrier) (m : c.M.carrier) :
    (compMap p q).f (tmul d.M.str c.M.str m' m) = tmul d'.M.str c'.M.str (q.f m') (p.f m) :=
  rfl

@[simp]
theorem compMap_g_tmul {c c' : Context A B} {d d' : Context B C} (p : c ⟶ c') (q : d ⟶ d')
    (n : c.N.carrier) (n' : d.N.carrier) :
    (compMap p q).g (tmul c.N.str d.N.str n n') = tmul c'.N.str d'.N.str (p.g n) (q.g n') :=
  rfl

@[simp]
theorem compMap_id (c : Context A B) (d : Context B C) : compMap (𝟙 c) (𝟙 d) = 𝟙 (c.comp d) :=
  Hom.ext (Alg2.hom₂_ext₂ fun _ _ => rfl) (Alg2.hom₂_ext₂ fun _ _ => rfl)

theorem compMap_comp {c c' c'' : Context A B} {d d' d'' : Context B C} (p : c ⟶ c')
    (p' : c' ⟶ c'') (q : d ⟶ d') (q' : d' ⟶ d'') :
    compMap (p ≫ p') (q ≫ q') = compMap p q ≫ compMap p' q' :=
  Hom.ext (Alg2.hom₂_ext₂ fun _ _ => rfl) (Alg2.hom₂_ext₂ fun _ _ => rfl)

/-- The composite of two isomorphisms of Morita contexts. -/
def compIso {c c' : Context A B} {d d' : Context B C} (p : c ≅ c') (q : d ≅ d') :
    c.comp d ≅ c'.comp d' where
  hom := compMap p.hom q.hom
  inv := compMap p.inv q.inv
  hom_inv_id := by rw [← compMap_comp, Iso.hom_inv_id, Iso.hom_inv_id, compMap_id]
  inv_hom_id := by rw [← compMap_comp, Iso.inv_hom_id, Iso.inv_hom_id, compMap_id]

end Context

end Morita
