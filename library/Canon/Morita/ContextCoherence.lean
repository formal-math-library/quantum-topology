/-
Associativity and unit isomorphisms for the composition of Morita contexts.
-/
import Canon.Lemmas.Morita.ExtNested
import Canon.Lemmas.Morita.ExtTriple
import Canon.Morita.ContextMap

/-!
# Associativity and unit isomorphisms for Morita contexts

The composition of Morita contexts is associative and unital up to isomorphisms of Morita
contexts, whose maps of bimodules are the associativity and unit isomorphisms of the relative
tensor product.

## Main definitions

* `Morita.Context.assoc c d e : (c.comp d).comp e ≅ c.comp (d.comp e)`.
* `Morita.Context.leftUnitor c : (Context.refl A).comp c ≅ c`.
* `Morita.Context.rightUnitor c : c.comp (Context.refl B) ≅ c`.

## Main statements

* `Morita.Context.assoc_naturality`, `Morita.Context.leftUnitor_naturality`,
  `Morita.Context.rightUnitor_naturality`: the three isomorphisms are natural.
* `Morita.Context.pentagon`, `Morita.Context.triangle`: the pentagon and triangle identities.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A B C D E : Alg2.{u} k}

theorem assoc_unit_inv (c : Context A B) (d : Context B C) (e : Context C D) :
    (α_ e.M d.M c.M).inv ▷ ((c.comp d).comp e).N ≫
        (c.comp (d.comp e)).M ◁ (α_ c.N d.N e.N).hom ≫ (c.comp (d.comp e)).unit.inv =
      ((c.comp d).comp e).unit.inv :=
  Alg2.hom₂_ext₃₃ fun _ _ _ _ _ _ => rfl

theorem assoc_counit (c : Context A B) (d : Context B C) (e : Context C D) :
    (α_ c.N d.N e.N).hom ▷ ((c.comp d).comp e).M ≫
        (c.comp (d.comp e)).N ◁ (α_ e.M d.M c.M).inv ≫ (c.comp (d.comp e)).counit.hom =
      ((c.comp d).comp e).counit.hom :=
  Alg2.hom₂_ext₃₃' fun _ _ _ _ _ _ => rfl

/-- The associativity isomorphism `(c ∘ d) ∘ e ≅ c ∘ (d ∘ e)` of Morita contexts: on the
bimodules, `m'' ⊗ (m' ⊗ m) ↦ (m'' ⊗ m') ⊗ m` and `(n ⊗ n') ⊗ n'' ↦ n ⊗ (n' ⊗ n'')`. -/
def assoc (c : Context A B) (d : Context B C) (e : Context C D) :
    (c.comp d).comp e ≅ c.comp (d.comp e) :=
  isoMk (c := (c.comp d).comp e) (c' := c.comp (d.comp e)) (α_ e.M d.M c.M).symm
    (α_ c.N d.N e.N) (assoc_unit_inv c d e) (assoc_counit c d e)

@[simp]
theorem assoc_hom_f (c : Context A B) (d : Context B C) (e : Context C D) :
    (assoc c d e).hom.f = (α_ e.M d.M c.M).inv :=
  rfl

@[simp]
theorem assoc_hom_g (c : Context A B) (d : Context B C) (e : Context C D) :
    (assoc c d e).hom.g = (α_ c.N d.N e.N).hom :=
  rfl

theorem leftUnitor_unit_inv (c : Context A B) :
    (ρ_ c.M).hom ▷ ((refl A).comp c).N ≫ c.M ◁ (λ_ c.N).hom ≫ c.unit.inv =
      ((refl A).comp c).unit.inv :=
  Alg2.hom₂_ext₂₂ fun (m : c.M.carrier) (a : A.carrier) (a' : A.carrier) (n : c.N.carrier) => by
    show c.unit.inv (tmul c.M.str c.N.str (c.M.str.rsmul (op a) m) (c.N.str.lsmul a' n)) =
      c.unit.inv (tmul c.M.str c.N.str m (c.N.str.lsmul (a * a') n))
    rw [tmul_rsmul, map_mul]
    rfl

theorem leftUnitor_counit (c : Context A B) :
    (λ_ c.N).hom ▷ ((refl A).comp c).M ≫ c.N ◁ (ρ_ c.M).hom ≫ c.counit.hom =
      ((refl A).comp c).counit.hom :=
  Alg2.hom₂_ext₂₂ fun (a' : A.carrier) (n : c.N.carrier) (m : c.M.carrier) (a : A.carrier) => by
    show c.counit.hom (tmul c.N.str c.M.str (c.N.str.lsmul a' n) (c.M.str.rsmul (op a) m)) =
      (𝟙 A : A ⟶ A).str.lsmul a'
        ((𝟙 A : A ⟶ A).str.rsmul (op a) (c.counit.hom (tmul c.N.str c.M.str n m)))
    rw [Alg2.map_lsmul_tmul, Alg2.map_tmul_rsmul]

/-- The left unit isomorphism `1_A ∘ c ≅ c` of Morita contexts: on the bimodules,
`m ⊗ a ↦ m · a` and `a ⊗ n ↦ a · n`. -/
def leftUnitor (c : Context A B) : (refl A).comp c ≅ c :=
  isoMk (c := (refl A).comp c) (c' := c) (ρ_ c.M) (λ_ c.N) (leftUnitor_unit_inv c)
    (leftUnitor_counit c)

@[simp]
theorem leftUnitor_hom_f (c : Context A B) : (leftUnitor c).hom.f = (ρ_ c.M).hom :=
  rfl

@[simp]
theorem leftUnitor_hom_g (c : Context A B) : (leftUnitor c).hom.g = (λ_ c.N).hom :=
  rfl

theorem rightUnitor_unit_inv (c : Context A B) :
    (λ_ c.M).hom ▷ (c.comp (refl B)).N ≫ c.M ◁ (ρ_ c.N).hom ≫ c.unit.inv =
      (c.comp (refl B)).unit.inv :=
  Alg2.hom₂_ext₂₂ fun (b : B.carrier) (m : c.M.carrier) (n : c.N.carrier) (b' : B.carrier) => by
    show c.unit.inv (tmul c.M.str c.N.str (c.M.str.lsmul b m) (c.N.str.rsmul (op b') n)) =
      (𝟙 B : B ⟶ B).str.lsmul b
        ((𝟙 B : B ⟶ B).str.rsmul (op b') (c.unit.inv (tmul c.M.str c.N.str m n)))
    rw [Alg2.map_lsmul_tmul, Alg2.map_tmul_rsmul]

theorem rightUnitor_counit (c : Context A B) :
    (ρ_ c.N).hom ▷ (c.comp (refl B)).M ≫ c.N ◁ (λ_ c.M).hom ≫ c.counit.hom =
      (c.comp (refl B)).counit.hom :=
  Alg2.hom₂_ext₂₂ fun (n : c.N.carrier) (b' : B.carrier) (b : B.carrier) (m : c.M.carrier) => by
    show c.counit.hom (tmul c.N.str c.M.str (c.N.str.rsmul (op b') n) (c.M.str.lsmul b m)) =
      c.counit.hom (tmul c.N.str c.M.str n (c.M.str.lsmul (b' * b) m))
    rw [tmul_rsmul, map_mul]
    rfl

/-- The right unit isomorphism `c ∘ 1_B ≅ c` of Morita contexts: on the bimodules,
`b ⊗ m ↦ b · m` and `n ⊗ b ↦ n · b`. -/
def rightUnitor (c : Context A B) : c.comp (refl B) ≅ c :=
  isoMk (c := c.comp (refl B)) (c' := c) (λ_ c.M) (ρ_ c.N) (rightUnitor_unit_inv c)
    (rightUnitor_counit c)

@[simp]
theorem rightUnitor_hom_f (c : Context A B) : (rightUnitor c).hom.f = (λ_ c.M).hom :=
  rfl

@[simp]
theorem rightUnitor_hom_g (c : Context A B) : (rightUnitor c).hom.g = (ρ_ c.N).hom :=
  rfl

/-- The associativity isomorphism of Morita contexts is natural. -/
theorem assoc_naturality {c c' : Context A B} {d d' : Context B C} {e e' : Context C D}
    (p : c ⟶ c') (q : d ⟶ d') (r : e ⟶ e') :
    compMap (compMap p q) r ≫ (assoc c' d' e').hom =
      (assoc c d e).hom ≫ compMap p (compMap q r) :=
  Hom.ext (Alg2.hom₂_ext₃' fun _ _ _ => rfl) (Alg2.hom₂_ext₃ fun _ _ _ => rfl)

/-- The left unit isomorphism of Morita contexts is natural. -/
theorem leftUnitor_naturality {c c' : Context A B} (p : c ⟶ c') :
    compMap (𝟙 (refl A)) p ≫ (leftUnitor c').hom = (leftUnitor c).hom ≫ p :=
  Hom.ext (Alg2.hom₂_ext₂ fun m a => (Alg2.map_rsmul p.f (op a) m).symm)
    (Alg2.hom₂_ext₂ fun a n => (Alg2.map_lsmul p.g a n).symm)

/-- The right unit isomorphism of Morita contexts is natural. -/
theorem rightUnitor_naturality {c c' : Context A B} (p : c ⟶ c') :
    compMap p (𝟙 (refl B)) ≫ (rightUnitor c').hom = (rightUnitor c).hom ≫ p :=
  Hom.ext (Alg2.hom₂_ext₂ fun b m => (Alg2.map_lsmul p.f b m).symm)
    (Alg2.hom₂_ext₂ fun n b => (Alg2.map_rsmul p.g (op b) n).symm)

/-- The pentagon identity for the composition of Morita contexts. -/
theorem pentagon (c : Context A B) (d : Context B C) (e : Context C D) (f : Context D E) :
    compMap (assoc c d e).hom (𝟙 f) ≫ (assoc c (d.comp e) f).hom ≫
        compMap (𝟙 c) (assoc d e f).hom =
      (assoc (c.comp d) e f).hom ≫ (assoc c d (e.comp f)).hom :=
  Hom.ext (Alg2.hom₂_ext₄' fun _ _ _ _ => rfl) (Alg2.hom₂_ext₄ fun _ _ _ _ => rfl)

/-- The triangle identity for the composition of Morita contexts. -/
theorem triangle (c : Context A B) (d : Context B C) :
    (assoc c (refl B) d).hom ≫ compMap (𝟙 c) (leftUnitor d).hom =
      compMap (rightUnitor c).hom (𝟙 d) :=
  Hom.ext
    (Alg2.hom₂_ext₃' fun (md : d.M.carrier) (b : B.carrier) (mc : c.M.carrier) =>
      tmul_rsmul (s := d.M.str) (t := c.M.str) b md mc)
    (Alg2.hom₂_ext₃ fun (nc : c.N.carrier) (b : B.carrier) (nd : d.N.carrier) =>
      (tmul_rsmul (s := c.N.str) (t := d.N.str) b nc nd).symm)

/-- Composing with an identity morphism on the left is compatible with composition. -/
theorem compMap_id_left_comp (c : Context A B) {d d' d'' : Context B C} (q : d ⟶ d')
    (q' : d' ⟶ d'') : compMap (𝟙 c) (q ≫ q') = compMap (𝟙 c) q ≫ compMap (𝟙 c) q' := by
  rw [← compMap_comp, Category.id_comp]

/-- Composing with an identity morphism on the right is compatible with composition. -/
theorem compMap_comp_id_right {c c' c'' : Context A B} (p : c ⟶ c') (p' : c' ⟶ c'')
    (d : Context B C) : compMap (p ≫ p') (𝟙 d) = compMap p (𝟙 d) ≫ compMap p' (𝟙 d) := by
  rw [← compMap_comp, Category.id_comp]

/-- The interchange law for morphisms of composite Morita contexts. -/
theorem compMap_exchange {c c' : Context A B} {d d' : Context B C} (p : c ⟶ c') (q : d ⟶ d') :
    compMap (𝟙 c) q ≫ compMap p (𝟙 d') = compMap p (𝟙 d) ≫ compMap (𝟙 c') q := by
  rw [← compMap_comp, ← compMap_comp, Category.id_comp, Category.comp_id, Category.id_comp,
    Category.comp_id]

theorem compMap_refl_left {c c' : Context A B} (p : c ⟶ c') :
    compMap (𝟙 (refl A)) p = (leftUnitor c).hom ≫ p ≫ (leftUnitor c').inv := by
  rw [← Category.assoc, ← leftUnitor_naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

theorem compMap_refl_right {c c' : Context A B} (p : c ⟶ c') :
    compMap p (𝟙 (refl B)) = (rightUnitor c).hom ≫ p ≫ (rightUnitor c').inv := by
  rw [← Category.assoc, ← rightUnitor_naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

theorem compMap_comp_left (c : Context A B) (d : Context B C) {e e' : Context C D}
    (r : e ⟶ e') :
    compMap (𝟙 (c.comp d)) r =
      (assoc c d e).hom ≫ compMap (𝟙 c) (compMap (𝟙 d) r) ≫ (assoc c d e').inv := by
  rw [← Category.assoc, ← assoc_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    compMap_id]

theorem compMap_comp_right {c c' : Context A B} (p : c ⟶ c') (d : Context B C)
    (e : Context C D) :
    compMap p (𝟙 (d.comp e)) =
      (assoc c d e).inv ≫ compMap (compMap p (𝟙 d)) (𝟙 e) ≫ (assoc c' d e).hom := by
  rw [assoc_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, compMap_id]

theorem compMap_compMap_assoc (c : Context A B) {d d' : Context B C} (q : d ⟶ d')
    (e : Context C D) :
    compMap (compMap (𝟙 c) q) (𝟙 e) =
      (assoc c d e).hom ≫ compMap (𝟙 c) (compMap q (𝟙 e)) ≫ (assoc c d' e).inv := by
  rw [← Category.assoc, ← assoc_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Context

end Morita
