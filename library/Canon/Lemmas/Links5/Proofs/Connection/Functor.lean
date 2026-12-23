import Canon.Lemmas.Links5.Connection.FlatCategory
import Canon.Lemmas.Links5.Proofs.Connection.FlatFields
import Canon.Lemmas.Links5.Proofs.Connection.ProofFlat

/-!
# The category of connections of the proofs in the published one

## Main definitions

* `Links5.toFlatField`: a flat field of the proofs as a published flat field.
* `Links5.toPublished`: the functor to the published category of connections. It is full and
  faithful.

## Main results

* `Links5.toPublished_map_ofField`: the functor sends the morphism of a flat field to that of the
  published flat field.
-/

open CategoryTheory MonoidalCategory
open scoped Matrix ComplexConjugate

noncomputable section

namespace Links5

open Published5 Subfactor

variable {K : StringGraph} (hK : K.IsConnected) {b : K.V} (hb : K.start b)

section Field

variable {γ δ ε : Subfactor.Connection K K}

/-- A flat field of the proofs as a flat field of the published connections. -/
def toFlatField (c : Connection.Flat γ δ) :
    FlatField (connection hK hb γ) (connection hK hb δ) :=
  flatField (blocks hK hb c.1) ((mem_flat_iff c.2.1).1 c.2)

theorem toFlatField_surjective (u : FlatField (connection hK hb γ) (connection hK hb δ)) :
    ∃ c : Connection.Flat γ δ, toFlatField hK hb c = u := by
  let c : Matrix δ.E γ.E ℂ := Matrix.of fun f e =>
    if h : δ.s f = γ.s e ∧ δ.t f = γ.t e then
      u.val (γ.s e) (γ.t e) ⟨f, h⟩ ⟨e, rfl, rfl⟩ else 0
  have h1 : blocks hK hb c = u.val := by
    funext x z
    ext ⟨f, hf⟩ ⟨e, he⟩
    obtain ⟨rfl, rfl⟩ := he
    exact dif_pos hf
  have h2 : ∀ f e, ¬ (δ.s f = γ.s e ∧ δ.t f = γ.t e) → c f e = 0 := fun f e h => dif_neg h
  exact ⟨⟨c, (mem_flat_iff h2).2 (h1 ▸ u.whisker_mul_matrix)⟩, FlatField.ext h1⟩

theorem toFlatField_injective :
    Function.Injective (toFlatField hK hb : Connection.Flat γ δ → _) := fun c d h => by
  refine Subtype.ext (Matrix.ext fun f e => ?_)
  by_cases hp : δ.s f = γ.s e ∧ δ.t f = γ.t e
  · have h1 : blocks hK hb c.1 = blocks hK hb d.1 := congrArg FlatField.val h
    exact congrFun (congrFun (congrFun (congrFun h1 (γ.s e)) (γ.t e)) ⟨f, hp⟩) ⟨e, rfl, rfl⟩
  · rw [c.2.1 f e hp, d.2.1 f e hp]

theorem toFlatField_oneField (γ : Subfactor.Connection K K) :
    toFlatField hK hb (oneField γ) = idFlat (connection hK hb γ) :=
  FlatField.ext <| funext fun x => funext fun z =>
    Matrix.ext fun (f : Fibre γ.s γ.t x z) (e : Fibre γ.s γ.t x z) => by
      show (1 : Matrix γ.E γ.E ℂ) f.1 e.1 =
        (1 : Matrix (Fibre γ.s γ.t x z) (Fibre γ.s γ.t x z) ℂ) f e
      rw [Matrix.one_apply, Matrix.one_apply]
      exact if_congr Subtype.ext_iff.symm rfl rfl

theorem toFlatField_mulField (c : Connection.Flat γ δ) (d : Connection.Flat δ ε) :
    toFlatField hK hb (mulField c d) = compFlat (toFlatField hK hb c) (toFlatField hK hb d) := by
  refine FlatField.ext (funext fun x => funext fun z => Matrix.ext fun g e => ?_)
  refine (Matrix.mul_apply (M := d.1) (N := c.1)).trans
    ((sum_fibre δ.s δ.t x z (fun f => d.1 g.1 f * c.1 f e.1) fun f hf => ?_).symm.trans ?_)
  · rw [c.2.1 f e.1 fun h' => hf ⟨h'.1.trans e.2.1, h'.2.trans e.2.2⟩, mul_zero]
  · exact (Matrix.mul_apply (M := blocks hK hb d.1 x z) (N := blocks hK hb c.1 x z)).symm

end Field

section Category

variable {γ δ : ConnCat K}

/-- The flat field of a morphism. -/
def fieldOf (f : γ ⟶ δ) : Connection.Flat (K := K) (L := K) γ δ :=
  (Connection.flatEquivHom hK γ δ).symm f.hom

theorem fieldOf_ofField (c : Connection.Flat (K := K) (L := K) γ δ) :
    fieldOf hK (ofField c) = c :=
  (Connection.flatEquivHom hK γ δ).symm_apply_apply c

end Category

/-- The category of connections of the proofs in the published one. -/
def toPublished : ConnCat K ⥤ ConnectionCategory (pointedGraph hK hb) where
  obj γ := connection hK hb γ
  map f := ofFlat (toFlatField hK hb (fieldOf hK f))
  map_id γ := by
    rw [← ofField_oneField, fieldOf_ofField]
    exact (congrArg ofFlat (toFlatField_oneField (K := K) hK hb γ)).trans
      (ofFlat_idFlat (K := pointedGraph hK hb) (connection hK hb γ))
  map_comp f g := by
    obtain ⟨c, rfl⟩ := exists_ofField f
    obtain ⟨d, rfl⟩ := exists_ofField g
    rw [ofField_comp, fieldOf_ofField, fieldOf_ofField, fieldOf_ofField]
    exact (congrArg ofFlat (toFlatField_mulField (K := K) hK hb c d)).trans (ofFlat_comp _ _).symm

theorem toPublished_map_ofField {γ δ : ConnCat K} (c : Connection.Flat (K := K) (L := K) γ δ) :
    (toPublished hK hb).map (ofField c) = ofFlat (toFlatField (K := K) hK hb c) :=
  congrArg (fun c => ofFlat (toFlatField (K := K) hK hb c)) (fieldOf_ofField hK c)

instance : (toPublished hK hb).Faithful where
  map_injective {γ δ f g} h := by
    obtain ⟨c, rfl⟩ := exists_ofField f
    obtain ⟨d, rfl⟩ := exists_ofField g
    rw [toPublished_map_ofField, toPublished_map_ofField] at h
    exact congrArg ofField (toFlatField_injective (K := K) hK hb
      ((bijective_ofFlat _ _).1 h))

instance : (toPublished hK hb).Full where
  map_surjective {γ δ} f := by
    obtain ⟨u, rfl⟩ := (bijective_ofFlat _ _).2 f
    obtain ⟨c, rfl⟩ := toFlatField_surjective (K := K) hK hb u
    exact ⟨ofField c, toPublished_map_ofField hK hb c⟩

end Links5
