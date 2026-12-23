import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Primitive

/-!
# The value of a chain map between coloured summands

A colour cycle of a complex of cobordisms is a summand in degree zero with a colouring of its
circles at which all edges have value zero, as at the oriented resolution. Between two colour
cycles a chain map has a value, which homotopies do not change.

## Main definitions

* `Canon.BarNatan.ColourCycle`, `Canon.BarNatan.colourPairing`.

## Main results

* `Canon.BarNatan.colourPairing_eq_of_homotopy`, `Canon.BarNatan.colourPairing_id`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UndottedCob Sum

variable {n : ℕ}

/-- A summand in degree zero with colours of its circles, constant along its arcs for the colours
`e` of the ends, at which every edge has value zero. -/
structure ColourCycle (K : CochainComplex (Mat_ (UndottedCob ℤ n)) ℤ) (e : Fin n → Bool) where
  /-- The summand. -/
  index : (K.X 0).ι
  /-- The colours of its circles. -/
  colour : ((K.X 0).X index).smoothing.Circle → Bool
  /-- The two ends of an arc have one colour. -/
  arc : ∀ j, e (((K.X 0).X index).smoothing.arc j) = e j
  /-- The edges out of it have value zero. -/
  edge_out : ∀ a w, undottedColour colour w e (K.d 0 1 index a) = 0
  /-- The edges into it have value zero. -/
  edge_in : ∀ b w, undottedColour w colour e (K.d (-1) 0 b index) = 0

/-- The coloured summands in degree zero. -/
abbrev ColouredIndex (K : CochainComplex (Mat_ (UndottedCob ℤ n)) ℤ) : Type :=
  Σ i : (K.X 0).ι, ((K.X 0).X i).smoothing.Circle → Bool

variable {K L : CochainComplex (Mat_ (UndottedCob ℤ n)) ℤ} {e : Fin n → Bool}

/-- A colour cycle as a coloured summand. -/
def ColourCycle.colouredIndex (a : ColourCycle K e) : ColouredIndex K :=
  ⟨a.index, a.colour⟩

/-- The value of a chain map between two coloured summands. -/
def colouredEntry (e : Fin n → Bool) (p : ColouredIndex K) (q : ColouredIndex L) :
    (K ⟶ L) →+ GaussianInt :=
  AddMonoidHom.mk' (fun f => undottedColour p.2 q.2 e (f.f 0 p.1 q.1)) fun f g =>
    (congrArg (undottedColour p.2 q.2 e) (Mat_.add_apply (f.f 0) (g.f 0) p.1 q.1)).trans
      (map_add _ _ _)

/-- The value of a chain map between two colour cycles. -/
def colourPairing (a : ColourCycle K e) (b : ColourCycle L e) : (K ⟶ L) →+ GaussianInt :=
  colouredEntry e a.colouredIndex b.colouredIndex

/-- Homotopic maps have one value. -/
theorem colourPairing_eq_of_homotopy (a : ColourCycle K e) (b : ColourCycle L e) {f g : K ⟶ L}
    (h : Homotopy f g) : colourPairing a b f = colourPairing a b g := by
  refine undottedColour_eq_of_homotopy h a.edge_out fun r hr => ?_
  obtain rfl : r = -1 := by omega
  exact b.edge_in

/-- The identity has value one at a colour cycle. -/
theorem colourPairing_id (a : ColourCycle K e) : colourPairing a a (𝟙 K) = 1 := by
  show undottedColour a.colour a.colour e ((𝟙 (K.X 0) : K.X 0 ⟶ K.X 0) a.index a.index) = 1
  rw [Mat_.id_apply_self]
  show colourHom a.colour a.colour e (localClass _ (Cobordism.id _)) = 1
  rw [colourHom_localClass]
  refine Multiset.prod_eq_one fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
  have weight : ∀ b, colourWeight b 0 = 1 := by simp [colourWeight]
  rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hp
  · rw [componentColourValue_of_mem _ (Finset.mem_insert_self _ _), if_pos]
    · exact weight _
    · simp [Cobordism.cylinder]
  · rw [componentColourValue_of_mem _ (Finset.mem_insert_self _ _), if_pos]
    · exact weight _
    · simp [Cobordism.curtain, a.arc z]

end Canon.BarNatan

end
