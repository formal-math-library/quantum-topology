import Canon.Other.Proofs.Lemmas.Knot.Tangle.Curls
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SelfWeight

/-!
# The self-writhes of a coloured word

The signs of the crossings of a colour with itself add up to a number that every move of framed
isotopy keeps and a curl changes by its sign. On a numbered diagram it is the framing number.
-/

namespace Canon

universe u

namespace SlicedTangle

variable {κ : Type u}

/-- A curl that keeps the left strand on top is positive. -/
theorem crossingIsPositive_self (a : TangleEnd κ) (o : Bool) : crossingIsPositive a a o = o := by
  simp [crossingIsPositive]

variable [DecidableEq κ]

/-- The weight counting the crossings of the colour `k`. -/
def colourWeight (k : κ) (j : κ) : Multiplicative ℤ :=
  if j = k then Multiplicative.ofAdd 1 else 1

/-- The sum of the signs of the crossings of the colour `k` with itself. -/
noncomputable def selfWrithe (k : κ) (w : List (Slice κ (NoCoupon κ))) : ℤ :=
  Multiplicative.toAdd (selfWeight (colourWeight k) w)

/-- Concatenation adds self-writhes. -/
@[simp]
theorem selfWrithe_append (k : κ) (w w' : List (Slice κ (NoCoupon κ))) :
    selfWrithe k (w ++ w') = selfWrithe k w + selfWrithe k w' := by
  simp [selfWrithe]

/-- Vertical strands do not change the self-writhe. -/
@[simp]
theorem selfWrithe_whisker (k : κ) (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    selfWrithe k (w.map (Slice.whisker · l r)) = selfWrithe k w := by
  simp [selfWrithe]

/-- A curl counts for the colour of its strand. -/
theorem selfWrithe_curlWord (k : κ) (a : TangleEnd κ) (o : Bool) :
    selfWrithe k (curlWord a o) = if a.1 = k then (if o then 1 else -1) else 0 := by
  simp only [selfWrithe, selfWeight, curlWord, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Slice.selfFactor, crossingIsPositive_self, if_true, one_mul, mul_one,
    colourWeight]
  split_ifs <;> simp

/-- Isotopic words have equal self-writhes. -/
theorem WordIsotopic.selfWrithe_eq (k : κ) {s t : List (TangleEnd κ)}
    {w w' : List (Slice κ (NoCoupon κ))} (e : WordIsotopic s t w w') :
    selfWrithe k w = selfWrithe k w' := by
  obtain ⟨h, h', e⟩ := e
  suffices ∀ d d' : SlicedTangle κ (NoCoupon κ) s t, Equivalent d d' →
      selfWrithe k d.slices = selfWrithe k d'.slices from this ⟨w, h⟩ ⟨w', h'⟩ e
  intro d d' e
  induction e with
  | rel x y hxy =>
    obtain ⟨b, a, v, v', l, r, m | m, hx, hy⟩ := hxy
    · simp only [hx, hy, selfWrithe_append, selfWrithe_whisker]
      rw [show selfWrithe k v = selfWrithe k v' from
        congrArg Multiplicative.toAdd (m.selfWeight_eq (colourWeight k))]
    · obtain ⟨_, _, box, _⟩ | ⟨_, _, box, _⟩ := m <;> exact box.elim
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- On a numbered diagram the self-writhe of a colour is the framing number of its component. -/
theorem IsNumberedDiagram.selfWrithe_eq {F : SpatialFramedLink}
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (h : d.IsNumberedDiagram) (k : Fin F.numComponents) :
    selfWrithe k d.slices = F.framingNumber k := by
  rw [selfWrithe, h.selfWeight_eq, Finset.prod_eq_single k (fun j _ hj => by
    simp [colourWeight, hj]) (fun hk => absurd (Finset.mem_univ k) hk)]
  simp [colourWeight, ← ofAdd_zsmul]

end SlicedTangle

end Canon
