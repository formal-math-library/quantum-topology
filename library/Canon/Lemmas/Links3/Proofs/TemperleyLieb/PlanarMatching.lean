import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.DiagramBridge
import Canon.Skein.Spider.TemperleyLieb

/-!
# Planar matchings of the ends of a strip

Some proofs use planar matchings `Canon.PlanarMatching n m` of `n` bottom and `m` top points of a
strip.  They are the official Temperley–Lieb diagrams, and putting two of them side by side is the
official join of crossingless matchings of points of a circle.

## Main results

* `Published3.Links.exists_diagram_equiv_planarMatching`: planar matchings are Temperley–Lieb
  diagrams, and stacking them gives the same diagram and the same number of closed loops.
* `Published3.Links.rotate_toCircle_tensor`: juxtaposition is the join.
-/

open Function Sum Spider
open Canon (PlanarMatching)
open TemperleyLiebB (Diagram)

namespace Published3.Links

/-- **Temperley–Lieb diagrams.** The planar matchings of the proofs are the official diagrams: there
are bijections between them that keep the arcs, and stacking gives corresponding diagrams and as
many closed loops. -/
theorem exists_diagram_equiv_planarMatching :
    ∃ e : ∀ m n : ℕ, Diagram m n ≃ PlanarMatching m n,
      (∀ m n a, (e m n a).partner = a.1) ∧
        ∀ l m n (a : Diagram l m) (b : Diagram m n),
          e l n (a.comp b) = (e l m a).comp (e m n b) ∧
            (e l m a).loopCount (e m n b) = a.loops b :=
  ⟨fun _ _ => Diagram.toMatching, fun _ _ _ => rfl, fun _ _ _ a b =>
    ⟨Diagram.toMatching_comp a b, Diagram.loopCount_toMatching a b⟩⟩

variable {n m n' m' : ℕ}

/-- The ends of a strip on its boundary circle, which is read from the bottom left corner to the
right. -/
def circleEquiv (n m : ℕ) : Fin n ⊕ Fin m ≃ Fin (n + m) :=
  ((Equiv.refl _).sumCongr Fin.revPerm).trans finSumFinEquiv

/-- The place of an end on the boundary circle. -/
theorem val_circleEquiv (x : Fin n ⊕ Fin m) :
    (circleEquiv n m x : ℕ) = PlanarMatching.boundaryPosition x := by
  rcases x with i | j <;> simp [circleEquiv]
  omega

/-- A planar matching of the ends of a strip, as a crossingless matching of points of a circle. -/
def toCircle (D : PlanarMatching n m) : CrossinglessMatching (n + m) where
  partner := circleEquiv n m ∘ D.partner ∘ (circleEquiv n m).symm
  involutive x := by simp
  ne_self x h := D.partner_ne _ ((Equiv.eq_symm_apply _).2 h)
  noncrossing x y h := by
    obtain ⟨x, rfl⟩ := (circleEquiv n m).surjective x
    obtain ⟨y, rfl⟩ := (circleEquiv n m).surjective y
    exact D.noncrossing x y (by simpa [Fin.lt_def, val_circleEquiv] using h)

/-- The arcs of a planar matching on the circle. -/
theorem toCircle_partner (D : PlanarMatching n m) (x : Fin n ⊕ Fin m) :
    (toCircle D).partner (circleEquiv n m x) = circleEquiv n m (D.partner x) := by
  simp [toCircle]

/-- The arcs of a rotated matching. -/
theorem rotate_iterate_partner (M : CrossinglessMatching n) (k : ℕ) (x : Fin n) :
    (CrossinglessMatching.rotate^[k] M).partner ((finRotate n)^[k] x) =
      (finRotate n)^[k] (M.partner x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', ← ih]
    exact congrArg _ (congrArg _ ((finRotate n).symm_apply_apply _))

/-- The place of a point after several rotations. -/
theorem val_finRotate_iterate (k : ℕ) (x : Fin n) : ((finRotate n)^[k] x : ℕ) = (x + k) % n := by
  induction k with
  | zero => exact (Nat.mod_eq_of_lt x.2).symm
  | succ k ih =>
    obtain _ | n := n
    · exact x.elim0
    · rw [iterate_succ_apply', finRotate_apply, Fin.val_add, ih, Fin.val_one', ← add_assoc,
        Nat.add_mod_mod, Nat.mod_add_mod]

/-- The arcs of a matching whose number of points is written in another way. -/
theorem cast_partner (h : n = m) (M : CrossinglessMatching n) (x : Fin n) :
    (M.cast h).partner (Fin.cast h x) = Fin.cast h (M.partner x) := by
  subst h
  rfl

/-- **Juxtaposition.** Putting the planar matching `E` to the right of `D` is the official join of
crossingless matchings of a circle, when the boundary circles of `D` and of the result are read from
the top right corner of `D`, and that of `E` from its bottom left corner.  In particular it is the
join of the two circles as they stand if `D` has no top points. -/
theorem rotate_toCircle_tensor (D : PlanarMatching n m) (E : PlanarMatching n' m') :
    CrossinglessMatching.rotate^[m] (toCircle (D.tensor E)) =
      ((CrossinglessMatching.rotate^[m] (toCircle D)).join (toCircle E)).cast (by omega) := by
  have hN : n + m + (n' + m') = n + n' + (m + m') := by omega
  -- the places of the ends of the two matchings
  have hl : ∀ z : Fin n ⊕ Fin m, (finRotate _)^[m] (circleEquiv (n + n') (m + m')
      (PlanarMatching.tensorEquiv n m n' m' (inl z))) =
        Fin.cast hN (Fin.castAdd _ ((finRotate _)^[m] (circleEquiv n m z))) := fun z => by
    refine Fin.ext ?_
    rw [val_finRotate_iterate, val_circleEquiv, Fin.val_cast, Fin.val_castAdd,
      val_finRotate_iterate, val_circleEquiv]
    rcases z with i | j
    · have h : PlanarMatching.boundaryPosition (PlanarMatching.tensorEquiv n m n' m'
        (inl (inl i))) = i := by simp [PlanarMatching.tensorEquiv]
      rw [h, PlanarMatching.boundaryPosition_inl, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    · have h : PlanarMatching.boundaryPosition (PlanarMatching.tensorEquiv n m n' m'
        (inl (inr j))) = n + n' + (m + m' - 1 - j) := by simp [PlanarMatching.tensorEquiv]
      rw [h, PlanarMatching.boundaryPosition_inr,
        show n + n' + (m + m' - 1 - j) + m = n + n' + (m + m') + (m - 1 - j) by omega,
        show n + (m - 1 - j) + m = n + m + (m - 1 - j) by omega, Nat.add_mod_left,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hr : ∀ z : Fin n' ⊕ Fin m', (finRotate _)^[m] (circleEquiv (n + n') (m + m')
      (PlanarMatching.tensorEquiv n m n' m' (inr z))) =
        Fin.cast hN (Fin.natAdd _ (circleEquiv n' m' z)) := fun z => by
    refine Fin.ext ?_
    rw [val_finRotate_iterate, val_circleEquiv, Fin.val_cast, Fin.val_natAdd, val_circleEquiv]
    have h : PlanarMatching.boundaryPosition (PlanarMatching.tensorEquiv n m n' m' (inr z)) =
        n + PlanarMatching.boundaryPosition z := by
      rcases z with i | j <;> simp [PlanarMatching.tensorEquiv]
      omega
    have hz := (circleEquiv n' m' z).2
    rw [val_circleEquiv] at hz
    rw [h, Nat.mod_eq_of_lt (by omega)]
    omega
  refine CrossinglessMatching.ext (funext fun x => ?_)
  obtain ⟨x, rfl⟩ := ((finRotate (n + n' + (m + m'))).bijective.iterate m).2 x
  obtain ⟨x, rfl⟩ := (circleEquiv _ _).surjective x
  obtain ⟨x, rfl⟩ := (PlanarMatching.tensorEquiv n m n' m').surjective x
  have ht : (D.tensor E).partner (PlanarMatching.tensorEquiv n m n' m' x) =
      PlanarMatching.tensorEquiv n m n' m' (x.map D.partner E.partner) := by
    simp [PlanarMatching.tensor]
  rw [rotate_iterate_partner, toCircle_partner, ht]
  rcases x with z | z
  · rw [map_inl, hl, hl, cast_partner, ← toCircle_partner, ← rotate_iterate_partner]
    simp only [CrossinglessMatching.join, Fin.addCases_left]
  · rw [map_inr, hr, hr, cast_partner, ← toCircle_partner]
    simp only [CrossinglessMatching.join, Fin.addCases_right]

end Published3.Links
