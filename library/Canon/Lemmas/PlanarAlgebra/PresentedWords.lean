/-
Classes of lists of slices in a planar algebra given by generators and relations.
-/
import Canon.Lemmas.PlanarAlgebra.Isotopy
import Canon.Lemmas.PlanarAlgebra.PresentedAct

/-!
# Classes of lists of slices in a presented planar algebra

`PlanarAlgebraB.Presented.ofWord K R k w` is the class of the list of slices `w` in the `k`-th
algebra of the planar algebra with relations `R`, and zero when `w` is not a `k`-tangle.  The
classes of lists of slices span the algebra (`PlanarAlgebraB.Presented.induction_ofWord`); the
class of a concatenation is the product, isotopic lists have the same class, the map to the next
level keeps the list, and a list of slices above a hole together with a list of slices below it
acts linearly, by putting lists between the two (`PlanarAlgebraB.Presented.exists_context`).
-/

universe u w

namespace PlanarAlgebraB

section

variable {L : ℕ → Type u} (K : Type w) [CommRing K]
  (R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j)))

/-- Every tangle is the class of a valid list of slices. -/
theorem TangleB.exists_ofWord {s : Bool} {a b : ℕ} (T : TangleB L s a b) :
    ∃ (w : List (Slice L)) (h : Valid s a w b), T = TangleB.ofWord w h := by
  obtain ⟨w, h⟩ := T
  exact ⟨w, h, rfl⟩

namespace Presented

/-- The class of a list of slices in the `k`-th algebra of a presented planar algebra; zero if
the list is not a `k`-tangle. -/
noncomputable def ofWord (k : ℕ) (w : List (Slice L)) : Presented K R k :=
  if h : Valid false k w k then mk K R k (MonoidAlgebra.of K _ (TangleB.ofWord w h)) else 0

variable {K R}

/-- The class of a valid list of slices in the presented algebra is the class of its tangle. -/
theorem ofWord_of_valid {k : ℕ} {w : List (Slice L)} (h : Valid false k w k) :
    ofWord K R k w = mk K R k (MonoidAlgebra.of K _ (TangleB.ofWord w h)) :=
  dif_pos h

/-- The class of the empty list of slices is `1`. -/
theorem ofWord_nil (k : ℕ) : ofWord K R k ([] : List (Slice L)) = 1 := by
  have h : Valid false k ([] : List (Slice L)) k := rfl
  rw [ofWord_of_valid h]
  exact map_one _

/-- The class of a concatenation of two valid lists of slices is the product of their classes. -/
theorem ofWord_append {k : ℕ} {w w' : List (Slice L)} (h : Valid false k w k)
    (h' : Valid false k w' k) : ofWord K R k (w ++ w') = ofWord K R k w * ofWord K R k w' := by
  rw [ofWord_of_valid h, ofWord_of_valid h', ofWord_of_valid (h.append h'), ← map_mul, ← map_mul]
  rfl

/-- Isotopic lists of slices have the same class. -/
theorem ofWord_eq_of_isotopic {k : ℕ} {w w' : List (Slice L)} (h : IsotopicB false k k w w') :
    ofWord K R k w = ofWord K R k w' := by
  by_cases hw : Valid false k w k
  · have hw' := (IsotopicB.valid_iff h).1 hw
    rw [ofWord_of_valid hw, ofWord_of_valid hw', h.ofWord_eq hw hw']
  · have hw' : ¬ Valid false k w' k := fun h' => hw ((IsotopicB.valid_iff h).2 h')
    rw [ofWord, ofWord, dif_neg hw, dif_neg hw']

/-- A property of the elements of a presented planar algebra holds for all of them if it holds
for the classes of lists of slices and is kept by sums and scalar multiples. -/
theorem induction_ofWord {k : ℕ} {C : Presented K R k → Prop} (z : Presented K R k)
    (zero : C 0) (add : ∀ y y', C y → C y' → C (y + y')) (smul : ∀ (c : K) y, C y → C (c • y))
    (word : ∀ w : List (Slice L), Valid false k w k → C (ofWord K R k w)) : C z := by
  obtain ⟨y, rfl⟩ := mk_surjective K R k z
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg
  | single T c =>
    obtain ⟨t, ht, rfl⟩ := TangleB.exists_ofWord T
    have e : MonoidAlgebra.single (TangleB.ofWord t ht) c =
        c • MonoidAlgebra.of K _ (TangleB.ofWord t ht) := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, ← ofWord_of_valid ht]
    exact smul c _ (word t ht)

/-- A list of slices above a hole and a list of slices below it act on the presented planar
algebra: the classes of lists of slices are put between the two. -/
theorem exists_context {n c : ℕ} {U V : List (Slice L)} (hU : Valid false n U c)
    (hV : Valid false c V n) :
    ∃ F : Presented K R c →ₗ[K] Presented K R n, ∀ t : List (Slice L), Valid false c t c →
      F (ofWord K R c t) = ofWord K R n (U ++ t ++ V) := by
  have hv : Valid (L := Holed L) false n
      (U.map Slice.unholed ++ (0, Sum.inr ⟨c, none⟩) :: V.map Slice.unholed) n ∧
      holes (U.map Slice.unholed ++ (0, Sum.inr ⟨c, none⟩) :: V.map Slice.unholed) = [c] := by
    constructor
    · refine hU.map_unholed.append ⟨⟨Nat.le_of_eq (Nat.zero_add c), rfl⟩, ?_⟩
      have e : c - c + c = c := by omega
      show Valid false (c - c + c) (V.map Slice.unholed) n
      rw [e]
      exact hV.map_unholed
    · rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
      rfl
  obtain ⟨F, hF⟩ := exists_act K R (AnnularTangle.ofWord _ hv)
  refine ⟨F, fun t ht => ?_⟩
  have hfill : fill t (U.map Slice.unholed ++ (0, Sum.inr ⟨c, none⟩) :: V.map Slice.unholed) =
      U ++ t ++ V := by
    rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed]
    show U ++ (t.map (Slice.shift 0) ++ V) = U ++ t ++ V
    rw [map_shift_zero, List.append_assoc]
  have hUV : Valid false n (U ++ t ++ V) n := (hU.append ht).append hV
  rw [ofWord_of_valid ht, hF, AnnularTangle.act_ofWord, ofWord_of_valid hUV]
  exact congrArg (fun T => mk K R n (MonoidAlgebra.of K _ T)) (TangleB.ofWord_congr hfill _ _)

/-- The map to the next level takes the class of a list of slices to the class of the same
list. -/
theorem incl_ofWord {k : ℕ} {w : List (Slice L)} (h : Valid false k w k) :
    incl K R k (ofWord K R k w) = ofWord K R (k + 1) w := by
  rw [ofWord_of_valid h, ofWord_of_valid (h.add_right 1), incl_mk_of_tangle]
  rfl

end Presented

end

end PlanarAlgebraB
