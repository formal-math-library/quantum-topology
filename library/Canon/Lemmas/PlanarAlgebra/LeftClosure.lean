/-
Closing all the strings of a tangle around the left is surrounding by an annular tangle.
-/
import Canon.PlanarAlgebra.Trace
import Canon.Lemmas.PlanarAlgebra.TraceBasics
import Canon.Lemmas.PlanarAlgebra.PresentationCongr

/-!
# The closure around the left

The closure of a tangle around the left is a closed network whose outer region is shaded when
the tangle has an odd number of strings.  Beside a straight string, on its left when the outer
region is unshaded and on its right when it is shaded, it is the tangle surrounded by an annular
tangle (`PlanarAlgebraB.AnnularTangle.exists_act_eq_pad_closureLeft`).  Hence the partition
function of the closure around the left of a combination of tangles depends only on the image
of the combination under a presentation
(`PlanarAlgebraB.Presentation.partitionFunction_closureLeft_congr`).
-/

universe u v w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-- A list of slices of a closed network seen beside a straight string: unchanged when the
string is on the right, moved one string to the right when the string is on the left. -/
def padWord : Bool → List (Slice L) → List (Slice L)
  | false, w => w
  | true, w => w.map (Slice.shift 1)

/-- A closed network beside a straight string is a tangle on one string with unshaded far left
region: the string is on the right when the outer region of the network is unshaded, and on
the left when it is shaded. -/
theorem valid_padWord {s : Bool} {w : List (Slice L)} (h : Valid s 0 w 0) :
    Valid false 1 (padWord s w) 1 := by
  cases s
  · exact h.add_right 1
  · exact h.shift_left 1

/-- The closed network beside a straight string, on the left of the string when its outer
region is unshaded and on the right when it is shaded. -/
def TangleB.pad : (s : Bool) → TangleB L s 0 0 → TangleB L false 1 1
  | false, T => T.addStrand
  | true, T => T.addStrandLeft

/-- The closed network of a word `w` beside a straight string is the network of the word `padWord s
w`. -/
theorem TangleB.pad_ofWord (s : Bool) (w : List (Slice L)) (h : Valid s 0 w 0) :
    TangleB.pad s (TangleB.ofWord w h) = TangleB.ofWord (padWord s w) (valid_padWord h) := by
  cases s <;> rfl

/-- Filling the hole commutes with putting a straight string beside a list of slices. -/
theorem fill_padWord (t : List (Slice L)) (s : Bool) (w : List (Slice (Holed L))) :
    fill t (padWord s w) = padWord s (fill t w) := by
  cases s
  · rfl
  · exact fill_map_shift t 1 w

/-- The slices of the annular tangle that closes all the strings around the left: the hole on
the right of `k` nested caps and cups. -/
def closureLeftHole (k : ℕ) : List (Slice (Holed L)) :=
  ((List.range k).map Slice.cap).map Slice.unholed ++
    ((k, Sum.inr ⟨k, none⟩) :: ((List.range k).reverse.map Slice.cup).map Slice.unholed)

/-- The list `closureLeftHole k` has exactly one hole, of size `k`. -/
theorem holes_closureLeftHole (k : ℕ) : holes (closureLeftHole (L := L) k) = [k] := by
  unfold closureLeftHole
  rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
  rfl

/-- Filling the hole of `closureLeftHole k` with the slices `t` gives `k` caps, the slices of `t`
shifted by `k`, and `k` cups. -/
theorem fill_closureLeftHole (t : List (Slice L)) (k : ℕ) :
    fill t (closureLeftHole k) = (List.range k).map Slice.cap ++
      (t.map (Slice.shift k) ++ (List.range k).reverse.map Slice.cup) := by
  unfold closureLeftHole
  rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed]
  rfl

/-- If the region with `k` strings on its left is unshaded, the list `closureLeftHole k` is valid
from `0` end points to `0` end points. -/
theorem valid_closureLeftHole (k : ℕ) {s : Bool} (hs : shade s k = false) :
    Valid s 0 (closureLeftHole (L := L) k) 0 := by
  unfold closureLeftHole
  refine (valid_caps s 0 k).map_unholed.append ⟨⟨Nat.le_of_eq (Nat.zero_add _).symm, hs⟩, ?_⟩
  have e : 0 + (k + k) - k + k = 0 + (k + k) := by omega
  show Valid s (0 + (k + k) - k + k) _ 0
  rw [e]
  exact (valid_cups s 0 k).map_unholed

/-- The list `padWord (shade false k) (closureLeftHole k)` is valid from `1` end point to `1` end
point, with the far-left region unshaded. -/
theorem valid_padWord_closureLeftHole (k : ℕ) :
    Valid false 1 (padWord (shade false k) (closureLeftHole (L := L) k)) 1 := by
  have key : ∀ s : Bool, shade false k = s →
      Valid false 1 (padWord s (closureLeftHole (L := L) k)) 1 := by
    intro s hs
    refine valid_padWord (valid_closureLeftHole k ?_)
    cases s
    · exact hs
    · have h := shade_not false k
      rw [hs] at h
      exact h
  exact key _ rfl

/-- Padding a list of slices does not change the sizes of its holes. -/
theorem holes_padWord (s : Bool) (w : List (Slice (Holed L))) : holes (padWord s w) = holes w := by
  cases s
  · rfl
  · exact holes_map_shift 1 w

/-- Closing all the strings of a tangle around the left and putting the closed network beside a
straight string is surrounding the tangle by an annular tangle. -/
theorem AnnularTangle.exists_act_eq_pad_closureLeft (k : ℕ) :
    ∃ A : AnnularTangle L k 1, ∀ T : TangleB L false k k,
      A.act T = TangleB.pad (shade false k) (TangleB.closureLeft k T) := by
  refine ⟨AnnularTangle.ofWord (padWord (shade false k) (closureLeftHole k))
    ⟨valid_padWord_closureLeftHole k, (holes_padWord _ _).trans (holes_closureLeftHole k)⟩, ?_⟩
  intro T
  obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
  have e : TangleB.closureLeft k (TangleB.ofWord t ht) =
      TangleB.ofWord ((List.range k).map Slice.cap ++
        (t.map (Slice.shift k) ++ (List.range k).reverse.map Slice.cup))
        ((valid_caps _ 0 k).append (((Nat.zero_add (k + k)).symm ▸ ht.shift_left k).append
          (valid_cups _ 0 k))) := rfl
  rw [e, TangleB.pad_ofWord, AnnularTangle.act_ofWord]
  exact TangleB.ofWord_congr (by rw [fill_padWord, fill_closureLeftHole]) _ _

namespace Presentation

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The partition function of a combination of closed networks depends only on the image of the
combination beside a straight string. -/
theorem partitionFunction_congr_pad (Φ : Presentation K L P incl) (s : Bool)
    {x x' : MonoidAlgebra K (TangleB L s 0 0)}
    (h : Φ.toFun 1 (MonoidAlgebra.mapDomain (TangleB.pad s) x) =
      Φ.toFun 1 (MonoidAlgebra.mapDomain (TangleB.pad s) x')) :
    Φ.partitionFunction s x = Φ.partitionFunction s x' := by
  classical
  cases s
  · refine Φ.partitionFunction_false_congr (Φ.incl_injective 0 ?_)
    rw [← Φ.toFun_mapDomain_addStrand, ← Φ.toFun_mapDomain_addStrand]
    exact h
  · have key : ∀ a b : P 1, a = b →
        (if h : ∃! c : K, algebraMap K (P 1) c = a then h.exists.choose else 0) =
          if h : ∃! c : K, algebraMap K (P 1) c = b then h.exists.choose else 0 := by
      rintro a b rfl
      rfl
    exact key _ _ h

/-- The partition function of the closure around the left of a combination of tangles depends
only on the image of the combination. -/
theorem partitionFunction_closureLeft_congr (Φ : Presentation K L P incl) (k : ℕ)
    {y y' : MonoidAlgebra K (TangleB L false k k)} (h : Φ.toFun k y = Φ.toFun k y') :
    Φ.partitionFunction (shade false k) (MonoidAlgebra.mapDomain (TangleB.closureLeft k) y) =
      Φ.partitionFunction (shade false k)
        (MonoidAlgebra.mapDomain (TangleB.closureLeft k) y') := by
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_pad_closureLeft (L := L) k
  have e : ∀ z : MonoidAlgebra K (TangleB L false k k),
      MonoidAlgebra.mapDomain (TangleB.pad (shade false k))
        (MonoidAlgebra.mapDomain (TangleB.closureLeft k) z) =
      MonoidAlgebra.mapDomain A.act z := by
    intro z
    have e' : (A.act : TangleB L false k k → TangleB L false 1 1) =
        TangleB.pad (shade false k) ∘ TangleB.closureLeft k := funext hA
    rw [e']
    ext
    simp [Finsupp.mapDomain_comp]
  refine Φ.partitionFunction_congr_pad _ ?_
  rw [e, e]
  exact Φ.toFun_mapDomain_act_congr A h

end Presentation

end PlanarAlgebraB
