/-
General facts about presentations of planar algebras: closures of tangles and the partition
function.
-/
import Canon.Lemmas.PlanarAlgebra.PresentationCongr
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom

/-!
# Presentations: closures and the partition function

Identities between tangles that relate the closures of strings on the two sides, the value of
the partition function of a presentation when the scalars embed, and the equality of the right
and left closures in a spherical presentation.

## Main statements

* `PlanarAlgebraB.TangleB.capLeft_addStrandLeft`: a tangle on the right of a straight string
  commutes with the loop that `capLeft` puts on the right of that string.
* `PlanarAlgebraB.Presentation.partitionFunction_false_eq`, `partitionFunction_true_eq`: the
  partition function is the scalar of the image of a network.
* `PlanarAlgebraB.Presentation.IsSpherical.partitionFunction_closure_eq_closureLeft`: in a
  spherical presentation the closures around the right and around the left have the same
  partition function.
-/

namespace PlanarAlgebraB

universe u v w

variable {L : ℕ → Type u}

/-! ### Identities between tangles -/

namespace TangleB

/-- `E (j + 1)` is a cup above a cap, both with `j` strings on their left. -/
theorem jonesE_succ {s : Bool} {k j : ℕ} (hk : j + 2 ≤ k)
    (h : Valid s k [Slice.cup j, Slice.cap j] k) :
    (jonesE k (j + 1) : TangleB L s k k) = ofWord [Slice.cup j, Slice.cap j] h := by
  unfold jonesE
  rw [dif_pos ⟨Nat.le_add_left 1 j, hk⟩]
  rfl

/-- Closing the first string of the first `E` around the left behind a new first string gives
the identity tangle: the closing string straightens. -/
theorem capLeft_jonesE {s : Bool} {k : ℕ} :
    (jonesE (k + 2) 1 : TangleB L s (k + 2) (k + 2)).capLeft = 1 := by
  have h₁ : Valid (L := L) s (k + 2) [Slice.cup 0, Slice.cap 0] (k + 2) :=
    valid_cup_cap s (by omega)
  have e₁ : (jonesE (k + 2) 1 : TangleB L s (k + 2) (k + 2)) = _ :=
    jonesE_succ (j := 0) (by omega) h₁
  rw [e₁]
  have v₀ : Valid (L := L) s (k + 2)
      [Slice.cap 1, Slice.cup 2, Slice.cap 2, Slice.cup 1] (k + 2) := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  have v₁ : Valid (L := L) s (k + 2) [Slice.cap 2, Slice.cup 1] (k + 2) := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  exact (ofWord_eq_of_step v₀ v₁
    ⟨[], [Slice.cap 2, Slice.cup 1], _, [], rfl, rfl,
      Or.inl ⟨⟨1, Or.inl rfl⟩, rfl⟩⟩).trans
    (ofWord_eq_of_step (w' := []) v₁ rfl
      ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨1, Or.inr rfl⟩, rfl⟩⟩)

/-- Closing the last string of the last `E` around the right gives the identity tangle. -/
theorem closeRight_jonesE {s : Bool} {j : ℕ} :
    (jonesE (j + 2) (j + 1) : TangleB L s (j + 2) (j + 2)).closeRight = 1 := by
  have h₁ : Valid (L := L) s (j + 2) [Slice.cup j, Slice.cap j] (j + 2) :=
    valid_cup_cap s (Nat.le_refl _)
  rw [jonesE_succ (Nat.le_refl _) h₁]
  have v₀ : Valid (L := L) s (j + 1)
      [Slice.cap (j + 1), Slice.cup j, Slice.cap j, Slice.cup (j + 1)] (j + 1) := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  have v₁ : Valid (L := L) s (j + 1) [Slice.cap j, Slice.cup (j + 1)] (j + 1) := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  exact (ofWord_eq_of_step v₀ v₁
    ⟨[], [Slice.cap j, Slice.cup (j + 1)], _, [], rfl, rfl,
      Or.inl ⟨⟨j, Or.inr rfl⟩, rfl⟩⟩).trans
    (ofWord_eq_of_step (w' := []) v₁ rfl
      ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨j, Or.inl rfl⟩, rfl⟩⟩)

/-- `capLeft` closes the first string around the left and then adds a string on the left. -/
theorem capLeft_eq_addStrandLeft_closeLeft {a b : ℕ} (T : TangleB L false (a + 1) (b + 1)) :
    T.capLeft = T.closeLeft.addStrandLeft := by
  obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
  refine ofWord_congr ?_ _ _
  show Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1]) =
    (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])).map (Slice.shift 1)
  rw [List.map_cons, List.map_append, List.map_map]
  congr 2
  exact List.map_congr_left fun g _ => (Slice.shift_shift 1 1 g).symm

/-- Adding a string on the left commutes with closing the last string around the right. -/
theorem addStrandLeft_closeRight {s : Bool} {a b : ℕ} (V : TangleB L s (a + 1) (b + 1)) :
    V.closeRight.addStrandLeft = V.addStrandLeft.closeRight := by
  obtain ⟨w, hw, rfl⟩ := V.exists_ofWord
  refine ofWord_congr ?_ _ _
  show (Slice.cap a :: (w ++ [Slice.cup b])).map (Slice.shift 1) =
    Slice.cap (a + 1) :: (w.map (Slice.shift 1) ++ [Slice.cup (b + 1)])
  simp [Slice.shift_cap, Slice.shift_cup, Nat.add_comm]

/-- A tangle on the right of a straight first string commutes with the closed loop that
`capLeft` puts on the right of that string. -/
theorem capLeft_addStrandLeft {s : Bool} {k : ℕ} (V : TangleB L s k k) :
    V.addStrandLeft.capLeft = (1 : TangleB L (!s) (k + 1) (k + 1)).capLeft * V.addStrandLeft := by
  obtain ⟨w, hw, rfl⟩ := V.exists_ofWord
  have e₃ : (w.map (Slice.shift 1)).map (Slice.shift 2) = w.map (Slice.shift 3) := by
    rw [List.map_map]
    exact List.map_congr_left fun g _ => Slice.shift_shift 2 1 g
  have h₁ : Valid (L := L) (!s) (k + 1)
      (Slice.cap 1 :: ((w.map (Slice.shift 1)).map (Slice.shift 2) ++ [Slice.cup 1])) (k + 1) :=
    ⟨Nat.le_add_left 1 k, (valid_shift_two (hw.shift_left 1)).append ⟨Nat.le_add_left 3 k, rfl⟩⟩
  have h₂ : Valid (L := L) (!s) (k + 1)
      ([Slice.cap 1, Slice.cup 1] ++ w.map (Slice.shift 1)) (k + 1) :=
    Valid.append (b := k + 1) ⟨Nat.le_add_left 1 k, Nat.le_add_left 3 k, rfl⟩ (hw.shift_left 1)
  refine Eq.symm (IsotopicB.ofWord_eq (w := [Slice.cap 1, Slice.cup 1] ++ w.map (Slice.shift 1))
    (w' := Slice.cap 1 :: ((w.map (Slice.shift 1)).map (Slice.shift 2) ++ [Slice.cup 1]))
    ?_ h₂ h₁)
  have e₁ : ([Slice.cap 1, Slice.cup 1] ++ w.map (Slice.shift 1) : List (Slice L)) =
      [Slice.cap 1] ++ ([Slice.cup 1] ++ w.map (Slice.shift 1)) ++ [] := by
    simp
  have e₂ : (Slice.cap 1 :: ((w.map (Slice.shift 1)).map (Slice.shift 2) ++ [Slice.cup 1]) :
      List (Slice L)) = [Slice.cap 1] ++ (w.map (Slice.shift 3) ++ [Slice.cup 1]) ++ [] := by
    rw [e₃]
    simp
  have hcup : Valid (L := L) false 3 [Slice.cup 1] 1 := ⟨Nat.le_refl 3, rfl⟩
  rw [e₁, e₂]
  exact IsotopicB.block_up_list [Slice.cup 1] hcup w [Slice.cap 1] [] (e₁ ▸ h₂)

/-- Closing the last string around the right and the first string around the left can be done
in either order. -/
theorem closeLeft_closeRight {s : Bool} {a b : ℕ} (T : TangleB L s (a + 2) (b + 2)) :
    T.closeRight.closeLeft = T.closeLeft.closeRight := by
  obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
  obtain ⟨hl, el⟩ : ∃ hv : Valid (!s) a (Slice.cap 0 ::
      ((Slice.cap (a + 1) :: (w ++ [Slice.cup (b + 1)])).map (Slice.shift 1) ++ [Slice.cup 0])) b,
      closeLeft (closeRight (ofWord w hw : TangleB L s (a + 2) (b + 2))) = ofWord _ hv :=
    ⟨_, rfl⟩
  obtain ⟨hr, er⟩ : ∃ hv : Valid (!s) a (Slice.cap a ::
      ((Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])) ++ [Slice.cup b])) b,
      closeRight (closeLeft (ofWord w hw : TangleB L s (a + 2) (b + 2))) = ofWord _ hv :=
    ⟨_, rfl⟩
  rw [el, er]
  have e1 : (Slice.cap 0 :: ((Slice.cap (a + 1) :: (w ++ [Slice.cup (b + 1)])).map
      (Slice.shift 1) ++ [Slice.cup 0]) : List (Slice L)) =
      [] ++ [Slice.cap 0, Slice.cap (0 + 2 + a)] ++
        (w.map (Slice.shift 1) ++ [Slice.cup (0 + 2 + b), Slice.cup 0]) := by
    have ea : (1 + (a + 1) : ℕ) = 0 + 2 + a := by omega
    have eb : (1 + (b + 1) : ℕ) = 0 + 2 + b := by omega
    simp [Slice.shift_cap, Slice.shift_cup, ea, eb]
  have e3 : (Slice.cap a :: ((Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])) ++
      [Slice.cup b]) : List (Slice L)) =
      ([Slice.cap (0 + 0 + a), Slice.cap 0] ++ w.map (Slice.shift 1)) ++
        [Slice.cup 0, Slice.cup (0 + 0 + b)] ++ [] := by simp
  refine IsotopicB.ofWord_eq ?_ hl hr
  rw [e1] at hl ⊢
  rw [e3] at hr ⊢
  have i1 := IsotopicB.of_exchange (l' := [Slice.cap (0 + 0 + a), Slice.cap 0])
    ⟨Slice.cap 0, Sum.inl true, a, rfl, rfl⟩ hl
  have i2 := IsotopicB.of_exchange (l' := [Slice.cup (0 + 2 + b), Slice.cup 0])
    ⟨Slice.cup 0, Sum.inl false, b, rfl, rfl⟩ hr
  have e2 : ([] ++ [Slice.cap (0 + 0 + a), Slice.cap 0] ++
      (w.map (Slice.shift 1) ++ [Slice.cup (0 + 2 + b), Slice.cup 0]) : List (Slice L)) =
      ([Slice.cap (0 + 0 + a), Slice.cap 0] ++ w.map (Slice.shift 1)) ++
        [Slice.cup (0 + 2 + b), Slice.cup 0] ++ [] := by simp
  rw [e2] at i1
  exact Relation.EqvGen.trans _ _ _ i1 (Relation.EqvGen.symm _ _ i2)

end TangleB

namespace AnnularTangle

/-- A closed network may be put between the cup and the cap of `E 1` on two strings; for the
left closure of a tangle on one string this gives that tangle, on the right of a straight
string, between two copies of `E 1`. -/
theorem exists_act_cup_cap :
    ∃ A : AnnularTangle L 0 2, A.act 1 = TangleB.jonesE 2 1 ∧
      ∀ V : TangleB L true 1 1, A.act V.closeLeft =
        TangleB.jonesE 2 1 * (V.addStrandLeft * TangleB.jonesE 2 1) := by
  have hv : Valid (L := Holed L) false 2
      [Slice.cup 0, (0, Sum.inr ⟨0, none⟩), Slice.cap 0] 2 ∧
      holes (L := L) [Slice.cup 0, (0, Sum.inr ⟨0, none⟩), Slice.cap 0] = [0] :=
    ⟨⟨Nat.le_refl 2, ⟨Nat.le_refl 0, rfl⟩, Nat.le_refl 0, rfl⟩, rfl⟩
  have hE : Valid (L := L) false 2 [Slice.cup 0, Slice.cap 0] 2 :=
    valid_cup_cap false (Nat.le_refl 2)
  have eE : (TangleB.jonesE 2 1 : TangleB L false 2 2) = TangleB.ofWord _ hE :=
    TangleB.jonesE_succ (j := 0) (Nat.le_refl 2) hE
  refine ⟨ofWord _ hv, ?_, fun V => ?_⟩
  · rw [eE]
    rfl
  · obtain ⟨w, hw, rfl⟩ := V.exists_ofWord
    rw [eE]
    refine congrArg (Quot.mk _) (Subtype.ext ?_)
    show fill (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0]))
      [Slice.cup 0, (0, Sum.inr ⟨0, none⟩), Slice.cap 0] =
      [Slice.cup 0, Slice.cap 0] ++ (w.map (Slice.shift 1) ++ [Slice.cup 0, Slice.cap 0])
    simp [fill, Slice.fill, Slice.cap, Slice.cup, Slice.shift]

end AnnularTangle

/-! ### The partition function -/

namespace Presentation

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- A closed network whose image is a scalar comes out of any tangle that surrounds it as that
scalar. -/
theorem toFun_act_of_toFun_eq_smul_one (Φ : Presentation K L P incl) {k : ℕ}
    (A : AnnularTangle L 0 k) (N : TangleB L false 0 0) (c : K)
    (h : Φ.toFun 0 (MonoidAlgebra.of K _ N) = c • 1) :
    Φ.toFun k (MonoidAlgebra.of K _ (A.act N)) =
      c • Φ.toFun k (MonoidAlgebra.of K _ (A.act 1)) := by
  have h' := Φ.toFun_mapDomain_act_congr A (x := MonoidAlgebra.of K _ N)
    (y := c • MonoidAlgebra.of K _ 1) (by rw [h, map_smul, Φ.toFun_of_one])
  rw [MonoidAlgebra.mapDomain_smul, map_smul] at h'
  simpa only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single] using h'

/-- When the scalars embed into the closed networks, the partition function of a combination of
networks with unshaded outer region whose image is the scalar `c` is `c`. -/
theorem partitionFunction_false_eq (Φ : Presentation K L P incl)
    (hinj : Function.Injective (algebraMap K (P 0))) (x : MonoidAlgebra K (TangleB L false 0 0))
    (c : K) (h : Φ.toFun 0 x = algebraMap K (P 0) c) : Φ.partitionFunction false x = c := by
  have hex : ∃! c : K, algebraMap K (P 0) c = Φ.toFun 0 x :=
    ⟨c, h.symm, fun d hd => hinj (hd.trans h)⟩
  rw [Presentation.partitionFunction, dif_pos hex]
  exact hinj (hex.exists.choose_spec.trans h)

/-- When the scalars embed into the level of one string, the partition function of a combination
of networks with shaded outer region whose image, on the right of a straight string, is the
scalar `c`, is `c`. -/
theorem partitionFunction_true_eq (Φ : Presentation K L P incl)
    (hinj : Function.Injective (algebraMap K (P 1))) (x : MonoidAlgebra K (TangleB L true 0 0))
    (c : K)
    (h : Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) = algebraMap K (P 1) c) :
    Φ.partitionFunction true x = c := by
  have hex : ∃! c : K, algebraMap K (P 1) c =
      Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) :=
    ⟨c, h.symm, fun d hd => hinj (hd.trans h)⟩
  rw [Presentation.partitionFunction, dif_pos hex]
  exact hinj (hex.exists.choose_spec.trans h)

/-- In a spherical presentation the closing string of the first string of a tangle may be moved
from the right of the tangle to its left, the other strings staying closed around the right. -/
theorem IsSpherical.partitionFunction_closure_closeLeft {Φ : Presentation K L P incl}
    (h : Φ.IsSpherical) (k : ℕ) (s : Bool) (T : TangleB L s (k + 1) (k + 1)) :
    Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.closure (k + 1) T)) =
      Φ.partitionFunction (!s) (MonoidAlgebra.of K _ (TangleB.closure k T.closeLeft)) := by
  induction k with
  | zero => exact h s T
  | succ k ih =>
    have e : TangleB.closure (k + 1) T.closeLeft = TangleB.closure k T.closeRight.closeLeft := by
      rw [TangleB.closeLeft_closeRight]
      rfl
    rw [e]
    exact ih T.closeRight

/-- In a spherical presentation the two closures of a tangle, all strings around the right and
all strings around the left, have the same partition function: the right and the left trace
agree. -/
theorem IsSpherical.partitionFunction_closure_eq_closureLeft {Φ : Presentation K L P incl}
    (h : Φ.IsSpherical) (k : ℕ) (s : Bool) (T : TangleB L s k k) :
    Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.closure k T)) =
      Φ.partitionFunction (shade s k) (MonoidAlgebra.of K _ (TangleB.closureLeft k T)) := by
  have congr : ∀ {s s' : Bool} (_ : s = s') {w w' : List (Slice L)} (_ : w = w')
      (hw : Valid s 0 w 0) (hw' : Valid s' 0 w' 0),
      Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.ofWord w hw)) =
        Φ.partitionFunction s' (MonoidAlgebra.of K _ (TangleB.ofWord w' hw')) := by
    intro s s' hs w w' hww hw hw'
    subst hs
    subst hww
    rfl
  have shade_not : ∀ (s : Bool) (k : ℕ), shade (!s) k = !shade s k := by
    intro s k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun c => !c) ih
  induction k generalizing s with
  | zero =>
    obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    obtain ⟨hv, e⟩ : ∃ hv : Valid s 0 ((List.range 0).map Slice.cap ++
        (w.map (Slice.shift 0) ++ (List.range 0).reverse.map Slice.cup)) 0,
        TangleB.closureLeft 0 (TangleB.ofWord w hw : TangleB L s 0 0) = TangleB.ofWord _ hv :=
      ⟨_, rfl⟩
    rw [e]
    refine congr rfl ?_ hw hv
    simp [map_shift_zero]
  | succ k ih =>
    rw [IsSpherical.partitionFunction_closure_closeLeft h k s T, ih (!s) T.closeLeft]
    obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    obtain ⟨hv, e⟩ : ∃ hv : Valid (shade (!s) k) 0 ((List.range k).map Slice.cap ++
        ((Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])).map (Slice.shift k) ++
          (List.range k).reverse.map Slice.cup)) 0,
        TangleB.closureLeft k
          (TangleB.closeLeft (TangleB.ofWord w hw : TangleB L s (k + 1) (k + 1))) =
          TangleB.ofWord _ hv := ⟨_, rfl⟩
    obtain ⟨hv', e'⟩ : ∃ hv : Valid (shade s (k + 1)) 0 ((List.range (k + 1)).map Slice.cap ++
        (w.map (Slice.shift (k + 1)) ++ (List.range (k + 1)).reverse.map Slice.cup)) 0,
        TangleB.closureLeft (k + 1) (TangleB.ofWord w hw : TangleB L s (k + 1) (k + 1)) =
          TangleB.ofWord _ hv := ⟨_, rfl⟩
    rw [e, e']
    refine congr (shade_not s k) ?_ hv hv'
    have e1 : ∀ g : Slice L, (g.shift 1).shift k = g.shift (k + 1) := fun g =>
      Slice.shift_shift k 1 g
    simp [List.range_succ, Slice.shift_cap, Slice.shift_cup, e1]

end Presentation

end PlanarAlgebraB
