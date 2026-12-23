/-
Loop removal, the normalised trace and added strings in a planar algebra.
-/
import Canon.Lemmas.PlanarAlgebra.ClosureCyclic
import Canon.Lemmas.PlanarAlgebra.PresentationBasics
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Loop removal, the normalised trace and added strings

In a planar algebra a closed network inside a tangle may be replaced by its partition function
(`PlanarAlgebraB.Presentation.IsPlanar.toFun_ofWord_network`); in particular a closed loop is
removed at the price of a loop parameter (`…IsPlanar.toFun_ofWord_loop`).  The value of the
closure of a combination of tangles is linear and does not depend on the order of the factors
of a product.  In a spherical planar algebra the normalised trace is linear, takes the value one
on the units, is compatible with the inclusions, and does not change when straight strings are
added on the left of a tangle (`…IsSpherical.trace_toFun_map_shift`); the strings on the left of
a closure may be closed around the left instead
(`…IsSpherical.partitionFunction_closure_nestCaps`).
-/

universe u v w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-- Changing the shading of the far left region changes the shading of every region. -/
theorem shade_not (s : Bool) (k : ℕ) : shade (!s) k = !shade s k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun c => !c) ih

/-- Closing all strings of a list of slices gives a valid list. -/
theorem valid_nestCaps_append_nestCups {s : Bool} {k : ℕ} {w : List (Slice L)}
    (h : Valid s k w k) : Valid s 0 (nestCaps k ++ (w ++ nestCups k)) 0 :=
  (TangleB.closure_ofWord k w h).1

/-- The closure of the class of a list of slices, in terms of nested caps and cups. -/
theorem TangleB.closure_ofWord_eq {s : Bool} {k : ℕ} (w : List (Slice L)) (h : Valid s k w k) :
    TangleB.closure k (TangleB.ofWord w h) =
      TangleB.ofWord (nestCaps k ++ (w ++ nestCups k)) (valid_nestCaps_append_nestCups h) :=
  (TangleB.closure_ofWord k w h).2

namespace Presentation

section CommRing

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The presenting maps take a combination of tangles with one more string on the right to the
image of the combination under the inclusion. -/
theorem toFun_mapDomain_addStrand (Φ : Presentation K L P incl) (k : ℕ)
    (x : MonoidAlgebra K (TangleB L false k k)) :
    Φ.toFun (k + 1) (MonoidAlgebra.mapDomain TangleB.addStrand x) = incl k (Φ.toFun k x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
  | single T c =>
    have e : ∀ (j : ℕ) (S : TangleB L false j j),
        MonoidAlgebra.single S c = c • MonoidAlgebra.of K (TangleB L false j j) S := by
      intro j S
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.mapDomain_single, e, e, map_smul, map_smul, map_smul, Φ.map_addStrand]

/-- The partition function of the closures of two combinations of tangles with the same image
is the same. -/
theorem partitionFunction_closure_congr (Φ : Presentation K L P incl) (k : ℕ)
    {y y' : MonoidAlgebra K (TangleB L false k k)} (h : Φ.toFun k y = Φ.toFun k y') :
    Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closure k) y) =
      Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closure k) y') := by
  refine Φ.partitionFunction_false_congr ?_
  have h2 : Φ.toFun k (y - y') = 0 := by rw [map_sub, h, sub_self]
  have h3 := Φ.toFun_mapDomain_closure_eq_zero k _ h2
  have h4 : MonoidAlgebra.mapDomain (TangleB.closure k) y =
      MonoidAlgebra.mapDomain (TangleB.closure k) (y - y') +
        MonoidAlgebra.mapDomain (TangleB.closure k) y' := by
    rw [← MonoidAlgebra.mapDomain_add, sub_add_cancel]
  rw [h4, map_add, h3, zero_add]

end CommRing

section Planar

variable {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- In a planar algebra every combination of closed networks with unshaded outer region presents
a scalar. -/
theorem IsPlanar.exists_algebraMap_eq_false {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (x : MonoidAlgebra K (TangleB L false 0 0)) : ∃ c : K, algebraMap K (P 0) c = Φ.toFun 0 x := by
  have : Nontrivial (P 0) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [hΦ.1]; exact Nat.one_pos)
  have h1 : (⊥ : Subalgebra K (P 0)) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hΦ.1
  have h2 : Φ.toFun 0 x ∈ (⊥ : Subalgebra K (P 0)) := by rw [h1]; exact Algebra.mem_top
  exact Algebra.mem_bot.mp h2

/-- A string on the left of every slice of a list passes the list without changing position. -/
theorem straight.passWord_of_lt_pos {w : List (Slice L)} {p : ℕ} (h : ∀ g ∈ w, p < g.pos) :
    straight.passWord w p = some p := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    have hg : straight.pass g p = some p := if_pos (h g List.mem_cons_self)
    show (straight.pass g p).bind (straight.passWord w) = some p
    rw [hg]
    exact ih fun g' hg' => h g' (List.mem_cons_of_mem g hg')

/-- The image of a combination of closed networks, put on the right of a straight string, lies
in the part of the level of one string where the string is straight. -/
theorem toFun_addStrandLeft_mem_straight (Φ : Presentation K L P incl)
    (x : MonoidAlgebra K (TangleB L true 0 0)) :
    Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) ∈ Φ.straight 1 1 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [MonoidAlgebra.mapDomain_zero, map_zero]
    exact Subalgebra.zero_mem _
  | add f g hf hg =>
    rw [MonoidAlgebra.mapDomain_add, map_add]
    exact Subalgebra.add_mem _ hf hg
  | single T c =>
    have e : ∀ S : TangleB L false 1 1,
        MonoidAlgebra.single S c = c • MonoidAlgebra.of K (TangleB L false 1 1) S := by
      intro S
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.mapDomain_single, e, map_smul]
    refine Subalgebra.smul_mem _ ?_ c
    obtain ⟨w, hw⟩ := T
    refine Algebra.subset_adjoin ⟨w.map (Slice.shift 1), hw.shift_left 1, fun p hp => ?_, rfl⟩
    refine straight.passWord_of_lt_pos fun g hg => ?_
    obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
    rw [Slice.pos_shift]
    omega

/-- In a planar algebra every combination of closed networks with shaded outer region, put on
the right of a straight string, presents a scalar. -/
theorem IsPlanar.exists_algebraMap_eq_true {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (x : MonoidAlgebra K (TangleB L true 0 0)) :
    ∃ c : K, algebraMap K (P 1) c =
      Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) := by
  have h := toFun_addStrandLeft_mem_straight Φ x
  rw [Subalgebra.eq_bot_of_finrank_one hΦ.2.1] at h
  exact Algebra.mem_bot.mp h

/-- In a planar algebra the scalars embed into the closed networks. -/
theorem IsPlanar.algebraMap_injective_zero {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    Function.Injective (algebraMap K (P 0)) := by
  have : Nontrivial (P 0) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [hΦ.1]; exact Nat.one_pos)
  exact (algebraMap K (P 0)).injective

/-- In a planar algebra the scalars embed into the level of one string. -/
theorem IsPlanar.algebraMap_injective_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    Function.Injective (algebraMap K (P 1)) := by
  have : Nontrivial (P 1) := nontrivial_of_ne _ _ hΦ.2.2.2
  exact (algebraMap K (P 1)).injective

/-- In a planar algebra the image of a combination of closed networks with unshaded outer region
is its partition function times the unit. -/
theorem IsPlanar.toFun_zero {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (x : MonoidAlgebra K (TangleB L false 0 0)) :
    Φ.toFun 0 x = algebraMap K (P 0) (Φ.partitionFunction false x) := by
  obtain ⟨c, hc⟩ := IsPlanar.exists_algebraMap_eq_false hΦ x
  rw [partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hΦ) x c hc.symm, hc]

/-- In a planar algebra the image of a combination of closed networks with shaded outer region,
put on the right of a straight string, is its partition function times the unit. -/
theorem IsPlanar.toFun_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (x : MonoidAlgebra K (TangleB L true 0 0)) :
    Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) =
      algebraMap K (P 1) (Φ.partitionFunction true x) := by
  obtain ⟨c, hc⟩ := IsPlanar.exists_algebraMap_eq_true hΦ x
  rw [partitionFunction_true_eq Φ (IsPlanar.algebraMap_injective_one hΦ) x c hc.symm, hc]

/-- The partition function of a planar algebra is additive. -/
theorem IsPlanar.partitionFunction_add {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (s : Bool)
    (x y : MonoidAlgebra K (TangleB L s 0 0)) :
    Φ.partitionFunction s (x + y) = Φ.partitionFunction s x + Φ.partitionFunction s y := by
  cases s
  · refine partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hΦ) _ _ ?_
    rw [map_add, map_add, IsPlanar.toFun_zero hΦ x, IsPlanar.toFun_zero hΦ y]
  · refine partitionFunction_true_eq Φ (IsPlanar.algebraMap_injective_one hΦ) _ _ ?_
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, IsPlanar.toFun_one hΦ x,
      IsPlanar.toFun_one hΦ y]

/-- The partition function of a planar algebra commutes with multiplication by scalars. -/
theorem IsPlanar.partitionFunction_smul {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (s : Bool)
    (c : K) (x : MonoidAlgebra K (TangleB L s 0 0)) :
    Φ.partitionFunction s (c • x) = c * Φ.partitionFunction s x := by
  cases s
  · refine partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hΦ) _ _ ?_
    rw [map_smul, map_mul, IsPlanar.toFun_zero hΦ x, Algebra.smul_def]
  · refine partitionFunction_true_eq Φ (IsPlanar.algebraMap_injective_one hΦ) _ _ ?_
    rw [MonoidAlgebra.mapDomain_smul, map_smul, map_mul, IsPlanar.toFun_one hΦ x,
      Algebra.smul_def]

/-- The value of the closure of a combination of tangles: the partition function of the
combination of closed networks obtained by closing all strings around the right. -/
noncomputable def closureValue (Φ : Presentation K L P incl) (n : ℕ)
    (z : MonoidAlgebra K (TangleB L false n n)) : K :=
  Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closure n) z)

/-- In a planar algebra the closure of a combination of tangles presents its value times the
unit. -/
theorem IsPlanar.toFun_mapDomain_closure {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (n : ℕ)
    (z : MonoidAlgebra K (TangleB L false n n)) :
    Φ.toFun 0 (MonoidAlgebra.mapDomain (TangleB.closure n) z) =
      algebraMap K (P 0) (Φ.closureValue n z) :=
  IsPlanar.toFun_zero hΦ _

/-- The value of the closure is zero when the closure presents zero. -/
theorem IsPlanar.closureValue_eq_zero {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (n : ℕ)
    (z : MonoidAlgebra K (TangleB L false n n))
    (h : Φ.toFun 0 (MonoidAlgebra.mapDomain (TangleB.closure n) z) = 0) :
    Φ.closureValue n z = 0 :=
  partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hΦ) _ 0
    (h.trans (map_zero _).symm)

/-- The value of the closure is additive. -/
theorem IsPlanar.closureValue_add {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (n : ℕ)
    (x y : MonoidAlgebra K (TangleB L false n n)) :
    Φ.closureValue n (x + y) = Φ.closureValue n x + Φ.closureValue n y := by
  unfold closureValue
  rw [MonoidAlgebra.mapDomain_add, IsPlanar.partitionFunction_add hΦ]

/-- The value of the closure commutes with multiplication by scalars. -/
theorem IsPlanar.closureValue_smul {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (n : ℕ)
    (c : K) (x : MonoidAlgebra K (TangleB L false n n)) :
    Φ.closureValue n (c • x) = c * Φ.closureValue n x := by
  unfold closureValue
  rw [MonoidAlgebra.mapDomain_smul, IsPlanar.partitionFunction_smul hΦ]

/-- The value of the closure of a product does not depend on the order of the factors. -/
theorem closureValue_mul_comm (Φ : Presentation K L P incl) (n : ℕ)
    (x y : MonoidAlgebra K (TangleB L false n n)) :
    Φ.closureValue n (x * y) = Φ.closureValue n (y * x) := by
  unfold closureValue
  rw [TangleB.mapDomain_closure_mul_comm]

/-- The normalised trace of the image of a combination of tangles is the value of its closure
divided by a power of the loop parameter. -/
theorem trace_toFun_eq_closureValue (Φ : Presentation K L P incl) (n : ℕ)
    (z : MonoidAlgebra K (TangleB L false n n)) :
    Φ.trace n (Φ.toFun n z) = (Φ.loopParameter false)⁻¹ ^ n * Φ.closureValue n z :=
  Φ.trace_toFun n z

/-- In a spherical planar algebra the value of the closure around the right is the value of the
closure around the left. -/
theorem IsSpherical.closureValue_eq {Φ : Presentation K L P incl} (hs : Φ.IsSpherical)
    (hΦ : Φ.IsPlanar) (n : ℕ) (z : MonoidAlgebra K (TangleB L false n n)) :
    Φ.closureValue n z = Φ.partitionFunction (shade false n)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft n) z) := by
  unfold closureValue
  induction z using MonoidAlgebra.induction_linear with
  | zero =>
    have h0 := fun s => IsPlanar.partitionFunction_smul hΦ s (0 : K)
      (0 : MonoidAlgebra K (TangleB L s 0 0))
    rw [MonoidAlgebra.mapDomain_zero, MonoidAlgebra.mapDomain_zero]
    have h1 := h0 false
    have h2 := h0 (shade false n)
    rw [smul_zero, zero_mul] at h1 h2
    rw [h1, h2]
  | add f g hf hg =>
    rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add,
      IsPlanar.partitionFunction_add hΦ, IsPlanar.partitionFunction_add hΦ, hf, hg]
  | single T c =>
    have e : ∀ (s : Bool) (S : TangleB L s 0 0),
        MonoidAlgebra.single S c = c • MonoidAlgebra.of K (TangleB L s 0 0) S := by
      intro s S
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, e, e,
      IsPlanar.partitionFunction_smul hΦ, IsPlanar.partitionFunction_smul hΦ,
      hs.partitionFunction_closure_eq_closureLeft n false T]

/-! ### Closed networks inside a tangle -/

/-- In a planar algebra a closed network with unshaded outer region may be taken out of any
tangle that surrounds it as a scalar, its partition function. -/
theorem IsPlanar.toFun_act_network {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) {k : ℕ}
    (A : AnnularTangle L 0 k) (x : MonoidAlgebra K (TangleB L false 0 0)) :
    Φ.toFun k (MonoidAlgebra.mapDomain A.act x) =
      Φ.partitionFunction false x • Φ.toFun k (MonoidAlgebra.of K _ (A.act 1)) := by
  have h : Φ.toFun 0 x = Φ.toFun 0 (Φ.partitionFunction false x • 1) := by
    rw [map_smul, map_one, IsPlanar.toFun_zero hΦ x, Algebra.algebraMap_eq_smul_one]
  rw [Φ.toFun_mapDomain_act_congr A h, MonoidAlgebra.mapDomain_smul, map_smul,
    MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single]
  rfl

/-- In a planar algebra a closed network with shaded outer region, on the right of a string, may
be taken out of any tangle that surrounds the two as a scalar, its partition function. -/
theorem IsPlanar.toFun_act_network_shaded {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) {k : ℕ}
    (A : AnnularTangle L 1 k) (x : MonoidAlgebra K (TangleB L true 0 0)) :
    Φ.toFun k (MonoidAlgebra.mapDomain A.act (MonoidAlgebra.mapDomain TangleB.addStrandLeft x)) =
      Φ.partitionFunction true x • Φ.toFun k (MonoidAlgebra.of K _ (A.act 1)) := by
  have h : Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) =
      Φ.toFun 1 (Φ.partitionFunction true x • 1) := by
    rw [map_smul, map_one, IsPlanar.toFun_one hΦ x, Algebra.algebraMap_eq_smul_one]
  rw [Φ.toFun_mapDomain_act_congr A h, MonoidAlgebra.mapDomain_smul, map_smul,
    MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single]
  rfl

/-- **Removal of a closed network.**  In a planar algebra a closed network `n` that lies between
two lists of slices, with `i` strings on its left, may be removed at the price of its partition
function, for the shading `s` of the region that holds it. -/
theorem IsPlanar.toFun_ofWord_network {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    {k c i : ℕ} {s : Bool} (hs : shade false i = s) {u v n : List (Slice L)}
    (hu : Valid false k u c) (hv : Valid false c v k) (hi : i ≤ c) (hn : Valid s 0 n 0)
    (h : Valid false k (u ++ n.map (Slice.shift i) ++ v) k) :
    Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord (u ++ n.map (Slice.shift i) ++ v) h)) =
      Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.ofWord n hn)) •
        Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord (u ++ v) (hu.append hv))) := by
  cases s with
  | false =>
    have hA : Valid (L := Holed L) false k
        (u.map Slice.unholed ++ (i, Sum.inr ⟨0, none⟩) :: v.map Slice.unholed) k ∧
        holes (u.map Slice.unholed ++ (i, Sum.inr ⟨0, none⟩) :: v.map Slice.unholed) = [0] := by
      constructor
      · exact hu.map_unholed.append ⟨⟨show i + 0 ≤ c from hi, hs⟩, hv.map_unholed⟩
      · rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
        rfl
    have hfill : ∀ z : List (Slice L), fill z (u.map Slice.unholed ++
        (i, Sum.inr ⟨0, none⟩) :: v.map Slice.unholed) = u ++ z.map (Slice.shift i) ++ v := by
      intro z
      rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed, List.append_assoc]
      rfl
    have e := IsPlanar.toFun_act_network hΦ (AnnularTangle.ofWord _ hA)
      (MonoidAlgebra.of K _ (TangleB.ofWord n hn))
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single] at e
    have e1 : (AnnularTangle.ofWord _ hA).act (TangleB.ofWord n hn) =
        TangleB.ofWord (u ++ n.map (Slice.shift i) ++ v) h :=
      (AnnularTangle.act_ofWord _ hA n hn).trans (TangleB.ofWord_congr (hfill n) _ _)
    have e2 : (AnnularTangle.ofWord _ hA).act 1 = TangleB.ofWord (u ++ v) (hu.append hv) :=
      (AnnularTangle.act_ofWord _ hA [] rfl).trans
        (TangleB.ofWord_congr (by rw [hfill, List.map_nil, List.append_nil]) _ _)
    rw [e1, e2] at e
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply]
    exact e
  | true =>
    obtain _ | j := i
    · exact absurd hs (by decide)
    have hj : shade false j = false := by
      have h' : (!shade false j) = true := hs
      simpa using h'
    have hA : Valid (L := Holed L) false k
        (u.map Slice.unholed ++ (j, Sum.inr ⟨1, none⟩) :: v.map Slice.unholed) k ∧
        holes (u.map Slice.unholed ++ (j, Sum.inr ⟨1, none⟩) :: v.map Slice.unholed) = [1] := by
      constructor
      · refine hu.map_unholed.append ⟨⟨show j + 1 ≤ c from hi, hj⟩, ?_⟩
        show Valid false (c - 1 + 1) (v.map Slice.unholed) k
        rw [show c - 1 + 1 = c by omega]
        exact hv.map_unholed
      · rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
        rfl
    have hfill : ∀ z : List (Slice L), fill z (u.map Slice.unholed ++
        (j, Sum.inr ⟨1, none⟩) :: v.map Slice.unholed) = u ++ z.map (Slice.shift j) ++ v := by
      intro z
      rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed, List.append_assoc]
      rfl
    have e := IsPlanar.toFun_act_network_shaded hΦ (AnnularTangle.ofWord _ hA)
      (MonoidAlgebra.of K _ (TangleB.ofWord n hn))
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
      at e
    have e0 : TangleB.addStrandLeft (TangleB.ofWord n hn) =
        TangleB.ofWord (n.map (Slice.shift 1)) (hn.shift_left 1) := rfl
    have e1 : (AnnularTangle.ofWord _ hA).act (TangleB.addStrandLeft (TangleB.ofWord n hn)) =
        TangleB.ofWord (u ++ n.map (Slice.shift (j + 1)) ++ v) h := by
      rw [e0]
      exact (AnnularTangle.act_ofWord _ hA _ _).trans
        (TangleB.ofWord_congr (by rw [hfill, map_shift_map_shift]) _ _)
    have e2 : (AnnularTangle.ofWord _ hA).act 1 = TangleB.ofWord (u ++ v) (hu.append hv) :=
      (AnnularTangle.act_ofWord _ hA [] rfl).trans
        (TangleB.ofWord_congr (by rw [hfill, List.map_nil, List.append_nil]) _ _)
    rw [e1, e2] at e
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply]
    exact e

/-! ### Closed loops -/

/-- The two loop parameters of a planar algebra are not zero. -/
theorem IsPlanar.loopParameter_ne_zero {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (s : Bool) : Φ.loopParameter s ≠ 0 := by
  intro h
  cases s
  · have h1 := IsPlanar.toFun_zero hΦ
      (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1)))
    have h' : Φ.partitionFunction false
        (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) = 0 := h
    rw [h', map_zero] at h1
    exact hΦ.2.2.1 h1
  · have h1 := IsPlanar.toFun_one hΦ
      (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L true 1 1)))
    have h' : Φ.partitionFunction true
        (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L true 1 1))) = 0 := h
    rw [h', map_zero, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single] at h1
    exact hΦ.2.2.2 h1

/-- The two loop parameters of a spherical presentation agree. -/
theorem IsSpherical.loopParameter_eq {Φ : Presentation K L P incl} (h : Φ.IsSpherical) :
    Φ.loopParameter false = Φ.loopParameter true :=
  h false 1

/-- In a spherical presentation the loop parameter of either shading is the loop parameter of
the unshaded outer region. -/
theorem IsSpherical.loopParameter_eq_false {Φ : Presentation K L P incl} (h : Φ.IsSpherical)
    (s : Bool) : Φ.loopParameter s = Φ.loopParameter false := by
  cases s
  · rfl
  · exact (IsSpherical.loopParameter_eq h).symm

/-- **Removal of a closed loop.**  In a planar algebra a closed loop that lies between two lists
of slices, with `i` strings on its left, may be removed at the price of the loop parameter of
the shading of the region that holds it. -/
theorem IsPlanar.toFun_ofWord_loop {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    {k c i : ℕ} {u v : List (Slice L)} (hu : Valid false k u c) (hv : Valid false c v k)
    (hi : i ≤ c) (h : Valid false k (u ++ [Slice.cap i, Slice.cup i] ++ v) k) :
    Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord (u ++ [Slice.cap i, Slice.cup i] ++ v) h)) =
      Φ.loopParameter (shade false i) •
        Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord (u ++ v) (hu.append hv))) :=
  IsPlanar.toFun_ofWord_network hΦ rfl hu hv hi (n := [Slice.cap 0, Slice.cup 0])
    ⟨Nat.le_refl 0, Nat.le_refl 2, rfl⟩ h

/-- Removal of a closed loop from a valid list of slices: the list without the loop is valid,
and the image of its class is the image of the class of the list, divided by a loop
parameter. -/
theorem IsPlanar.exists_toFun_ofWord_loop {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    {k i : ℕ} {u v : List (Slice L)}
    (h : Valid false k (u ++ [Slice.cap i, Slice.cup i] ++ v) k) :
    ∃ h' : Valid false k (u ++ v) k,
      Φ.toFun k (MonoidAlgebra.of K _
          (TangleB.ofWord (u ++ [Slice.cap i, Slice.cup i] ++ v) h)) =
        Φ.loopParameter (shade false i) •
          Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord (u ++ v) h')) := by
  obtain ⟨c', huv, hv⟩ := h.of_append
  obtain ⟨c, hu, hl⟩ := huv.of_append
  obtain ⟨hi, -, hc⟩ := hl
  have hcc : c = c' := by
    have : c - 0 + 2 - 2 + 0 = c' := hc
    omega
  subst hcc
  exact ⟨hu.append hv, IsPlanar.toFun_ofWord_loop hΦ hu hv hi h⟩

/-- In a spherical planar algebra nested closed loops at the far left of straight strings present
a power of the loop parameter. -/
theorem IsSpherical.toFun_nestCaps_nestCups {Φ : Presentation K L P incl} (hs : Φ.IsSpherical)
    (hΦ : Φ.IsPlanar) (p d : ℕ) :
    Φ.toFun p (MonoidAlgebra.of K _ (TangleB.ofWord (nestCaps d ++ nestCups d)
      ((valid_nestCaps false p d).append (valid_nestCups false p d)))) =
      Φ.loopParameter false ^ d • 1 := by
  induction d with
  | zero =>
    rw [pow_zero, one_smul]
    exact Φ.toFun_of_one p
  | succ d ih =>
    have e : (nestCaps (d + 1) ++ nestCups (d + 1) : List (Slice L)) =
        nestCaps d ++ [Slice.cap d, Slice.cup d] ++ nestCups d := by
      rw [nestCaps_succ, nestCups_succ]
      simp
    have hv := (valid_nestCaps (L := L) false p (d + 1)).append (valid_nestCups false p (d + 1))
    have h := IsPlanar.toFun_ofWord_loop hΦ (valid_nestCaps false p d) (valid_nestCups false p d)
      (show d ≤ p + (d + d) by omega) (e ▸ hv)
    rw [TangleB.ofWord_congr e hv (e ▸ hv), h, ih, IsSpherical.loopParameter_eq_false hs, smul_smul,
      pow_succ']

/-! ### The normalised trace -/

/-- The normalised trace of a planar algebra is additive. -/
theorem IsPlanar.trace_add {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) (x y : P k) :
    Φ.trace k (x + y) = Φ.trace k x + Φ.trace k y := by
  obtain ⟨a, rfl⟩ := Φ.surjective k x
  obtain ⟨b, rfl⟩ := Φ.surjective k y
  rw [← map_add, Presentation.trace_toFun, Presentation.trace_toFun, Presentation.trace_toFun,
    MonoidAlgebra.mapDomain_add, IsPlanar.partitionFunction_add hΦ, mul_add]

/-- The normalised trace of a planar algebra commutes with multiplication by scalars. -/
theorem IsPlanar.trace_smul {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) (c : K)
    (x : P k) : Φ.trace k (c • x) = c * Φ.trace k x := by
  obtain ⟨a, rfl⟩ := Φ.surjective k x
  rw [← map_smul, Presentation.trace_toFun, Presentation.trace_toFun,
    MonoidAlgebra.mapDomain_smul, IsPlanar.partitionFunction_smul hΦ, mul_left_comm]

/-- The normalised trace of a planar algebra as a linear map. -/
noncomputable def IsPlanar.traceLinear {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) :
    P k →ₗ[K] K where
  toFun := Φ.trace k
  map_add' := IsPlanar.trace_add hΦ k
  map_smul' c x := IsPlanar.trace_smul hΦ k c x

/-- The linear normalised trace takes the values of the normalised trace. -/
theorem IsPlanar.traceLinear_apply {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ)
    (x : P k) : IsPlanar.traceLinear hΦ k x = Φ.trace k x :=
  rfl

/-- In a planar algebra a closed loop may be removed from the right of a tangle at the price of
a loop parameter: the one of the shading of the region on the right of the tangle. -/
theorem IsPlanar.toFun_closeRight_addStrand {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (k : ℕ) (T : TangleB L false k k) :
    Φ.toFun k (MonoidAlgebra.of K _ T.addStrand.closeRight) =
      Φ.loopParameter (shade false k) • Φ.toFun k (MonoidAlgebra.of K _ T) := by
  have e : T.addStrand.closeRight =
      T * TangleB.closeRight (1 : TangleB L false (k + 1) (k + 1)) := by
    have := TangleB.closeRight_addStrand_mul T (1 : TangleB L false (k + 1) (k + 1))
    rwa [mul_one] at this
  have hl : Φ.toFun k (MonoidAlgebra.of K _
      (TangleB.closeRight (1 : TangleB L false (k + 1) (k + 1)))) =
      Φ.loopParameter (shade false k) • 1 := by
    have h := IsPlanar.toFun_ofWord_loop hΦ (u := []) (v := []) (k := k) (c := k) (i := k)
      rfl rfl le_rfl ⟨Nat.le_refl k, Nat.le_refl (k + 2), rfl⟩
    exact h.trans (congrArg _ (Φ.toFun_of_one k))
  rw [e, Φ.toFun_of_mul, hl, mul_smul_comm, mul_one]

/-- Closing the new string of a combination of tangles with one more string on the right
multiplies its image by a loop parameter. -/
theorem IsPlanar.toFun_mapDomain_closeRight_addStrand {Φ : Presentation K L P incl}
    (hΦ : Φ.IsPlanar) (k : ℕ) (y : MonoidAlgebra K (TangleB L false k k)) :
    Φ.toFun k (MonoidAlgebra.mapDomain (fun T => T.addStrand.closeRight) y) =
      Φ.loopParameter (shade false k) • Φ.toFun k y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero, map_zero, smul_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hf, hg, smul_add]
  | single T c =>
    have e : ∀ S : TangleB L false k k,
        MonoidAlgebra.single S c = c • MonoidAlgebra.of K (TangleB L false k k) S := by
      intro S
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.mapDomain_single, e, e, map_smul, map_smul,
      IsPlanar.toFun_closeRight_addStrand hΦ k T, smul_comm]

/-- The normalised trace of a spherical planar algebra is compatible with the inclusions. -/
theorem IsSpherical.trace_incl {Φ : Presentation K L P incl} (hs : Φ.IsSpherical)
    (hΦ : Φ.IsPlanar) (k : ℕ) (x : P k) : Φ.trace (k + 1) (incl k x) = Φ.trace k x := by
  obtain ⟨y, rfl⟩ := Φ.surjective k x
  have h0 := IsPlanar.loopParameter_ne_zero hΦ false
  have e1 : MonoidAlgebra.mapDomain (TangleB.closure (k + 1))
      (MonoidAlgebra.mapDomain TangleB.addStrand y) =
      MonoidAlgebra.mapDomain (TangleB.closure k)
        (MonoidAlgebra.mapDomain (fun T => T.addStrand.closeRight) y) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp only [MonoidAlgebra.mapDomain_zero]
    | add f g hf hg => simp only [MonoidAlgebra.mapDomain_add, hf, hg]
    | single T c =>
      simp only [MonoidAlgebra.mapDomain_single]
      rfl
  have e2 : Φ.toFun k (MonoidAlgebra.mapDomain (fun T => T.addStrand.closeRight) y) =
      Φ.toFun k (Φ.loopParameter false • y) := by
    rw [IsPlanar.toFun_mapDomain_closeRight_addStrand hΦ, map_smul,
      IsSpherical.loopParameter_eq_false hs]
  rw [← Φ.toFun_mapDomain_addStrand, Presentation.trace_toFun, Presentation.trace_toFun, e1,
    Φ.partitionFunction_closure_congr k e2, MonoidAlgebra.mapDomain_smul,
    IsPlanar.partitionFunction_smul hΦ, pow_succ, mul_assoc, inv_mul_cancel_left₀ h0]

/-- The normalised trace of a spherical planar algebra takes the value one on every unit. -/
theorem IsSpherical.trace_one {Φ : Presentation K L P incl} (hs : Φ.IsSpherical)
    (hΦ : Φ.IsPlanar) (k : ℕ) : Φ.trace k 1 = 1 := by
  induction k with
  | zero =>
    have e : MonoidAlgebra.mapDomain (TangleB.closure 0)
        (1 : MonoidAlgebra K (TangleB L false 0 0)) = 1 := by
      rw [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single]
      rfl
    rw [← map_one (Φ.toFun 0), Presentation.trace_toFun, e, pow_zero, one_mul]
    exact Φ.partitionFunction_false_eq (IsPlanar.algebraMap_injective_zero hΦ) 1 1
      (by rw [map_one, map_one])
  | succ k ih => rw [← map_one (incl k), IsSpherical.trace_incl hs hΦ, ih]

/-! ### Strings on the left -/

/-- The partition function of the closure of the class of a list of slices depends only on the
list. -/
theorem partitionFunction_closure_ofWord_congr (Φ : Presentation K L P incl) {s s' : Bool}
    (hs : s = s') {n n' : ℕ} (hn : n = n') {w w' : List (Slice L)} (hw : w = w')
    (h : Valid s n w n) (h' : Valid s' n' w' n') :
    Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.closure n (TangleB.ofWord w h))) =
      Φ.partitionFunction s' (MonoidAlgebra.of K _ (TangleB.closure n' (TangleB.ofWord w' h'))) := by
  subst hs hn hw
  rfl

/-- In a spherical presentation the first `d` strings of a tangle may be closed around the left
instead of the right, the other strings staying closed around the right: on lists of slices,
the list is moved `d` strings to the right and put between nested caps and nested cups. -/
theorem IsSpherical.partitionFunction_closure_nestCaps {Φ : Presentation K L P incl}
    (hs : Φ.IsSpherical) (d p : ℕ) (s : Bool) (w : List (Slice L))
    (hw : Valid s (d + p) w (d + p))
    (hw' : Valid (shade s d) p (nestCaps d ++ (w.map (Slice.shift d) ++ nestCups d)) p) :
    Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.closure (d + p) (TangleB.ofWord w hw))) =
      Φ.partitionFunction (shade s d) (MonoidAlgebra.of K _ (TangleB.closure p
        (TangleB.ofWord (nestCaps d ++ (w.map (Slice.shift d) ++ nestCups d)) hw'))) := by
  induction d generalizing s w with
  | zero =>
    refine Φ.partitionFunction_closure_ofWord_congr rfl (Nat.zero_add p) ?_ hw hw'
    simp [nestCaps, nestCups, map_shift_zero]
  | succ d ih =>
    have hw1 : Valid s (d + p + 1) w (d + p + 1) := hw.cast (by omega) (by omega)
    have hcl : Valid (!s) (d + p) (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0]))
        (d + p) :=
      ⟨Nat.zero_le _, (hw1.shift_left 1).append ⟨Nat.le_add_left 2 _, rfl⟩⟩
    have e0 : (TangleB.ofWord w hw1).closeLeft = TangleB.ofWord _ hcl := rfl
    have hsh : shade (!s) d = shade s (d + 1) := shade_not s d
    have hword : nestCaps d ++ ((Slice.cap 0 :: (w.map (Slice.shift 1) ++
        [Slice.cup 0])).map (Slice.shift d) ++ nestCups d) =
        nestCaps (d + 1) ++ (w.map (Slice.shift (d + 1)) ++ nestCups (d + 1)) := by
      simp only [nestCaps_succ, nestCups_succ, List.map_cons, List.map_append, List.map_nil,
        map_shift_map_shift, Slice.shift_cap, Slice.shift_cup, Nat.add_zero, List.append_assoc,
        List.cons_append, List.nil_append]
    have hw'' : Valid (shade (!s) d) p (nestCaps d ++ ((Slice.cap 0 ::
        (w.map (Slice.shift 1) ++ [Slice.cup 0])).map (Slice.shift d) ++ nestCups d)) p := by
      rw [hsh, hword]
      exact hw'
    have h1 := Φ.partitionFunction_closure_ofWord_congr (s := s) rfl
      (show d + 1 + p = d + p + 1 by omega) rfl hw hw1
    have h2 := IsSpherical.partitionFunction_closure_closeLeft hs (d + p) s (TangleB.ofWord w hw1)
    rw [e0] at h2
    have h3 := ih (!s) _ hcl hw''
    have h4 := Φ.partitionFunction_closure_ofWord_congr hsh rfl hword hw'' hw'
    exact h1.trans (h2.trans (h3.trans h4))

/-- In a spherical planar algebra the normalised trace of a tangle does not change when `d`
straight strings are added on its left, the region on the left of the tangle staying
unshaded. -/
theorem IsSpherical.trace_toFun_map_shift {Φ : Presentation K L P incl} (hs : Φ.IsSpherical)
    (hΦ : Φ.IsPlanar) {d p : ℕ} (hd : shade false d = false) {t : List (Slice L)}
    (ht : Valid false p t p) (ht' : Valid false (d + p) (t.map (Slice.shift d)) (d + p)) :
    Φ.trace (d + p) (Φ.toFun (d + p)
        (MonoidAlgebra.of K _ (TangleB.ofWord (t.map (Slice.shift d)) ht'))) =
      Φ.trace p (Φ.toFun p (MonoidAlgebra.of K _ (TangleB.ofWord t ht))) := by
  have hδ := IsPlanar.loopParameter_ne_zero hΦ false
  have hdd : shade false (d + d) = false := by
    have := shade_add_double false 0 d
    rwa [Nat.zero_add] at this
  have hC : Valid (L := L) false p (nestCaps d ++ nestCups d) p :=
    (valid_nestCaps false p d).append (valid_nestCups false p d)
  have hW : Valid false p (nestCaps d ++ (t.map (Slice.shift (d + d)) ++ nestCups d)) p :=
    (valid_nestCaps false p d).append
      ((valid_map_shift hdd (by omega) ht).append (valid_nestCups false p d))
  have hword : nestCaps d ++ ((t.map (Slice.shift d)).map (Slice.shift d) ++ nestCups d) =
      nestCaps d ++ (t.map (Slice.shift (d + d)) ++ nestCups d) := by
    rw [map_shift_map_shift]
  have h1 := IsSpherical.partitionFunction_closure_nestCaps hs d p false _ ht'
    (by rw [hd, hword]; exact hW)
  have h2 := Φ.partitionFunction_closure_ofWord_congr hd rfl hword (by rw [hd, hword]; exact hW) hW
  -- the nested caps pass the tangle
  have e₁ : nestCaps d ++ (t.map (Slice.shift (d + d)) ++ nestCups d) =
      [] ++ ((nestCaps d).map (Slice.shift 0) ++ t.map (Slice.shift (d + d))) ++ nestCups d := by
    rw [map_shift_zero, List.nil_append, List.append_assoc]
  have h₁ := IsotopicB.interchange (nestCaps d) (valid_nestCaps (L := L) false 0 d) t 0 (d + d) 0
    (by omega) rfl [] (nestCups d) (e₁ ▸ hW)
  have e₂ : [] ++ (t.map (Slice.shift 0) ++ (nestCaps d).map (Slice.shift 0)) ++ nestCups d =
      t ++ (nestCaps d ++ nestCups d) := by
    rw [map_shift_zero, map_shift_zero, List.nil_append, List.append_assoc]
  rw [e₂] at h₁
  have h3 : TangleB.ofWord _ hW = TangleB.ofWord t ht * TangleB.ofWord _ hC :=
    (TangleB.ofWord_congr e₁ hW (e₁ ▸ hW)).trans (h₁.ofWord_eq (e₁ ▸ hW) (ht.append hC))
  have h4 : Φ.toFun p (MonoidAlgebra.of K _ (TangleB.ofWord t ht * TangleB.ofWord _ hC)) =
      Φ.toFun p (Φ.loopParameter false ^ d • MonoidAlgebra.of K _ (TangleB.ofWord t ht)) := by
    rw [Φ.toFun_of_mul, IsSpherical.toFun_nestCaps_nestCups hs hΦ, mul_smul_comm, mul_one,
      map_smul]
  have h5 := Φ.partitionFunction_closure_congr p h4
  rw [MonoidAlgebra.mapDomain_smul, IsPlanar.partitionFunction_smul hΦ] at h5
  rw [Presentation.trace_toFun, Presentation.trace_toFun]
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single] at h1 h2 h5 ⊢
  have hpow : (Φ.loopParameter false)⁻¹ ^ (d + p) * Φ.loopParameter false ^ d =
      (Φ.loopParameter false)⁻¹ ^ p := by
    rw [pow_add, mul_right_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero d hδ), one_mul]
  rw [h1, h2, h3, h5, ← mul_assoc, hpow]

end Planar

end Presentation

end PlanarAlgebraB
