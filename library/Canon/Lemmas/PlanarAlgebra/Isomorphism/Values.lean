/-
Boxes of two calculi with the same expression in labelled slices.
-/
import Canon.Lemmas.PlanarAlgebra.ClosureCyclic
import Canon.Lemmas.PlanarAlgebra.Isomorphism.Correspondence
import Canon.Lemmas.PlanarAlgebra.Relabel

/-!
# The correspondence of values

Two calculi of cups, caps and insertions in which the same labels stand for boxes have a
correspondence: it relates the values of every list of labelled slices.

## Main definitions and results

* `FurtherTheorems.PlanarIso.valuePairs`: the pairs of values.
* `FurtherTheorems.PlanarIso.isCorrespondence_valuePairs`: they are a correspondence.
* `FurtherTheorems.PlanarIso.IsCorrespondence.adj_tangleOp`,
  `FurtherTheorems.PlanarIso.adj_mem_valuePairs`: the reflections correspond when those of the labels
  do.
* `FurtherTheorems.PlanarIso.tangleOp_caps_append`: a list of slices without lower points as a tangle
  with as many upper as lower points.
-/

namespace FurtherTheorems.PlanarIso

open PlanarAlgebraB hiding shade
open PlanarEmbedding

universe u u'

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  {W' : Bool → Type*} [∀ s, AddCommGroup (W' s)] [∀ s, Module ℂ (W' s)] {L : ℕ → Type u}

section

variable (K : SliceCalculus W) {x : ∀ k, L k → W false} (hx : ∀ k l, x k l ∈ K.gr false (k + k))
  {s t : Bool}

/-- Labels changed in the slices are labels changed in their boxes. -/
theorem tangleOp_map_relabel {L' : ℕ → Type u'} (x : ∀ k, L' k → W false)
    (f : ∀ k, L k → L' k) (w : List (Slice L)) (y : W s) :
    K.tangleOp x (w.map (Slice.relabel f)) y = K.tangleOp (fun k l => x k (f k l)) w y := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, SliceCalculus.tangleOp_cons, ih]
    rcases g with ⟨i, (_ | _) | ⟨k, l⟩⟩ <;> rfl

include hx

/-- A list of slices without lower points is inserted by putting it on top. -/
theorem ins_tangleOp {p j m : ℕ} {w : List (Slice L)} (ht : t = shade s p)
    (hw : Valid t j w 0) {y : W s} (hy : y ∈ K.gr s m) (hp : p ≤ m) :
    K.ins p (K.tangleOp x w (K.unit t)) y = K.tangleOp x (w.map (Slice.shift p)) y :=
  (K.tangleOp_shift hx (R := m - p) hw ht (K.mem_of_eq hy (by omega))).symm

/-- A list of slices without lower points, with half of its points turned down. -/
theorem tangleOp_caps_append {n : ℕ} {w : List (Slice L)}
    (hw : Valid s (n + n) w 0) :
    K.tangleOp x ((nestCaps n).map (Slice.shift n) ++ w) (K.idn s n) =
      K.tangleOp x w (K.unit s) := by
  have hf := K.tangleOp_mem hx hw (K.unit_mem s)
  have h1 := ins_tangleOp K hx (p := 0) rfl hw (K.idn_mem (s := s) n) (Nat.zero_le _)
  rw [map_shift_zero] at h1
  have h2 : (nestCaps n : List (Slice L)).map (Slice.shift n) =
      (List.range n).map fun t => Slice.cap (n + t) := by
    simp [nestCaps, Slice.shift_cap, Function.comp_def]
  rw [SliceCalculus.tangleOp_append, ← h1, h2, K.tangleOp_caps]
  exact K.act_idn hf ⟨n, rfl⟩

/-- A labelled slice above nested cups is its label. -/
theorem tangleOp_box_cons {k : ℕ} (l : L k) :
    K.tangleOp x (Slice.box 0 l :: nestCups k) (K.unit false) = x k l := by
  have h := K.tangleOp_cups (x := x) (K.unit_mem false) le_rfl k
  simp only [Nat.zero_add] at h
  rw [shade_zero, K.ins_unit (K.idn_mem k)] at h
  rw [SliceCalculus.tangleOp_cons, nestCups, h]
  exact (K.actAt_zero k k _ _).trans (K.act_idn (hx k l) ⟨k, rfl⟩)

end

/-! ### The correspondence -/

/-- The pairs of values of one combination of lists of labelled slices without lower points, for
labels that stand for boxes of both calculi. -/
def valuePairs (K : SliceCalculus W) (K' : SliceCalculus W') (x : ∀ k, L k → W false)
    (x' : ∀ k, L k → W' false) (s : Bool) (m : ℕ) : Submodule ℂ (W s × W' s) :=
  Submodule.span ℂ {z | ∃ w : List (Slice L), Valid s m w 0 ∧
    (K.tangleOp x w (K.unit s), K'.tangleOp x' w (K'.unit s)) = z}

section

variable {K : SliceCalculus W} {K' : SliceCalculus W'} {x : ∀ k, L k → W false}
  {x' : ∀ k, L k → W' false} {s t : Bool} {m : ℕ}

/-- The values of a list of slices are a pair. -/
theorem mem_valuePairs {w : List (Slice L)} (hw : Valid s m w 0) :
    (K.tangleOp x w (K.unit s), K'.tangleOp x' w (K'.unit s)) ∈ valuePairs K K' x x' s m :=
  Submodule.subset_span ⟨w, hw, rfl⟩

/-- A linear map that carries the values of every list of slices into a space carries all pairs
into it. -/
theorem map_mem_of_mem_valuePairs {V : Type*} [AddCommGroup V] [Module ℂ V] {S : Submodule ℂ V}
    (f : W s × W' s →ₗ[ℂ] V)
    (hf : ∀ w : List (Slice L), Valid s m w 0 →
      f (K.tangleOp x w (K.unit s), K'.tangleOp x' w (K'.unit s)) ∈ S)
    {z : W s × W' s} (hz : z ∈ valuePairs K K' x x' s m) : f z ∈ S := by
  refine (Submodule.span_le (p := S.comap f)).2 ?_ hz
  rintro _ ⟨w, hw, rfl⟩
  exact hf w hw

/-- **The values of labelled slices in two calculi are a correspondence.** -/
theorem isCorrespondence_valuePairs (hx : ∀ k l, x k l ∈ K.gr false (k + k))
    (hx' : ∀ k l, x' k l ∈ K'.gr false (k + k)) :
    IsCorrespondence K K' (valuePairs K K' x x') := by
  have hmem : ∀ {s : Bool} {m : ℕ} {z : W s × W' s}, z ∈ valuePairs K K' x x' s m →
      z.1 ∈ K.gr s m ∧ z.2 ∈ K'.gr s m := fun hz =>
    ⟨map_mem_of_mem_valuePairs (LinearMap.fst ℂ _ _)
        (fun w hw => K.tangleOp_mem hx hw (K.unit_mem _)) hz,
      map_mem_of_mem_valuePairs (LinearMap.snd ℂ _ _)
        (fun w hw => K'.tangleOp_mem hx' hw (K'.unit_mem _)) hz⟩
  refine ⟨hmem, fun s => mem_valuePairs (w := []) rfl, fun {s p m z} hz hp => ?_,
    fun {s p m z} hz hp => ?_, fun {s t p m j z y} ht hz hy hp => ?_⟩
  · exact map_mem_of_mem_valuePairs ((K.cup p).prodMap (K'.cup p))
      (fun w hw => mem_valuePairs (w := Slice.cup p :: w) ⟨Nat.add_le_add_right hp 2, hw⟩) hz
  · exact map_mem_of_mem_valuePairs ((K.cap p).prodMap (K'.cap p))
      (fun w hw => mem_valuePairs (w := Slice.cap p :: w) ⟨hp, hw⟩) hz
  · refine map_mem_of_mem_valuePairs (((K.ins p).flip y.1).prodMap ((K'.ins p).flip y.2))
      (fun u hu => ?_) hz
    refine map_mem_of_mem_valuePairs ((K.ins p (K.tangleOp x u (K.unit t))).prodMap
      (K'.ins p (K'.tangleOp x' u (K'.unit t)))) (fun v hv => ?_) hy
    have hv1 := K.tangleOp_mem hx hv (K.unit_mem _)
    have hv2 := K'.tangleOp_mem hx' hv (K'.unit_mem _)
    have hu' := (show Valid (PlanarAlgebraB.shade s p) j u 0 by
      rw [tangleShade_eq, ← ht]; exact hu).shift (m - p)
    have := mem_valuePairs (K := K) (K' := K') (x := x) (x' := x')
      ((hu'.cast (a' := m + j) (by omega) (by omega)).append hv)
    rw [SliceCalculus.tangleOp_append, SliceCalculus.tangleOp_append,
      ← ins_tangleOp K hx ht hu hv1 hp, ← ins_tangleOp K' hx' ht hu hv2 hp] at this
    exact this

/-- The two boxes of a label are a pair. -/
theorem label_mem_valuePairs (hx : ∀ k l, x k l ∈ K.gr false (k + k))
    (hx' : ∀ k l, x' k l ∈ K'.gr false (k + k)) {k : ℕ} (l : L k) :
    (x k l, x' k l) ∈ valuePairs K K' x x' false (k + k) := by
  rw [← tangleOp_box_cons K hx l, ← tangleOp_box_cons K' hx' l]
  exact mem_valuePairs ⟨⟨by simp, rfl⟩, (valid_nestCups false 0 k).cast
    (show 0 + (k + k) = k + k - k + k by omega) rfl⟩

end

/-! ### Reflections -/

section

variable {K : StarCalculus W} {K' : StarCalculus W'} {x : ∀ k, L k → W false}
  {x' : ∀ k, L k → W' false} {s : Bool}

/-- The reflections of the values of a list of slices correspond when those of the labels and of
the boxes below do. -/
theorem IsCorrespondence.adj_tangleOp {R : ∀ s, ℕ → Submodule ℂ (W s × W' s)}
    (hR : IsCorrespondence K.toSliceCalculus K'.toSliceCalculus R)
    (hx : ∀ k l, (x k l, x' k l) ∈ R false (k + k))
    (hadj : ∀ k l, (K.adj (x k l), K'.adj (x' k l)) ∈ R false (k + k)) {a b : ℕ} (hb : Even b)
    {w : List (Slice L)} (hw : Valid s a w b) {z : W s × W' s} (hz : z ∈ R s b)
    (hz' : (K.adj z.1, K'.adj z.2) ∈ R s b) :
    (K.adj (K.tangleOp x w z.1), K'.adj (K'.tangleOp x' w z.2)) ∈ R s a := by
  induction w generalizing a with
  | nil => cases hw; exact hz'
  | cons g w ih =>
    have ha : Even a := (Nat.even_add.1 (even_of_valid hw)).2 hb
    obtain ⟨hg, hw⟩ := hw
    have h := ih hw
    have hm := hR.mem (hR.tangleOp hx hw hz)
    set y := K.tangleOp x w z.1
    set y' := K'.tangleOp x' w z.2
    rcases g with ⟨i, (_ | _) | ⟨k, l⟩⟩
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by have : i + 2 ≤ a := hg; omega⟩
      have hi : i ≤ a := Nat.le_of_add_le_add_right hg
      have := hR.cup (p := a - i) (m := a) h (Nat.sub_le _ _)
      rwa [← K.adj_cup (m := a) hm.1 hi, ← K'.adj_cup (m := a) hm.2 hi] at this
    · have hi : i ≤ a := hg
      have := hR.cap (p := a - i) (m := a) h (Nat.sub_le _ _)
      rwa [← K.adj_cap (m := a) hm.1 hi, ← K'.adj_cap (m := a) hm.2 hi] at this
    · obtain ⟨r, rfl⟩ : ∃ r, a = i + k + r := ⟨a - (i + k), by have : i + k ≤ a := hg.1; omega⟩
      have hs : false = shade s i := hg.2.symm.trans (tangleShade_eq s i)
      have e : i + k + r - k + k = i + k + r := by omega
      have h' : (K.adj y, K'.adj y') ∈ R s (i + k + r) := e ▸ h
      have hy : y ∈ K.gr s (i + k + r) := K.mem_of_eq hm.1 e
      have hy' : y' ∈ K'.gr s (i + k + r) := K'.mem_of_eq hm.2 e
      have hi : i ≤ i + k + r := by omega
      have hs' : false = shade s (i + k + r - i) := by
        rw [hs, ← shade_add_even s i (j := k + r + (k + r)) ⟨_, rfl⟩,
          show i + (k + r + (k + r)) = k + r + (i + k + r) by omega, shade_add_even _ _ ha,
          show i + k + r - i = k + r by omega]
      have hx' := hR.mem (hx k l)
      have h1 := hR.contract (c := r) (b := k) (hR.ins hs' (hadj k l) h' (Nat.sub_le _ _))
        (by omega)
      have h2 := K.ins_mem hs hx'.1 hy hi
      have h3 := K'.ins_mem hs hx'.2 hy' hi
      rw [← K.adj_ins hs hx'.1 hy hi, ← K'.adj_ins hs hx'.2 hy' hi,
        ← K.adj_contract (c := i + k) h2, ← K'.adj_contract (c := i + k) h3] at h1
      exact h1

/-- The correspondence of values respects reflections when those of the labels correspond. -/
theorem adj_mem_valuePairs (hx : ∀ k l, x k l ∈ K.gr false (k + k))
    (hx' : ∀ k l, x' k l ∈ K'.gr false (k + k))
    (hadj : ∀ k l, (K.adj (x k l), K'.adj (x' k l)) ∈
      valuePairs K.toSliceCalculus K'.toSliceCalculus x x' false (k + k)) {m : ℕ}
    {z : W s × W' s} (hz : z ∈ valuePairs K.toSliceCalculus K'.toSliceCalculus x x' s m) :
    (K.adj z.1, K'.adj z.2) ∈ valuePairs K.toSliceCalculus K'.toSliceCalculus x x' s m := by
  have hR := isCorrespondence_valuePairs hx hx'
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, hw, rfl⟩ := hz
    exact hR.adj_tangleOp (fun _ => label_mem_valuePairs hx hx') hadj ⟨0, rfl⟩ hw (hR.unit s)
      (by rw [K.adj_unit, K'.adj_unit]; exact hR.unit s)
  | zero => rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]; exact zero_mem _
  | add z z' _ _ h h' =>
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
    exact add_mem h h'
  | smul c z _ h =>
    rw [Prod.smul_fst, Prod.smul_snd, map_smulₛₗ, map_smulₛₗ]
    exact Submodule.smul_mem _ _ h

end

end FurtherTheorems.PlanarIso
