/-
Alternating sums over the faces of a Boolean cube, and families of curves parametrized by a cube
read backwards in one coordinate or restricted to a face.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Alternating sums over faces of a cube

The vertices of the cube are the functions `ι → Bool`.  For a finite set `s` of coordinates and a
vertex `ε`, the face through `ε` in the directions `s` consists of the vertices that agree with
`ε` outside `s`.  The alternating sum of a function over such a face is the iterated difference
in the directions of `s`.  The main result is the Leibniz lemma used for products of finite type
invariants: if the alternating sums of `f` over all `(p+1)`-dimensional faces and of `g` over all
`(q+1)`-dimensional faces vanish, then the alternating sums of `f * g` over all
`(p+q+1)`-dimensional faces vanish.

Exchanging one coordinate of the vertices (`Vassiliev.Cube.flip`) changes the sign of the
alternating sum over the whole cube (`Vassiliev.Cube.sum_flip`).  Its counterpart for a family of
curves `F u`, with `u ∈ ℝ ^ k`, is to read the family backwards in the `j`-th coordinate
(`Knot.negCoord`): smoothness is kept, the velocity in the direction of the reversed coordinate
changes sign, and the corner `u l = ± 1` named by a vertex becomes the corner named by the vertex
with its `j`-th coordinate exchanged.  This part is stated for plain families of curves in a
manifold, with no reference to singular links.

A face of the cube is parametrized by an injective map `e` of its coordinates into those of the
cube, the other coordinates being fixed: `Function.extend e ε η` is the vertex with the
coordinates `ε` along `e` and those of `η` elsewhere.  The alternating sum over a face is read
through this parametrization in `Vassiliev.Cube.faceSum_comp_extend`, and the same map on points
of `ℝ ^ k` is smooth (`Knot.contDiff_extend`) and sends corners to corners (`Knot.extend_corner`).
-/

/-- Extending an updated function along an injective map updates the extension. -/
theorem Function.Injective.extend_update {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {e : α → β} (he : Function.Injective e) (w : α → γ) (u₀ : β → γ) (l : α) (s : γ) :
    Function.extend e (Function.update w l s) u₀ =
      Function.update (Function.extend e w u₀) (e l) s := by
  funext j
  by_cases hj : ∃ a, e a = j
  · obtain ⟨a, rfl⟩ := hj
    rw [he.extend_apply]
    by_cases ha : a = l
    · subst ha
      simp
    · rw [Function.update_of_ne ha, Function.update_of_ne (fun h => ha (he h)), he.extend_apply]
  · rw [Function.extend_apply' _ _ _ hj, Function.update_of_ne (fun h => hj ⟨l, h.symm⟩),
      Function.extend_apply' _ _ _ hj]

namespace Vassiliev.Cube

variable {ι : Type*} [DecidableEq ι] {A : Type*} [AddCommGroup A]

/-- The vertex of the cube that agrees with `ε` outside `s` and, inside `s`, is `true` exactly on
`t`. -/
def vertex (s t : Finset ι) (ε : ι → Bool) : ι → Bool :=
  fun i => if i ∈ s then decide (i ∈ t) else ε i

/-- The alternating sum of `f` over the face through `ε` spanned by the coordinates in `s`: the
vertex of the face that is `true` exactly on `t ⊆ s` is counted with the sign `(-1)^(|s| - |t|)`,
the parity of its number of `false` coordinates in `s`. -/
def faceSum (f : (ι → Bool) → A) (s : Finset ι) (ε : ι → Bool) : A :=
  ∑ t ∈ s.powerset, (-1 : ℤ) ^ (s.card - t.card) • f (vertex s t ε)

/-- The function `f` with the coordinate `i` frozen at the value `b`. -/
def freeze (i : ι) (b : Bool) (f : (ι → Bool) → A) : (ι → Bool) → A :=
  fun ε => f (Function.update ε i b)

/-- The difference of `f` in the direction `i`: its value with the coordinate `i` set to `true`
minus its value with that coordinate set to `false`. -/
def diff (i : ι) (f : (ι → Bool) → A) : (ι → Bool) → A :=
  freeze i true f - freeze i false f

/-- The alternating sum over a face of dimension zero is the value at the vertex. -/
theorem faceSum_empty (f : (ι → Bool) → A) (ε : ι → Bool) : faceSum f ∅ ε = f ε := by
  have h : vertex ∅ ∅ ε = ε := by
    funext i
    simp [vertex]
  simp [faceSum, h]

theorem vertex_insert_of_subset {s t : Finset ι} {i : ι} (hi : i ∉ s) (ht : t ⊆ s)
    (ε : ι → Bool) : vertex (insert i s) t ε = vertex s t (Function.update ε i false) := by
  funext j
  by_cases hj : j = i
  · subst hj
    have : j ∉ t := fun h => hi (ht h)
    simp [vertex, hi, this]
  · simp [vertex, hj]

theorem vertex_insert_insert {s t : Finset ι} {i : ι} (hi : i ∉ s) (ε : ι → Bool) :
    vertex (insert i s) (insert i t) ε = vertex s t (Function.update ε i true) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [vertex, hi]
  · simp [vertex, hj]

/-- The alternating sum over a face is the difference, in one of its directions, of the
alternating sums over the two opposite facets. -/
theorem faceSum_insert (f : (ι → Bool) → A) {s : Finset ι} {i : ι} (hi : i ∉ s) (ε : ι → Bool) :
    faceSum f (insert i s) ε =
      faceSum f s (Function.update ε i true) - faceSum f s (Function.update ε i false) := by
  unfold faceSum
  rw [Finset.sum_powerset_insert hi, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hts : t ⊆ s := Finset.mem_powerset.1 ht
    have hit : i ∉ t := fun h => hi (hts h)
    rw [vertex_insert_insert hi, Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hit,
      Nat.add_sub_add_right]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hts : t ⊆ s := Finset.mem_powerset.1 ht
    have hc : t.card ≤ s.card := Finset.card_le_card hts
    rw [vertex_insert_of_subset hi hts, Finset.card_insert_of_notMem hi,
      Nat.succ_sub hc, pow_succ, mul_neg_one, neg_smul]

theorem vertex_update {s t : Finset ι} {i : ι} (hi : i ∉ s) (b : Bool) (ε : ι → Bool) :
    vertex s t (Function.update ε i b) = Function.update (vertex s t ε) i b := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [vertex, hi]
  · simp [vertex, Function.update_of_ne hj]

/-- Freezing a coordinate outside the face commutes with the alternating sum over the face. -/
theorem faceSum_freeze (f : (ι → Bool) → A) {s : Finset ι} {i : ι} (hi : i ∉ s) (b : Bool)
    (ε : ι → Bool) : faceSum (freeze i b f) s ε = faceSum f s (Function.update ε i b) := by
  unfold faceSum freeze
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [vertex_update hi]

theorem faceSum_add (f g : (ι → Bool) → A) (s : Finset ι) (ε : ι → Bool) :
    faceSum (f + g) s ε = faceSum f s ε + faceSum g s ε := by
  simp [faceSum, Finset.sum_add_distrib]

theorem faceSum_sub (f g : (ι → Bool) → A) (s : Finset ι) (ε : ι → Bool) :
    faceSum (f - g) s ε = faceSum f s ε - faceSum g s ε := by
  simp [faceSum, Finset.sum_sub_distrib, smul_sub]

theorem faceSum_zero (s : Finset ι) (ε : ι → Bool) :
    faceSum (0 : (ι → Bool) → A) s ε = 0 := by
  simp [faceSum]

/-- The alternating sum over a face is the alternating sum, over a facet, of the difference in
the remaining direction. -/
theorem faceSum_insert_eq_diff (f : (ι → Bool) → A) {s : Finset ι} {i : ι} (hi : i ∉ s)
    (ε : ι → Bool) : faceSum f (insert i s) ε = faceSum (diff i f) s ε := by
  rw [faceSum_insert f hi, diff, faceSum_sub, faceSum_freeze f hi, faceSum_freeze f hi]

/-- The alternating sum over an edge is the difference of the values at its two ends. -/
theorem faceSum_singleton (f : (ι → Bool) → A) (i : ι) (ε : ι → Bool) :
    faceSum f {i} ε = f (Function.update ε i true) - f (Function.update ε i false) := by
  have h : ({i} : Finset ι) = insert i ∅ := rfl
  rw [h, faceSum_insert f (Finset.notMem_empty i), faceSum_empty, faceSum_empty]

/-- The alternating sum of a constant function over a face does not depend on the vertex. -/
theorem faceSum_const_eq (c : A) (s : Finset ι) (ε ε' : ι → Bool) :
    faceSum (fun _ => c) s ε = faceSum (fun _ => c) s ε' := rfl

/-- The alternating sum of a constant function over a face of positive dimension vanishes. -/
theorem faceSum_const (c : A) {s : Finset ι} (hs : s.Nonempty) (ε : ι → Bool) :
    faceSum (fun _ => c) s ε = 0 := by
  obtain ⟨i, hi⟩ := hs
  rw [← Finset.insert_erase hi, faceSum_insert _ (Finset.notMem_erase i s),
    faceSum_const_eq c _ _ (Function.update ε i false), sub_self]

/-- If the alternating sums of `f` over the faces spanned by `s` vanish, so do those over the
faces spanned by any larger set of coordinates. -/
theorem faceSum_eq_zero_of_subset {f : (ι → Bool) → A} {s t : Finset ι} (hst : s ⊆ t)
    (h : ∀ ε, faceSum f s ε = 0) (ε : ι → Bool) : faceSum f t ε = 0 := by
  have key : ∀ u : Finset ι, Disjoint u s → ∀ ε, faceSum f (u ∪ s) ε = 0 := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _ ε
      rw [Finset.empty_union]
      exact h ε
    | insert i u hi ih =>
      intro hd ε
      rw [Finset.disjoint_insert_left] at hd
      have hi' : i ∉ u ∪ s := by
        rw [Finset.mem_union]
        exact fun h' => h'.elim hi hd.1
      rw [Finset.insert_union, faceSum_insert f hi', ih hd.2, ih hd.2, sub_zero]
  have := key (t \ s) Finset.sdiff_disjoint ε
  rwa [Finset.sdiff_union_of_subset hst] at this

/-- The alternating sum over a face, read through an injective map `e` of the coordinates: the
coordinates outside the range of `e` are taken from `η`. -/
theorem faceSum_comp_extend {κ : Type*} [DecidableEq κ] {e : κ → ι} (he : Function.Injective e)
    (f : (ι → Bool) → A) (η : ι → Bool) (s : Finset κ) (ε : κ → Bool) :
    faceSum (fun ε' => f (Function.extend e ε' η)) s ε =
      faceSum f (s.image e) (Function.extend e ε η) := by
  induction s using Finset.induction_on generalizing ε with
  | empty => rw [Finset.image_empty, faceSum_empty, faceSum_empty]
  | insert l s hl ih =>
    have hl' : e l ∉ s.image e := by
      rw [Finset.mem_image]
      rintro ⟨x, hx, hxl⟩
      exact hl (he hxl ▸ hx)
    rw [Finset.image_insert, faceSum_insert _ hl, faceSum_insert _ hl', ih, ih,
      he.extend_update, he.extend_update]

section Ring

variable {R : Type*} [Ring R]

/-- The Leibniz rule for the difference in one direction. -/
theorem diff_mul (i : ι) (f g : (ι → Bool) → R) :
    diff i (f * g) = freeze i true f * diff i g + diff i f * freeze i false g := by
  funext ε
  simp only [diff, freeze, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  noncomm_ring

/-- **Leibniz lemma on the cube.**  If the alternating sums of `f` over the `(p+1)`-dimensional
faces inside `s` and those of `g` over the `(q+1)`-dimensional faces inside `s` all vanish, and
`s` has `p + q + 1` elements, then the alternating sum of `f * g` over the face spanned by `s`
vanishes. -/
theorem faceSum_mul_eq_zero (p q : ℕ) (s : Finset ι) (f g : (ι → Bool) → R)
    (hs : s.card = p + q + 1)
    (hf : ∀ t ⊆ s, t.card = p + 1 → ∀ ε, faceSum f t ε = 0)
    (hg : ∀ t ⊆ s, t.card = q + 1 → ∀ ε, faceSum g t ε = 0) (ε : ι → Bool) :
    faceSum (f * g) s ε = 0 := by
  induction' hn : p + q with n ih generalizing p q s f g ε
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hs
    have h1 := hf {i} (Finset.Subset.refl _) rfl
    have h2 := hg {i} (Finset.Subset.refl _) rfl
    rw [faceSum_singleton]
    have h1' := h1 ε
    have h2' := h2 ε
    rw [faceSum_singleton, sub_eq_zero] at h1' h2'
    simp [Pi.mul_apply, h1', h2']
  · have hpos : 0 < s.card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
    have hi' : i ∉ s.erase i := Finset.notMem_erase i s
    have hse : insert i (s.erase i) = s := Finset.insert_erase hi
    have hcard : (s.erase i).card = p + q := by
      rw [Finset.card_erase_of_mem hi, hs]; rfl
    rw [← hse, faceSum_insert_eq_diff _ hi', diff_mul, faceSum_add]
    have hsub : ∀ t ⊆ s.erase i, t ⊆ s := fun t ht => ht.trans (Finset.erase_subset i s)
    have hnotin : ∀ t ⊆ s.erase i, i ∉ t := fun t ht h => hi' (ht h)
    have hins : ∀ t ⊆ s.erase i, insert i t ⊆ s := fun t ht => by
      rw [← hse]; exact Finset.insert_subset_insert i ht
    -- first term
    have T1 : faceSum (freeze i true f * diff i g) (s.erase i) ε = 0 := by
      rcases Nat.eq_zero_or_pos q with hq | hq
      · subst hq
        have hz : diff i g = 0 := by
          funext η
          have := hg {i} (Finset.singleton_subset_iff.2 hi) rfl η
          rw [faceSum_singleton] at this
          simpa [diff, freeze] using this
        rw [hz, mul_zero, faceSum_zero]
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        refine ih p q' (s.erase i) _ _ (by omega) ?_ ?_ ε (by omega)
        · intro t ht htc η
          rw [faceSum_freeze f (hnotin t ht)]
          exact hf t (hsub t ht) htc _
        · intro t ht htc η
          rw [← faceSum_insert_eq_diff g (hnotin t ht)]
          refine hg _ (hins t ht) ?_ η
          rw [Finset.card_insert_of_notMem (hnotin t ht), htc]
    have T2 : faceSum (diff i f * freeze i false g) (s.erase i) ε = 0 := by
      rcases Nat.eq_zero_or_pos p with hp | hp
      · subst hp
        have hz : diff i f = 0 := by
          funext η
          have := hf {i} (Finset.singleton_subset_iff.2 hi) rfl η
          rw [faceSum_singleton] at this
          simpa [diff, freeze] using this
        rw [hz, zero_mul, faceSum_zero]
      · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        refine ih p' q (s.erase i) _ _ (by omega) ?_ ?_ ε (by omega)
        · intro t ht htc η
          rw [← faceSum_insert_eq_diff f (hnotin t ht)]
          refine hf _ (hins t ht) ?_ η
          rw [Finset.card_insert_of_notMem (hnotin t ht), htc]
        · intro t ht htc η
          rw [faceSum_freeze g (hnotin t ht)]
          exact hg t (hsub t ht) htc _
    rw [T1, T2, add_zero]

end Ring

/-- The vertex `η` with its coordinate `j` exchanged. -/
def flip (j : ι) (η : ι → Bool) : ι → Bool := Function.update η j (!η j)

theorem flip_flip (j : ι) (η : ι → Bool) : flip j (flip j η) = η := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [flip]
  · simp [flip, hi]

section Fintype

variable [Fintype ι]

/-- The number of `false` coordinates of a vertex. -/
def numFalse (η : ι → Bool) : ℕ := (Finset.univ.filter fun i => η i = false).card

/-- The alternating sum over the whole cube, written as a sum over all vertices: a vertex is
counted with the parity of its number of `false` coordinates. -/
theorem faceSum_univ (f : (ι → Bool) → A) (ε : ι → Bool) :
    faceSum f Finset.univ ε = ∑ η : ι → Bool, (-1 : ℤ) ^ numFalse η • f η := by
  unfold faceSum
  rw [Finset.powerset_univ]
  refine Finset.sum_bij' (fun t _ => fun i => decide (i ∈ t))
    (fun η _ => Finset.univ.filter fun i => η i = true) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro t _
    ext i
    simp
  · intro η _
    funext i
    simp
  · intro t _
    have hv : vertex Finset.univ t ε = fun i => decide (i ∈ t) := by
      funext i
      simp [vertex]
    have hc : numFalse (fun i => decide (i ∈ t)) = (Finset.univ : Finset ι).card - t.card := by
      unfold numFalse
      rw [Finset.card_univ, ← Finset.card_compl t]
      congr 1
      ext i
      simp
    rw [hv, hc]

/-- The alternating sum of a constant function over all vertices of a cube of positive dimension
vanishes. -/
theorem sum_const_eq_zero [Nonempty ι] (c : A) :
    ∑ η : ι → Bool, (-1 : ℤ) ^ numFalse η • c = 0 := by
  rw [← faceSum_univ (fun _ => c) fun _ => true]
  exact faceSum_const c Finset.univ_nonempty _

/-- Exchanging one coordinate of a vertex changes the parity of its number of `false`
coordinates. -/
theorem neg_one_pow_numFalse_flip (j : ι) (η : ι → Bool) :
    (-1 : ℤ) ^ numFalse (flip j η) = -(-1 : ℤ) ^ numFalse η := by
  unfold numFalse
  cases hj : η j
  · have h : (Finset.univ.filter fun i => η i = false) =
        insert j (Finset.univ.filter fun i => flip j η i = false) := by
      ext i
      by_cases hi : i = j
      · subst hi
        simp [hj]
      · rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, flip, Function.update_of_ne hi, hi, false_or]
    have hnot : j ∉ Finset.univ.filter fun i => flip j η i = false := by
      simp [flip, hj]
    rw [h, Finset.card_insert_of_notMem hnot, pow_succ]
    ring
  · have h : (Finset.univ.filter fun i => flip j η i = false) =
        insert j (Finset.univ.filter fun i => η i = false) := by
      ext i
      by_cases hi : i = j
      · subst hi
        simp [flip, hj]
      · rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, flip, Function.update_of_ne hi, hi, false_or]
    have hnot : j ∉ Finset.univ.filter fun i => η i = false := by
      simp [hj]
    rw [h, Finset.card_insert_of_notMem hnot, pow_succ]
    ring

/-- Exchanging one coordinate in the argument changes the sign of the alternating sum over all
vertices of the cube. -/
theorem sum_flip (f : (ι → Bool) → A) (j : ι) :
    ∑ η : ι → Bool, (-1 : ℤ) ^ numFalse η • f (flip j η) =
      -∑ η : ι → Bool, (-1 : ℤ) ^ numFalse η • f η := by
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv ⟨flip j, flip j, flip_flip j, flip_flip j⟩ _ _ fun η => ?_
  simp only [Equiv.coe_fn_mk]
  rw [neg_one_pow_numFalse_flip, neg_smul, neg_neg]

/-- The alternating sum over the two vertices of the cube of dimension one. -/
theorem sum_fin_one (f : (Fin 1 → Bool) → A) :
    ∑ η : Fin 1 → Bool, (-1 : ℤ) ^ numFalse η • f η = f (fun _ => true) - f fun _ => false := by
  rw [← faceSum_univ f fun _ => true]
  have h : (Finset.univ : Finset (Fin 1)) = {0} := rfl
  rw [h, faceSum_singleton]
  congr 2 <;>
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi]

/-- The alternating sum over the four vertices of the cube of dimension two. -/
theorem sum_fin_two (f : (Fin 2 → Bool) → A) :
    ∑ η : Fin 2 → Bool, (-1 : ℤ) ^ numFalse η • f η =
      f ![true, true] - f ![true, false] - f ![false, true] + f ![false, false] := by
  rw [← faceSum_univ f fun _ => true]
  have h : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := rfl
  rw [h, faceSum_insert f (by decide), faceSum_singleton, faceSum_singleton]
  have e1 : Function.update (Function.update (fun _ : Fin 2 => true) 0 true) 1 true =
      ![true, true] := by
    funext i; fin_cases i <;> rfl
  have e2 : Function.update (Function.update (fun _ : Fin 2 => true) 0 true) 1 false =
      ![true, false] := by
    funext i; fin_cases i <;> rfl
  have e3 : Function.update (Function.update (fun _ : Fin 2 => true) 0 false) 1 true =
      ![false, true] := by
    funext i; fin_cases i <;> rfl
  have e4 : Function.update (Function.update (fun _ : Fin 2 => true) 0 false) 1 false =
      ![false, false] := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2, e3, e4]
  abel

end Fintype

/-- Inserting a coordinate into a vertex adds one to its number of `false` coordinates if the
inserted coordinate is `false`, and nothing otherwise. -/
theorem numFalse_insertNth {k : ℕ} (j : Fin (k + 1)) (b : Bool) (η : Fin k → Bool) :
    numFalse (j.insertNth b η : Fin (k + 1) → Bool) = numFalse η + if b then 0 else 1 := by
  unfold numFalse
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  cases b <;> simp [add_comm]

/-- The alternating sum over the cube of dimension `k + 1` is the difference of the alternating
sums over the two opposite facets in the direction `j`. -/
theorem sum_insertNth {k : ℕ} (f : (Fin (k + 1) → Bool) → A) (j : Fin (k + 1)) :
    ∑ η : Fin (k + 1) → Bool, (-1 : ℤ) ^ numFalse η • f η =
      ∑ η : Fin k → Bool, (-1 : ℤ) ^ numFalse η • f (j.insertNth true η) -
        ∑ η : Fin k → Bool, (-1 : ℤ) ^ numFalse η • f (j.insertNth false η) := by
  rw [← (Fin.insertNthEquiv (fun _ => Bool) j).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun η _ => ?_
    show (-1 : ℤ) ^ numFalse (j.insertNth true η : Fin (k + 1) → Bool) • f (j.insertNth true η) = _
    rw [numFalse_insertNth]
    simp
  · refine Finset.sum_congr rfl fun η _ => ?_
    show (-1 : ℤ) ^ numFalse (j.insertNth false η : Fin (k + 1) → Bool) •
      f (j.insertNth false η) = _
    rw [numFalse_insertNth]
    simp [pow_succ]

/-- The vertex of the cube of dimension `k + 1` with the coordinate `b` in the direction `j` and
the coordinates `η` in the other directions, written with `Function.extend`. -/
theorem extend_succAbove {k : ℕ} (j : Fin (k + 1)) (b : Bool) (η : Fin k → Bool) :
    Function.extend j.succAbove η (fun _ => b) = j.insertNth b η := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨l, rfl⟩
  · rw [Function.extend_apply' _ _ _ (fun ⟨l, hl⟩ => Fin.succAbove_ne _ l hl),
      Fin.insertNth_apply_same]
  · rw [Fin.succAbove_right_injective.extend_apply, Fin.insertNth_apply_succAbove]

end Vassiliev.Cube

/-! ### Reversing one coordinate of a family of curves -/

open scoped Manifold ContDiff

namespace Knot

variable {k : ℕ}

/-- The point `u` of `ℝ ^ k` with its `j`-th coordinate reversed. -/
def negCoord (j : Fin k) (u : Fin k → ℝ) : Fin k → ℝ := Function.update u j (-u j)

theorem negCoord_apply_self (j : Fin k) (u : Fin k → ℝ) : negCoord j u j = -u j :=
  Function.update_self _ _ _

theorem negCoord_apply_of_ne {j l : Fin k} (h : l ≠ j) (u : Fin k → ℝ) : negCoord j u l = u l :=
  Function.update_of_ne h _ _

/-- A coordinate vanishes after the reversal exactly when it vanishes before. -/
theorem negCoord_apply_eq_zero_iff (j l : Fin k) (u : Fin k → ℝ) :
    negCoord j u l = 0 ↔ u l = 0 := by
  by_cases h : l = j
  · subst h
    rw [negCoord_apply_self, neg_eq_zero]
  · rw [negCoord_apply_of_ne h]

theorem negCoord_zero (j : Fin k) : negCoord j 0 = 0 := by
  funext l
  exact (negCoord_apply_eq_zero_iff j l 0).2 rfl

/-- Moving along the reversed coordinate: the reversal turns the value `s` into `-s`. -/
theorem negCoord_update_self (j : Fin k) (u : Fin k → ℝ) (s : ℝ) :
    negCoord j (Function.update u j s) = Function.update (negCoord j u) j (-s) := by
  funext l
  by_cases h : l = j
  · subst h
    rw [negCoord_apply_self, Function.update_self, Function.update_self]
  · rw [negCoord_apply_of_ne h, Function.update_of_ne h, Function.update_of_ne h,
      negCoord_apply_of_ne h]

/-- Moving along another coordinate commutes with the reversal. -/
theorem negCoord_update_of_ne {j l : Fin k} (h : l ≠ j) (u : Fin k → ℝ) (s : ℝ) :
    negCoord j (Function.update u l s) = Function.update (negCoord j u) l s := by
  funext m
  by_cases hm : m = j
  · subst hm
    rw [negCoord_apply_self, Function.update_of_ne (Ne.symm h), Function.update_of_ne (Ne.symm h),
      negCoord_apply_self]
  · rw [negCoord_apply_of_ne hm]
    by_cases hl : m = l
    · subst hl
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl, negCoord_apply_of_ne hm]

/-- The reversal of the `j`-th coordinate carries the corner `u l = ± 1` named by a sequence of
truth values to the corner named by the sequence with its `j`-th entry negated. -/
theorem negCoord_corner (j : Fin k) (ε : Fin k → Bool) :
    negCoord j (fun l => if ε l then (1 : ℝ) else -1) =
      fun l => if Vassiliev.Cube.flip j ε l then (1 : ℝ) else -1 := by
  funext l
  by_cases h : l = j
  · subst h
    rw [negCoord_apply_self, Vassiliev.Cube.flip, Function.update_self]
    cases ε l <;> simp
  · rw [negCoord_apply_of_ne h, Vassiliev.Cube.flip, Function.update_of_ne h]

/-- The reversal of a coordinate is a smooth map. -/
theorem contDiff_negCoord (j : Fin k) : ContDiff ℝ ∞ (negCoord j) := by
  rw [contDiff_pi]
  intro l
  by_cases h : l = j
  · subst h
    simp only [negCoord_apply_self]
    exact (contDiff_apply ℝ ℝ l).neg
  · simp only [negCoord_apply_of_ne h]
    exact contDiff_apply ℝ ℝ l

/-- Three vectors stay linearly independent when the third is replaced by its opposite. -/
theorem linearIndependent_neg_third {V : Type*} [AddCommGroup V] [Module ℝ V] {a b c : V}
    (h : LinearIndependent ℝ ![a, b, c]) : LinearIndependent ℝ ![a, b, -c] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  have h1 := h ![g 0, g 1, -g 2] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hg ⊢
    rw [← hg]
    simp)
  intro i
  fin_cases i
  · simpa using h1 0
  · simpa using h1 1
  · simpa using h1 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A jointly smooth family of curves stays jointly smooth when one coordinate of the parameter
is reversed. -/
theorem contMDiff_comp_negCoord (j : Fin k) {f : (Fin k → ℝ) × ℝ → M}
    (hf : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) I ∞ f) :
    ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      fun x : (Fin k → ℝ) × ℝ => f (negCoord j x.1, x.2) := by
  have h1 : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun x : (Fin k → ℝ) × ℝ => (negCoord j x.1, x.2) :=
    ((contDiff_negCoord j).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact hf.comp h1

/-- In a jointly smooth family, the curve traced by a point as one coordinate of the parameter
varies is differentiable. -/
theorem mdifferentiableAt_update {f : (Fin k → ℝ) × ℝ → M}
    (hf : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) I ∞ f) (u : Fin k → ℝ) (j : Fin k) (t s₀ : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => f (Function.update u j s, t)) s₀ := by
  have h0 : ContDiff ℝ ∞ fun s : ℝ => Function.update u j s := by
    rw [contDiff_pi]
    intro l
    by_cases h : l = j
    · subst h
      simp only [Function.update_self]
      exact contDiff_id
    · simp only [Function.update_of_ne h]
      exact contDiff_const
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun s : ℝ => (Function.update u j s, t) :=
    h0.contMDiff.prodMk contMDiff_const
  exact ((hf.comp h1).mdifferentiable (by simp)) s₀

/-- Reading a differentiable curve backwards reverses its velocity. -/
theorem mfderiv_comp_neg_apply_one {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (-t)) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => γ (-s)) t (1 : ℝ) = -(mfderiv 𝓘(ℝ, ℝ) I γ (-t) (1 : ℝ)) := by
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) t :=
    differentiableAt_id.neg.mdifferentiableAt
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ fun s : ℝ => -s) t =
      (mfderiv 𝓘(ℝ, ℝ) I γ (-t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) t) :=
    mfderiv_comp t hγ h2
  have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) t = -ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id t).neg).fderiv
  have h5 : mfderiv 𝓘(ℝ, ℝ) I (fun s => γ (-s)) t (1 : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) I (γ ∘ fun s : ℝ => -s) t) (1 : ℝ) := rfl
  rw [h5, h3, h4]
  exact map_neg (mfderiv 𝓘(ℝ, ℝ) I γ (-t)) (1 : ℝ)

/-- In a jointly smooth family, reversing the `j`-th coordinate of the parameter reverses the
velocity at which a point moves as that coordinate passes through `0`. -/
theorem mfderiv_negCoord_update_self {f : (Fin k → ℝ) × ℝ → M}
    (hf : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) I ∞ f) (j : Fin k) (u : Fin k → ℝ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => f (negCoord j (Function.update u j s), t)) 0 (1 : ℝ) =
      -(mfderiv 𝓘(ℝ, ℝ) I (fun s => f (Function.update (negCoord j u) j s, t)) 0 (1 : ℝ)) := by
  have e : (fun s => f (negCoord j (Function.update u j s), t)) =
      fun s => (fun r => f (Function.update (negCoord j u) j r, t)) (-s) :=
    funext fun s => by rw [negCoord_update_self]
  have h := mfderiv_comp_neg_apply_one (I := I) (t := 0)
    (γ := fun r => f (Function.update (negCoord j u) j r, t))
    (mdifferentiableAt_update hf _ j t _)
  rw [neg_zero] at h
  rw [e]
  exact h

/-! ### Restricting a family of curves to a face -/

/-- Filling the coordinates in the range of an injective map `e` from `w` and the other ones from
`u₀` is a smooth map of `w`. -/
theorem contDiff_extend {m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e)
    (u₀ : Fin k → ℝ) : ContDiff ℝ ∞ fun w : Fin m → ℝ => Function.extend e w u₀ := by
  rw [contDiff_pi]
  intro j
  by_cases hj : ∃ l, e l = j
  · obtain ⟨l, rfl⟩ := hj
    simp only [he.extend_apply]
    exact contDiff_apply ℝ ℝ l
  · simp only [Function.extend_apply' _ _ _ hj]
    exact contDiff_const

/-- The corner `(± 1, …, ± 1)` of a face named by a vertex `ε` of the face is the corner of the
cube named by the vertex with the coordinates `ε` along `e` and those of `η` elsewhere. -/
theorem extend_corner {m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e)
    (ε : Fin m → Bool) (η : Fin k → Bool) :
    Function.extend e (fun l => if ε l then (1 : ℝ) else -1)
        (fun j => if j ∈ Set.range e then 0 else if η j then 1 else -1) =
      fun j => if Function.extend e ε η j then (1 : ℝ) else -1 := by
  funext j
  by_cases hj : ∃ l, e l = j
  · obtain ⟨l, rfl⟩ := hj
    rw [he.extend_apply, he.extend_apply]
  · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj, if_neg]
    exact hj

end Knot
