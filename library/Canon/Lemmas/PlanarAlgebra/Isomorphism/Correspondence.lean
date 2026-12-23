/-
Correspondences between two calculi of cups, caps and insertions.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.WordEval
import Canon.Lemmas.PlanarAlgebra.SubfactorLink.Eval

/-!
# Correspondences of calculi

A correspondence between two calculi of cups, caps and insertions is a linear relation between
their boxes that all operations respect. It relates the values of every list of slices, labelled or
shaded, and it is the graph of an isomorphism as soon as it is one on the unshaded boxes: a box in a
shaded region is recovered from the same box behind a string.

## Main definitions and results

* `FurtherTheorems.PlanarIso.IsCorrespondence`: correspondences.
* `FurtherTheorems.PlanarIso.IsCorrespondence.tangleOp`,
  `FurtherTheorems.PlanarIso.IsCorrespondence.eval`: the values of lists of slices correspond.
* `FurtherTheorems.PlanarIso.IsCorrespondence.exists_linearEquiv`: a correspondence that is bijective
  on the unshaded boxes is the graph of an isomorphism.
-/

namespace FurtherTheorems.PlanarIso

open PlanarEmbedding

universe u

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  {W' : Bool → Type*} [∀ s, AddCommGroup (W' s)] [∀ s, Module ℂ (W' s)]

/-- A box behind a string, put inside a closed string: the two strings make a loop next to the
box. -/
theorem cap_cap_ins_ins (K : SliceCalculus W) {s t : Bool} {m : ℕ} {z : W t}
    (hst : s = shade t 1) (hz : z ∈ K.gr t m) :
    K.cap m (K.cap 0 (K.ins 1 (K.ins 1 z (K.cup 0 (K.unit s))) (K.cup 0 (K.unit t)))) =
      (K.δ : ℂ) • z := by
  have hts : t = shade s 1 := by rw [hst]; cases t <;> rfl
  have ht := K.arc_mem t
  have h0 := K.cap_ins_left (t := t) (p := 0) (q := 0) rfl hz (K.cup_mem (p := 1) ht one_le_two)
    le_rfl (Nat.zero_le _)
  rw [K.cap_cup_succ ht one_le_two] at h0
  rw [K.ins_ins hst hts (K.arc_mem s) hz ht one_le_two one_le_two,
    K.ins_cup hst (K.unit_mem s) ht one_le_two le_rfl, K.unit_ins hst ht one_le_two]
  refine (congrArg (K.cap m) h0).trans ?_
  have h := K.cap_ins_right (t := t) (p := 0) (q := 0) rfl hz ht le_rfl le_rfl
  rw [Nat.zero_add] at h
  rw [h, K.cap_cup_self (K.unit_mem t) le_rfl, map_smul, K.ins_unit hz]

/-- A correspondence between two calculi: linear relations between the boxes with the same shading
and the same number of points that contain the empty diagrams and that cups, caps and insertions
respect. -/
structure IsCorrespondence (K : SliceCalculus W) (K' : SliceCalculus W')
    (R : ∀ s, ℕ → Submodule ℂ (W s × W' s)) : Prop where
  mem : ∀ {s : Bool} {m : ℕ} {z : W s × W' s}, z ∈ R s m → z.1 ∈ K.gr s m ∧ z.2 ∈ K'.gr s m
  unit : ∀ s, (K.unit s, K'.unit s) ∈ R s 0
  cup : ∀ {s : Bool} {p m : ℕ} {z : W s × W' s}, z ∈ R s m → p ≤ m →
    (K.cup p z.1, K'.cup p z.2) ∈ R s (m + 2)
  cap : ∀ {s : Bool} {p m : ℕ} {z : W s × W' s}, z ∈ R s (m + 2) → p ≤ m →
    (K.cap p z.1, K'.cap p z.2) ∈ R s m
  ins : ∀ {s t : Bool} {p m j : ℕ} {x : W t × W' t} {y : W s × W' s}, t = shade s p →
    x ∈ R t j → y ∈ R s m → p ≤ m → (K.ins p x.1 y.1, K'.ins p x.2 y.2) ∈ R s (m + j)

namespace IsCorrespondence

variable {K : SliceCalculus W} {K' : SliceCalculus W'} {R : ∀ s, ℕ → Submodule ℂ (W s × W' s)}
  (hR : IsCorrespondence K K' R) {s t : Bool}
include hR

/-- The opposite relation is a correspondence in the other direction. -/
theorem symm : IsCorrespondence K' K fun s m =>
    (R s m).comap (LinearEquiv.prodComm ℂ (W' s) (W s)).toLinearMap where
  mem hz := (hR.mem hz).symm
  unit := hR.unit
  cup hz := hR.cup hz
  cap hz := hR.cap hz
  ins ht hx := hR.ins ht hx

/-- The two identities of `n` strings correspond. -/
theorem idn (n : ℕ) : (K.idn s n, K'.idn s n) ∈ R s (n + n) := by
  induction n with
  | zero => exact hR.unit s
  | succ n ih =>
    have := hR.cup ih (Nat.le_add_left n n)
    rwa [show n + n + 2 = n + 1 + (n + 1) by omega] at this

/-- Nested caps respect a correspondence. -/
theorem contract {c b m : ℕ} {z : W s × W' s} (hz : z ∈ R s (m + (b + b))) (hc : c ≤ m) :
    (K.contract c b z.1, K'.contract c b z.2) ∈ R s m := by
  induction b generalizing c m with
  | zero => exact hz
  | succ b ih =>
    exact hR.cap (ih (m := m + 2) (by rwa [show m + 2 + (b + b) = m + (b + 1 + (b + 1)) by omega])
      (by omega)) hc

/-- Boxes acting among other strings respect a correspondence. -/
theorem actAt {i c b r : ℕ} {x : W t × W' t} {y : W s × W' s} (ht : t = shade s i)
    (hx : x ∈ R t (c + b)) (hy : y ∈ R s (i + b + r)) :
    (K.actAt i c b x.1 y.1, K'.actAt i c b x.2 y.2) ∈ R s (i + c + r) := by
  refine hR.contract (z := (K.ins i x.1 y.1, K'.ins i x.2 y.2)) ?_ (by omega)
  have := hR.ins ht hx hy (by omega)
  rwa [show i + b + r + (c + b) = i + c + r + (b + b) by omega] at this

/-- The values of a list of labelled slices correspond when the labels do. -/
theorem tangleOp {L : ℕ → Type u} {x : ∀ k, L k → W false} {x' : ∀ k, L k → W' false}
    (hx : ∀ k l, (x k l, x' k l) ∈ R false (k + k)) {a b : ℕ}
    {w : List (PlanarAlgebraB.Slice L)} (hw : PlanarAlgebraB.Valid s a w b) {z : W s × W' s}
    (hz : z ∈ R s b) : (K.tangleOp x w z.1, K'.tangleOp x' w z.2) ∈ R s a := by
  induction w generalizing a with
  | nil => cases hw; exact hz
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    have h := ih hw
    rcases g with ⟨i, (_ | _) | ⟨k, l⟩⟩
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by have : i + 2 ≤ a := hg; omega⟩
      exact hR.cup (p := i) h (Nat.le_of_add_le_add_right hg)
    · exact hR.cap (p := i) h hg
    · have hi : i + k ≤ a := hg.1
      have hs : PlanarAlgebraB.shade s i = false := hg.2
      have := hR.actAt (i := i) (c := k) (b := k) (r := a - (i + k)) (x := (x k l, x' k l))
        (hs.symm.trans (tangleShade_eq s i)) (hx k l)
        (y := (K.tangleOp x w z.1, K'.tangleOp x' w z.2)) (by
          rw [show i + k + (a - (i + k)) = a - k + k by omega]; exact h)
      rwa [show i + k + (a - (i + k)) = a by omega] at this

open ShadedPlanar in
/-- The values of a list of shaded slices correspond when the boxes in its discs do. -/
theorem eval {ι : Type} {X : ι → Colour} {x : ∀ i, W (X i).1} {x' : ∀ i, W' (X i).1}
    (hx : ∀ i, (x i, x' i) ∈ R (X i).1 (2 * (X i).2)) {a b : ℕ} {w : List (Slice ι)}
    (hw : Valid X s a w b) {z : W s × W' s} (hz : z ∈ R s a) :
    (K.eval x w z.1, K'.eval x' w z.2) ∈ R s b := by
  induction w generalizing a z with
  | nil => cases hw; exact hz
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons]
    refine ih hw (z := (K.stepOp x g z.1, K'.stepOp x' g z.2)) ?_
    cases g with
    | min p => exact hR.cup hz hg
    | max p =>
      change p + 2 ≤ a at hg
      exact hR.cap (m := a - 2) (by rwa [Nat.sub_add_cancel (by omega)]) (by omega)
    | disc p i => exact hR.ins ((sliceShade_eq s p).symm.trans hg.2).symm (hx i) hz hg.1

/-- A correspondence that relates no unshaded box but zero to zero relates no other box but zero
to zero. -/
theorem eq_zero (hδ : K'.δ ≠ 0)
    (h0 : ∀ {n : ℕ} {z : W false × W' false}, z ∈ R false (2 * n) → z.1 = 0 → z.2 = 0) {n : ℕ}
    {z : W s × W' s} (hz : z ∈ R s (2 * n)) (h1 : z.1 = 0) : z.2 = 0 := by
  cases s with
  | false => exact h0 hz h1
  | true =>
    have h := hR.ins (s := false) (t := true) (p := 1) rfl hz (hR.cup (hR.unit false) le_rfl)
      one_le_two
    rw [show 0 + 2 + 2 * n = 2 * (n + 1) by omega] at h
    have h2 : K'.ins 1 z.2 (K'.cup 0 (K'.unit false)) = 0 :=
      h0 h (by rw [h1, map_zero]; rfl)
    have h3 := cap_cap_ins_ins K' (s := false) rfl (hR.mem hz).2
    rw [h2, map_zero, LinearMap.zero_apply, map_zero, map_zero] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left (Complex.ofReal_ne_zero.2 hδ)

/-- A correspondence that is defined on all unshaded boxes is defined on all boxes. -/
theorem exists_mem (hδ : K.δ ≠ 0)
    (h0 : ∀ {n : ℕ} {y : W false}, y ∈ K.gr false (2 * n) → ∃ y', (y, y') ∈ R false (2 * n))
    {n : ℕ} {y : W s} (hy : y ∈ K.gr s (2 * n)) : ∃ y', (y, y') ∈ R s (2 * n) := by
  cases s with
  | false => exact h0 hy
  | true =>
    have h := K.ins_mem (s := false) (t := true) (p := 1) rfl hy (K.arc_mem false) one_le_two
    rw [show 2 + 2 * n = 2 * (n + 1) by omega] at h
    obtain ⟨y', hy'⟩ := h0 h
    have h2 := hR.ins (s := true) (t := false) (p := 1) rfl hy' (hR.cup (hR.unit true) le_rfl)
      one_le_two
    rw [show 0 + 2 + 2 * (n + 1) = 2 * n + 2 + 2 by omega] at h2
    have h3 := hR.cap (hR.cap h2 (Nat.zero_le _)) le_rfl
    have h4 := (R true (2 * n)).smul_mem (K.δ : ℂ)⁻¹ h3
    have h5 : (K.δ : ℂ)⁻¹ • K.cap (2 * n) (K.cap 0 (K.ins 1 (K.ins 1 y
        (K.cup 0 (K.unit false))) (K.cup 0 (K.unit true)))) = y := by
      rw [cap_cap_ins_ins K (s := false) rfl hy, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hδ)]
    rw [← h5]
    exact ⟨_, h4⟩

open ShadedPlanar in
/-- **A correspondence that is bijective on the unshaded boxes is the graph of an isomorphism.** -/
theorem exists_linearEquiv (hδ : K.δ ≠ 0) (hδ' : K'.δ ≠ 0)
    (h0 : ∀ {n : ℕ} {z : W false × W' false}, z ∈ R false (2 * n) → (z.1 = 0 ↔ z.2 = 0))
    (h1 : ∀ {n : ℕ} {y : W false}, y ∈ K.gr false (2 * n) → ∃ y', (y, y') ∈ R false (2 * n))
    (h2 : ∀ {n : ℕ} {y' : W' false}, y' ∈ K'.gr false (2 * n) → ∃ y, (y, y') ∈ R false (2 * n)) :
    ∃ F : ∀ c : Colour, K.gr c.1 (2 * c.2) ≃ₗ[ℂ] K'.gr c.1 (2 * c.2),
      ∀ (c : Colour) (y : K.gr c.1 (2 * c.2)) (y' : K'.gr c.1 (2 * c.2)),
        (y.1, y'.1) ∈ R c.1 (2 * c.2) ↔ F c y = y' := by
  suffices h : ∀ c : Colour, ∃ F : K.gr c.1 (2 * c.2) ≃ₗ[ℂ] K'.gr c.1 (2 * c.2),
      ∀ y y', (y.1, y'.1) ∈ R c.1 (2 * c.2) ↔ F y = y' by
    choose F hF using h
    exact ⟨F, hF⟩
  intro c
  let f : R c.1 (2 * c.2) →ₗ[ℂ] K.gr c.1 (2 * c.2) × K'.gr c.1 (2 * c.2) :=
    (((LinearMap.fst ℂ _ _).comp (R c.1 (2 * c.2)).subtype).codRestrict _ fun z =>
      (hR.mem z.2).1).prod
    (((LinearMap.snd ℂ _ _).comp (R c.1 (2 * c.2)).subtype).codRestrict _ fun z =>
      (hR.mem z.2).2)
  have hf : ∀ z : R c.1 (2 * c.2), (z : W c.1 × W' c.1).1 = 0 ↔ (z : W c.1 × W' c.1).2 = 0 :=
    fun z => ⟨hR.eq_zero hδ' (fun hz => (h0 hz).1) z.2,
      hR.symm.eq_zero hδ (fun hz => (h0 hz).2) (n := c.2) (z := (z : W c.1 × W' c.1).swap) z.2⟩
  have key : ∃ F : K.gr c.1 (2 * c.2) ≃ₗ[ℂ] K'.gr c.1 (2 * c.2),
      LinearMap.range f = F.toLinearMap.graph := by
    refine LinearMap.exists_linearEquiv_eq_graph (fun y => ?_) (fun y => ?_) fun z₁ z₂ => ?_
    · obtain ⟨y', hy'⟩ := hR.exists_mem hδ h1 y.2
      exact ⟨⟨_, hy'⟩, rfl⟩
    · obtain ⟨y', hy'⟩ := hR.symm.exists_mem hδ' h2 y.2
      exact ⟨⟨_, hy'⟩, rfl⟩
    · have := hf (z₁ - z₂)
      rw [← sub_eq_zero, ← sub_eq_zero (a := (f z₁).2), ← Subtype.val_inj, ← Subtype.val_inj]
      exact this
  obtain ⟨F, hF⟩ := key
  refine ⟨F, fun y y' => ?_⟩
  have h : (y, y') ∈ LinearMap.range f ↔ y' = F y := by rw [hF]; exact LinearMap.mem_graph_iff _ _
  rw [eq_comm, ← h]
  exact ⟨fun hz => ⟨⟨_, hz⟩, rfl⟩, fun ⟨z, hz⟩ => by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hz
    exact z.2⟩

end IsCorrespondence

end FurtherTheorems.PlanarIso
