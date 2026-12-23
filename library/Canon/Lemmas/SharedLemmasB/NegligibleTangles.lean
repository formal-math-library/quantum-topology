import Canon.CategoryTheory.Monoidal.Braided.Reverse
import Canon.Lemmas.SharedLemmasB.TangleCategory

/-!
# Negligible tangles of a planar algebra

`PlanarAlgebraB.GJS.Null` holds the combinations of tangles whose product with every combination
back has trace zero in a spherical C*-planar algebra, and `PivotalCategory.IsNegligible` is the
notion of negligible morphism of any pivotal category. The first notion is the second one for the
pivotal category of tangles.

## Main results

* `SharedLemmasB.rightTrace_mk`: the trace of the category of tangles is that of the planar algebra.
* `SharedLemmasB.isNegligible_iff_mem_null`: the two notions of negligible combinations agree between
  even numbers of points.
* `SharedLemmasB.mem_null_add_one_iff`: odd numbers of points reduce to even ones.
-/

open CategoryTheory MonoidalCategory PlanarAlgebraB PlanarAlgebraB.GJS PlanarAlgebraB.WordCalc

namespace SharedLemmasB

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}

/-- A combination of closed lists of slices is its value. -/
theorem sub_tauL_smul_one_mem {x : V L} (hx : x ∈ GJS.Hom 0 0) :
    x - tauL Φ x • 1 ∈ tangleRelations Φ 0 0 := by
  refine hom_induction (C := fun x => x - tauL Φ x • 1 ∈ tangleRelations Φ 0 0) hx
    (fun w hw => ?_) ?_ (fun x y hx hy => ?_) (fun c x hx => ?_)
  · have h := closed_sub_mem_tangleRelations (Φ := Φ) (c := 0) (i := 0) (a := []) (b := [])
      (p := 0) (q := 0) rfl hw rfl
    rwa [Nat.mul_zero, map_shift_zero, List.append_nil, List.append_nil, List.nil_append,
      ← tauL_wd Φ w] at h
  · rw [map_zero, zero_smul, sub_zero]
    exact zero_mem _
  · rw [map_add, add_smul, add_sub_add_comm]
    exact add_mem hx hy
  · rw [map_smul, smul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ c hx

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- The trace of a combination of tangles on `p` strings whose strings are all closed around the
right. -/
theorem tauL_closure (h : Std Φ δ) {p : ℕ} {x : V L} (hx : x ∈ GJS.Hom p p) :
    tauL Φ (wd (capsN 0 p) * x * wd (cupsN 0 p)) = (δ : ℂ) ^ p * tauL Φ x := by
  induction p generalizing x with
  | zero =>
    show tauL Φ (1 * x * 1) = _
    rw [one_mul, mul_one, pow_zero, one_mul]
  | succ p ih =>
    have e : wd (capsN 0 (p + 1)) * x * wd (cupsN 0 (p + 1)) =
        wd (capsN 0 p) * (wd [Slice.cap p] * x * wd [Slice.cup p]) * wd (cupsN 0 p) := by
      have e₁ : (capsN 0 (p + 1) : List (Slice L)) = capsN 0 p ++ [Slice.cap p] := by
        simp [capsN, List.range_succ]
      rw [e₁, cupsN_succ, wd_append, wd_cons (Slice.cup (0 + p)), Nat.zero_add]
      simp only [mul_assoc]
    have hc : wd [Slice.cap p] ∈ GJS.Hom (L := L) p (p + 1 + 1) := wd_mem_hom ⟨le_rfl, rfl⟩
    have hu : wd [Slice.cup p] ∈ GJS.Hom (L := L) (p + 1 + 1) p := wd_mem_hom ⟨le_rfl, rfl⟩
    rw [e, ih (mul_mem_hom (mul_mem_hom hc (hom_le_succ _ _ hx)) hu), tauL_closeRight h hx,
      pow_succ, mul_assoc]

/-- A closed list of slices between two lists differs from its value by a negligible
combination. -/
theorem closed_sub_mem_null (h : Std Φ δ) {n : List (Slice L)} (hn : Valid false 0 n 0) (i : ℕ) :
    wd (n.map (Slice.shift (2 * i))) - tau Φ n • 1 ∈ Null Φ (2 * i) (2 * i) := by
  have hd : Even (2 * i) := even_two_mul i
  obtain ⟨s, hs⟩ := exists_ev_map_shift_eq_smul_one h (k := 2 * i) (n := n) (by
    rwa [shade_of_even false hd])
  have hm : wd (n.map (Slice.shift (2 * i))) ∈ GJS.Hom (L := L) (2 * i) (2 * i) :=
    wd_mem_hom (valid_shift_even hd hn)
  have h0 : wd (n.map (Slice.shift (2 * i))) - s • 1 ∈ Null Φ (2 * i) (2 * i) := by
    refine null_of_evL_eq_zero h (sub_mem hm (Submodule.smul_mem _ s (one_mem_hom _))) ?_
    rw [map_sub, map_smul, evL_wd, hs, ← wd_nil, evL_wd, ev_nil, sub_self]
  have h1 := h0.2 1 (one_mem_hom _)
  rw [mul_one, map_sub, map_smul, tauL_one h, smul_eq_mul, mul_one, ← shiftL_wd,
    tauL_shiftL h hd (wd_mem_hom hn), tauL_wd, sub_eq_zero] at h1
  rwa [h1]

/-- The relations between tangles are negligible. -/
theorem tangleRelations_le_null (h : Std Φ δ) (p q : ℕ) : tangleRelations Φ p q ≤ Null Φ p q := by
  refine Submodule.span_le.2 ?_
  rintro _ (⟨w, w', hw, hi, rfl⟩ | ⟨c, i, a, n, b, ha, hn, hb, rfl⟩)
  · exact null_of_isotopic h hi hw
  · have h1 := Null.mul_right h (Null.mul_left h (wd_mem_hom ha)
      (Null.add h (closed_sub_mem_null h hn i) c)) (wd_mem_hom hb)
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, ← wd_append, ← wd_append,
      ← wd_append] at h1

/-- The trace of an endomorphism in the category of tangles is its trace in the planar algebra,
up to a power of the loop parameter. -/
theorem rightTrace_mk (h : Std Φ δ) {X : PlanarTangleCat Φ} {x : V L}
    (hx : x ∈ GJS.Hom (2 * X.half) (2 * X.half)) :
    PivotalCategory.rightTrace (A := X) (PlanarTangleHom.mk Φ x hx) =
      PlanarTangleHom.mk Φ (((δ : ℂ) ^ (2 * X.half) * tauL Φ x) • 1)
        (Submodule.smul_mem _ _ (one_mem_hom 0)) := by
  refine PlanarTangleHom.mk_eq_mk.2 ?_
  show wd (capsN 0 (2 * X.half)) * (1 * x * wd (cupsN 0 (2 * X.half))) -
    ((δ : ℂ) ^ (2 * X.half) * tauL Φ x) • 1 ∈ tangleRelations Φ 0 0
  have hc : wd (capsN 0 (2 * X.half)) ∈ GJS.Hom (L := L) 0 (2 * X.half + 2 * X.half) :=
    wd_mem_hom ((valid_capsN false 0 (2 * X.half) 0).cast rfl (by omega))
  have hu : wd (cupsN 0 (2 * X.half)) ∈ GJS.Hom (L := L) (2 * X.half + 2 * X.half) 0 :=
    wd_mem_hom ((valid_cupsN false 0 (2 * X.half) 0).cast (by omega) rfl)
  rw [one_mul, ← mul_assoc, ← tauL_closure h hx]
  exact sub_tauL_smul_one_mem (mul_mem_hom (mul_mem_hom hc (hom_le_add _ _ _ hx)) hu)

/-- A combination of tangles between `2 * m` and `2 * n` points is negligible for the trace of a
spherical C*-planar algebra exactly when it is a negligible morphism of the pivotal category of
tangles. -/
theorem isNegligible_iff_mem_null (h : Std Φ δ) {X Y : PlanarTangleCat Φ} {x : V L}
    (hx : x ∈ GJS.Hom (2 * X.half) (2 * Y.half)) :
    PivotalCategory.IsNegligible (X := X) (Y := Y) (PlanarTangleHom.mk Φ x hx) ↔
      x ∈ Null Φ (2 * X.half) (2 * Y.half) := by
  have key : ∀ (y : V L) (hy : y ∈ GJS.Hom (2 * Y.half) (2 * X.half)),
      PivotalCategory.rightTrace (A := X) (PlanarTangleHom.mk Φ (x * y) (mul_mem_hom hx hy)) = 0 ↔
        tauL Φ (x * y) = 0 := fun y hy => by
    rw [rightTrace_mk h (mul_mem_hom hx hy)]
    refine ⟨fun h0 => ?_, fun h0 => PlanarTangleHom.mk_congr (y := 0) (hy := zero_mem _) ?_⟩
    · have h1 := tangleRelations_le_null h 0 0 (PlanarTangleHom.mk_eq_mk.1
        (h0.trans (show 0 = PlanarTangleHom.mk Φ 0 (zero_mem (GJS.Hom 0 0)) from rfl)))
      have h2 := h1.2 1 (one_mem_hom 0)
      rw [sub_zero, mul_one, map_smul, tauL_one h, smul_eq_mul, mul_one] at h2
      exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ h.delta_ne_zero)
    · rw [h0, mul_zero, zero_smul]
  refine ⟨fun hn => ⟨hx, fun y hy => (key y hy).1 (hn (PlanarTangleHom.mk Φ y hy))⟩,
    fun hn g => ?_⟩
  obtain ⟨y, hy, rfl⟩ := g.exists_mk
  exact (key y hy).2 (hn.2 y hy)

/-- A combination of tangles is negligible exactly when it is so with one more string on its
right. -/
theorem mem_null_add_one_iff (h : Std Φ δ) {p q : ℕ} {x : V L} (hx : x ∈ GJS.Hom p q) :
    x ∈ Null Φ (p + 1) (q + 1) ↔ x ∈ Null Φ p q :=
  ⟨fun hn => ⟨hx, fun y hy => hn.2 y (hom_le_succ q p hy)⟩, fun hn => Null.succ h hn⟩

end SharedLemmasB
