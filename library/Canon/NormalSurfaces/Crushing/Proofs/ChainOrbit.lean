/-
Turns of the hexagon times the disc.
-/
import Canon.NormalSurfaces.Crushing.Proofs.ChainModel
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Turns of the hexagon times the disc

A renaming of the coordinates of the hexagon combined with a turn of the disc is periodic, and free
on the boundary if the renaming is; periodic maps of compact Hausdorff spaces have orbit spaces.

## Main definitions

* `NormalSurfaces.circlePoint`, `hexagonTurn`: the circle of given length, the turn.

## Main results

* `NormalSurfaces.exists_orbitSpace`, `exists_factor`: orbit spaces, factoring through a map.
* `NormalSurfaces.hexagonTurn_iterate_ne`: the turn is free.
-/

open Set Metric Topology Function

namespace NormalSurfaces

/-- The orbits of a periodic map of a compact Hausdorff space form one. -/
theorem exists_orbitSpace {E : Type} [TopologicalSpace E] [CompactSpace E] [T2Space E]
    {T : E → E} (hT : Continuous T) {n : ℕ} (hn : 0 < n) (hper : T^[n] = id) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : CompactSpace M) (_ : T2Space M) (q : E → M),
      Continuous q ∧ Surjective q ∧ ∀ a b, q a = q b ↔ ∃ k, T^[k] a = b := by
  have hmul : ∀ k, T^[n * k] = id := fun k => by rw [iterate_mul, hper, iterate_id]
  let R : Setoid E :=
    { r := fun a b => ∃ k, T^[k] a = b
      iseqv := ⟨fun a => ⟨0, rfl⟩, fun {a b} ⟨k, hk⟩ => ⟨n * k - k, by
          rw [← hk, ← iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hn), hmul,
            id_eq]⟩,
        fun {a b c} ⟨k, hk⟩ ⟨l, hl⟩ => ⟨l + k, by rw [iterate_add_apply, hk, hl]⟩⟩ }
  have hmod : ∀ k, T^[k % n] = T^[k] := fun k => by
    conv_rhs => rw [← Nat.mod_add_div k n, iterate_add, hmul, comp_id]
  have hclosed : IsClosedMap (Quotient.mk R) := fun C hC => by
    refine isQuotientMap_quotient_mk'.isClosed_preimage.1 ?_
    have h : Quotient.mk R ⁻¹' (Quotient.mk R '' C) = ⋃ k : Fin n, T^[k] '' C := by
      ext b
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨a, ha, h⟩
        obtain ⟨k, hk⟩ := Quotient.exact h
        exact ⟨⟨k % n, Nat.mod_lt _ hn⟩, a, ha, by rw [hmod]; exact hk⟩
      · rintro ⟨k, a, ha, hk⟩
        exact ⟨a, ha, Quotient.sound ⟨k, hk⟩⟩
    show IsClosed (Quotient.mk R ⁻¹' (Quotient.mk R '' C))
    rw [h]
    exact isClosed_iUnion_of_finite fun k => (hC.isCompact.image (hT.iterate _)).isClosed
  have horb : ∀ a b : E, Quotient.mk R a = Quotient.mk R b ↔ ∃ k, T^[k] a = b := fun a b =>
    Quotient.eq
  have ht2 : T2Space (Quotient R) := by
    refine ⟨fun x y => Quotient.inductionOn₂ x y fun a b hab => ?_⟩
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
      (s := range fun k : Fin n => T^[k] a) (t := range fun k : Fin n => T^[k] b)
      (finite_range _).isCompact (finite_range _).isCompact (disjoint_left.2 fun c => by
        rintro ⟨k, rfl⟩ ⟨l, hl⟩
        exact hab (((horb a _).2 ⟨(k : ℕ), rfl⟩).trans ((horb b _).2 ⟨(l : ℕ), hl⟩).symm))
    have key : ∀ {W : Set E} {a : E}, (∀ k : Fin n, T^[k] a ∈ W) →
        Quotient.mk R a ∈ (Quotient.mk R '' Wᶜ)ᶜ := by
      rintro W a h ⟨c, hc, e⟩
      obtain ⟨k, hk⟩ := (horb a c).1 e.symm
      exact hc (hk ▸ hmod k ▸ h ⟨k % n, Nat.mod_lt _ hn⟩)
    refine ⟨_, _, (hclosed _ hU.isClosed_compl).isOpen_compl,
      (hclosed _ hV.isClosed_compl).isOpen_compl, key fun k => haU (mem_range_self k),
      key fun k => hbV (mem_range_self k), disjoint_left.2 fun z h h' => ?_⟩
    obtain ⟨c, rfl⟩ := Quotient.exists_rep z
    exact disjoint_left.1 hUV (by_contra fun hc => h (mem_image_of_mem _ hc))
      (by_contra fun hc => h' (mem_image_of_mem _ hc))
  exact ⟨Quotient R, inferInstance, inferInstance, ht2, Quotient.mk R, continuous_quotient_mk',
    Quotient.mk_surjective, horb⟩

/-- A map factors through another with the same fibres on a compact set. -/
theorem exists_factor {P M X : Type*} [TopologicalSpace P] [TopologicalSpace M] [T2Space M]
    [TopologicalSpace X] [Nonempty X] {K : Set P} (hK : IsCompact K) {A : P → M} {B : P → X}
    (hA : ContinuousOn A K) (hB : ContinuousOn B K)
    (hAB : ∀ p ∈ K, ∀ p' ∈ K, A p = A p' ↔ B p = B p') :
    ∃ h : M → X, ContinuousOn h (A '' K) ∧ BijOn h (A '' K) (B '' K) ∧
      ∀ p ∈ K, h (A p) = B p := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let h : M → X := fun y => if hy : y ∈ A '' K then B hy.choose else x₀
  have hh : ∀ p ∈ K, h (A p) = B p := fun p hp => by
    have hy : A p ∈ A '' K := mem_image_of_mem A hp
    simp only [h, dif_pos hy]
    exact (hAB _ hy.choose_spec.1 p hp).1 hy.choose_spec.2
  refine ⟨h, ?_, ⟨?_, ?_, ?_⟩, hh⟩
  · refine continuousOn_iff_isClosed.2 fun C hC => ?_
    obtain ⟨D, hD, hDK⟩ := continuousOn_iff_isClosed.1 hB C hC
    refine ⟨A '' (D ∩ K), ((hK.inter_left hD).image_of_continuousOn
      (hA.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, p, hp, rfl⟩
      exact ⟨mem_image_of_mem A (hDK ▸ ⟨show B p ∈ C from hh p hp ▸ hy, hp⟩), p, hp, rfl⟩
    · rintro ⟨⟨p, hp, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      show h (A p) ∈ C
      rw [hh p hp.2]
      exact (hDK.symm.subset hp).1
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, (hh p hp).symm⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ e
    rw [hh p hp, hh p' hp'] at e
    exact (hAB p hp p' hp').2 e
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨A p, mem_image_of_mem A hp, hh p hp⟩

/-- The point at `s` on a circle of length `n`. -/
noncomputable def circlePoint (n : ℕ) (s : ℝ) : ℂ :=
  Complex.exp ((s / n : ℝ) * (2 * Real.pi * Complex.I))

/-- The points of the circle have norm one. -/
theorem norm_circlePoint (n : ℕ) (s : ℝ) : ‖circlePoint n s‖ = 1 := by
  have h : ((s / n : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
      ((s / n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [circlePoint, h, Complex.norm_exp_ofReal_mul_I]

/-- Parameters of one point differ by multiples of the length. -/
theorem circlePoint_eq_iff {n : ℕ} (hn : 0 < n) {s t : ℝ} :
    circlePoint n s = circlePoint n t ↔ ∃ l : ℤ, t = s + l * n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [circlePoint, circlePoint, eq_comm, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun l => ?_
  rw [← add_mul, mul_left_inj' h2]
  constructor
  · intro h
    have h' : t / n = s / n + l := by exact_mod_cast h
    field_simp at h'
    linarith
  · intro h
    have h' : t / n = s / n + l := by rw [h]; field_simp
    exact_mod_cast h'

/-- Adding parameters multiplies the points. -/
theorem circlePoint_add (n : ℕ) (s t : ℝ) :
    circlePoint n (s + t) = circlePoint n s * circlePoint n t := by
  rw [circlePoint, circlePoint, circlePoint, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The whole parameters give the powers of one step. -/
theorem circlePoint_nat (n k : ℕ) : circlePoint n k = circlePoint n 1 ^ k := by
  induction k with
  | zero => simp [circlePoint]
  | succ k ih => rw [Nat.cast_succ, circlePoint_add, ih, pow_succ]

/-- The circle is parametrised continuously. -/
theorem continuous_circlePoint (n : ℕ) : Continuous (circlePoint n) := by
  unfold circlePoint
  fun_prop

/-- Every point of the circle has a parameter up to the length. -/
theorem exists_circlePoint_eq {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ s ∈ Icc (0 : ℝ) n, circlePoint n s = z := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff z).1 hz
  have h0 : circlePoint n (θ / (2 * Real.pi) * n) = z := by
    have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [← hθ, circlePoint]
    congr 1
    push_cast
    field_simp
  set s₀ := θ / (2 * Real.pi) * n
  refine ⟨s₀ - ⌊s₀ / n⌋ * n, ⟨?_, ?_⟩, ?_⟩
  · linarith [(le_div_iff₀ hn').1 (Int.floor_le (s₀ / n))]
  · nlinarith [(div_lt_iff₀ hn').1 (Int.lt_floor_add_one (s₀ / n))]
  · rw [← h0]
    exact ((circlePoint_eq_iff hn).2 ⟨-⌊s₀ / n⌋, by push_cast; ring⟩).symm

/-- The renaming of the hexagon combined with a turn of the disc. -/
noncomputable def hexagonTurn (π : Equiv.Perm (Fin 3)) (n : ℕ) (p : (Fin 3 → ℝ) × ℂ) :
    (Fin 3 → ℝ) × ℂ :=
  (p.1 ∘ π, circlePoint n 1 * p.2)

/-- Several turns rename and rotate by the powers. -/
theorem hexagonTurn_iterate (π : Equiv.Perm (Fin 3)) (n k : ℕ) (p : (Fin 3 → ℝ) × ℂ) :
    (hexagonTurn π n)^[k] p = (p.1 ∘ ⇑(π ^ k), circlePoint n 1 ^ k * p.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, hexagonTurn, pow_succ, pow_succ', mul_assoc]
    exact Prod.ext (funext fun i => by simp) rfl

/-- The powers of one step round the circle are one at the multiples of the length. -/
theorem circlePoint_one_pow_eq_one_iff {n : ℕ} (hn : 0 < n) (k : ℕ) :
    circlePoint n 1 ^ k = 1 ↔ n ∣ k := by
  rw [← circlePoint_nat, show (1 : ℂ) = circlePoint n 0 by simp [circlePoint],
    circlePoint_eq_iff hn]
  constructor
  · rintro ⟨l, hl⟩
    have h' : (k : ℤ) = -l * n := by
      have : (k : ℝ) = ((-l * n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact Int.natCast_dvd_natCast.1 ⟨-l, by rw [h']; ring⟩
  · rintro ⟨m, rfl⟩
    exact ⟨-m, by push_cast; ring⟩

/-- The turn keeps the boundary of the hexagon times the disc. -/
theorem mapsTo_hexagonTurn (π : Equiv.Perm (Fin 3)) (n : ℕ) :
    MapsTo (hexagonTurn π n) chainModel chainModel := fun p hp => by
  refine ⟨comp_mem_chainHexagon hp.1 π, ?_, ?_⟩
  · simpa [hexagonTurn, norm_circlePoint] using hp.2.1
  · rcases hp.2.2 with h | ⟨i, h⟩
    · exact .inl (by simpa [hexagonTurn, norm_circlePoint] using h)
    · exact .inr ⟨π.symm i, by simpa [hexagonTurn] using h⟩

/-- The turn is free on the boundary of the hexagon times the disc. -/
theorem hexagonTurn_iterate_ne {π : Equiv.Perm (Fin 3)} {n k : ℕ} (hn : 0 < n)
    (hfree : ∀ k, 0 < k → k < n → ∀ i, (π ^ k) i ≠ i) (hk : 0 < k) (hkn : k < n)
    {p : (Fin 3 → ℝ) × ℂ} (hp : p ∈ chainModel) : (hexagonTurn π n)^[k] p ≠ p := fun h => by
  rw [hexagonTurn_iterate] at h
  obtain ⟨hw, hz⟩ := Prod.ext_iff.1 h
  rcases eq_or_ne p.2 0 with hz0 | hz0
  · rcases hp.2.2 with h1 | ⟨i, hi⟩
    · simp [hz0] at h1
    · have hwi : p.1 ((π ^ k) i) = p.1 i := congrFun hw i
      rcases hi with hi | hi
      · exact hfree k hk hkn i (eq_of_mem_chainHexagon hp.1 (.inl rfl) (hwi.trans hi) hi)
      · exact hfree k hk hkn i (eq_of_mem_chainHexagon hp.1 (.inr rfl) (hwi.trans hi) hi)
  · exact Nat.not_dvd_of_pos_of_lt hk hkn
      ((circlePoint_one_pow_eq_one_iff hn k).1 (mul_eq_right₀ hz0 |>.1 hz))

end NormalSurfaces
