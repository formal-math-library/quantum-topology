/-
Orbits of vectors under shears along two hyperbolic pairs.
-/
import Canon.Lemmas.TopologicalFour.HCobordism.Lattice.Shear

/-!
# Orbits under shears

Let `N` contain two orthogonal hyperbolic pairs.  Two vectors of `N` of equal square, each of
which pairs to `1` with some vector of even square in `N`, are carried one to the other by shears
inside `N`.  For a unimodular form these are the primitive vectors which are not characteristic.

The idea is that in an orbit the least nonzero value of `|B x (f i)|` divides every coordinate
of `x` along both pairs, and so can be brought down to `1`.
-/

noncomputable section

namespace TopologicalFour

variable {L ι : Type*} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L} {N : Submodule ℤ L}
  {e f : ι → L}

/-- The shear along `e i` with a given `a`. -/
theorem exists_mem_shearGroup_left (hB : B.IsSymm) (hp : HyperbolicPairs B e f) {i : ι} {a : L}
    (ha : a ∈ N) {q : ℤ} (he : B (e i) a = 0) (hf : B (f i) a = 0) (haa : B a a = 2 * q) :
    ∃ g ∈ shearGroup B N e f, ∀ x, g x = shearMap B (e i) a q x :=
  ⟨shear B (e i) a q hB (hp.left i i) he haa,
    Subgroup.subset_closure ⟨i, a, ha, q, he, hf, haa, .inl fun _ => rfl⟩, fun _ => rfl⟩

/-- The shear along `f i` with a given `a`. -/
theorem exists_mem_shearGroup_right (hB : B.IsSymm) (hp : HyperbolicPairs B e f) {i : ι} {a : L}
    (ha : a ∈ N) {q : ℤ} (he : B (e i) a = 0) (hf : B (f i) a = 0) (haa : B a a = 2 * q) :
    ∃ g ∈ shearGroup B N e f, ∀ x, g x = shearMap B (f i) a q x :=
  ⟨shear B (f i) a q hB (hp.right i i) hf haa,
    Subgroup.subset_closure ⟨i, a, ha, q, he, hf, haa, .inr fun _ => rfl⟩, fun _ => rfl⟩

namespace HyperbolicPairs

/-- The pairing of the second vector with the first. -/
theorem pair' (hp : HyperbolicPairs B e f) (hB : B.IsSymm) (i : ι) : B (f i) (e i) = 1 := by
  rw [hB.eq, hp.pair]

/-- Orthogonality of different pairs in the other order. -/
theorem orth' (hp : HyperbolicPairs B e f) (hB : B.IsSymm) {i j : ι} (h : i ≠ j) :
    B (f j) (e i) = 0 := by
  rw [hB.eq, hp.orth i j h]

end HyperbolicPairs

section Moves

variable (hB : B.IsSymm) (hp : HyperbolicPairs B e f) (he : ∀ k, e k ∈ N) (hf : ∀ k, f k ∈ N)
  {i j : ι} (hij : i ≠ j)
include hB hp he hf hij

omit hf in
/-- Adding a multiple of the `e j` coordinate to the `f i` coordinate. -/
theorem exists_move_left_left (t : ℤ) : ∃ g ∈ shearGroup B N e f, ∀ x,
    B (g x) (f i) = B x (f i) + t * B x (e j) ∧ B (g x) (e i) = B x (e i) ∧
      B (g x) (e j) = B x (e j) ∧ B (g x) (f j) = B x (f j) - t * B x (e i) := by
  obtain ⟨g, hg, hgx⟩ := exists_mem_shearGroup_left (N := N) (q := 0) hB hp (i := i)
    (a := t • e j) (N.smul_mem _ (he j)) (by simp [hp.left])
    (by simp [hp.orth' hB hij.symm]) (by simp [hp.left])
  refine ⟨g, hg, fun x => ?_⟩
  simp [hgx, shearMap_apply, hp.pair, hp.left, hp.orth i j hij, hp.orth j i hij.symm]
  ring

omit he in
/-- Adding a multiple of the `f j` coordinate to the `f i` coordinate. -/
theorem exists_move_left_right (t : ℤ) : ∃ g ∈ shearGroup B N e f, ∀ x,
    B (g x) (f i) = B x (f i) + t * B x (f j) ∧ B (g x) (e i) = B x (e i) ∧
      B (g x) (f j) = B x (f j) ∧ B (g x) (e j) = B x (e j) - t * B x (e i) := by
  obtain ⟨g, hg, hgx⟩ := exists_mem_shearGroup_left (N := N) (q := 0) hB hp (i := i)
    (a := t • f j) (N.smul_mem _ (hf j)) (by simp [hp.orth i j hij])
    (by simp [hp.right]) (by simp [hp.right])
  refine ⟨g, hg, fun x => ?_⟩
  simp [hgx, shearMap_apply, hp.pair, hp.left, hp.right, hp.orth i j hij, hp.pair' hB,
    hp.orth' hB hij]
  ring

omit he in
/-- Subtracting a multiple of the `f i` coordinate from the `e j` coordinate. -/
theorem exists_move_right_right (t : ℤ) : ∃ g ∈ shearGroup B N e f, ∀ x,
    B (g x) (f i) = B x (f i) ∧ B (g x) (f j) = B x (f j) ∧
      B (g x) (e i) = B x (e i) + t * B x (f j) ∧
      B (g x) (e j) = B x (e j) - t * B x (f i) := by
  obtain ⟨g, hg, hgx⟩ := exists_mem_shearGroup_right (N := N) (q := 0) hB hp (i := i)
    (a := t • f j) (N.smul_mem _ (hf j)) (by simp [hp.orth i j hij])
    (by simp [hp.right]) (by simp [hp.right])
  refine ⟨g, hg, fun x => ?_⟩
  simp [hgx, shearMap_apply, hp.right, hp.pair' hB, hp.orth' hB hij, hp.orth' hB hij.symm]
  ring

omit hf in
/-- Subtracting a multiple of the `f i` coordinate from the `f j` coordinate. -/
theorem exists_move_right_left (t : ℤ) : ∃ g ∈ shearGroup B N e f, ∀ x,
    B (g x) (f i) = B x (f i) ∧ B (g x) (e j) = B x (e j) ∧
      B (g x) (e i) = B x (e i) + t * B x (e j) ∧
      B (g x) (f j) = B x (f j) - t * B x (f i) := by
  obtain ⟨g, hg, hgx⟩ := exists_mem_shearGroup_right (N := N) (q := 0) hB hp (i := i)
    (a := t • e j) (N.smul_mem _ (he j)) (by simp [hp.left])
    (by simp [hp.orth' hB hij.symm]) (by simp [hp.left])
  refine ⟨g, hg, fun x => ?_⟩
  simp [hgx, shearMap_apply, hp.pair, hp.left, hp.right, hp.orth' hB hij.symm,
    hp.orth j i hij.symm, hp.pair' hB]
  ring

/-- If `|B x (f i)|` is the least nonzero one in its orbit, it divides the coordinates of `x`
along the two pairs. -/
theorem dvd_of_forall_natAbs_le {x : L} (h0 : B x (f i) ≠ 0)
    (hmin : ∀ g ∈ shearGroup B N e f, B (g x) (f i) ≠ 0 →
      (B x (f i)).natAbs ≤ (B (g x) (f i)).natAbs) :
    B x (f i) ∣ B x (e j) ∧ B x (f i) ∣ B x (f j) ∧ B x (f i) ∣ B x (e i) := by
  have step : ∀ y : L, B y (f i) = B x (f i) → (∀ g ∈ shearGroup B N e f, B (g y) (f i) ≠ 0 →
      (B x (f i)).natAbs ≤ (B (g y) (f i)).natAbs) →
      B x (f i) ∣ B y (e j) ∧ B x (f i) ∣ B y (f j) := by
    intro y hy hmin
    constructor
    · obtain ⟨g, hg, hgx⟩ := exists_move_right_right hB hp hf hij (B y (e j) / B x (f i))
      have hr : B (g y) (e j) = B y (e j) % B x (f i) := by
        rw [(hgx y).2.2.2, hy, Int.emod_def, mul_comm]
      by_contra h
      have hne : B y (e j) % B x (f i) ≠ 0 := fun h' => h (Int.dvd_of_emod_eq_zero h')
      have hlt := Int.emod_lt (B y (e j)) h0
      have hpos := Int.emod_nonneg (B y (e j)) h0
      obtain ⟨g', hg', hgx'⟩ := exists_move_left_left hB hp he hij
        (if 0 < B x (f i) then -1 else 1)
      have := hmin (g' * g) (mul_mem hg' hg)
      rw [LinearEquiv.mul_apply, (hgx' _).1, (hgx y).1, hy, hr] at this
      split_ifs at this <;> omega
    · obtain ⟨g, hg, hgx⟩ := exists_move_right_left hB hp he hij (B y (f j) / B x (f i))
      have hr : B (g y) (f j) = B y (f j) % B x (f i) := by
        rw [(hgx y).2.2.2, hy, Int.emod_def, mul_comm]
      by_contra h
      have hne : B y (f j) % B x (f i) ≠ 0 := fun h' => h (Int.dvd_of_emod_eq_zero h')
      have hlt := Int.emod_lt (B y (f j)) h0
      have hpos := Int.emod_nonneg (B y (f j)) h0
      obtain ⟨g', hg', hgx'⟩ := exists_move_left_right hB hp hf hij
        (if 0 < B x (f i) then -1 else 1)
      have := hmin (g' * g) (mul_mem hg' hg)
      rw [LinearEquiv.mul_apply, (hgx' _).1, (hgx y).1, hy, hr] at this
      split_ifs at this <;> omega
  obtain ⟨hd, hc⟩ := step x rfl hmin
  refine ⟨hd, hc, ?_⟩
  obtain ⟨g, hg, hgx⟩ := exists_move_right_right hB hp hf hij (B x (e j) / B x (f i))
  have hd0 : B (g x) (e j) = 0 := by
    rw [(hgx x).2.2.2, Int.ediv_mul_cancel hd, sub_self]
  obtain ⟨g', hg', hgx'⟩ := exists_move_left_left hB hp he hij 1
  have h1 : B ((g' * g) x) (f i) = B x (f i) := by
    rw [LinearEquiv.mul_apply, (hgx' _).1, hd0, (hgx x).1, mul_zero, add_zero]
  have h2 := (step ((g' * g) x) h1 fun k hk hne => by
    simpa [LinearEquiv.mul_apply] using hmin (k * (g' * g)) (mul_mem hk (mul_mem hg' hg))
      (by simpa [LinearEquiv.mul_apply] using hne)).2
  rw [LinearEquiv.mul_apply, (hgx' _).2.2.2, (hgx x).2.1, (hgx x).2.2.1, one_mul] at h2
  have h3 := (dvd_sub hc h2).sub (hc.mul_left (B x (e j) / B x (f i)))
  simpa using h3

/-- A vector which pairs to `1` with a vector of even square can be moved to have `f i`
coordinate `1`. -/
theorem exists_mem_shearGroup_apply_eq_one {v w : L} (hw : w ∈ N) (hvw : B v w = 1)
    (hww : Even (B w w)) : ∃ g ∈ shearGroup B N e f, B (g v) (f i) = 1 := by
  classical
  have hne : ∃ n, ∃ g ∈ shearGroup B N e f, B (g v) (f i) ≠ 0 ∧ (B (g v) (f i)).natAbs = n := by
    by_contra h
    push Not at h
    have key : ∀ g ∈ shearGroup B N e f, B (g v) (f i) = 0 := fun g hg => by
      by_contra h'
      exact h _ g hg h' rfl
    have hd : ∀ g ∈ shearGroup B N e f, B (g v) (e j) = 0 ∧ B (g v) (f j) = 0 := fun g hg => by
      obtain ⟨k, hk, hkx⟩ := exists_move_left_left hB hp he hij 1
      obtain ⟨k', hk', hkx'⟩ := exists_move_left_right hB hp hf hij 1
      have h₁ := key (k * g) (mul_mem hk hg)
      have h₂ := key (k' * g) (mul_mem hk' hg)
      rw [LinearEquiv.mul_apply, (hkx _).1, key g hg, one_mul, zero_add] at h₁
      rw [LinearEquiv.mul_apply, (hkx' _).1, key g hg, one_mul, zero_add] at h₂
      exact ⟨h₁, h₂⟩
    obtain ⟨k, hk, hkx⟩ := exists_move_left_left hB hp he hij 1
    have hb : B v (e i) = 0 := by
      have := (hd k hk).2
      rw [(hkx v).2.2.2, show B v (f j) = 0 from (hd 1 (one_mem _)).2] at this
      linarith
    obtain ⟨l, hl, hle, hlf, q, hq⟩ : ∃ l ∈ N, B (e j) l = 0 ∧ B (f j) l = 0 ∧
        ∃ q, B l l = 2 * q ∧ B v l = 1 := by
      obtain ⟨q, hq⟩ := hww
      refine ⟨w - B w (f j) • e j - B w (e j) • f j, N.sub_mem (N.sub_mem hw
        (N.smul_mem _ (he j))) (N.smul_mem _ (hf j)), ?_, ?_, q - B w (f j) * B w (e j), ?_, ?_⟩
      · simp [hp.left, hp.pair, hB.eq (e j) w]
      · simp [hp.right, hp.pair' hB, hB.eq (f j) w]
      · simp [hp.left, hp.right, hp.pair, hp.pair' hB, hB.eq (e j) w, hB.eq (f j) w, hq]
        ring
      · simp [show B v (e j) = 0 from (hd 1 (one_mem _)).1,
          show B v (f j) = 0 from (hd 1 (one_mem _)).2, hvw]
    obtain ⟨g, hg, hgx⟩ := exists_mem_shearGroup_left hB hp hl hle hlf hq.1
    have := (hd g hg).2
    simp [hgx, shearMap_apply, hq.2, hp.pair, show B v (e j) = 0 from (hd 1 (one_mem _)).1,
      show B v (f j) = 0 from (hd 1 (one_mem _)).2] at this
  obtain ⟨g₀, hg₀, hne₀, hn₀⟩ := Nat.find_spec hne
  have hmin : ∀ g ∈ shearGroup B N e f, B (g v) (f i) ≠ 0 →
      (B (g₀ v) (f i)).natAbs ≤ (B (g v) (f i)).natAbs := fun g hg h =>
    hn₀.symm ▸ Nat.find_min' hne ⟨g, hg, h, rfl⟩
  -- clear the second pair
  obtain ⟨hd, hc, -⟩ := dvd_of_forall_natAbs_le hB hp he hf hij (x := g₀ v) hne₀ fun g hg h => by
    simpa [LinearEquiv.mul_apply] using hmin (g * g₀) (mul_mem hg hg₀)
      (by simpa [LinearEquiv.mul_apply] using h)
  set α := B (g₀ v) (f i) with hα
  obtain ⟨g₁, hg₁, hgx₁⟩ := exists_move_right_right hB hp hf hij (B (g₀ v) (e j) / α)
  obtain ⟨g₂, hg₂, hgx₂⟩ := exists_move_right_left hB hp he hij (B (g₀ v) (f j) / α)
  set k := g₂ * g₁ * g₀ with hkdef
  have hk : k ∈ shearGroup B N e f := mul_mem (mul_mem hg₂ hg₁) hg₀
  have hxi : B (k v) (f i) = α := by simp [hkdef, (hgx₂ _).1, (hgx₁ _).1, hα]
  have hxe : B (k v) (e j) = 0 := by
    simp [hkdef, (hgx₂ _).2.1, (hgx₁ _).2.2.2, ← hα, Int.ediv_mul_cancel hd]
  have hxf : B (k v) (f j) = 0 := by
    simp [hkdef, (hgx₂ _).2.2.2, (hgx₁ _).2.1, (hgx₁ _).1, ← hα, Int.ediv_mul_cancel hc]
  have hmin' : ∀ y, (∃ g ∈ shearGroup B N e f, g v = y) → B y (f i) = α →
      α ∣ B y (f j) ∧ α ∣ B y (e i) := fun y hy hyα => by
    obtain ⟨g, hg, rfl⟩ := hy
    obtain ⟨-, h₁, h₂⟩ := dvd_of_forall_natAbs_le hB hp he hf hij (x := g v) (hyα ▸ hne₀) fun g' hg' h => by
      rw [hyα]
      simpa [LinearEquiv.mul_apply] using hmin (g' * g) (mul_mem hg' hg)
        (by simpa [LinearEquiv.mul_apply] using h)
    exact ⟨hyα ▸ h₁, hyα ▸ h₂⟩
  have hbe := (hmin' _ ⟨k, hk, rfl⟩ hxi).2
  -- shear by the rest of the dual vector
  have hkw : k w ∈ N := apply_mem_of_mem_shearGroup he hf hk hw
  have hpres := apply_apply_of_mem_shearGroup hB hp hk
  set l := k w - B (k w) (f i) • e i - B (k w) (e i) • f i - B (k w) (f j) • e j
    - B (k w) (e j) • f j with hl
  have hlN : l ∈ N := by
    exact N.sub_mem (N.sub_mem (N.sub_mem (N.sub_mem hkw (N.smul_mem _ (he i)))
      (N.smul_mem _ (hf i))) (N.smul_mem _ (he j))) (N.smul_mem _ (hf j))
  obtain ⟨q, hq⟩ := hww
  obtain ⟨g, hg, hgx⟩ := exists_mem_shearGroup_left hB hp hlN (i := j)
    (q := q - B (k w) (f i) * B (k w) (e i) - B (k w) (f j) * B (k w) (e j))
    (by simp [hl, hp.left, hp.pair, hp.orth j i hij.symm, hB.eq (e j) (k w)])
    (by simp [hl, hp.right, hp.pair' hB, hp.orth' hB hij, hB.eq (f j) (k w)])
    (by
      simp [hl, hp.left, hp.right, hp.pair, hp.pair' hB, hp.orth i j hij,
        hp.orth j i hij.symm, hp.orth' hB hij, hp.orth' hB hij.symm, hpres, hq,
        hB.eq (e j) (k w), hB.eq (f j) (k w), hB.eq (e i) (k w), hB.eq (f i) (k w)]
      ring)
  have hγ := hmin' (g (k v)) ⟨g * k, mul_mem hg hk, rfl⟩
    (by simp [hgx, shearMap_apply, hxe, hxi, hp.orth j i hij.symm])
  have hone : α ∣ 1 := by
    have h1 : α ∣ B (k v) l := by
      simpa [hgx, shearMap_apply, hxe, hxf, hp.pair] using hγ.1
    have h2 : B (k v) l = 1 - B (k w) (f i) * B (k v) (e i) - B (k w) (e i) * α := by
      simp [hl, hpres, hvw, hxi, hxe, hxf]
    rw [h2] at h1
    have := (h1.add (hbe.mul_left (B (k w) (f i)))).add (dvd_mul_left α (B (k w) (e i)))
    ring_nf at this
    exact this
  obtain ⟨g₃, hg₃, hgx₃⟩ := exists_move_right_left hB hp he hij (-α)
  obtain ⟨g₄, hg₄, hgx₄⟩ := exists_move_left_right hB hp hf hij (1 - α)
  refine ⟨g₄ * g₃ * k, mul_mem (mul_mem hg₄ hg₃) hk, ?_⟩
  rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hone) with h | h <;>
    simp [LinearEquiv.mul_apply, (hgx₄ _).1, (hgx₃ _).1, (hgx₃ _).2.2.2, hxi, hxf, h]

/-- **Eichler's orbit criterion.**  Two vectors of `N` of equal square, each pairing to `1` with a
vector of even square in `N`, lie in one orbit of the shears inside `N`. -/
theorem exists_mem_shearGroup_apply_eq {v v' w w' : L} (hv : v ∈ N) (hv' : v' ∈ N) (hw : w ∈ N)
    (hw' : w' ∈ N) (hvw : B v w = 1) (hvw' : B v' w' = 1) (hww : Even (B w w))
    (hww' : Even (B w' w')) (h : B v v = B v' v') :
    ∃ g ∈ shearGroup B N e f, g v = v' := by
  obtain ⟨k, hk, hx⟩ := exists_mem_shearGroup_apply_eq_one hB hp he hf hij hw hvw hww
  obtain ⟨k', hk', hx'⟩ := exists_mem_shearGroup_apply_eq_one hB hp he hf hij hw' hvw' hww'
  have hxN := apply_mem_of_mem_shearGroup he hf hk hv
  have hx'N := apply_mem_of_mem_shearGroup he hf hk' hv'
  have hn := apply_apply_of_mem_shearGroup hB hp hk v v
  have hn' := apply_apply_of_mem_shearGroup hB hp hk' v' v'
  set x := k v
  set x' := k' v'
  set p := x - e i - B x (e i) • f i with hpd
  set p' := x' - e i - B x' (e i) • f i with hpd'
  have hpN : p ∈ N := N.sub_mem (N.sub_mem hxN (he i)) (N.smul_mem _ (hf i))
  have hp'N : p' ∈ N := N.sub_mem (N.sub_mem hx'N (he i)) (N.smul_mem _ (hf i))
  set q := B v v - B x (e i) - B x' (e i) - B p p' with hqd
  obtain ⟨g, hg, hgx⟩ := exists_mem_shearGroup_right hB hp (N.sub_mem hpN hp'N) (i := i) (q := q)
    (by simp [hpd, hpd', hp.left, hp.pair, hB.eq (e i) x, hB.eq (e i) x'])
    (by simp [hpd, hpd', hp.right, hp.pair' hB, hB.eq (f i) x, hB.eq (f i) x', hx, hx'])
    (by
      simp [hqd, hpd, hpd', hp.left, hp.right, hp.pair, hp.pair' hB, hx, hx', hn, hn', h,
        hB.eq (e i) x, hB.eq (e i) x', hB.eq (f i) x, hB.eq (f i) x', hB.eq x' x]
      ring)
  refine ⟨k'⁻¹ * g * k, mul_mem (mul_mem (inv_mem hk') hg) hk, ?_⟩
  have hgx' : g x = x' := by
    have hc : B (g x) (g x) = B x' x' := by
      rw [apply_apply_of_mem_shearGroup hB hp hg, hn, hn', h]
    have hform : g x = x' + (B x (p - p') + B x (e i) - B x' (e i) - q) • f i := by
      rw [hgx, shearMap_apply, hx, hpd, hpd']
      module
    have hf' : B x' (f i) = 1 := hx'
    rw [hform] at hc
    simp [hp.right, hf', hB.eq (f i) x', hn'] at hc
    rw [hform, show B x (p - p') + B x (e i) - B x' (e i) - q = 0 by
      simp only [map_sub]; linarith]
    simp
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  exact (LinearEquiv.symm_apply_eq k').2 hgx'

end Moves

end TopologicalFour
