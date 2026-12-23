import Canon.Lemmas.Soergel.SymmetricValues
import Canon.Soergel.DotSlidingRelations
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Twisted dot-sliding relations in a ring

The complete homogeneous polynomials in two and in three commuting elements of a ring, their
divided-difference identities, and consequences of the relations `Soergel.IsTwistedAction`: two
systems of elements with these relations that commute with each other in the graded sense combine
into one (`Soergel.IsTwistedAction.mul`).

## Main definitions

* `Soergel.hThree`: the complete homogeneous polynomial in three elements.
* `Soergel.linkCorrection`: one such correction for each cycle, from chosen points of them.
* `Soergel.cycleCorrection`: the correction that turns `u k` into a homotopy whose commutator with
  `d` is `k * x r ^ (k - 1) * ∑ i, ξ i` when `σ` is a single cycle through `r`.
-/

namespace Soergel

section Sums

variable {A : Type*} [Ring A]

/-- The complete homogeneous polynomial of degree `k - 2` in three commuting elements; it is zero
for `k ≤ 1`. -/
def hThree : ℕ → A → A → A → A
  | 0, _, _, _ => 0
  | k + 1, x, y, z => hTwo k y z + x * hThree k x y z

@[simp] theorem hTwo_zero (x y : A) : hTwo 0 x y = 0 := by simp [hTwo]

@[simp] theorem hTwo_one (x y : A) : hTwo 1 x y = 1 := by simp [hTwo]

theorem hTwo_two (x y : A) : hTwo 2 x y = y + x := by simp [hTwo, Finset.sum_range_succ]

theorem hTwo_succ (k : ℕ) (x y : A) : hTwo (k + 1) x y = y ^ k + x * hTwo k x y := by
  rw [hTwo, Finset.sum_range_succ', hTwo, Finset.mul_sum, add_comm, pow_zero, one_mul]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [pow_succ', mul_assoc]
  congr 3
  omega

theorem hTwo_self (k : ℕ) (x : A) : hTwo k x x = k * x ^ (k - 1) :=
  geom_sum₂_self x k

theorem hTwo_comm {x y : A} (h : Commute x y) (k : ℕ) : hTwo k x y = hTwo k y x :=
  h.geom_sum₂_comm k

theorem hTwo_mul_sub {x y : A} (h : Commute x y) (k : ℕ) :
    hTwo k x y * (x - y) = x ^ k - y ^ k :=
  h.geom_sum₂_mul k

theorem map_hTwo {B F : Type*} [Ring B] [FunLike F A B] [RingHomClass F A B] (f : F) (k : ℕ)
    (x y : A) : f (hTwo k x y) = hTwo k (f x) (f y) := by
  simp [hTwo, map_sum]

theorem map_hThree {B F : Type*} [Ring B] [FunLike F A B] [RingHomClass F A B] (f : F) (k : ℕ)
    (x y z : A) : f (hThree k x y z) = hThree k (f x) (f y) (f z) := by
  induction k with
  | zero => simp [hThree]
  | succ k ih => simp [hThree, map_hTwo, ih]

@[simp] theorem hThree_one (x y z : A) : hThree 1 x y z = 0 := by simp [hThree]

theorem hThree_two (x y z : A) : hThree 2 x y z = 1 := by simp [hThree]

theorem commute_hTwo {a x y : A} (hx : Commute a x) (hy : Commute a y) (k : ℕ) :
    Commute a (hTwo k x y) :=
  Commute.sum_right _ _ _ fun p _ => (hx.pow_right p).mul_right (hy.pow_right _)

theorem commute_hThree {a x y z : A} (hx : Commute a x) (hy : Commute a y) (hz : Commute a z) :
    ∀ k : ℕ, Commute a (hThree k x y z)
  | 0 => by simp [hThree]
  | k + 1 => (commute_hTwo hy hz k).add_right (hx.mul_right (commute_hThree hx hy hz k))

end Sums

section Identities

theorem hThree_identities {R : Type*} [CommRing R] (x y z : R) :
    ∀ k : ℕ, hThree k x y z * (y - z) = hTwo k x y - hTwo k x z ∧
      hThree k x y z * (x - y) = hTwo k x z - hTwo k y z
  | 0 => by simp [hThree]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := hThree_identities x y z k
    have h := hTwo_mul_sub (Commute.all y z) k
    rw [hThree, hTwo_succ k x y, hTwo_succ k x z, hTwo_succ k y z]
    constructor
    · linear_combination x * h1 + h
    · linear_combination x * h2

variable {A : Type*} [Ring A] {x y z : A}

/-- The two divided-difference identities for three pairwise commuting elements. -/
theorem hThree_mul (hxy : Commute x y) (hxz : Commute x z) (hyz : Commute y z) (k : ℕ) :
    hThree k x y z * (y - z) = hTwo k x y - hTwo k x z ∧
      hThree k x y z * (x - y) = hTwo k x z - hTwo k y z := by
  have hcomm : ∀ a ∈ ({x, y, z} : Set A), ∀ b ∈ ({x, y, z} : Set A), a * b = b * a := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) <;>
      first | rfl | exact hxy.eq | exact hxy.eq.symm | exact hxz.eq | exact hxz.eq.symm |
        exact hyz.eq | exact hyz.eq.symm
  have hc := Subring.isMulCommutative_closure hcomm
  let : CommRing (Subring.closure ({x, y, z} : Set A)) :=
    { (inferInstance : Ring (Subring.closure ({x, y, z} : Set A))) with
      mul_comm := fun a b => hc.is_comm.comm a b }
  obtain ⟨h1, h2⟩ := hThree_identities
    (R := Subring.closure ({x, y, z} : Set A))
    ⟨x, Subring.subset_closure (by simp)⟩ ⟨y, Subring.subset_closure (by simp)⟩
    ⟨z, Subring.subset_closure (by simp)⟩ k
  have g1 := congrArg (Subring.closure ({x, y, z} : Set A)).subtype h1
  have g2 := congrArg (Subring.closure ({x, y, z} : Set A)).subtype h2
  simp only [map_mul, map_sub, map_hThree, map_hTwo] at g1 g2
  exact ⟨g1, g2⟩

/-- The third divided-difference identity. -/
theorem hThree_mul_sub (hxy : Commute x y) (hxz : Commute x z) (hyz : Commute y z) (k : ℕ) :
    hThree k x y z * (x - z) = hTwo k x y - hTwo k y z := by
  obtain ⟨h1, h2⟩ := hThree_mul hxy hxz hyz k
  rw [show x - z = (x - y) + (y - z) by abel, mul_add, h1, h2]
  abel

end Identities

section Relations

variable {ι A B : Type*} [Fintype ι] [Ring A] [Ring B]

namespace IsTwistedAction

variable {σ τ : Equiv.Perm ι} {x y z : ι → A} {d d' : A} {ξ η : ι → A} {u u' : ℕ → A} {N : ℕ∞}

/-- The power sums of the two families agree. -/
theorem sum_pow (h : IsTwistedAction σ x y d ξ u
    (fun _ => ⊤) N) (k : ℕ) : ∑ i, x i ^ k = ∑ i, y i ^ k := by
  obtain ⟨φ, hφ⟩ := exists_ringHom_X h.x_x
  obtain ⟨ψ, hψ⟩ := exists_ringHom_X h.y_y
  simpa [MvPolynomial.psum, hφ, hψ] using
    h.map_symmetric φ ψ hφ hψ _ (MvPolynomial.psum_isSymmetric ι ℤ k)

/-- A ring homomorphism preserves the relations. -/
theorem map (f : A →+* B)
    (h : IsTwistedAction σ x y d ξ u (fun _ => ⊤) N) :
    IsTwistedAction σ (fun i => f (x i)) (fun i => f (y i)) (f d) (fun i => f (ξ i))
      (fun k => f (u k)) (fun _ => ⊤) N where
  x_x i j := (h.x_x i j).map f
  y_y i j := (h.y_y i j).map f
  x_y i j := (h.x_y i j).map f
  map_symmetric φ ψ hφ hψ p hp := by
    obtain ⟨φ', hφ'⟩ := exists_ringHom_X h.x_x
    obtain ⟨ψ', hψ'⟩ := exists_ringHom_X h.y_y
    rw [ringHom_eq_of_X (φ := φ) (ψ := f.comp φ') fun i => by simp [hφ, hφ'],
      ringHom_eq_of_X (φ := ψ) (ψ := f.comp ψ') fun i => by simp [hψ, hψ']]
    exact congrArg f (h.map_symmetric φ' ψ' hφ' hψ' p hp)
  x_d i := (h.x_d i).map f
  y_d i := (h.y_d i).map f
  x_ξ i j := (h.x_ξ i j).map f
  y_ξ i j := (h.y_ξ i j).map f
  x_u i k := (h.x_u i k).map f
  y_u i k := (h.y_u i k).map f
  u_u k l := (h.u_u k l).map f
  u_ξ k i := (h.u_ξ k i).map f
  d_d := by rw [← map_mul, h.d_d, map_zero]
  ξ_sq i := by rw [← map_mul, h.ξ_sq, map_zero]
  ξ_ξ i j := by rw [← map_mul, h.ξ_ξ i j, map_neg, map_mul]
  d_ξ i := by rw [← map_mul, ← map_mul, ← map_add, h.d_ξ, map_sub]
  u_zero := by rw [h.u_zero, map_zero]
  u_eq_zero k hk := by rw [h.u_eq_zero k hk, map_zero]
  x_deg := fun _ => trivial
  y_deg := fun _ => trivial
  d_deg := trivial
  ξ_deg := fun _ => trivial
  u_deg := fun _ => trivial
  d_u k hk := by
    rw [← map_mul, ← map_mul, ← map_sub, h.d_u k hk, map_sum]
    simp only [map_mul, map_hTwo]

/-- Elements whose images under an injective ring homomorphism satisfy the relations satisfy
them. -/
theorem of_map {F : Type*} [FunLike F A B] [RingHomClass F A B] (f : F)
    (hf : Function.Injective f)
    (h : IsTwistedAction σ (fun i => f (x i)) (fun i => f (y i)) (f d) (fun i => f (ξ i))
      (fun k => f (u k)) (fun _ => ⊤) N) :
    IsTwistedAction σ x y d ξ u (fun _ => ⊤) N where
  x_x i j := Commute.of_map hf (h.x_x i j)
  y_y i j := Commute.of_map hf (h.y_y i j)
  x_y i j := Commute.of_map hf (h.x_y i j)
  map_symmetric φ ψ hφ hψ p hp := hf (h.map_symmetric ((RingHomClass.toRingHom f).comp φ)
    ((RingHomClass.toRingHom f).comp ψ) (fun i => congrArg f (hφ i)) (fun i => congrArg f (hψ i))
    p hp)
  x_d i := Commute.of_map hf (h.x_d i)
  y_d i := Commute.of_map hf (h.y_d i)
  x_ξ i j := Commute.of_map hf (h.x_ξ i j)
  y_ξ i j := Commute.of_map hf (h.y_ξ i j)
  x_u i k := Commute.of_map hf (h.x_u i k)
  y_u i k := Commute.of_map hf (h.y_u i k)
  u_u k l := Commute.of_map hf (h.u_u k l)
  u_ξ k i := Commute.of_map hf (h.u_ξ k i)
  d_d := hf (by rw [map_mul, map_zero]; exact h.d_d)
  ξ_sq i := hf (by rw [map_mul, map_zero]; exact h.ξ_sq i)
  ξ_ξ i j := hf (by rw [map_mul, map_neg, map_mul]; exact h.ξ_ξ i j)
  d_ξ i := hf (by rw [map_add, map_mul, map_mul, map_sub]; exact h.d_ξ i)
  u_zero := hf (by rw [map_zero]; exact h.u_zero)
  u_eq_zero k hk := hf (by rw [map_zero]; exact h.u_eq_zero k hk)
  x_deg := fun _ => trivial
  y_deg := fun _ => trivial
  d_deg := trivial
  ξ_deg := fun _ => trivial
  u_deg := fun _ => trivial
  d_u k hk := hf (by
    simp only [map_sub, map_mul, map_sum, map_hTwo]
    exact h.d_u k hk)

/-- Replacing `d` and the `ξ i` by their products with an involution that commutes with them
keeps the relations. -/
theorem mulSign {s : A} (h : IsTwistedAction σ x y d ξ u (fun _ => ⊤) N) (hs : s * s = 1)
    (hx : ∀ i, Commute s (x i)) (hy : ∀ i, Commute s (y i)) (hd : Commute s d)
    (hξ : ∀ i, Commute s (ξ i)) (hu : ∀ k, Commute s (u k)) :
    IsTwistedAction σ x y (s * d) (fun i => s * ξ i) u (fun _ => ⊤) N where
  x_x := h.x_x
  y_y := h.y_y
  x_y := h.x_y
  map_symmetric := h.map_symmetric
  x_d i := (hx i).symm.mul_right (h.x_d i)
  y_d i := (hy i).symm.mul_right (h.y_d i)
  x_ξ i j := (hx i).symm.mul_right (h.x_ξ i j)
  y_ξ i j := (hy i).symm.mul_right (h.y_ξ i j)
  x_u := h.x_u
  y_u := h.y_u
  u_u := h.u_u
  u_ξ k i := (hu k).symm.mul_right (h.u_ξ k i)
  d_d := by rw [hd.symm.mul_mul_mul_comm, hs, h.d_d, one_mul]
  ξ_sq i := by rw [(hξ i).symm.mul_mul_mul_comm, hs, h.ξ_sq, one_mul]
  ξ_ξ i j := by
    rw [(hξ i).symm.mul_mul_mul_comm, (hξ j).symm.mul_mul_mul_comm, hs, one_mul, one_mul]
    exact h.ξ_ξ i j
  d_ξ i := by
    rw [hd.symm.mul_mul_mul_comm, (hξ i).symm.mul_mul_mul_comm, hs, one_mul, one_mul]
    exact h.d_ξ i
  u_zero := h.u_zero
  u_eq_zero := h.u_eq_zero
  x_deg := fun _ => trivial
  y_deg := fun _ => trivial
  d_deg := trivial
  ξ_deg := fun _ => trivial
  u_deg := fun _ => trivial
  d_u k hk := by
    rw [mul_assoc, ← mul_assoc (u k) s d, (hu k).symm.eq, mul_assoc s (u k), ← mul_sub, h.d_u k hk,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, (commute_hTwo (hx i) (hy (σ i)) k).eq, mul_assoc]

/-- An element that commutes with `b` commutes with `b` cut off by a condition. -/
theorem commute_ite_zero {a b : A} {c : Prop} [Decidable c] (h : Commute a b) :
    Commute a (if c then b else 0) := by
  split_ifs
  exacts [h, Commute.zero_right a]

/-- Two systems of the relations, of which the second starts where the first ends and which
commute in the graded sense, combine into a system for the composite permutation, with the
same bound on the higher homotopies. -/
theorem mul (h : IsTwistedAction σ x y d ξ u
    (fun _ => ⊤) N) (h' : IsTwistedAction τ y z d' η u' (fun _ => ⊤) N)
    (hxz : ∀ i j, Commute (x i) (z j))
    (hxd : ∀ i, Commute (x i) d') (hzd : ∀ i, Commute (z i) d)
    (hxη : ∀ i j, Commute (x i) (η j)) (hzξ : ∀ i j, Commute (z i) (ξ j))
    (hxu : ∀ i k, Commute (x i) (u' k)) (hzu : ∀ i k, Commute (z i) (u k))
    (huu : ∀ k l, Commute (u k) (u' l)) (hdu : ∀ k, Commute d (u' k))
    (hud : ∀ k, Commute (u k) d') (hξu : ∀ i k, Commute (ξ i) (u' k))
    (huη : ∀ k i, Commute (u k) (η i))
    (hdd : d * d' = -(d' * d)) (hdη : ∀ j, d * η j = -(η j * d))
    (hξd : ∀ i, ξ i * d' = -(d' * ξ i)) (hξη : ∀ i j, ξ i * η j = -(η j * ξ i)) :
    IsTwistedAction (τ * σ) x z (d + d') (fun i => ξ i + η (σ i))
      (fun k => if (k : ℕ∞) ≤ N then u k + u' k +
        ∑ i, hThree k (x i) (y (σ i)) (z (τ (σ i))) * (ξ i * η (σ i)) else 0) (fun _ => ⊤) N := by
  have hyz := fun i j => h'.x_y i j
  have hH : ∀ (a : A) (k : ℕ) (i : ι), (∀ j, Commute a (x j)) → (∀ j, Commute a (y j)) →
      (∀ j, Commute a (z j)) → Commute a (hThree k (x i) (y (σ i)) (z (τ (σ i)))) :=
    fun a k i ha hb hc => commute_hThree (ha i) (hb _) (hc _) k
  have hPξ : ∀ i l, Commute (ξ i * η (σ i)) (ξ l) := by
    intro i l
    change ξ i * η (σ i) * ξ l = ξ l * (ξ i * η (σ i))
    rw [mul_assoc, show η (σ i) * ξ l = -(ξ l * η (σ i)) by rw [hξη, neg_neg]]
    rw [mul_neg, ← mul_assoc, ← mul_assoc, h.ξ_ξ i l, neg_mul, neg_neg]
  have hPη : ∀ i j, Commute (ξ i * η (σ i)) (η j) := by
    intro i j
    change ξ i * η (σ i) * η j = η j * (ξ i * η (σ i))
    rw [mul_assoc, h'.ξ_ξ, mul_neg, ← mul_assoc, ← mul_assoc, hξη i j, neg_mul, neg_neg]
  have hPu : ∀ i k, Commute (ξ i * η (σ i)) (u k) :=
    fun i k => (h.u_ξ k i).symm.mul_left (huη k _).symm
  have hPu' : ∀ i k, Commute (ξ i * η (σ i)) (u' k) :=
    fun i k => (hξu i k).mul_left (h'.u_ξ k _).symm
  have hPH : ∀ (k : ℕ) (i j : ι),
      Commute (ξ i * η (σ i)) (hThree k (x j) (y (σ j)) (z (τ (σ j)))) := fun k i j =>
    (hH _ k j (fun l => (h.x_ξ l i).symm) (fun l => (h.y_ξ l i).symm)
      (fun l => (hzξ l i).symm)).mul_left
    (hH _ k j (fun l => (hxη l _).symm) (fun l => (h'.x_ξ l _).symm)
      (fun l => (h'.y_ξ l _).symm))
  refine
    { x_x := h.x_x
      y_y := h'.y_y
      x_y := hxz
      map_symmetric := fun φ ψ hφ hψ p hp => by
        obtain ⟨μ, hμ⟩ := exists_ringHom_X h.y_y
        exact (h.map_symmetric φ μ hφ hμ p hp).trans (h'.map_symmetric μ ψ hμ hψ p hp)
      x_d := fun i => (h.x_d i).add_right (hxd i)
      y_d := fun i => (hzd i).add_right (h'.y_d i)
      x_ξ := fun i j => (h.x_ξ i j).add_right (hxη i _)
      y_ξ := fun i j => (hzξ i j).add_right (h'.y_ξ i _)
      x_u := fun i k => commute_ite_zero <| ((h.x_u i k).add_right (hxu i k)).add_right
        (Commute.sum_right _ _ _ fun l _ => (hH _ k l (h.x_x i) (h.x_y i) (hxz i)).mul_right
          ((h.x_ξ i l).mul_right (hxη i _)))
      y_u := fun i k => commute_ite_zero <| ((hzu i k).add_right (h'.y_u i k)).add_right
        (Commute.sum_right _ _ _ fun l _ => (hH _ k l (fun j => (hxz j i).symm)
          (fun j => (hyz j i).symm) (h'.y_y i)).mul_right ((hzξ i l).mul_right (h'.y_ξ i _)))
      u_u := fun k l => commute_ite_zero (commute_ite_zero ?_).symm
      u_ξ := fun k i => (commute_ite_zero (Commute.symm ?_)).symm
      d_d := ?_
      ξ_sq := fun i => ?_
      ξ_ξ := fun i j => ?_
      d_ξ := fun i => ?_
      u_zero := by simp [h.u_zero, h'.u_zero, hThree]
      u_eq_zero := fun k hk => if_neg (not_le.mpr hk)
      x_deg := fun _ => trivial
      y_deg := fun _ => trivial
      d_deg := trivial
      ξ_deg := fun _ => trivial
      u_deg := fun _ => trivial
      d_u := fun k hk => ?_ }
  · have hu : ∀ (m : ℕ) (i : ι) (k : ℕ),
        Commute (u k + u' k) (hThree m (x i) (y (σ i)) (z (τ (σ i))) * (ξ i * η (σ i))) :=
      fun m i k => ((hH _ m i (fun j => (h.x_u j k).symm) (fun j => (h.y_u j k).symm)
        (fun j => (hzu j k).symm)).mul_right (hPu i k).symm).add_left
        ((hH _ m i (fun j => (hxu j k).symm) (fun j => (h'.x_u j k).symm)
          (fun j => (h'.y_u j k).symm)).mul_right (hPu' i k).symm)
    refine Commute.symm <| (((h.u_u k l).add_left (huu l k).symm).add_right
      ((huu k l).add_left (h'.u_u k l))).add_right
      (Commute.sum_right _ _ _ fun i _ => hu l i k) |>.add_left
      (Commute.sum_left _ _ _ fun i _ => (hu k i l).symm.add_right
        (Commute.sum_right _ _ _ fun j _ => ?_))
    refine ((hH _ l j ?_ ?_ ?_).mul_left (hPH l i j)).mul_right
      (((hPH k j i).symm).mul_left ((hPξ i j).mul_right (hPη i _)))
    · exact fun m => (hH (x m) k i (h.x_x m) (h.x_y m) (hxz m)).symm
    · exact fun m => (hH (y m) k i (fun a => (h.x_y a m).symm) (h.y_y m) (hyz m)).symm
    · exact fun m => (hH (z m) k i (fun a => (hxz a m).symm) (fun a => (hyz a m).symm)
        (h'.y_y m)).symm
  · refine (((h.u_ξ k i).add_left (hξu i k).symm).add_right
      ((huη k _).add_left (h'.u_ξ k _))).add_left (Commute.sum_left _ _ _ fun j _ => ?_)
    refine Commute.mul_left ?_ ((hPξ j i).add_right (hPη j _))
    exact ((hH _ k j (fun l => (h.x_ξ l i).symm) (fun l => (h.y_ξ l i).symm)
      (fun l => (hzξ l i).symm)).add_left (hH _ k j (fun l => (hxη l _).symm)
      (fun l => (h'.x_ξ l _).symm) (fun l => (h'.y_ξ l _).symm))).symm
  · rw [add_mul, mul_add, mul_add, h.d_d, h'.d_d, hdd]
    abel
  · rw [add_mul, mul_add, mul_add, h.ξ_sq, h'.ξ_sq, hξη]
    abel
  · rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, h.ξ_ξ i j, h'.ξ_ξ (σ i) (σ j),
      hξη i (σ j), hξη j (σ i)]
    abel
  · have e : (d + d') * (ξ i + η (σ i)) + (ξ i + η (σ i)) * (d + d') =
        (d * ξ i + ξ i * d) + (d' * η (σ i) + η (σ i) * d') +
          ((d * η (σ i) + η (σ i) * d) + (ξ i * d' + d' * ξ i)) := by
      noncomm_ring
    rw [e, h.d_ξ, h'.d_ξ, hdη, hξd, Equiv.Perm.mul_apply]
    abel
  · have hP : ∀ i, (d + d') * (ξ i * η (σ i)) - ξ i * η (σ i) * (d + d') =
        (x i - y (σ i)) * η (σ i) - (y (σ i) - z (τ (σ i))) * ξ i := by
      intro i
      have e1 : d * (ξ i * η (σ i)) - ξ i * η (σ i) * d =
          (d * ξ i + ξ i * d) * η (σ i) - ξ i * (d * η (σ i) + η (σ i) * d) := by
        noncomm_ring
      have e2 : d' * (ξ i * η (σ i)) - ξ i * η (σ i) * d' =
          (ξ i * d' + d' * ξ i) * η (σ i) - ξ i * (d' * η (σ i) + η (σ i) * d') := by
        noncomm_ring
      rw [add_mul, mul_add, add_sub_add_comm, e1, e2, h.d_ξ, h'.d_ξ, hdη, hξd]
      have hc : ξ i * (y (σ i) - z (τ (σ i))) = (y (σ i) - z (τ (σ i))) * ξ i :=
        ((h.y_ξ (σ i) i).symm.sub_right (hzξ (τ (σ i)) i).symm).eq
      rw [hc]
      noncomm_ring
    have e0 : (d + d') * (u k + u' k) - (u k + u' k) * (d + d') =
        (d * u k - u k * d) + (d' * u' k - u' k * d') +
          ((d * u' k - u' k * d) + (d' * u k - u k * d')) := by
      noncomm_ring
    simp only [if_pos hk]
    rw [mul_add (d + d') (u k + u' k), add_mul (u k + u' k), add_sub_add_comm, e0, h.d_u k hk, h'.d_u k hk, (hdu k).eq, (hud k).eq, sub_self,
      sub_self, add_zero, add_zero, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Equiv.sum_comp σ (fun j => hTwo k (y j) (z (τ j)) * η j), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : Commute (d + d') (hThree k (x i) (y (σ i)) (z (τ (σ i)))) :=
      (hH _ k i (fun j => (h.x_d j).symm) (fun j => (h.y_d j).symm)
        (fun j => (hzd j).symm)).add_left
      (hH _ k i (fun j => (hxd j).symm) (fun j => (h'.x_d j).symm) (fun j => (h'.y_d j).symm))
    obtain ⟨g1, g2⟩ := hThree_mul (h.x_y i (σ i)) (hxz i (τ (σ i))) (hyz (σ i) (τ (σ i))) k
    rw [← mul_assoc (d + d'), hc.eq, mul_assoc, mul_assoc, ← mul_sub, hP, mul_sub, ← mul_assoc,
      ← mul_assoc, g1, g2, Equiv.Perm.mul_apply]
    noncomm_ring

end IsTwistedAction

end Relations

section Correction

variable {ι A : Type*} [Fintype ι] [Ring A]

/-- For a permutation `σ` and a base point `r`, with `q m = (σ ^ m) r` and `N` the number of
points: the sum over `m < N - 1` of
`hThree k (x r) (x (q m)) (x (q (m + 1))) * (ξ (q m) * ∑ l ∈ Ioo m N, ξ (q l))`. -/
def cycleCorrection (σ : Equiv.Perm ι) (x ξ : ι → A) (r : ι) (k : ℕ) : A :=
  ∑ m ∈ Finset.range (Fintype.card ι - 1),
    hThree k (x r) (x ((σ ^ m) r)) (x ((σ ^ (m + 1)) r)) *
      (ξ ((σ ^ m) r) * ∑ l ∈ Finset.Ico (m + 1) (Fintype.card ι), ξ ((σ ^ l) r))

variable {σ : Equiv.Perm ι} {x : ι → A} {d : A} {ξ : ι → A} {u : ℕ → A} {N : ℕ∞} {r : ι}

theorem commute_cycleCorrection {a : A}
    (hx : ∀ i, Commute a (x i)) (hP : ∀ i j, Commute a (ξ i * ξ j)) (k : ℕ) :
    Commute a (cycleCorrection σ x ξ r k) :=
  Commute.sum_right _ _ _ fun m _ =>
    (commute_hThree (hx _) (hx _) (hx _) k).mul_right (by
      rw [Finset.mul_sum]
      exact Commute.sum_right _ _ _ fun l _ => hP _ _)

/-- A product of two of the `ξ i` commutes with each of them. -/
theorem IsTwistedAction.commute_ξ_mul_ξ {y : ι → A} (h : IsTwistedAction σ x y d ξ u (fun _ => ⊤) N)
    (l i j : ι) : Commute (ξ l) (ξ i * ξ j) := by
  change ξ l * (ξ i * ξ j) = ξ i * ξ j * ξ l
  rw [← mul_assoc, h.ξ_ξ l i, neg_mul, mul_assoc, h.ξ_ξ l j, mul_neg, neg_neg, mul_assoc]

theorem IsTwistedAction.commute_ξ_cycleCorrection (h : IsTwistedAction σ x x d ξ u
    (fun _ => ⊤) N) (l : ι)
    (k : ℕ) : Commute (ξ l) (cycleCorrection σ x ξ r k) :=
  commute_cycleCorrection (fun i => (h.x_ξ i l).symm) (fun i j => h.commute_ξ_mul_ξ l i j) k

theorem IsTwistedAction.commute_x_cycleCorrection (h : IsTwistedAction σ x x d ξ u
    (fun _ => ⊤) N) (l : ι)
    (k : ℕ) : Commute (x l) (cycleCorrection σ x ξ r k) :=
  commute_cycleCorrection (h.x_x l) (fun i j => (h.x_ξ l i).mul_right (h.x_ξ l j)) k

/-- The corrected homotopies commute with one another. -/
theorem IsTwistedAction.commute_add_cycleCorrection (h : IsTwistedAction σ x x d ξ u (fun _ => ⊤) ⊤)
    (k l : ℕ) :
    Commute (u k + cycleCorrection σ x ξ r k) (u l + cycleCorrection σ x ξ r l) := by
  have hu : ∀ a b, Commute (u a) (cycleCorrection σ x ξ r b) := fun a b =>
    commute_cycleCorrection (fun i => (h.x_u i a).symm)
      (fun i j => (h.u_ξ a i).mul_right (h.u_ξ a j)) b
  refine ((h.u_u k l).add_right (hu k l)).add_left ((hu l k).symm.add_right ?_)
  refine commute_cycleCorrection (fun i => (h.commute_x_cycleCorrection i k).symm) ?_ l
  exact fun i j => (h.commute_ξ_cycleCorrection i k).symm.mul_right
    (h.commute_ξ_cycleCorrection j k).symm

/-- When `σ` is a single cycle through `r` and the graded commutators of `d` with the `ξ i` are
those of the dot-sliding relations, that of `d` with the correction is `k * x r ^ (k - 1) * ∑ i, ξ i`
less the sum of `hTwo k (x i) (x (σ i)) * ξ i`. Nothing is assumed on the products of the `ξ i`. -/
theorem mul_cycleCorrection_sub (hx : ∀ i j, Commute (x i) (x j))
    (hxd : ∀ i, Commute (x i) d) (hxξ : ∀ i j, Commute (x i) (ξ j))
    (hdξ : ∀ i, d * ξ i + ξ i * d = x i - x (σ i)) (hσ : ∀ i, σ.SameCycle r i) (k : ℕ) :
    d * cycleCorrection σ x ξ r k - cycleCorrection σ x ξ r k * d =
      (k * x r ^ (k - 1)) * ∑ i, ξ i - ∑ i, hTwo k (x i) (x (σ i)) * ξ i := by
  set N := Fintype.card ι
  set q : ℕ → ι := fun m => (σ ^ m) r with hq
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨r⟩
  have hc : σ.IsCycleOn ((Finset.univ : Finset ι) : Set ι) :=
    ⟨by simp, fun a _ b _ => (hσ a).symm.trans (hσ b)⟩
  have hqN : q N = r := hc.pow_card_apply (Finset.mem_univ r)
  have hq0 : q 0 = r := rfl
  have hqs : ∀ m, σ (q m) = q (m + 1) := fun m => by
    simp [hq, pow_succ']
  have hsum : ∀ g : ι → A, ∑ i, g i = ∑ m ∈ Finset.range N, g (q m) := fun g => by
    refine (Finset.sum_bij (fun m _ => q m) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)).symm
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      have := (hc.pow_apply_eq_pow_apply (Finset.mem_univ r)).mp hab
      exact this.eq_of_lt_of_lt ha hb
    · intro b _
      obtain ⟨m, hm, hmb⟩ := hc.exists_pow_eq (Finset.mem_univ r) (Finset.mem_univ b)
      exact ⟨m, Finset.mem_range.mpr hm, hmb⟩
  set R : ℕ → A := fun m => ∑ l ∈ Finset.Ico m N, ξ (q l) with hR
  set a : ℕ → A := fun m => hTwo k (x r) (x (q m)) with ha
  set b : ℕ → A := fun m => hTwo k (x (q m)) (x (q (m + 1))) with hb
  have hdR : ∀ m, m ≤ N → d * R m + R m * d = x (q m) - x r := by
    intro m hm
    simp only [hR, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, hdξ, hqs]
    rw [Finset.sum_Ico_eq_sum_range]
    have := Finset.sum_range_sub' (fun i => x (q (m + i))) (N - m)
    rw [show m + (N - m) = N by omega, hqN, add_zero] at this
    exact this
  have hP : ∀ m, m + 1 ≤ N → d * (ξ (q m) * R (m + 1)) - ξ (q m) * R (m + 1) * d =
      (x (q m) - x (q (m + 1))) * R (m + 1) + (x r - x (q (m + 1))) * ξ (q m) := by
    intro m hm
    have e : d * (ξ (q m) * R (m + 1)) - ξ (q m) * R (m + 1) * d =
        (d * ξ (q m) + ξ (q m) * d) * R (m + 1) -
          ξ (q m) * (d * R (m + 1) + R (m + 1) * d) := by
      noncomm_ring
    rw [e, hdξ, hqs, hdR _ hm,
      ((hxξ _ _).symm.sub_right (hxξ _ _).symm : Commute (ξ (q m)) (x (q (m + 1)) - x r)).eq]
    noncomm_ring
  -- one summand of the commutator with the correction
  have hterm : ∀ m, m + 1 ≤ N →
      d * (hThree k (x r) (x (q m)) (x (q (m + 1))) * (ξ (q m) * R (m + 1))) -
        hThree k (x r) (x (q m)) (x (q (m + 1))) * (ξ (q m) * R (m + 1)) * d =
      a m * R m - a (m + 1) * R (m + 1) - b m * ξ (q m) := by
    intro m hm
    have hRm : R m = ξ (q m) + R (m + 1) := Finset.sum_eq_sum_Ico_succ_bot hm _
    have hd : Commute d (hThree k (x r) (x (q m)) (x (q (m + 1)))) :=
      commute_hThree (hxd _).symm (hxd _).symm (hxd _).symm k
    rw [← mul_assoc d, hd.eq, mul_assoc, mul_assoc, ← mul_sub, hP m hm, mul_add, ← mul_assoc,
      ← mul_assoc, (hThree_mul (hx _ _) (hx _ _) (hx _ _) k).1,
      hThree_mul_sub (hx _ _) (hx _ _) (hx _ _) k, hRm]
    simp only [ha, hb]
    noncomm_ring
  have hC : d * cycleCorrection σ x ξ r k - cycleCorrection σ x ξ r k * d =
      ∑ m ∈ Finset.range (N - 1), (a m * R m - a (m + 1) * R (m + 1) - b m * ξ (q m)) := by
    rw [cycleCorrection, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m hm => hterm m (by rw [Finset.mem_range] at hm; omega)
  rw [hC, Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun m => a m * R m), hsum (fun i => hTwo k (x i) (x (σ i)) * ξ i)]
  simp only [hqs]
  rw [show ∑ m ∈ Finset.range N, hTwo k (x (q m)) (x (q (m + 1))) * ξ (q m) =
      ∑ m ∈ Finset.range (N - 1), b m * ξ (q m) + b (N - 1) * ξ (q (N - 1)) by
    conv_lhs => rw [show N = N - 1 + 1 by omega]
    exact Finset.sum_range_succ _ _]
  have hlast : R (N - 1) = ξ (q (N - 1)) := by
    simp only [hR]
    conv_lhs => rw [show N = N - 1 + 1 by omega]
    simp
  have hbN : b (N - 1) = a (N - 1) := by
    simp only [ha, hb, show N - 1 + 1 = N by omega, hqN]
    exact hTwo_comm (hx _ _) k
  have ha0 : a 0 = k * x r ^ (k - 1) := by simp only [ha, hq0, hTwo_self]
  rw [hlast, hbN, ← ha0, show R 0 = ∑ i, ξ i by rw [hsum ξ, hR, Finset.range_eq_Ico]]
  abel

/-- When `σ` is a single cycle through `r` and the graded commutators of `d` with the `ξ i` and
with `v` are those of the dot-sliding relations, that of `d` with the corrected `v` is
`k * x r ^ (k - 1) * ∑ i, ξ i`. Nothing is assumed on the products of the `ξ i`. -/
theorem mul_add_cycleCorrection_sub {v : A} (hx : ∀ i j, Commute (x i) (x j))
    (hxd : ∀ i, Commute (x i) d) (hxξ : ∀ i j, Commute (x i) (ξ j))
    (hdξ : ∀ i, d * ξ i + ξ i * d = x i - x (σ i)) {k : ℕ}
    (hdu : d * v - v * d = ∑ i, hTwo k (x i) (x (σ i)) * ξ i) (hσ : ∀ i, σ.SameCycle r i) :
    d * (v + cycleCorrection σ x ξ r k) - (v + cycleCorrection σ x ξ r k) * d =
      (k * x r ^ (k - 1)) * ∑ i, ξ i := by
  rw [mul_add, add_mul, add_sub_add_comm, hdu, mul_cycleCorrection_sub hx hxd hxξ hdξ hσ,
    add_sub_cancel]

/-- When `σ` is a single cycle through `r`, the graded commutator of `d` with the corrected
homotopy is `k * x r ^ (k - 1) * ∑ i, ξ i`. -/
theorem IsTwistedAction.d_add_cycleCorrection (h : IsTwistedAction σ x x d ξ u (fun _ => ⊤) ⊤)
    (hσ : ∀ i, σ.SameCycle r i) (k : ℕ) :
    d * (u k + cycleCorrection σ x ξ r k) - (u k + cycleCorrection σ x ξ r k) * d =
      (k * x r ^ (k - 1)) * ∑ i, ξ i :=
  mul_add_cycleCorrection_sub h.x_x h.x_d h.x_ξ h.d_ξ (h.d_u k le_top) hσ

open scoped Classical

omit [Fintype ι] in
/-- A permutation keeps each of its cycles invariant. -/
theorem mk_apply_eq_iff (σ : Equiv.Perm ι) (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) (i : ι) :
    Quotient.mk _ (σ i) = c ↔ Quotient.mk _ i = c := by
  rw [show Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ i) = Quotient.mk _ i from
    Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ i))]

/-- One correction for each cycle `c` of `σ`, taken along that cycle from the point `R c` chosen
on it. -/
noncomputable def linkCorrection (σ : Equiv.Perm ι) (x ξ : ι → A)
    (R : Quotient (Equiv.Perm.SameCycle.setoid σ) → ι) (hR : ∀ c, Quotient.mk _ (R c) = c)
    (k : ℕ) : A :=
  ∑ c, cycleCorrection
    (σ.subtypePerm (p := fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c)
      (mk_apply_eq_iff σ c)) (fun i => x i.1) (fun i => ξ i.1) ⟨R c, hR c⟩ k

variable {R : Quotient (Equiv.Perm.SameCycle.setoid σ) → ι} (hR : ∀ c, Quotient.mk _ (R c) = c)

/-- The graded commutator of `d` with the corrections of all the cycles. -/
theorem mul_linkCorrection_sub (hx : ∀ i j, Commute (x i) (x j))
    (hxd : ∀ i, Commute (x i) d) (hxξ : ∀ i j, Commute (x i) (ξ j))
    (hdξ : ∀ i, d * ξ i + ξ i * d = x i - x (σ i)) (k : ℕ) :
    d * linkCorrection σ x ξ R hR k - linkCorrection σ x ξ R hR k * d =
      ∑ i, (k * x (R (Quotient.mk _ i)) ^ (k - 1)) * ξ i -
        ∑ i, hTwo k (x i) (x (σ i)) * ξ i := by
  rw [linkCorrection, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [← Fintype.sum_fiberwise (fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i)
    (fun i => (k * x (R (Quotient.mk _ i)) ^ (k - 1)) * ξ i),
    ← Fintype.sum_fiberwise (fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i)
      (fun i => hTwo k (x i) (x (σ i)) * ξ i), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_cycleCorrection_sub (x := fun i : {i // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c}
      => x i.1) (ξ := fun i => ξ i.1) (fun i j => hx _ _) (fun i => hxd _) (fun i j => hxξ _ _)
    (fun i => hdξ _) (fun i => ?_), Finset.mul_sum]
  · refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
    rw [i.2]
  · exact Equiv.Perm.sameCycle_subtypePerm.mpr (Quotient.exact ((hR c).trans i.2.symm))

/-- What commutes with the variables and the products of two `ξ i` commutes with the
corrections. -/
theorem commute_linkCorrection {a : A} (hx : ∀ i, Commute a (x i))
    (hP : ∀ i j, Commute a (ξ i * ξ j)) (k : ℕ) : Commute a (linkCorrection σ x ξ R hR k) :=
  Commute.sum_right _ _ _ fun _ _ =>
    commute_cycleCorrection (fun _ => hx _) (fun _ _ => hP _ _) k

/-- For a single cycle the corrections of the cycles are that of the cycle. -/
theorem linkCorrection_eq_cycleCorrection (k : ℕ)
    (hR : ∀ c, Quotient.mk (Equiv.Perm.SameCycle.setoid σ) r = c) :
    linkCorrection σ x ξ (fun _ => r) hR k = cycleCorrection σ x ξ r k := by
  have : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
    ⟨fun c c' => (hR c).symm.trans (hR c')⟩
  rw [linkCorrection, Fintype.sum_subsingleton _ (Quotient.mk _ r)]
  have hcard : Fintype.card {i // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = Quotient.mk _ r} =
      Fintype.card ι := Fintype.card_congr (Equiv.subtypeUnivEquiv fun i => Subsingleton.elim _ _)
  simp only [cycleCorrection, hcard, Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply]

end Correction

end Soergel
