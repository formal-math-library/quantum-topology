/-
The surgeries with the coefficients `1` and `-1` on the trefoil have different fundamental groups.
-/
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.FurtherTheorems.GraphKnot.TrefoilGroup

/-!
# The sign of a surgery coefficient on the trefoil

The group `⟨x, y | x² = y³⟩` of the trefoil `T(2, 3)` maps onto the fundamental group of every
surgery on it.  For the coefficient `1` the fundamental group has a non-trivial homomorphism to the
permutations of five points, for the coefficient `-1` it has none.

## Main results

* `Manifold3.IsOrientedDehnSurgery.exists_surjective_trefoil`: the fundamental group.
* `Manifold3.IsOrientedDehnSurgery.exists_monoidHom_perm_ne_one`: the coefficient `1`.
* `Manifold3.IsOrientedDehnSurgery.monoidHom_perm_eq_one`: the coefficient `-1`.
-/

open scoped Manifold ContDiff
open unitInterval

namespace Knot.TrefoilMeridian

/-- Permutations `X` and `Y` of five points with `X ^ 2 = Y ^ 3` commute, unless `X ^ 2 = 1`. -/
theorem mul_comm_or_sq_eq_one : ∀ X Y : Equiv.Perm (Fin 5), X ^ 2 = Y ^ 3 →
    X * Y = Y * X ∨ X ^ 2 = 1 := by
  decide +kernel

/-- Permutations `X` and `Y` of five points with `X ^ 2 = Y ^ 3` commute if the seventh power of
`X ^ i * Y ^ j`, for an odd `i`, is a power of `X ^ 2`: no permutation of five points has order
seven. -/
theorem mul_comm_of_zpow_seven_eq_one {X Y : Equiv.Perm (Fin 5)} (h : X ^ 2 = Y ^ 3) {i j n : ℤ}
    (hi : Odd i) (h7 : (X ^ i * Y ^ j) ^ (7 : ℤ) * (X ^ 2) ^ n = 1) : X * Y = Y * X := by
  rcases mul_comm_or_sq_eq_one X Y h with hc | h2
  · exact hc
  rw [h2, one_zpow, mul_one] at h7
  have h120 : (X ^ i * Y ^ j) ^ (120 : ℤ) = 1 := by
    have := pow_card_eq_one (x := X ^ i * Y ^ j)
    rw [Fintype.card_perm, Fintype.card_fin] at this
    exact_mod_cast this
  have h1 : X ^ i * Y ^ j = 1 := by
    calc X ^ i * Y ^ j = (X ^ i * Y ^ j) ^ (120 : ℤ) * ((X ^ i * Y ^ j) ^ (7 : ℤ)) ^ (-17 : ℤ) := by
          rw [← zpow_mul, ← zpow_add]
          norm_num
      _ = 1 := by rw [h120, h7, one_zpow, one_mul]
  have hX : X ^ i = X := by
    obtain ⟨m, rfl⟩ := hi
    have h2' : X ^ (2 : ℤ) = 1 := by exact_mod_cast h2
    rw [zpow_add, zpow_mul, h2', one_zpow, one_mul, zpow_one]
  rw [hX] at h1
  rw [eq_inv_of_mul_eq_one_left h1]
  exact ((Commute.refl Y).zpow_left j).inv_left.eq

end Knot.TrefoilMeridian

namespace Manifold3

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {oY : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {oN : Manifold.Orientation (𝓡 3) N} {p q : Fin 1 → ℤ}

open Knot.TorusKnotTube in
/-- **The fundamental group of a surgery on the trefoil.**  Let `N` be obtained from the 3-sphere by
oriented Dehn surgery with coefficient `p / q` on the trefoil `T(2, 3)`, measured in its tube
twisted `k` times with respect to the Clifford torus.  At some base point the group
`⟨x, y | x² = y³⟩` of the trefoil maps onto the fundamental group of `N`, and the slope goes to `1`:
the parallel of the untwisted tube is `x ^ 2`, and its meridian is `x ^ i * y ^ j` for an odd `i`
and a `j` that is not divisible by `3`. -/
theorem IsOrientedDehnSurgery.exists_surjective_trefoil (h : Int.gcd 2 3 = 1) {k : ℤ}
    (hs : IsOrientedDehnSurgery oY (tube 2 3 h k) p q oN) :
    ∃ (x : N) (ρ : PresentedGroup {FreeGroup.zpowRelator 2 3} →* FundamentalGroup N x) (i j : ℤ),
      Function.Surjective ρ ∧ Odd i ∧ ¬ (3 : ℤ) ∣ j ∧
        ρ ((PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) ^ (p 0 + k * q 0) *
          (PresentedGroup.of 0 ^ 2) ^ q 0) = 1 := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace (Knot.torusKnot 2 3 h).complement := by
    refine isPathConnected_iff_pathConnectedSpace.1 ?_
    rw [Knot.Tube.coe_complement_eq_compl_range]
    exact (tube 2 3 h 0).isPathConnected_compl_range 0
  obtain ⟨Θ, h1, i, j, hi, hj, h2⟩ := FurtherTheorems.GraphKnot.exists_mulEquiv_two_three h
  -- the slope is the `(q, p + k q)` curve of the untwisted torus
  let c := (tube 2 3 h 0).torusLoop 0 (p 0 + k * q 0) (q 0)
  obtain ⟨x, ⟨F⟩⟩ := hs.exists_mulEquiv_quotient_normalClosure c fun t => by
    apply Subtype.ext
    show tubeFun 2 3 0 _ = tubeFun 2 3 k _
    rw [tubeFun_eq_tubeFun_zero 2 3 k, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  refine ⟨x, F.symm.toMonoidHom.comp ((QuotientGroup.mk' _).comp Θ.symm.toMonoidHom), i, j,
    F.symm.surjective.comp ((QuotientGroup.mk'_surjective _).comp Θ.symm.surjective), hi, hj, ?_⟩
  have h3 : Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) =
      (PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) ^ (p 0 + k * q 0) *
        (PresentedGroup.of 0 ^ 2) ^ q 0 := by
    rw [(tube 2 3 h 0).torus_eq_zpow_mul_zpow 0 ((tube 2 3 h 0).torusLoop 0) fun _ _ _ => rfl,
      map_mul, map_zpow, map_zpow, ← h1, ← h2]
    rfl
  rw [← h3]
  show F.symm (QuotientGroup.mk (Θ.symm (Θ _))) = 1
  rw [MulEquiv.symm_apply_apply, EmbeddingLike.map_eq_one_iff, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure (Set.mem_singleton _)

open Knot.TorusKnotTube in
/-- **The coefficient `-1`.**  Let `N` be obtained from the 3-sphere by oriented Dehn surgery with
coefficient `1 / (-1)` on the trefoil `T(2, 3)`, measured in its zero-framed tube.  Then every
homomorphism of the fundamental group of `N` to the permutations of five points is trivial. -/
theorem IsOrientedDehnSurgery.monoidHom_perm_eq_one (h : Int.gcd 2 3 = 1)
    (hs : IsOrientedDehnSurgery oY (tube 2 3 h (-6)) (fun _ => 1) (fun _ => -1) oN) (x : N)
    (ψ : FundamentalGroup N x →* Equiv.Perm (Fin 5)) : ψ = 1 := by
  have := hs.pathConnectedSpace_of_sphere
  obtain ⟨x', ρ, i, j, hρ, hi, -, h2⟩ := hs.exists_surjective_trefoil h
  let ε : FundamentalGroup N x' ≃* FundamentalGroup N x :=
    FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x' x
  let φ : PresentedGroup {FreeGroup.zpowRelator 2 3} →* Equiv.Perm (Fin 5) :=
    (ψ.comp ε.toMonoidHom).comp ρ
  -- the images of the two generators commute, hence all images do
  have h1 : φ (PresentedGroup.of 0) ^ 2 = φ (PresentedGroup.of 1) ^ 3 := by
    rw [← map_pow, ← map_pow]
    exact congrArg φ (by exact_mod_cast PresentedGroup.of_zero_zpow_eq_of_one_zpow (2 : ℤ) 3)
  have h3 : φ (PresentedGroup.of 0) * φ (PresentedGroup.of 1) =
      φ (PresentedGroup.of 1) * φ (PresentedGroup.of 0) := by
    refine Knot.TrefoilMeridian.mul_comm_of_zpow_seven_eq_one (n := -1) (j := j) h1 hi ?_
    have h4 := congrArg (ψ.comp ε.toMonoidHom) h2
    rw [map_one] at h4
    rw [← map_zpow, ← map_zpow, ← map_mul, ← map_zpow, ← map_pow, ← map_zpow, ← map_mul]
    exact h4
  have h5 : ∀ g ∈ Set.range fun i : Fin 2 => φ (PresentedGroup.of i),
      ∀ g' ∈ Set.range fun i : Fin 2 => φ (PresentedGroup.of i), g * g' = g' * g := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    fin_cases a <;> fin_cases b
    exacts [rfl, h3, h3.symm, rfl]
  have h6 : φ.range = Subgroup.closure (Set.range fun i : Fin 2 => φ (PresentedGroup.of i)) := by
    rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
      ← Set.range_comp]
    rfl
  have h7 : ∀ g g' : FundamentalGroup N x, ψ g * ψ g' = ψ g' * ψ g := by
    have h8 : ∀ g, ψ g ∈ Subgroup.closure
        (Set.range fun i : Fin 2 => φ (PresentedGroup.of i)) := by
      intro g
      obtain ⟨w, hw⟩ := hρ (ε.symm g)
      rw [← h6]
      exact ⟨w, by
        show ψ (ε (ρ w)) = ψ g
        rw [hw, MulEquiv.apply_symm_apply]⟩
    intro g g'
    exact congrArg Subtype.val ((Subgroup.isMulCommutative_closure h5).is_comm.comm
      ⟨ψ g, h8 g⟩ ⟨ψ g', h8 g'⟩)
  -- the fundamental group is perfect
  have hcard := hs.card_abelianization (hasFraming_tube 2 3 h (-6)) x
  have : Subsingleton (Abelianization (FundamentalGroup N x)) :=
    (Nat.card_eq_one_iff_unique.1 (hcard.trans (by norm_num))).1
  refine MonoidHom.ext fun g => ?_
  have h9 : g ∈ commutator (FundamentalGroup N x) :=
    (QuotientGroup.eq_one_iff g).1 (Subsingleton.elim (Abelianization.of g) 1)
  exact (Subgroup.commutator_le.2 fun a _ b _ => by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact h7 a b : commutator (FundamentalGroup N x) ≤ ψ.ker) h9

open Knot.TrefoilMeridian in
/-- **The coefficient `1`.**  Let `N` be obtained from the 3-sphere by oriented Dehn surgery with
coefficient `1 / 1` on the trefoil `T(2, 3)`, measured in its zero-framed tube.  Then the
fundamental group of `N` has a homomorphism to the permutations of five points that is not
trivial. -/
theorem IsOrientedDehnSurgery.exists_monoidHom_perm_ne_one (h : Int.gcd 2 3 = 1)
    (hs : IsOrientedDehnSurgery oY (Knot.TorusKnotTube.tube 2 3 h (-6)) (fun _ => 1) (fun _ => 1)
      oN) (x : N) : ∃ ψ : FundamentalGroup N x →* Equiv.Perm (Fin 5), ψ ≠ 1 := by
  have := hs.pathConnectedSpace_of_sphere
  obtain ⟨x', ψ, ⟨g, hg⟩, -⟩ := hs.exists_monoidHom_trefoil h permX_sq permY_cube (by
    norm_num
    exact_mod_cast permX_mul_permY_pow)
  let ε : FundamentalGroup N x ≃* FundamentalGroup N x' :=
    FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x x'
  refine ⟨ψ.comp ε.toMonoidHom, fun h1 => permX_ne_one ?_⟩
  rw [← hg, ← ε.apply_symm_apply g]
  exact DFunLike.congr_fun h1 (ε.symm g)

end Manifold3
