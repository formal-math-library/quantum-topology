/-
Complexes that contain the counts of a flow on a manifold with boundary as entries.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Graded
import Canon.MonopoleFloer.FloerComplex

/-!
# Unfolded complexes

The flow of monopole Floer homology lives on a manifold with boundary.  When the boundary is pushed
away, each irreducible and each boundary stable class becomes one generator, and each boundary
unstable class becomes two generators that cancel each other.  No trajectory of the new flow is made
of several old ones, so its counts are those of the old flow.

## Main definitions

* `MonopoleFloer.IsGradedCount`: counts of trajectories change the degree of a class by a constant.
* `MonopoleFloer.IsUnfolding`: the entries of an unfolded complex.
-/

namespace MonopoleFloer

variable {R : Type*} [CommRing R] {A K : Type*}

/-- The counts `n` of trajectories with an interior point and `nb` of trajectories in the boundary
lower the degree by `r`.  In the boundary an unstable class has a degree less by one. -/
structure IsGradedCount (O S U : Set A) (deg : A → ℤ) (r : ℤ) (n nb : A → A → R) : Prop where
  interior (x y : A) : x ∈ O ∪ U → y ∈ O ∪ S → n x y ≠ 0 → deg y = deg x - r
  stable (x y : A) : x ∈ S → y ∈ S → nb x y ≠ 0 → deg y = deg x - r
  unstable (x c : A) : x ∈ S → c ∈ U → nb x c ≠ 0 → deg c - 1 = deg x - r

open Classical in
/-- The matrices `k` and `v` on `K` have, up to the degree `N`, the entries that come from the
counts `n`, `nb`, `m` and `mb` of a flow with the classes `O`, `S` and `U`: the generator of a class
`x` is `i x`, and a class `c` of the finite set `Q ⊆ U` has the second generator `j c`, which
cancels `i c`. -/
structure IsUnfolding (N : ℤ) (O S U Q : Set A) (deg : A → ℤ) (n nb m mb : A → A → R)
    (deg' : K → ℤ) (k v : K → K → R) (i j : A → K) : Prop where
  subset : Q ⊆ U
  finite : Q.Finite
  mem_of_le (x c : A) : x ∈ O ∪ S → c ∈ U → deg x ≤ deg c → c ∈ Q
  lt_of_mem (c : A) : c ∈ Q → deg c < N
  injOn_left : Set.InjOn i ({x ∈ O ∪ S | deg x ≤ N} ∪ Q)
  injOn_right : Set.InjOn j Q
  ne (x c : A) : x ∈ {x ∈ O ∪ S | deg x ≤ N} ∪ Q → c ∈ Q → i x ≠ j c
  exists_eq (z : K) : deg' z ≤ N → (∃ x ∈ {x ∈ O ∪ S | deg x ≤ N} ∪ Q, i x = z) ∨ ∃ c ∈ Q, j c = z
  degree_left (x : A) : x ∈ {x ∈ O ∪ S | deg x ≤ N} ∪ Q → deg' (i x) = deg x
  degree_right (c : A) : c ∈ Q → deg' (j c) = deg c - 1
  differential_left (x y : A) : x ∈ {x ∈ O ∪ S | deg x ≤ N} ∪ Q → y ∈ {x ∈ O ∪ S | deg x ≤ N} →
    k (i x) (i y) = if x ∈ S then if y ∈ S then nb x y else 0 else n x y
  differential_right (x c : A) : x ∈ {x ∈ O ∪ S | deg x ≤ N} ∪ Q → c ∈ Q →
    k (i x) (j c) = if x ∈ S then nb x c else if x = c then 1 else 0
  action_left (x y : A) : x ∈ {x ∈ O ∪ S | deg x ≤ N} ∪ Q → y ∈ {x ∈ O ∪ S | deg x ≤ N} →
    v (i x) (i y) = if x ∈ S then if y ∈ S then mb x y else 0 else m x y
  action_right (x c : A) : x ∈ {x ∈ O ∪ S | deg x ≤ N} ∪ Q → c ∈ Q →
    v (i x) (j c) = if x ∈ S then mb x c else 0

end MonopoleFloer
