/-
Formal suspensions of pointed spaces: invariance of the reduced cohomology, and spheres.
-/
import Canon.Lemmas.RelativeCohomology.Spheres
import Canon.Lemmas.Topology.FormalSuspension

/-!
# The reduced cohomology of formal suspensions

The reduced cohomology of a formal suspension `(X, n)` of a well-pointed space `X` is invariant
under stable homotopy equivalence: this is the suspension isomorphism together with the homotopy
invariance of relative cohomology.  For the sphere of dimension zero `S⁰`, a discrete pointed
space with two points, the reduced cohomology of `(S⁰, n)` is the coefficient module in degree
`n` and vanishes in the other degrees.  Hence `(S⁰, n)` and `(S⁰, m)` are not stably homotopy
equivalent for `n ≠ m`, and `(S⁰, n)` is not stably homotopy equivalent to any formal suspension
of a point.

## Main results

* `Topology.FormalSuspension.nonempty_reducedCohomology_linearEquiv_iteratedSuspension`.
* `Topology.FormalSuspension.StablyEquivalent.nonempty_reducedCohomology_linearEquiv`.
* `Topology.FormalSuspension.StablyEquivalent.exists_linearEquiv_comm`: the isomorphisms of a
  stable homotopy equivalence commute with the stable cohomology operations.
* `Topology.FormalSuspension.nonempty_reducedCohomology_linearEquiv_of_two_points`,
  `Topology.FormalSuspension.subsingleton_reducedCohomology_of_two_points`.
* `Topology.FormalSuspension.not_stablyEquivalent_of_two_points`,
  `Topology.FormalSuspension.not_stablyEquivalent_of_subsingleton`.
-/

universe u v w

open CategoryTheory AlgebraicTopology

namespace Topology

namespace FormalSuspension

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- The reduced cohomology of the formal suspension `(X, n)` of a well-pointed space, in degree
`i`, is the cohomology of the `p`-fold reduced suspension of `X` relative to its base point in
degree `i - n + p`, whenever this degree is a natural number. -/
theorem nonempty_reducedCohomology_linearEquiv_iteratedSuspension {E : FormalSuspension.{u}}
    (hE : E.space.IsWellPointed) (p : ℕ) {i : ℤ} {m : ℕ} (hm : (m : ℤ) = i - E.degree + p) :
    Nonempty (E.reducedCohomology R A i ≃ₗ[R]
      relativeCohomology R ((PointedTopCat.iteratedSuspension p).obj E.space).right A
        {((PointedTopCat.iteratedSuspension p).obj E.space).pt} m) := by
  by_cases hk : E.degree ≤ i
  · obtain ⟨k, hk'⟩ : ∃ k : ℕ, (k : ℤ) + E.degree = i := ⟨(i - E.degree).toNat, by omega⟩
    obtain ⟨e⟩ := relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_eq R A E.space
      hE (k := p) (n := k) (m := m) (by omega)
    exact ⟨(reducedCohomologyEquiv R A E hk').trans e.symm⟩
  · have h1 := subsingleton_reducedCohomology R A E (lt_of_not_ge hk)
    have h2 := relativeCohomology.subsingleton_iteratedSuspension_of_lt R A E.space hE
      (k := p) (m := m) (by omega)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **Invariance of the reduced cohomology.**  Stably homotopy equivalent formal suspensions of
well-pointed spaces have isomorphic reduced cohomology in every degree. -/
theorem StablyEquivalent.nonempty_reducedCohomology_linearEquiv {E F : FormalSuspension.{u}}
    (hE : E.space.IsWellPointed) (hF : F.space.IsWellPointed) (h : E.StablyEquivalent F)
    (i : ℤ) : Nonempty (E.reducedCohomology R A i ≃ₗ[R] F.reducedCohomology R A i) := by
  obtain ⟨p, q, hd, he⟩ := h
  by_cases hM : 0 ≤ i - E.degree + p
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = i - E.degree + p :=
      ⟨(i - E.degree + p).toNat, by omega⟩
    obtain ⟨e1⟩ := nonempty_reducedCohomology_linearEquiv_iteratedSuspension R A hE p hm
    obtain ⟨e2⟩ := nonempty_reducedCohomology_linearEquiv_iteratedSuspension R A hF q
      (i := i) (m := m) (by omega)
    obtain ⟨e3⟩ := relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv R A he m
    exact ⟨e1.trans (e3.symm.trans e2.symm)⟩
  · have h1 := subsingleton_reducedCohomology R A E (i := i) (by omega)
    have h2 := subsingleton_reducedCohomology R A F (i := i) (by omega)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **Stable homotopy invariance of the stable operations.**  For stably homotopy equivalent
formal suspensions `(X, a)` and `(Y, b)` of well-pointed spaces there are isomorphisms, one for
each pair of degrees with `n + a = m + b`, of the cohomology of `X` relative to its base point
in degree `n` with the cohomology of `Y` relative to its base point in degree `m`, which
commute with every stable cohomology operation: an operation of degree `k` on the classes of
degree `n` of `X` corresponds to the same operation on the classes of degree `m` of `Y`. -/
theorem StablyEquivalent.exists_linearEquiv_comm {E F : FormalSuspension.{u}}
    (hE : E.space.IsWellPointed) (hF : F.space.IsWellPointed) (h : E.StablyEquivalent F) :
    ∃ e : ∀ n m : ℕ, (n : ℤ) + E.degree = m + F.degree →
        (relativeCohomology R E.space.right A {E.space.pt} n ≃ₗ[R]
          relativeCohomology R F.space.right A {F.space.pt} m),
      ∀ (k : ℕ) (θ : ∀ (Y : Type u) [TopologicalSpace Y] (S : Set Y) (n m : ℕ), n + k = m →
          relativeCohomology R Y A S n → relativeCohomology R Y A S m),
        relativeCohomology.IsStableOperation R A k θ →
        ∀ (n m n' m' : ℕ) (h₁ : (n : ℤ) + E.degree = m + F.degree)
          (h₂ : (n' : ℤ) + E.degree = m' + F.degree) (hn : n + k = n') (hm : m + k = m')
          (c : relativeCohomology R E.space.right A {E.space.pt} n),
          e n' m' h₂ (θ _ _ n n' hn c) = θ _ _ m m' hm (e n m h₁ c) := by
  obtain ⟨p, q, hd, he⟩ := h
  obtain ⟨eX, hX⟩ := relativeCohomology.exists_linearEquiv_iteratedSuspension R A E.space hE p
  obtain ⟨eY, hY⟩ := relativeCohomology.exists_linearEquiv_iteratedSuspension R A F.space hF q
  obtain ⟨g, hg⟩ := relativeCohomology.exists_linearEquiv_of_basedHomotopyEquiv R A he
  refine ⟨fun n m h => (eX n (n + p) rfl).symm.trans ((g (n + p)).symm.trans
    (eY m (n + p) (by omega))), ?_⟩
  intro k θ hθ n m n' m' h₁ h₂ hn hm c
  simp only [LinearEquiv.trans_apply]
  have hN : n + p + k = n' + p := by omega
  rw [LinearEquiv.symm_apply_comm (eX n (n + p) rfl) (eX n' (n' + p) rfl)
      (θ _ _ (n + p) (n' + p) hN) (θ _ _ n n' hn)
      (fun x => hX k θ hθ n n' (n + p) (n' + p) rfl rfl hn hN x) c,
    LinearEquiv.symm_apply_comm (g (n + p)) (g (n' + p)) (θ _ _ (n + p) (n' + p) hN)
      (θ _ _ (n + p) (n' + p) hN) (fun x => hg k θ hθ (n + p) (n' + p) hN x),
    hY k θ hθ m m' (n + p) (n' + p) _ _ hm hN]

/-- **The sphere spectrum, in its degree.**  For a discrete pointed space `X` with two points,
the reduced cohomology of `(X, n)` in degree `n` is the coefficient module. -/
theorem nonempty_reducedCohomology_linearEquiv_of_two_points (X : PointedTopCat.{u})
    [DiscreteTopology X.right] {b : X.right} (hne : X.pt ≠ b) (hab : ∀ x, x = X.pt ∨ x = b)
    (n : ℤ) : Nonempty ((⟨X, n⟩ : FormalSuspension).reducedCohomology R A n ≃ₗ[R] A) := by
  obtain ⟨e⟩ := relativeCohomology.nonempty_linearEquiv_zero_of_two_points R A hne hab
  exact ⟨(reducedCohomologyEquiv R A ⟨X, n⟩ (k := 0) (by simp)).trans e⟩

/-- **The sphere spectrum, outside its degree.**  For a discrete pointed space `X` with at
most two points, the reduced cohomology of `(X, n)` vanishes in every degree other than `n`. -/
theorem subsingleton_reducedCohomology_of_two_points (X : PointedTopCat.{u})
    [DiscreteTopology X.right] {b : X.right} (hab : ∀ x, x = X.pt ∨ x = b) {n i : ℤ}
    (h : i ≠ n) : Subsingleton ((⟨X, n⟩ : FormalSuspension).reducedCohomology R A i) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact subsingleton_reducedCohomology R A ⟨X, n⟩ hlt
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) + n = i := ⟨(i - n).toNat, by omega⟩
    have := relativeCohomology.subsingleton_of_two_points R A hab (show k ≠ 0 by omega)
    exact (reducedCohomologyEquiv R A ⟨X, n⟩ hk).toEquiv.subsingleton

/-- **The number of formal suspensions matters.**  For a discrete pointed space `X` with two
points, the formal suspensions `(X, n)` and `(X, m)` are not stably homotopy equivalent when
`n ≠ m`. -/
theorem not_stablyEquivalent_of_two_points (X : PointedTopCat.{u}) [DiscreteTopology X.right]
    {b : X.right} (hne : X.pt ≠ b) (hab : ∀ x, x = X.pt ∨ x = b) {n m : ℤ} (h : n ≠ m) :
    ¬ StablyEquivalent ⟨X, n⟩ ⟨X, m⟩ := by
  rintro ⟨p, q, hd, he⟩
  refine PointedTopCat.not_nonempty_basedHomotopyEquiv_iteratedSuspension_of_two_points X hne
    hab (p := p) (q := q) ?_ he
  intro hpq
  apply h
  change n - p = m - q at hd
  omega

/-- **The sphere spectrum is not a point.**  For a discrete pointed space `X` with two points
and a pointed space `Y` with one point, the formal suspensions `(X, n)` and `(Y, m)` are not
stably homotopy equivalent. -/
theorem not_stablyEquivalent_of_subsingleton (X : PointedTopCat.{u}) [DiscreteTopology X.right]
    {b : X.right} (hne : X.pt ≠ b) (hab : ∀ x, x = X.pt ∨ x = b) (Y : PointedTopCat.{u})
    [Subsingleton Y.right] (n m : ℤ) : ¬ StablyEquivalent ⟨X, n⟩ ⟨Y, m⟩ := by
  rintro ⟨p, q, -, he⟩
  exact PointedTopCat.not_nonempty_basedHomotopyEquiv_iteratedSuspension_of_subsingleton X hne
    hab Y p q he

end FormalSuspension

end Topology
