/-
Formal suspensions of pointed spaces: the relation of stable homotopy equivalence and the
degrees of the reduced cohomology.
-/
import Canon.Topology.StableSpace
import Canon.Lemmas.Topology.SuspensionHomotopy

/-!
# Formal suspensions: stable equivalence and the degrees of cohomology

For the formal suspensions `(X, n)` of `Canon.Topology.StableSpace` this file proves that stable
homotopy equivalence is an equivalence relation, that it holds between pointed spaces which are
homotopy equivalent, between `(Σ X, n)` and `(X, n + 1)`, and that it is kept by formal
suspension.  It also identifies the reduced cohomology of `(X, n)` in degree `i` with the
cohomology of `X` relative to the base point in degree `i - n`, and with zero for `i < n`.

## Main definitions

* `Topology.FormalSuspension.reducedCohomologyEquiv`: the reduced cohomology of `(X, n)` in
  degree `k + n` is `H^k(X, x₀)`.
* `Topology.FormalSuspension.reducedCohomologySuspendEquiv`: suspending formally `m` times moves
  the reduced cohomology up by `m` degrees.

## Main results

* `Topology.FormalSuspension.StablyEquivalent.refl`, `.symm`, `.trans`.
* `Topology.FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv`.
* `Topology.FormalSuspension.stablyEquivalent_suspension`,
  `Topology.FormalSuspension.stablyEquivalent_iteratedSuspension`.
* `Topology.FormalSuspension.stablyEquivalent_iff_exists_stable_inverse`: stable homotopy
  equivalence is isomorphism for the stable maps of the Spanier–Whitehead category.
* `Topology.FormalSuspension.StablyEquivalent.suspend`.
* `Topology.FormalSuspension.subsingleton_reducedCohomology`.
-/

universe u v w u₁ u₂ u₃

open CategoryTheory

namespace Topology

namespace FormalSuspension

/-! ### Stable homotopy equivalence -/

/-- Every formal suspension is stably homotopy equivalent to itself. -/
theorem StablyEquivalent.refl (E : FormalSuspension.{u}) : E.StablyEquivalent E :=
  ⟨0, 0, rfl, ContinuousMap.nonempty_basedHomotopyEquiv_refl _⟩

/-- Stable homotopy equivalence is symmetric. -/
theorem StablyEquivalent.symm {E : FormalSuspension.{u}} {F : FormalSuspension.{v}}
    (h : E.StablyEquivalent F) : F.StablyEquivalent E := by
  obtain ⟨p, q, hd, he⟩ := h
  exact ⟨q, p, hd.symm, ContinuousMap.nonempty_basedHomotopyEquiv_symm he⟩

/-- Stable homotopy equivalence is transitive. -/
theorem StablyEquivalent.trans {E : FormalSuspension.{u₁}} {F : FormalSuspension.{u₂}}
    {G : FormalSuspension.{u₃}} (h : E.StablyEquivalent F) (h' : F.StablyEquivalent G) :
    E.StablyEquivalent G := by
  obtain ⟨p, q, hd, he⟩ := h
  obtain ⟨p', q', hd', he'⟩ := h'
  refine ⟨p + p', q' + q, ?_, ?_⟩
  · push_cast
    omega
  · have h1 := PointedTopCat.nonempty_basedHomotopyEquiv_iteratedSuspension he p'
    have h2 := PointedTopCat.nonempty_basedHomotopyEquiv_iteratedSuspension he' q
    rw [← PointedTopCat.iteratedSuspension_add_obj, ← PointedTopCat.iteratedSuspension_add_obj]
      at h1 h2
    rw [add_comm q p'] at h1
    exact ContinuousMap.nonempty_basedHomotopyEquiv_trans h1 h2

/-- Formal suspensions of the same degree whose spaces are homotopy equivalent as pointed
spaces are stably homotopy equivalent. -/
theorem stablyEquivalent_of_basedHomotopyEquiv {E : FormalSuspension.{u}}
    {F : FormalSuspension.{v}} (hd : E.degree = F.degree)
    (h : Nonempty (ContinuousMap.BasedHomotopyEquiv E.space.pt F.space.pt)) :
    E.StablyEquivalent F :=
  ⟨0, 0, by rw [hd], h⟩

/-- The formal suspension `(Σ X, n)` of the reduced suspension of `X` is stably homotopy
equivalent to `(X, n + 1)`. -/
theorem stablyEquivalent_suspension (X : PointedTopCat.{u}) (n : ℤ) :
    StablyEquivalent ⟨PointedTopCat.suspension.obj X, n⟩ ⟨X, n + 1⟩ :=
  ⟨0, 1, by push_cast; omega, ContinuousMap.nonempty_basedHomotopyEquiv_refl _⟩

/-- The formal suspension `(Σ^k X, n)` of the `k`-fold reduced suspension of `X` is stably
homotopy equivalent to `(X, n + k)`. -/
theorem stablyEquivalent_iteratedSuspension (X : PointedTopCat.{u}) (k : ℕ) (n : ℤ) :
    StablyEquivalent ⟨(PointedTopCat.iteratedSuspension k).obj X, n⟩ ⟨X, n + k⟩ :=
  ⟨0, k, by push_cast; omega, ContinuousMap.nonempty_basedHomotopyEquiv_refl _⟩

/-- **Isomorphism for the stable maps.**  The formal suspensions `(X, a)` and `(Y, b)` are
stably homotopy equivalent exactly when they are isomorphic for the morphisms
`colim_k [Σ^(k + a) X, Σ^(k + b) Y]` of the Spanier–Whitehead category: there are an integer `k`
with `k + a ≥ 0` and `k + b ≥ 0`, pointed maps `f : Σ^(k + a) X → Σ^(k + b) Y` and
`g : Σ^(k + b) Y → Σ^(k + a) X`, and a number `j` such that the `j`-fold suspensions of `g ∘ f`
and of `f ∘ g` are homotopic to the identity maps by pointed homotopies. -/
theorem stablyEquivalent_iff_exists_stable_inverse (E F : FormalSuspension.{u}) :
    E.StablyEquivalent F ↔ ∃ (k : ℤ) (_ : 0 ≤ k + E.degree) (_ : 0 ≤ k + F.degree)
      (f : (PointedTopCat.iteratedSuspension (k + E.degree).toNat).obj E.space ⟶
        (PointedTopCat.iteratedSuspension (k + F.degree).toNat).obj F.space)
      (g : (PointedTopCat.iteratedSuspension (k + F.degree).toNat).obj F.space ⟶
        (PointedTopCat.iteratedSuspension (k + E.degree).toNat).obj E.space) (j : ℕ),
      ContinuousMap.BasedHomotopic ((PointedTopCat.iteratedSuspension j).map (f ≫ g)).right.hom
        (ContinuousMap.id _) (PointedTopCat.pt _) (PointedTopCat.pt _) ∧
      ContinuousMap.BasedHomotopic ((PointedTopCat.iteratedSuspension j).map (g ≫ f)).right.hom
        (ContinuousMap.id _) (PointedTopCat.pt _) (PointedTopCat.pt _) := by
  constructor
  · rintro ⟨p, q, hd, ⟨e⟩⟩
    have hp : (p - E.degree + E.degree).toNat = p := by omega
    have hq : (p - E.degree + F.degree).toNat = q := by omega
    refine ⟨p - E.degree, by omega, by omega, ?_⟩
    rw [hp, hq]
    exact ⟨Under.homMk (TopCat.ofHom e.toFun.1) (by ext ⟨⟩; exact e.toFun.2),
      Under.homMk (TopCat.ofHom e.invFun.1) (by ext ⟨⟩; exact e.invFun.2), 0, e.left_inv,
      e.right_inv⟩
  · rintro ⟨k, hE, hF, f, g, j, h1, h2⟩
    refine ⟨(k + E.degree).toNat + j, (k + F.degree).toNat + j, by omega, ?_⟩
    rw [PointedTopCat.iteratedSuspension_add_obj, PointedTopCat.iteratedSuspension_add_obj]
    rw [Functor.map_comp] at h1 h2
    exact ⟨⟨⟨((PointedTopCat.iteratedSuspension j).map f).right.hom, PointedTopCat.hom_pt _⟩,
      ⟨((PointedTopCat.iteratedSuspension j).map g).right.hom, PointedTopCat.hom_pt _⟩, h1, h2⟩⟩

/-! ### Formal suspension -/

/-- Suspending formally zero times changes nothing. -/
theorem suspend_zero (E : FormalSuspension.{u}) : E.suspend 0 = E := by
  cases E
  simp [suspend]

/-- Suspending formally `m` times and then `m'` times is suspending `m + m'` times. -/
theorem suspend_suspend (E : FormalSuspension.{u}) (m m' : ℤ) :
    (E.suspend m).suspend m' = E.suspend (m + m') := by
  simp [suspend, add_assoc]

/-- Stable homotopy equivalence is kept by formal suspension. -/
theorem StablyEquivalent.suspend {E : FormalSuspension.{u}} {F : FormalSuspension.{v}}
    (h : E.StablyEquivalent F) (m : ℤ) : (E.suspend m).StablyEquivalent (F.suspend m) := by
  obtain ⟨p, q, hd, he⟩ := h
  exact ⟨p, q, by change E.degree + m - p = F.degree + m - q; omega, he⟩

/-- If formal suspensions are stably homotopy equivalent after a formal suspension, they are
stably homotopy equivalent. -/
theorem stablyEquivalent_of_suspend {E : FormalSuspension.{u}} {F : FormalSuspension.{v}} {m : ℤ}
    (h : (E.suspend m).StablyEquivalent (F.suspend m)) : E.StablyEquivalent F := by
  obtain ⟨p, q, hd, he⟩ := h
  exact ⟨p, q, by change E.degree + m - p = F.degree + m - q at hd; omega, he⟩

/-! ### The degrees of the reduced cohomology -/

/-- The reduced cohomology of the formal suspension `(X, n)` in the degree `i = k + n` is the
cohomology `H^k(X, x₀; A)` of `X` relative to its base point: a family is sent to its only
member. -/
noncomputable def reducedCohomologyEquiv (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A]
    [Module R A] (E : FormalSuspension.{u}) {i : ℤ} {k : ℕ} (h : (k : ℤ) + E.degree = i) :
    E.reducedCohomology R A i ≃ₗ[R]
      AlgebraicTopology.relativeCohomology R E.space.right A {E.space.pt} k where
  toFun c := c ⟨k, h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x l := (show k = l.1 from by have := l.2; omega) ▸ x
  left_inv c := by
    funext l
    obtain ⟨l, hl⟩ := l
    obtain rfl : k = l := by omega
    rfl
  right_inv _ := rfl

/-- The reduced cohomology of the formal suspension `(X, n)` vanishes in the degrees below
`n`. -/
theorem subsingleton_reducedCohomology (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A]
    [Module R A] (E : FormalSuspension.{u}) {i : ℤ} (h : i < E.degree) :
    Subsingleton (E.reducedCohomology R A i) :=
  ⟨fun _ _ => funext fun k => by have := k.2; omega⟩

/-- Suspending formally `m` times moves the reduced cohomology up by `m` degrees: the reduced
cohomology of `(X, n + m)` in degree `i + m` is that of `(X, n)` in degree `i`. -/
noncomputable def reducedCohomologySuspendEquiv (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (E : FormalSuspension.{u}) (m i : ℤ) :
    (E.suspend m).reducedCohomology R A (i + m) ≃ₗ[R] E.reducedCohomology R A i where
  toFun c k := c ⟨k.1, by have := k.2; change (k.1 : ℤ) + (E.degree + m) = i + m; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c k := c ⟨k.1, by
    have : (k.1 : ℤ) + (E.degree + m) = i + m := k.2
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

end FormalSuspension

end Topology
