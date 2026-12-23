/-
The relative cohomology of a discrete space.
-/
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.SingularSet.Basic

/-!
# The cohomology of a discrete space relative to a subset

Every singular simplex of a totally disconnected space `X`, for instance a discrete space, is
constant, so that the cochains of each degree are the functions on the points of `X`, and the
coboundary from degree `n` is zero for even `n` and the identity for odd `n`.  The relative
cochains of `(X, S)` are the functions vanishing on `S`; hence the cohomology of `X` relative to
an arbitrary subset `S` vanishes in positive degrees and is the module of functions on the
complement of `S` in degree `0`.

## Main results

* `SingularSimplex.exists_eq_const`: singular simplices of a totally disconnected space are
  constant.
* `AlgebraicTopology.singularCoboundary_apply_const`: the coboundary on a constant simplex, in
  every space.
* `AlgebraicTopology.relativeCohomology.subsingleton_of_discreteTopology`.
* `AlgebraicTopology.relativeCohomology.nonempty_linearEquiv_zero_of_discreteTopology`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace SingularSimplex

variable {X : Type u} [TopologicalSpace X]

/-- The map of the constant singular simplex at `x` is constant. -/
theorem toMap_const (x : X) (n : ℕ) (s : stdSimplex ℝ (Fin (n + 1))) :
    toMap (const x n) s = x := by
  rw [const, toMap_ofMap]
  rfl

/-- Every degeneracy of a constant singular simplex is constant. -/
theorem σ_const (x : X) (n : ℕ) (i : Fin (n + 1)) :
    (TopCat.toSSet.obj (TopCat.of X)).σ i (const x n) = const x (n + 1) :=
  rfl

/-- Every singular simplex of a totally disconnected space is constant. -/
theorem exists_eq_const [TotallyDisconnectedSpace X] {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : ∃ x : X, σ = const x n := by
  have hpre : IsPreconnected (Set.range (toMap σ)) := by
    have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
    exact isPreconnected_range (toMap σ).continuous
  refine ⟨toMap σ (stdSimplex.vertex 0), ext_toMap fun s => ?_⟩
  rw [toMap_const]
  exact hpre.subsingleton (Set.mem_range_self _) (Set.mem_range_self _)

end SingularSimplex

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The coboundary of an `n`-cochain `φ` on a constant simplex is zero for even `n` and the
value of `φ` on the constant simplex for odd `n`. -/
theorem singularCoboundary_apply_const (n : ℕ) (φ : singularCochain X A n) (x : X) :
    singularCoboundary R X A n φ (SingularSimplex.const x (n + 1)) =
      if Even n then 0 else φ (SingularSimplex.const x n) := by
  rw [singularCoboundary_apply_eq_sum]
  simp only [SingularSimplex.δ_const, ← Finset.sum_smul, Fin.sum_neg_one_pow ℤ (n + 2),
    Nat.even_add, even_two, iff_true]
  split_ifs <;> simp

variable {R A} in
/-- On a totally disconnected space, a cochain is a relative cochain of `(X, S)` exactly when it
vanishes on the constant simplices at the points of `S`. -/
theorem mem_relativeCochains_iff_forall_const [TotallyDisconnectedSpace X] {S : Set X} {n : ℕ}
    {φ : singularCochain X A n} :
    φ ∈ relativeCochains R X A S n ↔ ∀ x ∈ S, φ (SingularSimplex.const x n) = 0 := by
  rw [mem_relativeCochains_iff_forall]
  constructor
  · intro h x hx
    exact h _ fun s => by rwa [SingularSimplex.toMap_const]
  · intro h σ hσ
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_eq_const σ
    refine h x ?_
    have := hσ (stdSimplex.vertex 0)
    rwa [SingularSimplex.toMap_const] at this

/-- **The cohomology of a discrete space, positive degrees.**  The cohomology of a discrete
space relative to any subset vanishes in positive degrees. -/
theorem relativeCohomology.subsingleton_of_discreteTopology [DiscreteTopology X] (S : Set X)
    {n : ℕ} (hn : n ≠ 0) : Subsingleton (relativeCohomology R X A S n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine relativeCohomology.subsingleton_of_forall fun φ hφ => ?_
  have hc : singularCoboundary R X A (m + 1) φ = 0 := hφ.2
  rw [mem_relativeCoboundaries_succ_iff]
  by_cases hm : Even m
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    funext τ
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_eq_const τ
    have := congrFun hc (SingularSimplex.const x (m + 2))
    rw [singularCoboundary_apply_const, if_neg (by simpa [Nat.even_add_one] using hm)] at this
    exact this.symm
  · refine ⟨fun ρ => φ ((TopCat.toSSet.obj (TopCat.of X)).σ 0 ρ),
      mem_relativeCochains_iff_forall_const.2 fun x hx =>
        mem_relativeCochains_iff_forall_const.1 hφ.1 x hx, ?_⟩
    funext τ
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_eq_const τ
    rw [singularCoboundary_apply_const, if_neg hm]
    exact congrArg φ (SingularSimplex.σ_const x m 0)

/-- **The cohomology of a discrete space, degree zero.**  The cohomology in degree `0` of a
discrete space relative to a subset `S` is the module of functions on the complement of `S`:
a class is determined by the values of its cocycles at the points outside `S`. -/
theorem relativeCohomology.nonempty_linearEquiv_zero_of_discreteTopology [DiscreteTopology X]
    (S : Set X) : Nonempty (relativeCohomology R X A S 0 ≃ₗ[R] (↥Sᶜ → A)) := by
  classical
  have hJ : ∀ x y : X, Joined x y → x = y := eq_of_joined_of_totallyDisconnectedSpace
  let ev : relativeCohomology R X A S 0 →ₗ[R] (↥Sᶜ → A) :=
    (LinearMap.funLeft R A (Subtype.val : ↥Sᶜ → X)).comp
      ((singularCohomologyZeroEquivFun R X A hJ).toLinearMap.comp
        (relativeCohomology.forget R X A S 0))
  have hev : ∀ (φ : relativeCocycles R X A S 0) (x : ↥Sᶜ), ev (Submodule.Quotient.mk φ) x =
      (φ : singularCochain X A 0) (SingularSimplex.vertexAt x) := fun φ x => rfl
  refine ⟨LinearEquiv.ofBijective ev ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [relativeCohomology.mk_eq_zero_iff, mem_relativeCoboundaries_zero_iff]
    funext τ
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt τ
    by_cases hx : x ∈ S
    · exact relativeCochains_zero_vertexAt φ.2.1 hx
    · exact (hev φ ⟨x, hx⟩).symm.trans (congrFun hc ⟨x, hx⟩)
  · intro g
    have hg : functionCochain A (fun x : X => if hx : x ∈ S then 0 else g ⟨x, hx⟩) ∈
        relativeCocycles R X A S 0 := by
      refine mem_relativeCocycles_iff.2 ⟨?_, ?_⟩
      · rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_zero_eq_zero_iff]
        intro x hx
        rw [functionCochain_vertexAt, dif_pos hx]
      · exact mem_singularCocycles_iff.1
          (mem_singularCocycles_zero_iff.2 fun x y hxy => by rw [hJ x y hxy])
    refine ⟨Submodule.Quotient.mk ⟨_, hg⟩, funext fun x => ?_⟩
    rw [hev]
    change functionCochain A (fun x : X => if hx : x ∈ S then 0 else g ⟨x, hx⟩)
      (SingularSimplex.vertexAt (x : X)) = g x
    rw [functionCochain_vertexAt, dif_neg x.2]

end AlgebraicTopology
