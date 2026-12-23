/-
Cup squares on the flat torus of dimension four.
-/
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.Manifold.TorusPeriods
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.SingularCohomology.Relative
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Cup squares on the torus of dimension four

On the torus `ℝ⁴ / ℤ⁴` the winding numbers in the four directions give singular `1`-cocycles,
and the product of the winding numbers in the directions `i` and `j` is a singular `2`-cocycle
`Manifold.FlatTorus.pairCochain i j`, which represents the class of `dx_i ∧ dx_j`.  This file
evaluates the cup products of these cocycles on the cube `Manifold.FlatTorus.cubeCycle 4`, a
fundamental cycle of the torus.

## Main results

* `Manifold.FlatTorus.pairCochain_cubeVertex`: the value of the cocycle of two coordinates on
  two consecutive edges of a simplex of the cube.
* `Manifold.FlatTorus.linearCombination_cochainCup_pairCochain_add_smul`: for the cocycles `a`
  of the coordinates `0, 1` and `b` of the coordinates `2, 3`, the cup square of `a + s b` takes
  the value `2 s` on the cube.
* `Manifold.FlatTorus.mapDomain_permute_cubeCycle`: a permutation of the coordinates multiplies
  the cube by its sign.
* `AlgebraicTopology.sigPos_eq_sigNeg_of_involution`: if a continuous involution carries a chain
  `z` to `-z`, the quadratic form `φ ↦ ⟨φ ∪ φ, z⟩` on cohomology is isometric to its negative.
* `Manifold.FlatTorus.sigPos_eq_sigNeg_of_cubeCycle`: the form of the cube of dimension four has
  as many positive as negative squares.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace SingularSimplex

variable {X : Type u} [TopologicalSpace X] {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- Pulling an affine singular simplex back along a morphism of the simplex category gives the
affine singular simplex on the corresponding vertices. -/
theorem map_affineSimplex (g : C(E, X)) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (p : Fin (n + 1) → E) :
    (TopCat.toSSet.obj (TopCat.of X)).map f.op (affineSimplex g p) =
      affineSimplex g (p ∘ f.toOrderHom) := by
  refine ext_toMap fun s => ?_
  have h : toMap ((TopCat.toSSet.obj (TopCat.of X)).map f.op (affineSimplex g p)) s =
      toMap (affineSimplex g p) (stdSimplex.map f.toOrderHom s) := by
    conv_lhs => rw [← ofMap_toMap (affineSimplex g p)]
    rfl
  rw [h, affineSimplex, toMap_ofMap, affineSimplex, toMap_ofMap]
  exact congrArg g (affine_map p f.toOrderHom s)

end SingularSimplex

namespace AlgebraicTopology

section Reversal

variable {X : Type u} [TopologicalSpace X]

/-- The value of a pulled back cochain on a chain is the value of the cochain on the pushed
forward chain. -/
theorem linearCombination_singularCochainMap (f : C(X, X)) {n : ℕ} (θ : singularCochain X ℝ n)
    (z : singularChain X n) :
    Finsupp.linearCombination ℤ (singularCochainMap ℝ ℝ n f θ) z =
      Finsupp.linearCombination ℤ θ
        (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌)) z) := by
  rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  rfl

/-- The pull-back along a map that carries `S` into itself preserves the cochains relative to
`S`. -/
theorem singularCochainMap_mem_relativeCochains {S : Set X} (f : C(X, X))
    (hfS : ∀ x ∈ S, f x ∈ S) {n : ℕ} {φ : singularCochain X ℝ n}
    (hφ : φ ∈ relativeCochains ℝ X ℝ S n) :
    singularCochainMap ℝ ℝ n f φ ∈ relativeCochains ℝ X ℝ S n := by
  refine LinearMap.mem_ker.2 ((singularCochainMap_restrict_eq_zero_iff ℝ).2 fun σ hσ => ?_)
  rw [singularCochainMap_apply]
  exact (singularCochainMap_restrict_eq_zero_iff ℝ).1 (LinearMap.mem_ker.1 hφ) _
    fun s => hfS _ (hσ s)

/-- **An orientation-reversing involution makes the two signs of the intersection form equal.**
Let `f` be a continuous involution of `X` that carries `S` into itself and carries the chain `z`
to `-z`.  If `Q` is the quadratic form `φ ↦ ⟨φ ∪ φ, z⟩` on `H^m(X, S; ℝ)`, the pull-back along
`f` is an isometry from `Q` to `-Q`, so that `Q` has as many positive as negative squares. -/
theorem sigPos_eq_sigNeg_of_involution {S : Set X} {m : ℕ} (f : C(X, X))
    (hff : ∀ x, f (f x) = x) (hfS : ∀ x ∈ S, f x ∈ S) (z : singularChain X (m + m))
    (hz : Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋m + m⦌)) z = -z)
    (Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S m))
    (hQ : ∀ φ : relativeCocycles ℝ X ℝ S m, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m φ.1 φ.1) z) :
    sigPos Q = sigNeg Q := by
  -- the pull-back on relative cocycles
  have hmem : ∀ φ ∈ relativeCocycles ℝ X ℝ S m,
      singularCochainMap ℝ ℝ m f φ ∈ relativeCocycles ℝ X ℝ S m := fun φ hφ =>
    ⟨singularCochainMap_mem_relativeCochains f hfS hφ.1,
      (singularCocycleMap ℝ ℝ m f ⟨φ, hφ.2⟩).2⟩
  let T₀ : relativeCocycles ℝ X ℝ S m →ₗ[ℝ] relativeCocycles ℝ X ℝ S m :=
    (singularCochainMap ℝ ℝ m f).restrict hmem
  have hT₀ : ∀ φ : relativeCocycles ℝ X ℝ S m,
      (T₀ φ : singularCochain X ℝ m) = singularCochainMap ℝ ℝ m f φ.1 := fun φ => rfl
  have hle : (relativeCoboundaries ℝ X ℝ S m).submoduleOf (relativeCocycles ℝ X ℝ S m) ≤
      ((relativeCoboundaries ℝ X ℝ S m).submoduleOf (relativeCocycles ℝ X ℝ S m)).comap T₀ := by
    intro φ hφ
    change (T₀ φ : singularCochain X ℝ m) ∈ relativeCoboundaries ℝ X ℝ S m
    have hφ' : (φ : singularCochain X ℝ m) ∈ relativeCoboundaries ℝ X ℝ S m := hφ
    rw [hT₀]
    cases m with
    | zero =>
      have h0 : (φ : singularCochain X ℝ 0) = 0 := hφ'
      rw [h0, map_zero]
      exact Submodule.zero_mem _
    | succ p =>
      obtain ⟨χ, hχ, hχφ⟩ := hφ'
      refine ⟨singularCochainMap ℝ ℝ p f χ, singularCochainMap_mem_relativeCochains f hfS hχ, ?_⟩
      rw [← hχφ, singularCochainMap_singularCoboundary]
  let T : relativeCohomology ℝ X ℝ S m →ₗ[ℝ] relativeCohomology ℝ X ℝ S m :=
    Submodule.mapQ _ _ T₀ hle
  have hT : ∀ φ : relativeCocycles ℝ X ℝ S m,
      T (Submodule.Quotient.mk φ) = Submodule.Quotient.mk (T₀ φ) := fun φ => rfl
  have hpush : ∀ (n : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌),
      (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌)
        ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) σ) = σ := fun n σ =>
    SingularSimplex.ext_toMap fun s => hff _
  have hinv : Function.Involutive T := by
    intro x
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hT, hT]
    congr 1
    refine Subtype.ext (funext fun σ => ?_)
    rw [hT₀, hT₀, singularCochainMap_apply, singularCochainMap_apply, hpush]
  have hQT : ∀ x, Q (T x) = -Q x := by
    intro x
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hT, hQ, hQ, hT₀]
    have hnat : cochainCup (LinearMap.mul ℝ ℝ) m m (singularCochainMap ℝ ℝ m f φ.1)
        (singularCochainMap ℝ ℝ m f φ.1) =
        singularCochainMap ℝ ℝ (m + m) f (cochainCup (LinearMap.mul ℝ ℝ) m m φ.1 φ.1) :=
      funext fun σ => cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom f))
        (LinearMap.mul ℝ ℝ) m m φ.1 φ.1 σ
    rw [hnat, linearCombination_singularCochainMap, hz, map_neg]
  let iso : QuadraticMap.IsometryEquiv Q (-Q) :=
    { LinearEquiv.ofInvolutive T hinv with
      map_app' := fun x => by
        change (-Q) (T x) = Q x
        rw [neg_apply, hQT, neg_neg] }
  exact (QuadraticMap.Equivalent.sigPos_eq ⟨iso⟩).trans sigPos_neg

end Reversal

end AlgebraicTopology

namespace Manifold

namespace FlatTorus

open scoped Manifold
open AlgebraicTopology Module

section Pair

variable {d : ℕ}

/-- The projection of the torus of dimension `d` to the torus of two of its coordinates. -/
def coordPair (i j : Fin d) : C(FlatTorus d, TorusCup.Torus) where
  toFun q := (q i, q j)
  continuous_toFun := (continuous_apply i).prodMk (continuous_apply j)

/-- An affine triangle of `ℝᵈ` read in the torus and projected to two coordinates is the affine
triangle of the projected vertices read through the covering of the torus of dimension two. -/
theorem map_coordPair_affineSimplex (i j : Fin d) (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin d)) :
    (TopCat.toSSet.map (TopCat.ofHom (coordPair i j))).app (op ⦋2⦌)
        (SingularSimplex.affineSimplex (projMap d) ![P₀, P₁, P₂]) =
      SingularSimplex.tri TorusCup.cover (P₀ i, P₀ j) (P₁ i, P₁ j) (P₂ i, P₂ j) := by
  refine SingularSimplex.ext_toMap fun s => ?_
  change coordPair i j (SingularSimplex.toMap
      (SingularSimplex.affineSimplex (projMap d) ![P₀, P₁, P₂]) s) =
    SingularSimplex.toMap (SingularSimplex.tri TorusCup.cover (P₀ i, P₀ j) (P₁ i, P₁ j)
      (P₂ i, P₂ j)) s
  rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap, SingularSimplex.tri,
    SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  change coordPair i j (proj (SingularSimplex.affine ![P₀, P₁, P₂] s)) =
    TorusCup.cover (SingularSimplex.affine ![(P₀ i, P₀ j), (P₁ i, P₁ j), (P₂ i, P₂ j)] s)
  have h1 : (SingularSimplex.affine ![(P₀ i, P₀ j), (P₁ i, P₁ j), (P₂ i, P₂ j)] s).1 =
      SingularSimplex.affine ![P₀, P₁, P₂] s i := by
    simp [SingularSimplex.affine_apply, Fin.sum_univ_three]
  have h2 : (SingularSimplex.affine ![(P₀ i, P₀ j), (P₁ i, P₁ j), (P₂ i, P₂ j)] s).2 =
      SingularSimplex.affine ![P₀, P₁, P₂] s j := by
    simp [SingularSimplex.affine_apply, Fin.sum_univ_three]
  refine Prod.ext ?_ ?_
  · change ((SingularSimplex.affine ![P₀, P₁, P₂] s i : ℝ) : UnitAddCircle) = _
    rw [← h1]
    rfl
  · change ((SingularSimplex.affine ![P₀, P₁, P₂] s j : ℝ) : UnitAddCircle) = _
    rw [← h2]
    rfl

/-- The singular `2`-cochain of the torus of dimension `d` given by the coordinates `i` and
`j`: the product of the winding number in the direction `i` and the winding number in the
direction `j`, with real values.  It represents the class of the form `dx_i ∧ dx_j`. -/
noncomputable def pairCochain (i j : Fin d) : singularCochain (FlatTorus d) ℝ 2 :=
  fun σ => ((cochainCup (LinearMap.mul ℤ ℤ) 1 1 TorusCup.windCochainOne TorusCup.windCochainTwo
    ((TopCat.toSSet.map (TopCat.ofHom (coordPair i j))).app (op ⦋2⦌) σ) : ℤ) : ℝ)

/-- The cochain of two coordinates is a cocycle. -/
theorem pairCochain_mem_singularCocycles (i j : Fin d) :
    pairCochain i j ∈ singularCocyclesB ℝ (FlatTorus d) ℝ 2 :=
  intCast_mem_singularCocycles ℝ (singularCocycleMap ℤ ℤ (1 + 1) (coordPair i j)
    ⟨_, cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ) TorusCup.windCochainOne_mem
      TorusCup.windCochainTwo_mem⟩).2

/-- A point of the plane with integer coordinates goes to the base point of the torus. -/
theorem cover_intCast (a b : ℤ) : TorusCup.cover ((a : ℝ), (b : ℝ)) = TorusCup.base := by
  refine Prod.ext ?_ ?_
  · exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨a, by simp⟩
  · exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨b, by simp⟩

/-- **The value on a triangle with vertices in the lattice.**  On the affine triangle with
vertices `P₀`, `P₁`, `P₂` with integer coordinates, read in the torus, the cochain of the
coordinates `i` and `j` takes the value `(P₁ - P₀)_i (P₂ - P₁)_j`. -/
theorem pairCochain_affineSimplex (i j : Fin d) (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin d))
    (n₀ n₁ n₂ : Fin d → ℤ) (h₀ : ∀ l, P₀ l = n₀ l) (h₁ : ∀ l, P₁ l = n₁ l)
    (h₂ : ∀ l, P₂ l = n₂ l) :
    pairCochain i j (SingularSimplex.affineSimplex (projMap d) ![P₀, P₁, P₂]) =
      ((n₁ i - n₀ i : ℤ) : ℝ) * ((n₂ j - n₁ j : ℤ) : ℝ) := by
  have hc₀ : TorusCup.cover (P₀ i, P₀ j) = TorusCup.base := by
    rw [h₀, h₀]; exact cover_intCast _ _
  have hc₁ : TorusCup.cover (P₁ i, P₁ j) = TorusCup.base := by
    rw [h₁, h₁]; exact cover_intCast _ _
  have hc₂ : TorusCup.cover (P₂ i, P₂ j) = TorusCup.base := by
    rw [h₂, h₂]; exact cover_intCast _ _
  change ((cochainCup (LinearMap.mul ℤ ℤ) 1 1 TorusCup.windCochainOne TorusCup.windCochainTwo
    ((TopCat.toSSet.map (TopCat.ofHom (coordPair i j))).app (op ⦋2⦌)
      (SingularSimplex.affineSimplex (projMap d) ![P₀, P₁, P₂])) : ℤ) : ℝ) = _
  rw [map_coordPair_affineSimplex, TorusCup.cochainCup_one_one_apply, SingularSimplex.δ_two_tri,
    SingularSimplex.δ_zero_tri,
    TorusCup.windCochainOne_seg _ _ hc₀ hc₁ (n₁ i - n₀ i) (by simp [h₀, h₁]),
    TorusCup.windCochainTwo_seg _ _ hc₁ hc₂ (n₂ j - n₁ j) (by simp [h₁, h₂]),
    LinearMap.mul_apply', Int.cast_mul]

/-- **The value on two consecutive edges of a simplex of the cube.**  On the triangle of three
consecutive vertices `a`, `a + 1`, `a + 2` of the simplex of the permutation `π`, the cochain of
the coordinates `i` and `j` is `1` if `π a = i` and `π (a + 1) = j`, and `0` otherwise. -/
theorem pairCochain_cubeVertex (π : Equiv.Perm (Fin d)) (i j a b : Fin d)
    (hab : (b : ℕ) = (a : ℕ) + 1) :
    pairCochain i j (SingularSimplex.affineSimplex (projMap d)
        ![cubeVertex π a.castSucc, cubeVertex π a.succ, cubeVertex π b.succ]) =
      (if i = π a then 1 else 0) * (if j = π b then 1 else 0) := by
  have hv : ∀ (k : Fin (d + 1)) (l : Fin d), cubeVertex π k l =
      (((if ((π.symm l : Fin d) : ℕ) < (k : ℕ) then 1 else 0 : ℤ)) : ℝ) := by
    intro k l
    rw [cubeVertex_apply]
    split_ifs <;> simp
  have key : ∀ (c : Fin d) (l : Fin d),
      ((if ((π.symm l : Fin d) : ℕ) < ((c.succ : Fin (d + 1)) : ℕ) then 1 else 0 : ℤ)) -
        (if ((π.symm l : Fin d) : ℕ) < ((c.castSucc : Fin (d + 1)) : ℕ) then 1 else 0) =
      if l = π c then 1 else 0 := by
    intro c l
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases h : l = π c
    · subst h
      simp
    · have h' : ((π.symm l : Fin d) : ℕ) ≠ (c : ℕ) := fun h'' =>
        h (by rw [← Fin.ext h'', Equiv.apply_symm_apply])
      rw [if_neg h]
      by_cases h2 : ((π.symm l : Fin d) : ℕ) < (c : ℕ)
      · rw [if_pos h2, if_pos (by omega), sub_self]
      · rw [if_neg h2, if_neg (by omega), sub_self]
  have hb : (a.succ : Fin (d + 1)) = b.castSucc := Fin.ext (by simp [hab])
  rw [pairCochain_affineSimplex i j _ _ _ _ _ _ (hv _) (hv _) (hv _), key a i]
  rw [hb, key b j]
  push_cast
  rfl

end Pair

section Permute

variable {d : ℕ}

/-- The homeomorphism of the torus that permutes the coordinates. -/
def permute (τ : Equiv.Perm (Fin d)) : C(FlatTorus d, FlatTorus d) where
  toFun q := fun x => q (τ x)
  continuous_toFun := continuous_pi fun x => continuous_apply (τ x)

/-- A permutation of the coordinates carries the simplex of `π` of the cube to the simplex of
`τ⁻¹ π`. -/
theorem map_permute_affineSimplex_cubeVertex (τ π : Equiv.Perm (Fin d)) :
    (TopCat.toSSet.map (TopCat.ofHom (permute τ))).app (op ⦋d⦌)
        (SingularSimplex.affineSimplex (projMap d) (cubeVertex π)) =
      SingularSimplex.affineSimplex (projMap d) (cubeVertex (τ⁻¹ * π)) := by
  refine SingularSimplex.ext_toMap fun s => ?_
  change permute τ (SingularSimplex.toMap
      (SingularSimplex.affineSimplex (projMap d) (cubeVertex π)) s) =
    SingularSimplex.toMap (SingularSimplex.affineSimplex (projMap d) (cubeVertex (τ⁻¹ * π))) s
  rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap, SingularSimplex.affineSimplex,
    SingularSimplex.toMap_ofMap]
  funext x
  change ((SingularSimplex.affine (cubeVertex π) s (τ x) : ℝ) : AddCircle (1 : ℝ)) =
    ((SingularSimplex.affine (cubeVertex (τ⁻¹ * π)) s x : ℝ) : AddCircle (1 : ℝ))
  rw [affine_cubeVertex_apply, affine_cubeVertex_apply]
  have h : (τ⁻¹ * π).symm x = π.symm (τ x) := by
    change (τ⁻¹ * π)⁻¹ x = _
    rw [mul_inv_rev, inv_inv]
    rfl
  rw [h]

/-- **A permutation of the coordinates multiplies the cube by its sign.** -/
theorem mapDomain_permute_cubeCycle (τ : Equiv.Perm (Fin d)) :
    Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom (permute τ))).app (op ⦋d⦌))
        (cubeCycle d) = ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • cubeCycle d := by
  have h1 := Equiv.sum_comp (Equiv.mulLeft τ⁻¹)
    (fun π : Equiv.Perm (Fin d) => (((Equiv.Perm.sign τ : ℤˣ) : ℤ) *
      ((Equiv.Perm.sign π : ℤˣ) : ℤ)) • affineChain (projMap d) (cubeVertex π))
  have e : ((Equiv.Perm.sign τ : ℤˣ) : ℤ) * ((Equiv.Perm.sign τ : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [cubeCycle, map_sum, Finset.smul_sum]
  simp only [smul_smul]
  rw [← h1]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [map_zsmul, affineChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    map_permute_affineSimplex_cubeVertex, Equiv.coe_mulLeft, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_inv, Units.val_mul, ← mul_assoc, e, one_mul]
  rfl

end Permute

section Four

/-- The cup product of two `2`-cochains on an affine `4`-simplex: the first on the triangle of
the first three vertices times the second on the triangle of the last three vertices. -/
theorem cochainCup_two_two_affineSimplex {X : Type} [TopologicalSpace X] {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (g : C(E, X)) (θ θ' : singularCochain X ℝ 2) (p : Fin 5 → E) :
    cochainCup (LinearMap.mul ℝ ℝ) 2 2 θ θ' (SingularSimplex.affineSimplex g p) =
      θ (SingularSimplex.affineSimplex g ![p 0, p 1, p 2]) *
        θ' (SingularSimplex.affineSimplex g ![p 2, p 3, p 4]) := by
  have h1 : p ∘ (frontFace 2 (2 + 2)).toOrderHom = ![p 0, p 1, p 2] := by
    funext i
    fin_cases i <;> rfl
  have h2 : p ∘ (backFace 2 (2 + 2)).toOrderHom = ![p 2, p 3, p 4] := by
    funext i
    fin_cases i <;> rfl
  rw [cochainCup_apply, SingularSimplex.map_affineSimplex, SingularSimplex.map_affineSimplex, h1,
    h2, LinearMap.mul_apply']

/-- The value of a real cochain on the cube of dimension four. -/
theorem linearCombination_cubeCycle_four (χ : singularCochain (FlatTorus 4) ℝ 4) :
    Finsupp.linearCombination ℤ χ (cubeCycle 4) =
      ∑ π : Equiv.Perm (Fin 4), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        χ (SingularSimplex.affineSimplex (projMap 4) (cubeVertex π)) := by
  rw [cubeCycle, map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [map_zsmul, affineChain, Finsupp.linearCombination_single, one_smul]

/-- The signed count of the permutations with prescribed values: the sign of the permutation
with these values. -/
theorem sum_sign_smul_ite (ρ : Equiv.Perm (Fin 4)) :
    ∑ π : Equiv.Perm (Fin 4), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      (((if ρ 0 = π 0 then 1 else 0) * (if ρ 1 = π 1 then 1 else 0) *
        ((if ρ 2 = π 2 then 1 else 0) * (if ρ 3 = π 3 then 1 else 0)) : ℝ)) =
      (((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℝ) := by
  rw [Finset.sum_eq_single ρ]
  · simp
  · intro π _ hπ
    have : ¬(ρ 0 = π 0 ∧ ρ 1 = π 1 ∧ ρ 2 = π 2 ∧ ρ 3 = π 3) := by
      rintro ⟨h0, h1, h2, h3⟩
      refine hπ (Equiv.ext fun x => ?_)
      fin_cases x
      exacts [h0.symm, h1.symm, h2.symm, h3.symm]
    by_cases h0 : ρ 0 = π 0
    · by_cases h1 : ρ 1 = π 1
      · by_cases h2 : ρ 2 = π 2
        · have h3 : ρ 3 ≠ π 3 := fun h3 => this ⟨h0, h1, h2, h3⟩
          simp [h3]
        · simp [h2]
      · simp [h1]
    · simp [h0]
  · intro h
    exact absurd (Finset.mem_univ ρ) h

/-- No permutation takes the same value at `0` and at `2`. -/
theorem sum_sign_smul_ite_eq_zero (i j l : Fin 4) :
    ∑ π : Equiv.Perm (Fin 4), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      (((if i = π 0 then 1 else 0) * (if j = π 1 then 1 else 0) *
        ((if i = π 2 then 1 else 0) * (if l = π 3 then 1 else 0)) : ℝ)) = 0 := by
  refine Finset.sum_eq_zero fun π _ => ?_
  by_cases h0 : i = π 0
  · have h2 : i ≠ π 2 := fun h2 => by
      have := π.injective (h0.symm.trans h2)
      exact absurd this (by decide)
    simp [h2]
  · simp [h0]

/-- **Cup squares on the torus of dimension four.**  For the cochains `a` of the coordinates
`0, 1` and `b` of the coordinates `2, 3` and every real `s`, the cup square of `a + s b` takes
the value `2 s` on the cube: `a ∪ a` and `b ∪ b` vanish on it and `a ∪ b`, `b ∪ a` take the
value `1`. -/
theorem linearCombination_cochainCup_pairCochain_add_smul (s : ℝ) :
    Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) 2 2 (pairCochain (0 : Fin 4) 1 + s • pairCochain 2 3)
          (pairCochain (0 : Fin 4) 1 + s • pairCochain 2 3)) (cubeCycle 4) = 2 * s := by
  have hf : ∀ (π : Equiv.Perm (Fin 4)) (i j : Fin 4), pairCochain i j
      (SingularSimplex.affineSimplex (projMap 4) ![cubeVertex π 0, cubeVertex π 1,
        cubeVertex π 2]) = (if i = π 0 then 1 else 0) * (if j = π 1 then 1 else 0) :=
    fun π i j => pairCochain_cubeVertex π i j 0 1 rfl
  have hb : ∀ (π : Equiv.Perm (Fin 4)) (i j : Fin 4), pairCochain i j
      (SingularSimplex.affineSimplex (projMap 4) ![cubeVertex π 2, cubeVertex π 3,
        cubeVertex π 4]) = (if i = π 2 then 1 else 0) * (if j = π 3 then 1 else 0) :=
    fun π i j => pairCochain_cubeVertex π i j 2 3 rfl
  let G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Equiv.Perm (Fin 4) → ℝ := fun i j k l π =>
    ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      (((if i = π 0 then 1 else 0) * (if j = π 1 then 1 else 0) *
        ((if k = π 2 then 1 else 0) * (if l = π 3 then 1 else 0)) : ℝ))
  have h1 : ∑ π, G 0 1 2 3 π = 1 :=
    (sum_sign_smul_ite (1 : Equiv.Perm (Fin 4))).trans (by simp)
  have h2 : ∑ π, G 2 3 0 1 π = 1 := by
    have h := sum_sign_smul_ite (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3)
    have e0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 0 = 2 := by decide
    have e1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 := by decide
    have e2 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 2 = 0 := by decide
    have e3 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 := by decide
    rw [e0, e1, e2, e3, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)] at h
    exact h.trans (by simp)
  have h3 : ∑ π, G 0 1 0 1 π = 0 := sum_sign_smul_ite_eq_zero (0 : Fin 4) 1 1
  have h4 : ∑ π, G 2 3 2 3 π = 0 := sum_sign_smul_ite_eq_zero (2 : Fin 4) 3 3
  have hterm : ∀ π : Equiv.Perm (Fin 4), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      cochainCup (LinearMap.mul ℝ ℝ) 2 2 (pairCochain (0 : Fin 4) 1 + s • pairCochain 2 3)
        (pairCochain (0 : Fin 4) 1 + s • pairCochain 2 3)
        (SingularSimplex.affineSimplex (projMap 4) (cubeVertex π)) =
      G 0 1 0 1 π + s * G 0 1 2 3 π + s * G 2 3 0 1 π + s ^ 2 * G 2 3 2 3 π := by
    intro π
    rw [cochainCup_two_two_affineSimplex]
    simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf, hb, zsmul_eq_mul]
    ring
  rw [linearCombination_cubeCycle_four, Finset.sum_congr rfl fun π _ => hterm π,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, h3, h4]
  ring

/-- The torus has no boundary: every cochain is a cochain relative to the boundary. -/
theorem mem_relativeCochains_boundary {d n : ℕ} (φ : singularCochain (FlatTorus d) ℝ n) :
    φ ∈ relativeCochains ℝ (FlatTorus d) ℝ ((𝓡 d).boundary (FlatTorus d)) n := by
  refine LinearMap.mem_ker.2 ((singularCochainMap_restrict_eq_zero_iff ℝ).2 fun σ hσ => ?_)
  have h := hσ stdSimplex.barycenter
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact absurd h (Set.notMem_empty _)

/-- **Cup squares on the torus of dimension four.**  For every real `s` there is a `2`-cocycle
of the torus of dimension four, relative to its empty boundary, whose cup square takes the value
`2 s` on the cube: the cocycle `a + s b` for the cocycles `a` and `b` of the coordinates `0, 1`
and `2, 3`. -/
theorem exists_relativeCocycles_cochainCup_self_cubeCycle (s : ℝ) :
    ∃ φ : relativeCocycles ℝ (FlatTorus 4) ℝ ((𝓡 4).boundary (FlatTorus 4)) 2,
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) (cubeCycle 4) =
        2 * s :=
  ⟨⟨pairCochain (0 : Fin 4) 1 + s • pairCochain 2 3, mem_relativeCochains_boundary _,
    Submodule.add_mem _ (pairCochain_mem_singularCocycles 0 1)
      (Submodule.smul_mem _ s (pairCochain_mem_singularCocycles 2 3))⟩,
    linearCombination_cochainCup_pairCochain_add_smul s⟩

/-- **The form of the cube has as many positive as negative squares.**  If `Q` is the quadratic
form `φ ↦ ⟨φ ∪ φ, cube⟩` on `H²` of the torus of dimension four, then `Q` and `-Q` are
isometric, by the exchange of two coordinates, which carries the cube to minus the cube. -/
theorem sigPos_eq_sigNeg_of_cubeCycle
    (Q : QuadraticForm ℝ
      (relativeCohomology ℝ (FlatTorus 4) ℝ ((𝓡 4).boundary (FlatTorus 4)) 2))
    (hQ : ∀ φ : relativeCocycles ℝ (FlatTorus 4) ℝ ((𝓡 4).boundary (FlatTorus 4)) 2,
      Q (Submodule.Quotient.mk φ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1)
          (cubeCycle 4)) :
    sigPos Q = sigNeg Q := by
  refine sigPos_eq_sigNeg_of_involution (m := 2) (permute (Equiv.swap (0 : Fin 4) 1))
    (fun x => ?_) (fun x hx => ?_) (cubeCycle 4) ?_ Q hQ
  · funext y
    change x (Equiv.swap (0 : Fin 4) 1 (Equiv.swap (0 : Fin 4) 1 y)) = x y
    rw [Equiv.swap_apply_self]
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (Set.notMem_empty _)
  · rw [mapDomain_permute_cubeCycle, Equiv.Perm.sign_swap (by decide)]
    simp

end Four

end FlatTorus

end Manifold
