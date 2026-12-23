/-
Homotopy invariance of relative singular cohomology.
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.Topology.PairHomotopy

/-!
# Homotopy invariance of relative cohomology

Two maps of pairs `(X, S) → (Y, T)` which are homotopic through maps of pairs induce the same
homomorphism `H^n(Y, T; A) → H^n(X, S; A)`.  The proof composes a relative cocycle with the prism
operator of the homotopy.  It follows that a homotopy equivalence of pairs induces an
isomorphism, that homotopy equivalent pointed spaces have isomorphic cohomology relative to the
base points, and that the relative cohomology of `(X, S)` vanishes when the identity of `X` can
be deformed into `S` through maps of pairs.

## Main results

* `AlgebraicTopology.relativeCohomology.map_eq_of_homotopy`,
  `AlgebraicTopology.relativeCohomology.map_eq_of_homotopicOfPairs`.
* `AlgebraicTopology.relativeCohomology.bijective_map_of_homotopyEquiv`.
* `AlgebraicTopology.relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv`.
* `AlgebraicTopology.relativeCohomology.subsingleton_of_homotopy`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- Composing a cochain with a homomorphism `L` of integral chains: the cochain whose value on a
simplex `τ` is the value of `φ` on `L τ` takes on a chain `c` the value of `φ` on `L c`. -/
theorem linearCombination_linearCombination_single {m k : ℕ}
    (L : singularChain X m →ₗ[ℤ] singularChain Y k) (φ : singularCochain Y A k)
    (c : singularChain X m) :
    Finsupp.linearCombination ℤ
        (fun τ => Finsupp.linearCombination ℤ φ (L (Finsupp.single τ 1))) c =
      Finsupp.linearCombination ℤ φ (L c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, map_add, hc, hc']
  | single τ a =>
    rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one τ a, map_smul, map_smul]

/-- The value of a pulled back cochain on a simplex, as a value on a chain. -/
theorem singularCochainMap_apply_eq_linearCombination (n : ℕ) (f : C(X, Y))
    (φ : singularCochain Y A n) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    singularCochainMap R A n f φ σ =
      Finsupp.linearCombination ℤ φ (singularChainPush n f (Finsupp.single σ 1)) := by
  rw [singularChainPush_single, Finsupp.linearCombination_single, one_smul,
    singularCochainMap_apply]

variable (R A)

/-- **Homotopy invariance of relative cohomology.**  Let `f, g : X → Y` map `S` into `T`, and let
`H : [0, 1] × X → Y` be a homotopy from `f` to `g` which maps `S` into `T` at every time.  Then
`f` and `g` induce the same homomorphism `H^n(Y, T; A) → H^n(X, S; A)`. -/
theorem relativeCohomology.map_eq_of_homotopy {S : Set X} {T : Set Y} (n : ℕ) {f g : C(X, Y)}
    (hf : Set.MapsTo f S T) (hg : Set.MapsTo g S T) (H : C(unitInterval × X, Y))
    (h0 : ∀ x, H (0, x) = f x) (h1 : ∀ x, H (1, x) = g x) (hH : ∀ t, ∀ x ∈ S, H (t, x) ∈ T) :
    relativeCohomology.map R A n f hf = relativeCohomology.map R A n g hg := by
  have hs0 : homotopySlice H 0 = f := ContinuousMap.ext h0
  have hs1 : homotopySlice H 1 = g := ContinuousMap.ext h1
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, relativeCohomology.map_mk, eq_comm,
    relativeCohomology.mk_eq_mk_iff]
  change singularCochainMap R A n g (φ : singularCochain Y A n) -
    singularCochainMap R A n f (φ : singularCochain Y A n) ∈ relativeCoboundaries R X A S n
  have hφrel : (φ : singularCochain Y A n) ∈ relativeCochains R Y A T n := φ.2.1
  have hφcocycle : singularCoboundary R Y A n (φ : singularCochain Y A n) = 0 := φ.2.2
  cases n with
  | zero =>
    have hzero : singularCochainMap R A 0 g (φ : singularCochain Y A 0) -
        singularCochainMap R A 0 f (φ : singularCochain Y A 0) = 0 := by
      funext σ
      rw [Pi.sub_apply, singularCochainMap_apply_eq_linearCombination,
        singularCochainMap_apply_eq_linearCombination, ← map_sub, ← hs0, ← hs1,
        ← singularChainBoundary_prismOperator_zero,
        ← linearCombination_singularCoboundary_eq (R := R), hφcocycle]
      simp
    rw [hzero]
    exact Submodule.zero_mem _
  | succ m =>
    refine mem_relativeCoboundaries_iff.2 ⟨fun τ => Finsupp.linearCombination ℤ
      (φ : singularCochain Y A (m + 1)) (prismOperator H m (Finsupp.single τ 1)), ?_, ?_⟩
    · refine mem_relativeCochains_iff_forall.2 fun τ hτ => ?_
      exact linearCombination_eq_zero_of_mem_relativeCochains hφrel
        (prismOperator_mem_singularChainsIn H m (fun x hx t => hH t x hx)
          (single_mem_singularChainsIn_of_forall_mem τ hτ 1))
    · funext σ
      have hσ : ∀ ψ : singularCochain X A (m + 1),
          ψ σ = Finsupp.linearCombination ℤ ψ (Finsupp.single σ 1) := fun ψ => by
        rw [Finsupp.linearCombination_single, one_smul]
      rw [singularCoboundaryTo_succ, hσ (singularCoboundary R X A m _),
        linearCombination_singularCoboundary_eq, linearCombination_linearCombination_single,
        Pi.sub_apply, singularCochainMap_apply_eq_linearCombination,
        singularCochainMap_apply_eq_linearCombination, ← map_sub, ← hs0, ← hs1]
      have hprism := singularChainBoundary_prismOperator_succ H m (Finsupp.single σ 1)
      have hzero : Finsupp.linearCombination ℤ (φ : singularCochain Y A (m + 1))
          (singularChainBoundary Y (m + 2) (prismOperator H (m + 1) (Finsupp.single σ 1))) =
          0 := by
        rw [← linearCombination_singularCoboundary_eq (R := R), hφcocycle]
        simp
      rw [hprism, map_sub] at hzero
      exact (sub_eq_zero.1 hzero).symm

/-- Maps of pairs which are homotopic through maps of pairs induce the same homomorphism of
relative cohomology. -/
theorem relativeCohomology.map_eq_of_homotopicOfPairs {S : Set X} {T : Set Y} (n : ℕ)
    {f g : C(X, Y)} (hf : Set.MapsTo f S T) (hg : Set.MapsTo g S T)
    (h : ContinuousMap.HomotopicOfPairs f g S T) :
    relativeCohomology.map R A n f hf = relativeCohomology.map R A n g hg := by
  obtain ⟨H, h0, h1, hH⟩ := ContinuousMap.exists_map_of_homotopicOfPairs h
  exact relativeCohomology.map_eq_of_homotopy R A n hf hg H h0 h1 hH

/-- **A homotopy equivalence of pairs induces an isomorphism of relative cohomology.**  If
`f : (X, S) → (Y, T)` and `g : (Y, T) → (X, S)` are maps of pairs whose two composites are
homotopic to the identities through maps of pairs, then `f` induces a bijection
`H^n(Y, T; A) → H^n(X, S; A)`. -/
theorem relativeCohomology.bijective_map_of_homotopyEquiv {S : Set X} {T : Set Y} (n : ℕ)
    (f : C(X, Y)) (g : C(Y, X)) (hf : Set.MapsTo f S T) (hg : Set.MapsTo g T S)
    (hgf : ContinuousMap.HomotopicOfPairs (g.comp f) (ContinuousMap.id X) S S)
    (hfg : ContinuousMap.HomotopicOfPairs (f.comp g) (ContinuousMap.id Y) T T) :
    Function.Bijective (relativeCohomology.map R A n f hf) := by
  have hgf' : Set.MapsTo (g.comp f) S S := hg.comp hf
  have hfg' : Set.MapsTo (f.comp g) T T := hf.comp hg
  have hidX : Set.MapsTo (ContinuousMap.id X) S S := fun _ hx => hx
  have hidY : Set.MapsTo (ContinuousMap.id Y) T T := fun _ hy => hy
  have h1 : (relativeCohomology.map R A n f hf).comp (relativeCohomology.map R A n g hg) =
      LinearMap.id := by
    rw [← relativeCohomology.map_comp R A n g f hg hf hgf',
      relativeCohomology.map_eq_of_homotopicOfPairs R A n hgf' hidX hgf,
      relativeCohomology.map_id]
  have h2 : (relativeCohomology.map R A n g hg).comp (relativeCohomology.map R A n f hf) =
      LinearMap.id := by
    rw [← relativeCohomology.map_comp R A n f g hf hg hfg',
      relativeCohomology.map_eq_of_homotopicOfPairs R A n hfg' hidY hfg,
      relativeCohomology.map_id]
  refine ⟨fun a b hab => ?_, fun c => ⟨relativeCohomology.map R A n g hg c, ?_⟩⟩
  · have := congrArg (relativeCohomology.map R A n g hg) hab
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, h2] at this
  · rw [← LinearMap.comp_apply, h1, LinearMap.id_apply]

/-- Pointed spaces which are homotopy equivalent as pointed spaces have isomorphic cohomology
relative to their base points. -/
theorem relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv {x₀ : X} {y₀ : Y}
    (h : Nonempty (ContinuousMap.BasedHomotopyEquiv x₀ y₀)) (n : ℕ) :
    Nonempty (relativeCohomology R Y A {y₀} n ≃ₗ[R] relativeCohomology R X A {x₀} n) := by
  obtain ⟨e⟩ := h
  have hf : Set.MapsTo e.toFun.1 {x₀} {y₀} := fun x hx => by
    rw [Set.mem_singleton_iff] at hx ⊢
    rw [hx, e.toFun.2]
  have hg : Set.MapsTo e.invFun.1 {y₀} {x₀} := fun y hy => by
    rw [Set.mem_singleton_iff] at hy ⊢
    rw [hy, e.invFun.2]
  exact ⟨LinearEquiv.ofBijective (relativeCohomology.map R A n e.toFun.1 hf)
    (relativeCohomology.bijective_map_of_homotopyEquiv R A n e.toFun.1 e.invFun.1 hf hg
      e.left_inv e.right_inv)⟩

/-- **Vanishing by a deformation.**  If a homotopy `H : [0, 1] × X → X` starts at the identity,
maps `S` into `S` at every time and ends at a map with values in `S`, then the relative
cohomology of `(X, S)` vanishes. -/
theorem relativeCohomology.subsingleton_of_homotopy {S : Set X} (n : ℕ)
    (H : C(unitInterval × X, X)) (h0 : ∀ x, H (0, x) = x) (hH : ∀ t, ∀ x ∈ S, H (t, x) ∈ S)
    (h1 : ∀ x, H (1, x) ∈ S) : Subsingleton (relativeCohomology R X A S n) := by
  have hg : Set.MapsTo (homotopySlice H 1) S S := fun x hx => hH 1 x hx
  have hid : Set.MapsTo (ContinuousMap.id X) S S := fun _ hx => hx
  have key := relativeCohomology.map_eq_of_homotopy R A n (f := ContinuousMap.id X)
    (g := homotopySlice H 1) hid hg H h0 (fun _ => rfl) hH
  refine subsingleton_of_forall_eq 0 fun c => ?_
  have hc : c = relativeCohomology.map R A n (homotopySlice H 1) hg c := by
    rw [← key, relativeCohomology.map_id, LinearMap.id_apply]
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [hc, relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
  have hzero : singularCochainMap R A n (homotopySlice H 1) (φ : singularCochain X A n) = 0 := by
    funext σ
    rw [singularCochainMap_apply]
    exact mem_relativeCochains_iff_forall.1 φ.2.1 _ fun s => h1 _
  change singularCochainMap R A n (homotopySlice H 1) (φ : singularCochain X A n) ∈ _
  rw [hzero]
  exact Submodule.zero_mem _

end AlgebraicTopology
