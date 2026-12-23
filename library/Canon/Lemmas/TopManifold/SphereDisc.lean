/-
The product of the 2-sphere and the disc as a topological 4-manifold.
-/
import Canon.TopManifold.Orientation
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.SphereChart
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.SingularCohomology.One
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The product of the 2-sphere and the disc

The space `S² × D²` is a compact orientable topological 4-manifold with boundary `S² × S¹`.
The deformation that pushes the disc onto a boundary point shows that every cup square of a
relative cocycle is a relative coboundary, although the relative cohomology of degree 2 is not
zero: a first cohomology class of the boundary circle has a non-zero image there under the
connecting map.

## Main results

* `AlgebraicTopology.cochainCup_self_mem_relativeCoboundaries_of_homotopic_into`: cup squares
  vanish when the space deforms into the subset.
* `TopManifold.SphereDisc.isTopologicalManifold`, `TopManifold.SphereDisc.boundary_eq`,
  `TopManifold.SphereDisc.exists_isOpenEmbedding`: the interior embeds openly in `ℝ⁴`.
* `TopManifold.SphereDisc.cochainCup_self_mem_relativeCoboundaries`,
  `TopManifold.SphereDisc.exists_relativeCocycle_notMem_relativeCoboundaries`.
-/

open Set Topology Metric

universe u v w

noncomputable section

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A] {C : Type v} [AddCommGroup C] [Module R C]

/-- If the identity of `X` is homotopic to a map with values in `S`, then the cup square of a
relative cocycle of `(X, S)` is a relative coboundary. -/
theorem cochainCup_self_mem_relativeCoboundaries_of_homotopic_into (m : A →ₗ[R] A →ₗ[R] C)
    {S : Set X} {n : ℕ} (r : C(X, X)) (hr : ∀ x, r x ∈ S)
    (h : (ContinuousMap.id X).Homotopic r) {φ : singularCochain X A n}
    (hφ : φ ∈ relativeCocycles R X A S n) :
    cochainCup m n n φ φ ∈ relativeCoboundaries R X C S (n + n) := by
  obtain ⟨H⟩ := h
  have hm : ∀ f : C(X, X), MapsTo f (∅ : Set X) ∅ := fun _ _ hx => hx.elim
  have hφ0 : φ ∈ relativeCocycles R X A ∅ n :=
    ⟨relativeCochains_le_of_subset (empty_subset S) n hφ.1, hφ.2⟩
  have key := relativeCohomology.map_eq_of_homotopy R A n (hm (ContinuousMap.id X)) (hm r)
    H.toContinuousMap (fun x => H.apply_zero x) (fun x => H.apply_one x) (fun _ _ hx => hx.elim)
  have hzero : singularCochainMap R A n r φ = 0 := by
    funext σ
    rw [singularCochainMap_apply]
    exact mem_relativeCochains_iff_forall.1 hφ.1 _ fun s => hr _
  have hcl := LinearMap.congr_fun key (Submodule.Quotient.mk ⟨φ, hφ0⟩)
  rw [relativeCohomology.map_mk, relativeCohomology.map_mk,
    relativeCohomology.mk_eq_mk_iff] at hcl
  change singularCochainMap R A n (ContinuousMap.id X) φ - singularCochainMap R A n r φ ∈
    relativeCoboundaries R X A ∅ n at hcl
  rw [singularCochainMap_id, LinearMap.id_apply, hzero, sub_zero] at hcl
  obtain ⟨θ, hθ, hθφ⟩ := exists_coboundaryTo_eq_cochainCup_left m hcl hφ
  exact mem_relativeCoboundaries_iff.2 ⟨θ, hθ.2, hθφ⟩

end AlgebraicTopology

namespace TopManifold

open AlgebraicTopology

/-- The product of the unit sphere of `ℝ³` and the closed unit disc of `ℂ`. -/
abbrev SphereDisc : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × closedBall (0 : ℂ) 1

namespace SphereDisc

/-- The product of the 2-sphere and the disc is a manifold of dimension 4. -/
theorem isTopologicalManifold : IsTopologicalManifold 4 SphereDisc :=
  isTopologicalManifold_of_forall_exists_chart fun p =>
    exists_halfSpaceChart_prod' (k := 2) (m := 2)
      ((exists_sphere_euclideanChart p.1).imp fun _ h => h.1)
      (Manifold3.exists_complexClosedBall_chart p.2)

/-- The boundary of `S² × D²` is `S² × S¹`. -/
theorem boundary_eq : boundary 4 SphereDisc = {p | ‖(p.2 : ℂ)‖ = 1} := by
  ext ⟨x, z⟩
  have h := mem_boundary_prod_iff' (k := 2) (m := 2) (x := x) (y := z)
    ((exists_sphere_euclideanChart x).imp fun _ h => h.1) (Manifold3.exists_complexClosedBall_chart z)
  change (x, z) ∈ boundary 4 SphereDisc ↔ _ at h
  rw [h, boundary_complexClosedBall]
  rfl

/-- The interior of `S² × D²` is homeomorphic to an open subset of `ℝ⁴`, so it is orientable. -/
theorem exists_isOpenEmbedding :
    ∃ g : ↥(manifoldInterior 4 SphereDisc) → EuclideanSpace ℝ (Fin 4), IsOpenEmbedding g := by
  have hint : ∀ p : SphereDisc, p ∈ manifoldInterior 4 SphereDisc ↔ ‖(p.2 : ℂ)‖ < 1 := fun p =>
    ⟨fun h => lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2.2) fun he =>
        h ((Set.ext_iff.1 boundary_eq p).2 he),
      fun h {_} hb => h.ne ((Set.ext_iff.1 boundary_eq p).1 hb)⟩
  -- the interior of the product is the sphere times the open disc, inside the sphere times `ℂ`
  let i : ↥(manifoldInterior 4 SphereDisc) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℂ :=
    fun p => (p.1.1, (p.1.2 : ℂ))
  have hi : IsOpenEmbedding i := by
    refine ⟨(IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal, ?_⟩
    have hrange : range i = univ ×ˢ ball (0 : ℂ) 1 := by
      ext ⟨x, z⟩
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨p, hp⟩
        rw [← hp]
        exact ⟨trivial, mem_ball_zero_iff.2 ((hint p.1).1 p.2)⟩
      · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.2
        exact ⟨⟨(x, ⟨z, mem_closedBall_zero_iff.2 hz1.le⟩), (hint _).2 hz1⟩, rfl⟩
    rw [hrange]
    exact isOpen_univ.prod isOpen_ball
  -- `S² × ℝ × ℝ` is an open subset of `ℝ³ × ℝ`
  let j : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm
      (q.1, Real.expOrderIso q.2) : EuclideanSpace ℝ (Fin 3))
  have hj : IsOpenEmbedding j :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm.isOpenEmbedding.comp
        (IsOpenEmbedding.id.prodMap Real.expOrderIso.toHomeomorph.isOpenEmbedding))
  let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℂ ≃ₜ
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) × ℝ :=
    ((Homeomorph.refl _).prodCongr Complex.equivRealProdCLM.toHomeomorph).trans
      (Homeomorph.prodAssoc _ _ _).symm
  let e₂ : EuclideanSpace ℝ (Fin 3) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3) × ℝ)
      (F := EuclideanSpace ℝ (Fin 4)) (by simp)).toHomeomorph
  exact ⟨fun p => e₂ (Prod.map j id (e₁ (i p))),
    e₂.isOpenEmbedding.comp ((hj.prodMap IsOpenEmbedding.id).comp (e₁.isOpenEmbedding.comp hi))⟩

/-- Every cup square of a relative cocycle of `S² × D²` modulo its boundary is a relative
coboundary. -/
theorem cochainCup_self_mem_relativeCoboundaries {R A C : Type} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup C] [Module R C] (m : A →ₗ[R] A →ₗ[R] C) {n : ℕ}
    {φ : singularCochain SphereDisc A n}
    (hφ : φ ∈ relativeCocycles R SphereDisc A (boundary 4 SphereDisc) n) :
    cochainCup m n n φ φ ∈
      relativeCoboundaries R SphereDisc C (boundary 4 SphereDisc) (n + n) := by
  have hmem : ∀ q : unitInterval × SphereDisc,
      (1 - (q.1 : ℝ)) • (q.2.2 : ℂ) + (q.1 : ℝ) • (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun q =>
    convex_closedBall 0 1 q.2.2.2 (by simp) (by linarith [q.1.2.2]) q.1.2.1 (sub_add_cancel _ _)
  refine cochainCup_self_mem_relativeCoboundaries_of_homotopic_into m
    (⟨fun p => (p.1, ⟨1, by simp⟩), continuous_fst.prodMk continuous_const⟩ : C(SphereDisc, SphereDisc))
    (fun p => by simp [boundary_eq]) ⟨?_⟩ hφ
  exact
    { toFun := fun q => (q.2.1, ⟨_, hmem q⟩)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp }

/-- The relative cohomology of `S² × D²` modulo its boundary in degree 2 is not zero: some
relative cocycle is not a relative coboundary. -/
theorem exists_relativeCocycle_notMem_relativeCoboundaries {R A : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [Nontrivial A] :
    ∃ φ ∈ relativeCocycles R SphereDisc A (boundary 4 SphereDisc) 2,
      φ ∉ relativeCoboundaries R SphereDisc A (boundary 4 SphereDisc) 2 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  obtain ⟨χ, hχ⟩ := Submodule.Quotient.mk_surjective _ ((singularCohomologyOneCircle R A).symm a)
  have hχ0 : (Submodule.Quotient.mk χ : singularCohomologyB R Circle A 1) ≠ 0 := by
    rw [hχ]
    exact fun h => ha ((singularCohomologyOneCircle R A).symm.injective (h.trans (map_zero _).symm))
  have hb : ∀ p : boundary 4 SphereDisc, ‖((p : SphereDisc).2 : ℂ)‖ = 1 := fun p =>
    (Set.ext_iff.1 boundary_eq (p : SphereDisc)).1 p.2
  -- the boundary projects to the circle, with the section over a point of the sphere
  obtain ⟨x₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let q : C(boundary 4 SphereDisc, Circle) :=
    ⟨fun p => ⟨((p : SphereDisc).2 : ℂ), mem_sphere_zero_iff_norm.2 (hb p)⟩, by fun_prop⟩
  let s : C(Circle, boundary 4 SphereDisc) :=
    ⟨fun z => ⟨(x₀, ⟨(z : ℂ), sphere_subset_closedBall z.2⟩),
      (Set.ext_iff.1 boundary_eq _).2 (Circle.norm_coe z)⟩, by fun_prop⟩
  let ι : C(boundary 4 SphereDisc, SphereDisc) :=
    (ContinuousMap.id SphereDisc).restrict (boundary 4 SphereDisc)
  have hι : Function.Injective ι := restrict_id_injective _
  set ψ := singularCochainMap R A 1 q (χ : singularCochain Circle A 1) with hψ
  have hψ0 : singularCoboundary R _ A 1 ψ = 0 := by
    rw [hψ, ← singularCochainMap_singularCoboundary,
      show singularCoboundary R Circle A 1 (χ : singularCochain Circle A 1) = 0 from χ.2, map_zero]
  refine ⟨singularCoboundary R SphereDisc A 1 (singularCochainExtend R A 1 ι ψ), ⟨?_, ?_⟩,
    fun hmem => ?_⟩
  · rw [SetLike.mem_coe, mem_relativeCochains_iff_restrict_eq_zero,
      singularCochainMap_singularCoboundary, singularCochainMap_singularCochainExtend 1 ι hι, hψ0]
  · exact singularCoboundary_singularCoboundary 1 _
  obtain ⟨η, hη, hηe⟩ := mem_relativeCoboundaries_succ_iff.1 hmem
  -- then the class extends to `S² × D²`, whose first cohomology vanishes
  have hθ : singularCochainExtend R A 1 ι ψ - η ∈ singularCocyclesB R SphereDisc A 1 := by
    change singularCoboundary R SphereDisc A 1 _ = 0
    rw [map_sub, hηe, sub_self]
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have : SimplyConnectedSpace SphereDisc := SimplyConnectedSpace.prod
  have hz := @Subsingleton.elim _ (subsingleton_singularCohomology_one R SphereDisc A)
    (Submodule.Quotient.mk ⟨_, hθ⟩) 0
  have hpull := congrArg (singularCohomologyB.map R A 1 (ι.comp s)) hz
  rw [map_zero, singularCohomologyB.map_mk] at hpull
  refine hχ0 (Eq.trans ?_ hpull)
  congr 1
  refine Subtype.ext ?_
  change (χ : singularCochain Circle A 1) = singularCochainMap R A 1 (ι.comp s)
    (singularCochainExtend R A 1 ι ψ - η)
  rw [singularCochainMap_comp, LinearMap.comp_apply, map_sub,
    mem_relativeCochains_iff_restrict_eq_zero.1 hη,
    singularCochainMap_singularCochainExtend 1 ι hι, sub_zero, hψ, ← LinearMap.comp_apply,
    ← singularCochainMap_comp, show q.comp s = ContinuousMap.id Circle from rfl,
    singularCochainMap_id, LinearMap.id_apply]

end SphereDisc

end TopManifold
