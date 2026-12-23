/-
The dimension of a holonomy manifold, read from the loop group space.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondencePieces
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceSum
import Canon.Lemmas.StatementNotions.LoopGroup.PartFibreProduct

/-!
# The dimension of a holonomy manifold

The differential of a proper moment map determines the dimension of the holonomy manifold, so a
map that is only locally defined and carries one moment map to the other preserves it.  That
dimension determines the model space of a nonempty loop group space, for every group.

## Main results

* `StatementNotions.LoopGroup.exists_linearEquiv_mfderiv_momentMap`.
* `StatementNotions.LoopGroup.dimension_eq_of_linearEquiv`.
* `StatementNotions.LoopGroup.nonempty_model_equiv`.
-/

noncomputable section

open Set Function Module LieGroup Filter Topology
open TopologicalSpace (Opens)
open scoped Manifold ContDiff

universe v

namespace StatementNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- The differential of the restricted moment map is that of the moment map. -/
theorem mfderiv_momentMap_restrict (N : HamiltonianLoopSpace.{v} m s) (U : Opens N.carrier)
    (x : U) :
    (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) (fun z : U => N.momentMap z) x :
      N.Model →L[ℝ] LoopConnection E s) =
      mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap (x : N.carrier) := by
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, N.Model)) x
    ((N.isHamiltonian.contMDiff_momentMap (x : N.carrier)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at h1
  exact h1

/-- A map with a local inverse that carries one moment map to the other near a point identifies
their differentials there by an isomorphism of the model spaces. -/
theorem exists_linearEquiv_mfderiv_momentMap {N N' : HamiltonianLoopSpace.{v} m s}
    (f : N.carrier → N'.carrier) (g : N'.carrier → N.carrier) (x : N.carrier)
    (hf : MDifferentiableAt 𝓘(ℝ, N.Model) 𝓘(ℝ, N'.Model) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, N'.Model) 𝓘(ℝ, N.Model) g (f x))
    (hgf : g ∘ f =ᶠ[𝓝 x] id) (hfg : f ∘ g =ᶠ[𝓝 (f x)] id)
    (hΨ : N'.momentMap ∘ f =ᶠ[𝓝 x] N.momentMap) :
    ∃ L : N.Model ≃ₗ[ℝ] N'.Model, ∀ u : N.Model,
      mfderiv 𝓘(ℝ, N'.Model) 𝓘(ℝ, LoopConnection E s) N'.momentMap (f x) (L u) =
        mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x u := by
  let D : N.Model →L[ℝ] N'.Model := mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N'.Model) f x
  let D' : N'.Model →L[ℝ] N.Model := mfderiv 𝓘(ℝ, N'.Model) 𝓘(ℝ, N.Model) g (f x)
  have hl : ∀ u, D' (D u) = u := fun u => by
    have h := mfderiv_comp_apply x hg hf u
    rw [hgf.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  have hr : ∀ u, D (D' u) = u := fun u => by
    have h := mfderiv_comp_apply_of_eq (g := f) (f := g) (f x) hf hg hgf.self_of_nhds u
    rw [hfg.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  refine ⟨{ D.toLinearMap with invFun := D', left_inv := hl, right_inv := hr }, fun u => ?_⟩
  have h := mfderiv_comp_apply x
    ((N'.isHamiltonian.contMDiff_momentMap (f x)).mdifferentiableAt (by simp)) hf u
  rw [hΨ.mfderiv_eq] at h
  exact h.symm

variable [ConnectedSpace G]

/-- Two loop group spaces with proper moment maps whose differentials agree at two points, up to
an isomorphism of the model spaces, have holonomy manifolds of the same dimension. -/
theorem dimension_eq_of_linearEquiv {d d' : ℕ} {N N' : HamiltonianLoopSpace.{v} m s}
    {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [MulAction G M] {Φ : M → G} {q : N.carrier → M}
    {M' : Type v} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin d')) M']
    [IsManifold (𝓡 d') ∞ M'] [MulAction G M'] {Φ' : M' → G} {q' : N'.carrier → M'}
    (hq : IsHolonomyManifold 𝓘(ℝ, N.Model) (𝓡 d) m N.form N.momentMap Φ q)
    (hq' : IsHolonomyManifold 𝓘(ℝ, N'.Model) (𝓡 d') m N'.form N'.momentMap Φ' q')
    (hN : IsProperMap N.momentMap) (hN' : IsProperMap N'.momentMap)
    (x : N.carrier) (y : N'.carrier) (L : N.Model ≃ₗ[ℝ] N'.Model)
    (hL : ∀ u : N.Model,
      mfderiv 𝓘(ℝ, N'.Model) 𝓘(ℝ, LoopConnection E s) N'.momentMap y (L u) =
        mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x u) : d = d' := by
  let P : N.Model →L[ℝ] LoopConnection E s :=
    mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x
  let P' : N'.Model →L[ℝ] LoopConnection E s :=
    mfderiv 𝓘(ℝ, N'.Model) 𝓘(ℝ, LoopConnection E s) N'.momentMap y
  have h1 : finrank ℝ (LinearMap.ker P.toLinearMap) + finrank ℝ E =
      d + finrank ℝ (LoopConnection E s ⧸ LinearMap.range P.toLinearMap) :=
    hq.finrank_ker_mfderiv_momentMap hN x
  have h2 : finrank ℝ (LinearMap.ker P'.toLinearMap) + finrank ℝ E =
      d' + finrank ℝ (LoopConnection E s ⧸ LinearMap.range P'.toLinearMap) :=
    hq'.finrank_ker_mfderiv_momentMap hN' y
  have hcomp : P.toLinearMap = P'.toLinearMap.comp L.toLinearMap :=
    LinearMap.ext fun u => (hL u).symm
  rw [hcomp, LinearMap.range_comp_of_range_eq_top _ L.range, LinearMap.ker_comp,
    (Submodule.comap_equiv_eq_map_symm L _ ▸
      (L.symm.submoduleMap (LinearMap.ker P'.toLinearMap)).finrank_eq.symm :
      finrank ℝ ((LinearMap.ker P'.toLinearMap).comap L.toLinearMap) =
        finrank ℝ (LinearMap.ker P'.toLinearMap))] at h1
  omega

omit [ConnectedSpace G] in
/-- For a group of dimension zero the model of a fibre product is that of the manifold below. -/
theorem nonempty_model_equiv_euclidean [Subsingleton E] {d : ℕ}
    {N : HamiltonianLoopSpace.{v} m s} {M : QuasiHamiltonianSpace.{v} m d}
    {q : N.carrier → M.carrier} (h : N.IsFibreProduct M q) (x : N.carrier) :
    Nonempty (N.Model ≃L[ℝ] EuclideanSpace ℝ (Fin d)) := by
  have : IsEmpty (Fin (finrank ℝ E)) := by
    rw [finrank_zero_of_subsingleton]
    infer_instance
  let Q : N.Model →L[ℝ] EuclideanSpace ℝ (Fin d) := mfderiv 𝓘(ℝ, N.Model) (𝓡 d) q x
  have key : ∀ v, ∃! u, Q u = v := fun v => by
    obtain ⟨u, ⟨hu, -⟩, huniq⟩ := (h.2.2.2 x v (0 : LoopConnection E s)).2
      (Subsingleton.elim (α := E) _ _)
    exact ⟨u, hu, fun u' hu' =>
      huniq u' ⟨hu', Subsingleton.elim (α := LoopConnection E s) _ _⟩⟩
  have hinj : Injective Q := fun a b hab => (key (Q b)).unique hab rfl
  exact ⟨ContinuousLinearEquiv.ofBijective Q (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 fun v => (key v).exists)⟩

/-- Nonempty loop group spaces with proper moment maps over holonomy manifolds of one dimension
have isomorphic model spaces. -/
theorem nonempty_model_equiv {d : ℕ} {N N' : HamiltonianLoopSpace.{v} m s}
    {M M' : QuasiHamiltonianSpace.{v} m d} {q : N.carrier → M.carrier}
    {q' : N'.carrier → M'.carrier}
    (hq : IsHolonomyManifold 𝓘(ℝ, N.Model) (𝓡 d) m N.form N.momentMap M.momentMap q)
    (hq' : IsHolonomyManifold 𝓘(ℝ, N'.Model) (𝓡 d) m N'.form N'.momentMap M'.momentMap q')
    (hN : IsProperMap N.momentMap) (hN' : IsProperMap N'.momentMap)
    (x : N.carrier) (x' : N'.carrier) : Nonempty (N.Model ≃L[ℝ] N'.Model) := by
  have h := isFibreProduct_of_isHolonomyManifold N M hq hN
  have h' := isFibreProduct_of_isHolonomyManifold N' M' hq' hN'
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hE | hE
  · have : Subsingleton E := (finrank_zero_iff (R := ℝ)).1 hE
    exact ⟨(nonempty_model_equiv_euclidean h x).some.trans
      (nonempty_model_equiv_euclidean h' x').some.symm⟩
  · exact ⟨(h.nonempty_model_equiv hE x).some.trans (h'.nonempty_model_equiv hE x').some.symm⟩

end StatementNotions.LoopGroup

end
