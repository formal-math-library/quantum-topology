/-
Sums of loop group spaces over holonomy manifolds of one dimension.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceParts
import Canon.Lemmas.StatementNotions.LoopGroup.Dimension

/-!
# One model space for each dimension

For every group the loop group spaces with proper moment maps over holonomy manifolds of one
dimension are the pieces of one such space, which has one holonomy manifold, of that dimension.

## Main results

* `StatementNotions.LoopGroup.isIsomorphic_restrict_of_forall_mem`.
* `StatementNotions.LoopGroup.exists_sum_of_dimension`.
-/

noncomputable section

open Set Function Module LieGroup
open TopologicalSpace (Opens)
open scoped Manifold ContDiff

universe v

namespace StatementNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- An invariant open subset with all points is isomorphic to the space. -/
theorem isIsomorphic_restrict_of_forall_mem (N : HamiltonianLoopSpace.{v} m s)
    (V : Opens N.carrier) (hV : ∀ (γ : SobolevLoop E G s), ∀ x ∈ V, γ • x ∈ V)
    (h : ∀ x, x ∈ V) : (N.restrict V hV).IsIsomorphic N := by
  let f : V ≃ₘ⟮𝓘(ℝ, N.Model), 𝓘(ℝ, N.Model)⟯ N.carrier :=
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, h x⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := fun x => (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 contMDiffAt_id }
  exact ⟨f, fun _ _ => rfl, rfl, fun _ => rfl⟩

variable [ConnectedSpace G]

/-- **One model space for each dimension.** Loop group spaces with proper moment maps, finitely
many nonempty, whose holonomy manifolds have the dimension `d` are the pieces of one space with
proper moment map and a compact holonomy manifold of dimension `d`. -/
theorem exists_sum_of_dimension (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {d : ℕ}
    (N : ℕ → HamiltonianLoopSpace.{v} m s) (M : ℕ → QuasiHamiltonianSpace.{v} m d)
    (q : ∀ j, (N j).carrier → (M j).carrier)
    (hH : ∀ j, IsHolonomyManifold 𝓘(ℝ, (N j).Model) (𝓡 d) m (N j).form (N j).momentMap
      (M j).momentMap (q j))
    (hp : ∀ j, IsProperMap (N j).momentMap) (hfin : {j | Nonempty (N j).carrier}.Finite) :
    ∃ (K : HamiltonianLoopSpace.{v} m s) (V : ℕ → Opens K.carrier)
      (hV : ∀ (j : ℕ) (γ : SobolevLoop E G s), ∀ x ∈ V j, γ • x ∈ V j)
      (M' : QuasiHamiltonianSpace.{v} m d) (q' : K.carrier → M'.carrier),
      Pairwise (Function.onFun Disjoint V) ∧ (⨆ j, V j) = ⊤ ∧ IsProperMap K.momentMap ∧
        CompactSpace M'.carrier ∧ M'.IsHolonomyManifoldOf K q' ∧
        ∀ j, (N j).IsIsomorphic (K.restrict (V j) (hV j)) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ j, Nonempty (N j).carrier → Nonempty (N j₀).carrier := by
    by_cases h : ∃ j, Nonempty (N j).carrier
    · exact h.imp fun _ hj _ _ => hj
    · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ h⟩
  obtain ⟨K, V, hV, hd, hcov, hprop, hiso⟩ := HamiltonianLoopSpace.exists_sum N (N j₀).Model
    fun j hj => (nonempty_model_equiv (hH j) (hH j₀) (hp j) (hp j₀) hj.some (hj₀ j hj).some).some
  have hK : IsProperMap K.momentMap := hprop hfin hp
  obtain ⟨P, e, hP⟩ := HolonomyParts.exists_of_isProperMap hm K hK
  -- every point lies over the part of dimension `d`
  have hall : ∀ x, x ∈ P.preimage d := fun x => by
    obtain ⟨d', hx'⟩ := Opens.mem_iSup.1
      (P.iSup_eq_top ▸ Opens.mem_top x : x ∈ ⨆ d, P.preimage d)
    obtain ⟨j, hx⟩ := Opens.mem_iSup.1 (hcov ▸ Opens.mem_top x : x ∈ ⨆ j, V j)
    suffices d = d' by subst this; exact hx'
    obtain ⟨f, -, -, hΨ⟩ := hiso j
    let z : (N j).carrier := f.symm ⟨x, hx⟩
    have hfz : f z = ⟨x, hx⟩ := f.apply_symm_apply _
    obtain ⟨L, hL⟩ := exists_linearEquiv_mfderiv_momentMap (N' := K.restrict (V j) (hV j))
      f f.symm z (f.mdifferentiable (by simp) z) (f.symm.mdifferentiable (by simp) (f z))
      (Filter.Eventually.of_forall f.symm_apply_apply)
      (Filter.Eventually.of_forall f.apply_symm_apply) (Filter.Eventually.of_forall hΨ)
    refine dimension_eq_of_linearEquiv (hH j) (P.isHolonomyManifold d') (hp j)
      (K.isProperMap_restrict hK P.pairwise_disjoint P.iSup_eq_top d') z ⟨x, hx'⟩ L fun u => ?_
    refine Eq.trans ?_ (hL u)
    exact (DFunLike.congr_fun (mfderiv_momentMap_restrict K (P.preimage d') ⟨x, hx'⟩) (L u)).trans
      ((DFunLike.congr_fun (mfderiv_momentMap_restrict K (V j) ⟨x, hx⟩) (L u)).symm.trans
        (by rw [← hfz]; rfl))
  obtain ⟨-, hcd, τ, hτ, -, hQ⟩ := hP d
  obtain ⟨q', hq'⟩ := QuasiHamiltonianSpace.IsHolonomyManifoldOf.exists_of_isIsomorphic
    (M := P.space d τ hQ) ⟨P.isHolonomyManifold d, hτ⟩
    (isIsomorphic_restrict_of_forall_mem K (P.preimage d) (P.smul_mem d) hall)
  exact ⟨K, V, hV, P.space d τ hQ, q', hd, hcov, hK, hcd, hq', hiso⟩

end StatementNotions.LoopGroup

end
