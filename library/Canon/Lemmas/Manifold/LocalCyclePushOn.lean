/-
The local class under a map which is injective at the point on an open set carrying the chain.
-/
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.LocalCyclePush

/-!
# The local class under a map injective at the point on an open set

A map which preserves orientation at an interior point `x` and sends no other point of an open
neighbourhood `W` of `x` to the image of `x` carries a chain of `W` which represents the
orientation at `x` to a chain which represents the orientation at the image, although other
points outside `W` may have the same image.

## Main result

* `Manifold.IsLocalCycleAt.push_of_mem`: the image of the local class.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- **The image of the local class under a map injective at the point on an open set.**  Let `f`
be continuous, differentiable and orientation preserving at the interior point `x`, with `f x`
interior and `x` the only point over `f x` in the open set `W`.  If a chain of `W` represents the
orientation at `x`, its image represents the orientation at `f x`. -/
theorem IsLocalCycleAt.push_of_mem [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {n : ℕ} (hn : finrank ℝ E = n) [T1Space M] {z : singularChain M n}
    {x : M} (f : C(M, M')) (hx : I.IsInteriorPoint x) (hx' : I'.IsInteriorPoint (f x))
    (hf : MDifferentiableAt I I' f x) (ho : o.PreservesAt o' f x) {W : Set M} (hW : IsOpen W)
    (hxW : x ∈ W) (hfx : ∀ y ∈ W, f y = f x → y = x) (hzW : z ∈ singularChainsIn M W n)
    (hz : IsLocalCycleAt o z x) : IsLocalCycleAt o' (singularChainPush n f z) (f x) := by
  set D := interior (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' W
  have hg : ContinuousOn (extChartAt I x).symm D :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).mono Set.inter_subset_left
  have hD : IsOpen D :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage isOpen_interior hW
  have hpD : extChartAt I x x ∈ D :=
    ⟨I.isInteriorPoint_iff.1 hx, by rwa [Set.mem_preimage, extChartAt_to_inv]⟩
  have hDx : ∀ q ∈ D, (extChartAt I x).symm q = x → q = extChartAt I x x := fun q hq h => by
    rw [← (extChartAt I x).right_inv (interior_subset hq.1), h]
  -- a small simplex of `W` which represents the orientation
  subst hn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD _ hpD
  obtain ⟨v, hv⟩ := exists_basis_sum_norm_lt E hr
  have ha : ∀ t, SingularSimplex.affine (frameSimplex v (extChartAt I x x)) t ∈ D := fun t =>
    hball (mem_ball_iff_norm.2 ((norm_affine_frameSimplex_sub_le v _ t).trans_lt hv))
  obtain ⟨c, hc⟩ : ∃ c : ℤ, v.orientation = o.toFun x ∧ c = 1 ∨
      v.orientation = -o.toFun x ∧ c = -1 := by
    rcases v.orientation_eq_or_eq_neg (o.toFun x) with h | h
    · exact ⟨1, Or.inl ⟨h.symm, rfl⟩⟩
    · exact ⟨-1, Or.inr ⟨h ▸ (neg_neg v.orientation).symm, rfl⟩⟩
  obtain ⟨t₀, ht₀, h₀⟩ := exists_pos_affine_frameSimplex_eq v (p := extChartAt I x x)
    (q := extChartAt I x x) fun i => by
      rw [sub_self, map_zero]
      simpa using pow_pos (inv_pos.2 (by positivity : (0 : ℝ) < (finrank ℝ E : ℝ) + 1)) 2
  have hv' : ∀ (i : Fin (finrank ℝ E)) (k : Fin (finrank ℝ E + 1)), (k : ℕ) = i + 1 →
      v i = frameSimplex v (extChartAt I x x) k - frameSimplex v (extChartAt I x x) 0 := by
    intro i k hk
    obtain rfl : k = i.succ := Fin.ext (by simpa using hk)
    exact (frameSimplex_succ_sub_zero v _ i).symm
  set τ := affineSimplexOn hg _ ha
  have hτW : Finsupp.single τ c ∈ singularChainsIn M W _ :=
    single_mem_singularChainsIn_of_forall_mem _ (fun t => by
      simp only [τ, affineSimplexOn, SingularSimplex.toMap_ofMap]; exact (ha t).2) _
  have hτx : IsLocalCycleAt o (Finsupp.single τ c) x :=
    isLocalCycleAt_single_affineSimplexOn_of_eq rfl hg (hD.mem_nhds hpD) (extChartAt_to_inv x) hx
      hDx (ContinuousLinearEquiv.refl ℝ E)
      ((hasFDerivAt_id (𝕜 := ℝ) (extChartAt I x x)).congr_of_eventuallyEq (by
        filter_upwards [hD.mem_nhds hpD] with q hq
        exact (extChartAt I x).right_inv (interior_subset hq.1)))
      _ ha t₀ ht₀ h₀ v hv' c hc
  -- excision: the homology between the chains may be taken in `W`
  obtain ⟨w, u, hu, hw⟩ := hτx.homologousRel rfl hx hz
  obtain ⟨e, -, wW, hwW, wC, hwC, he⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    hW (isOpen_compl_singleton (x := x)) (c := w)
    ((mem_singularChainsIn_iff w).2 fun σ _ t => by
      by_cases h : SingularSimplex.toMap σ t = x
      · exact Or.inl (h ▸ hxW)
      · exact Or.inr h)
    (by
      rw [hw]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.sub_mem _ hzW hτW))
        (Submodule.mem_sup_right hu))
  let b : singularChain M (finrank ℝ E) := singularChainBoundary M (finrank ℝ E + 1) wW
  let b' : singularChain M (finrank ℝ E) := singularChainBoundary M (finrank ℝ E + 1) wC
  have hd : z - Finsupp.single τ c - b = u + b' := by
    have h := congrArg (singularChainBoundary M (finrank ℝ E + 1)) he
    rw [map_sub, map_sub, singularChainBoundary_singularChainBoundary, hw] at h
    have h' : (z - Finsupp.single τ c - u - b - b' : singularChain M (finrank ℝ E)) = 0 := h.symm
    rw [← sub_eq_zero, ← h']
    abel
  have hdmem : z - Finsupp.single τ c - b ∈
      singularChainsIn M (W ∩ {x}ᶜ) (finrank ℝ E) := by
    refine mem_singularChainsIn_inter (Submodule.sub_mem _ (Submodule.sub_mem _ hzW hτW)
      (singularChainBoundary_mem_singularChainsIn (n := finrank ℝ E + 1) hwW)) ?_
    rw [hd]
    exact Submodule.add_mem _ hu
      (singularChainBoundary_mem_singularChainsIn (n := finrank ℝ E + 1) hwC)
  -- the image of the simplex
  have hg' : ContinuousOn (fun q => f ((extChartAt I x).symm q)) D :=
    f.continuous.comp_continuousOn hg
  refine (isLocalCycleAt_single_affineSimplexOn_comp rfl f hx hx' hf ho (hD.mem_nhds hpD) hg'
    (fun q hq h => hDx q hq (hfx _ hq.2 h)) _ ha t₀ ht₀ h₀ v hv' c hc).of_homologousRel
    ⟨singularChainPush _ f wW, singularChainPush _ f
        (z - Finsupp.single τ c - b),
      singularChainPush_mem_singularChainsIn _ f (T := {f x}ᶜ)
        (fun y hy (h : f y = f x) => hy.2 (hfx y hy.1 h)) hdmem, ?_⟩
  have hτ' : singularSimplexMap _ f τ = affineSimplexOn hg' _ ha := by
    refine SingularSimplex.ext_toMap fun t => ?_
    simp only [τ, toMap_singularSimplexMap, affineSimplexOn, SingularSimplex.toMap_ofMap]
    rfl
  rw [singularChainBoundary_singularChainPush, map_sub, map_sub, singularChainPush_single, hτ']
  abel

end Manifold
