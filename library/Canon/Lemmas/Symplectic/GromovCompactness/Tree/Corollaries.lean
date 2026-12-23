/-
Nodal discs with at most one non-constant component, and the convergence to them on the whole disc.
-/
import Canon.Geometry.Manifold.Symplectic.StableDisc
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.DiscAutomorphism
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Limits with at most one non-constant component

A finite tree with two or more vertices has two leaves, and a leaf of a stable nodal disc is not
constant.  So a stable nodal disc whose only non-constant component is a disc consists of this
disc alone, and no stable one has only constant components; a collapsed one with only constant
components is a single constant disc.  Then the convergence of the reparametrised discs takes
place on the whole closed disc.

## Main results

* `JHolomorphic.NodalDisc.eq_inl_of_isStable`,
  `JHolomorphic.NodalDisc.not_isStable_of_forall_isConstant`,
  `JHolomorphic.NodalDisc.exists_forall_eq_inl`.
* `Manifold.TendstoSmoothlyOn.comp_fixed`: composition with a fixed smooth map of a compact set.
* `JHolomorphic.IsGromovLimit.exists_tendstoSmoothlyOn_disc`: a limit with one non-constant
  component, a disc, is reached smoothly on the closed disc.
* `JHolomorphic.exists_tendstoSmoothlyOn_const`: if all components are constant and the
  parameters of the disc are eventually fixed, the discs converge smoothly to a constant.
-/

open Set Metric Filter Matrix
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Manifold.TendstoSmoothlyOn

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {p : Filter ι} {S : Set V}

/-- Smooth convergence only sees the eventual values on the set. -/
theorem congr_eventually {f f' : ι → V → M} {g g' : V → M}
    (h : Manifold.TendstoSmoothlyOn I f g p S) (hf : ∀ᶠ i in p, EqOn (f' i) (f i) S)
    (hg : EqOn g' g S) : Manifold.TendstoSmoothlyOn I f' g' p S := by
  refine ⟨h.1.congr hg, fun z₀ hz₀ => ?_⟩
  obtain ⟨K, hK, hKS, hgs, hev, hu⟩ := h.2 z₀ hz₀
  rw [hg hz₀]
  refine ⟨K, hK, hKS, fun z hz => hg (hKS hz) ▸ hgs z hz, ?_, fun k => ?_⟩
  · filter_upwards [hev, hf] with i hi he z hz
    rw [he (hKS hz)]
    exact ⟨(hi z hz).1, (hi z hz).2.congr he (he (hKS hz))⟩
  · refine ((hu k).congr ?_).congr_right fun z hz =>
      (iteratedFDerivWithin_congr (fun x hx => congrArg _ (hg hx)) (hKS hz) k).symm
    filter_upwards [hf] with i hi z hz
    exact (iteratedFDerivWithin_congr (fun x hx => congrArg _ (hi hx)) (hKS hz) k).symm

/-- Composed with a fixed smooth map of a compact set, a smoothly convergent family converges
smoothly. -/
theorem comp_fixed [IsManifold I ∞ M] {f : ι → W → M} {g : W → M} {T : Set W}
    (hfg : Manifold.TendstoSmoothlyOn I f g p T) {h : V → W} (hh : ContDiffOn ℝ ∞ h S)
    (hST : MapsTo h S T) (hS : IsCompact S) (hSu : UniqueDiffOn ℝ S) (hTu : UniqueDiffOn ℝ T) :
    Manifold.TendstoSmoothlyOn I (fun i => f i ∘ h) (g ∘ h) p S := by
  refine ⟨hfg.1.comp hh.contMDiffOn hST, fun z₀ hz₀ => ?_⟩
  obtain ⟨K, hK, hKT, hgs, hev, hu⟩ := hfg.2 (h z₀) (hST hz₀)
  refine ⟨S ∩ h ⁻¹' K, inter_mem self_mem_nhdsWithin
      ((hh.continuousOn z₀ hz₀).tendsto_nhdsWithin hST hK),
    inter_subset_left, fun z hz => hgs _ hz.2, ?_, fun k => ?_⟩
  · filter_upwards [hev] with i hi z hz
    exact ⟨(hi _ hz.2).1, (hi _ hz.2).2.comp z (hh.contMDiffOn z hz.1) hST⟩
  set e := extChartAt I (g (h z₀)) with he
  have hsrc : e.source = (chartAt H (g (h z₀))).source := extChartAt_source I _
  have hchart : ∀ (w : W → M) (x : W), ContMDiffWithinAt 𝓘(ℝ, W) I ∞ w T x → w x ∈ e.source →
      ContDiffWithinAt ℝ ∞ (e ∘ w) T x := fun w x hw hx =>
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_extChartAt' (hsrc ▸ hx)).comp_contMDiffWithinAt x hw)
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hb : ∀ j : ℕ, ∃ C, 0 ≤ C ∧ ∀ z ∈ S, ‖iteratedFDerivWithin ℝ j h S z‖ ≤ C := fun j => by
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
      (hh.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) hSu)
    exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩
  choose B hB0 hB using hb
  set D : OrderedFinpartition k → ℝ := fun c => ∏ m, B (c.partSize m)
  have hD : 0 ≤ ∑ c, D c := Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun _ _ => hB0 _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set δ := ε / (1 + ∑ c, D c) with hδ
  have hδ0 : 0 < δ := div_pos hε (by linarith)
  have hsmall : ∀ᶠ i in p, ∀ c : OrderedFinpartition k, ∀ w ∈ K,
      dist (iteratedFDerivWithin ℝ c.length (e ∘ g) T w)
        (iteratedFDerivWithin ℝ c.length (e ∘ f i) T w) < δ :=
    eventually_all.2 fun c => Metric.tendstoUniformlyOn_iff.1 (hu c.length) δ hδ0
  filter_upwards [hev, hsmall] with i hi hd z hz
  rw [Function.comp_apply, ← he, ← Function.comp_assoc, ← Function.comp_assoc,
    iteratedFDerivWithin_comp (hchart g _ (hfg.1 _ (hST hz.1)) (hgs _ hz.2)) (hh z hz.1) hTu hSu
      hz.1 hST hk,
    iteratedFDerivWithin_comp (hchart (f i) _ (hi _ hz.2).2 (hi _ hz.2).1) (hh z hz.1) hTu hSu
      hz.1 hST hk, dist_eq_norm]
  simp only [FormalMultilinearSeries.taylorComp, ← Finset.sum_sub_distrib,
    FormalMultilinearSeries.compAlongOrderedFinpartition]
  calc ‖_‖ ≤ ∑ c : OrderedFinpartition k, δ * D c := by
        refine norm_sum_le_of_le _ fun c _ => ?_
        rw [← c.compAlongOrderedFinpartitionL_apply, ← c.compAlongOrderedFinpartitionL_apply,
          ← _root_.sub_apply, ← map_sub, c.compAlongOrderedFinpartitionL_apply]
        refine (c.norm_compAlongOrderedFinpartition_le _ _).trans (mul_le_mul ?_
          (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun m _ => hB _ z hz.1)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) hδ0.le)
        simpa [ftaylorSeriesWithin, dist_eq_norm] using (hd c _ hz.2).le
    _ < ε := by
      rw [← Finset.mul_sum, hδ, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith

end Manifold.TendstoSmoothlyOn

namespace JHolomorphic

variable {M : Type u}

namespace NodalDisc

variable (T : NodalDisc M)

/-- Unless it is the only component, some component other than `a` has one neighbour only. -/
theorem exists_leaf_ne {a β : Fin T.numDiscs ⊕ Fin T.numSpheres} (hβ : β ≠ a) :
    ∃ γ, γ ≠ a ∧ (T.tree.neighborSet γ).ncard = 1 := by
  classical
  have : Nontrivial (Fin T.numDiscs ⊕ Fin T.numSpheres) := ⟨⟨β, a, hβ⟩⟩
  obtain ⟨x, y, hxy, hx, hy⟩ := T.isTree.exists_ne_and_degree_eq_one
  have key : ∀ z, T.tree.degree z = 1 → (T.tree.neighborSet z).ncard = 1 := fun z hz => by
    rw [← hz, ← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  by_cases h : x = a
  · exact ⟨y, h ▸ hxy.symm, key y hy⟩
  · exact ⟨x, h, key x hx⟩

/-- A component with one neighbour in a stable nodal disc is not constant. -/
theorem not_isConstant_of_leaf (hT : T.IsStable) {γ : Fin T.numDiscs ⊕ Fin T.numSpheres}
    (hγ : (T.tree.neighborSet γ).ncard = 1) : ¬ T.IsConstant γ := by
  intro hc
  rcases γ with i | j
  · have h := (hT.2 i).resolve_left (not_not_intro hc)
    have hsplit : T.tree.neighborSet (Sum.inl i) =
        Sum.inl '' {i' | T.tree.Adj (Sum.inl i) (Sum.inl i')} ∪
          Sum.inr '' {j | T.tree.Adj (Sum.inl i) (Sum.inr j)} := by
      ext (x | x) <;> simp
    rw [hsplit, Set.ncard_union_eq (Set.disjoint_left.2 fun x hx hy => by
        obtain ⟨_, -, rfl⟩ := hx; obtain ⟨_, -, h⟩ := hy; cases h),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective] at hγ
    omega
  · exact absurd ((hT.1 j).resolve_left (not_not_intro hc)) (by omega)

/-- A stable nodal disc whose only non-constant component is the disc `a` consists of it alone. -/
theorem eq_inl_of_isStable (hT : T.IsStable) {a : Fin T.numDiscs}
    (ha : ∀ α, ¬ T.IsConstant α ↔ α = Sum.inl a) (β : Fin T.numDiscs ⊕ Fin T.numSpheres) :
    β = Sum.inl a := by
  by_contra hβ
  obtain ⟨γ, hγa, hγ⟩ := T.exists_leaf_ne hβ
  exact hγa ((ha γ).1 (T.not_isConstant_of_leaf hT hγ))

/-- No stable nodal disc has only constant components. -/
theorem not_isStable_of_forall_isConstant (hc : ∀ α, T.IsConstant α) : ¬ T.IsStable := by
  intro hT
  obtain ⟨⟨a, ha⟩⟩ := T.connected_discs.nonempty
  obtain ⟨i, rfl⟩ := ha
  by_cases h : ∃ β : Fin T.numDiscs ⊕ Fin T.numSpheres, β ≠ Sum.inl i
  · obtain ⟨β, hβ⟩ := h
    obtain ⟨γ, -, hγ⟩ := T.exists_leaf_ne hβ
    exact T.not_isConstant_of_leaf hT hγ (hc γ)
  · push Not at h
    have h3 := (hT.2 i).resolve_left (not_not_intro (hc _))
    have e1 : {i' | T.tree.Adj (Sum.inl i) (Sum.inl i')} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hx.ne (h (Sum.inl x)).symm
    have e2 : {j | T.tree.Adj (Sum.inl i) (Sum.inr j)} = ∅ :=
      eq_empty_of_forall_notMem fun x _ => Sum.inr_ne_inl (h (Sum.inr x))
    simp [e1, e2] at h3

/-- A collapsed nodal disc with only constant components is a single disc. -/
theorem exists_forall_eq_inl_of_isCollapsed {p : M} (hT : T.IsCollapsed p)
    (hc : ∀ α, T.IsConstant α) :
    ∃ a, ∀ β : Fin T.numDiscs ⊕ Fin T.numSpheres, β = Sum.inl a := by
  have hone : ∀ i i' : Fin T.numDiscs, i = i' := fun i i' => Fin.ext (by
    have := i.isLt; have := i'.isLt; have := hT.1; omega)
  obtain ⟨⟨a, ha⟩⟩ := T.connected_discs.nonempty
  obtain ⟨i, rfl⟩ := ha
  refine ⟨i, fun β => by_contra fun hβ => ?_⟩
  obtain ⟨γ, hγi, hγ⟩ := T.exists_leaf_ne hβ
  rcases γ with i' | j
  · exact hγi (congrArg _ (hone i' i))
  · exact absurd ((hT.2.2 j).resolve_left (not_not_intro (hc _))) (by omega)

/-- A stable or collapsed nodal disc with only constant components is a single disc. -/
theorem exists_forall_eq_inl (hT : T.IsStable ∨ ∃ p, T.IsCollapsed p)
    (hc : ∀ α, T.IsConstant α) :
    ∃ a, ∀ β : Fin T.numDiscs ⊕ Fin T.numSpheres, β = Sum.inl a := by
  rcases hT with hT | ⟨p, hT⟩
  · exact absurd hT (T.not_isStable_of_forall_isConstant hc)
  · exact T.exists_forall_eq_inl_of_isCollapsed hT hc

/-- A nodal disc with a single component has no nodes. -/
theorem nodes_eq_empty {α : Fin T.numDiscs ⊕ Fin T.numSpheres} (h : ∀ β, β = α) :
    T.nodes α = ∅ := by
  simp only [nodes, image_eq_empty]
  exact eq_empty_of_forall_notMem fun x hx => (T.tree.ne_of_adj hx) (h x).symm

/-- For a single component the domain of convergence is the closed disc. -/
theorem domain_eq_closedBall {a : Fin T.numDiscs}
    (h : ∀ β : Fin T.numDiscs ⊕ Fin T.numSpheres, β = Sum.inl a) :
    {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (z : OnePoint ℂ) ∉ T.nodes (Sum.inl a)} =
      closedBall 0 1 := by
  ext z
  simp [T.nodes_eq_empty h]

end NodalDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SymplecticForm I M} {u : ℕ → ℂ → M} {T : NodalDisc M}

/-- A stable or collapsed Gromov limit whose only non-constant component is a disc is reached
smoothly on the whole closed disc after reparametrisation. -/
theorem IsGromovLimit.exists_tendstoSmoothlyOn_disc (h : IsGromovLimit σ u T)
    (hT : T.IsStable ∨ ∃ p, T.IsCollapsed p) {a : Fin T.numDiscs}
    (ha : ∀ α, ¬ T.IsConstant α ↔ α = Sum.inl a) :
    ∃ ψ : ℕ → GL (Fin 2) ℂ, (∀ n, IsDiscAutomorphism (ψ n)) ∧
      Manifold.TendstoSmoothlyOn I
        (fun n (z : ℂ) => u n ((ψ n • (z : OnePoint ℂ)).elim 0 id)) (T.disc a) atTop
        (closedBall 0 1) := by
  have hT' : T.IsStable := hT.resolve_right fun ⟨p, hp⟩ =>
    (ha (Sum.inl a)).2 rfl ⟨p, hp.2.1 a⟩
  obtain ⟨φ, hφ, hmap, -⟩ := h
  refine ⟨φ (Sum.inl a), hφ a, ?_⟩
  have := hmap a
  rwa [T.domain_eq_closedBall (T.eq_inl_of_isStable hT' ha)] at this

/-- An automorphism of the disc, read in the coordinate of the plane, is smooth on the disc. -/
theorem contDiffOn_discAutomorphism {g : GL (Fin 2) ℂ} (hg : IsDiscAutomorphism g) :
    ContDiffOn ℝ ∞ (fun z : ℂ => (g • (z : OnePoint ℂ)).elim 0 id) (closedBall 0 1) := by
  have hden : ∀ z ∈ closedBall (0 : ℂ) 1, g 1 0 * z + g 1 1 ≠ 0 := fun z hz h0 => by
    have hmem := (Symplectic.GromovCompactness.isDiscAutomorphism_iff.1 hg (z : OnePoint ℂ)).2
      (Symplectic.GromovCompactness.coe_mem_closedDisc.2 (mem_closedBall_zero_iff.1 hz))
    rw [OnePoint.smul_some_eq_ite, if_pos h0] at hmem
    exact Symplectic.GromovCompactness.infty_notMem_closedDisc hmem
  have hd : ContDiffOn ℂ ∞ (fun z : ℂ => (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1))
      (closedBall 0 1) :=
    ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).div
      ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const) hden
  refine (hd.restrict_scalars ℝ).congr fun z hz => ?_
  rw [OnePoint.smul_some_eq_ite, if_neg (hden z hz)]
  rfl

/-- An automorphism of the disc, read in the coordinate of the plane, keeps the disc. -/
theorem mapsTo_discAutomorphism {g : GL (Fin 2) ℂ} (hg : IsDiscAutomorphism g) :
    MapsTo (fun z : ℂ => (g • (z : OnePoint ℂ)).elim 0 id) (closedBall 0 1) (closedBall 0 1) := by
  intro z hz
  obtain ⟨w, hw, he⟩ :=
    (Symplectic.GromovCompactness.isDiscAutomorphism_iff.1 hg (z : OnePoint ℂ)).2
    (Symplectic.GromovCompactness.coe_mem_closedDisc.2 (mem_closedBall_zero_iff.1 hz))
  simpa [← he] using hw

/-- If the discs converge smoothly on the closed disc after reparametrisation by a fixed
automorphism, they converge to the limit moved back by it. -/
theorem tendstoSmoothlyOn_of_reparametrise {φ : ℕ → GL (Fin 2) ℂ} {g : GL (Fin 2) ℂ}
    (hg : IsDiscAutomorphism g) (he : ∀ᶠ n in atTop, φ n = g) {w : ℂ → M}
    (h : Manifold.TendstoSmoothlyOn I
      (fun n (z : ℂ) => reparametrise (u n) (φ n) (z : OnePoint ℂ)) w atTop (closedBall 0 1)) :
    Manifold.TendstoSmoothlyOn I u
      (w ∘ fun z : ℂ => (g⁻¹ • (z : OnePoint ℂ)).elim 0 id) atTop (closedBall 0 1) := by
  have hU : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall])
  have hg' := Symplectic.GromovCompactness.isDiscAutomorphism_inv hg
  refine (h.comp_fixed (contDiffOn_discAutomorphism hg') (mapsTo_discAutomorphism hg')
    (isCompact_closedBall 0 1) hU hU).congr_eventually ?_ (eqOn_refl _ _)
  filter_upwards [he] with n hn z hz
  obtain ⟨x, -, hx⟩ :=
    (Symplectic.GromovCompactness.isDiscAutomorphism_iff.1 hg' (z : OnePoint ℂ)).2
      (Symplectic.GromovCompactness.coe_mem_closedDisc.2 (mem_closedBall_zero_iff.1 hz))
  have hb : g • (x : OnePoint ℂ) = (z : OnePoint ℂ) := by rw [hx, smul_inv_smul]
  simp [reparametrise, hn, ← hx, hb]

/-- If all components of a stable or collapsed limit are constant and the parameters of the disc
are eventually fixed, the discs converge smoothly to a constant. -/
theorem exists_tendstoSmoothlyOn_const (hT : T.IsStable ∨ ∃ p, T.IsCollapsed p)
    (hc : ∀ α, T.IsConstant α) {φ : Fin T.numDiscs → ℕ → GL (Fin 2) ℂ}
    (hauto : ∀ i n, IsDiscAutomorphism (φ i n))
    (hmap : ∀ i, Manifold.TendstoSmoothlyOn I
      (fun n (z : ℂ) => reparametrise (u n) (φ i n) (z : OnePoint ℂ)) (T.disc i) atTop
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (z : OnePoint ℂ) ∉ T.nodes (Sum.inl i)})
    (hfix : ∀ i, ∃ g, ∀ᶠ n in atTop, φ i n = g) :
    ∃ p : M, Manifold.TendstoSmoothlyOn I u (fun _ => p) atTop (closedBall 0 1) := by
  obtain ⟨a, ha⟩ := T.exists_forall_eq_inl hT hc
  obtain ⟨g, he⟩ := hfix a
  obtain ⟨p, hp⟩ := hc (Sum.inl a)
  obtain ⟨n, hn⟩ := he.exists
  have hg : IsDiscAutomorphism g := hn ▸ hauto a n
  have h := hmap a
  rw [T.domain_eq_closedBall ha] at h
  refine ⟨p, (tendstoSmoothlyOn_of_reparametrise hg he h).congr_eventually
    (.of_forall fun _ => eqOn_refl _ _) fun z hz => ?_⟩
  exact (hp _ (mapsTo_discAutomorphism
    (Symplectic.GromovCompactness.isDiscAutomorphism_inv hg) hz)).symm

end JHolomorphic
