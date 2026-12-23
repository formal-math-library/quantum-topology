/-
The strip between two crossings of an edge of a cut system by a simple closed curve.
-/
import Canon.Lemmas.Skein.FiniteGeneration.EdgeTransverse
import Canon.Lemmas.Skein.Fibred.StrandGraph

/-!
# The strip between two crossings of an edge

Let `K` be a closed curve of a thickened surface in general position with respect to a cut system
(`Skein.CutSystem.IsGood`) whose shadow has no crossings, and let the shadow cross an edge of the
cut system in two points.  In the plane chart around the edge the shadow is, near the edge, a
family of graphs over the coordinate across the edge.  This is the local picture from which the
strip swap (`Skein.StripSwap.Strip`) starts.

## Main results

* `Skein.exists_contDiff_localInverse`: a smooth function of the line with nonzero derivative at
  a point has, near the point, an inverse which is a smooth function of the whole line.
* `Skein.exists_contDiff_graph_of_deriv_snd_ne_zero`: a smooth curve of the plane is, near a
  parameter at which its second coordinate has nonzero derivative, a graph over the second
  coordinate.
* `Skein.CutSystem.planeCoord_fst_ne`: two different points of a shadow without crossings on an
  edge have different coordinates along the edge.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein

/-- **A smooth local inverse.**  Let `f` be a function of the line which is smooth on the open
set `U`, and let `a` be a point of `U` at which the derivative of `f` is not zero.  Then there is
a smooth function `ρ` of the whole line with `ρ (f a) = a` which inverts `f` near `a`: `f (ρ t) = t`
for `t` near `f a`, where the derivative of `ρ` is not zero, and `ρ (f s) = s` for `s` near `a`.
Its derivative at `f a` is the inverse of the derivative of `f` at `a`. -/
theorem exists_contDiff_localInverse {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {a : ℝ} (ha : a ∈ U) (hd : deriv f a ≠ 0) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ρ (f a) = a ∧ deriv ρ (f a) = (deriv f a)⁻¹ ∧
      (∀ᶠ t in 𝓝 (f a), ρ t ∈ U ∧ f (ρ t) = t ∧ deriv ρ t ≠ 0) ∧ ∀ᶠ s in 𝓝 a, ρ (f s) = s := by
  have hfat : ∀ s ∈ U, ContDiffAt ℝ ∞ f s := fun s hs => hf.contDiffAt (hU.mem_nhds hs)
  have hs : HasStrictDerivAt f (deriv f a) a := (hfat a ha).hasStrictDerivAt (by simp)
  set e : OpenPartialHomeomorph ℝ ℝ := (hs.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph f
    with he
  have hea : a ∈ e.source := (hs.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
  have hcoe : ∀ s, e s = f s := fun s => rfl
  -- the points near `a` at which the derivative is not zero
  have hcd : ContinuousOn (deriv f) U := hf.continuousOn_deriv_of_isOpen hU (by simp)
  set V : Set ℝ := e.source ∩ (U ∩ deriv f ⁻¹' {0}ᶜ) with hV
  have hVo : IsOpen V := e.open_source.inter (hcd.isOpen_inter_preimage hU isOpen_compl_singleton)
  set W : Set ℝ := e.target ∩ e.symm ⁻¹' V with hW
  have hWo : IsOpen W := e.isOpen_inter_preimage_symm hVo
  have hfaW : f a ∈ W := by
    refine ⟨e.map_source hea, ?_⟩
    change e.symm (e a) ∈ V
    rw [e.left_inv hea]
    exact ⟨hea, ha, hd⟩
  have hder : ∀ t ∈ W, HasDerivAt e (deriv f (e.symm t)) (e.symm t) := fun t ht =>
    ((hfat _ ht.2.2.1).differentiableAt (by simp)).hasDerivAt
  have hsymm : ∀ t ∈ W, ContDiffAt ℝ ∞ e.symm t := fun t ht =>
    e.contDiffAt_symm_deriv ht.2.2.2 ht.1 (hder t ht) (hfat _ ht.2.2.1)
  obtain ⟨ρ, hρ, hρeq⟩ := Fibred.exists_contDiff_eventuallyEq_of_Icc_subset hWo (le_refl (f a))
    (by rw [Icc_self]; exact singleton_subset_iff.2 hfaW) hsymm
  have hρ0 : ρ =ᶠ[𝓝 (f a)] e.symm := hρeq (f a) ⟨le_rfl, le_rfl⟩
  have hsa : e.symm (f a) = a := e.left_inv hea
  refine ⟨ρ, hρ, ?_, ?_, ?_, ?_⟩
  · rw [hρ0.eq_of_nhds]
    exact hsa
  · have h1 := (e.hasDerivAt_symm hfaW.1 hfaW.2.2.2 (hder (f a) hfaW)).deriv
    rw [hsa] at h1
    rw [hρ0.deriv_eq, h1]
  · filter_upwards [hWo.mem_nhds hfaW, hρ0.eventually_nhds] with t htW ht
    have ht' : ρ =ᶠ[𝓝 t] e.symm := ht
    have h1 : ρ t = e.symm t := ht'.eq_of_nhds
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]
      exact htW.2.2.1
    · rw [h1, ← hcoe, e.right_inv htW.1]
    · rw [ht'.deriv_eq, (e.hasDerivAt_symm htW.1 htW.2.2.2 (hder t htW)).deriv]
      exact inv_ne_zero htW.2.2.2
  · have h1 : ∀ᶠ s in 𝓝 a, ρ (f s) = e.symm (f s) := (hfat a ha).continuousAt.eventually hρ0
    filter_upwards [h1, e.open_source.mem_nhds hea] with s hs1 hs2
    rw [hs1, ← hcoe, e.left_inv hs2]

/-- **A plane curve as a graph over the second coordinate.**  Let `φ` be a curve of the plane
which is smooth on the open set `U` of parameters, and let `σ` be a parameter in `U` at which the
second coordinate of `φ` has nonzero derivative.  Then, near `σ`, the curve is the graph of a
smooth function `g` over the second coordinate, with a smooth parametrisation `ρ`: for `t` near
the second coordinate of `φ σ` the point `φ (ρ t)` is `(g t, t)`, and `ρ` has nonzero derivative;
and every parameter `s` near `σ` is `ρ` of the second coordinate of `φ s`. -/
theorem exists_contDiff_graph_of_deriv_snd_ne_zero {φ : ℝ → ℝ × ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) {σ : ℝ} (hσ : σ ∈ U) (hd : deriv (fun s => (φ s).2) σ ≠ 0) :
    ∃ ρ g : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ g ∧ ρ (φ σ).2 = σ ∧ g (φ σ).2 = (φ σ).1 ∧
      deriv ρ (φ σ).2 = (deriv (fun s => (φ s).2) σ)⁻¹ ∧
      (∀ᶠ t in 𝓝 (φ σ).2, ρ t ∈ U ∧ φ (ρ t) = (g t, t) ∧ deriv ρ t ≠ 0) ∧
      ∀ᶠ s in 𝓝 σ, ρ (φ s).2 = s := by
  have hφ₂ : ContDiffOn ℝ ∞ (fun s => (φ s).2) U := contDiff_snd.comp_contDiffOn hφ
  obtain ⟨ρ, hρ, hρσ, hρd, hev, hinv⟩ := exists_contDiff_localInverse hU hφ₂ hσ hd
  -- the first coordinate along the parametrisation
  have hUρ : IsOpen (ρ ⁻¹' U) := hU.preimage hρ.continuous
  have hmem : (φ σ).2 ∈ ρ ⁻¹' U := by
    change ρ (φ σ).2 ∈ U
    rw [hρσ]
    exact hσ
  have hg₀ : ∀ t ∈ ρ ⁻¹' U, ContDiffAt ℝ ∞ (fun t => (φ (ρ t)).1) t := fun t ht =>
    contDiffAt_fst.comp t ((hφ.contDiffAt (hU.mem_nhds ht)).comp t hρ.contDiffAt)
  obtain ⟨g, hg, hgeq⟩ := Fibred.exists_contDiff_eventuallyEq_of_Icc_subset hUρ
    (le_refl (φ σ).2) (by rw [Icc_self]; exact singleton_subset_iff.2 hmem) hg₀
  have hg0 : g =ᶠ[𝓝 (φ σ).2] fun t => (φ (ρ t)).1 := hgeq _ ⟨le_rfl, le_rfl⟩
  refine ⟨ρ, g, hρ, hg, hρσ, ?_, hρd, ?_, hinv⟩
  · rw [hg0.eq_of_nhds, hρσ]
  · filter_upwards [hev, hg0] with t ht hgt
    refine ⟨ht.1, ?_, ht.2.2⟩
    rw [hgt]
    exact Prod.ext rfl ht.2.1

/-- The parameters of an edge between two parameters of the edge are parameters of the edge. -/
theorem Icc_subset_edgeDom {ray : Bool} {x₁ x₂ : ℝ} (h₁ : x₁ ∈ edgeDom ray)
    (h₂ : x₂ ∈ edgeDom ray) : Icc x₁ x₂ ⊆ edgeDom ray := by
  cases ray
  · exact fun x hx => ⟨h₁.1.trans hx.1, hx.2.trans h₂.2⟩
  · exact fun x hx => le_trans (show (-1 : ℝ) ≤ x₁ from h₁) hx.1

/-- An end point of an edge which lies between two parameters of the edge is one of them. -/
theorem eq_or_eq_of_mem_edgeEnds {ray : Bool} {x x₁ x₂ : ℝ} (hx : x ∈ edgeEnds ray)
    (h₁ : x₁ ∈ edgeDom ray) (h₂ : x₂ ∈ edgeDom ray) (h : x ∈ Icc x₁ x₂) : x = x₁ ∨ x = x₂ := by
  cases ray
  · rcases hx with rfl | rfl
    · exact Or.inl (le_antisymm h.1 h₁.1 ▸ rfl)
    · exact Or.inr (le_antisymm h.2 h₂.2)
  · rw [edgeEnds_true, mem_singleton_iff] at hx
    subst hx
    exact Or.inl (le_antisymm h.1 (show (-1 : ℝ) ≤ x₁ from h₁) ▸ rfl)

end Skein

namespace Skein.CutSystem

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {cs : CutSystem I F} {o : Manifold.Orientation I F}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- **Two points of a simple shadow on an edge.**  Let the shadow of the closed curve `K` have no
crossings.  Two points of the shadow on an edge of a cut system, at parameters which do not
differ by an integer, have different coordinates along the edge. -/
theorem planeCoord_fst_ne {K : Fin 1 → ℝ → F × ℝ} (hcr : crossingSet Prod.fst K = ∅)
    {a : cs.Edge} {s₁ s₂ : ℝ} (h12 : ¬ ∃ k : ℤ, s₂ = s₁ + k) (h₁ : (K 0 s₁).1 ∈ cs.edgeSet a)
    (h₂ : (K 0 s₂).1 ∈ cs.edgeSet a) :
    (planeCoord (cs.edge a) (K 0 s₁).1).1 ≠ (planeCoord (cs.edge a) (K 0 s₂).1).1 := by
  have hpc : IsPlaneChart I (cs.edge a) := cs.isPlaneChart_edge a
  obtain ⟨x₁, -, hx₁⟩ := cs.mem_edgeSet_iff.1 h₁
  obtain ⟨x₂, -, hx₂⟩ := cs.mem_edgeSet_iff.1 h₂
  rw [← hx₁, ← hx₂, hpc.planeCoord_apply, hpc.planeCoord_apply]
  intro h
  change x₁ = x₂ at h
  have hmem : (K 0 s₁).1 ∈ crossingSet Prod.fst K :=
    ⟨0, 0, s₁, s₂, rfl, by rw [← hx₂, ← hx₁, h], fun hk => h12 hk.2⟩
  rw [hcr] at hmem
  exact hmem

/-- **The strip between two crossings of an edge, the first before the second.**  Let `K` be a
closed curve of the thickened surface in general position with respect to a cut system, whose
shadow has no crossings, and let the shadow meet the edge `a` at the parameters `s₁` and `s₂`,
the first point lying before the second on the edge.  In the plane chart `(x, y)` around the
edge there is a strip `|y| < d` in which the shadow near the two points consists of two graphs
`x = g₁ y` and `x = g₂ y` with `g₁ < g₂`, run through by the parameters `ρ₁ y` and `ρ₂ y` with
nonzero speed; the part of the shadow between the two graphs lies on finitely many pairwise
disjoint graphs `x = h r y` strictly between them; and the closed region between the two graphs
meets no other edge, meets the edge `a` exactly in the line `y = 0`, and contains no end point of
an edge. -/
theorem IsGood.exists_strip_graphs_of_lt [T2Space F] (hE : Module.finrank ℝ E = 2)
    {K : Fin 1 → ℝ → F × ℝ} (hK : cs.IsGood o K) (hcr : crossingSet Prod.fst K = ∅)
    {a : cs.Edge} {s₁ s₂ : ℝ} (h₁ : (K 0 s₁).1 ∈ cs.edgeSet a) (h₂ : (K 0 s₂).1 ∈ cs.edgeSet a)
    (hlt : (planeCoord (cs.edge a) (K 0 s₁).1).1 < (planeCoord (cs.edge a) (K 0 s₂).1).1) :
    ∃ (d : ℝ) (ρ₁ ρ₂ g₁ g₂ : ℝ → ℝ) (m : ℕ) (h : Fin m → ℝ → ℝ), 0 < d ∧
      ContDiff ℝ ∞ ρ₁ ∧ ContDiff ℝ ∞ ρ₂ ∧ ContDiff ℝ ∞ g₁ ∧ ContDiff ℝ ∞ g₂ ∧
      (∀ r, ContDiff ℝ ∞ (h r)) ∧ ρ₁ 0 = s₁ ∧ ρ₂ 0 = s₂ ∧
      deriv ρ₁ 0 = (deriv (fun s => (planeCoord (cs.edge a) (K 0 s).1).2) s₁)⁻¹ ∧
      deriv ρ₂ 0 = (deriv (fun s => (planeCoord (cs.edge a) (K 0 s).1).2) s₂)⁻¹ ∧
      (∀ t, |t| < d → (K 0 (ρ₁ t)).1 = cs.edge a (g₁ t, t) ∧ deriv ρ₁ t ≠ 0) ∧
      (∀ t, |t| < d → (K 0 (ρ₂ t)).1 = cs.edge a (g₂ t, t) ∧ deriv ρ₂ t ≠ 0) ∧
      (∀ t, |t| < d → g₁ t < g₂ t) ∧
      (∀ r t, |t| < d → g₁ t < h r t ∧ h r t < g₂ t) ∧
      (∀ r r', r ≠ r' → ∀ t, |t| < d → h r t ≠ h r' t) ∧
      (∀ s u t, |t| < d → g₁ t ≤ u → u ≤ g₂ t → (K 0 s).1 = cs.edge a (u, t) →
        (u = g₁ t ∧ ∃ k : ℤ, s = ρ₁ t + k) ∨ (u = g₂ t ∧ ∃ k : ℤ, s = ρ₂ t + k) ∨
          ∃ r, u = h r t) ∧
      (∀ u t, |t| < d → g₁ t ≤ u → u ≤ g₂ t → ∀ b, b ≠ a → cs.edge a (u, t) ∉ cs.edgeSet b) ∧
      (∀ u t, |t| < d → g₁ t ≤ u → u ≤ g₂ t → (cs.edge a (u, t) ∈ cs.edgeSet a ↔ t = 0)) ∧
      ∀ u t, |t| < d → g₁ t ≤ u → u ≤ g₂ t → ∀ b, ∀ x ∈ edgeEnds (cs.ray b),
        cs.edge b (x, 0) ≠ cs.edge a (u, t) := by
  have hpc : IsPlaneChart I (cs.edge a) := cs.isPlaneChart_edge a
  have hc := hK.isCoreSystem
  -- the shadow of the curve
  set γ : ℝ → F := fun s => (K 0 s).1 with hγ
  have hγs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := (hc.1 0).fst
  have hγc : Continuous γ := hγs.continuous
  have hγper : ∀ (s : ℝ) (k : ℤ), γ (s + k) = γ s := fun s k =>
    congrArg Prod.fst (hc.apply_add_intCast 0 s k)
  have hγfr : ∀ s : ℝ, γ (Int.fract s) = γ s := by
    intro s
    have h := hγper s (-⌊s⌋)
    rwa [Int.cast_neg, ← sub_eq_add_neg] at h
  have hγinj : ∀ s s', γ s = γ s' → ∃ k : ℤ, s' = s + k := by
    intro s s' hss
    by_contra hne
    have hmem : γ s ∈ crossingSet Prod.fst K := ⟨0, 0, s, s', rfl, hss.symm, fun h => hne h.2⟩
    rw [hcr] at hmem
    exact hmem
  have hIco : ∀ s s' : ℝ, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 → (∃ k : ℤ, s' = s + k) →
      s' = s := by
    rintro s s' hs hs' ⟨k, hk⟩
    have h1 : (k : ℝ) < 1 := by linarith [hs.1, hs'.2]
    have h2 : (-1 : ℝ) < k := by linarith [hs.2, hs'.1]
    have h3 : k < 1 := by exact_mod_cast h1
    have h4 : -1 < k := by exact_mod_cast h2
    have h5 : k = 0 := by omega
    rw [hk, h5]
    simp
  -- its coordinates in the chart around the edge
  set U : Set ℝ := γ ⁻¹' range (cs.edge a) with hUdef
  have hU : IsOpen U := hpc.isOpen_range.preimage hγc
  set φ : ℝ → ℝ × ℝ := fun s => planeCoord (cs.edge a) (γ s) with hφdef
  have hφ : ContDiffOn ℝ ∞ φ U := fun s hs =>
    (contMDiffAt_iff_contDiffAt.1
      ((hpc.contMDiffAt_planeCoord hs).comp s hγs.contMDiffAt)).contDiffWithinAt
  have hφeq : ∀ s u t, γ s = cs.edge a (u, t) → s ∈ U ∧ φ s = (u, t) := by
    intro s u t hs
    refine ⟨⟨(u, t), hs.symm⟩, ?_⟩
    change planeCoord (cs.edge a) (γ s) = (u, t)
    rw [hs, hpc.planeCoord_apply]
  have hedge : ∀ s, γ s ∈ cs.edgeSet a → s ∈ U ∧ (φ s).2 = 0 ∧ (φ s).1 ∈ cs.dom a ∧
      γ s = cs.edge a ((φ s).1, 0) ∧ deriv (fun s => (φ s).2) s ≠ 0 := by
    intro s hs
    obtain ⟨x, hx, hxs⟩ := cs.mem_edgeSet_iff.1 hs
    obtain ⟨hsU, hφs⟩ := hφeq s x 0 hxs.symm
    refine ⟨hsU, ?_, ?_, ?_, hK.deriv_ne_zero a 0 s hs⟩
    · rw [hφs]
    · rw [hφs]
      exact hx
    · rw [hφs]
      exact hxs.symm
  -- the two strands
  obtain ⟨hs₁U, hy₁, hx₁D, hγ₁, hd₁⟩ := hedge s₁ h₁
  obtain ⟨hs₂U, hy₂, hx₂D, hγ₂, hd₂⟩ := hedge s₂ h₂
  set x₁ : ℝ := (φ s₁).1 with hx₁
  set x₂ : ℝ := (φ s₂).1 with hx₂
  have hx12 : x₁ < x₂ := hlt
  have hdomsub : Icc x₁ x₂ ⊆ cs.dom a := Icc_subset_edgeDom hx₁D hx₂D
  obtain ⟨ρ₁, g₁, hρ₁, hg₁, hρ₁0, hg₁0, hρ₁d, hev₁, hinv₁⟩ :=
    exists_contDiff_graph_of_deriv_snd_ne_zero hU hφ hs₁U hd₁
  rw [hy₁] at hρ₁0 hg₁0 hρ₁d hev₁
  rw [← hx₁] at hg₁0
  obtain ⟨ρ₂, g₂, hρ₂, hg₂, hρ₂0, hg₂0, hρ₂d, hev₂, hinv₂⟩ :=
    exists_contDiff_graph_of_deriv_snd_ne_zero hU hφ hs₂U hd₂
  rw [hy₂] at hρ₂0 hg₂0 hρ₂d hev₂
  rw [← hx₂] at hg₂0
  -- the parameters of the points of the shadow on the edge between the two points
  set S : Set ℝ := {s | s ∈ Ico (0 : ℝ) 1 ∧ γ s ∈ cs.edge a '' (Ioo x₁ x₂ ×ˢ {0})} with hSdef
  have hSedge : ∀ s ∈ S, γ s ∈ cs.edgeSet a ∧ (φ s).1 ∈ Ioo x₁ x₂ := by
    rintro s ⟨-, ⟨x, t⟩, ⟨hx, ht⟩, hxt⟩
    rw [mem_singleton_iff] at ht
    subst ht
    refine ⟨cs.mem_edgeSet_iff.2 ⟨x, hdomsub (Ioo_subset_Icc_self hx), hxt⟩, ?_⟩
    rw [(hφeq s x 0 hxt.symm).2]
    exact hx
  have hSfin : S.Finite := by
    refine Set.Finite.of_finite_image (f := K 0) ((hK.finite_hits hE).subset ?_) ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨⟨0, s, rfl⟩, cs.edgeSet_subset_graph a (hSedge s hs).1⟩
    · intro s hs s' hs' hss
      exact (hIco s s' hs.1 hs'.1 (hc.2.2.2.1 0 0 s s' hss).2).symm
  have : Finite S := hSfin.to_subtype
  set σ : Fin (Nat.card S) → ℝ := fun r => ((Finite.equivFin S).symm r : ℝ) with hσdef
  have hσS : ∀ r, σ r ∈ S := fun r => ((Finite.equivFin S).symm r).2
  have hσsurj : ∀ s ∈ S, ∃ r, σ r = s := fun s hs =>
    ⟨Finite.equivFin S ⟨s, hs⟩,
      congrArg Subtype.val ((Finite.equivFin S).symm_apply_apply ⟨s, hs⟩)⟩
  have hσinj : Injective σ := fun r r' h => (Finite.equivFin S).symm.injective (Subtype.ext h)
  -- the graphs between the two strands
  have hgr : ∀ r, ∃ ρ g : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ g ∧ ρ 0 = σ r ∧
      g 0 = (φ (σ r)).1 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), ρ t ∈ U ∧ φ (ρ t) = (g t, t) ∧ deriv ρ t ≠ 0) ∧
      ∀ᶠ s in 𝓝 (σ r), ρ (φ s).2 = s := by
    intro r
    obtain ⟨hsU, hy, -, -, hd⟩ := hedge (σ r) (hSedge _ (hσS r)).1
    obtain ⟨ρ, g, hρ, hg, hρ0, hg0, -, hev, hinv⟩ :=
      exists_contDiff_graph_of_deriv_snd_ne_zero hU hφ hsU hd
    rw [hy] at hρ0 hg0 hev
    exact ⟨ρ, g, hρ, hg, hρ0, hg0, hev, hinv⟩
  choose ρr h hρr hh hρr0 hh0 hevr hinvr using hgr
  -- near a parameter of a graph the shadow is the graph
  have hloc : ∀ (ρ g : ℝ → ℝ) (σ₀ : ℝ),
      (∀ᶠ t in 𝓝 (0 : ℝ), ρ t ∈ U ∧ φ (ρ t) = (g t, t) ∧ deriv ρ t ≠ 0) →
      (∀ᶠ s in 𝓝 σ₀, ρ (φ s).2 = s) → ∀ (k : ℤ) (l : ℝ),
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, σ₀ + k, l), ∀ u, γ z.2.1 = cs.edge a (u, z.1) →
        u = g z.1 ∧ z.2.1 = ρ z.1 + k := by
    intro ρ g σ₀ hev hinv k l
    have e1 : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, σ₀ + k, l), φ (ρ z.1) = (g z.1, z.1) := by
      have ht : Tendsto (fun z : ℝ × ℝ × ℝ => z.1) (𝓝 (0, σ₀ + k, l)) (𝓝 0) :=
        continuous_fst.tendsto _
      exact ht.eventually (hev.mono fun t ht => ht.2.1)
    have e2 : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, σ₀ + k, l), ρ (φ (z.2.1 - k)).2 = z.2.1 - k := by
      have hcont : Continuous fun z : ℝ × ℝ × ℝ => z.2.1 - (k : ℝ) := by fun_prop
      have ht : Tendsto (fun z : ℝ × ℝ × ℝ => z.2.1 - (k : ℝ)) (𝓝 (0, σ₀ + k, l)) (𝓝 σ₀) := by
        have h := hcont.tendsto (0, σ₀ + k, l)
        simpa using h
      exact ht.eventually hinv
    filter_upwards [e1, e2] with z h1 h2 u hu
    have h3 : γ (z.2.1 - k) = cs.edge a (u, z.1) := by
      rw [← hu]
      have h := hγper z.2.1 (-k)
      rwa [Int.cast_neg, ← sub_eq_add_neg] at h
    obtain ⟨-, h4⟩ := hφeq _ u z.1 h3
    rw [h4] at h2
    have h5 : φ (ρ z.1) = (u, z.1) := by rw [h2, h4]
    rw [h1] at h5
    exact ⟨(Prod.ext_iff.1 h5).1.symm, by rw [h2]; ring⟩
  -- continuity of the points of the region between the strands
  have hcont3 : Continuous fun z : ℝ × ℝ × ℝ =>
      cs.edge a (g₁ z.1 + z.2.2 * (g₂ z.1 - g₁ z.1), z.1) := by
    have h1 := hg₁.continuous
    have h2 := hg₂.continuous
    exact hpc.contMDiff.continuous.comp (by fun_prop)
  have hcont2 : Continuous fun z : ℝ × ℝ =>
      cs.edge a (g₁ z.1 + z.2 * (g₂ z.1 - g₁ z.1), z.1) := by
    have h1 := hg₁.continuous
    have h2 := hg₂.continuous
    exact hpc.contMDiff.continuous.comp (by fun_prop)
  have hseg : ∀ l ∈ Icc (0 : ℝ) 1, x₁ + l * (x₂ - x₁) ∈ Icc x₁ x₂ := by
    intro l hl
    constructor
    · nlinarith [hl.1, hl.2]
    · nlinarith [hl.1, hl.2]
  -- the shadow between the strands lies on the graphs
  have hex : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      γ q.1 = cs.edge a (g₁ t + q.2 * (g₂ t - g₁ t), t) →
      (g₁ t + q.2 * (g₂ t - g₁ t) = g₁ t ∧ ∃ k : ℤ, q.1 = ρ₁ t + k) ∨
        (g₁ t + q.2 * (g₂ t - g₁ t) = g₂ t ∧ ∃ k : ℤ, q.1 = ρ₂ t + k) ∨
          ∃ r, g₁ t + q.2 * (g₂ t - g₁ t) = h r t := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
    rintro ⟨s', l⟩ ⟨-, hl⟩
    change l ∈ Icc (0 : ℝ) 1 at hl
    by_cases heq : γ s' = cs.edge a (x₁ + l * (x₂ - x₁), 0)
    swap
    · have hne : (fun z : ℝ × ℝ × ℝ => γ z.2.1) (0, s', l) ≠
          (fun z : ℝ × ℝ × ℝ => cs.edge a (g₁ z.1 + z.2.2 * (g₂ z.1 - g₁ z.1), z.1))
            (0, s', l) := by
        simp only [hg₁0, hg₂0]
        exact heq
      filter_upwards [((hγc.comp (continuous_fst.comp continuous_snd)).continuousAt
        |>.ne_iff_eventually_ne hcont3.continuousAt).1 hne] with z hz hz'
      exact absurd hz' hz
    · rcases eq_or_lt_of_le hl.1 with h0 | h0
      · -- the first strand
        have h3 : γ s₁ = γ s' := by
          rw [heq, ← h0, hγ₁]
          simp
        obtain ⟨k, hk⟩ := hγinj s₁ s' h3
        rw [hk]
        filter_upwards [hloc ρ₁ g₁ s₁ hev₁ hinv₁ k l] with z hz hγz
        obtain ⟨hu, hs⟩ := hz _ hγz
        exact Or.inl ⟨hu, k, hs⟩
      rcases eq_or_lt_of_le hl.2 with h1 | h1
      · -- the second strand
        have h3 : γ s₂ = γ s' := by
          rw [heq, h1, hγ₂]
          simp
        obtain ⟨k, hk⟩ := hγinj s₂ s' h3
        rw [hk]
        filter_upwards [hloc ρ₂ g₂ s₂ hev₂ hinv₂ k l] with z hz hγz
        obtain ⟨hu, hs⟩ := hz _ hγz
        exact Or.inr (Or.inl ⟨hu, k, hs⟩)
      · -- a graph between the strands
        have hxl : x₁ + l * (x₂ - x₁) ∈ Ioo x₁ x₂ := by
          constructor
          · nlinarith
          · nlinarith
        have hfr : Int.fract s' ∈ S :=
          ⟨⟨Int.fract_nonneg s', Int.fract_lt_one s'⟩, (x₁ + l * (x₂ - x₁), 0), ⟨hxl, rfl⟩,
            by rw [hγfr, heq]⟩
        obtain ⟨r, hr⟩ := hσsurj _ hfr
        have hs' : s' = σ r + ⌊s'⌋ := by
          rw [hr, Int.fract_add_floor]
        rw [hs']
        filter_upwards [hloc (ρr r) (h r) (σ r) (hevr r) (hinvr r) ⌊s'⌋ l] with z hz hγz
        exact Or.inr (Or.inr ⟨r, (hz _ hγz).1⟩)
  -- the region between the strands misses the other edges
  set C : Set F := ⋃ b ∈ {b : cs.Edge | b ≠ a}, closure (cs.edgeSet b) with hCdef
  have hCclosed : IsClosed C := (Set.toFinite _).isClosed_biUnion fun b _ => isClosed_closure
  have hsegC : ∀ x ∈ Icc x₁ x₂, cs.edge a (x, 0) ∉ C := by
    intro x hx hxC
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hxC
    rcases cs.closure_edgeSet_subset b hxb with h1 | h1
    · obtain ⟨x', hx', hxx'⟩ := cs.mem_edgeSet_iff.1 h1
      have hend := (cs.mem_edgeEnds_of_edge_eq a b (Ne.symm hb) x (hdomsub hx) x' hx'
        hxx'.symm).1
      rcases eq_or_eq_of_mem_edgeEnds hend hx₁D hx₂D hx with rfl | rfl
      · exact hK.ne_end a _ hend 0 s₁ hγ₁
      · exact hK.ne_end a _ hend 0 s₂ hγ₂
    · rw [← ModelWithCorners.compl_interior] at h1
      exact h1 (hpc.isInteriorPoint (x, 0))
  have hoff : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ Icc (0 : ℝ) 1,
      cs.edge a (g₁ t + l * (g₂ t - g₁ t), t) ∉ C := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro l hl
    have h0 : cs.edge a (g₁ 0 + l * (g₂ 0 - g₁ 0), 0) ∈ Cᶜ := by
      rw [hg₁0, hg₂0]
      exact hsegC _ (hseg l hl)
    exact hcont2.continuousAt.eventually (hCclosed.isOpen_compl.eventually_mem h0)
  -- the order of the graphs
  have hlt12 : ∀ᶠ t in 𝓝 (0 : ℝ), g₁ t < g₂ t :=
    (hg₁.continuous.tendsto 0).eventually_lt (hg₂.continuous.tendsto 0)
      (by rw [hg₁0, hg₂0]; exact hx12)
  have hmid : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ r, g₁ t < h r t ∧ h r t < g₂ t := by
    rw [eventually_all]
    intro r
    have hr := (hSedge _ (hσS r)).2
    exact ((hg₁.continuous.tendsto 0).eventually_lt ((hh r).continuous.tendsto 0)
      (by rw [hg₁0, hh0]; exact hr.1)).and
      (((hh r).continuous.tendsto 0).eventually_lt (hg₂.continuous.tendsto 0)
        (by rw [hg₂0, hh0]; exact hr.2))
  have hdis : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ r r', r ≠ r' → h r t ≠ h r' t := by
    rw [eventually_all]
    intro r
    rw [eventually_all]
    intro r'
    by_cases hrr : r = r'
    · exact Eventually.of_forall fun t h => absurd hrr h
    · have hne : h r 0 ≠ h r' 0 := by
        rw [hh0, hh0]
        intro h0
        obtain ⟨-, -, -, hγr, -⟩ := hedge (σ r) (hSedge _ (hσS r)).1
        obtain ⟨-, -, -, hγr', -⟩ := hedge (σ r') (hSedge _ (hσS r')).1
        have h1 : γ (σ r) = γ (σ r') := by rw [hγr, hγr', h0]
        exact hrr (hσinj (hIco _ _ (hσS r).1 (hσS r').1 (hγinj _ _ h1)).symm)
      exact (((hh r).continuous.continuousAt.ne_iff_eventually_ne
        (hh r').continuous.continuousAt).1 hne).mono fun t ht _ => ht
  -- the height of the strip
  obtain ⟨d, hd, hall⟩ := Metric.eventually_nhds_iff.1
    (hev₁.and (hev₂.and (hlt12.and (hmid.and (hdis.and (hex.and hoff))))))
  have habs : ∀ t : ℝ, |t| < d → dist t 0 < d := fun t ht => by rwa [Real.dist_eq, sub_zero]
  have hpar : ∀ u t : ℝ, g₁ t < g₂ t → g₁ t ≤ u → u ≤ g₂ t →
      ∃ l ∈ Icc (0 : ℝ) 1, g₁ t + l * (g₂ t - g₁ t) = u := by
    intro u t h12 hu1 hu2
    have hpos : 0 < g₂ t - g₁ t := sub_pos.2 h12
    refine ⟨(u - g₁ t) / (g₂ t - g₁ t), ⟨div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).2 (by linarith)⟩, ?_⟩
    rw [div_mul_cancel₀ _ hpos.ne']
    ring
  have hO : ∀ u t, |t| < d → g₁ t ≤ u → u ≤ g₂ t → ∀ b, b ≠ a →
      cs.edge a (u, t) ∉ cs.edgeSet b := by
    intro u t ht hu1 hu2 b hb hmem
    obtain ⟨-, -, h12, -, -, -, hoff'⟩ := hall (habs t ht)
    obtain ⟨l, hl, hul⟩ := hpar u t h12 hu1 hu2
    refine hoff' l hl ?_
    rw [hul]
    exact mem_iUnion₂.2 ⟨b, hb, subset_closure hmem⟩
  refine ⟨d, ρ₁, ρ₂, g₁, g₂, _, h, hd, hρ₁, hρ₂, hg₁, hg₂, hh, hρ₁0, hρ₂0, hρ₁d, hρ₂d, ?_, ?_,
    ?_, ?_, ?_, ?_, hO, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨hU1, hφ1, hd1⟩, -⟩ := hall (habs t ht)
    refine ⟨?_, hd1⟩
    rw [← hφ1]
    exact (hpc.apply_planeCoord hU1).symm
  · intro t ht
    obtain ⟨-, ⟨hU2, hφ2, hd2⟩, -⟩ := hall (habs t ht)
    refine ⟨?_, hd2⟩
    rw [← hφ2]
    exact (hpc.apply_planeCoord hU2).symm
  · intro t ht
    exact (hall (habs t ht)).2.2.1
  · intro r t ht
    exact (hall (habs t ht)).2.2.2.1 r
  · intro r r' hrr t ht
    exact (hall (habs t ht)).2.2.2.2.1 r r' hrr
  · intro s u t ht hu1 hu2 hγu
    obtain ⟨-, -, h12, -, -, hex', -⟩ := hall (habs t ht)
    obtain ⟨l, hl, hul⟩ := hpar u t h12 hu1 hu2
    have hfr : γ (Int.fract s) = cs.edge a (g₁ t + l * (g₂ t - g₁ t), t) := by
      rw [hul, hγfr]
      exact hγu
    have hs := Int.fract_add_floor s
    have h3 := hex' (Int.fract s, l) ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hl⟩ hfr
    rw [hul] at h3
    rcases h3 with ⟨h4, k, hk⟩ | ⟨h4, k, hk⟩ | ⟨r, hr⟩
    · refine Or.inl ⟨h4, k + ⌊s⌋, ?_⟩
      push_cast
      change Int.fract s = ρ₁ t + k at hk
      linarith
    · refine Or.inr (Or.inl ⟨h4, k + ⌊s⌋, ?_⟩)
      push_cast
      change Int.fract s = ρ₂ t + k at hk
      linarith
    · exact Or.inr (Or.inr ⟨r, hr⟩)
  · intro u t ht hu1 hu2
    constructor
    · rintro ⟨⟨x, y⟩, ⟨-, hy⟩, hxy⟩
      rw [mem_singleton_iff] at hy
      have h3 := (Prod.ext_iff.1 (hpc.injective hxy)).2
      change y = t at h3
      rw [← h3]
      exact hy
    · rintro rfl
      rw [hg₁0] at hu1
      rw [hg₂0] at hu2
      exact cs.mem_edgeSet_iff.2 ⟨u, hdomsub ⟨hu1, hu2⟩, rfl⟩
  · intro u t ht hu1 hu2 b x hx heq
    by_cases hb : b = a
    · subst hb
      have h3 := Prod.ext_iff.1 (hpc.injective heq)
      have h4 : x = u := h3.1
      have h5 : (0 : ℝ) = t := h3.2
      subst h4 h5
      rw [hg₁0] at hu1
      rw [hg₂0] at hu2
      rcases eq_or_eq_of_mem_edgeEnds hx hx₁D hx₂D ⟨hu1, hu2⟩ with rfl | rfl
      · exact hK.ne_end b _ hx 0 s₁ hγ₁
      · exact hK.ne_end b _ hx 0 s₂ hγ₂
    · refine hO u t ht hu1 hu2 b hb ?_
      rw [← heq]
      exact cs.mem_edgeSet_iff.2 ⟨x, edgeEnds_subset_edgeDom _ hx, rfl⟩

end Skein.CutSystem
