/-
Pairs of opposite normal vectors are pushes off the sheet.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.CutSurfaceUnique
import Canon.Lemmas.HandleCalculus.LineField.Proofs.EdgePush
import Canon.Lemmas.Topology.PiecewiseLinear.NormalLines.Basic
import Canon.Lemmas.Topology.PiecewiseLinear.NormalLines.FibreNorm

/-!
# Pushes along normal lines

The two opposite vectors of length `s` in the lines of a normal line field go to pairs of points
that push the sheet off itself, away from the singular points.

## Main definitions

* `Geometry.SimplicialComplex.linePair`: the pairs.

## Main results

* `Geometry.SimplicialComplex.IsNormalLineField.isPushOffAt`: they are pushes off the sheet.
-/

noncomputable section

open Set Topology Filter Bundle HandleCalculus.LineField

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

section Pairs

variable {C : Set (Fin k → ℝ)} {V : C → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]

open Classical in
/-- A vector of norm one of the line at `y`, if there is one. -/
def unitVector (G : TotalSpace ℂ V → ℝ) (ℓ : ∀ y, Submodule ℝ (V y)) (y : C) : V y :=
  if h : ∃ w ∈ ℓ y, G ⟨y, w⟩ = 1 then h.choose else 0

open Classical in
/-- The images of the two opposite vectors of norm `s` of the line at `y`. -/
def linePair (Φ : TotalSpace ℂ V → E) (G : TotalSpace ℂ V → ℝ) (ℓ : ∀ y, Submodule ℝ (V y))
    (y : Fin k → ℝ) (s : ℝ) : Sym2 E :=
  if h : y ∈ C then
    s(Φ ⟨⟨y, h⟩, s • unitVector G ℓ ⟨y, h⟩⟩, Φ ⟨⟨y, h⟩, -(s • unitVector G ℓ ⟨y, h⟩)⟩)
  else s(0, 0)

omit [NormedSpace ℝ E] in
/-- The pair is given by any vector of norm one of the line. -/
theorem linePair_eq {Φ : TotalSpace ℂ V → E} {G : TotalSpace ℂ V → ℝ}
    {ℓ : ∀ y, Submodule ℝ (V y)} (hG : ∀ (b : C) (c : ℝ) (v : V b), G ⟨b, c • v⟩ = |c| * G ⟨b, v⟩)
    {z : C} {v : V z} (hv : ℓ z = ℝ ∙ v) (h1 : G ⟨z, v⟩ = 1) (s : ℝ) :
    linePair Φ G ℓ z s = s(Φ ⟨z, s • v⟩, Φ ⟨z, -(s • v)⟩) := by
  have hex : ∃ w ∈ ℓ z, G ⟨z, w⟩ = 1 := ⟨v, hv ▸ Submodule.mem_span_singleton_self v, h1⟩
  obtain ⟨hu, hu1⟩ := hex.choose_spec
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hv ▸ hu : hex.choose ∈ ℝ ∙ v)
  rw [← hc, hG, h1, mul_one] at hu1
  have hunit : unitVector G ℓ z = c • v := by rw [unitVector, dif_pos hex, hc]
  rw [linePair, dif_pos z.2]
  change s(Φ ⟨z, s • unitVector G ℓ z⟩, Φ ⟨z, -(s • unitVector G ℓ z)⟩) = _
  rw [hunit]
  rcases eq_or_eq_neg_of_abs_eq hu1 with rfl | rfl
  · rw [one_smul]
  · rw [neg_smul, one_smul, smul_neg, neg_neg, Sym2.eq_swap]

open Classical in
omit [NormedSpace ℝ E] in
/-- A function on a part of a space, extended by zero, is continuous within this part. -/
theorem continuousWithinAt_dite {F : C × ℝ → E} {z : C} {s : ℝ} {Q : Set (C × ℝ)}
    (hF : ContinuousWithinAt F Q (z, s)) :
    ContinuousWithinAt (fun p : (Fin k → ℝ) × ℝ => if h : p.1 ∈ C then F (⟨p.1, h⟩, p.2) else 0)
      (Prod.map Subtype.val id '' Q) (↑z, s) := by
  have hj : IsEmbedding (Prod.map Subtype.val id : C × ℝ → (Fin k → ℝ) × ℝ) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  rw [ContinuousWithinAt, show ((z : Fin k → ℝ), s) = Prod.map Subtype.val id (z, s) from rfl,
    ← hj.map_nhdsWithin_eq, tendsto_map'_iff]
  simpa [Function.comp_def] using hF.tendsto

end Pairs

variable [DecidableEq E] {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {V : C.space → Type*}
  [TopologicalSpace (TotalSpace ℂ V)] [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] {Φ : TotalSpace ℂ V → E} {ℓ : ∀ y, Submodule ℝ (V y)}
  {S : Finset (Fin k → ℝ)} {i : (Fin k → ℝ) → ℝ} {G : TotalSpace ℂ V → ℝ}
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]

/-- Away from the singular points the lines are locally spanned by continuous sections of norm
one. -/
theorem IsNormalLineField.exists_unit (h : IsNormalLineField ω X f Φ ℓ S i) (hGc : Continuous G)
    (hG : ∀ (b : C.space) (c : ℝ) (v : V b), G ⟨b, c • v⟩ = |c| * G ⟨b, v⟩)
    (hG0 : ∀ (b : C.space) (v : V b), v ≠ 0 → 0 < G ⟨b, v⟩) {y : C.space} (hy : ↑y ∉ S) :
    ∃ v : ∀ z, V z, ∃ U : Set C.space, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U,
      ContinuousAt (fun z => (⟨z, v z⟩ : TotalSpace ℂ V)) z ∧ G ⟨z, v z⟩ = 1 ∧
        ℓ z = ℝ ∙ v z := by
  obtain ⟨v, U, hU, hc, hv⟩ := h.line y hy
  obtain ⟨O, hOU, hO, hyO⟩ := mem_nhds_iff.1 hU
  refine ⟨fun z => (G ⟨z, v z⟩)⁻¹ • v z, O, hO, hyO, fun z hz => ?_⟩
  obtain ⟨h0, hl⟩ := hv z (hOU hz)
  have hp := hG0 z (v z) h0
  have hcz : ContinuousAt (fun z => (⟨z, v z⟩ : TotalSpace ℂ V)) z :=
    (hc z (hOU hz)).continuousAt (mem_of_superset (hO.mem_nhds hz) hOU)
  refine ⟨continuousAt_totalSpace_smul hcz ((hGc.continuousAt.comp hcz).inv₀ hp.ne'), ?_, ?_⟩
  · rw [hG, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  · rw [hl, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hp.ne'))]

/-- **Opposite normal vectors are pushes off the sheet** at the points where the line field is not
singular. -/
theorem IsNormalLineField.isPushOffAt (h : IsNormalLineField ω X f Φ ℓ S i) {D : Set E}
    (hC : IsCutSurface X D C f) (hXW : X ⊆ W.space) (hfX : MapsTo f C.space X)
    (hGc : Continuous G)
    (hG : ∀ (b : C.space) (c : ℝ) (v : V b), G ⟨b, c • v⟩ = |c| * G ⟨b, v⟩)
    (hG0 : ∀ (b : C.space) (v : V b), v ≠ 0 → 0 < G ⟨b, v⟩) {y : C.space} (hy : ↑y ∉ S) :
    IsPushOffAt W.space X C.space (C.boundary 2).space f (linePair Φ G ℓ) y := by
  classical
  have hB : IsClosed (C.boundary 2).space :=
    ((hC.manifold.1.subset fun r hr => hr.1).isCompact_biUnion fun t _ =>
      t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨v, O, hO, hyO, hv⟩ := h.exists_unit hGc hG hG0 hy
  obtain ⟨g, N, U, hg, h2, hU, hUc, hUi, hUW, hUv⟩ := h.tube y
  -- the vectors of small length lie in the tube
  let T : C.space × ℝ → TotalSpace ℂ V := fun p => ⟨p.1, p.2 • v p.1⟩
  have hT : ∀ z ∈ O, ∀ s, ContinuousAt T (z, s) := fun z hz s =>
    continuousAt_totalSpace_smul (b := fun p : C.space × ℝ => p.1) (v := fun p => v p.1)
      (ContinuousAt.comp (g := fun z => (⟨z, v z⟩ : TotalSpace ℂ V)) (hv z hz).1 continuousAt_fst)
      continuousAt_snd
  have hT0 : T (y, 0) = ⟨y, 0⟩ := by simp [T]
  have hpre : T ⁻¹' interior U ∩ O ×ˢ univ ∈ 𝓝 (y, (0 : ℝ)) :=
    inter_mem ((hT y hyO 0).preimage_mem_nhds (hT0 ▸ interior_mem_nhds.2 hU))
      (prod_mem_nhds (hO.mem_nhds hyO) univ_mem)
  obtain ⟨M, hM, J, hJ, hMJ⟩ := mem_nhds_prod_iff.1 hpre
  obtain ⟨ε, hε, hεJ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hJ
  have hmem : ∀ z ∈ M, ∀ s, |s| ≤ ε → T (z, s) ∈ interior U ∧ z ∈ O := fun z hz s hs => by
    have := hMJ (mk_mem_prod hz (hεJ (mem_closedBall_zero_iff.2 hs)))
    exact ⟨this.1, this.2.1⟩
  have hne : ∀ z ∈ O, v z ≠ 0 := fun z hz h0 => by
    have := (hv z hz).2.1
    rw [h0, ← zero_smul ℝ (0 : V z), hG, abs_zero, zero_mul] at this
    exact zero_ne_one this
  -- the two pushes
  let F : ℝ → C.space × ℝ → E := fun σ p => Φ (T (p.1, σ * p.2))
  let A : ℝ → (Fin k → ℝ) × ℝ → E := fun σ p =>
    if h : p.1 ∈ C.space then F σ (⟨p.1, h⟩, p.2) else 0
  have hA : ∀ σ (z : C.space) s, A σ (↑z, s) = Φ ⟨z, (σ * s) • v z⟩ := fun σ z s => dif_pos z.2
  set N' : Set (Fin k → ℝ) := N ∩ (↑) '' M
  have hN'M : ∀ z ∈ N', ∃ w : C.space, w ∈ M ∧ ↑w = z := fun z hz => hz.2
  have hN' : N' ∈ 𝓝[C.space] ↑y := by
    refine inter_mem hg.2.2.2.2.2.1 ?_
    rw [← map_nhds_subtype_val]
    exact image_mem_map hM
  have hcont : ∀ σ : ℝ, |σ| = 1 → ContinuousOn (A σ) (N' ×ˢ Icc 0 ε) := by
    rintro σ hσ ⟨z, s⟩ ⟨hz, hs⟩
    obtain ⟨w, hw, rfl⟩ := hN'M z hz
    have hm := hmem w hw (σ * s) (by rw [abs_mul, hσ, one_mul, abs_of_nonneg hs.1]; exact hs.2)
    refine (continuousWithinAt_dite (F := F σ) (Q := univ)
      (ContinuousAt.continuousWithinAt ?_)).mono
        fun p hp => ⟨(⟨p.1, hg.2.2.2.2.1 hp.1.1⟩, p.2), mem_univ _, rfl⟩
    refine ContinuousAt.comp (g := Φ) (hUc.continuousAt (mem_interior_iff_mem_nhds.1 hm.1)) ?_
    exact ContinuousAt.comp (g := T) (hT w hm.2 _)
      (continuousAt_fst.prodMk (continuousAt_const.mul continuousAt_snd))
  have hin : ∀ w ∈ M, ∀ s ∈ Ioc (0 : ℝ) ε, ∀ σ : ℝ, |σ| = 1 →
      (⟨w, (σ * s) • v w⟩ : TotalSpace ℂ V) ∈ U ∧ (σ * s) • v w ≠ 0 := fun w hw s hs σ hσ => by
    have hm := hmem w hw (σ * s) (by rw [abs_mul, hσ, one_mul, abs_of_pos hs.1]; exact hs.2)
    exact ⟨interior_subset hm.1, smul_ne_zero (mul_ne_zero (by rintro rfl; simp at hσ) hs.1.ne')
      (hne w hm.2)⟩
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by simp
  have hline : ∀ w ∈ M, ∀ c : ℝ, c • v w ∈ ℓ w := fun w hw c => by
    rw [(hv w (hmem w hw 0 (by simpa using hε.le)).2).2.2]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine (pushOff_of_chart hXW y.2 hB (g := g) (N := N') ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1,
    inter_subset_left.trans hg.2.2.2.2.1, hN', hg.2.2.2.2.2.2.1.mono inter_subset_left,
    fun z hz => hg.2.2.2.2.2.2.2.1 z hz.1, hg.2.2.2.2.2.2.2.2⟩ h2
    (fun z hz => hfX (hg.2.2.2.2.1 hz.1)) hε (hcont 1 h1) (hcont (-1) h1') ?_ ?_ ?_ ?_ ?_).1
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := hN'M z hz
    rw [hA, hA, mul_zero, mul_zero, zero_smul, h.map_zero]
    exact ⟨rfl, rfl⟩
  · intro z hz s hs
    obtain ⟨w, hw, rfl⟩ := hN'M z hz
    rw [hA, hA]
    refine ⟨hUW (hin w hw s hs 1 h1).1, hUW (hin w hw s hs (-1) h1').1, ?_⟩
    have hvw := hv w (hmem w hw 0 (by simpa using hε.le)).2
    rw [linePair_eq hG hvw.2.2 hvw.2.1, one_mul, neg_one_mul, neg_smul]
  · intro z hz hzB s hs
    obtain ⟨w, hw, rfl⟩ := hN'M z hz
    obtain ⟨hu, hu0⟩ := hin w hw s hs 1 h1
    obtain ⟨hu', hu0'⟩ := hin w hw s hs (-1) h1'
    rw [hA, hA]
    refine ⟨fun hx => hzB ((hUv w _ hu hu0).2.1.1 hx).1,
      fun hx => hzB ((hUv w _ hu' hu0').2.1.1 hx).1, fun e => ?_⟩
    have := TotalSpace.mk_inj.1 (hUi hu hu' e)
    rw [neg_one_mul, neg_smul, one_mul, eq_neg_iff_add_eq_zero, ← two_smul ℝ,
      smul_eq_zero_iff_right two_ne_zero] at this
    exact hu0 (by rwa [one_mul])
  · intro z hz s hs q hq hqe
    obtain ⟨w, hw, rfl⟩ := hN'M z hz
    rw [hA, hA] at hqe
    rcases hqe with e | e
    · exact (hUv w _ (hin w hw s hs 1 h1).1 (hin w hw s hs 1 h1).2).1 q hq e
    · exact (hUv w _ (hin w hw s hs (-1) h1').1 (hin w hw s hs (-1) h1').2).1 q hq e
  · intro z hz hzB s hs
    obtain ⟨w, hw, rfl⟩ := hN'M z hz
    obtain ⟨hu, hu0⟩ := hin w hw s hs 1 h1
    obtain ⟨hu', hu0'⟩ := hin w hw s hs (-1) h1'
    rw [hA, hA]
    refine ⟨(hUv w _ hu hu0).2.1.2 ⟨hzB, hline w hw _⟩, (hUv w _ hu' hu0').2.1.2
      ⟨hzB, hline w hw _⟩, fun p hp q hq ep eq => ?_⟩
    refine (hUv w _ hu hu0).2.2 hzB (hline w hw _) p hp q hq ep ?_
    rw [eq, neg_one_mul, neg_smul, one_mul]

end Geometry.SimplicialComplex

end
