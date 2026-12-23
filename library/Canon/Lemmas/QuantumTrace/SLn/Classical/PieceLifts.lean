/-
The pieces of a cut curve in disjoint triangles, and the lifts of a vertically framed knot.
-/
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse
import Canon.Lemmas.Skein.SLnCut.ModelCurve
import Canon.Lemmas.Skein.SLnCut.Transverse
import Canon.Lemmas.QuantumTrace.Lead.CutArcCover
import Canon.Lemmas.QuantumTrace.Lead.CutArcInj
import Canon.Lemmas.QuantumTrace.Lead.SwapChartDefs
import Canon.Lemmas.QuantumTrace.SLn.Classical.StateSum
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalWebs
import Canon.Lemmas.Surface.IdealTriangulation.DisjointFaces
import Canon.Lemmas.QuantumTrace.Unique.BaryGermDict

/-!
# The pieces of a cut curve in disjoint triangles

Let disjoint triangles cut a triangulated surface along its interior edges.  The pieces of a cut
closed curve are arcs of the triangles, transversal to the sides at their ends, and the lifts of
a vertically framed knot over the curve, with different heights at different crossings, are the
webs of these arcs with one state at each crossing, each once.

## Main results

* `Surface.IdealTriangulation.IsCutStructure.exists_pieceArcs`: the arcs.
* `Surface.IdealTriangulation.IsCutStructure.exists_piecesLifts`: the lifts.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein

universe u v t

noncomputable section

namespace Surface.IdealTriangulation.IsCutStructure

variable {S D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {F : Type v} {E E₀ : Type t} {lam : IdealTriangulation S F E}
  {τ : IdealTriangulation D F E₀} {o : Manifold.Orientation (𝓡∂ 2) S}
  {oD : Manifold.Orientation (𝓡∂ 2) D} {pr : D → S}
  {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The point at a cut time of a curve in the interior lies on an interior edge. -/
theorem mem_interiorWall_iff (hc : lam.IsCutStructure γ m t f a b y)
    (hint : ∀ s, γ s ∈ (𝓡∂ 2).interior S) (s : ℝ) :
    γ s ∈ lam.interiorWall ↔ s ∈ Set.range t := by
  rw [← hc.mem_edgeSet_iff, mem_interiorWall]
  refine ⟨fun ⟨e, _, he⟩ => ⟨e, he⟩, fun ⟨e, he⟩ => ⟨e, fun hb => ?_, he⟩⟩
  have h := edgeSet_subset_boundary hb he
  rw [← (𝓡∂ 2).compl_interior] at h
  exact h (hint s)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A curve of the interior transversal to the edges is transversal to the interior edges. -/
theorem isTransverseAtB_interiorWall
    (htr : lam.IsEdgeTransverse γ) {s : ℝ} (hs : γ s ∈ lam.interiorWall) :
    IsTransverseAtB (𝓡∂ 2) lam.interiorWall γ s := by
  obtain ⟨e, he, hse⟩ := mem_interiorWall.1 hs
  obtain ⟨U, hU, φ, hφ, hAU, hd⟩ := htr s e hse
  have := lam.finite_edges
  have hcl : IsClosed (⋃ x : {x : E // x ≠ e}, lam.edgeSet x.1) :=
    isClosed_iUnion_of_finite fun x => lam.isClosed_edgeSet x.1
  have hn : γ s ∉ ⋃ x : {x : E // x ≠ e}, lam.edgeSet x.1 := fun h => by
    obtain ⟨⟨x, hx⟩, hsx⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (lam.edgeSet_disjoint hx) hsx hse
  refine ⟨U ∩ (⋃ x : {x : E // x ≠ e}, lam.edgeSet x.1)ᶜ,
    Filter.inter_mem hU (hcl.isOpen_compl.mem_nhds hn), φ, hφ.mono inter_subset_left, ?_, hd⟩
  ext z
  constructor
  · rintro ⟨hz, hzU, hzn⟩
    obtain ⟨x, -, hzx⟩ := mem_interiorWall.1 hz
    have hxe : x = e := by_contra fun hne => hzn (mem_iUnion.2 ⟨⟨x, hne⟩, hzx⟩)
    exact ⟨⟨hzU, hzn⟩, ((Set.ext_iff.1 hAU z).1 ⟨hxe ▸ hzx, hzU⟩).2⟩
  · rintro ⟨⟨hzU, hzn⟩, hz⟩
    exact ⟨mem_interiorWall.2 ⟨e, he, ((Set.ext_iff.1 hAU z).2 ⟨hzU, hz⟩).1⟩, hzU, hzn⟩

/-- **The arcs of the pieces in disjoint triangles.**  They are smooth regular simple arcs, in
the interior but for their ends, which lie on the sides of the pieces and meet them
transversally; two of them in one period meet only where the curve meets itself. -/
theorem exists_pieceArcs (hc : lam.IsCutStructure γ m t f a b y)
    (hτ : τ.IsSmooth (𝓡∂ 2) oD)
    (hj : IsCutMap pr lam.interiorWall) (hpr : ∀ g x, pr (τ.faceMap g x) = lam.faceMap g x)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hreg : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s ≠ 0)
    (hint : ∀ s, γ s ∈ (𝓡∂ 2).interior S) (htr : lam.IsEdgeTransverse γ)
    (hinj : ∀ j, InjOn γ (Icc (t j) (t (j + 1)))) :
    ∃ c : Fin m → ℝ → D, ∀ j : Fin m,
      (∀ r ∈ Icc (0 : ℝ) 1, pr (c j r) = γ (affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r) ∧
        ∃ h : y (j : ℤ) (affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r) ∈ idealTriangle,
          c j r = τ.faceMap (f (j : ℤ)) ⟨_, h⟩) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (c j) (Icc 0 1) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c j) (Icc 0 1) r ≠ 0) ∧
      InjOn (c j) (Icc 0 1) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, c j r ∈ (𝓡∂ 2).boundary D ↔ r = 0 ∨ r = 1) ∧
      τ.IsSidePoint (f (j : ℤ)) (a (j : ℤ)) (y (j : ℤ) (t (j : ℤ)) (a (j : ℤ) + 1)) (c j 0) ∧
      τ.IsSidePoint (f (j : ℤ)) (b (j : ℤ)) (y (j : ℤ) (t ((j : ℤ) + 1)) (b (j : ℤ) + 1))
        (c j 1) ∧
      IsTransverseEnd (c j) 0 ∧ IsTransverseEnd (c j) 1 := by
  obtain ⟨hdim, hg₀⟩ := hτ
  choose g hg hgs hgb using hg₀
  refine ⟨fun j r => g (f (j : ℤ))
    (triangleToPlane (y (j : ℤ) (affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r))), fun j => ?_⟩
  set J : ℤ := (j : ℤ) with hJ
  set lo := t J with hlo
  set hi := t (J + 1) with hhi
  have hlt : lo < hi := hc.strictMono (lt_add_one J)
  set c : ℝ → D := fun r => g (f J) (triangleToPlane (y J (affineTime lo hi r))) with hcdef
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, affineTime lo hi r ∈ Icc lo hi := fun r hr =>
    image_affineTime hlt ▸ mem_image_of_mem _ hr
  have hpt : ∀ r ∈ Icc (0 : ℝ) 1, pr (c r) = γ (affineTime lo hi r) ∧
      ∃ h : y J (affineTime lo hi r) ∈ idealTriangle, c r = τ.faceMap (f J) ⟨_, h⟩ := by
    intro r hr
    obtain ⟨h, he⟩ := hc.lift J _ (hmem r hr)
    have h1 : planeToTriangle (triangleToPlane (y J (affineTime lo hi r))) =
        y J (affineTime lo hi r) := planeToTriangle_triangleToPlane h
    have h2 : c r = τ.faceMap (f J) ⟨_, h⟩ := by
      show g (f J) _ = _
      rw [hg (f J) _ (show planeToTriangle _ ∈ idealTriangle from h1.symm ▸ h)]
      exact congrArg _ (Subtype.ext h1)
    exact ⟨by rw [h2, hpr, he], h, h2⟩
  have haff : ContDiff ℝ ∞ (affineTime lo hi) := by
    unfold affineTime
    fun_prop
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (Icc 0 1) := by
    refine (hgs (f J)).comp (contDiff_triangleToPlane.comp_contDiffOn
      ((hc.contDiffOn J).comp haff.contDiffOn fun r hr => hmem r hr)).contMDiffOn fun r hr => ?_
    obtain ⟨-, h, -⟩ := hpt r hr
    show planeToTriangle (triangleToPlane _) ∈ idealTriangle
    rw [planeToTriangle_triangleToPlane h]
    exact h
  have hbd : ∀ r ∈ Icc (0 : ℝ) 1, c r ∈ (𝓡∂ 2).boundary D ↔ r = 0 ∨ r = 1 := by
    intro r hr
    obtain ⟨hp, -⟩ := hpt r hr
    rw [hj.mem_boundary_iff, hp, hc.mem_interiorWall_iff hint]
    have hnb : γ (affineTime lo hi r) ∉ (𝓡∂ 2).boundary S := by
      rw [← (𝓡∂ 2).compl_interior]
      exact fun h => h (hint _)
    simp only [hnb, false_or]
    constructor
    · rintro ⟨i, hi'⟩
      have h1 : t J ≤ t i ∧ t i ≤ t (J + 1) := hi' ▸ hmem r hr
      rw [hc.strictMono.le_iff_le, hc.strictMono.le_iff_le] at h1
      rcases (show i = J ∨ i = J + 1 by omega) with rfl | rfl
      · left
        have : r * (hi - lo) = 0 := by
          simp only [affineTime] at hi'
          linarith
        exact (mul_eq_zero.1 this).resolve_right (sub_pos.2 hlt).ne'
      · right
        have : (r - 1) * (hi - lo) = 0 := by
          simp only [affineTime] at hi'
          linarith
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_pos.2 hlt).ne')
    · rintro (rfl | rfl)
      · exact ⟨J, by simp [affineTime, hlo]⟩
      · exact ⟨J + 1, by simp [affineTime, hhi]⟩
  have hder : ∀ r ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1) r ≠ 0 := by
    intro r hr h0
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) r :=
      (uniqueDiffOn_Icc_zero_one r hr).uniqueMDiffWithinAt
    have hpd := (hj.contMDiff.mdifferentiableAt (x := c r) (by simp))
    have e1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (pr ∘ c) (Icc 0 1) r = 0 := by
      rw [mfderiv_comp_mfderivWithin r hpd ((hsm r hr).mdifferentiableWithinAt (by simp)) hu, h0,
        ContinuousLinearMap.comp_zero]
    have e2 := mfderivWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) (s := Icc (0 : ℝ) 1)
      (f₁ := γ ∘ affineTime lo hi) (f := pr ∘ c) (fun x hx => ((hpt x hx).1).symm)
      ((hpt r hr).1).symm
    rw [e1, mfderiv_comp_mfderivWithin r (hγ.mdifferentiableAt (by simp))
      (haff.differentiable (by simp) r).differentiableWithinAt.mdifferentiableWithinAt hu] at e2
    have hd : HasDerivAt (affineTime lo hi) (hi - lo) r := by
      unfold affineTime
      simpa using ((hasDerivAt_id r).mul_const (hi - lo)).const_add lo
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (affineTime lo hi r)
    have e3 : L (hi - lo) = 0 := by
      have e4 := congrArg (fun M => M (1 : ℝ)) e2
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at e4
      have e5 : @Eq ℝ ((mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (affineTime lo hi) (Icc 0 1) r) (1 : ℝ))
          (hi - lo) := by
        have e6 : fderivWithin ℝ (affineTime lo hi) (Icc 0 1) r (1 : ℝ) = hi - lo := by
          rw [fderivWithin_derivWithin,
            hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one r hr)]
        rw [mfderivWithin_eq_fderivWithin]
        exact e6
      exact (congrArg L e5).symm.trans e4
    have e5 : (hi - lo) • L 1 = 0 := by
      rw [← L.map_smul, smul_eq_mul, mul_one]
      exact e3
    exact hreg _ (ContinuousLinearMap.ext_ring ((smul_eq_zero.1 e5).resolve_left
      (sub_pos.2 hlt).ne'))
  have htrans : ∀ r ∈ Icc (0 : ℝ) 1, r = 0 ∨ r = 1 → IsTransverseEnd c r := by
    intro r hr h01
    obtain ⟨hp, -⟩ := hpt r hr
    have hA : γ (affineTime lo hi r) ∈ lam.interiorWall := by
      rw [hc.mem_interiorWall_iff hint]
      rcases h01 with rfl | rfl
      · exact ⟨J, by simp [affineTime, hlo]⟩
      · exact ⟨J + 1, by simp [affineTime, hhi]⟩
    obtain ⟨U, hU, φ, hφ, hAU, d, hd0, hd⟩ := isTransverseAtB_interiorWall htr hA
    refine ⟨pr ⁻¹' (U ∩ (𝓡∂ 2).interior S), hj.continuous.continuousAt.preimage_mem_nhds
      (Filter.inter_mem (hp ▸ hU) (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds
        (hp ▸ hint _))), φ ∘ pr, hφ.comp hj.contMDiff.contMDiffOn fun z hz => hz.1, ?_,
      d * (hi - lo), mul_ne_zero hd0 (sub_pos.2 hlt).ne', ?_⟩
    · ext z
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, comp_apply, hj.mem_boundary_iff]
      have hib : ∀ x : S, x ∈ (𝓡∂ 2).boundary S → x ∉ (𝓡∂ 2).interior S := fun x hx => by
        rwa [← (𝓡∂ 2).compl_interior] at hx
      constructor
      · rintro ⟨hz | hz, hzU, hzi⟩
        · exact absurd hzi (hib _ hz)
        · exact ⟨⟨hzU, hzi⟩, ((Set.ext_iff.1 hAU (pr z)).1 ⟨hz, hzU⟩).2⟩
      · rintro ⟨⟨hzU, hzi⟩, hz⟩
        exact ⟨Or.inr ((Set.ext_iff.1 hAU (pr z)).2 ⟨hzU, hz⟩).1, hzU, hzi⟩
    · have h1 : HasDerivWithinAt (affineTime lo hi) (hi - lo) (Icc 0 1) r := by
        unfold affineTime
        simpa using
          (((hasDerivAt_id r).mul_const (hi - lo)).const_add lo).hasDerivWithinAt
      exact (hd.comp_hasDerivWithinAt r h1).congr
        (fun x hx => congrArg φ (hpt x hx).1) (congrArg φ (hpt r hr).1)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have e0 : affineTime lo hi 0 = t J := by simp [affineTime, hlo]
  have e1 : affineTime lo hi 1 = t (J + 1) := by simp [affineTime, hhi]
  refine ⟨hpt, hsm, hder, fun r hr r' hr' e => ?_, hbd, ?_, ?_, htrans 0 h01.1 (Or.inl rfl),
    htrans 1 h01.2 (Or.inr rfl)⟩
  · have h1 := hinj J (hmem r hr) (hmem r' hr') 
      ((hpt r hr).1.symm.trans ((congrArg pr e).trans (hpt r' hr').1))
    simp only [affineTime, add_right_inj] at h1
    exact mul_right_cancel₀ (sub_pos.2 hlt).ne' h1
  · obtain ⟨-, h, he⟩ := hpt 0 h01.1
    exact ⟨⟨_, h⟩, (congrArg (fun r => y J r (a J + 2)) e0).trans (hc.start J),
      congrArg (fun r => y J r (a J + 1)) e0, he.symm⟩
  · obtain ⟨-, h, he⟩ := hpt 1 h01.2
    exact ⟨⟨_, h⟩, (congrArg (fun r => y J r (b J + 2)) e1).trans (hc.stop J),
      congrArg (fun r => y J r (b J + 1)) e1, he.symm⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The point of a piece at a parameter, moved by periods. -/
theorem affineTime_add_mul (hc : lam.IsCutStructure γ m t f a b y) (J k : ℤ) (r : ℝ) :
    affineTime (t (J + k * m)) (t (J + k * m + 1)) r = affineTime (t J) (t (J + 1)) r + k := by
  simp only [affineTime]
  rw [show J + k * (m : ℤ) + 1 = J + 1 + k * m by ring, hc.t_add_mul, hc.t_add_mul]
  ring

variable {n : ℕ} {η : ℝ → ℝ} {W : FramedWeb (𝓡∂ 2) S n}

/-- **The lifts of a vertically framed knot over a cut curve.**  When the heights at different
crossings differ, they are the webs of the arcs of the pieces with one state at each crossing,
each once. -/
theorem exists_piecesLifts (hc : lam.IsCutStructure γ m t f a b y) (hn : 0 < n)
    (hj : IsCutMap pr lam.interiorWall) (hpr : ∀ g x, pr (τ.faceMap g x) = lam.faceMap g x)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hper : Periodic γ 1)
    (hint : ∀ s, γ s ∈ (𝓡∂ 2).interior S)
    (htr : lam.IsEdgeTransverse γ) (hinj : ∀ j, InjOn γ (Icc (t j) (t (j + 1))))
    (hη : ContDiff ℝ ∞ η) (hηp : Periodic η 1)
    (hηt : ∀ j j' : ℤ, η (t j) = η (t j') → ∃ k : ℤ, j' = j + k * m)
    (hp : IsWebParam n (fun _ : Fin 1 => verticalCurve (𝓡∂ 2) γ η) (Fin.elim0 : Fin 0 → _))
    (hfr : W.frames =
      webFrames (fun _ : Fin 1 => verticalCurve (𝓡∂ 2) γ η) (Fin.elim0 : Fin 0 → _))
    (hv : W.vertices = ∅) (hst : ∀ k, W.states k = ∅) {c : Fin m → ℝ → D}
    (hc₁ : ∀ j : Fin m, ∀ r ∈ Icc (0 : ℝ) 1,
      pr (c j r) = γ (affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r) ∧
        ∃ h : y (j : ℤ) (affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r) ∈ idealTriangle,
          c j r = τ.faceMap (f (j : ℤ)) ⟨_, h⟩)
    (hc₂ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (c j) (Icc 0 1))
    (hc₃ : ∀ j, ∀ r ∈ Icc (0 : ℝ) 1, c j r ∈ (𝓡∂ 2).boundary D ↔ r = 0 ∨ r = 1) :
    W.IsTransverse lam.interiorWall ∧ ∃ L : (Fin m → Fin n) ≃ W.lifts pr, ∀ σ,
      (L σ).1.frames = webFrames (Fin.elim0 : Fin 0 → _) (fun j : Fin m =>
        verticalCurve (𝓡∂ 2) (c j)
          (η ∘ affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)))) ∧
      (L σ).1.vertices = ∅ ∧
      (L σ).1.states = webStates (fun j : Fin m => verticalCurve (𝓡∂ 2) (c j)
          (η ∘ affineTime (t (j : ℤ)) (t ((j : ℤ) + 1))))
        (fun j e => σ (bif e then finRotate m j else j)) := by
  classical
  have := τ.t2Space
  have hm : (0 : ℤ) < m := by exact_mod_cast hc.pos
  set F₁ := verticalCurve (𝓡∂ 2) γ η with hF₁
  set G : Fin m → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (D × ℝ) := fun j =>
    verticalCurve (𝓡∂ 2) (c j) (η ∘ affineTime (t (j : ℤ)) (t ((j : ℤ) + 1))) with hG
  have hFs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ fun r => (F₁ r).proj :=
    hγ.prodMk hη.contMDiff
  -- the index in one period
  have hidx : ∀ i : ℤ, ∃ (j : Fin m) (k : ℤ), i = (j : ℤ) + k * m := fun i => by
    refine ⟨⟨(i % m).toNat, ?_⟩, i / m, ?_⟩
    · have := Int.emod_lt_of_pos i hm
      have := Int.emod_nonneg i hm.ne'
      omega
    · simp only [Int.toNat_of_nonneg (Int.emod_nonneg i hm.ne')]
      rw [mul_comm]
      exact (Int.emod_add_mul_ediv i m).symm
  have hdist : ∀ (j j' : Fin m) (k : ℤ), (j' : ℤ) = (j : ℤ) + k * m → j' = j := fun j j' k h => by
    have hk : k = 0 := by
      have h1 := j.2
      have h2 := j'.2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : k * (m : ℤ) ≤ -1 * m := mul_le_mul_of_nonneg_right (by omega) hm.le
        omega
      · have : 1 * (m : ℤ) ≤ k * m := mul_le_mul_of_nonneg_right (by omega) hm.le
        omega
    subst hk
    exact Fin.ext (by omega)
  -- transversality
  have hT : IsTransverseDrawing lam.interiorWall (fun _ : Fin 1 => F₁)
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) := by
    refine ⟨fun x => x.1.elim0, fun _ s hs => ⟨isTransverseAtB_interiorWall htr hs, 0, 1, one_pos,
      ?_⟩, fun j => j.elim0, fun p hp' q hq' hpA hqA _ h2 => ?_⟩
    · show ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) = _
      rw [zero_smul, zero_add]
    · obtain ⟨⟨-, s, hs⟩⟩ | ⟨⟨j, -⟩⟩ := (FramedWeb.mem_carrier_iff_of_frames_eq hfr).1
        (show p ∈ W.carrier by rw [FramedWeb.carrier, hfr]; exact hp')
      · obtain ⟨⟨-, s', hs'⟩⟩ | ⟨⟨j, -⟩⟩ := (FramedWeb.mem_carrier_iff_of_frames_eq hfr).1
          (show q ∈ W.carrier by rw [FramedWeb.carrier, hfr]; exact hq')
        · subst hs hs'
          obtain ⟨i, rfl⟩ := (hc.mem_interiorWall_iff hint s).1 hpA
          obtain ⟨i', rfl⟩ := (hc.mem_interiorWall_iff hint s').1 hqA
          obtain ⟨k, rfl⟩ := hηt i i' h2
          refine Prod.ext ?_ h2
          show γ (t i) = γ (t (i + k * m))
          rw [hc.t_add_mul]
          simpa using (hper.int_mul k (t i)).symm
        · exact j.elim0
      · exact j.elim0
  have hWT : W.IsTransverse lam.interiorWall :=
    ⟨1, 0, _, _, Fin.elim0, hp, hfr, by rw [hv, webVertices_elim0],
      funext fun k => (hst k).trans (webStates_elim0 k).symm, hT⟩
  refine ⟨hWT, ?_⟩
  have hne := hj.lifts_nonempty_of_isTransverseDrawing hn hp hT hfr (by rw [hv, webVertices_elim0])
  -- the crossings
  have hcr : ∀ j : Fin m, (γ (t (j : ℤ)), η (t (j : ℤ))) ∈ W.crossings lam.interiorWall :=
    fun j => ⟨(FramedWeb.mem_carrier_iff_of_frames_eq hfr).2 (Or.inl ⟨0, t (j : ℤ), rfl⟩),
      (hc.mem_interiorWall_iff hint _).2 ⟨_, rfl⟩⟩
  set κ : Fin m → W.crossings lam.interiorWall := fun j => ⟨_, hcr j⟩ with hκ
  have hκb : Bijective κ := by
    refine ⟨fun j j' e => ?_, fun p => ?_⟩
    · obtain ⟨k, hk⟩ := hηt (j : ℤ) (j' : ℤ) (congrArg (fun p => p.1.2) e)
      exact (hdist j j' k hk).symm
    · obtain ⟨p, hpW, hpA⟩ := p
      obtain ⟨⟨-, s, hs⟩⟩ | ⟨⟨j, -⟩⟩ := (FramedWeb.mem_carrier_iff_of_frames_eq hfr).1 hpW
      · subst hs
        obtain ⟨i, rfl⟩ := (hc.mem_interiorWall_iff hint s).1 hpA
        obtain ⟨j, k, rfl⟩ := hidx i
        refine ⟨j, Subtype.ext (Prod.ext ?_ ?_)⟩
        · show γ (t (j : ℤ)) = γ (t ((j : ℤ) + k * m))
          rw [hc.t_add_mul]
          simpa using (hper.int_mul k (t (j : ℤ))).symm
        · show η (t (j : ℤ)) = η (t ((j : ℤ) + k * m))
          rw [hc.t_add_mul]
          simpa using (hηp.int_mul k (t (j : ℤ))).symm
      · exact j.elim0
  obtain ⟨L, hL⟩ := hj.exists_liftsEquiv hne
  refine ⟨(Equiv.arrowCongr (Equiv.ofBijective κ hκb) (Equiv.refl (Fin n))).trans L, fun σ => ?_⟩
  set U := L (fun p => σ ((Equiv.ofBijective κ hκb).symm p)) with hU
  show U.1.frames = _ ∧ U.1.vertices = _ ∧ U.1.states = _
  obtain ⟨hUf, hUv, hUs, -⟩ := U.2
  -- the pieces over the knot
  have hmem : ∀ (j : Fin m), ∀ r ∈ Icc (0 : ℝ) 1,
      affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r ∈ Icc (t (j : ℤ)) (t ((j : ℤ) + 1)) :=
    fun j r hr => image_affineTime (hc.strictMono (lt_add_one _)) ▸ mem_image_of_mem _ hr
  have hproj : ∀ (j : Fin m), ∀ r ∈ Icc (0 : ℝ) 1,
      (F₁ (affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r)).proj = Prod.map pr id (G j r).proj :=
    fun j r hr => Prod.ext (hc₁ j r hr).1.symm rfl
  have hGs : ∀ (j : Fin m), ∀ r ∈ Icc (0 : ℝ) 1, MDifferentiableWithinAt 𝓘(ℝ, ℝ)
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun r => (G j r).proj) (Icc 0 1) r := fun j r hr => by
    refine MDifferentiableWithinAt.prodMk ((hc₂ j r hr).mdifferentiableWithinAt (by simp)) ?_
    have h1 : ContDiff ℝ ∞ (η ∘ affineTime (t (j : ℤ)) (t ((j : ℤ) + 1))) := by
      unfold affineTime
      fun_prop
    exact (h1.contMDiff.mdifferentiable (by simp) r).mdifferentiableWithinAt
  have hpm : ∀ p, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) p :=
    fun p => ((hj.contMDiff.prodMap (contMDiff_id (n := ∞))).mdifferentiableAt (by simp))
  have himg : ∀ (j : Fin m), ∀ r ∈ Icc (0 : ℝ) 1, ∀ a b c' : ℝ,
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
        ⟨(G j r).proj, a • curveVelocity (G j) (Icc 0 1) r,
          b • (G j r).2 + c' • curveVelocity (G j) (Icc 0 1) r⟩ =
      ⟨(F₁ (affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r)).proj,
        a • curveVelocity (fun u => F₁ (affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) u)) (Icc 0 1) r,
        b • (F₁ (affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r)).2 + c' • curveVelocity
          (fun u => F₁ (affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) u)) (Icc 0 1) r⟩ := by
    intro j r hr a b c'
    refine tangentPairMap_framed (G := fun u => F₁ (affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) u))
      ?_ (curveVelocity_comp_map hpm (uniqueDiffOn_Icc_zero_one r hr) hr (hGs j r hr)
        fun u hu => hproj j u hu) a b c'
    refine tangentBundle_ext (hproj j r hr) ?_
    exact (hj.mfderiv_prodMap_vertical (G j r).proj 1).symm
  have hFd : ∀ (j : Fin m), ∀ u ∈ Icc (t (j : ℤ)) (t ((j : ℤ) + 1)),
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun u => (F₁ u).proj) univ u :=
    fun j u _ => (hFs.mdifferentiable (by simp) u).mdifferentiableWithinAt
  have hframes : U.1.frames = webFrames (Fin.elim0 : Fin 0 → _) G := by
    rw [hUf, hfr]
    ext x
    simp only [webFrames, mem_preimage, mem_union, mem_iUnion, IsEmpty.exists_iff, false_or,
      or_false, exists_const]
    constructor
    · rintro ⟨s, -, α, β, δ, hα, hβ, hx⟩
      obtain ⟨g, z, hz⟩ := τ.exists_faceMap_eq x.1.1
      have hbase : Prod.map pr (id : ℝ → ℝ) x.1 = (γ s, η s) := congrArg Sigma.fst hx
      have h1 : pr x.1.1 = γ s := congrArg Prod.fst hbase
      rw [← hz, hpr] at h1
      obtain ⟨i, hi, r, hr, hzr, hrs⟩ := hc.exists_eq_of_faceMap_eq h1
      obtain ⟨j, k, rfl⟩ := hidx i
      change _ = y _ (affineTime _ _ r) at hzr
      change affineTime _ _ r = s at hrs
      rw [hc.affineTime_add_mul] at hzr hrs
      rw [hc.y_add_mul] at hzr
      rw [hc.f_add_mul] at hi
      subst hi hrs
      have hbc : x.1 = (G j r).proj := by
        obtain ⟨-, hmem', hcj⟩ := hc₁ j r hr
        refine Prod.ext (hz.symm.trans ?_) ((congrArg Prod.snd hbase).trans ?_)
        · exact (congrArg _ (Subtype.ext hzr)).trans hcj.symm
        · show η (affineTime _ _ r + k) = η (affineTime _ _ r)
          simpa using hηp.int_mul k _
      set u := affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) r with hu
      have hshift : (fun v => F₁ (v + (k : ℝ))) = F₁ := funext fun v => by
        have e1 : γ (v + k) = γ v := by simpa using hper.int_mul k v
        have e2 : η (v + k) = η v := by simpa using hηp.int_mul k v
        simp only [hF₁, verticalCurve]
        rw [e1, e2]
      have hx' : tangentPairMap (Prod.map pr (id : ℝ → ℝ)) x ∈
          {x | ∃ v ∈ Icc (t (j : ℤ)) (t ((j : ℤ) + 1)), ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
            x = ⟨(F₁ v).proj, a • curveVelocity F₁ univ v,
              b • (F₁ v).2 + c • curveVelocity F₁ univ v⟩} := by
        refine ⟨u, hmem j r hr, α, β, δ, hα, hβ, hx.trans ?_⟩
        have hvel : curveVelocity (fun v => F₁ (v + (k : ℝ))) univ u =
            (1 : ℝ) • curveVelocity F₁ univ (u + k) :=
          curveVelocity_reparam (τ := fun v => v + (k : ℝ))
            ((hFs.mdifferentiable (by simp) _).mdifferentiableWithinAt)
            ((hasDerivAt_id u).add_const (k : ℝ)).hasDerivWithinAt (mapsTo_univ _ _)
            (uniqueMDiffWithinAt_univ _)
        rw [one_smul] at hvel
        conv_rhs => rw [← hshift]
        exact tangentPair_ext rfl (congrArg (α • ·) hvel.symm)
          (congrArg (β • (F₁ (u + k)).2 + δ • ·) hvel.symm)
      rw [← framedPoints_comp_affine (hc.strictMono (lt_add_one _)) (subset_univ _) (hFd j)] at hx'
      obtain ⟨r', hr', α', β', δ', hα', hβ', hx''⟩ := hx'
      have hrr : r' = r := by
        have h2 := congrArg Sigma.fst hx''
        have h3 : Prod.map pr (id : ℝ → ℝ) x.1 = (F₁ u).proj := by rw [hbc, ← hproj j r hr]
        have h4 := hinj (j : ℤ) (hmem j r' hr') (hmem j r hr)
          (congrArg Prod.fst (h2.symm.trans h3))
        simp only [affineTime, add_right_inj] at h4
        exact mul_right_cancel₀ (sub_pos.2 (hc.strictMono (lt_add_one _))).ne' h4
      subst hrr
      refine ⟨j, r', hr', α', β', δ', hα', hβ', ?_⟩
      rw [← himg j r' hr' α' β' δ'] at hx''
      obtain ⟨p, v, w⟩ := x
      obtain rfl : p = (G j r').proj := hbc
      exact tangentPairMap_injective (hj.bijective_mfderiv_prodMap _).1 hx''
    · rintro ⟨j, r, hr, α, β, δ, hα, hβ, rfl⟩
      have h1 : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
          ⟨(G j r).proj, α • curveVelocity (G j) (Icc 0 1) r,
            β • (G j r).2 + δ • curveVelocity (G j) (Icc 0 1) r⟩ ∈
          framedPoints (fun u => F₁ (affineTime (t (j : ℤ)) (t ((j : ℤ) + 1)) u)) (Icc 0 1) :=
        ⟨r, hr, α, β, δ, hα, hβ, himg j r hr α β δ⟩
      rw [framedPoints_comp_affine (hc.strictMono (lt_add_one _)) (subset_univ _) (hFd j)] at h1
      obtain ⟨v, -, h2⟩ := h1
      exact ⟨v, mem_univ v, h2⟩
  refine ⟨hframes, by rw [hUv, hv, preimage_empty], funext fun k => ?_⟩
  -- the states
  have hend : ∀ (j : Fin m) (e : Bool), ∀ r : ℝ, r = endTime e →
      (Prod.map pr id (G j r).proj : S × ℝ) = (κ (bif e then finRotate m j else j)).1 := by
    intro j e r hr
    subst hr
    have h01 : endTime e ∈ Icc (0 : ℝ) 1 := endTime_mem_Icc e
    rw [← hproj j _ h01]
    cases e
    · simp [hκ, hF₁, verticalCurve, endTime, affineTime]
    · obtain ⟨j', z, hz⟩ := hidx ((j : ℤ) + 1)
      have hval : finRotate m j = j' := by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [finRotate_apply]
        rcases Nat.lt_or_ge ((j : ℕ) + 1) (m' + 1) with h | h
        · refine hdist j' _ (z) ?_
          rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; omega)]
          push_cast at hz ⊢
          linarith
        · have hjl : j = Fin.last m' := Fin.ext (by rw [Fin.val_last]; omega)
          refine hdist j' _ (z - 1) ?_
          rw [hjl, Fin.last_add_one]
          simp only [hjl, Fin.val_last] at hz
          simp only [Fin.val_zero, Nat.cast_zero]
          push_cast at hz ⊢
          linarith
      simp only [hκ, hF₁, verticalCurve, endTime, affineTime, cond_true, hval, one_mul,
        add_sub_cancel, hz, hc.t_add_mul]
      exact Prod.ext (by simpa using hper.int_mul z _) (by simpa using hηp.int_mul z _)
  ext p
  constructor
  · intro hpk
    have hpb := (U.1.states_subset hpk)
    have hA : pr p.1 ∈ lam.interiorWall := by
      rcases (hj.mem_boundary_iff p.1).1 hpb.2 with h | h
      · have := (hUs k p h).1 hpk
        rw [hst k] at this
        exact this.elim
      · exact h
    obtain ⟨hcr', hσ⟩ := (hL _ k p hA).1 hpk
    obtain ⟨⟨i, -⟩⟩ | ⟨j, r, hr, rfl⟩ :=
      (FramedWeb.mem_carrier_iff_of_frames_eq (e := G) hframes).1 hpb.1
    · exact i.elim0
    obtain rfl | rfl := (hc₃ j r hr).1 hpb.2
    · refine ⟨hpb.2, (j, false), rfl, ?_⟩
      rw [← hσ]
      exact congrArg σ ((Equiv.eq_symm_apply _).2 (Subtype.ext (hend j false 0 rfl).symm))
    · refine ⟨hpb.2, (j, true), rfl, ?_⟩
      rw [← hσ]
      exact congrArg σ ((Equiv.eq_symm_apply _).2 (Subtype.ext (hend j true 1 rfl).symm))
  · rintro ⟨hb, ⟨j, e⟩, rfl, hk⟩
    have he := hend j e (endTime e) rfl
    have hA : pr (G j (endTime e)).proj.1 ∈ lam.interiorWall :=
      mem_of_eq_of_mem (congrArg Prod.fst he) (κ _).2.2
    refine (hL _ k _ hA).2 ⟨he ▸ (κ _).2, hk ▸ congrArg σ ?_⟩
    exact (Equiv.symm_apply_eq _).2 (Subtype.ext he)

end Surface.IdealTriangulation.IsCutStructure
