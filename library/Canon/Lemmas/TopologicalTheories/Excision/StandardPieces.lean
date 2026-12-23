/-
The manifold of the standard cobordism of an excision along tori, glued from its two pieces.
-/
import Canon.TopologicalTheories.Excision.Setting
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Manifold.ModelChange

/-!
# The two pieces of the standard cobordism and their gluing

For an excision along tori the line times the complement of the tori and the product of the torus
with the plane are glued along the points of the second where the square of the plane coordinate
is not real.  The glued space is a smooth Hausdorff 4-manifold in which both pieces are open.

## Main results

* `FarTopology.Excision.exists_standardPieces`: the manifold with its two pieces.
-/

noncomputable section

namespace FarTopology.Excision

open scoped Manifold ContDiff Topology
open Set Filter Topology Module

section Model

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- A manifold whose model is all of a vector space of dimension `m` is diffeomorphic to a
manifold over Euclidean space of that dimension. -/
theorem exists_diffeomorph_euclidean (h : H ≃ₜ E) (hI : ∀ x, I x = h x) {m : ℕ}
    (hm : finrank ℝ E = m) (P : Type) [TopologicalSpace P] [T2Space P] [ChartedSpace H P]
    [IsManifold I ∞ P] :
    ∃ (P' : Type) (_ : TopologicalSpace P') (_ : T2Space P')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) P') (_ : IsManifold (𝓡 m) ∞ P'),
      Nonempty (P ≃ₘ^∞⟮I, 𝓡 m⟯ P') := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hm, finrank_euclideanSpace_fin])
  let ψ : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin m)) :=
    (h.trans L.toHomeomorph).toOpenPartialHomeomorph
  have hψ : ContMDiffOn I (𝓡 m) ∞ ψ ψ.source :=
    Manifold.contMDiffOn_of_model_eq (U := univ) (Φ := L) ψ.continuousOn
      L.contDiff.contDiffOn (subset_univ _) fun x _ => (congrArg L (hI x)).symm
  have hψ' : ContMDiffOn (𝓡 m) I ∞ ψ.symm ψ.target :=
    Manifold.contMDiffOn_of_model_eq (U := univ) (Φ := L.symm) ψ.symm.continuousOn
      L.symm.contDiff.contDiffOn (subset_univ _) fun y _ =>
        (hI _).trans (h.apply_symm_apply (L.symm y))
  have hs : ∀ x : P, chartAt H x x ∈ ψ.source := fun x => mem_univ _
  exact ⟨Manifold.ModelChange ψ P hs, inferInstance, inferInstance, inferInstance,
    Manifold.ModelChange.isManifold I (𝓡 m) hψ hψ' P hs,
    ⟨Manifold.ModelChange.diffeomorph I (𝓡 m) hψ hψ' P hs⟩⟩

end Model

/-- The product of the torus with the plane, read as time and a point of the torus times the
line, through the real and the imaginary part. -/
def planeSlices : Diffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ))
    (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))) ((Circle × Circle) × ℂ) (ℝ × TorusLine)
    ∞ where
  toFun q := (q.2.re, (q.1, q.2.im))
  invFun p := (p.2.1, Complex.equivRealProdCLM.symm (p.1, p.2.2))
  left_inv q := Prod.ext rfl (Complex.ext (by simp) (by simp))
  right_inv p := Prod.ext (by simp) (Prod.ext rfl (by simp))
  contMDiff_toFun := (Complex.reCLM.contMDiff.comp contMDiff_snd).prodMk
    (contMDiff_fst.prodMk (Complex.imCLM.contMDiff.comp contMDiff_snd))
  contMDiff_invFun := (contMDiff_fst.comp contMDiff_snd).prodMk
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)))

/-- The angles and the height are local coordinates on the torus times the line. -/
theorem isLocalDiffeomorph_torusCoord :
    IsLocalDiffeomorph (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ torusCoord := by
  let L : Diffeomorph (𝓡 3) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (EuclideanSpace ℝ (Fin 3)) ((ℝ × ℝ) × ℝ) ∞ :=
    { toFun := fun q => ((q 0, q 1), q 2)
      invFun := fun p => WithLp.toLp 2 ![p.1.1, p.1.2, p.2]
      left_inv := fun q => by ext k; fin_cases k <;> rfl
      right_inv := fun p => rfl
      contMDiff_toFun := by
        have h : ∀ j : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun q : EuclideanSpace ℝ (Fin 3) => q j :=
          fun j => (contDiff_piLp_apply 2).contMDiff
        exact ((h 0).prodMk (h 1)).prodMk (h 2)
      contMDiff_invFun := by
        have h : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × ℝ =>
            (WithLp.toLp 2 ![v.1.1, v.1.2, v.2] : EuclideanSpace ℝ (Fin 3)) :=
          contDiff_piLp' 2 fun k => by fin_cases k <;> simp <;> fun_prop
        exact h.contMDiff.comp (((contMDiff_fst.comp contMDiff_fst).prodMk_space
          (contMDiff_snd.comp contMDiff_fst)).prodMk_space contMDiff_snd) }
  intro q
  exact IsLocalDiffeomorphAt.comp _ _ (L.isLocalDiffeomorph q)
    (((Manifold.isLocalDiffeomorph_circleExp _).prodMap
      (Manifold.isLocalDiffeomorph_circleExp _)).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _))

/-- A positive collar is a local diffeomorphism. -/
theorem IsCollarPair.isLocalDiffeomorph {X : TwistedLink} {F : Finset (Circle × Circle)}
    {c : Fin 2 → TorusLine → X.Y} (h : IsCollarPair X F c) (k : Fin 2) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (c k) := by
  rintro p
  obtain ⟨⟨a, b⟩, s⟩ := p
  obtain ⟨u, rfl⟩ : ∃ u, Circle.exp u = a := ⟨Complex.arg a, Circle.exp_arg a⟩
  obtain ⟨v, rfl⟩ : ∃ v, Circle.exp v = b := ⟨Complex.arg b, Circle.exp_arg b⟩
  have hq : torusCoord (WithLp.toLp 2 ![u, v, s]) = ((Circle.exp (u), Circle.exp (v)), s) :=
    rfl
  rw [← hq]
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_torusCoord _) ?_
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (c k ∘ torusCoord) :=
    (h.1 k).2.1.comp isLocalDiffeomorph_torusCoord.contMDiff
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hs y) ?_
  have hp := (h.1 k).2.2.1 (WithLp.toLp 2 ![u, v, s])
  simp only [Manifold.frameSign] at hp
  split_ifs at hp with e
  · obtain ⟨B, hB, -⟩ := e
    let Dm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv (𝓡 3) (𝓡 3) (c k ∘ torusCoord) (WithLp.toLp 2 ![u, v, s])).toLinearMap
    have hsurj : Function.Surjective Dm := by
      rw [← LinearMap.range_eq_top]
      refine top_le_iff.1 (B.span_eq.ge.trans (Submodule.span_le.2 ?_))
      rw [hB]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    show Function.Bijective Dm
    exact ⟨(LinearMap.injective_iff_surjective (K := ℝ) (V := EuclideanSpace ℝ (Fin 3))).2 hsurj,
      hsurj⟩
  · norm_num at hp

variable {X X' : TwistedLink}

/-- A point off the two tori is off two thin collars of them, as a closed set. -/
theorem TorusExcision.exists_notMem_collars (D : TorusExcision X X') {y : X.Y}
    (hy : y ∉ D.tori) : ∃ ε > (0 : ℝ),
      y ∉ ⋃ k, D.collar k '' (univ ×ˢ Icc (-ε) ε) ∧
        IsClosed (⋃ k, D.collar k '' (univ ×ˢ Icc (-ε) ε)) := by
  have hcl : ∀ ε : ℝ, IsClosed (⋃ k, D.collar k '' (univ ×ˢ Icc (-ε) ε)) := fun ε =>
    isClosed_iUnion_of_finite fun k => ((isCompact_univ.prod isCompact_Icc).image
      (D.isCollarPair.1 k).1.continuous).isClosed
  by_cases h : ∃ k p, D.collar k p = y
  · obtain ⟨k, ⟨θ, s⟩, rfl⟩ := h
    have hs : s ≠ 0 := fun h => hy (mem_iUnion.2 ⟨k, θ, by rw [h]⟩)
    refine ⟨|s| / 2, by positivity, fun hm => ?_, hcl _⟩
    obtain ⟨j, ⟨p, r⟩, ⟨-, hr⟩, e⟩ := mem_iUnion.1 hm
    by_cases hjk : j = k
    · subst hjk
      obtain rfl : r = s := congrArg Prod.snd ((D.isCollarPair.1 j).1.injective e)
      have : |r| ≤ |r| / 2 := abs_le.2 hr
      linarith [abs_pos.2 hs]
    · fin_cases j <;> fin_cases k
      · exact hjk rfl
      · exact disjoint_left.1 D.isCollarPair.2 ⟨_, rfl⟩ ⟨_, e.symm⟩
      · exact disjoint_left.1 D.isCollarPair.2 ⟨_, rfl⟩ ⟨_, e⟩
      · exact hjk rfl
  · refine ⟨1, one_pos, fun hm => ?_, hcl _⟩
    obtain ⟨j, p, -, e⟩ := mem_iUnion.1 hm
    exact h ⟨j, p, e⟩

/-- The manifold of the standard cobordism of an excision along tori: the line times the
complement of the tori and the torus times the plane, glued where the square of the plane
coordinate is not real. -/
theorem exists_standardPieces (D : TorusExcision X X') :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W) (_ : IsManifold (𝓡 4) ∞ W)
      (body : ℝ × X.Y → W) (neck : (Circle × Circle) × ℂ → W),
      InjOn body (univ ×ˢ D.toriᶜ) ∧
      IsLocalDiffeomorphOn (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) ∞ body
        (univ ×ˢ D.toriᶜ) ∧
      Function.Injective neck ∧
      IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ neck ∧
      body '' (univ ×ˢ D.toriᶜ) ∪ range neck = univ ∧
      (∀ θ (z : ℂ), (z ^ 2).im ≠ 0 →
        neck (θ, z) =
          body ((z ^ 2).re, D.collar (if 0 < z.im then 0 else 1) (θ, (z ^ 2).im))) ∧
      ∀ θ (z : ℂ), (z ^ 2).im = 0 → neck (θ, z) ∉ body '' (univ ×ˢ D.toriᶜ) := by
  classical
  let O : TopologicalSpace.Opens X.Y :=
    ⟨D.toriᶜ, (isClosed_iUnion_of_finite fun i => (isCompact_range
      ((D.isCollarPair.1 i).1.continuous.comp (by fun_prop))).isClosed).isOpen_compl⟩
  obtain ⟨M₁, _, _, _, _, ⟨e₁⟩⟩ := exists_diffeomorph_euclidean (m := 4)
    (I := ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (Homeomorph.refl _) (fun _ => rfl)
    (by simp) (ℝ × O)
  obtain ⟨M₂, _, _, _, _, ⟨e₂⟩⟩ := exists_diffeomorph_euclidean (m := 4)
    (I := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (Homeomorph.refl _) (fun _ => rfl)
    (by simp [Complex.finrank_real_complex]) ((Circle × Circle) × ℂ)
  -- the gluing map on the part of the plane where the square is not real
  have hO : ∀ k θ (s : ℝ), s ≠ 0 → D.collar k (θ, s) ∈ O := fun k θ s hs =>
    D.isCollarPair.notMem_coreTori k θ hs
  let o₀ : O := ⟨D.collar 0 ((1, 1), 1), hO 0 _ 1 one_ne_zero⟩
  let g : (Circle × Circle) × ℂ → ℝ × O := fun q => ((q.2 ^ 2).re,
    if h : (q.2 ^ 2).im ≠ 0 then
      ⟨D.collar (if 0 < q.2.im then 0 else 1) (q.1, (q.2 ^ 2).im), hO _ _ _ h⟩ else o₀)
  have hg : ∀ θ (z : ℂ), (z ^ 2).im ≠ 0 → Prod.map id Subtype.val (g (θ, z)) =
      ((z ^ 2).re, D.collar (if 0 < z.im then 0 else 1) (θ, (z ^ 2).im)) := fun θ z hz => by
    simp only [g, Prod.map_apply, id_eq]
    rw [dif_pos hz]
  have him : ∀ z : ℂ, (z ^ 2).im ≠ 0 → z.im ≠ 0 := fun z hz h0 => hz (by simp [sq, h0])
  have hsqopen : IsOpen {q : (Circle × Circle) × ℂ | (q.2 ^ 2).im ≠ 0} :=
    isOpen_ne.preimage (Complex.continuous_im.comp (continuous_snd.pow 2))
  have hgl : ∀ q : (Circle × Circle) × ℂ, (q.2 ^ 2).im ≠ 0 →
      IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ))
        (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) ∞ g q := by
    rintro ⟨θ, z⟩ hz
    have hne := him z hz
    set k : Fin 2 := if 0 < z.im then 0 else 1
    let F : (Circle × Circle) × ℂ → ℝ × X.Y :=
      Prod.map id (D.collar k) ∘ planeSlices ∘ Prod.map id fun w : ℂ => w ^ 2
    have hF : IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ))
        (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) ∞ F (θ, z) := by
      refine IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl _ _ ∞).isLocalDiffeomorph θ)
          (Manifold.isLocalDiffeomorphAt_of_analyticAt (analyticAt_id.pow 2) ?_))
        (planeSlices.isLocalDiffeomorph _))
        (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl _ _ ∞).isLocalDiffeomorph _)
          (D.isCollarPair.isLocalDiffeomorph k _))
      simp only [ne_eq]
      intro h0
      exact hne (by simp_all)
    have hev : ∀ᶠ q in 𝓝 ((θ, z) : (Circle × Circle) × ℂ),
        Prod.map id Subtype.val (g q) = F q := by
      have h1 : ∀ᶠ q in 𝓝 ((θ, z) : (Circle × Circle) × ℂ),
          (0 < q.2.im ↔ 0 < z.im) := by
        have hc : ContinuousAt (fun q : (Circle × Circle) × ℂ => q.2.im) (θ, z) := by fun_prop
        rcases lt_or_gt_of_ne hne with h | h
        · filter_upwards [hc.eventually (gt_mem_nhds h)] with q hq using
            iff_of_false hq.not_gt h.not_gt
        · filter_upwards [hc.eventually (lt_mem_nhds h)] with q hq using iff_of_true hq h
      filter_upwards [hsqopen.mem_nhds hz, h1] with q hq hs
      rw [hg q.1 q.2 hq]
      simp only [F, k, Function.comp_apply, planeSlices, hs]
      rfl
    have hv : ∀ p, IsLocalDiffeomorphAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3))
        (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) ∞
        (Prod.map id Subtype.val : ℝ × O → ℝ × X.Y) p := fun p =>
      IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl _ _ ∞).isLocalDiffeomorph _)
        (Manifold.isLocalDiffeomorph_subtype_val O _)
    refine IsLocalDiffeomorphAt.of_comp_left ?_ (hv _)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hF (hev.mono fun _ h => h.symm))
    exact ((IsEmbedding.id.prodMap IsEmbedding.subtypeVal).isInducing.continuousAt_iff).2
      (hF.contMDiffAt.continuousAt.congr (hev.mono fun _ h => h.symm))
  have hginj : InjOn g {q | (q.2 ^ 2).im ≠ 0} := by
    rintro ⟨θ, z⟩ hz ⟨θ', z'⟩ hz' e
    have h := congrArg (Prod.map id Subtype.val) e
    rw [hg θ z hz, hg θ' z' hz', Prod.mk.injEq] at h
    obtain ⟨hre, hc⟩ := h
    by_cases hsame : (0 < z.im ↔ 0 < z'.im)
    · simp only [hsame] at hc
      have h' := (D.isCollarPair.1 _).1.injective hc
      rw [Prod.mk.injEq] at h'
      obtain ⟨rfl, hi⟩ := h'
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (Complex.ext hre hi) with rfl | rfl
      · rfl
      · exact absurd hsame (by
          rcases lt_or_gt_of_ne (him z' hz') with h | h <;> simp [h, h.not_gt])
    · exfalso
      split_ifs at hc with a b b
      · exact hsame (iff_of_true a b)
      · exact disjoint_left.1 D.isCollarPair.2 ⟨_, rfl⟩ ⟨_, hc.symm⟩
      · exact disjoint_left.1 D.isCollarPair.2 ⟨_, rfl⟩ ⟨_, hc⟩
      · exact hsame (iff_of_false a b)
  -- the gluing
  let U : TopologicalSpace.Opens M₂ :=
    ⟨{n | ((e₂.symm n).2 ^ 2).im ≠ 0}, hsqopen.preimage e₂.symm.continuous⟩
  have : Nonempty M₂ := ⟨e₂ ((1, 1), 0)⟩
  obtain ⟨G, hGU, hGV, hGσ, hG⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt
    (I := 𝓡 4) (n := ∞) U (fun n => e₁ (g (e₂.symm n)))
    (fun n hn n' hn' h => e₂.symm.injective (hginj hn hn' (e₁.injective h)))
    fun n hn => IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (e₂.symm.isLocalDiffeomorph n) (hgl _ hn)) (e₁.isLocalDiffeomorph _)
  have hU : ∀ θ (z : ℂ), e₂ (θ, z) ∈ G.U ↔ (z ^ 2).im ≠ 0 := fun θ z => by
    rw [hGU]
    show ((e₂.symm (e₂ (θ, z))).2 ^ 2).im ≠ 0 ↔ _
    rw [e₂.symm_apply_apply]
  have hT2 : T2Space G.Space := G.t2Space fun n m hn hm => by
    obtain ⟨⟨θ, z⟩, rfl⟩ := e₂.surjective n
    obtain ⟨⟨t, y⟩, rfl⟩ := e₁.surjective m
    replace hn : (z ^ 2).im = 0 := not_not.1 fun h => hn ((hU θ z).2 h)
    obtain ⟨ε, hε, hyK, hK⟩ := D.exists_notMem_collars (y := y) y.2
    refine ⟨e₂.symm ⁻¹' {q | |(q.2 ^ 2).im| < ε},
      e₁.symm ⁻¹' {p | (p.2 : X.Y) ∈ (⋃ k, D.collar k '' (univ ×ˢ Icc (-ε) ε))ᶜ},
      (isOpen_lt (by fun_prop) continuous_const).preimage e₂.symm.continuous,
      (hK.isOpen_compl.preimage (continuous_subtype_val.comp continuous_snd)).preimage
        e₁.symm.continuous, ?_, ?_, ?_⟩
    · show |((e₂.symm (e₂ (θ, z))).2 ^ 2).im| < ε
      rw [e₂.symm_apply_apply]
      show |(z ^ 2).im| < ε
      rwa [hn, abs_zero]
    · show ((e₁.symm (e₁ (t, y))).2 : X.Y) ∈ (⋃ k, D.collar k '' (univ ×ˢ Icc (-ε) ε))ᶜ
      rw [e₁.symm_apply_apply]
      exact hyK
    · intro n' hA hn' hB
      rw [hGU] at hn'
      rw [hGσ] at hB
      have hB' : ((e₁.symm (e₁ (g (e₂.symm n')))).2 : X.Y) ∈
          (⋃ k, D.collar k '' (univ ×ˢ Icc (-ε) ε))ᶜ := hB
      rw [e₁.symm_apply_apply] at hB'
      have hA' : |((e₂.symm n').2 ^ 2).im| < ε := hA
      exact hB' (mem_iUnion.2 ⟨_, ((e₂.symm n').1, ((e₂.symm n').2 ^ 2).im),
        ⟨trivial, abs_le.1 (le_of_lt hA')⟩, (congrArg Prod.snd (hg _ _ hn')).symm⟩)
  have := Manifold.OpenGluing.isManifold hG
  -- the two pieces
  let body : ℝ × X.Y → G.Space := fun p =>
    if h : p.2 ∈ O then G.inr (e₁ (p.1, ⟨p.2, h⟩)) else G.inr (e₁ (p.1, o₀))
  have hbody : ∀ p : ℝ × O, body (p.1, p.2) = G.inr (e₁ p) := fun p => dif_pos p.2.2
  have hlb : ∀ p : ℝ × O, IsLocalDiffeomorphAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) ∞
      body (p.1, p.2) := fun p => by
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := (Prod.map id Subtype.val : ℝ × O → ℝ × X.Y))
      (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl _ _ ∞).isLocalDiffeomorph p.1)
        (Manifold.isLocalDiffeomorph_subtype_val O p.2))
      (IsLocalDiffeomorphAt.comp _ _ (e₁.isLocalDiffeomorph p)
        (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hG (e₁ p)))
      (Eventually.of_forall fun q => hbody q)
  refine ⟨G.Space, inferInstance, hT2, inferInstance, inferInstance, body,
    fun q => G.inl (e₂ q), ?_, ?_, G.inl_injective.comp e₂.injective,
    fun q => IsLocalDiffeomorphAt.comp _ _ (e₂.isLocalDiffeomorph q)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hG _), ?_, ?_, ?_⟩
  · rintro ⟨t, y⟩ ⟨-, hy⟩ ⟨t', y'⟩ ⟨-, hy'⟩ e
    rw [hbody (t, ⟨y, hy⟩), hbody (t', ⟨y', hy'⟩)] at e
    exact congrArg (Prod.map id Subtype.val) (e₁.injective (G.inr_injective e))
  · rintro ⟨⟨t, y⟩, -, hy⟩
    exact hlb (t, ⟨y, hy⟩)
  · refine eq_univ_of_forall fun w => ?_
    obtain ⟨n | m, rfl⟩ := G.surjective_proj w
    · exact Or.inr ⟨e₂.symm n, congrArg G.inl (e₂.apply_symm_apply n)⟩
    · obtain ⟨⟨t, y⟩, rfl⟩ := e₁.surjective m
      exact Or.inl ⟨(t, y), ⟨trivial, y.2⟩, hbody (t, y)⟩
  · intro θ z hz
    show G.inl _ = _
    rw [show G.inl (e₂ (θ, z)) = G.inr (G.σ (e₂ (θ, z))) from (G.inr_σ ((hU θ z).2 hz)).symm,
      hGσ]
    simp only [e₂.symm_apply_apply]
    have h := hg θ z hz
    rw [← hbody (g (θ, z))]
    exact congrArg body h
  · rintro θ z hz ⟨⟨t, y⟩, ⟨-, hy⟩, e⟩
    rw [hbody (t, ⟨y, hy⟩)] at e
    exact (hU θ z).1 (G.inl_eq_inr_iff.1 e.symm).1 hz

end FarTopology.Excision

end
