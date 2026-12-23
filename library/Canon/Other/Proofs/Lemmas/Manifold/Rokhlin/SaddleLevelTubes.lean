import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SliceMaps
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleModel
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleTurn
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TopLevel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalSurgeryExists

/-!
# The tubes in which a saddle chart meets the levels

A saddle chart meets a level slice below its critical value in an open solid torus about the
attaching circle, oriented as the slice, and one above in a solid torus about the belt circle.

## Main definitions

* `Canon.IsOrientedSaddleChart`: the properties of a saddle chart of a four-manifold.

## Main results

* `Canon.IsOrientedSaddleChart.exists_tube`, `Canon.IsOrientedSaddleChart.exists_newTube`.
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

attribute [local instance] finrank_real_complex_fact'

section Smooth

variable {δ s : ℝ}

/-- The saddle points of positive difference of squares depend smoothly on the directions. -/
theorem contMDiff_saddlePoint (hs : 0 < s) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      fun q : Circle × ℂ => saddlePoint δ s q.1 q.2 := by
  have hq : ContDiff ℝ ∞ fun p : ℂ × ℂ => squeeze δ p.2 :=
    OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd
  have hsn : ContDiff ℝ ∞ fun p : ℂ × ℂ => ‖squeeze δ p.2‖ ^ 2 := hq.norm_sq ℝ
  have hr : ContDiff ℝ ∞ fun p : ℂ × ℂ => saddleRadius ‖squeeze δ p.2‖ s := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => √(s ^ 2 + 4 * ‖squeeze δ p.2‖ ^ 2) :=
      (contDiff_const.add (contDiff_const.mul hsn)).sqrt fun p => by positivity
    unfold saddleRadius
    refine ((contDiff_const.add h1).div_const 2).sqrt fun p => ?_
    have := Real.sqrt_nonneg (s ^ 2 + 4 * ‖squeeze δ p.2‖ ^ 2)
    positivity
  have hi : ContDiff ℝ ∞ fun p : ℂ × ℂ => (saddleRadius ‖squeeze δ p.2‖ s)⁻¹ :=
    hr.inv fun p => (saddleRadius_pos (.inr hs)).ne'
  have hF : ContDiff ℝ ∞ fun p : ℂ × ℂ =>
      (saddleRadius ‖squeeze δ p.2‖ s • p.1, (saddleRadius ‖squeeze δ p.2‖ s)⁻¹ • squeeze δ p.2) :=
    (hr.smul contDiff_fst).prodMk (hi.smul hq)
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere (n := 1)
  have hq2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ fun q : Circle × ℂ => ((q.1 : ℂ), q.2) :=
    (hcoe.comp contMDiff_fst).prodMk_space contMDiff_snd
  exact (hF.contMDiff.comp hq2).congr fun q => rfl

/-- The directions of a point off the cocore depend smoothly on it. -/
theorem contMDiffAt_saddleInverse {p : ℂ × ℂ} (hp : p.1 ≠ 0) (h : ‖p.1‖ * ‖p.2‖ < δ) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (saddleInverse δ) p := by
  have hmem : ‖p.1‖ • p.2 ∈ Metric.ball (0 : ℂ) δ := by simpa [norm_smul] using h
  refine ((contMDiffAt_exp_arg hp).comp p contDiff_fst.contMDiff.contMDiffAt).prodMk ?_
  have hmul : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖q.1‖ • q.2) p :=
    (contDiffAt_fst.norm ℝ hp).smul contDiffAt_snd
  exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
    (Metric.isOpen_ball.mem_nhds hmem)).comp p hmul).contMDiffAt

end Smooth

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X]

/-- A map of a saddle domain into a four-manifold is a chart in which the function is the saddle,
with the turned axes of the first plane and those of the second forming positive frames. -/
structure IsOrientedSaddleChart (oX : ManifoldOrientation (𝓡 4) X) (f : X → ℝ) (δ lo hi c : ℝ)
    (g : ℂ × ℂ → X) : Prop where
  width_pos : 0 < δ
  value_mem : c ∈ Ioo lo hi
  isLocalDiffeomorphAt : ∀ p ∈ saddleDomain δ lo hi c,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ g p
  injOn : InjOn g (saddleDomain δ lo hi c)
  height : ∀ p ∈ saddleDomain δ lo hi c, f (g p) = c - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
  oriented : ∀ p ∈ saddleDomain δ lo hi c, IsPositiveTangentFrame oX
    fun k => tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) g
      ⟨p, (![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] k : ℂ × ℂ)⟩

variable {oX : ManifoldOrientation (𝓡 4) X} {f : X → ℝ} {V : X → EuclideanSpace ℝ (Fin 4)}
  {N : ClosedOrientedManifold 3} {t : ℝ} {κ : N.carrier → X}

/-- Three vectors of a level slice which a descending vector completes to a positive frame form
a positive frame. -/
theorem IsFlowSlice.isPositiveTangentFrame_of_snoc (hl : IsFlowSlice oX V N.orientation κ)
    (hV : IsGradientLike f V) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hrange : range κ = f ⁻¹' {t})
    {x : N.carrier} {e : Fin 3 → TangentBundle (𝓡 3) N.carrier} (hx : ∀ i, (e i).proj = x)
    {w : TangentBundle (𝓡 4) X} (hw : w.proj = κ x)
    (hneg : differential (𝓡 4) 𝓘(ℝ, ℝ) f w.proj w.2 < 0)
    (hpos : IsPositiveTangentFrame oX
      (Fin.snoc (fun i => tangentMap (𝓡 3) (𝓡 4) κ (e i)) w)) :
    IsPositiveTangentFrame N.orientation e := by
  obtain ⟨c, hc⟩ := exists_isPositiveTangentFrame_iff_det N.orientation x
  obtain ⟨d, hd⟩ := exists_sliceTuple_iff_det oX V κ x
  obtain ⟨b, hbx, hb⟩ := exists_isPositiveTangentFrame N.orientation x
  have hdb := (hd b hbx).1 (hl.oriented b hb)
  have hcb := (hc b hbx).1 hb
  suffices he : IsPositiveTangentFrame oX (sliceTuple V κ e) by
    have hde := (hd e hx).1 he
    refine (hc e hx).2 (pos_of_mul_pos_left ?_ (sq_nonneg (d * (componentsMatrix b).det)))
    linarith [mul_pos (mul_pos hdb hcb) hde,
      show c * (componentsMatrix e).det * (d * (componentsMatrix b).det) ^ 2 =
        d * (componentsMatrix b).det * (c * (componentsMatrix b).det) *
          (d * (componentsMatrix e).det) by ring]
  set D : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := differential (𝓡 4) 𝓘(ℝ, ℝ) f (κ x)
  obtain ⟨q, u⟩ := w
  obtain rfl : q = κ x := hw
  have hDu : D u < 0 := hneg
  have hreg : ¬ IsCriticalPoint (𝓡 4) f (κ x) := fun hp =>
    hl.field_ne_zero x (hV.field_eq_zero hp)
  have hDV : D (-V (κ x)) < 0 := by
    rw [map_neg, neg_lt_zero]
    exact hV.2.1 _ hreg
  have hDκ : ∀ j, D ((tangentMap (𝓡 3) (𝓡 4) κ (e j)).2) = 0 := fun j => by
    have hz : differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ κ) x (e j).2 = 0 := by
      rw [show f ∘ κ = fun _ => t from funext fun z => hrange.le (mem_range_self z), differential,
        mfderiv_const]
      rfl
    rw [differential_comp (hf.mdifferentiableAt (by simp))
      (hl.contMDiff.mdifferentiableAt (by simp))] at hz
    show D (mfderiv (𝓡 3) (𝓡 4) κ (e j).proj (e j).2) = 0
    rw [hx j]
    exact hz
  obtain ⟨y, h4, hy, hp⟩ := hpos
  obtain rfl : κ x = y := by
    rw [← hy (Fin.last 3), Fin.snoc_last]
  refine ⟨κ x, h4, fun k => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [sliceTuple_last, hx 0]
    · rw [sliceTuple_castSucc]; exact congrArg κ (hx j)
  set v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) → EuclideanSpace ℝ (Fin 4) :=
    fun i => ((Fin.snoc (fun i => tangentMap (𝓡 3) (𝓡 4) κ (e i))
      (⟨κ x, u⟩ : TangentBundle (𝓡 4) X) : Fin 4 → TangentBundle (𝓡 4) X) (Fin.cast h4 i)).2
    with hv
  set l := Fin.cast h4.symm (Fin.last 3) with hl₀
  have hvj : ∀ j : Fin 3, v (Fin.cast h4.symm j.castSucc) =
      (tangentMap (𝓡 3) (𝓡 4) κ (e j)).2 := fun j =>
    congrArg (fun p : TangentBundle (𝓡 4) X => p.2) (Fin.snoc_castSucc ..)
  have hvl : v l = u :=
    congrArg (fun p : TangentBundle (𝓡 4) X => (p.2 : EuclideanSpace ℝ (Fin 4)))
      (show (Fin.snoc (fun i => tangentMap (𝓡 3) (𝓡 4) κ (e i))
        (⟨κ x, u⟩ : TangentBundle (𝓡 4) X) : Fin 4 → TangentBundle (𝓡 4) X) (Fin.last 3) = ⟨κ x, u⟩
        from Fin.snoc_last ..)
  have hne : ∀ j : Fin 3, Fin.cast h4.symm j.castSucc ≠ l := fun j =>
    (Fin.cast_injective _).ne (Fin.castSucc_lt_last j).ne
  have h := IsPositiveFrame.update_of_apply_neg (Fintype.card_fin _) (φ := D.toLinearMap) (j := l)
    (w := -V (κ x)) (v := v) hp (fun i hi => ?_) (hvl ▸ hDu) hDV
  · refine (iff_of_eq (congrArg _ (funext fun i => ?_))).2 h
    obtain ⟨i, rfl⟩ : ∃ k, Fin.cast h4.symm k = i := ⟨Fin.cast h4 i, Fin.ext rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine Eq.trans ?_ (update_self l (-V (κ x)) v).symm
      show (sliceTuple V κ e (Fin.last 3)).2 = _
      rw [sliceTuple_snd_last, hx 0]
    · refine Eq.trans ?_ (update_of_ne (hne j) (-V (κ x)) v).symm
      show (sliceTuple V κ e j.castSucc).2 = _
      rw [hvj, sliceTuple_castSucc]
  · obtain ⟨i, rfl⟩ : ∃ k, Fin.cast h4.symm k = i := ⟨Fin.cast h4 i, Fin.ext rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun e' => hi (congrArg _ e')
    show D (v _) = 0
    rw [hvj]
    exact hDκ j

/-- An injective local diffeomorphism of an open set meets a level in a solid torus, as soon as
the solid torus parametrises the part of the set at that height. -/
theorem IsFlowSlice.exists_openTube (hl : IsFlowSlice oX V N.orientation κ)
    (hemb : Topology.IsEmbedding κ) (hrange : range κ = f ⁻¹' {t})
    {g : ℂ × ℂ → X} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hloc : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ g p)
    (hinj : InjOn g U) {P : Circle × ℂ → ℂ × ℂ} {R : ℂ × ℂ → Circle × ℂ}
    (hP : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ P) (hPU : ∀ q, P q ∈ U)
    (hPt : ∀ q, f (g (P q)) = t)
    (hR : ∀ p ∈ U, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ R p)
    (hRP : ∀ q, R (P q) = q) (hPR : ∀ p ∈ U, f (g p) = t → P (R p) = p) :
    ∃ T : Circle × ℂ → N.carrier, (∀ q, κ (T q) = g (P q)) ∧ Topology.IsOpenEmbedding T ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T ∧ range T = κ ⁻¹' (g '' U) := by
  have hmem : ∀ q, g (P q) ∈ range κ := fun q => hrange.ge (hPt q)
  choose T hT using hmem
  have hgO : IsOpen (g '' U) := isOpen_iff_mem_nhds.2 fun y ⟨p, hp, hy⟩ =>
    hy ▸ (contMDiffAt_invFunOn_of_injOn hU hinj hp (hloc p hp)).2
  set O := κ ⁻¹' (g '' U)
  have hO : IsOpen O := hgO.preimage hl.contMDiff.continuous
  have hTc : Continuous T := by
    refine hemb.isInducing.continuous_iff.2 ?_
    rw [show κ ∘ T = g ∘ P from funext hT]
    exact continuous_iff_continuousAt.2 fun q =>
      (hloc _ (hPU q)).contMDiffAt.continuousAt.comp hP.continuous.continuousAt
  have hTs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T := fun q => by
    obtain ⟨v, rfl⟩ := IsOrientedTube.exists_solidTorusCoord q
    have hv := TubeGluing.isLocalDiffeomorph_solidTorusCoord v
    refine hv.contMDiffAt_comp_iff_o.1 (hl.contMDiffAt_lift
      (hTc.continuousAt.comp hv.contMDiffAt.continuousAt) ?_)
    show ContMDiffAt (𝓡 3) (𝓡 4) ∞ ((κ ∘ T) ∘ solidTorusCoord) v
    rw [show κ ∘ T = g ∘ P from funext hT]
    exact ((hloc _ (hPU _)).contMDiffAt.comp _ (hP _)).comp v hv.contMDiffAt
  let S : N.carrier → Circle × ℂ := fun x => R (invFunOn g U (κ x))
  have hST : ∀ q, S (T q) = q := fun q => by
    simp only [S, hT, hinj.leftInvOn_invFunOn (hPU q), hRP]
  have hTS : ∀ x ∈ O, T (S x) = x := by
    rintro x ⟨p, hp, hx⟩
    refine hemb.injective ?_
    rw [hT]
    simp only [S, ← hx, hinj.leftInvOn_invFunOn hp]
    rw [hPR p hp (hx ▸ hrange.le (mem_range_self x))]
  let Φ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) N.carrier ∞ :=
    { toFun := T
      invFun := S
      source := univ
      target := O
      map_source' := fun q _ => ⟨P q, hPU q, (hT q).symm⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => hST q
      right_inv' := hTS
      open_source := isOpen_univ
      open_target := hO
      contMDiffOn_toFun := hTs.contMDiffOn
      contMDiffOn_invFun := by
        rintro x ⟨p, hp, hx⟩
        have h1 := (contMDiffAt_invFunOn_of_injOn hU hinj hp (hloc p hp)).1
        rw [hx] at h1
        have h2 := hR p hp
        rw [← hinj.leftInvOn_invFunOn hp, hx] at h2
        exact ((h2.comp _ h1).comp x (hl.contMDiff x)).contMDiffWithinAt }
  refine ⟨T, hT, Φ.toOpenPartialHomeomorph.isOpenEmbedding rfl, fun q =>
    ⟨Φ, mem_univ _, fun _ _ => rfl⟩, ?_⟩
  rw [← image_univ]
  exact Φ.toPartialEquiv.image_source_eq_target

namespace IsOrientedSaddleChart

variable {δ lo hi c : ℝ} {g : ℂ × ℂ → X} (hg : IsOrientedSaddleChart oX f δ lo hi c g)
  (hl : IsFlowSlice oX V N.orientation κ) (hemb : Topology.IsEmbedding κ)
  (hrange : range κ = f ⁻¹' {t}) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
  (hV : IsGradientLike f V) (ht : t ∈ Ioo lo hi)

include hg hl hemb hrange hf hV ht in
/-- Below the critical value the chart meets the level in an oriented tube about the attaching
circle. -/
theorem exists_tube (htc : t < c) :
    ∃ T : Circle × ℂ → N.carrier, (∀ z w, κ (T (z, w)) = g (saddlePoint δ (c - t) z w)) ∧
      IsOrientedTube N.orientation (coreCircle T) T ∧
      range T = κ ⁻¹' (g '' saddleDomain δ lo hi c) := by
  have hs : 0 < c - t := sub_pos.2 htc
  set P : Circle × ℂ → ℂ × ℂ := fun q => saddlePoint δ (c - t) q.1 q.2 with hPdef
  have hdom : ∀ q, P q ∈ saddleDomain δ lo hi c := fun q =>
    saddlePoint_mem_saddleDomain hg.width_pos ht (.inr htc)
  set U := {p | p ∈ saddleDomain δ lo hi c ∧ p.1 ≠ 0}
  have hU : IsOpen U :=
    (isOpen_saddleDomain δ lo hi c).inter (isOpen_ne.preimage continuous_fst)
  have hfst : ∀ p, p ∈ saddleDomain δ lo hi c → f (g p) = t → p.1 ≠ 0 := fun p hp hpt h0 => by
    rw [hg.height p hp, h0, norm_zero] at hpt
    nlinarith
  have hPt : ∀ q, f (g (P q)) = t := fun q => by
    rw [hg.height _ (hdom q)]
    have := norm_sq_sub_saddlePoint (δ := δ) (z := q.1) (w := q.2) (.inr hs)
    simp only [hPdef]
    linarith
  obtain ⟨T, hT, hemb, hloc, hran⟩ := hl.exists_openTube hemb hrange hU
    (fun p hp => hg.isLocalDiffeomorphAt p hp.1) (hg.injOn.mono fun p hp => hp.1)
    (P := P) (R := saddleInverse δ) (contMDiff_saddlePoint hs)
    (fun q => ⟨hdom q, hfst _ (hdom q) (hPt q)⟩) hPt
    (fun p hp => contMDiffAt_saddleInverse hp.2 hp.1.1)
    (fun q => saddleInverse_saddlePoint (.inr hs)) fun p hp hpt => by
      have h := saddlePoint_saddleInverse hg.width_pos hp.2 hp.1.1
      rw [hg.height p hp.1] at hpt
      rwa [show ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 = c - t by linarith] at h
  refine ⟨T, fun z w => hT (z, w), ⟨hemb, hloc, rfl, ?_⟩, ?_⟩
  swap
  · rw [hran]
    refine Subset.antisymm (preimage_mono (image_mono fun p hp => hp.1)) ?_
    rintro x ⟨p, hp, hx⟩
    exact ⟨p, ⟨hp, hfst p hp (hx ▸ hrange.le (mem_range_self x))⟩, hx⟩
  set G := T ∘ solidTorusCoord with hG
  have hGloc : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G v := fun v =>
    (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).comp _ _ (hloc _)
  suffices h0 : PreservesOrientationAt (standardOrientation 3) N.orientation G 0 by
    intro v
    obtain ⟨hd, hiff⟩ := h0.of_isPreconnected isPreconnected_univ
      (fun y _ => (hGloc y).contMDiffAt.of_le (by simp))
      (fun y _ => bijective_differential (hGloc y) (by simp)) (mem_univ 0) (mem_univ v)
    refine ⟨finrank_euclideanSpace_fin, ?_⟩
    exact (iff_of_eq (congrArg _ (funext fun i => rfl))).1
      ((hiff _).1 (PuncturedSum.isPositiveFrame_single 3 v))
  refine (preservesOrientationAt_or_neg (bijective_differential (hGloc 0) (by simp))
    ).resolve_right fun hn => ?_
  -- the standard frame at the core, followed by the radius, is positive in the filling
  set e : Fin 3 → TangentBundle (𝓡 3) N.carrier := fun i => tangentMap (𝓡 3) (𝓡 3) G
    ⟨0, EuclideanSpace.single i 1⟩ with he
  set q₀ := solidTorusCoord 0 with hq₀
  set ρ := √(c - t) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 hs
  set k := ρ⁻¹ * δ with hk
  have hk0 : 0 < k := mul_pos (inv_pos.2 hρ) hg.width_pos
  set p₀ : ℂ × ℂ := ((ρ : ℂ), 0) with hp₀
  have hr0 : saddleRadius 0 (c - t) = ρ := by
    simp [saddleRadius, hρdef, Real.sqrt_sq hs.le]
  have hPz : ∀ z : Circle, P (z, 0) = (ρ • (z : ℂ), 0) := fun z => by
    simp [hPdef, saddlePoint, squeeze_zero, hr0]
  have hq : q₀ = (1, 0) := by
    simp [hq₀, solidTorusCoord, Complex.ext_iff]
  have hP0 : P q₀ = p₀ := by
    rw [hq, hPz]
    simp [hp₀, Complex.real_smul]
  have hgl := hg.isLocalDiffeomorphAt p₀ (hP0 ▸ hdom q₀)
  have hPd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ × ℂ) (P ∘ solidTorusCoord) 0 :=
    ((contMDiff_saddlePoint hs).contMDiffAt.comp _
      (TubeGluing.isLocalDiffeomorph_solidTorusCoord 0).contMDiffAt).mdifferentiableAt
        (n := ∞) (by simp)
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ := fderiv ℝ (P ∘ solidTorusCoord) 0
  have hline : ∀ i, HasDerivAt (fun r : ℝ => P (solidTorusCoord (r • EuclideanSpace.single i 1)))
      (D (EuclideanSpace.single i 1)) 0 := fun i => by
    have hl : HasDerivAt (fun r : ℝ => r • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    exact (mdifferentiableAt_iff_differentiableAt.1 hPd).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
      (by simp)
  have hD : ∀ i, D (EuclideanSpace.single i 1) =
      (![(ρ • Complex.I, 0), (0, k • (1 : ℂ)), (0, k • Complex.I)] i : ℂ × ℂ) := by
    intro i
    fin_cases i
    · refine (hline 0).unique ?_
      have he' : (fun r : ℝ => P (solidTorusCoord (r • EuclideanSpace.single 0 1))) =
          fun r : ℝ => (ρ • Complex.exp (r * Complex.I), 0) := funext fun r => by
        rw [show solidTorusCoord (r • EuclideanSpace.single 0 1) = (Circle.exp r, 0) by
          simp [solidTorusCoord, Complex.ext_iff], hPz, Circle.coe_exp]
      rw [he']
      have := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_smul ρ
        ).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))
      simpa using this
    all_goals
      refine (hline _).unique ?_
    · have := hasDerivAt_saddlePoint (δ := δ) (s := c - t) hg.width_pos hs 1 (u := 1) norm_one
      simpa [hPdef, solidTorusCoord, hk, hρdef, Complex.real_smul, Complex.mk_eq_add_mul_I,
        mul_comm] using this
    · have := hasDerivAt_saddlePoint (δ := δ) (s := c - t) hg.width_pos hs 1 (u := Complex.I)
        Complex.norm_I
      simpa [hPdef, solidTorusCoord, hk, hρdef, Complex.real_smul, Complex.mk_eq_add_mul_I,
        mul_comm] using this
  have hcomp : ∀ i, tangentMap (𝓡 3) (𝓡 4) κ (e i) =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) g ⟨p₀,
        (![(ρ • Complex.I, 0), (0, k • (1 : ℂ)), (0, k • Complex.I)] i : ℂ × ℂ)⟩ := fun i => by
    rw [he, ← tangentMap_comp_at ⟨0, EuclideanSpace.single i 1⟩
      (hl.contMDiff.mdifferentiableAt (by simp)) ((hGloc 0).mdifferentiableAt (by simp)),
      show κ ∘ G = g ∘ (P ∘ solidTorusCoord) from funext fun v => hT _,
      tangentMap_comp_at ⟨0, EuclideanSpace.single i 1⟩
        (by rw [comp_apply, hP0]; exact hgl.mdifferentiableAt (by simp)) hPd]
    refine congrArg _ (TotalSpace.ext hP0 (heq_of_eq ?_))
    show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ × ℂ) (P ∘ solidTorusCoord) 0
      (EuclideanSpace.single i 1) = _
    rw [mfderiv_eq_fderiv]
    exact hD i
  set w : TangentBundle (𝓡 4) X :=
    tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) g ⟨p₀, ((1, 0) : ℂ × ℂ)⟩ with hw
  have hneg : differential (𝓡 4) 𝓘(ℝ, ℝ) f w.proj w.2 < 0 := by
    have hd : differential (𝓡 4) 𝓘(ℝ, ℝ) f w.proj w.2 =
        fderiv ℝ (f ∘ g) p₀ ((1, 0) : ℂ × ℂ) := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp p₀ (hf.mdifferentiableAt (by simp))
        (hgl.mdifferentiableAt (by simp))]
      rfl
    have hev : f ∘ g =ᶠ[𝓝 p₀] fun p => c - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
      Filter.eventually_of_mem ((isOpen_saddleDomain δ lo hi c).mem_nhds (hP0 ▸ hdom q₀))
        hg.height
    have hder := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p₀)).norm_sq).const_sub c).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p₀)).norm_sq)
    rw [hd, hev.fderiv_eq, show (fun p : ℂ × ℂ => c - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) =
      (fun x : ℂ × ℂ => c - ‖x.1‖ ^ 2) + fun x => ‖x.2‖ ^ 2 from rfl, hder.fderiv]
    simp [hp₀, Complex.inner]
    exact hρ
  have hpos : IsPositiveTangentFrame oX
      (Fin.snoc (fun i => tangentMap (𝓡 3) (𝓡 4) κ (e i)) w) := by
    obtain ⟨x, h4, hx, F, hF, hFo, hFv⟩ := hg.oriented p₀ (hP0 ▸ hdom q₀)
    refine ⟨g p₀, h4, fun j => ?_, F, hF, ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.snoc_last]; rfl
      · rw [Fin.snoc_castSucc, hcomp]; rfl
    · rw [hFo, ← hx 0]; rfl
    let L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) g p₀
    set F₄ := F.domDomCongr (finCongr h4)
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
    let u : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun j =>
      L (![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] j : ℂ × ℂ)
    have hu : 0 < F₄ u := hFv
    have hσ : Equiv.Perm.sign σ = 1 := by
      simp [σ, Equiv.Perm.sign_swap (show (1 : Fin 4) ≠ 2 by decide),
        Equiv.Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide)]
    have hval : (fun j => ((Fin.snoc (fun i => tangentMap (𝓡 3) (𝓡 4) κ (e i)) w :
        Fin 4 → TangentBundle (𝓡 4) X) j).2) =
        fun j => (![ρ, k, k, 1] j : ℝ) • u (σ j) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.snoc_last]
        simp [u, σ, L]
        rfl
      · rw [Fin.snoc_castSucc, hcomp i]
        show L (![(ρ • Complex.I, 0), (0, k • (1 : ℂ)), (0, k • Complex.I)] i) = _
        simp only [u, ← map_smul]
        congr 1
        fin_cases i <;> simp [σ, Equiv.swap_apply_def, Prod.smul_mk]
    have : 0 < F₄ fun j => (![ρ, k, k, 1] j : ℝ) • u (σ j) := by
      rw [F₄.map_smul_univ, show (fun j => u (σ j)) = u ∘ σ from rfl, F₄.map_perm, hσ, one_smul,
        Fin.prod_univ_four, smul_eq_mul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      positivity
    rw [← hval] at this
    exact this
  have hown : IsPositiveTangentFrame N.orientation e :=
    hl.isPositiveTangentFrame_of_snoc hV hf hrange (x := G 0) (fun _ => rfl)
      (by show g p₀ = κ (T q₀); rw [hT, hP0]) hneg hpos
  obtain ⟨x, h3, hx, hp⟩ := hown
  obtain rfl : G 0 = x := hx 0
  obtain ⟨hd, hiff⟩ := hn
  refine hp.not_neg ?_
  exact (iff_of_eq (congrArg _ (funext fun i => rfl))).1
    ((hiff _).1 (PuncturedSum.isPositiveFrame_single 3 0))

include hg hl hemb hrange ht in
/-- Above the critical value the chart meets the level in a solid torus about the belt circle. -/
theorem exists_newTube (htc : c < t) :
    ∃ T : Circle × ℂ → N.carrier,
      (∀ u v, κ (T (u, v)) = g (saddlePoint δ (t - c) u v).swap) ∧ Topology.IsOpenEmbedding T ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T ∧
      range T = κ ⁻¹' (g '' saddleDomain δ lo hi c) := by
  have hs : 0 < t - c := sub_pos.2 htc
  set P : Circle × ℂ → ℂ × ℂ := fun q => (saddlePoint δ (t - c) q.1 q.2).swap with hPdef
  have hnorm : ∀ q, ‖(P q).1‖ * ‖(P q).2‖ < δ ∧ c - ‖(P q).1‖ ^ 2 + ‖(P q).2‖ ^ 2 = t := fun q => by
    have h1 := norm_mul_saddlePoint (δ := δ) (z := q.1) (w := q.2) (.inr hs)
    have h2 := norm_sq_sub_saddlePoint (δ := δ) (z := q.1) (w := q.2) (.inr hs)
    simp only [hPdef, Prod.fst_swap, Prod.snd_swap]
    exact ⟨by rw [mul_comm, h1]; exact norm_squeeze_lt hg.width_pos _, by linarith⟩
  have hdom : ∀ q, P q ∈ saddleDomain δ lo hi c := fun q =>
    ⟨(hnorm q).1, (hnorm q).2.symm ▸ ht⟩
  have hPt : ∀ q, f (g (P q)) = t := fun q => by rw [hg.height _ (hdom q), (hnorm q).2]
  set U := {p | p ∈ saddleDomain δ lo hi c ∧ p.2 ≠ 0}
  have hU : IsOpen U :=
    (isOpen_saddleDomain δ lo hi c).inter (isOpen_ne.preimage continuous_snd)
  have hsnd : ∀ p, p ∈ saddleDomain δ lo hi c → f (g p) = t → p.2 ≠ 0 := fun p hp hpt h0 => by
    rw [hg.height p hp, h0, norm_zero] at hpt
    nlinarith
  have hswap : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (Prod.swap : ℂ × ℂ → ℂ × ℂ) :=
    (contDiff_snd.prodMk contDiff_fst).contMDiff
  obtain ⟨T, hT, hemb, hloc, hran⟩ := hl.exists_openTube hemb hrange hU
    (fun p hp => hg.isLocalDiffeomorphAt p hp.1) (hg.injOn.mono fun p hp => hp.1)
    (P := P) (R := fun p => saddleInverse δ p.swap)
    (hswap.comp (contMDiff_saddlePoint hs))
    (fun q => ⟨hdom q, hsnd _ (hdom q) (hPt q)⟩) hPt
    (fun p hp => (contMDiffAt_saddleInverse (p := p.swap) hp.2
      (by rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact hp.1.1)).comp p hswap.contMDiffAt)
    (fun q => by simp only [hPdef, Prod.swap_swap]; exact saddleInverse_saddlePoint (.inr hs))
    fun p hp hpt => by
      have h := saddlePoint_saddleInverse hg.width_pos (p := p.swap) hp.2
        (by rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact hp.1.1)
      rw [hg.height p hp.1] at hpt
      rw [show ‖p.swap.1‖ ^ 2 - ‖p.swap.2‖ ^ 2 = t - c by
        simp only [Prod.fst_swap, Prod.snd_swap]; linarith] at h
      simp only [hPdef, h, Prod.swap_swap]
  refine ⟨T, fun u v => hT (u, v), hemb, hloc, ?_⟩
  rw [hran]
  refine Subset.antisymm (preimage_mono (image_mono fun p hp => hp.1)) ?_
  rintro x ⟨p, hp, hx⟩
  exact ⟨p, ⟨hp, hsnd p hp (hx ▸ hrange.le (mem_range_self x))⟩, hx⟩

end IsOrientedSaddleChart

end Canon

end
