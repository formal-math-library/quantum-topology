/-
The intersection number with a framed compact surface, and its value on a transverse partner.
-/
import Canon.AlgebraicTopology.SurfaceClass
import Canon.Lemmas.SingularHomology.EuclideanLocal
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.SingularHomology.SurfaceClassEverywhere
import Canon.Lemmas.SingularHomology.TorusDegree
import Canon.Lemmas.SingularHomology.ZeroSetPairing
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The class of a framing projection

For an open embedding `ν` of `S × ℝ²` in a Hausdorff space `W`, with `S` compact, the projection
to `ℝ²` minus a vector `v` vanishes on the parallel copy of height `v`, so it gives an integral
functional on `H₂(W)`: the intersection number with that copy.  It does not depend on `v`, it
vanishes on the classes that avoid one copy, and it is a unit on a connected surface that meets
the zero section transversely in one point.  For the last fact only the two product structures
near the point are compared: the normal projection restricted to a transverse disc has a
homotopy inverse, made from the other chart.

## Main results

* `TopManifold.Framing.degree`: the functional.
* `TopManifold.Framing.degree_eq_zero_of_forall_ne`: it vanishes off a parallel copy.
* `TopManifold.Framing.isUnit_degree_of_transverse`: it is a unit on a transverse partner.
-/

open CategoryTheory Set Topology Metric AlgebraicTopology

noncomputable section

namespace TopManifold.Framing

/-- The plane of the normal coordinates. -/
abbrev Plane : Type := Fin 2 → ℝ

/-- The local homology of the plane at zero. -/
abbrev planeLocal : ModuleCat.{0} ℤ :=
  relativeHomology ℤ (univ : Set Plane) ({0}ᶜ : Set Plane) (subset_univ _) 2

/-- An identification of the local homology of the plane at zero with the integers. -/
def planeDegree : planeLocal ≃ₗ[ℤ] ℤ :=
  (relativeHomology.nonempty_linearEquiv_pi_compl_zero ℤ 2).some.symm

/-- If a composite of two endomorphisms of the local homology of the plane is bijective, so is
the first of them. -/
theorem bijective_of_comp_bijective (g b : planeLocal →ₗ[ℤ] planeLocal)
    (h : Function.Bijective (b ∘ g)) : Function.Bijective g := by
  let u := planeDegree.symm 1
  have hlin : ∀ (f : planeLocal →ₗ[ℤ] planeLocal) (x : planeLocal),
      planeDegree (f x) = planeDegree x * planeDegree (f u) := fun f x => by
    conv_lhs => rw [show x = planeDegree x • u by
      apply planeDegree.injective
      rw [map_zsmul, planeDegree.apply_symm_apply, smul_eq_mul, mul_one]]
    rw [map_zsmul, map_zsmul, smul_eq_mul]
  obtain ⟨x, hx⟩ := h.2 u
  have h1 : planeDegree x * planeDegree (g u) * planeDegree (b u) = 1 := by
    rw [← hlin g, ← hlin b, show b (g x) = u from hx, planeDegree.apply_symm_apply]
  have hu : IsUnit (planeDegree (g u)) := IsUnit.of_mul_eq_one (planeDegree x * planeDegree (b u))
    (by rw [← h1]; ring)
  refine ⟨fun a c hac => planeDegree.injective (hu.mul_right_cancel ?_), fun y => ?_⟩
  · rw [← hlin g, ← hlin g, hac]
  · refine ⟨planeDegree.symm (planeDegree y * hu.unit⁻¹.val), planeDegree.injective ?_⟩
    rw [hlin g, planeDegree.apply_symm_apply, mul_assoc, IsUnit.val_inv_mul, mul_one]

variable {W : Type} [TopologicalSpace W] [T2Space W] {S : Type} [TopologicalSpace S]
  [CompactSpace S] (ν : C(S × Plane, W)) (hν : IsOpenEmbedding ν)

/-- The inverse of a framing, on its image. -/
def coord : C(range ν, S × Plane) :=
  (hν.isEmbedding.toHomeomorph.symm : C(range ν, S × Plane))

omit [T2Space W] [CompactSpace S] in
/-- The inverse of a framing inverts it. -/
theorem coord_apply (q : S × Plane) (h : ν q ∈ range ν) : coord ν hν ⟨ν q, h⟩ = q :=
  hν.isEmbedding.toHomeomorph.symm_apply_apply q

omit [T2Space W] [CompactSpace S] in
/-- A framing inverts its inverse. -/
theorem apply_coord (y : range ν) : ν (coord ν hν y) = y :=
  congrArg Subtype.val (hν.isEmbedding.toHomeomorph.apply_symm_apply y)

/-- **The chart of a parallel copy**: the normal coordinate minus `v`. -/
def chart (v : Plane) : ZeroSetChart W Plane where
  nhd := range ν
  isOpen_nhd := hν.isOpen_range
  toMap := ⟨fun y => (coord ν hν y).2 - v, by fun_prop⟩
  isClosed_zeroSet := by
    have h : (Subtype.val '' ((fun y => (coord ν hν y).2 - v) ⁻¹' {0}) : Set W) =
        range fun s => ν (s, v) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(coord ν hν y).1, by
          rw [← sub_eq_zero.1 hy]
          exact apply_coord ν hν y⟩
      · rintro ⟨s, rfl⟩
        exact ⟨⟨ν (s, v), mem_range_self _⟩, by simp [coord_apply], rfl⟩
    rw [show ((⟨fun y => (coord ν hν y).2 - v, by fun_prop⟩ : C(range ν, Plane)) : range ν → Plane) =
      fun y => (coord ν hν y).2 - v from rfl, h]
    exact (isCompact_range (by fun_prop)).isClosed

/-- The zero set of the chart is the parallel copy. -/
theorem zeroSet_chart (v : Plane) : (chart ν hν v).zeroSet = range fun s => ν (s, v) := by
  ext x
  constructor
  · intro hx
    have hxn := (chart ν hν v).zeroSet_subset hx
    have h : (coord ν hν ⟨x, hxn⟩).2 - v = 0 := ((chart ν hν v).mem_zeroSet_iff hxn).1 hx
    exact ⟨(coord ν hν ⟨x, hxn⟩).1, by
      rw [← sub_eq_zero.1 h]
      exact apply_coord ν hν ⟨x, hxn⟩⟩
  · rintro ⟨s, rfl⟩
    refine ((chart ν hν v).mem_zeroSet_iff (mem_range_self _)).2 ?_
    show (coord ν hν ⟨ν (s, v), _⟩).2 - v = 0
    rw [coord_apply, sub_self]

/-- **The intersection number with a framed compact surface.** -/
def degree : (singularChainComplexB ℤ W).homology 2 →ₗ[ℤ] ℤ :=
  planeDegree.toLinearMap ∘ₗ ((chart ν hν 0).localClass ℤ 2).hom

/-- All parallel copies have the same class. -/
theorem localClass_chart (v : Plane) :
    (chart ν hν v).localClass ℤ 2 = (chart ν hν 0).localClass ℤ 2 := by
  refine ZeroSetChart.localClass_eq_of_segment ℤ (chart ν hν v) (chart ν hν 0) rfl
    (K := ν '' (univ ×ˢ closedBall 0 ‖v‖))
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image ν.continuous).isClosed
    (image_subset_range _ _) (fun x hx hxK s hs h0 => ?_) 2
  set w := (coord ν hν ⟨x, hx⟩).2
  have h1 : (1 - s) • (w - v) + s • (w - 0) = 0 := h0
  have h2 : w = (1 - s) • v := by
    rw [← sub_eq_zero, ← h1]
    module
  refine hxK ⟨coord ν hν ⟨x, hx⟩, ⟨mem_univ _, ?_⟩, apply_coord ν hν _⟩
  rw [mem_closedBall, dist_zero_right]
  calc ‖w‖ = |1 - s| * ‖v‖ := by rw [h2, norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖v‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [abs_le]
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    _ = ‖v‖ := one_mul _

/-- **The intersection number vanishes on what misses a parallel copy.** -/
theorem degree_eq_zero_of_forall_ne {X : Type} [TopologicalSpace X] (h : C(X, W)) (v : Plane)
    (hh : ∀ x s, h x ≠ ν (s, v)) (w : (singularChainComplexB ℤ X).homology 2) :
    degree ν hν ((HomologicalComplex.homologyMap (singularChainMap ℤ h) 2).hom w) = 0 := by
  have h0 := (chart ν hν v).homologyMap_comp_localClass_eq_zero ℤ h (fun x hx => by
    rw [zeroSet_chart] at hx
    obtain ⟨s, hs⟩ := hx
    exact hh x s hs.symm) 2
  rw [localClass_chart] at h0
  have h1 := congrArg (fun φ => φ.hom w) h0
  show planeDegree (((chart ν hν 0).localClass ℤ 2).hom _) = 0
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  rw [h1]
  simp

/-- **The intersection number is a unit on a transverse partner.**  The surface `T` meets the zero
section in the point `p` alone, and a chart at `p` carries `T` to the plane of the first two
coordinates and the zero section to that of the last two. -/
theorem isUnit_degree_of_transverse {T : Set W}
    {α : (singularChainComplexB ℤ W).homology 2} (hT : IsSurfaceClass T α) {p : W}
    (hp : T ∩ range (fun s => ν (s, 0)) = {p})
    (Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 4))) (hps : p ∈ Φ.source)
    (hΦT : Φ '' (Φ.source ∩ T) = Φ.target ∩ {y | y 2 = 0 ∧ y 3 = 0})
    (hΦS : Φ '' (Φ.source ∩ range fun s => ν (s, 0)) = Φ.target ∩ {y | y 0 = 0 ∧ y 1 = 0}) :
    IsUnit (degree ν hν α) := by
  classical
  have := hT.1
  set z : S → W := fun s => ν (s, 0) with hz_def
  have hzc : Continuous z := by fun_prop
  have hzi : Function.Injective z := fun a b h => congrArg Prod.fst (hν.injective h)
  have : T2Space S := .of_injective_continuous hzi hzc
  have hze : IsEmbedding z := (hzc.isClosedEmbedding hzi).isEmbedding
  have hpT : p ∈ T := (hp.ge (mem_singleton p)).1
  obtain ⟨s₀, hs₀⟩ := (hp.ge (mem_singleton p)).2
  -- membership in the two sheets, in coordinates
  have hT_iff : ∀ x ∈ Φ.source, x ∈ T ↔ (Φ x) 2 = 0 ∧ (Φ x) 3 = 0 := by
    intro x hx
    refine ⟨fun h => (hΦT.le (mem_image_of_mem Φ ⟨hx, h⟩)).2, fun h => ?_⟩
    obtain ⟨x', hx', he⟩ := hΦT.ge ⟨Φ.map_source hx, h⟩
    exact Φ.injOn hx'.1 hx he ▸ hx'.2
  have hS_iff : ∀ x ∈ Φ.source, x ∈ range z ↔ (Φ x) 0 = 0 ∧ (Φ x) 1 = 0 := by
    intro x hx
    refine ⟨fun h => (hΦS.le (mem_image_of_mem Φ ⟨hx, h⟩)).2, fun h => ?_⟩
    obtain ⟨x', hx', he⟩ := hΦS.ge ⟨Φ.map_source hx, h⟩
    exact Φ.injOn hx'.1 hx he ▸ hx'.2
  have hp0 : Φ p = 0 := by
    have h1 := (hT_iff p hps).1 hpT
    have h2 := (hS_iff p hps).1 ⟨s₀, hs₀⟩
    exact PiLp.ext fun i => by fin_cases i <;> [exact h2.1; exact h2.2; exact h1.1; exact h1.2]
  -- a product neighbourhood `N × ball δ` inside the chart
  obtain ⟨N, B, hN, hB, hs₀N, h0B, hNB⟩ := isOpen_prod_iff.1
    (Φ.open_source.preimage ν.continuous) s₀ 0
    (show z s₀ ∈ Φ.source from hs₀.symm ▸ hps)
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 hB 0 h0B
  obtain ⟨O, hO, hON⟩ := hze.isOpen_iff.1 hN
  have h0t : (0 : EuclideanSpace ℝ (Fin 4)) ∈ Φ.target := hp0 ▸ Φ.map_source hps
  have hO' : IsOpen (Φ.target ∩ Φ.symm ⁻¹' O) := Φ.isOpen_inter_preimage_symm hO
  obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 hO' 0 ⟨h0t, by
    rw [mem_preimage, ← hp0, Φ.left_inv hps, ← hs₀]
    exact hON.ge hs₀N⟩
  -- a small neighbourhood of the point in normal coordinates
  let A : Set (S × Plane) := ((z ⁻¹' (Φ.source ∩ Φ ⁻¹' ball 0 R)) ∩ N) ×ˢ ball 0 δ
  have hA : IsOpen A :=
    (((Φ.isOpen_inter_preimage isOpen_ball).preimage hzc).inter hN).prod isOpen_ball
  have hA0 : (s₀, (0 : Plane)) ∈ A := by
    refine ⟨⟨⟨hs₀.symm ▸ hps, ?_⟩, hs₀N⟩, mem_ball_self hδ⟩
    show Φ (z s₀) ∈ ball 0 R
    rw [show z s₀ = p from hs₀, hp0]
    exact mem_ball_self hR
  let L : C(Plane, EuclideanSpace ℝ (Fin 4)) := ⟨fun v => !₂[v 0, v 1, 0, 0], by fun_prop⟩
  let P : C(EuclideanSpace ℝ (Fin 4), Plane) := ⟨fun y => ![y 0, y 1], by fun_prop⟩
  have hL0 : L 0 = 0 := PiLp.ext fun i => by fin_cases i <;> rfl
  have hPL : ∀ v, P (L v) = v := fun v => funext fun i => by fin_cases i <;> rfl
  obtain ⟨r, hr, hrA⟩ : ∃ r > 0, ∀ v : Plane, ‖v‖ < r →
      L v ∈ Φ.target ∧ Φ.symm (L v) ∈ ν '' A := by
    have ho : IsOpen (L ⁻¹' (Φ.target ∩ Φ.symm ⁻¹' (ν '' A))) :=
      (Φ.isOpen_inter_preimage_symm (hν.isOpenMap _ hA)).preimage L.continuous
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 ho 0 ⟨hL0.symm ▸ h0t, (s₀, 0), hA0, by
      rw [hL0, ← hp0, Φ.left_inv hps]
      exact hs₀⟩
    exact ⟨r, hr, fun v hv => hrs (mem_ball_zero_iff.2 hv)⟩
  -- the parametrisation of a disc of `T` at the point
  let σ := OpenPartialHomeomorph.univBall (0 : Plane) r
  have hσ : IsOpenEmbedding σ := σ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hσ0 : σ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hσr : ∀ v, ‖σ v‖ < r := fun v => mem_ball_zero_iff.1
    ((OpenPartialHomeomorph.univBall_target (0 : Plane) hr).le (σ.map_source (by simp [σ])))
  have hes : ∀ v, Φ.symm (L (σ v)) ∈ Φ.source := fun v => Φ.map_target (hrA _ (hσr v)).1
  have hΦe : ∀ v, Φ (Φ.symm (L (σ v))) = L (σ v) := fun v => Φ.right_inv (hrA _ (hσr v)).1
  have hec : Continuous fun v => Φ.symm (L (σ v)) :=
    Φ.continuousOn_symm.comp_continuous (L.continuous.comp hσ.continuous) fun v =>
      (hrA _ (hσr v)).1
  let e : C(Plane, T) := ⟨fun v => ⟨Φ.symm (L (σ v)), (hT_iff _ (hes v)).2 (by
    rw [hΦe]
    exact ⟨rfl, rfl⟩)⟩, hec.subtype_mk _⟩
  have he : IsOpenEmbedding e := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap e.continuous (fun a b h => ?_)
      fun U hU => ?_
    · have h1 := congrArg (fun x : T => P (Φ x)) h
      simp only [e, ContinuousMap.coe_mk, hΦe, hPL] at h1
      exact hσ.injective h1
    · have hU' : IsOpen ((fun x : T => (x : W)) ⁻¹'
          (Φ.source ∩ Φ ⁻¹' (P ⁻¹' (σ '' U)))) :=
        (Φ.isOpen_inter_preimage ((hσ.isOpenMap U hU).preimage P.continuous)).preimage
          continuous_subtype_val
      convert hU' using 1
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨hes v, v, hv, ?_⟩
        show σ v = P (Φ (Φ.symm (L (σ v))))
        rw [hΦe, hPL]
      · rintro ⟨hxs, v, hv, hvx⟩
        refine ⟨v, hv, Subtype.ext ?_⟩
        show Φ.symm (L (σ v)) = x
        obtain ⟨h2, h3⟩ := (hT_iff x hxs).1 x.2
        have hPx : σ v = P (Φ x) := hvx
        rw [hPx, show L (P (Φ x)) = Φ x from PiLp.ext fun i => by
          fin_cases i <;> [rfl; rfl; exact h2.symm; exact h3.symm], Φ.left_inv hxs]
  have he0 : (e 0 : W) = p := by
    show Φ.symm (L (σ 0)) = p
    rw [hσ0, hL0, ← hp0, Φ.left_inv hps]
  have hmem : ∀ v, (e v : W) ∈ range ν := fun v => image_subset_range _ _ (hrA _ (hσr v)).2
  let c := chart ν hν 0
  -- the normal projection on the disc
  let cv : C(Plane, S × Plane) := (coord ν hν).comp
    ⟨fun v => ⟨e v, hmem v⟩, (continuous_subtype_val.comp e.continuous).subtype_mk _⟩
  have hcv : ∀ v, ν (cv v) = e v := fun v => apply_coord ν hν _
  have hcvA : ∀ v, cv v ∈ A := fun v => by
    obtain ⟨q, hq, hqe⟩ := (hrA _ (hσr v)).2
    have : cv v = q := hν.injective ((hcv v).trans hqe.symm)
    exact this ▸ hq
  let g : C(Plane, Plane) := ⟨fun v => (cv v).2, by fun_prop⟩
  have honly : ∀ v, g v = 0 → v = 0 := fun v h => by
    have h1 : (e v : W) ∈ T ∩ range z := ⟨(e v).2, (cv v).1, by
      rw [← hcv v]
      exact congrArg ν (Prod.ext rfl h.symm)⟩
    rw [hp, mem_singleton_iff, ← he0] at h1
    exact he.injective (Subtype.ext h1)
  have hg0 : g 0 = 0 := congrArg Prod.snd
    (hν.injective ((hcv 0).trans (he0.trans hs₀.symm)) : cv 0 = (s₀, 0))
  have hgm : MapsTo g ({0}ᶜ : Set Plane) {0}ᶜ := fun v hv h => hv (honly v h)
  -- the chart of the disc, and its class
  let incl : C(T, W) := ⟨Subtype.val, continuous_subtype_val⟩
  let cT : ZeroSetChart T Plane :=
    { nhd := incl ⁻¹' c.nhd
      isOpen_nhd := c.isOpen_nhd.preimage incl.continuous
      toMap := ⟨fun y => c.toMap ⟨y.1.1, y.2⟩, by fun_prop⟩
      isClosed_zeroSet := by
        convert c.isClosed_zeroSet.preimage incl.continuous using 1
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨y.1.1, y.2⟩, hy, rfl⟩
        · rintro ⟨y, hy, hyx⟩
          have hx : (x : W) ∈ c.nhd := (show (y : W) = x from hyx) ▸ y.2
          exact ⟨⟨x, hx⟩, show c.toMap ⟨x, hx⟩ = 0 from
            (show y = ⟨x, hx⟩ from Subtype.ext hyx) ▸ hy, rfl⟩ }
  let co := ZeroSetChart.coordChart e he
  have hco : ∀ v (h : e v ∈ range e), co.toMap ⟨e v, h⟩ = v :=
    ZeroSetChart.coordChart_toMap_apply e he
  let q : ZeroSetChart T Plane :=
    { nhd := range e
      isOpen_nhd := he.isOpen_range
      toMap := g.comp co.toMap
      isClosed_zeroSet := by
        have h : (fun y : range e => g (co.toMap y)) ⁻¹' {0} = co.toMap ⁻¹' {0} :=
          Set.ext fun y => ⟨fun h => honly _ h, fun h => (congrArg g h).trans hg0⟩
        show IsClosed (Subtype.val '' ((fun y : range e => g (co.toMap y)) ⁻¹' {0}))
        rw [h]
        exact co.isClosed_zeroSet }
  have hqT : q.localClass ℤ 2 = cT.localClass ℤ 2 := by
    refine cT.localClass_eq_of_subset ℤ q ?_ ?_ ?_ 2
    · rintro _ ⟨v, rfl⟩
      exact hmem v
    · rintro ⟨_, v, rfl⟩
      show g (co.toMap ⟨e v, _⟩) = (coord ν hν ⟨e v, _⟩).2 - 0
      rw [sub_zero]
      exact congrArg g (hco v _)
    · rintro x ⟨⟨y, hy'⟩, hy, rfl⟩
      have h1 : (y : W) ∈ range z := by
        rw [← zeroSet_chart ν hν 0]
        exact (c.mem_zeroSet_iff hy').2 hy
      exact ⟨0, Subtype.ext (he0.trans (mem_singleton_iff.1 (hp.le ⟨y.2, h1⟩)).symm)⟩
  have hpost := co.localClass_postcomp ℤ g hgm q rfl (fun y => rfl) hg0 2
  obtain ⟨γ, hγ, hgen⟩ := hT.exists_class
  have hα : (c.localClass ℤ 2).hom α = (relativeHomology.map ℤ g (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) hgm 2).hom ((co.localClass ℤ 2).hom γ) := by
    rw [← hγ, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      c.localClass_comp_map ℤ cT incl (fun _ h => h) (fun y => rfl)
        (fun x hx => c.zeroSet_subset hx), ← hqT, hpost, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- the homotopy inverse of the projection
  let k : Plane → ℝ := fun x => δ / 2 / (1 + ‖x‖)
  have hkpos : ∀ x, 0 < k x := fun x => by positivity
  have hkball : ∀ x : Plane, k x • x ∈ ball (0 : Plane) δ := fun x => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hkpos x)]
    calc k x * ‖x‖ ≤ k x * (1 + ‖x‖) := by nlinarith [hkpos x, norm_nonneg x]
      _ = δ / 2 := div_mul_cancel₀ _ (by positivity)
      _ < δ := by linarith
  have hbs : ∀ x, ν (s₀, k x • x) ∈ Φ.source := fun x => hNB ⟨hs₀N, hδB (hkball x)⟩
  let b : C(Plane, Plane) := ⟨fun x => P (Φ (ν (s₀, k x • x))), by
    refine P.continuous.comp (Φ.continuousOn.comp_continuous ?_ hbs)
    have : Continuous k := continuous_const.div (by fun_prop) fun x => by positivity
    fun_prop⟩
  have hout : ∀ (s : S) (w : Plane) (hm : ν (s, w) ∈ Φ.source), w ≠ 0 →
      P (Φ (ν (s, w))) ≠ 0 := by
    intro s w hm hw h
    obtain ⟨s', hs'⟩ := (hS_iff _ hm).2 ⟨congrFun h 0, congrFun h 1⟩
    exact hw (congrArg Prod.snd (hν.injective hs')).symm
  have hbm : MapsTo b ({0}ᶜ : Set Plane) {0}ᶜ := fun x hx =>
    hout s₀ _ (hbs x) (smul_ne_zero (hkpos x).ne' hx)
  -- the homotopy from `b ∘ g` to the embedding of the disc
  have hbase : ∀ (q : Plane × unitInterval),
      (q.2 : ℝ) • Φ (z (cv q.1).1) ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) R := by
    intro q
    obtain ⟨⟨⟨-, h⟩, -⟩, -⟩ := hcvA q.1
    exact (convex_ball _ R).smul_mem_of_zero_mem (mem_ball_self hR) h q.2.2
  have hzmem : ∀ q : Plane × unitInterval,
      Φ.symm ((q.2 : ℝ) • Φ (z (cv q.1).1)) ∈ range z := by
    intro q
    have ht := (hRO (hbase q)).1
    refine (hS_iff _ (Φ.map_target ht)).2 ?_
    rw [Φ.right_inv ht]
    have := (hS_iff _ (hcvA q.1).1.1.1).1 ⟨_, rfl⟩
    exact ⟨by simp [this.1], by simp [this.2]⟩
  let γS : Plane × unitInterval → S := fun q => hze.toHomeomorph.symm ⟨_, hzmem q⟩
  have hzγ : ∀ q, z (γS q) = Φ.symm ((q.2 : ℝ) • Φ (z (cv q.1).1)) := fun q =>
    congrArg Subtype.val (hze.toHomeomorph.apply_symm_apply ⟨_, hzmem q⟩)
  have hγc : Continuous γS := by
    refine hze.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    refine Φ.continuousOn_symm.comp_continuous ?_ fun q => (hRO (hbase q)).1
    refine (continuous_subtype_val.comp continuous_snd).smul ?_
    exact (Φ.continuousOn.comp_continuous (hzc.comp ((continuous_fst.comp cv.continuous))) fun v =>
      (hcvA v).1.1.1).comp continuous_fst
  have hγN : ∀ q, γS q ∈ N := fun q => hON.le (show z (γS q) ∈ O by
    rw [hzγ]
    exact (hRO (hbase q)).2)
  let m : Plane × unitInterval → ℝ := fun q => (1 - (q.2 : ℝ)) * k (g q.1) + q.2
  have hm : ∀ q, 0 < m q := fun q => by
    rcases eq_or_lt_of_le q.2.2.1 with h | h
    · simp [m, ← h, hkpos]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 q.2.2.2) (hkpos _).le) h
  have hHs : ∀ q, ν (γS q, m q • g q.1) ∈ Φ.source := fun q => by
    refine hNB ⟨hγN q, hδB ?_⟩
    rw [show m q • g q.1 = (1 - (q.2 : ℝ)) • (k (g q.1) • g q.1) + (q.2 : ℝ) • g q.1 by
      simp only [m]; module]
    exact convex_ball (0 : Plane) δ (hkball _) (hcvA q.1).2 (sub_nonneg.2 q.2.2.2) q.2.2.1
      (sub_add_cancel 1 _)
  let H : C(Plane × unitInterval, Plane) := ⟨fun q => P (Φ (ν (γS q, m q • g q.1))), by
    refine P.continuous.comp (Φ.continuousOn.comp_continuous ?_ hHs)
    have : Continuous k := continuous_const.div (by fun_prop) fun x => by positivity
    have : Continuous m := by fun_prop
    fun_prop⟩
  have hH0 : ∀ v, H (v, 0) = (b.comp g) v := fun v => by
    have h1 : γS (v, 0) = s₀ := hzi (by
      rw [hzγ, show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_smul, ← hp0, Φ.left_inv hps]
      exact hs₀.symm)
    show P (Φ (ν (γS (v, 0), m (v, 0) • g v))) = P (Φ (ν (s₀, k (g v) • g v)))
    rw [h1]
    simp [m]
  have hH1 : ∀ v, H (v, 1) = σ v := fun v => by
    have h1 : γS (v, 1) = (cv v).1 := hzi (by
      rw [hzγ, show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul,
        Φ.left_inv (hcvA v).1.1.1])
    show P (Φ (ν (γS (v, 1), m (v, 1) • g v))) = σ v
    rw [h1, show m (v, 1) = 1 by simp [m], one_smul,
      show ν ((cv v).1, g v) = (e v : W) from hcv v]
    show P (Φ (Φ.symm (L (σ v)))) = σ v
    rw [hΦe, hPL]
  have hσm : MapsTo (⟨σ, hσ.continuous⟩ : C(Plane, Plane)) ({0}ᶜ : Set Plane) {0}ᶜ :=
    fun v hv h => hv (hσ.injective (h.trans hσ0.symm))
  have hhom := relativeHomology.map_eq_of_homotopy ℤ (f := b.comp g)
    (fun v hv => hbm (hgm hv)) hσm H hH0 hH1
    (fun v hv t => hout _ _ (hHs (v, t)) (smul_ne_zero (hm _).ne' (hgm hv))) 2
  have hiso : IsIso (relativeHomology.map ℤ (⟨σ, hσ.continuous⟩ : C(Plane, Plane))
      (subset_univ ({0}ᶜ : Set Plane)) (subset_univ ({0}ᶜ : Set Plane)) (mapsTo_univ _ _) hσm 2) :=
    relativeHomology.isIso_map_of_isOpenEmbedding ℤ _ hσ isClosed_singleton
      (singleton_subset_iff.2 ⟨0, hσ0⟩)
      (by
        ext v
        simp only [mem_compl_iff, mem_singleton_iff, mem_preimage, ContinuousMap.coe_mk]
        exact not_congr ⟨fun h => h ▸ hσ0, fun h => hσ.injective (h.trans hσ0.symm)⟩) hσm 2
  rw [← hhom, relativeHomology.map_comp ℤ g b (subset_univ _) (subset_univ _) (subset_univ _)
    (mapsTo_univ _ _) hgm (mapsTo_univ _ _) hbm] at hiso
  have hbij : Function.Bijective (relativeHomology.map ℤ g (subset_univ ({0}ᶜ : Set Plane))
      (subset_univ ({0}ᶜ : Set Plane)) (mapsTo_univ _ _) hgm 2).hom := by
    refine bijective_of_comp_bijective _ (relativeHomology.map ℤ b (subset_univ ({0}ᶜ : Set Plane))
      (subset_univ ({0}ᶜ : Set Plane)) (mapsTo_univ _ _) hbm 2).hom ?_
    exact ConcreteCategory.bijective_of_isIso
      (relativeHomology.map ℤ g (subset_univ ({0}ᶜ : Set Plane)) (subset_univ ({0}ᶜ : Set Plane))
        (mapsTo_univ _ _) hgm 2 ≫ relativeHomology.map ℤ b (subset_univ ({0}ᶜ : Set Plane))
        (subset_univ ({0}ᶜ : Set Plane)) (mapsTo_univ _ _) hbm 2)
  -- conclusion
  have hspan := ZeroSetChart.span_localClass_coordChart e he 2 γ (hgen (e 0))
  have h2 := congrArg (Submodule.map ((planeDegree.toLinearMap).comp
    (relativeHomology.map ℤ g (subset_univ ({0}ᶜ : Set Plane)) (subset_univ ({0}ᶜ : Set Plane))
      (mapsTo_univ _ _) hgm 2).hom)) hspan
  have hsurj : Function.Surjective ((planeDegree.toLinearMap).comp (relativeHomology.map ℤ g
      (subset_univ ({0}ᶜ : Set Plane)) (subset_univ ({0}ᶜ : Set Plane)) (mapsTo_univ _ _) hgm 2).hom) :=
    fun a => by
      obtain ⟨y, hy⟩ := planeDegree.surjective a
      obtain ⟨x, hx⟩ := hbij.2 y
      exact ⟨x, (congrArg planeDegree hx).trans hy⟩
  rw [Submodule.map_span, image_singleton, Submodule.map_top,
    LinearMap.range_eq_top.2 hsurj] at h2
  have h3 := (Submodule.span_singleton_eq_top_iff ℤ _).1 h2
  obtain ⟨a, ha⟩ := h3 1
  show IsUnit (planeDegree ((c.localClass ℤ 2).hom α))
  rw [hα]
  exact IsUnit.of_mul_eq_one a (by rw [mul_comm]; exact ha)

end TopManifold.Framing
