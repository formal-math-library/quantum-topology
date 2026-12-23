/-
Ribbon diagrams over a surface with a common figure and the same coupons are isotopic.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.SameCores
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.PictureIsotopy

/-!
# Bands of ribbon diagrams over a surface with a common figure

When one figure belongs to the pictures of two ribbon diagrams given by band vectors and the
pictures have the same coupons, the diagrams are isotopic: turn the band vectors of the first
diagram about the ribbons into those of the second one.

## Main results

* `Links5.SurfaceSkein.isIsotopic_of_coupons_eq`: the isotopy.
-/

open CategoryTheory MonoidalCategory Set Function TopologicalSpace
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram EmbeddedRibbonGraph)
open Canon.Skein (RibbonPoint)
open RibbonGraphB (SurfaceFigure det3)
open RibbonSkein.OtherBridge (unitSquare_eq)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {X Y : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} {T T' : SkeinDiagram X Y} {F : SurfaceFigure M V}

/-- Near the two faces, diagrams with the same ends have the same bands. -/
theorem exists_bandVector_eq (T T' : SkeinDiagram X Y) : ∃ η > 0, ∀ (e : T.graph.Strand)
    (e' : T'.graph.Strand), ∀ t ∈ T.graph.domain e, ∀ t' ∈ T'.graph.domain e',
      T'.graph.curve e' t' = T.graph.curve e t → (T.graph.curve e t).2 ∉ Ioo η (1 - η) →
        bandVector T' e' t' = bandVector T e t := by
  obtain ⟨η, hη⟩ := T.collar
  obtain ⟨η', hη'⟩ := T'.collar
  have h : T.IsCollarWidth (min η η') := SkeinDiagram.IsCollarWidth.mono (T := T) hη
    (lt_min hη.1 hη'.1) (min_le_left _ _)
  have h' : T'.IsCollarWidth (min η η') := SkeinDiagram.IsCollarWidth.mono (T := T') hη'
    (lt_min hη.1 hη'.1) (min_le_right _ _)
  refine ⟨min η η', h.1, fun e e' t ht t' ht' hc hh => ?_⟩
  have h₁ := SkeinDiagram.IsCollarWidth.exists_isOverPoint (T := T) h e ht hh
  have h₂ := SkeinDiagram.IsCollarWidth.exists_isOverPoint (T := T') h' e' ht' (hc ▸ hh)
  have key : ∀ (Z : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M) {j j'}, T.IsOverPoint Z j e t →
      T'.IsOverPoint Z j' e' t' → bandVector T' e' t' = bandVector T e t := fun Z j j' hj hj' => by
    obtain rfl := Z.injective_proj (hj'.1.symm.trans ((congrArg Prod.fst hc).trans hj.1))
    exact hj'.2.1.trans hj.2.1.symm
  have hlt : min η η' < 1 / 2 := h.2.1
  rw [hc] at h₂
  rcases h₁ with ⟨hm, j, hj⟩ | ⟨hm, j, hj⟩ <;> rcases h₂ with ⟨hm', j', hj'⟩ | ⟨hm', j', hj'⟩
  · exact key X hj hj'
  · linarith [hm.2, hm'.1]
  · linarith [hm.1, hm'.2]
  · exact key Y hj hj'

/-- At an end on a coupon, diagrams with the same coupons have parallel bands. -/
theorem exists_bandVector_eq_smul (hc : T.picture.coupons = T'.picture.coupons)
    {i : Fin T.graph.numEdges} {b : Fin 2} {x : Σ c, (T.graph.label c).Port}
    (hx : T.graph.endpoint (i, b) = Sum.inl x) {e' : T'.graph.Strand} {t' : ℝ}
    (ht' : t' ∈ T'.graph.domain e')
    (h : T'.graph.curve e' t' = T.graph.curve (.inr i) ((b : ℕ) : ℝ)) :
    ∃ κ : ℝ, bandVector T' e' t' = κ • bandVector T (.inr i) ((b : ℕ) : ℝ) := by
  obtain ⟨c, q⟩ := x
  obtain ⟨-, -, hat, a, k, -, hak, -, hb⟩ := T.graph.attached i b c q hx
  have hm : ((fun p : Icc (0 : ℝ × ℝ) 1 => T.graph.coupon c p), T.graph.label c) ∈
      T.picture.coupons := ⟨c, rfl⟩
  rw [hc] at hm
  obtain ⟨c', hc'⟩ := hm
  have hcc : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T'.graph.coupon c' p = T.graph.coupon c p :=
    fun p hp => congrFun (congrArg Prod.fst hc') ⟨p, hp⟩
  have hq := (T.graph.label c).portPoint_mem q
  obtain ⟨i', b', q', rfl, rfl, hx', hq'⟩ := T'.graph.exists_port_of_curve_eq_coupon ht' hq
    (h.trans (hat.trans (hcc _ hq).symm))
  obtain ⟨-, -, -, -, k', -, -, -, hb'⟩ := T'.graph.attached i' b' c' q' hx'
  have hd := differential_coupon_eq (T := T) (T' := T') (c := c) (c' := c') contDiff_id
    (fun p hp => hcc p (unitSquare_eq ▸ hp)) (unitSquare_eq ▸ hq) (1, 0)
  rw [fderiv_id] at hd
  have key : ∀ w : (ℝ × ℝ) × ℝ, k' • w = (k' / k) • k • w := fun w => by
    rw [smul_smul, div_mul_cancel₀ _ (right_ne_zero_of_mul hak.ne)]
  refine ⟨k' / k, hb'.trans ?_⟩
  rw [← hq']
  exact (congrArg (k' • ·) hd).trans ((key _).trans (congrArg ((k' / k) • ·) hb).symm)

variable (h : IsFigureOf T.picture F) (h' : IsFigureOf T'.picture F)
include h h'

/-- **Ribbon diagrams with a common figure and the same coupons are isotopic.** -/
theorem isIsotopic_of_coupons_eq [T2Space M] (hc : T.picture.coupons = T'.picture.coupons) :
    T.IsIsotopic T' := by
  obtain ⟨eL, eE, φ, ψ, hcL, hcE, hφ, hψ, hψm, hφc, hψc⟩ :=
    EmbeddedRibbonGraph.exists_strandParameters (coresLie_of_isFigureOf h h')
      (coresLie_of_isFigureOf h' h) (loop_ne_edge_start h h') (loop_ne_edge_start h' h)
  let σ : T.graph.Strand → T'.graph.Strand := Sum.map eL eE
  let τ : T.graph.Strand → ℝ → ℝ := Sum.elim φ ψ
  have hτ : ∀ e, ContDiffOn ℝ ∞ (τ e) (T.graph.domain e) := by
    rintro (i | i)
    exacts [(hφ i).1.contDiffOn, (hψ i).1]
  have hτm : ∀ e, MapsTo (τ e) (T.graph.domain e) (T'.graph.domain (σ e)) := by
    rintro (i | i)
    exacts [mapsTo_univ _ _, hψm i]
  have hτc : ∀ e, ∀ t ∈ T.graph.domain e, T'.graph.curve (σ e) (τ e t) = T.graph.curve e t := by
    rintro (i | i) t ht
    exacts [hφc i t, hψc i t ht]
  have hcol : ∀ e, T'.graph.strandColour (σ e) = T.graph.strandColour e := by
    rintro (i | i)
    exacts [hcL i, hcE i]
  have hn : ∀ e, ∀ t ∈ T.graph.domain e, ∃ n,
      0 < det3 (triple (T.graph.velocity e t)) (triple (bandVector T e t)) n ∧
      0 < det3 (triple (T.graph.velocity e t)) (triple (bandVector T' (σ e) (τ e t))) n := by
    intro e t ht
    obtain ⟨e', t', ht', hc', -, -, n, hn, hn'⟩ := exists_common_normal h h' e ht
    have hb := T'.graph.band_eq_of_curve_eq ht' (hτm e ht) (hc'.trans (hτc e t ht).symm)
    refine ⟨n, hn, ?_⟩
    rwa [bandVector, ← hb]
  have hpos : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - l) * x + l * y :=
    fun l hl x y hx hy => convex_Ioi (0 : ℝ) hx hy (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel 1 l)
  have hw : ∀ l ∈ Icc (0 : ℝ) 1, IsFraming T fun e t =>
      (1 - l) • bandVector T e t + l • bandVector T' (σ e) (τ e t) := fun l hl => by
    refine ⟨fun e t ht => ?_, fun i t => ?_, fun e t ht => ?_, fun i b x hx => ?_, ?_⟩
    · refine Canon.contMDiffWithinAt_smul_add_smul (T.graph.contMDiffOn_band e t ht) ?_
        contMDiffWithinAt_const contMDiffWithinAt_const
      have hb : ∀ s ∈ T.graph.domain e, (⟨T.graph.curve e s, bandVector T' (σ e) (τ e s)⟩ :
          TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)) = T'.graph.band (σ e) (τ e s) :=
        fun s hs => Bundle.TotalSpace.ext (hτc e s hs).symm HEq.rfl
      exact ((T'.graph.contMDiffOn_band (σ e)).comp (hτ e).contMDiffOn (hτm e) t ht).congr hb
        (hb t ht)
    · have h₁ : bandVector T (.inl i) (t + 1) = bandVector T (.inl i) t :=
        congrArg (fun d => (d.2 : (ℝ × ℝ) × ℝ)) (T.graph.isFramedLinkBand.periodic i t)
      have h₂ : bandVector T' (.inl (eL i)) (φ i t + 1) = bandVector T' (.inl (eL i)) (φ i t) :=
        congrArg (fun d => (d.2 : (ℝ × ℝ) × ℝ))
          (T'.graph.isFramedLinkBand.periodic (eL i) (φ i t))
      rw [← (hφ i).2.1 t] at h₂
      exact congrArg₂ (fun v w => (1 - l) • v + l • w) h₁ h₂
    · obtain ⟨n, hn, hn'⟩ := hn e t ht
      have hdet : det3 (triple (T.graph.velocity e t)) n (triple ((1 - l) • bandVector T e t +
          l • bandVector T' (σ e) (τ e t))) ≠ 0 := by
        refine ne_of_lt (neg_pos.1 ((hpos l hl _ _ hn hn').trans_eq ?_))
        rw [map_add, map_smul, map_smul]
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      refine LinearIndependent.pair_iff.2 fun x y hxy => LinearIndependent.pair_iff.1
        (RibbonSkein.OtherBridge.linearIndependent_of_det3_ne_zero hdet) x y ?_
      rw [← map_smul, ← map_smul, ← map_add, hxy, map_zero]
    · have hb := Canon.arcEnd_mem_Icc b
      obtain ⟨κ, hκ⟩ := exists_bandVector_eq_smul hc hx (hτm (.inr i) hb) (hτc (.inr i) _ hb)
      obtain ⟨n, h₁, h₂⟩ := hn (.inr i) _ hb
      rw [hκ, map_smul] at h₂
      have hκ₀ : 0 < κ := (pos_iff_pos_of_mul_pos (h₂.trans_eq (by
        simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring))).2 h₁
      refine ⟨(1 - l) * 1 + l * κ, hpos l hl _ _ one_pos hκ₀, ?_⟩
      rw [hκ, smul_smul, ← add_smul, mul_one]
    · obtain ⟨η, hη, hb⟩ := exists_bandVector_eq T T'
      refine ⟨η, hη, fun e t ht hh => ?_⟩
      rw [hb e (σ e) t ht _ (hτm e ht) (hτc e t ht) hh, ← add_smul, sub_add_cancel, one_smul]
  have hw₁ : IsFraming T fun e t => bandVector T' (σ e) (τ e t) := by
    simpa using hw 1 (right_mem_Icc.2 zero_le_one)
  refine .trans _ _ _ (hw₁.isIsotopic_diagram hw) (SkeinDiagram.isIsotopic_of_picture_eq ?_)
  have key : ∀ e, ∀ t ∈ T.graph.domain e, ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ,
      ((⟨T.graph.curve e t, bandVector T' (σ e) (τ e t)⟩,
        ⟨T.graph.curve e t, r • T.graph.velocity e t⟩, T.graph.strandColour e) :
          RibbonPoint V (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)) =
      (T'.graph.band (σ e) (τ e t), ⟨T'.graph.curve (σ e) (τ e t),
        (r * s) • T'.graph.velocity (σ e) (τ e t)⟩, T'.graph.strandColour (σ e)) := by
    intro e t ht
    obtain ⟨s, hs, hv⟩ := EmbeddedRibbonGraph.exists_velocity_eq_smul
      (coresLie_of_isFigureOf h h') ht (hτm e ht) (hτc e t ht)
    refine ⟨s, hs, fun r => Prod.ext (Bundle.TotalSpace.ext (hτc e t ht).symm HEq.rfl)
      (Prod.ext (Bundle.TotalSpace.ext (hτc e t ht).symm (heq_of_eq ?_)) (hcol e).symm)⟩
    exact (congrArg (r • ·) hv).trans (smul_smul _ _ _)
  refine hw₁.ofGraph_graph.trans (Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) hc)
  · rintro ⟨e, t, ht, r, hr, rfl⟩
    obtain ⟨s, hs, hk⟩ := key e t ht
    exact ⟨σ e, τ e t, hτm e ht, r * s, mul_pos hr hs, hk r⟩
  · rintro ⟨e', t', ht', r, hr, rfl⟩
    obtain ⟨e, t, ht, hct, -⟩ := coresLie_of_isFigureOf h' h e' t' ht'
    obtain ⟨s, hs, hk⟩ := key e t ht
    have hc₁ := (hτc e t ht).trans hct
    obtain ⟨he, -, -, -, hb⟩ := T'.graph.exists_shift_of_curve_eq (hτm e ht) ht' hc₁
    have hv := T'.graph.velocity_eq_of_curve_eq (hτm e ht) ht' hc₁
    refine ⟨e, t, ht, r / s, div_pos hr hs, Eq.trans ?_ (hk _).symm⟩
    rw [div_mul_cancel₀ _ hs.ne', hv, hb, hc₁, he]

end Links5.SurfaceSkein

end
