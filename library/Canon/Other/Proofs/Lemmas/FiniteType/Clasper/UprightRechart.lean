import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Rechart

/-!
# A disk-leaf made upright by a change of chart

If the chart of a disk-leaf is a product map near its box, and the rest of the clasper lies over
other points of the plane than the part of the box before the joint, a small squeeze of the space
of the chart outside the box makes the clasper upright at the leaf, with its free room as near as
wished to that part of the box.

## Main results

* `Canon.GraphClasper.exists_rechart_isUpright`
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)
open PlaneMotion (shadow)
open ClaspModel (clamp clamp_props contDiff_clamp exists_hasDerivAt_clamp)

/-- The squeeze of the box moves nothing left of the plane `x = 3` across it. -/
theorem Clasper.boxSqueeze_apply_zero_le {η : ℝ} (hη : 0 < η) {p : V} (hp : p 0 ≤ 3) :
    boxSqueeze η p 0 ≤ 3 := by
  have hb : (9 / 2 : ℝ) < 9 / 2 + η := by linarith
  have hmono : StrictMono (clamp (9 / 2) (9 / 2 + η)) := strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_clamp (by norm_num) hb x
    rwa [hd'.deriv]
  have h := hmono.monotone (show p 0 - 3 / 2 ≤ 3 / 2 by linarith)
  rw [(clamp_props (by norm_num) hb (3 / 2)).1 (by norm_num [abs_of_pos])] at h
  simp [boxSqueeze]
  linarith

namespace GraphClasper

/-- A disk-leaf whose chart is a product map near its box, with nothing else of the clasper over
the box before the joint, becomes upright after a change of its chart that fixes the box. The new
free column lies in any given neighbourhood of that rectangle, and the plan of the new work box
in that of the old box slightly enlarged. -/
theorem exists_rechart_isUpright (G : GraphClasper (standardOrientation 3))
    {v : Fin G.numConstituents} (hv : G.kind v = .diskLeaf) {f : Fin 3 → ℝ → ℝ} {W : Set V}
    (hW : IsOpen W) (hWs : slab ⊆ W) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hd : ∀ p ∈ slab, ∀ i, 0 < deriv (f i) (p i))
    (heq : EqOn (G.constituentChart v) (productMap f) W) {C : Set ℂ} (hC : IsCompact C)
    (hreg : G.region ⊆ interior (PlaneMotion.slab C))
    (hcol : ∀ x ∈ G.region, shadow x ∈ planRect f (-3) 3 (-2) 2 →
      x ∈ G.constituentChart v '' slab)
    {U : Set ℂ} (hU : IsOpen U) (hUsub : planRect f (-3) 3 (-2) 2 ⊆ U) :
    ∃ (φ : V → V) (hφ : IsPositiveEmbeddingOn (standardOrientation 3) univ φ)
      (hfix : EqOn φ id slab) (f' : Fin 3 → ℝ → ℝ),
      IsUpright (G.rechart hv hφ hfix) v f' C ∧ (∀ p ∈ slab, ∀ i, f' i (p i) = f i (p i)) ∧
      leafAxis f' = leafAxis f ∧ leafSide f' ⊆ freeColumn f' ∧ freeColumn f' ⊆ U ∧
      planRect f' (-5) 7 (-4) 4 ⊆ planRect f (-4) 7 (-5 / 2) (5 / 2) := by
  set c := G.constituentChart v
  have hg : IsPositiveEmbeddingOn (standardOrientation 3) univ c := by
    simpa [hv, Constituent.domain] using G.constituentChart_isPositiveEmbeddingOn v
  have hcc : Continuous c := continuousOn_univ.1 hg.2.1.continuousOn
  have hsc : Continuous shadow :=
    Complex.equivRealProdCLM.symm.continuous.comp (f := fun y : V => (y 0, y 1)) (by fun_prop)
  have hshadow : Continuous (shadow ∘ c) := hsc.comp hcc
  -- the rest of the clasper is over other points
  let R : Set V := (⋃ w : {w // w ≠ v}, G.constituentChart w '' (G.kind w).region) ∪
    ⋃ e, G.edgeChart e '' edgeRegion
  have hcpt : ∀ k : Constituent, IsCompact k.region := fun k => by
    by_cases hk : k = .leaf
    · subst hk
      exact isCompact_slab.inter_right (isClosed_le continuous_const (by fun_prop))
    · exact (k.region_props hk).1
  have hR : IsCompact R :=
    (isCompact_iUnion fun w : {w // w ≠ v} => (hcpt (G.kind w)).image_of_continuousOn
      ((G.constituentChart_isPositiveEmbeddingOn w.1).2.1.continuousOn.mono
        (G.kind w.1).region_subset_domain)).union
      (isCompact_iUnion fun e => edgeRegion_props.1.image (continuousOn_univ.1
        (G.edgeChart_isPositiveEmbeddingOn e).2.1.continuousOn))
  have hsplit : ∀ x ∈ G.region, x ∈ c '' slab ∨ x ∈ R := by
    rintro x (hx | hx)
    · obtain ⟨w, hw⟩ := mem_iUnion.1 hx
      by_cases hwv : w = v
      · subst hwv
        rw [hv] at hw
        exact .inl hw
      · exact .inr (.inl (mem_iUnion.2 ⟨⟨w, hwv⟩, hw⟩))
    · exact .inr (.inr hx)
  have hmono : StrictMonoOn (f 0) (Icc (-3) 6) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf 0).continuous.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    have := hd !₂[x, 0, 0] ⟨by simp; constructor <;> linarith [hx.1, hx.2], by simp, by simp⟩ 0
    simpa using this
  have hdisj : Disjoint (shadow '' R) (planRect f (-3) 3 (-2) 2) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hr
    have hxr : x ∈ G.region := by
      rcases hx with hx | hx
      · obtain ⟨w, hw⟩ := mem_iUnion.1 hx
        exact .inl (mem_iUnion.2 ⟨w.1, hw⟩)
      · exact .inr hx
    obtain ⟨p, hp, rfl⟩ := hcol x hxr hr
    rcases hx with hx | hx
    · obtain ⟨⟨w, hwv⟩, hw⟩ := mem_iUnion.1 hx
      exact disjoint_left.1 (G.constituents_disjoint hwv) hw
        ⟨p, by rw [hv]; exact hp, rfl⟩
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    obtain ⟨j, -, _, ⟨q, hq, rfl⟩, heq'⟩ := by
      simpa only [mem_iUnion] using G.inter_subset v e ⟨⟨p, by rw [hv]; exact hp, rfl⟩, he⟩
    rw [ClasperModels.turn_eq_self (by rw [hv]; decide)] at heq'
    obtain rfl : q = p := injOn_univ.1 hg.injOn heq'
    obtain ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, -⟩, hab⟩ := hr
    have e0 : f 0 a = f 0 (q 0) := by
      have := congrArg Complex.re hab
      simpa [shadow, heq (hWs hp), productMap] using this
    have := hmono.injOn ⟨ha, by linarith⟩ hp.1 e0
    linarith [hq.1.1]
  -- a small enlargement of the box keeps off it
  let N : Set ℂ := U ∩ (shadow '' R)ᶜ
  have hN : IsOpen N :=
    hU.inter (hR.image hsc).isClosed.isOpen_compl
  have hNsub : planRect f (-3) 3 (-2) 2 ⊆ N := fun z hz =>
    ⟨hUsub hz, disjoint_right.1 hdisj hz⟩
  let Ψ : ℝ → V → V := fun η p =>
    !₂[3 + (p 0 - 3) * (1 + η / 6), p 1 * (1 + η / 2), p 2 * (1 + η / 2)]
  have hΨ0 : ∀ p, Ψ 0 p = p := fun p => by ext i; fin_cases i <;> simp [Ψ]
  have hcont : Continuous (uncurry Ψ) := by
    simp only [Ψ, uncurry_def]
    fun_prop
  let Q : Set V := slab ∩ {p | p 0 ≤ 3}
  have hQ : IsCompact Q :=
    isCompact_slab.inter_right (isClosed_le (by fun_prop) continuous_const)
  obtain ⟨η₁, hη₁, hin⟩ := Metric.eventually_nhds_iff.1 <|
    hQ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun η p => shadow (c (Ψ η p)) ∈ N) fun p hp =>
        (hshadow.comp hcont).continuousAt.eventually_mem (hN.mem_nhds (by
          show shadow (c (Ψ 0 p)) ∈ N
          rw [hΨ0, heq (hWs hp.1)]
          refine hNsub ⟨(p 0, p 1), ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2.1⟩, ?_⟩
          simp [shadow, productMap]))
  obtain ⟨η₀, hη₀, hsq⟩ := exists_boxSqueeze_productMap hf hW hWs heq hd
  set η := min 1 (min η₀ η₁) / 2 with hη
  have hpos : 0 < η := half_pos (lt_min one_pos (lt_min hη₀ hη₁))
  have hη₁le : η ≤ 1 / 2 := by linarith [min_le_left (1 : ℝ) (min η₀ η₁)]
  have hη₀' : η < η₀ := by linarith [min_le_right (1 : ℝ) (min η₀ η₁), min_le_left η₀ η₁]
  have hη₁' : η < η₁ := by linarith [min_le_right (1 : ℝ) (min η₀ η₁), min_le_right η₀ η₁]
  obtain ⟨f', hf', hm', -, hprod, hbox, hval⟩ := hsq η ⟨hpos, hη₀'⟩
  obtain ⟨hemb, hprops, -⟩ := boxSqueeze_props hpos
  have hcolumn : freeColumn f' ⊆ N := by
    rintro _ ⟨⟨a, b⟩, ⟨⟨-, ha⟩, -⟩, rfl⟩
    obtain ⟨⟨q0, -⟩, q1, q2⟩ := (hprops !₂[a, b, 0]).2
    have q0' := Clasper.boxSqueeze_apply_zero_le hpos (p := !₂[a, b, 0]) (by simpa using ha)
    have e : (⟨f' 0 a, f' 1 b⟩ : ℂ) = shadow (c (boxSqueeze η !₂[a, b, 0])) := by
      rw [show c (boxSqueeze η !₂[a, b, 0]) = productMap f' !₂[a, b, 0] from congrFun hprod _]
      simp [shadow, productMap]
    show (⟨f' 0 a, f' 1 b⟩ : ℂ) ∈ N
    rw [e]
    set q := boxSqueeze η !₂[a, b, 0]
    have hA : (0 : ℝ) < 1 + η / 6 := by linarith
    have hB : (0 : ℝ) < 1 + η / 2 := by linarith
    let r : V := !₂[3 + (q 0 - 3) / (1 + η / 6), q 1 / (1 + η / 2), q 2 / (1 + η / 2)]
    have hr0 : (q 0 - 3) / (1 + η / 6) ∈ Icc (-6 : ℝ) 0 :=
      ⟨by rw [le_div_iff₀ hA]; linarith, by rw [div_le_iff₀ hA]; linarith⟩
    have h12 : ∀ {x : ℝ}, x ∈ Icc (-2 - η) (2 + η) → x / (1 + η / 2) ∈ Icc (-2 : ℝ) 2 :=
      fun ⟨hx, hx'⟩ => ⟨by rw [le_div_iff₀ hB]; linarith, by rw [div_le_iff₀ hB]; linarith⟩
    have hr : r ∈ Q := by
      obtain ⟨u, u'⟩ := hr0
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · simp [r]; linarith
      · simp [r]; linarith
      · simpa [r] using h12 q1
      · simpa [r] using h12 q2
      · simp [r]; linarith
    have he : Ψ η r = q := by
      ext i
      fin_cases i <;> simp [Ψ, r, div_mul_cancel₀ _ hA.ne', div_mul_cancel₀ _ hB.ne']
    exact he ▸ hin (by simpa [abs_of_pos hpos] using hη₁') r hr
  have hfix : EqOn (boxSqueeze η) id slab := fun p hp => (hprops p).1 hp
  refine ⟨boxSqueeze η, hemb isOpen_univ, hfix, f', ?_, hbox, ?_, ?_,
    hcolumn.trans inter_subset_left, ?_⟩
  · refine ⟨hv, hf', hm', fun p _ => ?_, hC, ?_, fun x hx hxc => ?_⟩
    · rw [G.rechart_constituentChart_self hv]
      exact congrFun hprod p
    · rwa [G.rechart_region hv]
    · rw [G.rechart_region hv] at hx
      rw [G.rechart_constituentChart_self hv, image_comp, hfix.image_eq, image_id]
      exact (hsplit x hx).resolve_right fun hR' => (hcolumn hxc).2 ⟨x, hR', rfl⟩
  · refine image_congr fun a ha => ?_
    have h := hbox !₂[a, 0, 0] ⟨⟨by simp; linarith [ha.1], by simp; linarith [ha.2]⟩, by simp,
      by simp⟩
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    rw [h0, h1]
  · rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
    exact ⟨(0, b), ⟨by norm_num, by linarith, by linarith⟩, rfl⟩
  · rintro _ ⟨⟨a, b⟩, -, rfl⟩
    obtain ⟨⟨q0, q0'⟩, ⟨q1, q1'⟩, -⟩ := (hprops !₂[a, b, 0]).2
    refine ⟨(boxSqueeze η !₂[a, b, 0] 0, boxSqueeze η !₂[a, b, 0] 1),
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
    exact (Complex.ext (by simpa using hval !₂[a, b, 0] 0) (by simpa using hval !₂[a, b, 0] 1) :
      (⟨f' 0 a, f' 1 b⟩ : ℂ) = _).symm

end GraphClasper

end Canon
