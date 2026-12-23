import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Criterion

/-!
# Gluing tangles into a side of a slab

An isotopy of the open slab off the fixed lines onto a part of itself gives a place where a tangle
is glued into another: the arcs of the glued tangle run through that part during an interval of
time, and the rest does not depend on the glued tangle. Through a slab map the gluing is to be
composition on one side.

## Main definitions

* `Canon.SlabTangle.IsStraight`: the straight tangle;
* `Canon.SlabSide`: an isotopy of the open slab off the lines and an interval of time;
* `Canon.SlabSide.IsGlue`: gluing into a side;
* `Canon.SlabMap.Realises`: through a slab map a side realises a relation of string links.

## Main results

* `Canon.SlabSide.IsGlue.isIsotopic`: gluing respects isotopy.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The tangle is the straight one on `[0, 1]`. -/
def SlabTangle.IsStraight {n h : ℕ} (γ : SlabTangle n h) : Prop :=
  ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun i t = !₂[(i : ℝ) + 1, 0, t]

/-- An isotopy of the open slab off the fixed lines onto a part of itself, and the interval of
time in which glued tangles run there. -/
structure SlabSide (n h : ℕ) where
  /-- The isotopy. -/
  toFun : ℝ → V → V
  /-- The start of the interval. -/
  lo : ℝ
  /-- The end of the interval. -/
  hi : ℝ
  zero_le_lo : 0 ≤ lo
  lo_lt_hi : lo < hi
  hi_le_one : hi ≤ 1
  smooth : ContDiffOn ℝ ∞ (fun q : ℝ × V => toFun q.1 q.2) (univ ×ˢ slabDomain n h)
  mapsTo : ∀ u, MapsTo (toFun u) (slabDomain n h) (slabDomain n h)
  injOn : ∀ u, InjOn (toFun u) (slabDomain n h)
  differential : ∀ u, ∀ p ∈ slabDomain n h, Function.Injective (fderiv ℝ (toFun u) p)
  zero : EqOn (toFun 0) id (slabDomain n h)

namespace SlabSide

variable {n h : ℕ} (s : SlabSide n h)

/-- The part of the slab of the side. -/
def region : Set V := s.toFun 1 '' slabDomain n h

/-- The time in the glued tangle at the time `t`. -/
def time (t : ℝ) : ℝ := (t - s.lo) / (s.hi - s.lo)

/-- `G δ` runs as `δ` in the region during the interval and does not depend on `δ` at the other
times, when it is outside the region. -/
def IsGlue (G : SlabTangle n h → SlabTangle n h) : Prop :=
  (∀ δ i, ∀ t ∈ Ioo s.lo s.hi, (G δ).toFun i t = s.toFun 1 (δ.toFun i (s.time t))) ∧
  ∀ δ δ' i, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo s.lo s.hi →
    (G δ).toFun i t = (G δ').toFun i t ∧ (G δ).toFun i t ∉ s.region

/-- The time in the glued tangle lies inside the unit interval during the interval. -/
theorem time_mem {t : ℝ} (ht : t ∈ Ioo s.lo s.hi) : s.time t ∈ Ioo (0 : ℝ) 1 := by
  have h := sub_pos.2 s.lo_lt_hi
  exact ⟨div_pos (by linarith [ht.1]) h, (div_lt_one h).2 (by linarith [ht.2])⟩

/-- Gluing carries joined tangles to joined tangles. -/
theorem IsGlue.joined {G : SlabTangle n h → SlabTangle n h} (hG : s.IsGlue G)
    {γ γ' : SlabTangle n h} (hj : γ.Joined γ') : (G γ).Joined (G γ') := by
  obtain ⟨Ψ, hΨ, ⟨δ, hδ, hv⟩, he⟩ := hj
  obtain ⟨δ₀, hδ₀, hv₀⟩ := (G (Ψ 0)).vertical
  have hlt := sub_pos.2 s.lo_lt_hi
  have htime : Continuous s.time := (continuous_id.sub continuous_const).div_const _
  -- at times near the interval's ends the family stands still
  have hstill : ∀ u i t, t ∈ Icc (0 : ℝ) 1 →
      (t ∉ Ioo s.lo s.hi ∨ s.time t < δ ∨ 1 - δ < s.time t) →
      (G (Ψ u)).toFun i t = (G (Ψ 0)).toFun i t := fun u i t ht hcase => by
    by_cases hm : t ∈ Ioo s.lo s.hi
    · rw [hG.1 _ i t hm, hG.1 _ i t hm, hv u i _ (hcase.resolve_left (not_not.2 hm)),
        hv 0 i _ (hcase.resolve_left (not_not.2 hm))]
    · exact (hG.2 _ _ i t ht hm).1
  obtain ⟨η, hη, hends⟩ : ∃ η > (0 : ℝ), η ≤ δ₀ ∧ ∀ u i t, t < η ∨ 1 - η < t →
      (G (Ψ u)).toFun i t = !₂[(i : ℝ) + 1, 0, t] := by
    refine ⟨min δ₀ (δ * (s.hi - s.lo)), lt_min hδ₀ (mul_pos hδ hlt), min_le_left _ _,
      fun u i t ht => ?_⟩
    by_cases h01 : t ∈ Icc (0 : ℝ) 1
    · rw [hstill u i t h01 ?_, hv₀ i t (ht.imp (fun h => h.trans_le (min_le_left _ _))
        fun h => by linarith [min_le_left δ₀ (δ * (s.hi - s.lo))])]
      by_cases hm : t ∈ Ioo s.lo s.hi
      · right
        have hr := min_le_right δ₀ (δ * (s.hi - s.lo))
        rcases ht with ht | ht
        · left
          rw [SlabSide.time, div_lt_iff₀ hlt]
          linarith [s.zero_le_lo]
        · right
          rw [SlabSide.time, lt_div_iff₀ hlt]
          nlinarith [s.hi_le_one]
      · exact Or.inl hm
    · obtain ⟨δ', hδ', hv'⟩ := (G (Ψ u)).vertical
      refine hv' i t ?_
      rcases not_and_or.1 h01 with h | h <;> rw [not_le] at h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  refine ⟨fun u => G (Ψ u), fun i => contDiff_iff_contDiffAt.2 fun q => ?_,
    ⟨η, hη, fun u => hends.2 u⟩, fun i t ht => ?_⟩
  · by_cases hmid : q.2 ∈ Ioo s.lo s.hi
    · have hev : (fun q : ℝ × ℝ => (G (Ψ q.1)).toFun i q.2) =ᶠ[𝓝 q]
          fun q => s.toFun 1 ((Ψ q.1).toFun i (s.time q.2)) := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds hmid)] with p hp using hG.1 _ i _ hp
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have h1 : ContDiffAt ℝ ∞ (s.toFun 1) ((Ψ q.1).toFun i (s.time q.2)) :=
        (s.smooth.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id).contDiffOn
          fun p hp => ⟨mem_univ _, hp⟩).contDiffAt ((isOpen_slabDomain n h).mem_nhds
            ((Ψ q.1).mem_slabDomain i (s.time_mem hmid)))
      have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Ψ p.1).toFun i (s.time p.2) :=
        (hΨ i).comp (f := fun p : ℝ × ℝ => (p.1, s.time p.2)) (contDiff_fst.prodMk
          ((contDiff_snd.sub contDiff_const).div_const _))
      exact h1.comp q h2.contDiffAt
    · refine ContDiffAt.congr_of_eventuallyEq
        (((G (Ψ 0)).smooth i).comp contDiff_snd).contDiffAt ?_
      have hN : ∀ᶠ t in 𝓝 q.2, t ∈ Ioo s.lo s.hi → s.time t < δ ∨ 1 - δ < s.time t := by
        simp only [mem_Ioo, not_and_or, not_lt] at hmid
        rcases hmid with hle | hge
        · filter_upwards [eventually_lt_nhds
            (show q.2 < s.lo + δ * (s.hi - s.lo) by linarith [mul_pos hδ hlt])] with t ht _
          left
          rw [SlabSide.time, div_lt_iff₀ hlt]
          linarith
        · filter_upwards [eventually_gt_nhds
            (show s.hi - δ * (s.hi - s.lo) < q.2 by linarith [mul_pos hδ hlt])] with t ht _
          right
          rw [SlabSide.time, lt_div_iff₀ hlt]
          linarith
      filter_upwards [continuous_snd.continuousAt.eventually hN] with p hp
      show (G (Ψ p.1)).toFun i p.2 = (G (Ψ 0)).toFun i p.2
      by_cases h01 : p.2 ∈ Icc (0 : ℝ) 1
      · refine hstill p.1 i p.2 h01 ?_
        by_cases hm : p.2 ∈ Ioo s.lo s.hi
        · exact Or.inr (hp hm)
        · exact Or.inl hm
      · have hlt' : p.2 < η ∨ 1 - η < p.2 := by
          rcases not_and_or.1 h01 with h | h <;> rw [not_le] at h
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        rw [hends.2 _ i _ hlt', hends.2 _ i _ hlt']
  · by_cases hm : t ∈ Ioo s.lo s.hi
    · have h' := Ioo_subset_Icc_self (s.time_mem hm)
      simp only [hG.1 _ i t hm, (he i _ h').1, (he i _ h').2, and_self]
    · exact ⟨(hG.2 _ _ i t ht hm).1, (hG.2 _ _ i t ht hm).1⟩

/-- Gluing carries isotopic tangles to isotopic tangles. -/
theorem IsGlue.isIsotopic {G : SlabTangle n h → SlabTangle n h} (hG : s.IsGlue G)
    {γ γ' : SlabTangle n h} (hi : γ.IsIsotopic γ') : (G γ).IsIsotopic (G γ') := by
  induction hi with
  | rel _ _ hr => exact .rel _ _ (IsGlue.joined s hG hr)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

end SlabSide

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n h : ℕ}
  {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)} {x : Fin n → S}

/-- Every tangle extends to a gluing into the side which gives back the tangle for the straight
tangle and whose image is related to those of the tangle and of the glued one. -/
def SlabMap.Realises (F : SlabMap o x h) (s : SlabSide n h)
    (P : SurfaceStringLink I x → SurfaceStringLink I x → SurfaceStringLink I x → Prop) : Prop :=
  ∀ γ : SlabTangle n h, ∃ G, s.IsGlue G ∧
    (∀ δ : SlabTangle n h, δ.IsStraight → (G δ).IsIsotopic γ) ∧
    ∀ δ L C, F.IsImage γ L → F.IsImage δ C → ∃ L', F.IsImage (G δ) L' ∧ P L C L'

end Canon
