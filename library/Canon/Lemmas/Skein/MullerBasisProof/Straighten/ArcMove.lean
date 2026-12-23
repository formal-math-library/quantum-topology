/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.Wall.Basic

/-!
# Moving the arcs under vertical bands

Disjoint simple arcs of a surface carry vertical bands with any heights.  When the arcs move in
a smooth family with fixed ends, staying disjoint from each other and from a given closed set
below the closed bands, the vertical bands over them are an isotopy of stated tangles.

## Main definitions

* `Skein.MullerSmoothing.IsArcFamily`: disjoint smooth simple arcs, with their ends on the
  boundary, off a given set.
* `Skein.MullerSmoothing.HomotopicRelEnds`: homotopy of paths with fixed ends.

## Main statements

* `Skein.MullerSmoothing.exists_isotopicB_of_arcFamily`: a moving family of arcs gives an
  isotopy of the vertical bands.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.MullerSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {m : ℕ}

/-- The curves `γ k` on `[0, 1]` are smooth regular simple arcs which meet the boundary exactly
at their ends, are pairwise disjoint and miss the set `C`. -/
structure IsArcFamily (I : ModelWithCorners ℝ E H) (C : Set S) (γ : Fin m → ℝ → S) : Prop where
  /-- The arcs are smooth. -/
  contMDiffOn : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ k) (Icc 0 1)
  /-- The arcs are regular. -/
  mfderivWithin_ne_zero : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) I (γ k) (Icc 0 1) x ≠ 0
  /-- The arcs meet the boundary exactly at their ends. -/
  mem_boundary_iff : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, (γ k x ∈ I.boundary S ↔ x = 0 ∨ x = 1)
  /-- The arcs are simple and pairwise disjoint. -/
  eq_imp : ∀ k k', ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1,
    γ k x = γ k' x' → k = k' ∧ x = x'
  /-- The arcs miss the set `C`. -/
  notMem : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, γ k x ∉ C

/-- The paths `g` and `g'` on `[0, 1]` are homotopic with fixed ends. -/
def HomotopicRelEnds (g g' : ℝ → S) : Prop :=
  ∃ G : ℝ × ℝ → S, ContinuousOn G (univ ×ˢ Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = g t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, G (1, t) = g' t) ∧ ∀ u, G (u, 0) = g 0 ∧ G (u, 1) = g 1

omit [ChartedSpace H S] in
/-- A continuous path is homotopic to itself with fixed ends. -/
theorem HomotopicRelEnds.refl {g : ℝ → S} (hg : ContinuousOn g (Icc 0 1)) :
    HomotopicRelEnds g g :=
  ⟨fun p => g p.2, hg.comp continuous_snd.continuousOn fun _ hp => hp.2, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

omit [ChartedSpace H S] in
/-- Homotopies with fixed ends are run one after the other. -/
theorem HomotopicRelEnds.trans {g g' g'' : ℝ → S} (h : HomotopicRelEnds g g')
    (h' : HomotopicRelEnds g' g'') : HomotopicRelEnds g g'' := by
  classical
  obtain ⟨G, hG, hG0, hG1, hGe⟩ := h
  obtain ⟨G', hG', hG'0, hG'1, hG'e⟩ := h'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 : g' 0 = g 0 := (hG1 0 h0).symm.trans (hGe 1).1
  have e1 : g' 1 = g 1 := (hG1 1 h1).symm.trans (hGe 1).2
  refine ⟨fun p => if p.1 ≤ 1 / 2 then G (2 * p.1, p.2) else G' (2 * p.1 - 1, p.2), ?_,
    fun t ht => by simp [hG0 t ht], fun t ht => ?_, fun u => ?_⟩
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro ⟨u, t⟩ ⟨hp, hu⟩
      have hu' : u = 1 / 2 := by
        have := frontier_le_subset_eq (continuous_fst (X := ℝ) (Y := ℝ)) continuous_const hu
        exact this
      subst hu'
      norm_num [hG1 t hp.2, hG'0 t hp.2]
    · exact hG.comp (by fun_prop) fun p hp => ⟨mem_univ _, hp.1.2⟩
    · exact hG'.comp (by fun_prop) fun p hp => ⟨mem_univ _, hp.1.2⟩
  · simp only [show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, if_false]
    rw [← hG'1 t ht]
    norm_num
  · constructor <;> dsimp only <;> split_ifs
    · exact (hGe _).1
    · exact (hG'e _).1.trans e0
    · exact (hGe _).2
    · exact (hG'e _).2.trans e1

/-- **Moving arcs give an isotopy of the vertical bands.**  Let `h` be a parametrisation of a
tangle by closed bands below which the points lie in `C` and by vertical bands over the arcs
`Γ 0`.  If the arcs `Γ u` are a smooth family of arc families off `C` with fixed ends, the
vertical bands over `Γ 1` with the same heights parametrise an isotopic tangle, and every arc
is homotopic to its new position with fixed ends. -/
theorem exists_isotopicB_of_arcFamily [IsManifold I ∞ S] {n : ℕ}
    {cb : Fin n → ℝ × ℝ → S × ℝ} {C : Set S} (hcb : ∀ p ∈ bandSet cb, p.1 ∈ C) {γ : Fin m → ℝ → S}
    {η : Fin m → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hη : ∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1))
    (h : IsTangleParam I (I.boundary S) cb fun k => verticalBand (γ k) (η k) ρ)
    {Γ : ℝ → Fin m → ℝ → S} (h0 : Γ 0 = γ)
    (hsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => Γ p.1 k p.2) (univ ×ˢ Icc 0 1))
    (harc : ∀ u ∈ Icc (0 : ℝ) 1, IsArcFamily I C (Γ u))
    (hend : ∀ u k, Γ u k 0 = γ k 0 ∧ Γ u k 1 = γ k 1) :
    ∃ h' : IsTangleParam I (I.boundary S) cb fun k => verticalBand (Γ 1 k) (η k) ρ,
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam h σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
      ∀ k, HomotopicRelEnds (γ k) (Γ 1 k) := by
  have hendm : ∀ u, ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), Γ u k t = γ k t := by
    intro u k t ht
    rcases ht with rfl | rfl
    · exact (hend u k).1
    · exact (hend u k).2
  have hgap : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      connectedComponentIn (I.boundary S) (γ j t) = connectedComponentIn (I.boundary S) (γ j' t') →
      (j = j' ∧ t = t') ∨ ρ + ρ < |η j t - η j' t'| := by
    intro j j' t ht t' ht' hcc
    by_cases hcase : ρ + ρ < |η j t - η j' t'|
    · exact Or.inr hcase
    left
    obtain ⟨hl, hu⟩ := abs_le.1 (not_lt.1 hcase)
    set d : ℝ := (η j' t' - η j t) / (2 * ρ) with hd
    have hd1 : d ∈ Icc (-1 : ℝ) 1 := by
      rw [hd, mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor <;> linarith
    have ht01 : ∀ s ∈ ({0, 1} : Set ℝ), s ∈ Icc (0 : ℝ) 1 := by
      rintro s (rfl | rfl) <;> simp
    have hp : ((t, d) : ℝ × ℝ) ∈ bandRect := ⟨ht01 t ht, hd1⟩
    have hp' : ((t', -d) : ℝ × ℝ) ∈ bandRect :=
      ⟨ht01 t' ht', by constructor <;> linarith [hd1.1, hd1.2]⟩
    have hb : ∀ (i : Fin m) (q : ℝ × ℝ), q ∈ bandRect → q.1 ∈ ({0, 1} : Set ℝ) →
        verticalBand (γ i) (η i) ρ q ∈ bandSystemSet cb (fun k => verticalBand (γ k) (η k) ρ) ∧
        verticalBand (γ i) (η i) ρ q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
      fun i q hq hq' => ⟨Or.inr (mem_iUnion.2 ⟨i, q, hq, rfl⟩),
        (h.1.2.2.2.2.1 i q hq).2 (by simpa using hq')⟩
    have he := h.2.2.2 _ (hb j _ hp ht).1 _ (hb j' _ hp' ht').1 (hb j _ hp ht).2
      (hb j' _ hp' ht').2 hcc (by
        show η j t + ρ * d = η j' t' + ρ * -d
        rw [hd]
        field_simp
        ring)
    obtain ⟨h1, h2⟩ := h.1.2.2.2.1 j j' _ hp _ hp' he
    exact ⟨h1, congrArg Prod.fst h2⟩
  have hparam : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTangleParam I (I.boundary S) cb fun k => verticalBand (Γ u k) (η k) ρ := by
    intro u hu
    have hA := harc u hu
    refine isTangleParam_verticalArcs h.1.1 ?_ hA.contMDiffOn hA.mfderivWithin_ne_zero hη
      (fun _ => hρ) (fun j j' t ht t' ht' e => Or.inl (hA.eq_imp j j' t ht t' ht' e))
      hA.mem_boundary_iff (fun j => ?_) fun j j' t ht t' ht' hcc => ?_
    · refine Set.disjoint_left.2 fun p hp hp' => ?_
      obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hp'
      exact hA.notMem k q.1 hq.1 (hcb _ hp)
    · exact ⟨(hA.mem_boundary_iff j 0 ⟨le_rfl, zero_le_one⟩).2 (Or.inl rfl),
        (hA.mem_boundary_iff j 1 ⟨zero_le_one, le_rfl⟩).2 (Or.inr rfl)⟩
    · rw [hendm u j t ht, hendm u j' t' ht'] at hcc
      exact hgap j j' t ht t' ht' hcc
  refine ⟨hparam 1 ⟨zero_le_one, le_rfl⟩, fun σ => ?_, fun k => ?_⟩
  · refine ⟨n, m, fun _ => cb, fun u k => verticalBand (Γ u k) (η k) ρ, σ, ⟨fun i =>
      (h.1.1.1 i).comp contDiff_snd.contMDiff, fun j => ?_⟩, hparam, ?_, rfl⟩
    · have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
          (fun p : ℝ × ℝ × ℝ => Γ p.1 j p.2.1) (univ ×ˢ bandRect) :=
        (hsm j).comp
          (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
          fun p hp => ⟨mem_univ _, hp.2.1⟩
      have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => η j p.2.1 + ρ * p.2.2)
          (univ ×ˢ bandRect) :=
        ((hη j).comp (contDiff_fst.comp contDiff_snd).contDiffOn fun p hp => hp.2.1).add
          (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).contDiffOn
      exact h1.prodMk h2.contMDiffOn
    · simp only [StatedTangle.ofParam_val, h0]
  · refine ⟨fun p => Γ p.1 k p.2, (hsm k).continuousOn, fun t _ => ?_, fun t _ => rfl,
      fun u => hend u k⟩
    show Γ 0 k t = γ k t
    rw [h0]

end Skein.MullerSmoothing
