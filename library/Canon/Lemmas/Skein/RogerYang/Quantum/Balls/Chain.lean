/-
A chain of isotopies of generalized framed links as one isotopy from a given parametrisation.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.PunctureEnds

/-!
# One isotopy from a given parametrisation

Isotopies of generalized framed links are read in new parameters, the same at all times, and run
through one after the other, the closed bands being thinned at the junctions.  So two links of one
class are joined by one smooth family which starts at a given parametrisation of the first.

## Main definitions and statements

* `Skein.RogerYang.IsLinkFamily`: a smooth family of parametrised links.
* `Skein.RogerYang.IsLinkParam.comp_reparam`.
* `Skein.RogerYang.exists_isLinkFamily_of_mk_eq`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.RogerYang

open Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n n' m m' : ℕ}

/-- A smooth family which parametrises a generalized framed link at every time of `[0, 1]`. -/
def IsLinkFamily (V : Set Sbar) (c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ) : Prop :=
  IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c a ∧
    ∀ u ∈ Icc (0 : ℝ) 1, IsLinkParam V (c u) (a u)

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A parametrised link read in new parameters, with renumbered bands, is a parametrised link,
with the same points. -/
theorem IsLinkParam.comp_reparam {c : Fin n' → ℝ × ℝ → Sbar × ℝ} {a : Fin m' → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkParam V c a) {π : Fin n → Fin n'} (hπ : Bijective π) {ρ : Fin m → Fin m'}
    (hρ : Bijective ρ) {Φ : Fin n → ℝ × ℝ → ℝ × ℝ} (hΦ : ∀ i, IsAnnulusReparam (Φ i))
    {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ} (hΨ : ∀ j, IsRectReparam (Ψ j)) :
    IsLinkParam V (fun i => c (π i) ∘ Φ i) (fun j => a (ρ j) ∘ Ψ j) ∧
      bandSystemSet (fun i => c (π i) ∘ Φ i) (fun j => a (ρ j) ∘ Ψ j) = bandSystemSet c a := by
  have hA : ∀ j, IsArcParam V (a (ρ j) ∘ Ψ j) := fun j => by
    simpa using (h.update_reparam (ρ j) (hΨ j)).1.isArcParam (ρ j)
  have hb : bandSet (fun i => c (π i) ∘ Φ i) = bandSet c :=
    bandSet_comp_annulusReparam h.1.2.1 hπ.2 hΦ
  have ha : arcBandSet (fun j => a (ρ j) ∘ Ψ j) = arcBandSet a :=
    arcBandSet_comp_rectReparam a hρ.2 hΨ
  refine ⟨?_, by rw [bandSystemSet, bandSystemSet, hb, ha]⟩
  obtain ⟨hc, hV, -, -, heq, -, -, -, hd⟩ := h
  refine ⟨hc.comp_annulusReparam hπ.1 hΦ, hb.symm ▸ hV, fun j => (hA j).contMDiffOn,
    fun j => (hA j).injective_mfderivWithin, fun j j' p hp p' hp' e => ?_,
    fun j => (hA j).mem_iff, fun j => (hA j).vertical, fun j => (hA j).strictMonoOn,
    by rw [hb, ha]; exact hd⟩
  obtain rfl := hρ.1 (heq (ρ j) (ρ j') _ ((hΨ j).mapsTo hp) _ ((hΨ j').mapsTo hp') e).1
  exact ⟨rfl, (hA j).injOn hp hp' e⟩

namespace IsLinkFamily

variable {c c₁ c₂ : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ} {a a₁ a₂ : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ}

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
theorem comp (h : IsLinkFamily V c a) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hmaps : MapsTo τ (Icc 0 1) (Icc 0 1)) :
    IsLinkFamily V (fun u => c (τ u)) fun u => a (τ u) := by
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (τ q.1, q.2) :=
    (hτ.comp contDiff_fst).prodMk contDiff_snd
  exact ⟨⟨fun i => (h.1.1 i).comp hφ.contMDiff, fun j => (h.1.2 j).comp hφ.contMDiff.contMDiffOn
    fun q hq => ⟨mem_univ _, hq.2⟩⟩, fun u hu => h.2 (τ u) (hmaps hu)⟩

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A family in new parameters, the same at all times. -/
theorem comp_reparam {c : ℝ → Fin n' → ℝ × ℝ → Sbar × ℝ} {a : ℝ → Fin m' → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkFamily V c a) {π : Fin n → Fin n'} (hπ : Bijective π) {ρ : Fin m → Fin m'}
    (hρ : Bijective ρ) {Φ : Fin n → ℝ × ℝ → ℝ × ℝ} (hΦ : ∀ i, IsAnnulusReparam (Φ i))
    {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ} (hΨ : ∀ j, IsRectReparam (Ψ j)) :
    IsLinkFamily V (fun u i => c u (π i) ∘ Φ i) (fun u j => a u (ρ j) ∘ Ψ j) := by
  refine ⟨⟨fun i => ?_, fun j => ?_⟩, fun u hu => ((h.2 u hu).comp_reparam hπ hρ hΦ hΨ).1⟩
  · have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, Φ i q.2) :=
      contDiff_fst.prodMk ((hΦ i).contDiff.comp contDiff_snd)
    exact (h.1.1 (π i)).comp hφ.contMDiff
  · have hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun q : ℝ × ℝ × ℝ => (q.1, Ψ j q.2)) (univ ×ˢ bandRect) :=
      contMDiffOn_iff_contDiffOn.2 (contDiffOn_fst.prodMk
        ((hΨ j).contDiffOn.comp contDiffOn_snd fun q hq => hq.2))
    exact (h.1.2 (ρ j)).comp hφ fun q hq => ⟨mem_univ _, (hΨ j).mapsTo hq.2⟩

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The closed bands of a family may be thinned. -/
theorem clampedBand (h : IsLinkFamily V c a) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l)
    (hmaps : MapsTo l (Icc 0 1) (Icc 0 1)) :
    IsLinkFamily V (fun u => KRel.clampedBand (l u) (c u)) a := by
  refine ⟨⟨fun i => ?_, h.1.2⟩, fun u hu => ?_⟩
  · have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, KRel.clampWidth (l q.1) q.2.2) :=
      contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (KRel.contDiff_clampWidth.comp
        ((hl.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd))))
    exact (h.1.1 i).comp hφ.contMDiff
  · obtain ⟨hc, hV, h3, h4, h5, h6, h7, h8, hd⟩ := h.2 u hu
    have hsub := bandSet_clampedBand_subset (c u) (hmaps hu)
    exact ⟨hc.clampedBand (hmaps hu), fun p hp => hV p (hsub hp), h3, h4, h5, h6, h7, h8,
      hd.mono_left hsub⟩

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- Two families, the second starting where the first ends, run through one after the other. -/
theorem timeConcat (h₁ : IsLinkFamily V c₁ a₁) (h₂ : IsLinkFamily V c₂ a₂) (hc : c₁ 1 = c₂ 0)
    (ha : ∀ j, EqOn (a₁ 1 j) (a₂ 0 j) bandRect) :
    IsLinkFamily V (KRel.timeConcat c₁ c₂) (KRel.timeConcat a₁ a₂) := by
  have k1 := h₁.comp (τ := fun u => Fibred.step (2 * u))
    (Fibred.contDiff_step.comp (by fun_prop)) fun u _ => Fibred.step_mem_Icc _
  have k2 := h₂.comp (τ := fun u => Fibred.step (2 * u - 1))
    (Fibred.contDiff_step.comp (by fun_prop)) fun u _ => Fibred.step_mem_Icc _
  have hnhds : ∀ q : ℝ × ℝ × ℝ, 3 / 8 < q.1 → {p : ℝ × ℝ × ℝ | 3 / 8 < p.1} ∈ 𝓝 q := fun q hq =>
    (isOpen_lt continuous_const continuous_fst).mem_nhds hq
  have hlate : ∀ j, ∀ u : ℝ, 3 / 8 < u → ∀ p ∈ bandRect,
      KRel.timeConcat a₁ a₂ u j p = a₂ (Fibred.step (2 * u - 1)) j p := by
    intro j u hu p hp
    by_cases hu' : u ≤ 1 / 2
    · rw [KRel.timeConcat_of_le hu', Fibred.step_eq_one (by linarith),
        Fibred.step_eq_zero (by linarith)]
      exact ha j hp
    · rw [KRel.timeConcat_of_not_le hu']
  refine ⟨⟨fun i q => ?_, fun j q hq => ?_⟩, fun u _ => ?_⟩
  · rcases lt_or_ge q.1 (1 / 2) with hq | hq
    · refine (k1.1.1 i q).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hq] with p hp
      rw [KRel.timeConcat_of_le (le_of_lt hp)]
    · refine (k2.1.1 i q).congr_of_eventuallyEq ?_
      filter_upwards [hnhds q (by linarith)] with p hp
      rw [KRel.timeConcat_of_gt hc hp]
  · rcases lt_or_ge q.1 (1 / 2) with hq' | hq'
    · refine (k1.1.2 j q hq).congr_of_eventuallyEq ?_ (by rw [KRel.timeConcat_of_le hq'.le])
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_fst continuous_const).mem_nhds hq')] with p hp
      rw [KRel.timeConcat_of_le (le_of_lt hp)]
    · refine (k2.1.2 j q hq).congr_of_eventuallyEq ?_ (hlate j q.1 (by linarith) q.2 hq.2)
      filter_upwards [inter_mem_nhdsWithin _ (hnhds q (by linarith))] with p hp
      exact hlate j p.1 hp.2 p.2 hp.1.2
  · by_cases hu : u ≤ 1 / 2
    · rw [KRel.timeConcat_of_le hu, KRel.timeConcat_of_le hu]
      exact h₁.2 _ (Fibred.step_mem_Icc _)
    · rw [KRel.timeConcat_of_not_le hu, KRel.timeConcat_of_not_le hu]
      exact h₂.2 _ (Fibred.step_mem_Icc _)

end IsLinkFamily

/-- Every parametrisation of `L` is the start of a family which ends at `L'`. -/
def CanFollow (L L' : Link V) : Prop :=
  ∀ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ),
    IsLinkParam V c a → L.1 = bandSystemSet c a →
    ∃ (c' : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ) (a' : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ),
      IsLinkFamily V c' a' ∧ (∀ i s t, |t| ≤ 1 → c' 0 i (s, t) = c i (s, t)) ∧
      (∀ j, EqOn (a' 0 j) (a j) bandRect) ∧ bandSystemSet (c' 1) (a' 1) = L'.1

theorem CanFollow.of_family {c : ℝ → Fin n' → ℝ × ℝ → Sbar × ℝ}
    {a : ℝ → Fin m' → ℝ × ℝ → Sbar × ℝ} (h : IsLinkFamily V c a) {L L' : Link V}
    (h0 : L.1 = bandSystemSet (c 0) (a 0)) (h1 : L'.1 = bandSystemSet (c 1) (a 1)) :
    CanFollow L L' := by
  intro n m c' a' hP hL
  obtain ⟨π, ρ, Φ, Ψ, hπ, hρ, hΦ, hΨ, hΦc, hΨa⟩ :=
    hP.exists_reparam (h.2 0 (left_mem_Icc.2 zero_le_one)) (hL.symm.trans h0)
  exact ⟨_, _, h.comp_reparam hπ hρ hΦ hΨ, fun i s t ht => hΦc i s t ht,
    fun j p hp => hΨa j p hp,
    (((h.2 1 (right_mem_Icc.2 zero_le_one)).comp_reparam hπ hρ hΦ hΨ).2).trans h1.symm⟩

theorem CanFollow.trans {L L' L'' : Link V} (h : CanFollow L L') (h' : CanFollow L' L'') :
    CanFollow L L'' := by
  intro n m c a hP hL
  obtain ⟨c₁, a₁, hF, hc0, ha0, h1⟩ := h n m c a hP hL
  obtain ⟨c₂, a₂, hG, hc1, ha1, h2⟩ :=
    h' n m (c₁ 1) (a₁ 1) (hF.2 1 (right_mem_Icc.2 zero_le_one)) h1.symm
  have hcat := (hF.clampedBand (l := fun u => u) contDiff_id fun u hu => hu).timeConcat
    (hG.clampedBand (l := fun u => 1 - u) (contDiff_const.sub contDiff_id)
      fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (by rw [sub_zero]; exact KRel.clampedBand_one_congr fun i s t ht => (hc1 i s t ht).symm)
    fun j p hp => (ha1 j hp).symm
  refine ⟨_, _, hcat, fun i s t ht => ?_, fun j p hp => ?_, ?_⟩
  · rw [KRel.timeConcat_zero, KRel.clampedBand_zero]
    exact hc0 i s t ht
  · rw [KRel.timeConcat_zero]
    exact ha0 j hp
  · rw [KRel.timeConcat_one, KRel.timeConcat_one, sub_self, KRel.clampedBand_zero]
    exact h2

/-- **One isotopy from a given parametrisation.** -/
theorem exists_isLinkFamily_of_mk_eq {L L' : Link V} (h : LinkClass.mk L = LinkClass.mk L')
    {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ} (hP : IsLinkParam V c a)
    (hL : L.1 = bandSystemSet c a) :
    ∃ (c' : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ) (a' : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ),
      IsLinkFamily V c' a' ∧ (∀ j, EqOn (a' 0 j) (a j) bandRect) ∧
      bandSystemSet (c' 0) (a' 0) = L.1 ∧ bandSystemSet (c' 1) (a' 1) = L'.1 := by
  have key : ∀ X Y : Link V, Relation.EqvGen Link.IsotopicB X Y → CanFollow X Y ∧ CanFollow Y X := by
    intro X Y hXY
    induction hXY with
    | rel X Y hXY =>
      obtain ⟨k, l, c₀, a₀, hd, hl, h0, h1⟩ := hXY
      refine ⟨CanFollow.of_family ⟨hd, hl⟩ h0 h1, CanFollow.of_family
        (IsLinkFamily.comp ⟨hd, hl⟩ (τ := fun u => 1 - u) (contDiff_const.sub contDiff_id)
          fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩) ?_ ?_⟩
      · simpa using h1
      · simpa using h0
    | refl X =>
      obtain ⟨k, l, c₀, a₀, hX, e⟩ := X.2
      have := CanFollow.of_family ⟨hX.isSmoothBandDeformation_const, fun _ _ => hX⟩ e e
      exact ⟨this, this⟩
    | symm X Y _ ih => exact ih.symm
    | trans X Y Z _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩
  obtain ⟨c', a', hF, hc0, ha0, h1⟩ := (key L L' (Quot.eqvGen_exact h)).1 n m c a hP hL
  refine ⟨c', a', hF, ha0, ?_, h1⟩
  rw [hL, bandSystemSet, bandSystemSet]
  congr 1
  · ext x
    constructor <;> rintro ⟨i, s, t, ht, rfl⟩
    · exact ⟨i, s, t, ht, (hc0 i s t ht).symm⟩
    · exact ⟨i, s, t, ht, hc0 i s t ht⟩
  · exact iUnion_congr fun j => image_congr fun p hp => ha0 j hp

end Skein.RogerYang
