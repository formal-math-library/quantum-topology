/-
The complement of a circle that is primitive in a free group fills it.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.CrossingCocycle
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.CurveGroups

/-!
# The complement of a primitive circle

A circle of a space has a band and a path connected complement, on whose homomorphisms to the
integers its two parallels agree up to sign. If a map onto a free group of rank two sends one
parallel to a member of a basis, the complement of the circle is sent onto it: the loop across the
band conjugates one parallel to the other, so it goes into the image of the complement.

## Main results

* `Manifold3.SeifertIsotopy.isPathConnected_compl_band`
* `Manifold3.SeifertIsotopy.surjective_map_compl_core`
-/

open Function Set Topology FundamentalGroup
open DefectTQFT.AGS (bandPush bandPush_apply bandPush_of_notMem continuous_bandPush)
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {S : Type*} [TopologicalSpace S] [T2Space S] {b : Circle × ℝ → S}

/-- A band narrows to its core: outside it the space is path connected with the core's
complement. -/
theorem isPathConnected_compl_band (hb : IsOpenEmbedding b)
    (hc : IsPathConnected (range fun z => b (z, 0))ᶜ) :
    IsPathConnected (b '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ := by
  have hx : ∀ z : Circle, b (z, 1) ∈ (b '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ := fun z => by
    simp [hb.injective.eq_iff]
  have hsub : (b '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ⊆ (range fun z => b (z, 0))ᶜ :=
    compl_subset_compl.2 <| range_subset_iff.2 fun z =>
      mem_image_of_mem _ ⟨mem_univ _, by norm_num, by norm_num⟩
  refine ⟨_, hx 1, fun {y} hy => ?_⟩
  obtain ⟨p, hp⟩ := hc.joinedIn _ (hsub (hx 1)) _ (hsub hy)
  -- the path keeps a distance from the core
  obtain ⟨ε, hε, hεp⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ t z s, p t = b (z, s) → ε ≤ |s| := by
    have hK : IsCompact (b ⁻¹' range p ∩ univ ×ˢ Icc (-1 : ℝ) 1) :=
      (isCompact_univ.prod isCompact_Icc).inter_left
        ((isCompact_range p.continuous).isClosed.preimage hb.continuous)
    rcases (b ⁻¹' range p ∩ univ ×ˢ Icc (-1 : ℝ) 1).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun t z s e => le_of_not_gt fun hs => ?_⟩
      exact h.subset (show (z, s) ∈ _ from
        ⟨⟨t, e⟩, mem_univ _, (abs_lt.1 hs).1.le, (abs_lt.1 hs).2.le⟩)
    · obtain ⟨⟨z₀, s₀⟩, ⟨⟨t₀, ht₀⟩, -⟩, hmin⟩ :=
        hK.exists_isMinOn h (continuous_snd.abs).continuousOn
      have hs₀ : s₀ ≠ 0 := fun e => hp t₀ ⟨z₀, (ht₀.trans (by rw [e])).symm⟩
      refine ⟨min |s₀| 1, lt_min (abs_pos.2 hs₀) one_pos, fun t z s e => ?_⟩
      rcases le_or_gt |s| 1 with hs | hs
      · exact (min_le_left _ _).trans
          (hmin (show (z, s) ∈ _ from ⟨⟨t, e⟩, mem_univ _, abs_le.1 hs⟩))
      · exact (min_le_right _ _).trans hs.le
  let φ : ℝ → ℝ := fun s => max (-1) (min 1 (s / ε)) - max (-1) (min 1 s)
  have hφ0 : ∀ s, s ∉ Icc (-(max 1 ε)) (max 1 ε) → φ s = 0 := fun s hs => by
    have h1 : (1 : ℝ) ≤ max 1 ε := le_max_left _ _
    have h2 : ε ≤ max 1 ε := le_max_right _ _
    rcases not_and_or.1 hs with hs | hs <;> rw [not_le] at hs
    · have h3 : s / ε ≤ -1 := (div_le_iff₀ hε).2 (by linarith)
      simp only [φ]
      rw [min_eq_right (by linarith), max_eq_left h3, min_eq_right (by linarith),
        max_eq_left (by linarith), sub_self]
    · have h3 : 1 ≤ s / ε := (le_div_iff₀ hε).2 (by linarith)
      simp only [φ]
      rw [min_eq_left h3, min_eq_left (by linarith), sub_self]
  have hcont := continuous_bandPush hb (by fun_prop : Continuous φ) hφ0
  -- beyond `ε` the push leaves the band
  have hout : ∀ s, ε ≤ |s| → (|s + φ s| = 1 ∨ φ s = 0 ∧ 1 ≤ |s|) := fun s hs => by
    simp only [φ]
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h] at hs
      have h3 : 1 ≤ s / ε := (le_div_iff₀ hε).2 (by linarith)
      rw [min_eq_left h3, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      rcases le_or_gt 1 s with h1 | h1
      · right
        rw [min_eq_left h1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), sub_self, abs_of_nonneg h]
        exact ⟨rfl, h1⟩
      · left
        rw [min_eq_right h1.le, max_eq_right (by linarith), show s + (1 - s) = 1 by ring, abs_one]
    · rw [abs_of_neg h] at hs
      have h3 : s / ε ≤ -1 := (div_le_iff₀ hε).2 (by linarith)
      rw [min_eq_right (by linarith), max_eq_left h3, min_eq_right (by linarith)]
      rcases le_or_gt s (-1) with h1 | h1
      · right
        rw [max_eq_left h1, sub_self, abs_of_neg h]
        exact ⟨rfl, by linarith⟩
      · left
        rw [max_eq_right h1.le, show s + (-1 - s) = -1 by ring, abs_neg, abs_one]
  let q : Path (bandPush b φ 1 (b (1, 1))) (bandPush b φ 1 y) :=
    p.map (f := bandPush b φ 1) (hcont.comp (continuous_const.prodMk continuous_id))
  have hfix : ∀ w ∈ (b '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ, (∃ t, p t = w) → bandPush b φ 1 w = w := by
    rintro w hw ⟨t, rfl⟩
    by_cases hr : p t ∈ range b
    · obtain ⟨⟨z, s⟩, e⟩ := hr
      rw [← e] at hw ⊢
      rw [bandPush_apply hb.injective]
      have h1 : 1 ≤ |s| := le_of_not_gt fun h =>
        hw ⟨(z, s), ⟨mem_univ _, abs_lt.1 h⟩, rfl⟩
      refine congrArg b (Prod.ext rfl ?_)
      rcases hout s (hεp t z s e.symm) with h' | h'
      · have : φ s = 0 := by
          simp only [φ] at h' ⊢
          rcases le_or_gt 0 s with h | h
          · rw [abs_of_nonneg h] at h1
            have h3 : 1 ≤ s / ε := (le_div_iff₀ hε).2 (by
              linarith [hεp t z s e.symm, abs_of_nonneg h])
            rw [min_eq_left h3, min_eq_left h1, sub_self]
          · rw [abs_of_neg h] at h1
            have h3 : s / ε ≤ -1 := (div_le_iff₀ hε).2 (by
              linarith [hεp t z s e.symm, abs_of_neg h])
            rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_left h3,
              max_eq_left (by linarith), sub_self]
        simp [this]
      · simp [h'.1]
    · exact bandPush_of_notMem _ _ hr
  refine ⟨q.cast (hfix _ (hx 1) ⟨0, p.source⟩).symm (hfix _ hy ⟨1, p.target⟩).symm, fun t => ?_⟩
  show bandPush b φ 1 (p t) ∈ _
  by_cases hr : p t ∈ range b
  · obtain ⟨⟨z, s⟩, e⟩ := hr
    rw [← e, bandPush_apply hb.injective]
    rintro ⟨⟨z', s'⟩, ⟨-, hs'⟩, e'⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (hb.injective e')
    have hlt := abs_lt.2 hs'
    rw [one_mul] at hlt
    rcases hout s (hεp t z s e.symm) with h | ⟨h, h1⟩
    · exact hlt.ne h
    · rw [h, add_zero] at hlt
      exact not_lt.2 h1 hlt
  · rw [bandPush_of_notMem _ _ hr]
    exact fun h => hr (image_subset_range _ _ h)

/-- **The complement of a primitive circle fills the free group.** -/
theorem surjective_map_compl_core (hb : IsOpenEmbedding b)
    (hc : IsPathConnected (range fun z => b (z, 0))ᶜ)
    (hpar : ∀ (p m : C(Circle, ↥(range fun z => b (z, 0))ᶜ)), (∀ z, (p z : S) = b (z, 1)) →
      (∀ z, (m z : S) = b (z, -1)) → ∀ {y} (w : FundamentalGroup
          ↥(range fun z => b (z, 0))ᶜ y →* Multiplicative ℤ) {gp gm},
        RepresentsLoop gp p → RepresentsLoop gm m → w gp = w gm ∨ w gp = (w gm)⁻¹)
    {Y : Type*} [TopologicalSpace Y] (f : C(S, Y))
    (hf : Surjective (FundamentalGroup.map f (b (1, 1))))
    (e : FundamentalGroup Y (f (b (1, 1))) ≃* FreeGroup (Fin 2))
    (he : e (FundamentalGroup.map
      (f.comp ⟨fun z => b (z, 1), hb.continuous.comp (by fun_prop)⟩) 1
        (circleClass (ContinuousMap.id Circle))) = .of 0)
    (hx : b (1, 1) ∈ (range fun z => b (z, 0))ᶜ) :
    Surjective (FundamentalGroup.map
      (f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range fun z => b (z, 0))ᶜ, S)))
      ⟨b (1, 1), hx⟩) := by
  set A := (range fun z => b (z, 0))ᶜ
  let ι : C(↥A, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hA : ∀ (z : Circle) (s : ℝ), s ≠ 0 → b (z, s) ∈ A := fun z s hs ⟨z', e'⟩ =>
    hs (congrArg Prod.snd (hb.injective e')).symm
  let p : C(Circle, ↥A) := ⟨fun z => ⟨b (z, 1), hA z 1 one_ne_zero⟩,
    (hb.continuous.comp (by fun_prop)).subtype_mk _⟩
  let m : C(Circle, ↥A) := ⟨fun z => ⟨b (z, -1), hA z (-1) (by norm_num)⟩,
    (hb.continuous.comp (by fun_prop)).subtype_mk _⟩
  -- the band seen from outside
  let Φ : Circle × ℝ → S := fun q => b (q.1, 1 - q.2)
  have hΦ : IsOpenEmbedding Φ :=
    hb.comp ((Homeomorph.refl Circle).prodCongr (Homeomorph.subLeft (1 : ℝ))).isOpenEmbedding
  have himg : Φ '' (univ ×ˢ Ioo (0 : ℝ) 2) = b '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
    ext y
    constructor <;> rintro ⟨⟨z, s⟩, ⟨-, h1, h2⟩, rfl⟩
    · exact ⟨(z, 1 - s), ⟨mem_univ _, by linarith, by linarith⟩, rfl⟩
    · exact ⟨(z, 1 - s), ⟨mem_univ _, by linarith, by linarith⟩, by simp [Φ]⟩
  set A' := (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ
  have hA' : IsPathConnected A' := by
    show IsPathConnected (Φ '' _)ᶜ
    rw [himg]
    exact isPathConnected_compl_band hb hc
  have hsub : A' ⊆ A := compl_subset_compl.2 <| range_subset_iff.2 fun z =>
    ⟨(z, 1), ⟨mem_univ _, by norm_num, by norm_num⟩, by simp [Φ]⟩
  have h0 : Φ (1, 0) = b (1, 1) := by simp [Φ]
  have h2 : Φ (1, 2) = b (1, -1) := by norm_num [Φ]
  have hx' : Φ (1, 0) ∈ A' := by simp [A', hΦ.injective.eq_iff]
  let β : Path (Φ (1, 0)) (Φ (1, 2)) :=
    { toFun := fun t => Φ (1, 2 * (t : ℝ))
      continuous_toFun := hΦ.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  obtain ⟨κ, hκ⟩ := hA'.joinedIn _ hx' _ (show Φ (1, 2) ∈ A' by simp [A', hΦ.injective.eq_iff])
  have hgen := eq_top_of_band_crossing hΦ hA' hx' β κ
    (fun t => ⟨(1, 2 * (t : ℝ)), ⟨mem_univ _, by linarith [t.2.1], by linarith [t.2.2]⟩, rfl⟩) hκ
  -- at the base point of the parallel
  let L : Path (b (1, 1)) (b (1, 1)) := (β.cast h0.symm h2.symm).trans (κ.cast h0.symm h2.symm).symm
  set t : FundamentalGroup S (b (1, 1)) := fromPath (Path.Homotopic.Quotient.mk L) with ht
  let φ : FundamentalGroup S (b (1, 1)) →* FreeGroup (Fin 2) :=
    e.toMonoidHom.comp (FundamentalGroup.map f _)
  let P : Subgroup (FreeGroup (Fin 2)) := (φ.comp (FundamentalGroup.map ι ⟨_, hx⟩)).range
  have htop : P ⊔ Subgroup.zpowers (φ t) = ⊤ := by
    have key : ∀ (x : S) (h : x = b (1, 1)) (hxA' : x ∈ A') (B K : Path x (Φ (1, 2))),
        loopsIn A' hxA' ⊔ Subgroup.zpowers
          (FramedCover.between (Path.Homotopic.Quotient.mk B) (Path.Homotopic.Quotient.mk K)) = ⊤ →
        P ⊔ Subgroup.zpowers (φ (fromPath (Path.Homotopic.Quotient.mk
          ((B.cast h.symm h2.symm).trans (K.cast h.symm h2.symm).symm)))) = ⊤ := by
      rintro x rfl hxA' B K hBK
      have h1 := congrArg (Subgroup.map φ) hBK
      rw [Subgroup.map_sup, MonoidHom.map_zpowers,
        Subgroup.map_top_of_surjective φ (e.surjective.comp hf)] at h1
      refine top_le_iff.1 (h1.ge.trans (sup_le_sup ?_ (le_of_eq ?_)))
      · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
        refine ⟨FundamentalGroup.map (ContinuousMap.inclusion hsub) ⟨_, hxA'⟩ g, ?_⟩
        exact congrArg φ (map_comp_apply ι (ContinuousMap.inclusion hsub) _ g).symm
      · rw [FramedCover.between, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
        refine congrArg (fun q : Path (b (1, 1)) (b (1, 1)) => Subgroup.zpowers
          (φ (fromPath (Path.Homotopic.Quotient.mk q)))) (Path.ext (funext fun s => ?_))
        simp [Path.trans_apply]
    exact key _ h0 hx' β κ hgen
  -- the two parallels
  let gen : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  let cp : FundamentalGroup (↥A) ⟨b (1, 1), hx⟩ := FundamentalGroup.map p 1 gen
  let γ : Path (m 1) (⟨b (1, 1), hx⟩ : ↥A) :=
    ({ toFun := fun s => ⟨κ s, hsub (hκ s)⟩
       continuous_toFun := κ.continuous.subtype_mk _
       source' := Subtype.ext (κ.source.trans h0)
       target' := Subtype.ext (κ.target.trans h2) } : Path (⟨b (1, 1), hx⟩ : ↥A) (m 1)).symm
  let cm : FundamentalGroup (↥A) ⟨b (1, 1), hx⟩ :=
    fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map m 1 gen)
  have hconj : FundamentalGroup.map ι _ cm = t * FundamentalGroup.map ι _ cp * t⁻¹ := by
    let H : (ι.comp p).Homotopy (ι.comp m) :=
      { toFun := fun x => b (x.2, 1 - 2 * (x.1 : ℝ))
        continuous_toFun := hb.continuous.comp (by fun_prop)
        map_zero_left := fun z => by simp [ι, p]
        map_one_left := fun z => by norm_num [ι, m] }
    have hH := map_eq_mulEquivOfPath_evalAt H 1 gen
    rw [map_fundamentalGroupMulEquivOfPath, ← map_comp_apply ι m, hH, ← MulAut.conj_apply,
      ← fundamentalGroupMulEquivOfPath_loop,
      show FundamentalGroup.map ι _ cp = FundamentalGroup.map (ι.comp p) 1 gen from
        (map_comp_apply ι p 1 gen).symm]
    refine (fundamentalGroupMulEquivOfPath_trans (H.evalAt 1) (γ.map ι.continuous) _).symm.trans ?_
    refine congrArg (fun q : Path (b (1, 1)) (b (1, 1)) =>
      fundamentalGroupMulEquivOfPath q (FundamentalGroup.map (ι.comp p) 1 gen))
      (Path.ext (funext fun s => ?_))
    simp only [L, Path.trans_apply]
    split_ifs <;> rfl
  have hcp : φ (FundamentalGroup.map ι _ cp) = .of 0 :=
    (congrArg e ((congrArg (FundamentalGroup.map f _) (map_comp_apply ι p 1 gen).symm).trans
      (map_comp_apply f (ι.comp p) 1 gen).symm)).trans he
  have hP : P = ⊤ := by
    refine eq_top_of_crossing (MulEquiv.refl _) 0 (P := P) ⟨cp, hcp⟩ (T := (φ t)⁻¹)
      (c := φ (FundamentalGroup.map ι _ cm)) ⟨cm, rfl⟩ ?_ (fun w => ?_)
      (by rw [Subgroup.zpowers_inv]; exact htop)
    · rw [hconj, map_mul, map_mul, map_inv, hcp]
      group
      rfl
    · have hgp : RepresentsLoop cp p := by
        have := (representsLoop_circleClass (ContinuousMap.id Circle)).map p
        rwa [ContinuousMap.comp_id] at this
      have hgm : RepresentsLoop cm m := by
        refine (representsLoop_mulEquivOfPath_iff γ).2 ?_
        have := (representsLoop_circleClass (ContinuousMap.id Circle)).map m
        rwa [ContinuousMap.comp_id] at this
      have := hpar p m (fun z => rfl) (fun z => rfl)
        (w.comp (φ.comp (FundamentalGroup.map ι ⟨_, hx⟩)).rangeRestrict) hgp hgm
      simp only [MonoidHom.comp_apply] at this
      have e1 : (φ.comp (FundamentalGroup.map ι ⟨_, hx⟩)).rangeRestrict cp =
          (⟨(MulEquiv.refl _) (FreeGroup.of 0), ⟨cp, hcp⟩⟩ : P) := Subtype.ext hcp
      rw [e1] at this
      rcases this with h | h
      · exact Or.inl h.symm
      · exact Or.inr (inv_eq_iff_eq_inv.1 h.symm)
  intro y
  obtain ⟨g, hg⟩ : e y ∈ P := hP ▸ Subgroup.mem_top _
  exact ⟨g, e.injective ((congrArg e (map_comp_apply f ι _ g)).trans hg)⟩

end Manifold3.SeifertIsotopy

end
