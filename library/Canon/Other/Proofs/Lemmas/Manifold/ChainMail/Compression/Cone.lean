import Canon.Other.Proofs.Lemmas.Topology.CircleInjective
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Maps of the side of a cylinder coned over the solid cylinder

A map of unit spheres extends along the rays by the Alexander trick. So a bijection of the side
`S¹ × [-1,1]` of a cylinder which keeps the two rims extends over the discs at the ends and then
over the solid cylinder, the ball of the product norm of `ℂ × ℝ`.

## Main results

* `Canon.ChainMail.exists_cylinderExtension`
* `Canon.ChainMail.abs_snd_eq_one_iff`: a bijection of the side whose inverse keeps the rims keeps
  them.
-/

open Set Metric Filter

noncomputable section

namespace Canon.ChainMail

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A map of the unit sphere, continued along the rays. -/
def radialExtend (Γ : E → F) (v : E) : F := ‖v‖ • Γ (‖v‖⁻¹ • v)

variable {Γ : E → F} (hΓ : MapsTo Γ (sphere 0 1) (sphere 0 1))

/-- The continuation along the rays restricts to the map on the sphere. -/
theorem radialExtend_of_norm_eq {v : E} (hv : ‖v‖ = 1) : radialExtend Γ v = Γ v := by
  simp [radialExtend, hv]

/-- A point off the origin has its direction on the sphere. -/
theorem inv_norm_smul_mem_sphere {v : E} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 :=
  mem_sphere_zero_iff_norm.2
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)])

include hΓ in
/-- The continuation along the rays keeps the norm. -/
theorem norm_radialExtend (v : E) : ‖radialExtend Γ v‖ = ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [radialExtend]
  · rw [radialExtend, norm_smul, norm_norm,
      mem_sphere_zero_iff_norm.1 (hΓ (inv_norm_smul_mem_sphere hv)), mul_one]

include hΓ in
/-- The continuation along the rays is continuous. -/
theorem continuous_radialExtend (hc : ContinuousOn Γ (sphere 0 1)) :
    Continuous (radialExtend Γ) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, show radialExtend Γ 0 = 0 by simp [radialExtend]]
    refine squeeze_zero_norm (fun w => (norm_radialExtend hΓ w).le) ?_
    simpa using (continuous_norm (E := E)).tendsto 0
  · refine (ContinuousOn.continuousAt (s := {w : E | w ≠ 0}) ?_
      (isOpen_ne.mem_nhds hv))
    exact continuous_norm.continuousOn.smul (hc.comp
      ((continuous_norm.continuousOn.inv₀ fun w hw => norm_ne_zero_iff.2 hw).smul continuousOn_id)
      fun w hw => inv_norm_smul_mem_sphere hw)

include hΓ in
/-- The continuation of an injective map is injective. -/
theorem injective_radialExtend (hinj : InjOn Γ (sphere 0 1)) :
    Function.Injective (radialExtend Γ) := by
  intro v w h
  have hn : ‖v‖ = ‖w‖ := by rw [← norm_radialExtend hΓ v, h, norm_radialExtend hΓ]
  rcases eq_or_ne v 0 with rfl | hv
  · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
  · have hw : w ≠ 0 := fun e => hv (norm_eq_zero.1 (hn.trans (by rw [e, norm_zero])))
    rw [radialExtend, radialExtend, ← hn] at h
    have h1 := hinj (inv_norm_smul_mem_sphere hv) (hn.symm ▸ inv_norm_smul_mem_sphere hw)
      (smul_right_injective F (norm_ne_zero_iff.2 hv) h)
    exact smul_right_injective E (inv_ne_zero (norm_ne_zero_iff.2 hv)) h1

/-- The continuation of a surjective map is surjective. -/
theorem surjective_radialExtend (hsurj : SurjOn Γ (sphere 0 1) (sphere 0 1)) :
    Function.Surjective (radialExtend Γ) := by
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨0, by simp [radialExtend]⟩
  · obtain ⟨u, hu, e⟩ := hsurj (inv_norm_smul_mem_sphere hw)
    refine ⟨‖w‖ • u, ?_⟩
    rw [radialExtend, norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 hu, mul_one,
      inv_smul_smul₀ (norm_ne_zero_iff.2 hw), e, smul_inv_smul₀ (norm_ne_zero_iff.2 hw)]

/-- The side of the solid cylinder. -/
def cylinderSide : Set (ℂ × ℝ) := {p | ‖p.1‖ = 1 ∧ |p.2| ≤ 1}

/-- A bijection of the side of the cylinder which keeps the rims extends to a homeomorphism of
`ℂ × ℝ` which keeps the product norm and the ends of the solid cylinder. -/
theorem exists_cylinderExtension {f : ℂ × ℝ → ℂ × ℝ} (hc : ContinuousOn f cylinderSide)
    (hf : BijOn f cylinderSide cylinderSide)
    (hends : ∀ p ∈ cylinderSide, |(f p).2| = 1 ↔ |p.2| = 1) :
    ∃ G : C(ℂ × ℝ, ℂ × ℝ), Function.Bijective G ∧ (∀ v, ‖G v‖ = ‖v‖) ∧
      EqOn G f cylinderSide ∧ ∀ v, ‖v‖ ≤ 1 → (|(G v).2| = 1 ↔ |v.2| = 1) := by
  classical
  have hrim : ∀ {w : ℂ} {s : ℝ}, w ∈ sphere (0 : ℂ) 1 → |s| = 1 → (w, s) ∈ cylinderSide :=
    fun hw hs => ⟨mem_sphere_zero_iff_norm.1 hw, hs.le⟩
  have hconn : IsPreconnected (sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by simp) _ _
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  let ε : ℝ → ℝ := fun s => (f (1, s)).2
  have hε : ∀ s, |s| = 1 → ∀ w ∈ sphere (0 : ℂ) 1, (f (w, s)).2 = ε s := by
    intro s hs w hw
    have hcs : ContinuousOn (fun w : ℂ => (f (w, s)).2) (sphere (0 : ℂ) 1) :=
      continuous_snd.comp_continuousOn
        (hc.comp (by fun_prop : Continuous fun w : ℂ => (w, s)).continuousOn fun w hw => hrim hw hs)
    refine hconn.constant_of_mapsTo (T := {1, -1}) (toFinite _).isDiscrete hcs (fun u hu => ?_)
      hw h1
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 ((hends _ (hrim hu hs)).2 hs) with h | h <;> simp [h]
  let φ : ℝ → ℂ → ℂ := fun s w => (f (w, s)).1
  have hφ : ∀ s, |s| = 1 → MapsTo (φ s) (sphere 0 1) (sphere 0 1) := fun s hs w hw =>
    mem_sphere_zero_iff_norm.2 (hf.mapsTo (hrim hw hs)).1
  have hφc : ∀ s, |s| = 1 → ContinuousOn (φ s) (sphere 0 1) := fun s hs =>
    continuous_fst.comp_continuousOn
      (hc.comp (by fun_prop : Continuous fun w : ℂ => (w, s)).continuousOn fun w hw => hrim hw hs)
  have hεabs : ∀ s, |s| = 1 → |ε s| = 1 := fun s hs => (hends _ (hrim h1 hs)).2 hs
  have hε' : ∀ t, |t| = 1 → ∃ s, |s| = 1 ∧ ε s = t := fun t ht => by
    obtain ⟨p, hp, e⟩ := hf.surjOn (hrim h1 ht)
    have hps : |p.2| = 1 := (hends p hp).1 (by rw [e]; exact ht)
    refine ⟨p.2, hps, ?_⟩
    rw [← hε _ hps p.1 (mem_sphere_zero_iff_norm.2 hp.1), Prod.mk.eta, e]
  have hεinj : ∀ s t, |s| = 1 → |t| = 1 → ε s = ε t → s = t := fun s t hs ht h => by
    by_contra hne
    have hst : ∀ r, |r| = 1 → r = s ∨ r = t := fun r hr => by
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hs with a | a <;>
        rcases abs_eq (zero_le_one (α := ℝ)) |>.1 ht with b | b <;>
        rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hr with c | c <;> simp_all
    obtain ⟨r, hr, e⟩ := hε' (-ε s) (by rw [abs_neg]; exact hεabs s hs)
    rcases hst r hr with rfl | rfl
    · have := hεabs r hr; simp [show ε r = 0 by linarith] at this
    · have := hεabs r hr; simp [show ε r = 0 by linarith] at this
  let Γ : ℂ × ℝ → ℂ × ℝ := fun p =>
    if |p.2| = 1 then (radialExtend (φ p.2) p.1, ε p.2) else f p
  have hside : ∀ p ∈ cylinderSide, Γ p = f p := fun p hp => by
    by_cases h : |p.2| = 1
    · simp only [Γ, if_pos h, radialExtend_of_norm_eq hp.1, φ, Prod.mk.eta]
      exact Prod.ext rfl (hε _ h p.1 (mem_sphere_zero_iff_norm.2 hp.1)).symm
    · exact if_neg h
  have hsph : ∀ p : ℂ × ℝ, ‖p‖ = 1 → p ∈ cylinderSide ∨ (|p.2| = 1 ∧ ‖p.1‖ ≤ 1) := fun p hp => by
    rw [Prod.norm_def, Real.norm_eq_abs] at hp
    rcases max_choice ‖p.1‖ |p.2| with h | h
    · exact Or.inl ⟨h.symm.trans hp, (le_max_right _ _).trans_eq hp⟩
    · exact Or.inr ⟨h.symm.trans hp, (le_max_left _ _).trans_eq hp⟩
  have hmaps : MapsTo Γ (sphere 0 1) (sphere 0 1) := fun p hp => by
    rw [mem_sphere_zero_iff_norm] at hp ⊢
    rcases hsph p hp with h | ⟨h, hz⟩
    · obtain ⟨ha, hb⟩ := hf.mapsTo h
      rw [hside p h, Prod.norm_def, Real.norm_eq_abs, ha, max_eq_left hb]
    · simp only [Γ, if_pos h, Prod.norm_def, Real.norm_eq_abs, hεabs _ h,
        norm_radialExtend (hφ _ h), max_eq_right hz]
  have hcl : IsClosed cylinderSide :=
    (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
  have hend : ∀ s : ℝ, IsClosed {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ p.2 = s} := fun s =>
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_eq continuous_snd continuous_const)
  have hΓc : ContinuousOn Γ (sphere 0 1) := by
    refine ((hc.congr hside).union_of_isClosed ?_ hcl
      ((hend 1).union (hend (-1)))).mono (t := sphere 0 1) fun p hp => ?_
    · have he : ∀ s : ℝ, |s| = 1 → ContinuousOn Γ {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ p.2 = s} :=
        fun s hs => ((continuous_radialExtend (hφ s hs) (hφc s hs)).comp continuous_fst
          |>.prodMk (continuous_const (y := ε s))).continuousOn.congr fun p hp => by
          simp [Γ, hp.2, hs]
      exact (he 1 abs_one).union_of_isClosed (he (-1) (by simp)) (hend 1) (hend (-1))
    · rw [mem_sphere_zero_iff_norm] at hp
      rcases hsph p hp with h | ⟨h, hz⟩
      · exact Or.inl h
      · rcases abs_eq (zero_le_one (α := ℝ)) |>.1 h with e | e
        · exact Or.inr (Or.inl ⟨hz, e⟩)
        · exact Or.inr (Or.inr ⟨hz, e⟩)
  have hcap : ∀ p q : ℂ × ℝ, q ∈ cylinderSide → |p.2| = 1 → ‖p.1‖ ≤ 1 → Γ p = Γ q →
      p ∈ cylinderSide := fun p q hq hp hz e => by
    refine ⟨?_, hp.le⟩
    rw [hside q hq] at e
    simp only [Γ, if_pos hp] at e
    have e1 : radialExtend (φ p.2) p.1 = (f q).1 := congrArg Prod.fst e
    rw [← norm_radialExtend (hφ _ hp) p.1, e1]
    exact (hf.mapsTo hq).1
  have hΓi : InjOn Γ (sphere 0 1) := by
    intro p hp q hq e
    rw [mem_sphere_zero_iff_norm] at hp hq
    have hss : ∀ p q, p ∈ cylinderSide → q ∈ cylinderSide → Γ p = Γ q → p = q :=
      fun p q hp hq e => hf.injOn hp hq (by rwa [hside p hp, hside q hq] at e)
    rcases hsph p hp with h | ⟨h, hz⟩ <;> rcases hsph q hq with h' | ⟨h', hz'⟩
    · exact hss p q h h' e
    · exact hss p q h (hcap q p h h' hz' e.symm) e
    · exact hss p q (hcap p q h' h hz e) h' e
    · simp only [Γ, if_pos h, if_pos h'] at e
      have e2 : ε p.2 = ε q.2 := (Prod.ext_iff.1 e).2
      have hs : p.2 = q.2 := hεinj _ _ h h' e2
      refine Prod.ext (injective_radialExtend (hφ _ h) (fun a ha b hb eab => ?_)
        ((congrArg Prod.fst e).trans (by rw [hs]))) hs
      exact congrArg Prod.fst (hf.injOn (hrim ha h) (hrim hb h)
        (Prod.ext eab ((hε _ h a ha).trans (hε _ h b hb).symm)))
  have hΓs : SurjOn Γ (sphere 0 1) (sphere 0 1) := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    rcases hsph w hw with h | ⟨h, hz⟩
    · obtain ⟨p, hp, e⟩ := hf.surjOn h
      refine ⟨p, ?_, (hside p hp).trans e⟩
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, hp.1, max_eq_left hp.2]
    · obtain ⟨s, hs, es⟩ := hε' _ h
      obtain ⟨z, ez⟩ := surjective_radialExtend (Γ := φ s) (fun u hu => by
        obtain ⟨p, hp, e⟩ := hf.surjOn (hrim hu h)
        have hps : |p.2| = 1 := (hends p hp).1 (by rw [e]; exact h)
        have : p.2 = s := hεinj _ _ hps hs (by
          rw [es, ← hε _ hps p.1 (mem_sphere_zero_iff_norm.2 hp.1), Prod.mk.eta, e])
        refine ⟨p.1, mem_sphere_zero_iff_norm.2 hp.1, ?_⟩
        simp only [φ, ← this, Prod.mk.eta, e]) w.1
      refine ⟨(z, s), ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, hs, max_eq_right]
        rw [← norm_radialExtend (hφ s hs) z, ez]
        exact hz
      · simp only [Γ, if_pos hs]
        exact Prod.ext ez es
  refine ⟨⟨radialExtend Γ, continuous_radialExtend hmaps hΓc⟩,
    ⟨injective_radialExtend hmaps hΓi, surjective_radialExtend hΓs⟩,
    norm_radialExtend hmaps, fun p hp => ?_, fun v hv => ?_⟩
  rotate_left
  · show |(radialExtend Γ v).2| = 1 ↔ |v.2| = 1
    have hnv := norm_radialExtend hmaps v
    rcases hv.lt_or_eq with h | h
    · have h1 : |v.2| ≤ ‖v‖ := norm_snd_le v
      have h2 : |(radialExtend Γ v).2| ≤ ‖radialExtend Γ v‖ := norm_snd_le (radialExtend Γ v)
      constructor <;> intro <;> linarith
    · rw [radialExtend_of_norm_eq h]
      rcases hsph v h with hp | ⟨hp, -⟩
      · rw [hside v hp]; exact hends v hp
      · simp only [Γ, if_pos hp, hεabs _ hp, hp]
  show radialExtend Γ p = f p
  rw [radialExtend_of_norm_eq, hside p hp]
  rw [Prod.norm_def, Real.norm_eq_abs, hp.1, max_eq_left hp.2]

/-- A bijection of the side of the cylinder whose inverse keeps the rims keeps them. -/
theorem abs_snd_eq_one_iff {f : ℂ × ℝ → ℂ × ℝ} (hc : ContinuousOn f cylinderSide)
    (hf : BijOn f cylinderSide cylinderSide)
    (h : ∀ p ∈ cylinderSide, |(f p).2| = 1 → |p.2| = 1) {p : ℂ × ℝ} (hp : p ∈ cylinderSide) :
    |(f p).2| = 1 ↔ |p.2| = 1 := by
  refine ⟨h p hp, fun hps => ?_⟩
  have hcompact : IsCompact cylinderSide :=
    (isCompact_closedBall (0 : ℂ × ℝ) 1).of_isClosed_subset
      ((isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).inter
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_const))
      fun q hq => mem_closedBall_zero_iff.2 (by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact max_le hq.1.le hq.2)
  have : CompactSpace cylinderSide := isCompact_iff_compactSpace.1 hcompact
  let e : cylinderSide ≃ₜ cylinderSide := Continuous.homeoOfEquivCompactToT2
    (f := hf.equiv f)
    ((continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk fun x => hf.mapsTo x.2)
  have hrim : ∀ (t : ℝ), |t| = 1 → ∀ a : Circle, ((a : ℂ), t) ∈ cylinderSide :=
    fun t ht a => ⟨Circle.norm_coe a, ht.le⟩
  let q : ∀ t : ℝ, |t| = 1 → Circle → cylinderSide := fun t ht a =>
    e.symm ⟨((a : ℂ), t), hrim t ht a⟩
  have hq : ∀ t ht a, f (q t ht a).1 = ((a : ℂ), t) := fun t ht a =>
    congrArg Subtype.val (e.apply_symm_apply ⟨((a : ℂ), t), hrim t ht a⟩)
  have hqc : ∀ t ht, Continuous (q t ht) := fun t ht =>
    e.symm.continuous.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  have hqs : ∀ t ht a, |(q t ht a).1.2| = 1 := fun t ht a =>
    h _ (q t ht a).2 (by rw [hq t ht]; exact ht)
  have hconst : ∀ t ht a, (q t ht a).1.2 = (q t ht 1).1.2 := fun t ht a => by
    refine isPreconnected_univ.constant_of_mapsTo (T := {1, -1}) (toFinite _).isDiscrete
      (f := fun a => (q t ht a).1.2)
      ((continuous_snd.comp (continuous_subtype_val.comp (hqc t ht))).continuousOn)
      (fun b _ => ?_) (mem_univ a) (mem_univ 1)
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 (hqs t ht b) with e' | e' <;> simp [e']
  have hfull : ∀ t ht, ∀ b : cylinderSide, b.1.2 = (q t ht 1).1.2 → |(f b.1).2| = 1 := by
    intro t ht b hb
    let γ : Circle → Circle := fun a => ⟨(q t ht a).1.1, mem_sphere_zero_iff_norm.2 (q t ht a).2.1⟩
    have hγ : Function.Injective γ := fun a a' he => by
      have h1 : (q t ht a).1 = (q t ht a').1 :=
        Prod.ext (congrArg Subtype.val he :) ((hconst t ht a).trans (hconst t ht a').symm)
      have h2 := congrArg f h1
      rw [hq t ht, hq t ht] at h2
      exact Circle.ext (congrArg Prod.fst h2)
    obtain ⟨a, ha⟩ := surjective_of_injective_circle
      ((continuous_fst.comp (continuous_subtype_val.comp (hqc t ht))).subtype_mk _) hγ
      ⟨b.1.1, mem_sphere_zero_iff_norm.2 b.2.1⟩
    rw [show b.1 = (q t ht a).1 from
      Prod.ext (congrArg Subtype.val ha :).symm (hb.trans (hconst t ht a).symm), hq t ht]
    exact ht
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h2 : |(-1 : ℝ)| = 1 := by simp
  have hne : (q 1 h1 1).1.2 ≠ (q (-1) h2 1).1.2 := fun he => by
    let γ : Circle → Circle := fun a =>
      ⟨(q 1 h1 a).1.1, mem_sphere_zero_iff_norm.2 (q 1 h1 a).2.1⟩
    have hγ : Function.Injective γ := fun a a' he' => by
      have e1 : (q 1 h1 a).1 = (q 1 h1 a').1 :=
        Prod.ext (congrArg Subtype.val he' :) ((hconst 1 h1 a).trans (hconst 1 h1 a').symm)
      have e2 := congrArg f e1
      rw [hq 1 h1, hq 1 h1] at e2
      exact Circle.ext (congrArg Prod.fst e2)
    obtain ⟨a, ha⟩ := surjective_of_injective_circle
      ((continuous_fst.comp (continuous_subtype_val.comp (hqc 1 h1))).subtype_mk _) hγ
      ⟨(q (-1) h2 1).1.1, mem_sphere_zero_iff_norm.2 (q (-1) h2 1).2.1⟩
    have e1 : (q 1 h1 a).1 = (q (-1) h2 1).1 :=
      Prod.ext (congrArg Subtype.val ha :) ((hconst 1 h1 a).trans he)
    have e2 := congrArg (fun x => (f x).2) e1
    simp only [hq 1 h1, hq (-1) h2] at e2
    norm_num at e2
  rcases abs_eq (zero_le_one (α := ℝ)) |>.1 (hqs 1 h1 1) with a | a <;>
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 (hqs (-1) h2 1) with b | b <;>
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hps with c | c <;>
    first
      | exact absurd (a.trans b.symm) hne
      | exact hfull 1 h1 ⟨p, hp⟩ (c.trans a.symm)
      | exact hfull (-1) h2 ⟨p, hp⟩ (c.trans b.symm)

end Canon.ChainMail

end
