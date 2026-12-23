import Canon.Other.Proofs.Lemmas.Skein.Heights
import Canon.Other.Proofs.Skein.IntervalBundle
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Real.Sign

/-!
# The two sides of the zero section of an interval bundle

Over a compact part of the surface the fibres of an interval bundle carry heights measured from
the zero section: for a point off the section and a number `h` in `(-1, 1)` there is a point of
the same fibre at the height `h` towards the side of the given point. The heights come from the
trivialisations, blended one after another in the coordinate of each.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

variable (I J) in
/-- A trivialisation of an interval bundle with the height measured from the zero section. -/
structure FibreChart (p : M → F) (s : F → M) where
  /-- The part of the surface over which the bundle is trivialised. -/
  dom : TopologicalSpace.Opens F
  /-- The height above the zero section. -/
  height : M → ℝ
  /-- The point of the fibre at a height. -/
  point : F × ℝ → M
  contMDiffAt_height : ∀ m, p m ∈ dom → ContMDiffAt J 𝓘(ℝ) ∞ height m
  height_mem : ∀ m, p m ∈ dom → height m ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
  height_section : ∀ y ∈ dom, height (s y) = 0
  contMDiffAt_point : ∀ y : F, y ∈ dom → ∀ a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
    ContMDiffAt (I.prod 𝓘(ℝ)) J ∞ point (y, a)
  proj_point : ∀ y : F, y ∈ dom → ∀ a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), p (point (y, a)) = y
  height_point : ∀ y : F, y ∈ dom → ∀ a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), height (point (y, a)) = a
  point_height : ∀ m, p m ∈ dom → point (p m, height m) = m

variable {p : M → F} {s : F → M}

/-- A trivialisation that carries the zero section to the middle height is a fibre chart, its
height less one half being the height above the section. -/
theorem FibreChart.exists_of_trivialisation (hp : ContMDiff J I ∞ p) (hps : ∀ y, p (s y) = y)
    {U : TopologicalSpace.Opens F}
    (e : (⟨p ⁻¹' U, U.isOpen.preimage hp.continuous⟩ : TopologicalSpace.Opens M)
      ≃ₘ^∞⟮J, I.prod 𝓘(ℝ)⟯ U × openUnitInterval)
    (hfst : ∀ m, ((e m).1 : F) = p m)
    (hmid : ∀ (z : U) (hz : p (s z) ∈ U), e ⟨s z, hz⟩ = (z, middleHeight)) :
    ∃ C : FibreChart I J p s, C.dom = U ∧
      ∀ m (hm : p m ∈ U), C.height m = ((e ⟨m, hm⟩).2 : ℝ) - 1 / 2 := by
  classical
  let V : TopologicalSpace.Opens (F × ℝ) :=
    ⟨(U : Set F) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2), U.isOpen.prod isOpen_Ioo⟩
  let lift : V → U × openUnitInterval := fun z =>
    (⟨z.1.1, z.2.1⟩, ⟨z.1.2 + 1 / 2, by linarith [z.2.2.1], by linarith [z.2.2.2]⟩)
  refine ⟨⟨U, fun m => if hm : p m ∈ U then ((e ⟨m, hm⟩).2 : ℝ) - 1 / 2 else 0,
    fun z => if hz : z ∈ V then (e.symm (lift ⟨z, hz⟩) : M) else s z.1,
    fun m hm => ?_, fun m hm => ?_, fun y hy => ?_, fun y hy a ha => ?_, fun y hy a ha => ?_,
    fun y hy a ha => ?_, fun m hm => ?_⟩, rfl, fun m hm => dif_pos hm⟩
  · refine (contMDiffAt_subtype_iff (U := ⟨p ⁻¹' U, U.isOpen.preimage hp.continuous⟩)
      (x := ⟨m, hm⟩)).1 ?_
    have : ContMDiffAt J 𝓘(ℝ) ∞ (fun x => ((e x).2 : ℝ) - 1 / 2) ⟨m, hm⟩ :=
      ((contMDiff_subtype_val.comp (contMDiff_snd.comp e.contMDiff)).sub contMDiff_const)
        ⟨m, hm⟩
    refine this.congr_of_eventuallyEq (.of_forall fun x => ?_)
    exact dif_pos x.2
  · simp only [dif_pos hm]
    obtain ⟨h0, h1⟩ := (e ⟨m, hm⟩).2.2
    constructor <;> linarith
  · have hy' : p (s y) ∈ U := by rwa [hps]
    simp only [dif_pos hy']
    rw [hmid ⟨y, hy⟩ hy']
    simp [middleHeight]
  · refine (contMDiffAt_subtype_iff (U := V) (x := ⟨(y, a), hy, ha⟩)).1 ?_
    have hlift : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ lift :=
      ((ContMDiff.subtypeVal_comp_iff U _).1
        (contMDiff_fst.comp contMDiff_subtype_val)).prodMk
      (Skein.contMDiff_iff_val.2
        ((contMDiff_snd.comp contMDiff_subtype_val).add contMDiff_const))
    have : ContMDiffAt (I.prod 𝓘(ℝ)) J ∞ (fun z => (e.symm (lift z) : M))
        ⟨(y, a), hy, ha⟩ :=
      (contMDiff_subtype_val.comp (e.symm.contMDiff.comp hlift)) _
    refine this.congr_of_eventuallyEq (.of_forall fun z => ?_)
    exact dif_pos z.2
  · simp only [dif_pos (show (y, a) ∈ V from ⟨hy, ha⟩)]
    rw [← hfst, e.apply_symm_apply]
  · have hmem : (y, a) ∈ V := ⟨hy, ha⟩
    simp only [dif_pos hmem]
    rw [dif_pos (show p (e.symm (lift ⟨(y, a), hmem⟩) : M) ∈ U from
      (e.symm (lift ⟨(y, a), hmem⟩)).2), Subtype.coe_eta, e.apply_symm_apply]
    simp [lift]
  · have hmem : (p m, if hm : p m ∈ U then ((e ⟨m, hm⟩).2 : ℝ) - 1 / 2 else 0) ∈ V := by
      rw [dif_pos hm]
      obtain ⟨h0, h1⟩ := (e ⟨m, hm⟩).2.2
      exact ⟨hm, by constructor <;> linarith⟩
    simp only [dif_pos hmem]
    have : lift ⟨_, hmem⟩ = e ⟨m, hm⟩ := by
      refine Prod.ext (Subtype.ext (hfst ⟨m, hm⟩).symm) (Subtype.ext ?_)
      simp [lift, dif_pos hm]
    rw [this, e.symm_apply_apply]

/-- Every point of the surface lies in the domain of a fibre chart. -/
theorem IsIntervalBundleWithZeroSection.exists_fibreChart
    (h : IsIntervalBundleWithZeroSection I J p s) (b : F) :
    ∃ C : FibreChart I J p s, b ∈ C.dom := by
  obtain ⟨hp, -, hps, htriv⟩ := h
  obtain ⟨U, e, hb, hfst, hmid⟩ := htriv b
  obtain ⟨C, hC, -⟩ := FibreChart.exists_of_trivialisation hp hps e hfst hmid
  exact ⟨C, hC ▸ hb⟩

namespace FibreChart

variable (C D : FibreChart I J p s)

lemma zero_mem : (0 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by norm_num

lemma point_zero {y : F} (hy : y ∈ C.dom) (hps : ∀ x, p (s x) = x) : C.point (y, 0) = s y := by
  have := C.point_height (s y) (by rwa [hps])
  rwa [hps, C.height_section y hy] at this

lemma height_eq_zero_iff {m : M} (hm : p m ∈ C.dom) (hps : ∀ x, p (s x) = x) :
    C.height m = 0 ↔ m = s (p m) := by
  constructor
  · intro h0
    rw [← C.point_height m hm, h0, C.point_zero hm hps, hps]
  · intro h
    rw [h, C.height_section _ hm]

/-- The change of height between two charts in one fibre. -/
def transition (y : F) (a : ℝ) : ℝ := D.height (C.point (y, a))

lemma contDiffOn_transition {y : F} (hC : y ∈ C.dom) (hD : y ∈ D.dom) :
    ContDiffOn ℝ ∞ (C.transition D y) (Ioo (-(1 / 2)) (1 / 2)) := fun a ha =>
  (contMDiffAt_iff_contDiffAt.1 <| (D.contMDiffAt_height _
    (by show p (C.point (y, a)) ∈ D.dom; rw [C.proj_point y hC a ha]; exact hD)).comp a
    ((C.contMDiffAt_point y hC a ha).comp a
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt)).contDiffWithinAt

lemma transition_transition {y : F} (hC : y ∈ C.dom) (hD : y ∈ D.dom) {a : ℝ}
    (ha : a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    D.transition C y (C.transition D y a) = a := by
  have h := D.point_height (C.point (y, a)) (by rw [C.proj_point y hC a ha]; exact hD)
  rw [C.proj_point y hC a ha] at h
  rw [transition, transition, h, C.height_point y hC a ha]

/-- The change of height between two charts either keeps or reverses the sides. -/
lemma exists_transition_sign {y : F} (hC : y ∈ C.dom) (hD : y ∈ D.dom)
    (hps : ∀ x, p (s x) = x) :
    ∃ ε : ℝ, (∀ a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), 0 < ε * deriv (C.transition D y) a) ∧
      ∀ a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), a ≠ 0 → 0 < ε * (C.transition D y a * a) := by
  set S := Ioo (-(1 / 2) : ℝ) (1 / 2)
  set f := C.transition D y with hf
  have hd : DifferentiableOn ℝ f S :=
    (C.contDiffOn_transition D hC hD).differentiableOn (by simp)
  have hc : ContinuousOn (deriv f) S :=
    (C.contDiffOn_transition D hC hD).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  have hmaps : ∀ a ∈ S, f a ∈ S := fun a ha =>
    D.height_mem _ (by rw [C.proj_point y hC a ha]; exact hD)
  have hne : ∀ a ∈ S, deriv f a ≠ 0 := fun a ha h0 => by
    have h1 := ((D.contDiffOn_transition C hD hC).differentiableOn (by simp) _
      (hmaps a ha)).differentiableAt (isOpen_Ioo.mem_nhds (hmaps a ha)) |>.hasDerivAt.comp a
        ((hd a ha).differentiableAt (isOpen_Ioo.mem_nhds ha)).hasDerivAt
    have h2 : HasDerivAt (D.transition C y ∘ f) 1 a :=
      (hasDerivAt_id a).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
        exact C.transition_transition D hC hD hb)
    have := h1.unique h2
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hf0 : f 0 = 0 := by
    simp only [hf, transition, C.point_zero hC hps, D.height_section y hD]
  have hsign : (∀ a ∈ S, 0 < deriv f a) ∨ ∀ a ∈ S, deriv f a < 0 := by
    rcases (hne 0 zero_mem).lt_or_gt with h | h
    · refine .inr fun a ha => lt_of_not_ge fun hle => ?_
      obtain ⟨b, hb, hb0⟩ := isPreconnected_Ioo.intermediate_value zero_mem ha hc
        ⟨h.le, hle⟩
      exact hne b hb hb0
    · refine .inl fun a ha => lt_of_not_ge fun hle => ?_
      obtain ⟨b, hb, hb0⟩ := isPreconnected_Ioo.intermediate_value ha zero_mem hc
        ⟨hle, h.le⟩
      exact hne b hb hb0
  rcases hsign with hs | hs
  · have hmono := strictMonoOn_of_deriv_pos (convex_Ioo _ _) hd.continuousOn
      fun a ha => hs a (interior_subset ha)
    refine ⟨1, fun a ha => by simpa using hs a ha, fun a ha h0 => ?_⟩
    rcases h0.lt_or_gt with h | h
    · have := hmono ha zero_mem h
      rw [hf0] at this
      rw [one_mul]
      exact mul_pos_of_neg_of_neg this h
    · have := hmono zero_mem ha h
      rw [hf0] at this
      rw [one_mul]
      exact mul_pos this h
  · have hmono := strictAntiOn_of_deriv_neg (convex_Ioo _ _) hd.continuousOn
      fun a ha => hs a (interior_subset ha)
    refine ⟨-1, fun a ha => by simpa using hs a ha, fun a ha h0 => ?_⟩
    rcases h0.lt_or_gt with h | h
    · have := hmono ha zero_mem h
      rw [hf0] at this
      nlinarith [mul_neg_of_pos_of_neg this h]
    · have := hmono zero_mem ha h
      rw [hf0] at this
      nlinarith [mul_neg_of_neg_of_pos this h]

end FibreChart

variable (I J) in
/-- Heights in the fibres over `U`: `map m h` is the point at height `h` in the fibre of `m`,
positive heights towards the side of `m`. -/
structure SideHeight (p : M → F) (s : F → M) (U : Set F) where
  /-- The point at a height towards the side of a point. -/
  map : M × ℝ → M
  proj_map : ∀ m h, p m ∈ U → m ≠ s (p m) → |h| < 1 → p (map (m, h)) = p m
  map_zero : ∀ m, p m ∈ U → m ≠ s (p m) → map (m, 0) = s (p m)
  contMDiffAt_map : ∀ m h, p m ∈ U → m ≠ s (p m) → |h| < 1 →
    ContMDiffAt (J.prod 𝓘(ℝ)) J ∞ map (m, h)
  map_congr : ∀ (C : FibreChart I J p s) m m' h, p m ∈ U → p m' = p m → p m ∈ C.dom →
    0 < C.height m * C.height m' → map (m', h) = map (m, h)
  deriv_pos : ∀ (C : FibreChart I J p s) m h, p m ∈ U → p m ∈ C.dom → C.height m ≠ 0 → |h| < 1 →
    0 < C.height m * deriv (fun k => C.height (map (m, k))) h

namespace SideHeight

variable {U : Set F}

/-- No height over the empty part. -/
def empty (p : M → F) (s : F → M) : SideHeight I J p s ∅ where
  map x := x.1
  proj_map _ _ h := absurd h id
  map_zero _ h := absurd h id
  contMDiffAt_map _ _ h := absurd h id
  map_congr _ _ _ _ h := absurd h id
  deriv_pos _ _ _ h := absurd h id

lemma differentiableAt_height (R : SideHeight I J p s U) (C : FibreChart I J p s)
    (hps : ∀ x, p (s x) = x) {m : M} {h : ℝ} (hU : p m ∈ U) (hC : p m ∈ C.dom)
    (hm : C.height m ≠ 0) (hh : |h| < 1) :
    DifferentiableAt ℝ (fun k => C.height (R.map (m, k))) h := by
  have hs : m ≠ s (p m) := fun e => hm ((C.height_eq_zero_iff hC hps).2 e)
  exact ((contMDiffAt_iff_contDiffAt.1 <| (C.contMDiffAt_height _
    (by show p (R.map (m, h)) ∈ C.dom; rw [R.proj_map m h hU hs hh]; exact hC)).comp h
    ((R.contMDiffAt_map m h hU hs hh).comp h
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt)).differentiableAt (by simp))

variable (R : SideHeight I J p s U) (C : FibreChart I J p s) (ρ : F → ℝ)

/-- The height in `C` after blending the side height with the linear one of `C`. -/
def blendHeight (m : M) (h : ℝ) : ℝ :=
  (1 - ρ (p m)) * C.height (R.map (m, h)) + ρ (p m) * (Real.sign (C.height m) * (h / 2))

open Classical in
/-- The blended side height. -/
def blendMap (x : M × ℝ) : M :=
  if p x.1 ∈ C.dom ∧ ρ (p x.1) ≠ 0 then C.point (p x.1, R.blendHeight C ρ x.1 x.2) else R.map x

variable {R C ρ} (hρ01 : ∀ x, ρ x ∈ Icc (0 : ℝ) 1) (hps : ∀ x, p (s x) = x)

include hρ01 in
lemma blendHeight_mem {m : M} {h : ℝ} (hm : p m ∈ U ∨ ρ (p m) = 1) (hC : p m ∈ C.dom)
    (hne : m ≠ s (p m)) (hh : |h| < 1) :
    R.blendHeight C ρ m h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  have hlin : Real.sign (C.height m) * (h / 2) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hh
    rcases Real.sign_apply_eq (C.height m) with e | e | e <;> rw [e] <;>
      constructor <;> linarith
  rcases hm with hm | hm
  · refine (convex_Ioo _ _) ?_ hlin (sub_nonneg.2 (hρ01 _).2) (hρ01 _).1 (sub_add_cancel _ _)
    exact C.height_mem _ (by rw [R.proj_map m h hm hne hh]; exact hC)
  · simpa [blendHeight, hm] using hlin

lemma blendMap_of_mem_dom {m : M} {h : ℝ} (hm : p m ∈ U ∨ ρ (p m) = 1) (hC : p m ∈ C.dom)
    (hne : m ≠ s (p m)) (hh : |h| < 1) :
    R.blendMap C ρ (m, h) = C.point (p m, R.blendHeight C ρ m h) := by
  by_cases h0 : ρ (p m) = 0
  · rw [blendMap, if_neg fun c => c.2 h0]
    rcases hm with hm | hm
    · have := R.proj_map m h hm hne hh
      simp only [blendHeight, h0, sub_zero, one_mul, zero_mul, add_zero]
      rw [← this, C.point_height _ (by rw [this]; exact hC)]
    · exact absurd (hm.symm.trans h0) one_ne_zero
  · exact if_pos ⟨hC, h0⟩

variable (hρs : tsupport ρ ⊆ C.dom) {W : Set F} (hW : ∀ x ∈ W, ρ x = 1)

include hρs hW in
lemma blend_cases {x : F} (hx : x ∈ U ∪ W) :
    (x ∈ C.dom ∧ (x ∈ U ∨ ρ x = 1)) ∨ x ∈ U ∧ x ∉ tsupport ρ := by
  by_cases hc : x ∈ tsupport ρ
  · exact .inl ⟨hρs hc, hx.imp_right (hW x)⟩
  · refine hx.elim (fun hU => .inr ⟨hU, hc⟩) fun hxW => absurd ?_ hc
    exact subset_closure (show ρ x ≠ 0 by rw [hW x hxW]; norm_num)

lemma blendMap_of_notMem {m : M} {h : ℝ} (hm : p m ∉ tsupport ρ) :
    R.blendMap C ρ (m, h) = R.map (m, h) :=
  if_neg fun c => c.2 (image_eq_zero_of_notMem_tsupport hm)

include hρ01 hρs hW

lemma proj_blendMap {m : M} {h : ℝ} (hm : p m ∈ U ∪ W) (hne : m ≠ s (p m)) (hh : |h| < 1) :
    p (R.blendMap C ρ (m, h)) = p m := by
  rcases blend_cases hρs hW hm with ⟨hC, hm'⟩ | ⟨hU, hc⟩
  · rw [blendMap_of_mem_dom hm' hC hne hh,
      C.proj_point _ hC _ (blendHeight_mem hρ01 hm' hC hne hh)]
  · rw [blendMap_of_notMem hc, R.proj_map m h hU hne hh]

include hps in
/-- Blending extends a side height to a further part of the surface. -/
theorem exists_blend [T2Space M] (hp : Continuous p) (hs : Continuous s) (hU : IsOpen U)
    (hW' : IsOpen W) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hpsm : ContMDiff J I ∞ p)
    (R : SideHeight I J p s U) :
    ∃ R' : SideHeight I J p s (U ∪ W), R'.map = R.blendMap C ρ := by
  refine ⟨⟨R.blendMap C ρ, fun m h hm hne hh => proj_blendMap hρ01 hρs hW hm hne hh,
    fun m hm hne => ?_, fun m h hm hne hh => ?_, fun D m m' h hm hp' hD hpos => ?_,
    fun D m h hm hD hDne hh => ?_⟩, rfl⟩
  · rcases blend_cases hρs hW hm with ⟨hC, hm'⟩ | ⟨hmU, hc⟩
    · rw [blendMap_of_mem_dom hm' hC hne (by norm_num), ← C.point_zero hC hps]
      congr 2
      rcases hm' with hm' | hm'
      · simp [blendHeight, R.map_zero m hm' hne, C.height_section _ hC]
      · simp [blendHeight, hm']
    · rw [blendMap_of_notMem hc, R.map_zero m hmU hne]
  · have hopen : IsOpen {x : M × ℝ | x.1 ≠ s (p x.1) ∧ |x.2| < 1} :=
      (isOpen_ne_fun continuous_fst (hs.comp (hp.comp continuous_fst))).inter
        (isOpen_lt continuous_snd.abs continuous_const)
    rcases blend_cases hρs hW hm with ⟨hC, -⟩ | ⟨hmU, hc⟩
    swap
    · refine (R.contMDiffAt_map m h hmU hne hh).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport ρ).isOpen_compl.preimage
        (hp.comp continuous_fst)).mem_nhds (show p (m, h).1 ∉ tsupport ρ from hc)] with x hx
      exact blendMap_of_notMem hx
    have hCn : ∀ᶠ x in 𝓝 ((m, h) : M × ℝ), p x.1 ∈ C.dom :=
      (hp.comp continuous_fst).continuousAt.preimage_mem_nhds (C.dom.isOpen.mem_nhds hC)
    have hfst : ContMDiffAt (J.prod 𝓘(ℝ)) J ∞ Prod.fst ((m, h) : M × ℝ) := contMDiffAt_fst
    have hsnd : ContMDiffAt (J.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ Prod.snd ((m, h) : M × ℝ) := contMDiffAt_snd
    have hC0 : C.height m ≠ 0 := fun e => hne ((C.height_eq_zero_iff hC hps).1 e)
    have hsgn : ∀ᶠ x in 𝓝 ((m, h) : M × ℝ),
        Real.sign (C.height x.1) = Real.sign (C.height m) := by
      have hc' : ContinuousAt (fun x : M × ℝ => C.height x.1) (m, h) :=
        (C.contMDiffAt_height m hC).continuousAt.comp_of_eq continuousAt_fst rfl
      rcases hC0.lt_or_gt with h' | h'
      · filter_upwards [hc'.eventually_lt_const h'] with x hx
        rw [Real.sign_of_neg hx, Real.sign_of_neg h']
      · filter_upwards [hc'.eventually_const_lt h'] with x hx
        rw [Real.sign_of_pos hx, Real.sign_of_pos h']
    rcases hm with hmU | hmW
    · have hUn : ∀ᶠ x in 𝓝 ((m, h) : M × ℝ), p x.1 ∈ U :=
        (hp.comp continuous_fst).continuousAt.preimage_mem_nhds (hU.mem_nhds hmU)
      have hb : ContMDiffAt (J.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun x : M × ℝ => (1 - ρ (p x.1)) * C.height (R.map x) +
            ρ (p x.1) * (Real.sign (C.height m) * (x.2 / 2))) (m, h) := by
        refine ((contMDiffAt_const.sub ((hρ.comp hpsm).contMDiffAt.comp _ hfst)).mul
          ((C.contMDiffAt_height _ ?_).comp _ (R.contMDiffAt_map m h hmU hne hh))).add
          (((hρ.comp hpsm).contMDiffAt.comp _ hfst).mul
            (contMDiffAt_const.mul (hsnd.div_const 2)))
        rw [R.proj_map m h hmU hne hh]; exact hC
      have hmem := blendHeight_mem (R := R) hρ01 (.inl hmU) hC hne hh
      refine ((C.contMDiffAt_point _ hC _ hmem).comp_of_eq
        ((hpsm.contMDiffAt.comp _ hfst).prodMk hb) rfl).congr_of_eventuallyEq ?_
      filter_upwards [hCn, hUn, hsgn, hopen.mem_nhds ⟨hne, hh⟩] with x h1 h2 h3 h4
      obtain ⟨x, k⟩ := x
      rw [blendMap_of_mem_dom (.inl h2) h1 h4.1 h4.2]
      simp only [Function.comp_apply, blendHeight]
      rw [h3]
    · have hWn : ∀ᶠ x in 𝓝 ((m, h) : M × ℝ), p x.1 ∈ W :=
        (hp.comp continuous_fst).continuousAt.preimage_mem_nhds (hW'.mem_nhds hmW)
      have hmem := blendHeight_mem (R := R) hρ01 (.inr (hW _ hmW)) hC hne hh
      have heq : R.blendHeight C ρ m h = Real.sign (C.height m) * (h / 2) := by
        simp [blendHeight, hW _ hmW]
      refine ((C.contMDiffAt_point _ hC _ (heq ▸ hmem)).comp_of_eq
        ((hpsm.contMDiffAt.comp _ hfst).prodMk
          (contMDiffAt_const.mul (hsnd.div_const 2))) rfl).congr_of_eventuallyEq ?_
      filter_upwards [hCn, hWn, hsgn, hopen.mem_nhds ⟨hne, hh⟩] with x h1 h2 h3 h4
      obtain ⟨x, k⟩ := x
      rw [blendMap_of_mem_dom (.inr (hW _ h2)) h1 h4.1 h4.2]
      simp only [Function.comp_apply, blendHeight, hW _ h2]
      rw [h3]
      simp
  · rcases blend_cases hρs hW hm with ⟨hC, hm'⟩ | ⟨hmU, hc⟩
    swap
    · rw [blendMap_of_notMem hc, blendMap_of_notMem (hp' ▸ hc),
        R.map_congr D m m' h hmU hp' hD hpos]
    have hC0 : C.height m' * C.height m > 0 := by
      obtain ⟨ε, -, hε⟩ := C.exists_transition_sign D hC hD hps
      have ha := C.height_mem m hC
      have hb : C.height m' ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := C.height_mem m' (hp' ▸ hC)
      have e1 : C.transition D (p m) (C.height m) = D.height m := by
        rw [FibreChart.transition, C.point_height m hC]
      have e2 : C.transition D (p m) (C.height m') = D.height m' := by
        rw [FibreChart.transition, ← hp', C.point_height m' (hp' ▸ hC)]
      have n1 : C.height m ≠ 0 := fun e => by
        have hz := (C.height_eq_zero_iff hC hps).1 e
        have : D.height m = 0 := (D.height_eq_zero_iff hD hps).2 hz
        simp [this] at hpos
      have n2 : C.height m' ≠ 0 := fun e => by
        have hz := (C.height_eq_zero_iff (hp' ▸ hC) hps).1 e
        have : D.height m' = 0 := (D.height_eq_zero_iff (hp' ▸ hD) hps).2 hz
        simp [this] at hpos
      have h1 := hε _ ha n1
      have h2 := hε _ hb n2
      rw [e1] at h1
      rw [e2] at h2
      by_contra hle
      nlinarith [mul_pos h1 h2, mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_self_nonneg ε) hpos.le) (not_lt.1 hle)]
    have hs' : Real.sign (C.height m') = Real.sign (C.height m) := by
      rcases lt_trichotomy (C.height m) 0 with h' | h' | h'
      · rw [Real.sign_of_neg h', Real.sign_of_neg]; nlinarith
      · simp [h'] at hC0
      · rw [Real.sign_of_pos h', Real.sign_of_pos]; nlinarith
    rcases hm' with hmU | hm1
    · by_cases h0 : ρ (p m) = 0
      · rw [blendMap, blendMap, if_neg (fun c => c.2 (by rw [hp']; exact h0)),
          if_neg (fun c => c.2 h0), R.map_congr D m m' h hmU hp' hD hpos]
      · rw [blendMap, blendMap, if_pos ⟨hp' ▸ hC, by rw [hp']; exact h0⟩, if_pos ⟨hC, h0⟩]
        simp only [blendHeight, hp', hs', R.map_congr D m m' h hmU hp' hD hpos]
    · rw [blendMap, blendMap, if_pos ⟨hp' ▸ hC, by rw [hp', hm1]; norm_num⟩,
        if_pos ⟨hC, by rw [hm1]; norm_num⟩]
      simp [blendHeight, hp', hm1, hs']
  · rcases blend_cases hρs hW hm with ⟨hC, hm'⟩ | ⟨hmU, hc⟩
    swap
    · simp only [blendMap_of_notMem hc]
      exact R.deriv_pos D m h hmU hD hDne hh
    have hne : m ≠ s (p m) := fun e => hDne ((D.height_eq_zero_iff hD hps).2 e)
    have hC0 : C.height m ≠ 0 := fun e => hne ((C.height_eq_zero_iff hC hps).1 e)
    obtain ⟨ε, hεd, hεh⟩ := C.exists_transition_sign D hC hD hps
    have hmem := blendHeight_mem (R := R) hρ01 hm' hC hne hh
    -- the derivative of the blended height
    obtain ⟨d, hd, hdpos⟩ : ∃ d, HasDerivAt (R.blendHeight C ρ m) d h ∧ 0 < C.height m * d := by
      have hlin : HasDerivAt (fun k : ℝ => Real.sign (C.height m) * (k / 2))
          (Real.sign (C.height m) * (1 / 2)) h :=
        ((hasDerivAt_id h).div_const 2).const_mul _
      have hpos : 0 < C.height m * (Real.sign (C.height m) * (1 / 2)) := by
        rcases hC0.lt_or_gt with h' | h'
        · rw [Real.sign_of_neg h']; linarith
        · rw [Real.sign_of_pos h']; linarith
      rcases hm' with hmU | hm1
      · refine ⟨_, ((R.differentiableAt_height C hps hmU hC hC0 hh).hasDerivAt.const_mul
          (1 - ρ (p m))).add (hlin.const_mul (ρ (p m))), ?_⟩
        have := R.deriv_pos C m h hmU hC hC0 hh
        obtain ⟨h1, h2⟩ := hρ01 (p m)
        rcases h1.eq_or_lt with e | e
        · rw [← e]; simpa using this
        · nlinarith [mul_pos e hpos, mul_nonneg (sub_nonneg.2 h2) this.le]
      · refine ⟨_, hlin.congr_of_eventuallyEq (.of_forall fun k => ?_), hpos⟩
        simp [blendHeight, hm1]
    have hT : HasDerivAt (C.transition D (p m))
        (deriv (C.transition D (p m)) (R.blendHeight C ρ m h)) (R.blendHeight C ρ m h) :=
      (((C.contDiffOn_transition D hC hD).differentiableOn (by simp) _ hmem).differentiableAt
        (isOpen_Ioo.mem_nhds hmem)).hasDerivAt
    have heq : (fun k => D.height (R.blendMap C ρ (m, k))) =ᶠ[𝓝 h]
        C.transition D (p m) ∘ R.blendHeight C ρ m := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hh] with k hk
      rw [blendMap_of_mem_dom hm' hC hne hk]
      rfl
    rw [((hT.comp h hd).congr_of_eventuallyEq heq).deriv]
    have e1 : C.transition D (p m) (C.height m) = D.height m := by
      rw [FibreChart.transition, C.point_height m hC]
    have h1 := hεh _ (C.height_mem m hC) hC0
    have h2 := hεd _ hmem
    rw [e1] at h1
    have hεε : 0 < ε * ε := mul_self_pos.2 fun e => by simp [e] at h1
    have hCC : 0 < C.height m * C.height m := mul_self_pos.2 hC0
    refine pos_of_mul_pos_left (b := C.height m * C.height m * (ε * ε))
      ?_ (mul_pos hCC hεε).le
    nlinarith [mul_pos (mul_pos h1 h2) hdpos]

end SideHeight

/-- Over a compact part of the surface there is a side height. -/
theorem IsIntervalBundleWithZeroSection.exists_sideHeight [FiniteDimensional ℝ E] [T2Space F]
    [IsManifold I ∞ F] [T2Space M] (h : IsIntervalBundleWithZeroSection I J p s) {K : Set F}
    (hK : IsCompact K) :
    ∃ U : Set F, IsOpen U ∧ K ⊆ U ∧ Nonempty (SideHeight I J p s U) := by
  classical
  have hch : ∀ b : F, ∃ (C : FibreChart I J p s) (ρ : F → ℝ), ContMDiff I 𝓘(ℝ) ∞ ρ ∧
      (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧ tsupport ρ ⊆ C.dom ∧ ∀ᶠ x in 𝓝 b, ρ x = 1 := fun b => by
    obtain ⟨C, hC⟩ := h.exists_fibreChart b
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) b).mem_iff.1
      (C.dom.isOpen.mem_nhds hC)
    exact ⟨C, f, f.contMDiff, fun x => ⟨f.nonneg, f.le_one⟩, hf, f.eventuallyEq_one⟩
  choose C ρ hρ hρ01 hρs hone using hch
  obtain ⟨hp, hs, hps, -⟩ := h
  let W : F → Set F := fun b => interior {x | ρ b x = 1}
  have hmem : ∀ b, b ∈ W b := fun b => mem_interior_iff_mem_nhds.2 (hone b)
  obtain ⟨all, hall⟩ := hK.elim_finite_subcover W (fun _ => isOpen_interior)
    fun x _ => mem_iUnion.2 ⟨x, hmem x⟩
  suffices key : ∀ part : Finset F, ∃ U : Set F, IsOpen U ∧ (⋃ b ∈ part, W b) ⊆ U ∧
      Nonempty (SideHeight I J p s U) by
    obtain ⟨U, hU, hsub, hR⟩ := key all
    exact ⟨U, hU, hall.trans hsub, hR⟩
  intro part
  induction part using Finset.induction_on with
  | empty => exact ⟨∅, isOpen_empty, by simp, ⟨SideHeight.empty p s⟩⟩
  | insert b part _ ih =>
    obtain ⟨U, hU, hsub, ⟨R⟩⟩ := ih
    refine ⟨U ∪ W b, hU.union isOpen_interior, ?_,
      (SideHeight.exists_blend (hρ01 b) hps (hρs b)
        (fun x hx => interior_subset (s := {x | ρ b x = 1}) hx)
        hp.continuous hs.continuous hU isOpen_interior (hρ b) hp R).nonempty⟩
    rw [Finset.set_biUnion_insert]
    exact union_subset subset_union_right (hsub.trans subset_union_left)

/-- Near a point a side height may be the half height of a chart there, whatever compact part of
the surface it is defined over. -/
theorem IsIntervalBundleWithZeroSection.exists_sideHeight_of_fibreChart [FiniteDimensional ℝ E]
    [T2Space F] [IsManifold I ∞ F] [T2Space M] (h : IsIntervalBundleWithZeroSection I J p s)
    (C : FibreChart I J p s) {b : F} (hb : b ∈ C.dom) :
    ∃ W : Set F, IsOpen W ∧ b ∈ W ∧ W ⊆ C.dom ∧ ∀ K : Set F, IsCompact K →
      ∃ U : Set F, K ⊆ U ∧ W ⊆ U ∧ ∃ R : SideHeight I J p s U, ∀ m a, p m ∈ W →
        m ≠ s (p m) → |a| < 1 →
          R.map (m, a) = C.point (p m, Real.sign (C.height m) * (a / 2)) := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) b).mem_iff.1
    (C.dom.isOpen.mem_nhds hb)
  have hone : ∀ x ∈ interior {x | f x = 1}, f x = 1 := fun x hx =>
    interior_subset (s := {x | f x = 1}) hx
  have hW : interior {x | f x = 1} ⊆ C.dom := fun x hx =>
    hf (subset_closure (show f x ≠ 0 by simp [hone x hx]))
  refine ⟨interior {x | f x = 1}, isOpen_interior,
    mem_interior_iff_mem_nhds.2 f.eventuallyEq_one, hW, fun K hK => ?_⟩
  obtain ⟨U, hU, hKU, ⟨R⟩⟩ := h.exists_sideHeight hK
  obtain ⟨hp, hs, hps, -⟩ := h
  obtain ⟨R', hR'⟩ := SideHeight.exists_blend (fun x => ⟨f.nonneg, f.le_one⟩) hps hf hone
    hp.continuous hs.continuous hU isOpen_interior f.contMDiff hp R
  refine ⟨_, hKU.trans subset_union_left, subset_union_right, R', fun m a hm hne ha => ?_⟩
  rw [hR', SideHeight.blendMap_of_mem_dom (.inr (hone _ hm)) (hW hm) hne ha]
  simp [SideHeight.blendHeight, hone _ hm]

end Canon
