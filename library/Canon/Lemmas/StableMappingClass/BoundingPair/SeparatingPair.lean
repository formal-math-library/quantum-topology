/-
The dual maps of two annuli whose cores separate together.
-/
import Canon.Lemmas.Surface.AnnulusDualMap
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Dual maps of a pair of annuli that separates

Let two disjoint annuli have cores neither of which separates, while the two together do.  Then
the complement of the cores has two components, each on one side of each core, and the dual maps
of the annuli have, up to sign, one class.

## Main results

* `StableMappingClass.exists_cls_eq_or_neg`: the classes agree up to sign.
-/

open Set Topology Surface AnnulusTwist Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [LocallyConnectedSpace X]

/-- The upper or the lower open half of the closed annulus. -/
private def half (s : Bool) : Set (Circle × Icc (0 : ℝ) 1) :=
  {p | if s then 1 / 2 < (p.2 : ℝ) else (p.2 : ℝ) < 1 / 2}

/-- A half of the annulus is preconnected. -/
private theorem isPreconnected_half (s : Bool) : IsPreconnected (half s) := by
  have : ∃ J : Set ℝ, J ⊆ Icc 0 1 ∧ IsPreconnected J ∧
      half s = univ ×ˢ (Subtype.val ⁻¹' J) := by
    cases s
    · refine ⟨Ico 0 (1 / 2), fun t ht => ⟨ht.1, by linarith [ht.2]⟩, isPreconnected_Ico, ?_⟩
      ext p
      simp [half, p.2.2.1]
    · refine ⟨Ioc (1 / 2) 1, fun t ht => ⟨by linarith [ht.1], ht.2⟩, isPreconnected_Ioc, ?_⟩
      ext p
      simp [half, p.2.2.2]
  obtain ⟨J, hJ, hJc, h⟩ := this
  rw [h]
  refine isPreconnected_univ.prod ?_
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hJ]

/-- A component of the complement of two cores contains a half of the annulus about the first,
when the second does not separate. -/
private theorem exists_half_subset {e : Circle × Icc (0 : ℝ) 1 → X} (he : IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p)) {K : Set X}
    (hK : IsClosed K) (hd : Disjoint (range e) K) (hKc : IsPreconnected Kᶜ) {x : X}
    (hx : x ∈ (e '' {p | (p.2 : ℝ) = 1 / 2} ∪ K)ᶜ) :
    ∃ s, e '' half s ⊆ connectedComponentIn (e '' {p | (p.2 : ℝ) = 1 / 2} ∪ K)ᶜ x := by
  set A := e '' {p | (p.2 : ℝ) = 1 / 2}
  set C := connectedComponentIn (A ∪ K)ᶜ x
  have hA : IsClosed A := ((isClosed_eq (continuous_subtype_val.comp continuous_snd)
    continuous_const).isCompact.image he.continuous).isClosed
  have hCU : C ⊆ (A ∪ K)ᶜ := connectedComponentIn_subset _ _
  have hCo : IsOpen C := (hA.union hK).isOpen_compl.connectedComponentIn
  -- the component comes near the first core
  obtain ⟨q, hq, hqA⟩ : ∃ q, q ∈ closure C ∧ q ∈ A := by
    by_contra h
    push Not at h
    have hsub : Kᶜ ∩ closure C ⊆ C := by
      rintro q ⟨hqK, hq⟩
      have hqU : q ∈ (A ∪ K)ᶜ := fun hm => hm.elim (h q hq) hqK
      have hp : IsPreconnected (insert q C) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert q C)
          (insert_subset hq subset_closure)
      exact hp.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn hx))
        (insert_subset hqU hCU) (mem_insert q C)
    have hall : Kᶜ ⊆ C := by
      intro y hy
      by_contra hyC
      obtain ⟨z, hz, hz1, hz2⟩ := hKc C (closure C)ᶜ hCo isClosed_closure.isOpen_compl
        (fun z hz => or_iff_not_imp_left.2 fun hzC hzc => hzC (hsub ⟨hz, hzc⟩))
        ⟨x, fun hxK => hx (Or.inr hxK), mem_connectedComponentIn hx⟩
        ⟨y, hy, fun hyc => hyC (hsub ⟨hy, hyc⟩)⟩
      exact hz2 (subset_closure hz1)
    have hmem : e (1, ⟨1 / 2, by norm_num⟩) ∈ A := ⟨_, rfl, rfl⟩
    exact hCU (hall (disjoint_left.1 hd (mem_range_self _))) (Or.inl hmem)
  obtain ⟨p, hp, rfl⟩ := hqA
  have hop : IsOpen (e '' {p | 1 / 4 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 3 / 4}) :=
    isOpen_image_annulus_band hsm hbij
      ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
      fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hp' : (p.2 : ℝ) = 1 / 2 := hp
  obtain ⟨_, ⟨r, -, rfl⟩, hrC⟩ := mem_closure_iff.1 hq _ hop
    ⟨p, ⟨by linarith, by linarith⟩, rfl⟩
  have hr : (r.2 : ℝ) ≠ 1 / 2 := fun h => hCU hrC (Or.inl ⟨r, h, rfl⟩)
  obtain ⟨s, hmem⟩ : ∃ s, r ∈ half s :=
    (lt_or_gt_of_ne hr).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  refine ⟨s, ?_⟩
  rw [show C = connectedComponentIn (A ∪ K)ᶜ (e r) from connectedComponentIn_eq hrC]
  refine ((isPreconnected_half s).image e he.continuous.continuousOn).subset_connectedComponentIn
      ⟨r, hmem, rfl⟩ ?_
  rintro _ ⟨p', hp', rfl⟩ (⟨p'', hp'', h⟩ | h)
  · obtain rfl := he.injective h
    cases s <;> simp [half, show (p''.2 : ℝ) = 1 / 2 from hp''] at hp'
  · exact disjoint_left.1 hd (mem_range_self _) h

omit [T2Space X] [LocallyConnectedSpace X] in
/-- A half of an annulus lies off the middle circle and off everything the annulus misses. -/
private theorem image_half_subset {e : Circle × Icc (0 : ℝ) 1 → X} (he : IsEmbedding e)
    {K : Set X} (hd : Disjoint (range e) K) (s : Bool) :
    e '' half s ⊆ (e '' {p | (p.2 : ℝ) = 1 / 2} ∪ K)ᶜ := by
  rintro _ ⟨p, hp, rfl⟩ (⟨q, hq, h⟩ | h)
  · obtain rfl := he.injective h
    cases s <;> simp [half, show (q.2 : ℝ) = 1 / 2 from hq] at hp
  · exact disjoint_left.1 hd (mem_range_self p) h

/-- Both halves of the annulus are nonempty. -/
private theorem nonempty_half (s : Bool) : (half s).Nonempty := by
  cases s
  · exact ⟨(1, ⟨0, by norm_num⟩), by norm_num [half]⟩
  · exact ⟨(1, ⟨1, by norm_num⟩), by norm_num [half]⟩

omit [LocallyConnectedSpace X] in
/-- The middle circle of an annulus is closed. -/
private theorem isClosed_middle {e : Circle × Icc (0 : ℝ) 1 → X} (he : IsEmbedding e) :
    IsClosed (e '' {p | (p.2 : ℝ) = 1 / 2}) :=
  ((isClosed_eq (continuous_subtype_val.comp continuous_snd)
    continuous_const).isCompact.image he.continuous).isClosed

/-- **The two sides of a separating pair of cores.**  One side of each core lies in the one and the
other side in the other; `flip` records whether the numbering is changed. -/
private theorem exists_sides {eA eB : Circle × Icc (0 : ℝ) 1 → X}
    (hA : IsEmbedding eA) (hAsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ eA)
    (hAbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I eA p))
    (hB : IsEmbedding eB) (hBsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ eB)
    (hBbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I eB p))
    (hd : Disjoint (range eA) (range eB))
    (ha : IsPreconnected (eA '' {p | (p.2 : ℝ) = 1 / 2})ᶜ)
    (hb : IsPreconnected (eB '' {p | (p.2 : ℝ) = 1 / 2})ᶜ)
    (hab : ¬ IsPreconnected
      (eA '' {p | (p.2 : ℝ) = 1 / 2} ∪ eB '' {p | (p.2 : ℝ) = 1 / 2})ᶜ) :
    ∃ (W : Bool → Set X) (flip : Bool), (∀ s, IsOpen (W s)) ∧ Disjoint (W true) (W false) ∧
      (∀ x ∈ (eA '' {p | (p.2 : ℝ) = 1 / 2} ∪ eB '' {p | (p.2 : ℝ) = 1 / 2})ᶜ, ∃ s, x ∈ W s) ∧
      (∀ s, eA '' half s ⊆ W s) ∧ ∀ s, eB '' half s ⊆ W (xor s flip) := by
  set A := eA '' {p | (p.2 : ℝ) = 1 / 2}
  set B := eB '' {p | (p.2 : ℝ) = 1 / 2}
  set U := (A ∪ B)ᶜ with hU
  have hdA : Disjoint (range eA) B := hd.mono_right (image_subset_range _ _)
  have hdB : Disjoint (range eB) A := hd.symm.mono_right (image_subset_range _ _)
  choose r hr using nonempty_half
  let W : Bool → Set X := fun s => connectedComponentIn U (eA (r s))
  have hAW : ∀ s, eA '' half s ⊆ W s := fun s =>
    ((isPreconnected_half s).image eA hA.continuous.continuousOn).subset_connectedComponentIn
      ⟨_, hr s, rfl⟩ (image_half_subset hA hdA s)
  have hcomp : ∀ x ∈ U, ∃ s, x ∈ W s := fun x hx => by
    obtain ⟨s, hs⟩ := exists_half_subset hA hAsm hAbij (isClosed_middle hB) hdA hb hx
    refine ⟨s, ?_⟩
    change x ∈ connectedComponentIn U (eA (r s))
    rw [← connectedComponentIn_eq (hs ⟨_, hr s, rfl⟩)]
    exact mem_connectedComponentIn hx
  have hsub : ∀ {t}, (∀ x ∈ U, x ∈ W t) → False := fun {t} h => hab <| by
    rw [show U = W t from Subset.antisymm h (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  have hWd : Disjoint (W true) (W false) := by
    refine disjoint_left.2 fun x hs ht => hsub (t := true) fun y hy => ?_
    obtain ⟨s, hs'⟩ := hcomp y hy
    have h : W true = W false :=
      (connectedComponentIn_eq hs).trans (connectedComponentIn_eq ht).symm
    cases s
    · exact h ▸ hs'
    · exact hs'
  have hBU : ∀ s, eB '' half s ⊆ U := fun s =>
    (image_half_subset hB hdB s).trans (by rw [hU, union_comm])
  have hBW : ∀ s, ∃ t, eB '' half s ⊆ W t := fun s => by
    obtain ⟨t, ht⟩ := hcomp _ (hBU s ⟨_, hr s, rfl⟩)
    refine ⟨t, ?_⟩
    change eB '' half s ⊆ connectedComponentIn U (eA (r t))
    rw [connectedComponentIn_eq ht]
    exact ((isPreconnected_half s).image eB hB.continuous.continuousOn).subset_connectedComponentIn
      ⟨_, hr s, rfl⟩ (hBU s)
  choose σ hσ using hBW
  have hσne : σ true ≠ σ false := fun h => hsub (t := σ true) fun x hx => by
    obtain ⟨s, hs⟩ := exists_half_subset hB hBsm hBbij (isClosed_middle hA) hdB ha (K := A)
      (x := x) (by rw [union_comm]; exact hx)
    have h1 : eB (r s) ∈ connectedComponentIn U x := by
      rw [hU, union_comm]
      exact hs ⟨_, hr s, rfl⟩
    have h2 : eB (r s) ∈ W (σ true) := by
      have := hσ s ⟨_, hr s, rfl⟩
      cases s
      · rwa [← h] at this
      · exact this
    change x ∈ connectedComponentIn U _
    rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn hx
  refine ⟨W, !σ true, fun s => ((isClosed_middle hA).union
    (isClosed_middle hB)).isOpen_compl.connectedComponentIn, hWd, hcomp, hAW, fun s => ?_⟩
  convert hσ s using 2
  cases s <;> cases htr : σ true <;> cases hfa : σ false <;> simp_all

omit [LocallyConnectedSpace X] in
/-- A function which is the profile, perhaps turned over, along the second annulus, the profile
along the first, and the number of the side elsewhere is continuous: it exists. -/
private theorem exists_height {eA eB : Circle × Icc (0 : ℝ) 1 → X}
    (hA : IsEmbedding eA) (hAsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ eA)
    (hAbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I eA p))
    (hB : IsEmbedding eB) (hBsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ eB)
    (hBbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I eB p))
    (hd : Disjoint (range eA) (range eB)) {W : Bool → Set X} {flip : Bool}
    (hWo : ∀ s, IsOpen (W s)) (hWd : Disjoint (W true) (W false))
    (hcomp : ∀ x ∈ (eA '' {p | (p.2 : ℝ) = 1 / 2} ∪ eB '' {p | (p.2 : ℝ) = 1 / 2})ᶜ,
      ∃ s, x ∈ W s)
    (hAW : ∀ s, eA '' half s ⊆ W s) (hBW : ∀ s, eB '' half s ⊆ W (xor s flip)) :
    ∃ h : C(X, ℝ), (∀ p, h (eA p) = profile p.2) ∧
      (∀ p, h (eB p) = if flip then 1 - profile p.2 else profile p.2) ∧
      ∀ x, x ∉ range eA → x ∉ range eB → h x = 0 ∨ h x = 1 := by
  classical
  let M : Set (Circle × Icc (0 : ℝ) 1) := {p | 1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3}
  let φ : ℝ → ℝ := fun t => if flip then 1 - profile t else profile t
  let h : X → ℝ := fun x =>
    if hx : x ∈ range eA then profile hx.choose.2
    else if hx' : x ∈ range eB then φ hx'.choose.2
    else if x ∈ W true then 1 else 0
  have hhA : ∀ p, h (eA p) = profile p.2 := fun p => by
    have hx : eA p ∈ range eA := mem_range_self p
    simp only [h, dif_pos hx, hA.injective hx.choose_spec]
  have hhB : ∀ p, h (eB p) = φ p.2 := fun p => by
    have hx : eB p ∈ range eB := mem_range_self p
    simp only [h, dif_neg (disjoint_right.1 hd hx), dif_pos hx, hB.injective hx.choose_spec]
  have hone : ∀ {x s t}, x ∈ W s → x ∈ W t → s = t := fun {x s t} hs ht => by
    cases s <;> cases t <;> first
      | rfl
      | exact absurd ht (disjoint_left.1 hWd hs)
      | exact absurd hs (disjoint_left.1 hWd ht)
  have hends : ∀ p : Circle × Icc (0 : ℝ) 1, p ∉ M →
      ∃ s, p ∈ half s ∧ profile p.2 = if s then 1 else 0 := fun p hp => by
    rcases lt_or_ge (p.2 : ℝ) (1 / 3) with hl | hl
    · exact ⟨false, show (p.2 : ℝ) < 1 / 2 by linarith, profile_of_le hl.le⟩
    · have hl' : 2 / 3 < (p.2 : ℝ) := not_le.1 fun hl' => hp ⟨hl, hl'⟩
      exact ⟨true, show 1 / 2 < (p.2 : ℝ) by linarith, profile_of_ge hl'.le⟩
  have hhW : ∀ {x}, x ∉ eA '' M → x ∉ eB '' M → ∀ {s}, x ∈ W s →
      h x = if s then 1 else 0 := by
    intro x h1 h2 s hs
    by_cases hxA : x ∈ range eA
    · obtain ⟨p, rfl⟩ := hxA
      obtain ⟨t, ht, hpt⟩ := hends p fun hp => h1 ⟨p, hp, rfl⟩
      rw [hhA, hpt, hone hs (hAW t ⟨p, ht, rfl⟩)]
    by_cases hxB : x ∈ range eB
    · obtain ⟨p, rfl⟩ := hxB
      obtain ⟨t, ht, hpt⟩ := hends p fun hp => h2 ⟨p, hp, rfl⟩
      rw [hhB, hone hs (hBW t ⟨p, ht, rfl⟩)]
      simp only [φ, hpt]
      cases t <;> cases flip <;> simp
    simp only [h, dif_neg hxA, dif_neg hxB]
    cases s
    · rw [if_neg fun ht => Bool.false_ne_true (hone hs ht)]
      rfl
    · rw [if_pos hs]
      rfl
  have hband : ∀ {e : Circle × Icc (0 : ℝ) 1 → X}, IsEmbedding e →
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e →
      (∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p)) → ∀ ψ : ℝ → ℝ,
      Continuous ψ → (∀ p, h (e p) = ψ p.2) → ∀ p ∈ M, ContinuousAt h (e p) := by
    intro e he hsm hbij ψ hψ hψe p hp
    have hop : IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) :=
      isOpen_image_annulus_band hsm hbij
        ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
        fun p hp => hp
    refine ContinuousWithinAt.continuousAt (s := range e) ?_
      (Filter.mem_of_superset (hop.mem_nhds ⟨p, ⟨by linarith [hp.1], by linarith [hp.2]⟩, rfl⟩)
        (image_subset_range _ _))
    refine ContinuousOn.continuousWithinAt ?_ (mem_range_self p)
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((hψ.comp (continuous_subtype_val.comp continuous_snd)).comp
      he.toHomeomorph.symm.continuous).congr fun x => ?_
    obtain ⟨_, q, rfl⟩ := x
    rw [Set.domRestrict_apply, hψe]
    exact congrArg (fun r : Circle × Icc (0 : ℝ) 1 => ψ r.2) (he.toHomeomorph.symm_apply_apply q)
  have hcl : ∀ {e : Circle × Icc (0 : ℝ) 1 → X}, IsEmbedding e → IsClosed (e '' M) := fun he =>
    (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd)
        continuous_const)).isCompact.image he.continuous).isClosed
  have hφ : Continuous φ := by
    cases flip
    · exact contDiff_profile.continuous.congr fun t => by simp [φ]
    · exact ((continuous_const (y := (1 : ℝ))).sub contDiff_profile.continuous).congr fun t => by
        simp [φ]
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun x => by
    by_cases h1 : x ∈ eA '' M
    · obtain ⟨p, hp, rfl⟩ := h1
      exact hband hA hAsm hAbij _ contDiff_profile.continuous hhA p hp
    by_cases h2 : x ∈ eB '' M
    · obtain ⟨p, hp, rfl⟩ := h2
      exact hband hB hBsm hBbij φ hφ hhB p hp
    have hmid : ∀ p : Circle × Icc (0 : ℝ) 1, (p.2 : ℝ) = 1 / 2 → p ∈ M := fun p hp =>
      ⟨by linarith, by linarith⟩
    obtain ⟨s, hs⟩ := hcomp x fun hx => hx.elim (fun hx => h1 (image_mono hmid hx))
      fun hx => h2 (image_mono hmid hx)
    refine ((continuousAt_const (y := if s then (1 : ℝ) else 0))).congr ?_
    filter_upwards [(((hWo s).inter (hcl hA).isOpen_compl).inter (hcl hB).isOpen_compl).mem_nhds
      ⟨⟨hs, h1⟩, h2⟩] with y hy
    exact (hhW hy.1.2 hy.2 hy.1.1).symm
  refine ⟨⟨h, hcont⟩, hhA, hhB, fun x hxA hxB => ?_⟩
  simp only [ContinuousMap.coe_mk, h, dif_neg hxA, dif_neg hxB]
  split <;> simp

/-- **The dual maps of a separating pair of annuli.**  If the cores of two disjoint annuli
separate together and neither alone, the classes of the dual maps are equal or opposite. -/
theorem exists_cls_eq_or_neg {eA eB : Circle × Icc (0 : ℝ) 1 → X}
    (hA : IsEmbedding eA) (hAsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ eA)
    (hAbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I eA p))
    (hB : IsEmbedding eB) (hBsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ eB)
    (hBbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I eB p))
    (hd : Disjoint (range eA) (range eB))
    (ha : IsPreconnected (eA '' {p | (p.2 : ℝ) = 1 / 2})ᶜ)
    (hb : IsPreconnected (eB '' {p | (p.2 : ℝ) = 1 / 2})ᶜ)
    (hab : ¬ IsPreconnected
      (eA '' {p | (p.2 : ℝ) = 1 / 2} ∪ eB '' {p | (p.2 : ℝ) = 1 / 2})ᶜ)
    {dA dB : C(X, Circle)}
    (hdA : ∀ p, dA (eA p) = Circle.exp (2 * Real.pi * profile p.2))
    (hdAo : ∀ x, x ∉ range eA → dA x = 1)
    (hdB : ∀ p, dB (eB p) = Circle.exp (2 * Real.pi * profile p.2))
    (hdBo : ∀ x, x ∉ range eB → dB x = 1) :
    cls dB = cls dA ∨ cls dB = -cls dA := by
  obtain ⟨W, flip, hWo, hWd, hcomp, hAW, hBW⟩ :=
    exists_sides hA hAsm hAbij hB hBsm hBbij hd ha hb hab
  obtain ⟨h, hhA, hhB, hho⟩ :=
    exists_height hA hAsm hAbij hB hBsm hBbij hd hWo hWd hcomp hAW hBW
  let k : ℤ := if flip then -1 else 1
  have hnull : IsNull (dA * dB ^ k) := by
    refine ⟨⟨fun x => 2 * Real.pi * h x, continuous_const.mul h.continuous⟩, fun x => ?_⟩
    change dA x * dB x ^ k = Circle.exp (2 * Real.pi * h x)
    by_cases hxA : x ∈ range eA
    · obtain ⟨p, rfl⟩ := hxA
      rw [hdA, hdBo _ (disjoint_left.1 hd (mem_range_self p)), one_zpow, mul_one, hhA]
    by_cases hxB : x ∈ range eB
    · obtain ⟨p, rfl⟩ := hxB
      rw [hdAo _ hxA, hdB, one_mul, hhB]
      cases flip
      · simp [k]
      · simp [k, mul_sub, Circle.exp_sub]
    rw [hdAo _ hxA, hdBo _ hxB, one_zpow, one_mul]
    rcases hho x hxA hxB with hx | hx <;> simp [hx]
  have hsum : cls dA + k • cls dB = 0 := by
    rw [← cls_zsmul, ← cls_mul]; exact cls_eq_zero_iff.2 hnull
  cases flip
  · right
    simp only [k, Bool.false_eq_true, if_false, one_smul] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  · left
    simp only [k, if_true, neg_smul, one_smul] at hsum
    exact (add_neg_eq_zero.1 hsum).symm

end StableMappingClass
