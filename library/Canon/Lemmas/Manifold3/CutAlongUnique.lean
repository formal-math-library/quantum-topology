/-
The manifold cut along a surface does not depend on the product neighbourhood.
-/
import Canon.Manifold3.CutAlong
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Uniqueness of the cut manifold

Let `S` be a locally connected subset of a compact Hausdorff space `M`.  Collapsing the band of a
product neighbourhood of `S` maps `M` cut along `S` onto `M`, one to one over the complement of
`S` and two to one over `S`.  Two such collapses are matched by the closure of their fibred
product over the complement of `S`, which is the graph of a homeomorphism: near a point of either
copy of `S` the cut manifold lies on one side of the other product neighbourhood.

## Main results

* `Manifold3.IsCutAlong.nonempty_homeomorph`: any two results of cutting `M` along `S` are
  homeomorphic.
-/

open Set Topology Filter

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- The monotone map of the line which collapses `[-1, 1]` to `0` and fixes `|t| ≥ 2`. -/
noncomputable def collapseLine (t : ℝ) : ℝ :=
  max (min (2 * (t - 1)) t) 0 + min (max (2 * (t + 1)) t) 0

theorem collapseLine_of_one_le {t : ℝ} (h : 1 ≤ t) :
    collapseLine t = min (2 * (t - 1)) t := by
  rw [collapseLine, max_eq_left (le_min (by linarith) (by linarith)),
    min_eq_right (le_max_of_le_left (by linarith)), add_zero]

theorem collapseLine_of_le_neg_one {t : ℝ} (h : t ≤ -1) :
    collapseLine t = max (2 * (t + 1)) t := by
  rw [collapseLine, max_eq_right (min_le_of_left_le (by linarith)),
    min_eq_left (max_le (by linarith) (by linarith)), zero_add]

theorem collapseLine_of_two_le_abs {t : ℝ} (h : 2 ≤ |t|) : collapseLine t = t := by
  rcases le_abs.1 h with h | h
  · rw [collapseLine_of_one_le (by linarith), min_eq_right (by linarith)]
  · rw [collapseLine_of_le_neg_one (by linarith), max_eq_right (by linarith)]

theorem collapseLine_of_abs_le_one {t : ℝ} (h : |t| ≤ 1) : collapseLine t = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [collapseLine, max_eq_right (min_le_of_left_le (by linarith)),
    min_eq_right (le_max_of_le_left (by linarith)), add_zero]

theorem collapseLine_eq_zero_iff {t : ℝ} : collapseLine t = 0 ↔ |t| ≤ 1 := by
  refine ⟨fun h => ?_, collapseLine_of_abs_le_one⟩
  by_contra hlt
  rcases lt_abs.1 (not_le.1 hlt) with h1 | h1
  · rw [collapseLine_of_one_le h1.le] at h
    linarith [lt_min (show 0 < 2 * (t - 1) by linarith) (show 0 < t by linarith)]
  · rw [collapseLine_of_le_neg_one (by linarith)] at h
    linarith [max_lt (show 2 * (t + 1) < 0 by linarith) (show t < 0 by linarith)]

/-- On `|t| ≥ 1` the collapse keeps signs. -/
theorem mul_collapseLine_pos {t : ℝ} (h : 1 < |t|) : 0 < t * collapseLine t := by
  rcases lt_abs.1 h with h1 | h1
  · rw [collapseLine_of_one_le h1.le]
    exact mul_pos (by linarith) (lt_min (by linarith) (by linarith))
  · rw [collapseLine_of_le_neg_one (by linarith)]
    exact mul_pos_of_neg_of_neg (by linarith) (max_lt (by linarith) (by linarith))

/-- Off the band the collapse is injective. -/
theorem collapseLine_injOn : InjOn collapseLine {t | 1 < |t|} := by
  intro a ha b hb hab
  have hsign := mul_collapseLine_pos ha
  have hsign' := mul_collapseLine_pos hb
  rw [hab] at hsign
  rcases lt_abs.1 (show 1 < |a| from ha) with ha' | ha' <;>
    rcases lt_abs.1 (show 1 < |b| from hb) with hb' | hb'
  · rw [collapseLine_of_one_le ha'.le, collapseLine_of_one_le hb'.le] at hab
    rcases le_total (2 * (a - 1)) a with h | h <;> rcases le_total (2 * (b - 1)) b with h' | h' <;>
      simp only [min_eq_left, min_eq_right, h, h'] at hab <;> linarith
  · nlinarith
  · nlinarith
  · rw [collapseLine_of_le_neg_one (by linarith), collapseLine_of_le_neg_one (by linarith)] at hab
    rcases le_total (2 * (a + 1)) a with h | h <;> rcases le_total (2 * (b + 1)) b with h' | h' <;>
      simp only [max_eq_left, max_eq_right, h, h'] at hab <;> linarith

/-- Every value other than zero is taken off the band. -/
theorem exists_collapseLine_eq {u : ℝ} (hu : u ≠ 0) : ∃ t, 1 < |t| ∧ collapseLine t = u := by
  rcases lt_or_gt_of_ne hu with h | h
  · rcases le_total u (-2) with h' | h'
    · exact ⟨u, lt_abs.2 (Or.inr (by linarith)),
        collapseLine_of_two_le_abs (le_abs.2 (Or.inr (by linarith)))⟩
    · refine ⟨u / 2 - 1, lt_abs.2 (Or.inr (by linarith)), ?_⟩
      rw [collapseLine_of_le_neg_one (by linarith), max_eq_left (by linarith)]
      linarith
  · rcases le_total 2 u with h' | h'
    · exact ⟨u, lt_abs.2 (Or.inl (by linarith)),
        collapseLine_of_two_le_abs (le_abs.2 (Or.inl h'))⟩
    · refine ⟨u / 2 + 1, lt_abs.2 (Or.inl (by linarith)), ?_⟩
      rw [collapseLine_of_one_le (by linarith), min_eq_left (by linarith)]
      linarith

open Classical in
/-- The collapse of the band of the product neighbourhood `c` of `S` onto `S`. -/
noncomputable def collapseBand (c : S × ℝ → M) (y : M) : M :=
  if h : ∃ p, c p = y then c (h.choose.1, collapseLine h.choose.2) else y

variable {c : S × ℝ → M}

theorem collapseBand_apply (hc : IsOpenEmbedding c) (p : S × ℝ) :
    collapseBand c (c p) = c (p.1, collapseLine p.2) := by
  have h : ∃ q, c q = c p := ⟨p, rfl⟩
  rw [collapseBand, dif_pos h, hc.injective h.choose_spec]

omit [TopologicalSpace M] in
theorem collapseBand_of_notMem {y : M} (hy : y ∉ range c) : collapseBand c y = y :=
  dif_neg hy

/-- The collapse is continuous. -/
theorem continuous_collapseBand [T2Space M] [CompactSpace S] (hc : IsOpenEmbedding c) :
    Continuous (collapseBand c) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ range c
  · obtain ⟨p, rfl⟩ := hy
    rw [← hc.continuousAt_iff]
    have hcont : Continuous fun p : S × ℝ => c (p.1, collapseLine p.2) :=
      hc.continuous.comp (continuous_fst.prodMk
        ((by unfold collapseLine; fun_prop : Continuous collapseLine).comp continuous_snd))
    exact hcont.continuousAt.congr (Eventually.of_forall fun q => (collapseBand_apply hc q).symm)
  · have hK : IsClosed (c '' (univ ×ˢ Icc (-2 : ℝ) 2)) :=
      ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
    have hyK : y ∈ (c '' (univ ×ˢ Icc (-2 : ℝ) 2))ᶜ := fun h => hy (image_subset_range _ _ h)
    refine continuousAt_id.congr (Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hyK)
      fun z hz => ?_)
    by_cases hzr : z ∈ range c
    · obtain ⟨p, rfl⟩ := hzr
      rw [collapseBand_apply hc, collapseLine_of_two_le_abs]
      · rfl
      · by_contra hlt
        obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hlt)
        exact hz ⟨p, ⟨mem_univ _, h1.le, h2.le⟩, rfl⟩
    · exact (collapseBand_of_notMem hzr).symm

/-- The collapse sends exactly the band to `S`. -/
theorem collapseBand_mem_iff (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x) {y : M} :
    collapseBand c y ∈ S ↔ ∃ p : S × ℝ, |p.2| ≤ 1 ∧ c p = y := by
  constructor
  · intro h
    by_cases hy : y ∈ range c
    · obtain ⟨p, rfl⟩ := hy
      rw [collapseBand_apply hc] at h
      refine ⟨p, collapseLine_eq_zero_iff.1 ?_, rfl⟩
      exact (congrArg Prod.snd (hc.injective (h0 ⟨_, h⟩)) :).symm
    · rw [collapseBand_of_notMem hy] at h
      exact absurd ⟨_, h0 ⟨y, h⟩⟩ hy
  · rintro ⟨p, hp, rfl⟩
    rw [collapseBand_apply hc, collapseLine_of_abs_le_one hp, h0]
    exact p.1.2

omit [TopologicalSpace M] in
/-- A point of the cut manifold in the range of `c` has `|t| ≥ 1`. -/
theorem one_le_abs_of_mem {p : S × ℝ}
    (h : c p ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) : 1 ≤ |p.2| := by
  by_contra hlt
  exact h ⟨p, abs_lt.1 (not_le.1 hlt), rfl⟩

/-- Over the complement of `S` the collapse is injective on the cut manifold. -/
theorem collapseBand_inj (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x) {y z : M}
    (hy : collapseBand c y ∉ S) (hyz : collapseBand c y = collapseBand c z) : y = z := by
  have hz : collapseBand c z ∉ S := hyz ▸ hy
  rw [collapseBand_mem_iff hc h0] at hy hz
  by_cases hyr : y ∈ range c <;> by_cases hzr : z ∈ range c
  · obtain ⟨p, rfl⟩ := hyr
    obtain ⟨q, rfl⟩ := hzr
    rw [collapseBand_apply hc, collapseBand_apply hc] at hyz
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective hyz)
    have := collapseLine_injOn (show 1 < |p.2| from not_le.1 fun h => hy ⟨p, h, rfl⟩)
      (show 1 < |q.2| from not_le.1 fun h => hz ⟨q, h, rfl⟩) h2
    exact congrArg c (Prod.ext h1 this)
  · obtain ⟨p, rfl⟩ := hyr
    rw [collapseBand_apply hc, collapseBand_of_notMem hzr] at hyz
    exact absurd ⟨_, hyz⟩ hzr
  · obtain ⟨q, rfl⟩ := hzr
    rw [collapseBand_apply hc, collapseBand_of_notMem hyr] at hyz
    exact absurd ⟨_, hyz.symm⟩ hyr
  · rwa [collapseBand_of_notMem hyr, collapseBand_of_notMem hzr] at hyz

/-- Every point off `S` is the collapse of a point of the cut manifold. -/
theorem exists_collapseBand_eq (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x) {m : M}
    (hm : m ∉ S) :
    ∃ y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ, collapseBand c y = m := by
  by_cases hr : m ∈ range c
  · obtain ⟨⟨s, u⟩, rfl⟩ := hr
    obtain ⟨t, ht, htu⟩ := exists_collapseLine_eq (u := u) fun hu => hm (by
      rw [hu, h0]; exact s.2)
    refine ⟨c (s, t), fun ⟨q, hq, hqe⟩ => ?_, by rw [collapseBand_apply hc, htu]⟩
    rw [hc.injective hqe] at hq
    exact not_lt.2 (abs_lt.2 hq).le ht
  · exact ⟨m, fun h => hr (image_subset_range _ _ h), collapseBand_of_notMem hr⟩

variable {c' : S × ℝ → M}

/-- **Near a point of a copy of `S`, one cut manifold lies on one side of the other product
neighbourhood**: at most one point over it is a limit of the matching off `S`. -/
theorem side_unique [LocallyConnectedSpace S]
    (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x)
    (hc' : IsOpenEmbedding c') (h0' : ∀ x : S, c' (x, 0) = x) {s : S} {σ α β : ℝ} (hσ : |σ| = 1)
    (hα : |α| = 1) (hβ : |β| = 1)
    (hA : (c (s, σ), c' (s, α)) ∈ closure {q : M × M | q.1 ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∧
      collapseBand c q.1 = collapseBand c' q.2 ∧ collapseBand c q.1 ∉ S})
    (hB : (c (s, σ), c' (s, β)) ∈ closure {q : M × M | q.1 ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∧
      collapseBand c q.1 = collapseBand c' q.2 ∧ collapseBand c q.1 ∉ S}) : α = β := by
  -- a connected product piece inside the other neighbourhood
  have hopen : IsOpen (c ⁻¹' range c') := hc'.isOpen_range.preimage hc.continuous
  have hmem : ((s, 0) : S × ℝ) ∈ c ⁻¹' range c' := ⟨(s, 0), by rw [h0', h0]⟩
  obtain ⟨U, V, hU, hV, hsU, h0V, hUV⟩ := isOpen_prod_iff.1 hopen s 0 hmem
  obtain ⟨η, hη, hηV⟩ := Metric.isOpen_iff.1 hV 0 h0V
  set η' := min η 1 with hη'
  have hη'0 : 0 < η' := lt_min hη one_pos
  set N := connectedComponentIn U s
  have hN : IsOpen N := hU.connectedComponentIn
  have hsN : s ∈ N := mem_connectedComponentIn hsU
  let C : Set (S × ℝ) := N ×ˢ ((fun v => σ * v) '' Ioo 0 η')
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, one_mul]
  have hCsub : ∀ p ∈ C, c p ∈ range c' := by
    rintro ⟨n, u⟩ ⟨hn, v, hv, rfl⟩
    refine hUV ⟨connectedComponentIn_subset _ _ hn, hηV ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, hσ, one_mul, abs_of_pos hv.1]
    exact hv.2.trans_le (min_le_left _ _)
  -- the side function
  let e := hc'.isEmbedding.toHomeomorph
  let τ : C → ℝ := fun p => (e.symm ⟨c p, hCsub p p.2⟩).2
  have hτc : Continuous τ :=
    continuous_snd.comp (e.symm.continuous.comp
      ((hc.continuous.comp continuous_subtype_val).subtype_mk _))
  have hτe : ∀ p : C, c' ((e.symm ⟨c p, hCsub p p.2⟩).1, τ p) = c p := fun p =>
    congrArg Subtype.val (e.apply_symm_apply ⟨c p, hCsub p p.2⟩)
  have hτ0 : ∀ p : C, τ p ≠ 0 := by
    intro p hz
    obtain ⟨hn, v, hv, hvu⟩ := p.2
    have h := hτe p
    rw [hz, h0'] at h
    have h' := hc.injective (h.symm.trans (h0 _).symm : c p.1 = _)
    rw [Prod.ext_iff] at h'
    have hne : σ ≠ 0 := fun h => by simp [h] at hσ
    exact mul_ne_zero hne hv.1.ne' (hvu.trans h'.2)
  have hC : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_connectedComponentIn.prod
      (isPreconnected_Ioo.image _ (by fun_prop : Continuous fun v => σ * v).continuousOn))
  have hpre : IsPreconnected (range τ) := isPreconnected_range hτc
  -- both points are seen by the side function
  have key : ∀ γ : ℝ, |γ| = 1 → (c (s, σ), c' (s, γ)) ∈ closure {q : M × M |
      q.1 ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∧
      collapseBand c q.1 = collapseBand c' q.2 ∧ collapseBand c q.1 ∉ S} →
      ∃ p : C, 0 < γ * τ p := by
    intro γ hγ hcl
    have hγγ : γ * γ = 1 := by rw [← abs_mul_abs_self γ, hγ, one_mul]
    have hO : IsOpen ((c '' (N ×ˢ ((fun t : ℝ => σ * t) ⁻¹' Ioo (1 / 2) (1 + η' / 2)))) ×ˢ
        (c' '' ((univ : Set S) ×ˢ ((fun t : ℝ => γ * t) ⁻¹' Ioi 0)))) :=
      (hc.isOpenMap _ (hN.prod (isOpen_Ioo.preimage (by fun_prop)))).prod
        (hc'.isOpenMap _ (isOpen_univ.prod (isOpen_Ioi.preimage (by fun_prop))))
    obtain ⟨⟨y, y'⟩, ⟨⟨⟨n, t⟩, ⟨hn, ht⟩, rfl⟩, ⟨⟨n', t'⟩, ⟨-, ht'⟩, rfl⟩⟩, hyX, heq, hS⟩ :=
      mem_closure_iff.1 hcl _ hO ⟨⟨(s, σ), ⟨hsN, by simp [hσσ]; constructor <;> linarith⟩, rfl⟩,
        ⟨(s, γ), ⟨mem_univ _, by simp [hγγ]⟩, rfl⟩⟩
    simp only [collapseBand_apply hc, collapseBand_apply hc'] at heq hS
    have ht1 : 1 < σ * t := by
      have habs : |σ * t| = |t| := by rw [abs_mul, hσ, one_mul]
      rw [← abs_of_pos (show (0 : ℝ) < σ * t by linarith [ht.1]), habs]
      refine (one_le_abs_of_mem hyX).lt_of_ne fun h => hS ?_
      rw [collapseLine_of_abs_le_one h.symm.le, h0]
      exact n.2
    have hu : collapseLine t = σ * (2 * (σ * t - 1)) := by
      have hlt : σ * t < 2 := ht.2.trans_le (by linarith [min_le_right η 1, hη'])
      rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
      · rw [collapseLine_of_one_le (by linarith), min_eq_left (by linarith)]; ring
      · rw [collapseLine_of_le_neg_one (by linarith), max_eq_left (by linarith)]; ring
    have hp : ((n, collapseLine t) : S × ℝ) ∈ C :=
      ⟨hn, 2 * (σ * t - 1), ⟨by linarith, by linarith [ht.2]⟩, hu.symm⟩
    refine ⟨⟨_, hp⟩, ?_⟩
    have hτeq : τ ⟨_, hp⟩ = collapseLine t' :=
      (congrArg Prod.snd (hc'.injective ((hτe ⟨_, hp⟩).trans heq)) :)
    rw [hτeq]
    have hne : collapseLine t' ≠ 0 := fun h => hS (by rw [heq, h, h0']; exact n'.2)
    have h1 : 1 < |t'| := not_le.1 fun h => hne (collapseLine_of_abs_le_one h)
    have h2 := mul_collapseLine_pos h1
    rcases eq_or_eq_neg_of_abs_eq hγ with rfl | rfl <;>
      simp only [mem_preimage, mem_Ioi] at ht' <;>
      nlinarith
  obtain ⟨p, hp⟩ := key α hα hA
  obtain ⟨q, hq⟩ := key β hβ hB
  by_contra hne
  have hsign : τ p * τ q < 0 := by
    rcases eq_or_eq_neg_of_abs_eq hα with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq hβ with rfl | rfl
    · exact absurd rfl hne
    · nlinarith
    · nlinarith
    · exact absurd rfl hne
  have h0mem : (0 : ℝ) ∈ range τ := by
    rcases mul_neg_iff.1 hsign with ⟨hp0, hq0⟩ | ⟨hp0, hq0⟩
    · exact hpre.ordConnected.out ⟨q, rfl⟩ ⟨p, rfl⟩ ⟨hq0.le, hp0.le⟩
    · exact hpre.ordConnected.out ⟨p, rfl⟩ ⟨q, rfl⟩ ⟨hp0.le, hq0.le⟩
  obtain ⟨r, hr⟩ := h0mem
  exact hτ0 r hr

/-- The closure of the matching over the complement of `S` projects bijectively to the first cut
manifold. -/
theorem bijOn_fst_closure_matching [CompactSpace M] [T2Space M] [LocallyConnectedSpace S]
    [CompactSpace S] (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x)
    (hc' : IsOpenEmbedding c') (h0' : ∀ x : S, c' (x, 0) = x) :
    BijOn Prod.fst (closure {q : M × M | q.1 ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∧
      q.2 ∈ (c' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∧ collapseBand c q.1 = collapseBand c' q.2 ∧
      collapseBand c q.1 ∉ S}) (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
  set X := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  set X' := (c' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  have hXc : IsClosed X :=
    (hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have hXc' : IsClosed X' :=
    (hc'.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  set B : Set (M × M) := {q | q.1 ∈ X ∧ q.2 ∈ X' ∧ collapseBand c q.1 = collapseBand c' q.2 ∧
    collapseBand c q.1 ∉ S}
  set G := closure B
  have hP := continuous_collapseBand hc
  have hP' := continuous_collapseBand hc'
  have hG : ∀ q ∈ G, q.1 ∈ X ∧ q.2 ∈ X' ∧ collapseBand c q.1 = collapseBand c' q.2 := fun q hq =>
    closure_minimal (fun r hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩ : B ⊆ {r | r.1 ∈ X ∧ r.2 ∈ X' ∧
        collapseBand c r.1 = collapseBand c' r.2})
      ((hXc.preimage continuous_fst).inter ((hXc'.preimage continuous_snd).inter
        (isClosed_eq (hP.comp continuous_fst) (hP'.comp continuous_snd)))) hq
  -- a point over `S` is the end of an interval of the product neighbourhood
  have ends : ∀ {d : S × ℝ → M}, IsOpenEmbedding d → (∀ x : S, d (x, 0) = x) → ∀ {y : M},
      y ∈ (d '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ → collapseBand d y ∈ S →
      ∃ (s : S) (σ : ℝ), |σ| = 1 ∧ d (s, σ) = y ∧ collapseBand d y = s := by
    intro d hd hd0 y hy hyS
    obtain ⟨⟨s, σ⟩, hσ, rfl⟩ := (collapseBand_mem_iff hd hd0).1 hyS
    refine ⟨s, σ, le_antisymm hσ (one_le_abs_of_mem hy), rfl, ?_⟩
    rw [collapseBand_apply hd, collapseLine_of_abs_le_one hσ, hd0]
  -- bijectivity of the two projections
  refine ⟨fun q hq => (hG q hq).1, ?_, ?_⟩
  · rintro ⟨x, a⟩ ha ⟨_, b⟩ hb rfl
    obtain ⟨hx, haX, hae⟩ := hG _ ha
    obtain ⟨-, hbX, hbe⟩ := hG _ hb
    dsimp only at hx haX hae hbX hbe ⊢
    by_cases hS : collapseBand c x ∈ S
    · obtain ⟨s, σ, hσ, rfl, hs⟩ := ends hc h0 hx hS
      obtain ⟨s₁, α, hα, rfl, h1⟩ := ends hc' h0' haX (hae ▸ hS)
      obtain ⟨s₂, β, hβ, rfl, h2⟩ := ends hc' h0' hbX (hbe ▸ hS)
      obtain rfl : s₁ = s := Subtype.ext (h1.symm.trans (hae.symm.trans hs))
      obtain rfl : s₂ = s₁ := Subtype.ext (h2.symm.trans (hbe.symm.trans hs))
      have hsub : B ⊆ {q : M × M | q.1 ∈ X ∧ collapseBand c q.1 = collapseBand c' q.2 ∧
          collapseBand c q.1 ∉ S} := fun q hq => ⟨hq.1, hq.2.2.1, hq.2.2.2⟩
      rw [side_unique hc h0 hc' h0' hσ hα hβ (closure_mono hsub ha) (closure_mono hsub hb)]
    · rw [collapseBand_inj hc' h0' (hae ▸ hS) (hae.symm.trans hbe)]
  · have hcl : IsClosed (Prod.fst '' G) :=
      ((isClosed_closure (s := B)).isCompact.image continuous_fst).isClosed
    have hoff : {y ∈ X | collapseBand c y ∉ S} ⊆ Prod.fst '' G := by
      rintro y ⟨hy, hyS⟩
      obtain ⟨y', hy', he⟩ := exists_collapseBand_eq hc' h0' hyS
      exact ⟨(y, y'), subset_closure ⟨hy, hy', he.symm, hyS⟩, rfl⟩
    intro x hx
    by_cases hS : collapseBand c x ∈ S
    · obtain ⟨s, σ, hσ, rfl, -⟩ := ends hc h0 hx hS
      refine hcl.closure_subset_iff.2 hoff ?_
      have ht : Tendsto (fun v : ℝ => c (s, σ * (1 + v))) (𝓝[>] 0) (𝓝 (c (s, σ))) :=
        tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (hc.continuous.comp (by fun_prop))
          0 _ (by simp))
      refine mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun v hv => ?_)
      have h1 : 1 < |σ * (1 + v)| := by
        rw [abs_mul, hσ, one_mul, abs_of_pos (by linarith [show (0 : ℝ) < v from hv])]
        linarith [show (0 : ℝ) < v from hv]
      refine ⟨fun ⟨p, hp, he⟩ => ?_, fun hmem => ?_⟩
      · rw [hc.injective he] at hp
        exact h1.not_ge (abs_lt.2 hp).le
      · obtain ⟨p, hp, he⟩ := (collapseBand_mem_iff hc h0).1 hmem
        rw [hc.injective he] at hp
        exact h1.not_ge hp
    · exact hoff ⟨hx, hS⟩

/-- **The cut manifold is unique up to homeomorphism.**  For a compact Hausdorff space and a
locally connected surface, any two results of cutting along the surface are homeomorphic. -/
theorem IsCutAlong.nonempty_homeomorph [CompactSpace M] [T2Space M] [LocallyConnectedSpace S]
    {X X' : Set M} (h : IsCutAlong S X) (h' : IsCutAlong S X') : Nonempty (X ≃ₜ X') := by
  obtain ⟨c, hc, h0, -, rfl⟩ := h
  obtain ⟨c', hc', h0', hcl', rfl⟩ := h'
  -- `S` is closed, hence compact
  have hS : S = (c' '' {p | p.2 ≠ 0} ∪ (c' '' {p | p.2 ∈ Icc (-1 : ℝ) 1})ᶜ)ᶜ := by
    ext x
    constructor
    · rintro hx (⟨p, hp, he⟩ | h)
      · exact hp (congrArg Prod.snd (hc'.injective (he.trans (h0' ⟨x, hx⟩).symm)))
      · exact h ⟨(⟨x, hx⟩, 0), by norm_num, h0' ⟨x, hx⟩⟩
    · intro hx
      simp only [mem_compl_iff, mem_union, not_or, not_not] at hx
      obtain ⟨hx1, ⟨n, t⟩, -, rfl⟩ := hx
      rcases eq_or_ne t 0 with rfl | ht
      · rw [h0']; exact n.2
      · exact absurd ⟨_, ht, rfl⟩ hx1
  have hSc : IsClosed S := hS ▸ ((hc'.isOpenMap _
    (isOpen_ne.preimage continuous_snd)).union hcl'.isOpen_compl).isClosed_compl
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc.isCompact
  set X := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  set X' := (c' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  set B : Set (M × M) := {q | q.1 ∈ X ∧ q.2 ∈ X' ∧ collapseBand c q.1 = collapseBand c' q.2 ∧
    collapseBand c q.1 ∉ S} with hB
  have hfst : BijOn Prod.fst (closure B) X := bijOn_fst_closure_matching hc h0 hc' h0'
  have hswap : Homeomorph.prodComm M M '' closure B = closure {q : M × M | q.1 ∈ X' ∧ q.2 ∈ X ∧
      collapseBand c' q.1 = collapseBand c q.2 ∧ collapseBand c' q.1 ∉ S} := by
    rw [(Homeomorph.prodComm M M).image_closure]
    congr 1
    ext ⟨a, b⟩
    simp only [hB, Homeomorph.coe_prodComm, image_swap_eq_preimage_swap, mem_preimage,
      Prod.swap_prod_mk, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, h3 ▸ h4⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, h3 ▸ h4⟩⟩
  have hsnd : BijOn Prod.snd (closure B) X' := by
    have h := bijOn_fst_closure_matching hc' h0' hc h0
    rw [← hswap] at h
    exact h.comp (Homeomorph.prodComm M M).injective.injOn.bijOn_image
  have : CompactSpace (closure B) :=
    isCompact_iff_compactSpace.1 (isClosed_closure (s := B)).isCompact
  have c₁ : Continuous hfst.equiv := continuous_induced_rng.2
    (continuous_fst.comp continuous_subtype_val)
  have c₂ : Continuous hsnd.equiv := continuous_induced_rng.2
    (continuous_snd.comp continuous_subtype_val)
  exact ⟨c₁.homeoOfEquivCompactToT2.symm.trans c₂.homeoOfEquivCompactToT2⟩

end Manifold3
