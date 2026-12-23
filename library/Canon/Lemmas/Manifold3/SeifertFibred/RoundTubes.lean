import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.Topology.CircleFamily
import Mathlib.Topology.PartitionOfUnity

/-!
# Round tubes of a Seifert fibration

In the overlap of two open tubes of type `(0, 1)` the fibre coordinates differ by homeomorphisms of
the circle depending on the fibre. Each of them is lifted by a monotone map of the line, and the
signed variation of such a lift does not depend on its choice. Averaging these variations by a
partition of unity on the regular part gives a new coordinate on every fibre, for which all the
changes of tube are isometries.

* `Manifold3.SeifertFibration.IsTube.exists_transition`: the change of fibre coordinate.
* `Manifold3.SeifertFibration.IsTube.exists_variation`: its signed variation.
* `Manifold3.SeifertFibration.exists_round_tubes`: the round tubes.
-/

open Set Topology Function

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {φ φ' ψ : ℂ × Circle → M}

/-- The fibres of a tube of type `(0, 1)` are its vertical circles. -/
theorem SeifertFibration.IsTube.rel_iff_exists_eq (h : S.IsTube 0 1 φ) (a : ℂ × Circle) (x : M) :
    S.fibres.r (φ a) x ↔ ∃ u, x = φ (a.1, u) := by
  rw [h.rel_iff]
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨θ * a.2, by simp [tubeAct]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u / a.2, by simp [tubeAct]⟩

/-- A vertical circle of one tube that meets another lies in it. -/
theorem SeifertFibration.IsTube.mem_range_of_mem_range (hψ : S.IsTube 0 1 ψ)
    (hφ : S.IsTube 0 1 φ) {z : ℂ} {u : Circle} (h : φ (z, u) ∈ range ψ) (v : Circle) :
    φ (z, v) ∈ range ψ := by
  obtain ⟨b, hb⟩ := h
  exact hψ.mem_range b (by rw [hb]; exact (hφ.rel_iff_exists_eq _ _).2 ⟨v, rfl⟩)

/-- Over a family of fibres inside a second tube the fibre coordinate of the second tube is a
signed lift in that of the first. -/
theorem SeifertFibration.IsTube.exists_transition (hψ : S.IsTube 0 1 ψ) (hφ : S.IsTube 0 1 φ)
    {e : ℂ → ℂ} (he : Continuous e) (h : ∀ z, φ (e z, 1) ∈ range ψ) :
    ∃ (d : ℤ) (w : ℂ → ℂ) (l : ℂ × ℝ → ℝ), (d = 1 ∨ d = -1) ∧ Continuous l ∧
      (∀ z t, ψ (w z, Circle.exp (l (z, t))) = φ (e z, Circle.exp t)) ∧
      (∀ z t, l (z, t + 2 * Real.pi) = l (z, t) + d * (2 * Real.pi)) ∧
      ∀ z, StrictMono fun t => (d : ℝ) * l (z, t) := by
  have hmem : ∀ a : ℂ × Circle, φ (e a.1, a.2) ∈ range ψ :=
    fun a => hψ.mem_range_of_mem_range hφ (h a.1) a.2
  choose T hT using hmem
  have hTc : Continuous T := by
    refine hψ.isOpenEmbedding.isEmbedding.continuous_iff.2 ?_
    exact (hφ.isOpenEmbedding.continuous.comp ((he.comp continuous_fst).prodMk
      continuous_snd)).congr fun a => (hT a).symm
  have hfst : ∀ z u, (T (z, u)).1 = (T (z, 1)).1 := fun z u => by
    obtain ⟨v, hv⟩ := (hψ.rel_iff_exists_eq (T (z, 1)) (ψ (T (z, u)))).1 (by
      rw [hT, hT]
      exact (hφ.rel_iff_exists_eq _ _).2 ⟨u, rfl⟩)
    rw [hψ.isOpenEmbedding.injective hv]
  have hinj : ∀ z, Injective fun u => (T (z, u)).2 := fun z u v huv => by
    have h1 : T (z, u) = T (z, v) := Prod.ext ((hfst z u).trans (hfst z v).symm) huv
    have h2 := hT (z, u)
    rw [h1, hT] at h2
    exact (congrArg Prod.snd (hφ.isOpenEmbedding.injective h2)).symm
  obtain ⟨d, l, hd, hlc, hle, hlp, hlm⟩ :=
    Circle.exists_signed_liftFamily (g := fun a => (T a).2) hTc.snd hinj
  refine ⟨d, fun z => (T (z, 1)).1, l, hd, hlc, fun z t => ?_, hlp, hlm⟩
  simp only [hle]
  rw [← hfst z (Circle.exp t)]
  exact hT (z, Circle.exp t)

/-- The signed variation of a lift of a change of fibre coordinate does not depend on the lift:
it is an increasing map of the line fixing the origin and commuting with the period. -/
theorem SeifertFibration.IsTube.exists_variation (hψ : S.IsTube 0 1 ψ) (hφ : S.IsTube 0 1 φ)
    (z : ℂ) :
    ∃ G : ℝ → ℝ, StrictMono G ∧ G 0 = 0 ∧ (∀ t, G (t + 2 * Real.pi) = G t + 2 * Real.pi) ∧
      ∀ (w : ℂ) (d : ℤ) (l : ℝ → ℝ), Continuous l →
        (∀ t, l (t + 2 * Real.pi) = l t + d * (2 * Real.pi)) →
        (∀ t, ψ (w, Circle.exp (l t)) = φ (z, Circle.exp t)) →
        ∀ t, G t = d * (l t - l 0) := by
  by_cases h : φ (z, 1) ∈ range ψ
  · obtain ⟨d, w, l, hd, hlc, hle, hlp, hlm⟩ :=
      hψ.exists_transition hφ (continuous_const (y := z)) fun _ => h
    refine ⟨fun t => d * (l (0, t) - l (0, 0)), fun s t hst => ?_, by simp, fun t => ?_,
      fun w' d' l' hl' hlp' hle' t => ?_⟩
    · simpa [mul_sub] using hlm 0 hst
    · have h2 : (d : ℝ) * d = 1 := by rcases hd with rfl | rfl <;> norm_num
      simp only [hlp]
      linear_combination (2 * Real.pi) * h2
    · obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq_exp
        (hlc.comp (Continuous.prodMk_right 0)) hl' fun s => congrArg Prod.snd
          (hψ.isOpenEmbedding.injective ((hle 0 s).trans (hle' s).symm))
      simp only [comp_apply] at hm
      have hdd : d = d' := by
        have h1 := hlp 0 0
        rw [hm, hm, hlp'] at h1
        exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0)
          (by linarith : (d : ℝ) * (2 * Real.pi) = d' * (2 * Real.pi))
      subst hdd
      simp only [hm]
      ring
  · refine ⟨id, strictMono_id, rfl, fun t => rfl, fun w d l _ _ hle => absurd ?_ h⟩
    exact ⟨(w, Circle.exp (l 0)), by simpa using hle 0⟩

/-- Along a change from one tube to another on a fibre inside a third, the variations transform
by the lift of the change, with its sign. -/
theorem SeifertFibration.IsTube.variation_comp (hψ : S.IsTube 0 1 ψ) (hφ' : S.IsTube 0 1 φ')
    {z w : ℂ} {d : ℤ} {L : ℝ → ℝ} (hd : d = 1 ∨ d = -1) (hL : Continuous L)
    (hLp : ∀ t, L (t + 2 * Real.pi) = L t + d * (2 * Real.pi))
    (hLe : ∀ t, φ' (w, Circle.exp (L t)) = φ (z, Circle.exp t)) (h : φ (z, 1) ∈ range ψ)
    {G G' : ℝ → ℝ}
    (hG : ∀ (v : ℂ) (d : ℤ) (l : ℝ → ℝ), Continuous l →
      (∀ t, l (t + 2 * Real.pi) = l t + d * (2 * Real.pi)) →
      (∀ t, ψ (v, Circle.exp (l t)) = φ (z, Circle.exp t)) → ∀ t, G t = d * (l t - l 0))
    (hG' : ∀ (v : ℂ) (d : ℤ) (l : ℝ → ℝ), Continuous l →
      (∀ t, l (t + 2 * Real.pi) = l t + d * (2 * Real.pi)) →
      (∀ t, ψ (v, Circle.exp (l t)) = φ' (w, Circle.exp t)) → ∀ t, G' t = d * (l t - l 0))
    (t : ℝ) : G t = d * (G' (L t) - G' (L 0)) := by
  have hw : φ' (w, 1) ∈ range ψ := by
    refine hψ.mem_range_of_mem_range hφ' (u := Circle.exp (L 0)) ?_ 1
    rwa [hLe, Circle.exp_zero]
  obtain ⟨d', v, l, -, hlc, hle, hlp, -⟩ :=
    hψ.exists_transition hφ' (continuous_const (y := w)) fun _ => hw
  have hc : Continuous fun t => l (0, t) := hlc.comp (Continuous.prodMk_right 0)
  have h1 := hG' (v 0) d' _ hc (hlp 0) (hle 0)
  rw [hG (v 0) (d * d') (fun t => l (0, L t)) (hc.comp hL) (fun t => ?_)
    (fun t => (hle 0 _).trans (hLe t)), h1, h1]
  · push_cast
    ring
  · simp only [hLp]
    rcases hd with rfl | rfl
    · simp [hlp]
    · have h2 := hlp 0 (L t + -1 * (2 * Real.pi))
      rw [show L t + -1 * (2 * Real.pi) + 2 * Real.pi = L t by ring] at h2
      push_cast
      linarith

/-- A Seifert fibred space without boundary has a set of tubes of type `(0, 1)` over all the
regular part that are isometric on the fibres they share. -/
theorem SeifertFibration.exists_round_tubes (S : SeifertFibration M)
    (hM : TopManifold.boundary 3 M = ∅) :
    ∃ T : Set (ℂ × Circle → M), (∀ φ ∈ T, S.IsTube 0 1 φ) ∧
      (∀ x, S.fibreMk x ∈ S.regularPart → ∃ φ ∈ T, x ∈ range φ) ∧
      ∀ φ ∈ T, ∀ ψ ∈ T, ∀ a a', ψ a' = φ a →
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u : Circle, ψ (a'.1, a'.2 * u ^ ε) = φ (a.1, a.2 * u) := by
  have := S.t2Space_fibreSpace
  have := S.secondCountableTopology_fibreSpace
  have := S.locallyCompactSpace_fibreSpace hM
  have := S.isOpen_regularPart.locallyCompactSpace
  have hreg : ∀ i : S.regularPart, ∃ ψ : ℂ × Circle → M,
      S.IsTube 0 1 ψ ∧ (i : Quotient S.fibres) ∈ S.fibreMk '' range ψ := fun i => i.2
  choose ψ hψ hiψ using hreg
  have hmemψ : ∀ i x, S.fibreMk x ∈ S.fibreMk '' range (ψ i) → x ∈ range (ψ i) := by
    rintro i x ⟨_, ⟨b, rfl⟩, hb⟩
    exact (hψ i).mem_range b (S.fibreMk_eq_iff.1 hb)
  let U : S.regularPart → Set S.regularPart := fun i =>
    Subtype.val ⁻¹' (S.fibreMk '' range (ψ i))
  have hU : ∀ i, IsOpen (U i) := fun i => (S.isOpenMap_fibreMk _
    (hψ i).isOpenEmbedding.isOpen_range).preimage continuous_subtype_val
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU
    fun i _ => mem_iUnion.2 ⟨i, hiψ i⟩
  choose G hGm hG0 hGp hGs using
    fun (φ : {φ : ℂ × Circle → M // S.IsTube 0 1 φ}) i z => (hψ i).exists_variation φ.2 z
  -- the point of the regular part under a vertical circle of a tube
  let B : {φ : ℂ × Circle → M // S.IsTube 0 1 φ} → ℂ → S.regularPart :=
    fun φ z => ⟨S.fibreMk (φ.1 (z, 1)), φ.2.mem_regularPart (z, 1)⟩
  have hBc : ∀ φ, Continuous (B φ) := fun φ => (S.continuous_fibreMk.comp
    (φ.2.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _
  have hBmem : ∀ φ i z, ρ i (B φ z) ≠ 0 → φ.1 (z, 1) ∈ range (ψ i) := fun φ i z h =>
    hmemψ i _ (hρ i (subset_tsupport _ h) : _)
  have hGc : ∀ φ i z t, φ.1 (z, 1) ∈ range (ψ i) →
      ContinuousAt (fun a : ℂ × ℝ => G φ i a.1 a.2) (z, t) := by
    intro φ i z t hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ((hψ i).isOpenEmbedding.isOpen_range.preimage
      (φ.2.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))) z hz
    obtain ⟨d, w, l, -, hlc, hle, hlp, -⟩ := (hψ i).exists_transition φ.2
      (isOpenEmbedding_discMap z hr).continuous fun v => hball (discMap_mem_ball z hr v)
    have hf : IsOpenEmbedding (Prod.map (discMap z r) (id : ℝ → ℝ)) :=
      (isOpenEmbedding_discMap z hr).prodMap IsOpenEmbedding.id
    have h1 : ContinuousAt ((fun a : ℂ × ℝ => G φ i a.1 a.2) ∘ Prod.map (discMap z r) id)
        (0, t) := by
      refine ((?_ : Continuous fun a : ℂ × ℝ => (d : ℝ) * (l a - l (a.1, 0))).congr
        fun a => ?_).continuousAt
      · exact continuous_const.mul (hlc.sub (hlc.comp (continuous_fst.prodMk continuous_const)))
      exact (hGs φ i _ (w a.1) d (fun s => l (a.1, s)) (hlc.comp (Continuous.prodMk_right _))
        (hlp a.1) (hle a.1) a.2).symm
    have h2 := hf.continuousAt_iff.1 h1
    simpa [discMap_zero] using h2
  -- the averaged coordinate
  let A : {φ : ℂ × Circle → M // S.IsTube 0 1 φ} → ℂ × ℝ → ℝ :=
    fun φ a => ∑ᶠ i, ρ i (B φ a.1) * G φ i a.1 a.2
  have hAc : ∀ φ, Continuous (A φ) := by
    intro φ
    refine continuous_finsum (fun i => continuous_iff_continuousAt.2 fun a => ?_) ?_
    · by_cases ha : B φ a.1 ∈ tsupport (ρ i)
      · exact (((ρ i).continuous.comp ((hBc φ).comp continuous_fst)).continuousAt).mul
          (hGc φ i a.1 a.2 (hmemψ i _ (hρ i ha : _)))
      · refine ContinuousAt.congr (f := fun _ => 0) continuousAt_const ?_
        filter_upwards [((isClosed_tsupport _).isOpen_compl.preimage
          ((hBc φ).comp continuous_fst)).mem_nhds ha] with a' ha'
        have : ρ i (B φ a'.1) = 0 := image_eq_zero_of_notMem_tsupport ha'
        simp [this]
    · refine (ρ.locallyFinite.preimage_continuous ((hBc φ).comp continuous_fst)).subset
        fun i a ha => ?_
      simp only [mem_preimage, mem_support, comp_apply]
      exact left_ne_zero_of_mul ha
  have hsum : ∀ φ z t, A φ (z, t) =
      ∑ i ∈ ρ.finsupport (B φ z), ρ i (B φ z) * G φ i z t := fun φ z t => by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    simpa using left_ne_zero_of_mul hi
  have hone : ∀ φ z, ∑ i ∈ ρ.finsupport (B φ z), ρ i (B φ z) = 1 :=
    fun φ z => ρ.sum_finsupport (mem_univ _)
  have hA0 : ∀ φ z, A φ (z, 0) = 0 := fun φ z => by simp [hsum, hG0]
  have hAp : ∀ φ z t, A φ (z, t + 2 * Real.pi) = A φ (z, t) + 2 * Real.pi := fun φ z t => by
    simp only [hsum, hGp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hone, one_mul]
  have hAm : ∀ φ z, StrictMono fun t => A φ (z, t) := fun φ z s t hst => by
    simp only [hsum]
    obtain ⟨i, hi, hpos⟩ : ∃ i ∈ ρ.finsupport (B φ z), 0 < ρ i (B φ z) := by
      by_contra! h
      linarith [hone φ z, Finset.sum_nonpos h]
    exact Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left ((hGm φ j z).monotone hst.le) (ρ.nonneg _ _))
      ⟨i, hi, mul_lt_mul_of_pos_left (hGm φ i z hst) hpos⟩
  choose H hH hHfst using fun φ => Circle.exists_homeomorph_prod (hAc φ) (hAp φ) (hAm φ)
  have hHsymm : ∀ φ q, ((H φ).symm q).1 = q.1 := fun φ q => by
    rw [← hHfst φ, Homeomorph.apply_symm_apply]
  have htube : ∀ φ, S.IsTube 0 1 (φ.1 ∘ (H φ).symm) := fun φ => by
    refine ⟨φ.2.isOpenEmbedding.comp (H φ).symm.isOpenEmbedding, φ.2.isCoprime, φ.2.ne_zero,
      fun a x => ?_⟩
    rw [comp_apply, φ.2.rel_iff_exists_eq, hHsymm]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(H φ (a.1, u)).2 / a.2, ?_⟩
      have h1 : tubeAct 0 1 ((H φ (a.1, u)).2 / a.2) a = H φ (a.1, u) :=
        Prod.ext (by simp [tubeAct, hHfst]) (by simp [tubeAct])
      rw [h1, comp_apply, Homeomorph.symm_apply_apply]
    · rintro ⟨θ, rfl⟩
      exact ⟨((H φ).symm (tubeAct 0 1 θ a)).2, congrArg φ.1
        (Prod.ext (by simp [hHsymm, tubeAct]) rfl)⟩
  refine ⟨range fun i => ψ i ∘ (H ⟨ψ i, hψ i⟩).symm, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact htube ⟨ψ i, hψ i⟩
  · intro x hx
    refine ⟨_, ⟨⟨_, hx⟩, rfl⟩, ?_⟩
    rw [(H _).symm.surjective.range_comp]
    exact hmemψ _ _ (hiψ ⟨_, hx⟩)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ a a' haa
    generalize hφ : (⟨ψ i, hψ i⟩ : {φ : ℂ × Circle → M // S.IsTube 0 1 φ}) = φ at haa
    generalize hχ : (⟨ψ j, hψ j⟩ : {φ : ℂ × Circle → M // S.IsTube 0 1 φ}) = χ at haa
    simp only [show ψ i = φ.1 from congrArg Subtype.val hφ,
      show ψ j = χ.1 from congrArg Subtype.val hχ, comp_apply] at haa ⊢
    -- the change of coordinate on the common fibre
    have hfib : ∀ v, φ.1 (a.1, v) ∈ range χ.1 := fun v =>
      χ.2.mem_range_of_mem_range φ.2 (u := ((H φ).symm a).2)
        ⟨_, haa.trans (congrArg φ.1 (Prod.ext (hHsymm φ a) rfl))⟩ v
    obtain ⟨d, w, l, hd, hlc, hle, hlp, -⟩ :=
      χ.2.exists_transition φ.2 (continuous_const (y := a.1)) fun _ => hfib 1
    have hw : w 0 = a'.1 := by
      obtain ⟨t, ht⟩ := Circle.exp_surjective ((H φ).symm a).2
      have h2 : φ.1 (a.1, Circle.exp t) = χ.1 ((H χ).symm a') := by
        rw [haa, ht]
        exact congrArg φ.1 (Prod.ext (hHsymm φ a).symm rfl)
      rw [← hle 0 t] at h2
      exact (congrArg Prod.fst (χ.2.isOpenEmbedding.injective h2)).trans (hHsymm χ a')
    obtain ⟨L, hL⟩ : ∃ L, L = fun t => l (0, t) := ⟨_, rfl⟩
    have hLe : ∀ t, χ.1 (a'.1, Circle.exp (L t)) = φ.1 (a.1, Circle.exp t) := fun t => by
      rw [hL, ← hw]
      exact hle 0 t
    have hB : B φ a.1 = B χ a'.1 := by
      refine Subtype.ext (S.fibreMk_eq_iff.2 ((φ.2.rel_iff _ _).2 ?_))
      obtain ⟨θ, hθ⟩ := (φ.2.rel_iff (a.1, Circle.exp 0) (χ.1 (a'.1, 1))).1 (by
        rw [← hLe]
        exact (χ.2.rel_iff_exists_eq _ _).2 ⟨1, rfl⟩)
      exact ⟨θ, by simpa using hθ⟩
    have hd2 : (d : ℝ) * d = 1 := by rcases hd with rfl | rfl <;> norm_num
    have hA : ∀ t, A χ (a'.1, L t) = A χ (a'.1, L 0) + d * A φ (a.1, t) := fun t => by
      simp only [hsum, ← hB, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(hψ k).variation_comp χ.2 hd (hL ▸ hlc.comp (Continuous.prodMk_right _))
        (by simpa [hL] using hlp 0) hLe (hBmem φ k a.1 (by simpa using hk))
        (hGs φ k a.1) (hGs χ k a'.1) t]
      linear_combination (-ρ k (B φ a.1) * (G χ k a'.1 (L t) - G χ k a'.1 (L 0))) * hd2
    -- in the round tubes it is an isometry
    obtain ⟨c, hc⟩ : ∃ c, c = Circle.exp (A χ (a'.1, L 0)) := ⟨_, rfl⟩
    have hall : ∀ u : Circle,
        χ.1 ((H χ).symm (a'.1, c * u ^ d)) = φ.1 ((H φ).symm (a.1, u)) := fun u => by
      obtain ⟨⟨z, v⟩, hzv⟩ := (H φ).surjective (a.1, u)
      obtain ⟨t, rfl⟩ := Circle.exp_surjective v
      rw [hH] at hzv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzv
      rw [hc, ← Circle.exp_intCast_mul, ← Circle.exp_add, ← hA, ← hH, ← hH,
        Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, hLe]
    have ha' : a' = (a'.1, c * a.2 ^ d) := (H χ).symm.injective
      (χ.2.isOpenEmbedding.injective (haa.trans (hall a.2).symm))
    refine ⟨d, hd, fun u => ?_⟩
    rw [← hall, mul_zpow, ← mul_assoc, congrArg Prod.snd ha']

end Manifold3
