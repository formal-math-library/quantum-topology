import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.ColumnCompression
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.EdgeCoordinates
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.TwoSided
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The profile of an edge

In the coordinates about an edge a function of the column changes from one to zero across the
band: below the feet of the upper lines it changes outside the placed sphere on one side, above
those of the lower ones on the other. So what the band's sphere holds below the middle is at zero
and what it holds above is at one, up to whole columns of the edge.

## Main definitions

* `Canon.BridgeSphere.OnEdgeColumn`, `Canon.BridgeSphere.IsEdgeProfile`.

## Main results

* `Canon.BridgeSphere.IsEdgeCoordinates.exists_isEdgeProfile`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The point `x` is placed on a column of the edge circle that the placed sphere holds at the
radii in `J`. -/
def OnEdgeColumn (φ Ψ : AmbientIsotopy) (A : Set E) (a : ℝ) (J : Set ℝ) (x : E) : Prop :=
  ∃ d ∈ edgeCircle φ A a, φ.toFun 1 x = Ψ.toFun 1 (‖φ.toFun 1 x‖ • d) ∧
    ∀ r ∈ J, Ψ.toFun 1 (r • d) ∈ φ.toFun 1 '' Metric.sphere (0 : E) 1

/-- A profile of columns about the edge `A`: on a connected part of the sphere placed between the
radii `l` and `a` that meets the edge at `a` it is zero off the columns of the edge, and one on
such a part between `a` and `u`. -/
structure IsEdgeProfile (M : Knot) (φ Ψ : AmbientIsotopy) (A : Set E) (l a u : ℝ) (α : E → ℝ) :
    Prop extends IsColumnProfile M φ Ψ l u α where
  below : ∀ C ⊆ Metric.sphere (0 : E) 1, IsPreconnected C →
    (∀ x ∈ C, ‖φ.toFun 1 x‖ ∈ Icc l a) → (∃ x ∈ C, x ∈ A ∧ ‖φ.toFun 1 x‖ = a) →
    ∀ x ∈ C, columnValue φ Ψ α x = 0 ∨ OnEdgeColumn φ Ψ A a (Icc l a) x
  above : ∀ C ⊆ Metric.sphere (0 : E) 1, IsPreconnected C →
    (∀ x ∈ C, ‖φ.toFun 1 x‖ ∈ Icc a u) → (∃ x ∈ C, x ∈ A ∧ ‖φ.toFun 1 x‖ = a) →
    ∀ x ∈ C, columnValue φ Ψ α x = 1 ∨ OnEdgeColumn φ Ψ A a (Icc a u) x

/-- A connected closed part of the unit sphere that is near itself the zero set of a function is
the zero set of a function on the sphere with the signs of that one near it. -/
lemma exists_sphere_sign {f : E → ℝ} (hf : Continuous f) {e T : Set E} (hec : IsCompact e)
    (hep : IsPreconnected e) (hne : e.Nonempty) (he1 : e ⊆ Metric.sphere 0 1) (hT : IsOpen T)
    (heT : e ⊆ T) (he0 : ∀ x ∈ e, f x = 0)
    (hiso : ∀ x ∈ e, ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → f z = 0 → z ∈ e) :
    ∃ (Z : E → ℝ) (O : Set E), ContinuousOn Z (Metric.sphere 0 1) ∧ IsOpen O ∧ e ⊆ O ∧ O ⊆ T ∧
      (∀ x, ‖x‖ = 1 → (Z x = 0 ↔ x ∈ e)) ∧
      ∀ x ∈ O, ‖x‖ = 1 → (0 < Z x ↔ 0 < f x) ∧ (Z x < 0 ↔ f x < 0) := by
  classical
  have : SimplyConnectedSpace Sphere2 := simplyConnectedSpace_sphere (by simp)
  set U : Set E := {x | ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → f z = 0 → z ∈ e}
  have hU : IsOpen U := isOpen_iff_eventually.2 fun x hx => eventually_eventually_nhds.2 hx
  set D : Set Sphere2 := Subtype.val ⁻¹' e
  have hDi : Subtype.val '' D = e :=
    image_preimage_eq_of_subset fun x hx => ⟨⟨x, he1 hx⟩, rfl⟩
  obtain ⟨Z, W, hZ, hZ0, hW, hDW, hWV, hWs⟩ := exists_sign_of_twoSided
    (hec.isClosed.preimage continuous_subtype_val)
    (Topology.IsInducing.subtypeVal.isPreconnected_image.1 (hDi.symm ▸ hep) : IsPreconnected D)
    (by obtain ⟨x, hx⟩ := hne; exact ⟨⟨x, he1 hx⟩, hx⟩)
    ((hU.inter hT).preimage continuous_subtype_val) (fun x hx => ⟨hiso _ hx, heT hx⟩)
    (hf.comp continuous_subtype_val).continuousOn
    (fun x hx => ⟨fun h => (mem_of_mem_nhds hx.1 : ‖(x : E)‖ = 1 → f x = 0 → (x : E) ∈ e)
      (mem_sphere_zero_iff_norm.1 x.2) h, fun h => he0 _ h⟩)
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hW
  let Z' : E → ℝ := fun x => if h : x ∈ Metric.sphere (0 : E) 1 then Z ⟨x, h⟩ else 0
  have hZ' : ∀ x : Sphere2, Z' x = Z x := fun x => dif_pos x.2
  refine ⟨Z', O ∩ T, ?_, hO.inter hT,
    fun x hx => ⟨hDW (show (⟨x, he1 hx⟩ : Sphere2) ∈ D from hx), heT hx⟩, inter_subset_right,
    fun x hx => ?_, fun x hx hx1 => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hZ.congr fun x => (hZ' x).symm
  · rw [hZ' ⟨x, mem_sphere_zero_iff_norm.2 hx⟩]
    exact hZ0 _
  · rw [hZ' ⟨x, mem_sphere_zero_iff_norm.2 hx1⟩]
    exact hWs _ hx.1

/-- Between two apart parts of the sphere a function of the direction changes from one to zero
across the zero set of `f`, outside it above zero on `Nu` and below zero on `Nl`. -/
lemma exists_transition {f Z : E → ℝ} (hf : ContDiff ℝ ∞ f) {e O Nl Nu : Set E}
    (hec : IsCompact e) (hO : IsOpen O) (heO : e ⊆ O) (hZ : ContinuousOn Z (Metric.sphere 0 1))
    (hZ0 : ∀ x, ‖x‖ = 1 → (Z x = 0 ↔ x ∈ e))
    (hsign : ∀ x ∈ O, ‖x‖ = 1 → (0 < Z x ↔ 0 < f x) ∧ (Z x < 0 ↔ f x < 0))
    (hNu : IsCompact (closure Nu)) (hdisj : Disjoint (closure Nl) (closure Nu)) :
    ∃ α : E → ℝ, (∀ y, y ≠ 0 → ContDiffAt ℝ ∞ α y) ∧ (∀ c : ℝ, 0 < c → ∀ y, α (c • y) = α y) ∧
      (∀ y, α y ∈ Icc (0 : ℝ) 1) ∧ ∀ x, ‖x‖ = 1 →
        ((∀ᶠ z in 𝓝 x, α z = 0) ∨ (∀ᶠ z in 𝓝 x, α z = 1) ∨
          x ∈ O ∧ (x ∈ Nu → 0 < f x) ∧ (x ∈ Nl → f x < 0)) ∧
        (0 ≤ Z x → α x = 0 ∨ x ∈ O ∧ x ∉ Nl) ∧ (Z x ≤ 0 → α x = 1 ∨ x ∈ O ∧ x ∉ Nu) := by
  classical
  obtain ⟨L, hL, heL, hLO⟩ := exists_compact_between hec hO heO
  set T₁ := interior L
  have hT₁O : T₁ ⊆ O := interior_subset.trans hLO
  have hrim : ∀ x ∈ Metric.sphere (0 : E) 1 ∩ (L \ T₁), 0 < |f x| := fun x ⟨hx, hxL, hxT⟩ => by
    rw [mem_sphere_zero_iff_norm] at hx
    refine abs_pos.2 fun h0 => hxT (heL ((hZ0 x hx).1 ?_))
    obtain ⟨h1, h2⟩ := hsign x (hLO hxL) hx
    exact le_antisymm (not_lt.1 fun h => (h1.1 h).ne' h0) (not_lt.1 fun h => (h2.1 h).ne h0)
  obtain ⟨η, hη, hηK⟩ :=
    ((isCompact_sphere (0 : E) 1).inter_right (hL.isClosed.sdiff isOpen_interior)).exists_forall_le'
      hf.continuous.abs.continuousOn hrim
  obtain ⟨β, hβ, -, hβs, hβ1, hβ01⟩ := exists_cutoff_of_isCompact hNu isClosed_closure.isOpen_compl
    (fun x hx => hdisj.notMem_of_mem_right hx)
  set c : E → ℝ := fun x => η / 2 * (2 * β x - 1) with hc
  have hcu : ∀ x ∈ Nu, c x = η / 2 := fun x hx => by
    rw [hc]; dsimp only; rw [hβ1.self_of_nhdsSet x (subset_closure hx)]; ring
  have hcl : ∀ x ∈ Nl, c x = -(η / 2) := fun x hx => by
    have : β x = 0 := image_eq_zero_of_notMem_tsupport fun h => hβs h (subset_closure hx)
    rw [hc]; dsimp only; rw [this]; ring
  have hcb : ∀ x, -(η / 2) ≤ c x ∧ c x ≤ η / 2 := fun x => by
    obtain ⟨h0, h1⟩ := hβ01 x
    have h2 : 0 ≤ η * β x := mul_nonneg hη.le h0
    have h3 : η * β x ≤ η := mul_le_of_le_one_right hη.le h1
    constructor <;> simp only [hc] <;> linarith
  have hcC : ContDiff ℝ ∞ c := contDiff_const.mul ((contDiff_const.mul hβ).sub contDiff_const)
  set Q : E → ℝ := fun x => 1 - Real.smoothTransition ((f x - c x + η / 8) / (η / 4)) with hQdef
  have hQ : ContDiff ℝ ∞ Q :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((((hf.sub hcC).add contDiff_const)).div_const _))
  have hQ0 : ∀ x, η / 8 ≤ f x - c x → Q x = 0 := fun x hx => by
    rw [hQdef]; dsimp only
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), sub_self]
  have hQ1 : ∀ x, f x - c x ≤ -(η / 8) → Q x = 1 := fun x hx => by
    rw [hQdef]; dsimp only
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]
  let α₀ : E → ℝ := fun x => if x ∈ T₁ then Q x else if Z x < 0 then 1 else 0
  let α : E → ℝ := fun y => α₀ (‖y‖⁻¹ • y)
  have hdir : ∀ {y : E}, y ≠ 0 → ‖‖y‖⁻¹ • y‖ = 1 := fun hy => norm_smul_inv_norm hy
  have hdirC : ∀ {y : E}, y ≠ 0 → ContDiffAt ℝ ∞ (fun z : E => ‖z‖⁻¹ • z) y := fun hy =>
    ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
  have hone : ∀ {x : E}, ‖x‖ = 1 → α x = α₀ x := fun hx => by simp [α, hx]
  have hnear : ∀ {x : E}, ‖x‖ = 1 → ∀ {b : ℝ}, (∀ᶠ z in 𝓝 x, ‖z‖ = 1 → α₀ z = b) →
      ∀ᶠ z in 𝓝 x, α z = b := by
    intro x hx b hb
    have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hx.symm ▸ one_ne_zero)
    have ht : Tendsto (fun z : E => ‖z‖⁻¹ • z) (𝓝 x) (𝓝 x) := by
      simpa [hx] using (hdirC hx0).continuousAt.tendsto
    filter_upwards [ht.eventually hb, isOpen_ne.mem_nhds hx0] with z hz hz0 using hz (hdir hz0)
  -- off the rim the value is zero or one nearby
  have key : ∀ x, ‖x‖ = 1 →
      (x ∈ T₁ ∧ -(η / 8) ≤ f x - c x ∧ f x - c x ≤ η / 8) ∨
      (∀ᶠ z in 𝓝 x, ‖z‖ = 1 → α₀ z = 0) ∨ ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → α₀ z = 1 := by
    intro x hx
    have hfc : Continuous fun z => f z - c z := hf.continuous.sub hcC.continuous
    have hZe : ∀ {P : ℝ → Prop}, (∀ᶠ v in 𝓝 (Z x), P v) → ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → P (Z z) :=
      fun {P} hP => by
        have := (hZ x (mem_sphere_zero_iff_norm.2 hx)).eventually hP
        rw [eventually_nhdsWithin_iff] at this
        exact this.mono fun z hz h1 => hz (mem_sphere_zero_iff_norm.2 h1)
    by_cases hxT : x ∈ T₁
    · rcases lt_or_ge (η / 8) (f x - c x) with h1 | h1
      · refine Or.inr (Or.inl ?_)
        filter_upwards [isOpen_interior.mem_nhds hxT, hfc.continuousAt.eventually (lt_mem_nhds h1)]
          with z hz hz' _
        simp only [α₀, show z ∈ T₁ from hz, if_true]
        exact hQ0 z hz'.le
      rcases lt_or_ge (f x - c x) (-(η / 8)) with h2 | h2
      · refine Or.inr (Or.inr ?_)
        filter_upwards [isOpen_interior.mem_nhds hxT, hfc.continuousAt.eventually (gt_mem_nhds h2)]
          with z hz hz' _
        simp only [α₀, show z ∈ T₁ from hz, if_true]
        exact hQ1 z hz'.le
      · exact Or.inl ⟨hxT, h2, h1⟩
    have hZx : Z x ≠ 0 := fun h => hxT (heL ((hZ0 x hx).1 h))
    by_cases hxL : x ∈ L
    · have hxO := hLO hxL
      have hfx := hηK x ⟨mem_sphere_zero_iff_norm.2 hx, hxL, hxT⟩
      rcases hZx.lt_or_gt with h | h
      · refine Or.inr (Or.inr ?_)
        have hneg := ((hsign x hxO hx).2.1 h)
        have hlt : f x - c x < -(η / 8) := by linarith [(hcb x).1, abs_of_neg hneg]
        filter_upwards [hO.mem_nhds hxO, hfc.continuousAt.eventually (gt_mem_nhds hlt),
          hZe (P := fun v => v < 0) (gt_mem_nhds h)] with z _ hz' hzZ h1
        simp only [α₀]
        split_ifs with hzT
        exacts [hQ1 z hz'.le, rfl, absurd (hzZ h1) ‹_›]
      · refine Or.inr (Or.inl ?_)
        have hpos := ((hsign x hxO hx).1.1 h)
        have hlt : η / 8 < f x - c x := by linarith [(hcb x).2, abs_of_pos hpos]
        filter_upwards [hO.mem_nhds hxO, hfc.continuousAt.eventually (lt_mem_nhds hlt),
          hZe (P := fun v => 0 < v) (lt_mem_nhds h)] with z _ hz' hzZ h1
        simp only [α₀]
        split_ifs with hzT hzn
        exacts [hQ0 z hz'.le, absurd hzn (hzZ h1).le.not_gt, rfl]
    · rcases hZx.lt_or_gt with h | h
      · refine Or.inr (Or.inr ?_)
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hxL,
          hZe (P := fun v => v < 0) (gt_mem_nhds h)] with z hz hzZ h1
        simp only [α₀, show z ∉ T₁ from fun h' => hz (interior_subset h'), if_false, hzZ h1, if_true]
      · refine Or.inr (Or.inl ?_)
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hxL,
          hZe (P := fun v => 0 < v) (lt_mem_nhds h)] with z hz hzZ h1
        simp only [α₀, show z ∉ T₁ from fun h' => hz (interior_subset h'), if_false,
          (hzZ h1).le.not_gt]
  refine ⟨α, fun y hy => ?_, fun r hr y => ?_, fun y => ?_, fun x hx => ⟨?_, fun hZx => ?_,
    fun hZx => ?_⟩⟩
  · rcases key _ (hdir hy) with ⟨hT, -, -⟩ | h | h
    · refine ((hQ.contDiffAt.comp y (hdirC hy))).congr_of_eventuallyEq ?_
      filter_upwards [(hdirC hy).continuousAt.eventually_mem (isOpen_interior.mem_nhds hT)] with z hz
      simp [α, α₀, show ‖z‖⁻¹ • z ∈ T₁ from hz]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hdirC hy).continuousAt.eventually h, isOpen_ne.mem_nhds hy] with z hz hz0
      exact hz (hdir hz0)
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hdirC hy).continuousAt.eventually h, isOpen_ne.mem_nhds hy] with z hz hz0
      exact hz (hdir hz0)
  · show α₀ _ = α₀ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hr.ne', one_mul]
  · simp only [α, α₀]
    split_ifs
    · exact ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
        sub_le_self _ (Real.smoothTransition.nonneg _)⟩
    all_goals norm_num
  · rcases key x hx with ⟨hT, h1, h2⟩ | h | h
    · exact Or.inr (Or.inr ⟨hT₁O hT, fun hN => by linarith [hcu x hN],
        fun hN => by linarith [hcl x hN]⟩)
    · exact Or.inl (hnear hx h)
    · exact Or.inr (Or.inl (hnear hx h))
  · rw [hone hx]
    simp only [α₀]
    split_ifs with hT h
    · by_cases hN : x ∈ Nl
      · refine Or.inl (hQ0 x ?_)
        have : ¬ f x < 0 := fun h => ((hsign x (hT₁O hT) hx).2.2 h).not_ge hZx
        linarith [hcl x hN]
      · exact Or.inr ⟨hT₁O hT, hN⟩
    exacts [absurd h hZx.not_gt, Or.inl rfl]
  · rw [hone hx]
    simp only [α₀]
    split_ifs with hT h
    · by_cases hN : x ∈ Nu
      · refine Or.inl (hQ1 x ?_)
        have : ¬ 0 < f x := fun h => ((hsign x (hT₁O hT) hx).1.2 h).not_ge hZx
        linarith [hcu x hN]
      · exact Or.inr ⟨hT₁O hT, hN⟩
    · exact Or.inl rfl
    · exact absurd (heL ((hZ0 x hx).1 (le_antisymm hZx (not_lt.1 h)))) hT

/-- An edge has a placed point at each radius between those of its ends. -/
lemma IsEdge.exists_norm_eq {φ : AmbientIsotopy} {σ τ : E} {A : Set E}
    (he : IsEdge (radialHeight φ) σ τ A) {a : ℝ} (h1 : ‖φ.toFun 1 σ‖ < a)
    (h2 : a < ‖φ.toFun 1 τ‖) : ∃ x ∈ A, ‖φ.toFun 1 x‖ = a := by
  have hc : Continuous fun x => ‖φ.toFun 1 x‖ := (φ.smooth_at 1).continuous.norm
  obtain ⟨v, hv, hvA⟩ :=
    mem_closure_iff_nhds.1 he.mem_lower _ (hc.continuousAt.preimage_mem_nhds (gt_mem_nhds h1))
  obtain ⟨w, hw, hwA⟩ :=
    mem_closure_iff_nhds.1 he.mem_upper _ (hc.continuousAt.preimage_mem_nhds (lt_mem_nhds h2))
  obtain ⟨x, hx, hxa⟩ := (he.isPreconnected.image _ hc.continuousOn).ordConnected.out
    (mem_image_of_mem _ hvA) (mem_image_of_mem _ hwA) ⟨le_of_lt hv, le_of_lt hw⟩
  exact ⟨x, hx, hxa⟩

/-- The coordinates about an edge have a profile of columns. -/
theorem IsEdgeCoordinates.exists_isEdgeProfile {M : Knot} {φ Ψ : AmbientIsotopy} {σ τ : E}
    {A : Set E} {o l a u : ℝ} {T Nl Nu : Set E}
    (hk : IsEdgeCoordinates M φ (fun z => o * insideFun φ z) σ τ A Ψ l a u T Nl Nu)
    (h : IsPosition M φ) (he : IsEdge (radialHeight φ) σ τ A) (ho : o ≠ 0) :
    ∃ α, IsEdgeProfile M φ Ψ A l a u α := by
  obtain ⟨hl, h1, ha1, ha2, h4⟩ := hk.bounds
  have ha : 0 < a := by linarith
  obtain ⟨hec, hep, hprop⟩ := edgeCircle_properties h he ho ha1 ha2
  set f : E → ℝ := fun z => o * insideFun φ (a • z)
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.mul ((contDiff_insideFun φ).comp (contDiff_id.const_smul a))
  have hne : (edgeCircle φ A a).Nonempty := by
    obtain ⟨x, hx, hxa⟩ := he.exists_norm_eq ha1 ha2
    refine ⟨a⁻¹ • φ.toFun 1 x, ?_, x, hx, (smul_inv_smul₀ ha.ne' _).symm⟩
    rw [norm_smul, hxa, norm_inv, Real.norm_eq_abs, abs_of_pos ha, inv_mul_cancel₀ ha.ne']
  obtain ⟨Z, O, hZ, hO, heO, hOT, hZ0, hsign⟩ := exists_sphere_sign (f := f) hf.continuous hec hep
    hne (fun x hx => mem_sphere_zero_iff_norm.2 hx.1) hk.isOpen.1 hk.subset
    (fun x hx => (hprop x hx).1) (fun x hx => (hprop x hx).2.2)
  obtain ⟨α, hαs, hαr, hαu, hα⟩ := exists_transition hf hec hO heO hZ hZ0 hsign hk.apart.1 hk.apart.2
  set P : E → E := fun x => ‖φ.toFun 1 x‖⁻¹ • Ψ.invFun 1 (φ.toFun 1 x) with hP
  have hin : ∀ y, ‖Ψ.invFun 1 y‖ = ‖y‖ := fun y => by rw [← hk.norm, Ψ.right_inv]
  have hPs : ∀ x, φ.toFun 1 x ≠ 0 →
      ‖P x‖ = 1 ∧ ContinuousAt P x ∧ columnValue φ Ψ α x = α (P x) ∧
        Ψ.toFun 1 (‖φ.toFun 1 x‖ • P x) = φ.toFun 1 x := fun x hx => by
    have hn := norm_ne_zero_iff.2 hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hP]; dsimp only; rw [norm_smul, hin, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · exact ((φ.smooth_at 1).continuous.norm.continuousAt.inv₀ hn).smul
        ((Ψ.smooth_inv_at 1).continuous.comp (φ.smooth_at 1).continuous).continuousAt
    · exact (hαr _ (inv_pos.2 (norm_pos_iff.2 hx)) _).symm
    · rw [hP]; dsimp only; rw [smul_inv_smul₀ hn, Ψ.right_inv]
  have hzero : ∀ y, y ∈ φ.toFun 1 '' Metric.sphere (0 : E) 1 ↔ o * insideFun φ y = 0 := fun y => by
    rw [mul_eq_zero, or_iff_right ho, insideFun_eq_zero_iff]
  have hfa : ∀ {d : E}, d ∈ O → ‖d‖ = 1 → f d = 0 → d ∈ edgeCircle φ A a := fun {d} hd hd1 h0 => by
    refine (hZ0 d hd1).1 (le_antisymm (not_lt.1 fun hh => ?_) (not_lt.1 fun hh => ?_))
    · exact ((hsign d hd hd1).1.1 hh).ne' h0
    · exact ((hsign d hd hd1).2.1 hh).ne h0
  have hcirc : ∀ x, x ∈ A → ‖φ.toFun 1 x‖ = a → P x ∈ edgeCircle φ A a := fun x hx hxa => by
    have hx0 : φ.toFun 1 x ≠ 0 := norm_ne_zero_iff.1 (hxa.symm ▸ ha.ne')
    refine ⟨(hPs x hx0).1, x, hx, ?_⟩
    have := (hPs x hx0).2.2.2
    rw [hxa, hk.anchor _ (by rw [norm_smul, (hPs x hx0).1, mul_one, Real.norm_eq_abs,
      abs_of_pos ha])] at this
    exact this.symm
  have hside : ∀ (ε : ℝ) (J : Set ℝ) (C : Set E), C ⊆ Metric.sphere 0 1 → IsPreconnected C →
      (∀ x ∈ C, ‖φ.toFun 1 x‖ ∈ J) → (∃ x ∈ C, x ∈ A ∧ ‖φ.toFun 1 x‖ = a) →
      (∀ d ∈ O, ‖d‖ = 1 → ∀ r ∈ J, o * insideFun φ (Ψ.toFun 1 (r • d)) = 0 → 0 ≤ ε * Z d) →
      ∀ x ∈ C, 0 ≤ ε * Z (P x) := by
    intro ε J C hC hCp hCJ ⟨x₀, hx₀, hx₀A, hx₀a⟩ hJ
    have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hCp
    have hne0 : ∀ x ∈ C, φ.toFun 1 x ≠ 0 := fun x hx =>
      h.ne_zero x (mem_sphere_zero_iff_norm.1 (hC hx))
    have hG : Continuous fun x : C => ε * Z (P x) := by
      refine continuous_const.mul (hZ.comp_continuous ?_ fun x =>
        mem_sphere_zero_iff_norm.2 (hPs x (hne0 x x.2)).1)
      exact continuous_iff_continuousAt.2 fun x =>
        (hPs x (hne0 x x.2)).2.1.comp continuous_subtype_val.continuousAt
    have hopen : IsOpen {x : C | 0 ≤ ε * Z (P x)} := isOpen_iff_eventually.2 fun x hx => by
      rcases (show 0 ≤ ε * Z (P x) from hx).lt_or_eq with hlt | heq
      · exact (hG.continuousAt.eventually (lt_mem_nhds hlt)).mono fun z hz => hz.le
      rcases mul_eq_zero.1 heq.symm with rfl | h0
      · exact Eventually.of_forall fun z => by simp
      filter_upwards [((hPs x (hne0 x x.2)).2.1.comp continuous_subtype_val.continuousAt
        ).eventually_mem (hO.mem_nhds (heO ((hZ0 _ (hPs x (hne0 x x.2)).1).1 h0)))] with z hz
      exact hJ _ hz (hPs z (hne0 z z.2)).1 _ (hCJ z z.2) ((hzero _).1 (by
        rw [(hPs z (hne0 z z.2)).2.2.2]
        exact mem_image_of_mem _ (hC z.2)))
    have huniv : {x : C | 0 ≤ ε * Z (P x)} = univ :=
      IsClopen.eq_univ ⟨isClosed_le continuous_const hG, hopen⟩
        ⟨⟨x₀, hx₀⟩, by
          show 0 ≤ ε * Z (P x₀)
          rw [(hZ0 _ (hPs x₀ (hne0 x₀ hx₀)).1).2 (hcirc x₀ hx₀A hx₀a), mul_zero]⟩
    exact fun x hx => eq_univ_iff_forall.1 huniv ⟨x, hx⟩
  refine ⟨α, ⟨hk.norm, hαs, hαr, hαu, fun t ht => ?_, fun x hx hxr => ?_⟩,
    fun C hC hCp hCJ hC0 x hx => ?_, fun C hC hCp hCJ hC0 x hx => ?_⟩
  · have hx0 : φ.toFun 1 (M.curve t) ≠ 0 := norm_ne_zero_iff.1 (by linarith [ht.1] : (_ : ℝ) ≠ 0)
    obtain ⟨hP1, hPc, -, hPe⟩ := hPs _ hx0
    have hev : ∀ {b : ℝ}, (∀ᶠ z in 𝓝 (P (M.curve t)), α z = b) →
        ∀ᶠ z in 𝓝 (M.curve t), columnValue φ Ψ α z = b := fun hb => by
      filter_upwards [hPc.eventually hb,
        (φ.smooth_at 1).continuous.continuousAt.eventually_ne hx0] with z hz hz0
      rw [(hPs z hz0).2.2.1, hz]
    rcases (hα _ hP1).1 with h' | h' | ⟨h', -, -⟩
    · exact Or.inl (hev h')
    · exact Or.inr (hev h')
    · exact absurd ⟨M.curve t, mem_range_self t, hPe.symm⟩
        (hk.knot _ (hOT h') hP1 _ (Ioo_subset_Icc_self ht))
  · have hx0 := h.ne_zero x hx
    obtain ⟨hP1, hPc, -, hPe⟩ := hPs _ hx0
    have hev : ∀ {b : ℝ}, (∀ᶠ z in 𝓝 (P x), α z = b) →
        ∀ᶠ z in 𝓝 x, columnValue φ Ψ α z = b := fun hb => by
      filter_upwards [hPc.eventually hb,
        (φ.smooth_at 1).continuous.continuousAt.eventually_ne hx0] with z hz hz0
      rw [(hPs z hz0).2.2.1, hz]
    rcases (hα _ hP1).1 with h' | h' | ⟨h', hu', hl'⟩
    · exact Or.inl (hev h')
    · exact Or.inr (Or.inl (hev h'))
    refine Or.inr (Or.inr fun r hr => (hzero _).2 ?_)
    have hz : o * insideFun φ (Ψ.toFun 1 (‖φ.toFun 1 x‖ • P x)) = 0 :=
      (hzero _).1 (hPe.symm ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hx))
    have hmono := hk.mono _ (hOT h') hP1
    have hfa' : f (P x) = o * insideFun φ (Ψ.toFun 1 (a • P x)) := by
      rw [hk.anchor _ (by rw [norm_smul, hP1, mul_one, Real.norm_eq_abs, abs_of_pos ha])]
    have hNl : P x ∉ Nl := fun hN => by
      rcases le_total ‖φ.toFun 1 x‖ a with hle | hle
      · have := hmono (Ioo_subset_Icc_self hxr) ⟨by linarith [hxr.1], by linarith⟩ hle
        simp only at this
        linarith [hl' hN]
      · have := hk.upper _ (hOT h') hP1 (fun hN' => hk.apart.2.notMem_of_mem_left
          (subset_closure hN) (subset_closure hN')) _ ⟨hle, hxr.2.le⟩
        linarith [hl' hN]
    have hNu : P x ∉ Nu := fun hN => by
      rcases le_total ‖φ.toFun 1 x‖ a with hle | hle
      · have := hk.lower _ (hOT h') hP1 hNl _ ⟨hxr.1.le, hle⟩
        linarith [hu' hN]
      · have := hmono ⟨by linarith, by linarith⟩ (Ioo_subset_Icc_self hxr) hle
        simp only at this
        linarith [hu' hN]
    have hconst : ∀ r ∈ Icc l u, o * insideFun φ (Ψ.toFun 1 (r • P x)) = f (P x) := fun r hr => by
      rcases le_total r a with hle | hle
      exacts [hk.lower _ (hOT h') hP1 hNl r ⟨hr.1, hle⟩, hk.upper _ (hOT h') hP1 hNu r ⟨hle, hr.2⟩]
    exact (hconst r (Ioo_subset_Icc_self hr)).trans
      ((hconst _ (Ioo_subset_Icc_self hxr)).symm.trans hz)
  · have hx0 := h.ne_zero x (mem_sphere_zero_iff_norm.1 (hC hx))
    obtain ⟨hP1, -, hPv, hPe⟩ := hPs _ hx0
    have hZn := hside 1 (Icc l a) C hC hCp hCJ hC0 (fun d hd hd1 r hr h0 => by
      rw [one_mul]
      by_contra hn
      have hlt := (hsign d hd hd1).2.1 (not_le.1 hn)
      have := hk.mono d (hOT hd) hd1 ⟨hr.1, by linarith [hr.2]⟩ ⟨by linarith, by linarith⟩ hr.2
      simp only [h0, hk.anchor _ (show ‖a • d‖ = a by
        rw [norm_smul, hd1, mul_one, Real.norm_eq_abs, abs_of_pos ha])] at this
      linarith [show f d = o * insideFun φ (a • d) from rfl]) x hx
    rcases (hα _ hP1).2.1 (by linarith) with h' | ⟨h', hN⟩
    · exact Or.inl (hPv.trans h')
    have hconst := hk.lower _ (hOT h') hP1 hN
    have hf0 : f (P x) = 0 := (hconst _ (hCJ x hx)).symm.trans ((hzero _).1
      (hPe.symm ▸ mem_image_of_mem _ (hC hx)))
    exact Or.inr ⟨P x, hfa h' hP1 hf0, hPe.symm, fun r hr => (hzero _).2
      ((hconst r hr).trans hf0)⟩
  · have hx0 := h.ne_zero x (mem_sphere_zero_iff_norm.1 (hC hx))
    obtain ⟨hP1, -, hPv, hPe⟩ := hPs _ hx0
    have hZn := hside (-1) (Icc a u) C hC hCp hCJ hC0 (fun d hd hd1 r hr h0 => by
      by_contra hn
      have hlt := (hsign d hd hd1).1.1 (by linarith [not_le.1 hn] : 0 < Z d)
      have := hk.mono d (hOT hd) hd1 ⟨by linarith, by linarith⟩ ⟨by linarith [hr.1], hr.2⟩ hr.1
      simp only [h0, hk.anchor _ (show ‖a • d‖ = a by
        rw [norm_smul, hd1, mul_one, Real.norm_eq_abs, abs_of_pos ha])] at this
      linarith [show f d = o * insideFun φ (a • d) from rfl]) x hx
    rcases (hα _ hP1).2.2 (by linarith) with h' | ⟨h', hN⟩
    · exact Or.inl (hPv.trans h')
    have hconst := hk.upper _ (hOT h') hP1 hN
    have hf0 : f (P x) = 0 := (hconst _ (hCJ x hx)).symm.trans ((hzero _).1
      (hPe.symm ▸ mem_image_of_mem _ (hC hx)))
    exact Or.inr ⟨P x, hfa h' hP1 hf0, hPe.symm, fun r hr => (hzero _).2
      ((hconst r hr).trans hf0)⟩

end Canon.BridgeSphere

end
