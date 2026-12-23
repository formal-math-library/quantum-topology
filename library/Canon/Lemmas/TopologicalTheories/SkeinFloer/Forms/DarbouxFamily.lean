/-
Darboux coordinates along a zero section, in families.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.MoserField
import Canon.Lemmas.TopologicalTheories.SkeinFloer.HolomorphicFlow
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Darboux coordinates along a zero section

Let `ω` be a holomorphic family of closed two-forms on the fibres of `P × F` which are zero on the
kernel of an idempotent `a` at its points and equal a constant form `J` at the base points `(b, 0)`,
`b` in an open set `D`. Moser's field for the cone primitive of `ω - J` is defined on one open set
and its integral curves there are unique, so their ends at time `1` form one holomorphic map `Φ`
near all base points. It fixes the kernel of `a`, is injective on each fibre and pulls `ω` back to
`J`. Being the end of a unique curve it commutes with maps of parameters.

## Main definitions

* `FarTopology.SkeinFloer.IsDarbouxData`: the hypotheses on the forms.
* `FarTopology.SkeinFloer.moserDomain`: where Moser's field is defined.
* `FarTopology.SkeinFloer.IsMoserCurve`: its integral curves in a fibre.

## Main results

* `FarTopology.SkeinFloer.IsDarbouxData.eqOn_of_isMoserCurve`: the curves are unique.
* `FarTopology.SkeinFloer.exists_darboux`: the map `Φ`.
-/

open Set Filter Topology Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.SkeinFloer

universe u

variable {P F : Type u} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- Closed forms which vanish on the kernel of the idempotent `a` at its points, compared with a
constant alternating form with the same kernel property. -/
structure IsDarbouxData (J : F ≃L[ℂ] (F →L[ℂ] ℂ)) (a : F →L[ℂ] F) (U : Set (P × F))
    (ω : P × F → F →L[ℂ] F →L[ℂ] ℂ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The forms are holomorphic. -/
  analyticOn : AnalyticOnNhd ℂ ω U
  /-- The map `a` is idempotent. -/
  idem : ∀ z, a (a z) = a z
  /-- The constant form is alternating. -/
  skew_const : ∀ u w, J u w = -J w u
  /-- The constant form vanishes on the kernel. -/
  ker_const : ∀ u w, a u = 0 → a w = 0 → J u w = 0
  /-- The forms are alternating. -/
  skew : ∀ x ∈ U, ∀ u w, ω x u w = -ω x w u
  /-- The forms are closed on each fibre. -/
  closed : ∀ x ∈ U, ∀ u v w : F,
    fderiv ℂ ω x (0, u) v w + fderiv ℂ ω x (0, v) w u + fderiv ℂ ω x (0, w) u v = 0
  /-- The forms vanish on the kernel at its points. -/
  ker : ∀ x ∈ U, a x.2 = 0 → ∀ u w, a u = 0 → a w = 0 → ω x u w = 0

/-- The points whose segment of contraction lies in a set. -/
def segmentDomain (a : F →L[ℂ] F) (U : Set (P × F)) : Set (P × F) :=
  {x | ∀ t ∈ Icc (0 : ℝ) 1, (x.1, contraction a (t : ℂ) x.2) ∈ U}

/-- The points of the segment domain where all the interpolated forms are nondegenerate. -/
def moserDomain (J : F ≃L[ℂ] (F →L[ℂ] ℂ)) (a : F →L[ℂ] F) (U : Set (P × F))
    (ω : P × F → F →L[ℂ] F →L[ℂ] ℂ) : Set (P × F) :=
  {x ∈ segmentDomain a U | ∀ t ∈ Icc (0 : ℝ) 1,
    IsUnit ((J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).comp (moserForm J ω ((t : ℂ), x)))}

/-- Moser's field of the cone primitive of `ω - J`. -/
def darbouxField (J : F ≃L[ℂ] (F →L[ℂ] ℂ)) (a : F →L[ℂ] F)
    (ω : P × F → F →L[ℂ] F →L[ℂ] ℂ) : ℂ × (P × F) → F :=
  moserField J ω (conePrimitive a fun y => ω y - (J : F →L[ℂ] F →L[ℂ] ℂ))

/-- An integral curve of Moser's field in the fibre over `b`, inside the domain. -/
def IsMoserCurve (J : F ≃L[ℂ] (F →L[ℂ] ℂ)) (a : F →L[ℂ] F) (U : Set (P × F))
    (ω : P × F → F →L[ℂ] F →L[ℂ] ℂ) (b : P) (γ : ℝ → F) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, (b, γ t) ∈ moserDomain J a U ω ∧
    HasDerivWithinAt γ (darbouxField J a ω ((t : ℂ), (b, γ t))) (Icc 0 1) t

variable [FiniteDimensional ℂ P] [FiniteDimensional ℂ F]
variable {J : F ≃L[ℂ] (F →L[ℂ] ℂ)} {a : F →L[ℂ] F} {U : Set (P × F)}
  {ω : P × F → F →L[ℂ] F →L[ℂ] ℂ}

omit [FiniteDimensional ℂ P] [FiniteDimensional ℂ F] in
/-- Contractions compose. -/
theorem contraction_contraction (ha : ∀ z, a (a z) = a z) (s t : ℂ) (z : F) :
    contraction a s (contraction a t z) = contraction a (s * t) z := by
  simp [contraction, ha, smul_smul, sub_smul]
  abel

omit [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P] [FiniteDimensional ℂ F] in
/-- The segment domain lies in the set. -/
theorem segmentDomain_subset : segmentDomain a U ⊆ U := fun x hx => by
  simpa [contraction] using hx 1 (right_mem_Icc.2 zero_le_one)

omit [NormedSpace ℂ P] [FiniteDimensional ℂ P] [FiniteDimensional ℂ F] in
/-- The segment domain is open. -/
theorem isOpen_segmentDomain (hU : IsOpen U) : IsOpen (segmentDomain a U) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (P := fun (y : P × F) (t : ℝ) => (y.1, contraction a (t : ℂ) y.2) ∈ U) fun t ht => ?_
  have hc : Continuous fun q : (P × F) × ℝ => (q.1.1, contraction a (q.2 : ℂ) q.1.2) := by
    simp only [contraction, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]
    fun_prop
  exact (hU.preimage hc).mem_nhds (hx t ht)

namespace IsDarbouxData

variable (h : IsDarbouxData J a U ω)
include h

/-- The cone primitive of the difference with the constant form, on the segment domain. -/
theorem primitive_spec :
    let α := conePrimitive a fun y => ω y - (J : F →L[ℂ] F →L[ℂ] ℂ)
    AnalyticOnNhd ℂ α (segmentDomain a U) ∧ (∀ x ∈ segmentDomain a U, a x.2 = 0 → α x = 0) ∧
      (∀ x ∈ segmentDomain a U, a x.2 = 0 → ω x = (J : F →L[ℂ] F →L[ℂ] ℂ) →
        fderiv ℂ α x = 0) ∧
      ∀ x ∈ segmentDomain a U, ∀ u v,
        fderiv ℂ α x (0, u) v - fderiv ℂ α x (0, v) u = ω x u v - J u v := by
  intro α
  obtain ⟨h1, h2, h3, h4⟩ := conePrimitive_spec a (isOpen_segmentDomain h.isOpen)
    (fun x hx t ht s hs => by
      rw [contraction_contraction h.idem, ← Complex.ofReal_mul]
      exact hx _ ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩)
    h.idem (ω := fun y => ω y - (J : F →L[ℂ] F →L[ℂ] ℂ))
    ((h.analyticOn.mono segmentDomain_subset).sub analyticOnNhd_const)
    (fun x hx u v => by
      simp only [_root_.sub_apply, ContinuousLinearEquiv.coe_coe]
      rw [h.skew x (segmentDomain_subset hx), h.skew_const u v]
      ring)
    (fun x hx u v w => by
      rw [fderiv_sub_const]
      exact h.closed x (segmentDomain_subset hx) u v w)
    (fun x hx h0 u v hu hv => by
      simp [h.ker x (segmentDomain_subset hx) h0 u v hu hv, h.ker_const u v hu hv])
  exact ⟨h1, h2, fun x hx h0 he => h3 x hx h0 (by simp [he]), fun x hx u v => by
    simpa using h4 x hx u v⟩

omit [FiniteDimensional ℂ P] in
/-- The domain of the field is open. -/
theorem isOpen_moserDomain : IsOpen (moserDomain J a U ω) := by
  have := FiniteDimensional.complete ℂ F
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  refine Filter.inter_mem ((isOpen_segmentDomain h.isOpen).mem_nhds hx.1) ?_
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (P := fun (y : P × F) (t : ℝ) =>
      IsUnit ((J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).comp (moserForm J ω ((t : ℂ), y)))) fun t ht => ?_
  have hω : ContinuousAt (fun q : (P × F) × ℝ => ω q.1) (x, t) :=
    (h.analyticOn x (segmentDomain_subset hx.1)).continuousAt.comp_of_eq continuousAt_fst rfl
  have hc : ContinuousAt (fun q : (P × F) × ℝ =>
      (J.symm : (F →L[ℂ] ℂ) →L[ℂ] F).comp (moserForm J ω ((q.2 : ℂ), q.1))) (x, t) :=
    continuousAt_const.clm_comp (continuousAt_const.add
      ((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).smul
        (hω.sub continuousAt_const)))
  exact hc.preimage_mem_nhds (Units.isOpen.mem_nhds (hx.2 t ht))

/-- The field is analytic on the domain, at every time. -/
theorem analyticAt_darbouxField {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : P × F}
    (hx : x ∈ moserDomain J a U ω) : AnalyticAt ℂ (darbouxField J a ω) ((t : ℂ), x) :=
  analyticAt_moserField (hx.2 t ht) (h.analyticOn x (segmentDomain_subset hx.1))
    (h.primitive_spec.1 x hx.1)

/-- **Uniqueness.** Two curves of the field over the same parameter which meet at time `0` or at
time `1` agree. -/
theorem eqOn_of_isMoserCurve {b : P} {γ δ : ℝ → F} (hγ : IsMoserCurve J a U ω b γ)
    (hδ : IsMoserCurve J a U ω b δ) (he : γ 0 = δ 0 ∨ γ 1 = δ 1) : EqOn γ δ (Icc 0 1) := by
  have := FiniteDimensional.complete ℂ F
  have hγc : ContinuousOn γ (Icc 0 1) := fun t ht => (hγ t ht).2.continuousWithinAt
  have hδc : ContinuousOn δ (Icc 0 1) := fun t ht => (hδ t ht).2.continuousWithinAt
  set K : Set F := γ '' Icc 0 1 ∪ δ '' Icc 0 1 with hK
  have hKU : ∀ z ∈ K, (b, z) ∈ moserDomain J a U ω := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    exacts [(hγ t ht).1, (hδ t ht).1]
  let K' : Set (ℂ × (P × F)) := (((↑) : ℝ → ℂ) '' Icc 0 1) ×ˢ (Prod.mk b '' K)
  have hK' : IsCompact K' := (isCompact_Icc.image Complex.continuous_ofReal).prod
    (((isCompact_Icc.image_of_continuousOn hγc).union (isCompact_Icc.image_of_continuousOn hδc)
      ).image (by fun_prop))
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := darbouxField J a ω) hK' (by
      rintro q ⟨⟨t, ht, ht'⟩, z, hz, hz'⟩
      obtain ⟨C, s, hs, hs'⟩ := (h.analyticAt_darbouxField ht (hKU z hz)).contDiffAt
        (n := 1).exists_lipschitzOnWith
      rw [show q = ((t : ℂ), (b, z)) from Prod.ext ht'.symm hz'.symm]
      exact ⟨C, s, mem_nhdsWithin_of_mem_nhds hs, hs'⟩)
  have hLip : ∀ t ∈ Icc (0 : ℝ) 1,
      LipschitzOnWith L (fun z => darbouxField J a ω ((t : ℂ), (b, z))) K :=
        fun t ht z hz w hw => by
    refine (hL (x := ((t : ℂ), (b, z))) ⟨⟨t, ht, rfl⟩, z, hz, rfl⟩
      (y := ((t : ℂ), (b, w))) ⟨⟨t, ht, rfl⟩, w, hw, rfl⟩).trans_eq ?_
    simp [Prod.edist_eq]
  rcases he with he | he
  · exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => K)
      (fun t ht => hLip t (Ico_subset_Icc_self ht)) hγc
      (fun t ht => (hγ t (Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) hδc
      (fun t ht => (hδ t (Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) he
  · exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => K)
      (fun t ht => hLip t (Ioc_subset_Icc_self ht)) hγc
      (fun t ht => (hγ t (Ioc_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ht))
      (fun t ht => Or.inl ⟨t, Ioc_subset_Icc_self ht, rfl⟩) hδc
      (fun t ht => (hδ t (Ioc_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ht))
      (fun t ht => Or.inr ⟨t, Ioc_subset_Icc_self ht, rfl⟩) he

/-- The constant curve at a point of the kernel is a curve of the field. -/
theorem isMoserCurve_const {x : P × F} (hx : x ∈ moserDomain J a U ω) (h0 : a x.2 = 0) :
    IsMoserCurve J a U ω x.1 fun _ => x.2 := fun t _ => ⟨hx, by
  rw [darbouxField, moserField_eq_zero (h.primitive_spec.2.1 x hx.1 h0)]
  exact hasDerivWithinAt_const t _ _⟩

/-- The local flow near a base point, with the variational equation and Moser's identity. -/
theorem exists_local_flow {b₀ : P} (hb : (b₀, (0 : F)) ∈ U)
    (hω₀ : ω (b₀, 0) = (J : F →L[ℂ] F →L[ℂ] ℂ)) :
    ∃ (W : Set (P × F)) (φ : ℝ → P × F → F), IsOpen W ∧ (b₀, (0 : F)) ∈ W ∧
      DifferentiableOn ℂ (φ 1) W ∧ fderiv ℂ (φ 1) (b₀, 0) = ContinuousLinearMap.snd ℂ P F ∧
      ∀ x ∈ W, IsMoserCurve J a U ω x.1 (fun t => φ t x) ∧ φ 0 x = x.2 ∧
        ∀ u w, ω (x.1, φ 1 x) (fderiv ℂ (φ 1) x (0, u)) (fderiv ℂ (φ 1) x (0, w)) = J u w := by
  have := FiniteDimensional.complete ℂ F
  have := FiniteDimensional.complete ℂ (P × F)
  obtain ⟨hαa, hα0, hαd, hαp⟩ := h.primitive_spec
  let M := moserDomain J a U ω
  let G := darbouxField J a ω
  let v : ℝ → P × F → P × F := fun t x => ((0 : P), G ((t : ℂ), x))
  let v' : ℝ → P × F → (P × F) →L[ℂ] P × F := fun t x =>
    (ContinuousLinearMap.inr ℂ P F).comp (fderiv ℂ (fun y => G ((t : ℂ), y)) x)
  have hGd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ M, DifferentiableAt ℂ (fun y => G ((t : ℂ), y)) x :=
    fun t ht x hx => (h.analyticAt_darbouxField ht hx).differentiableAt.comp x (by fun_prop)
  have hG' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ M, fderiv ℂ (fun y => G ((t : ℂ), y)) x =
      (fderiv ℂ G ((t : ℂ), x)).comp (ContinuousLinearMap.inr ℂ ℂ (P × F)) := fun t ht x hx =>
    ((h.analyticAt_darbouxField ht hx).differentiableAt.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (t : ℂ) x)).fderiv
  have hcast : Continuous fun p : ℝ × (P × F) => ((p.1 : ℂ), p.2) := by fun_prop
  have hbase : (b₀, (0 : F)) ∈ segmentDomain a U := fun t _ => by simpa [contraction] using hb
  have hbM : (b₀, (0 : F)) ∈ M := ⟨hbase, fun t _ => isUnit_moserForm_of_eq hω₀⟩
  have ha0 : a ((b₀, (0 : F)) : P × F).2 = 0 := map_zero a
  obtain ⟨W, V, φ, hWo, hbW, -, -, hVM, -, hφ0, hφV, hφd, hφdiff, hφvar, hφb, -, -⟩ :=
    exists_flow (v := v) (v' := v') h.isOpen_moserDomain hbM
      (fun t ht x hx => by
        have h1 : HasFDerivAt (ContinuousLinearMap.inr ℂ P F ∘ fun y => G ((t : ℂ), y))
            (v' t x) x :=
          (ContinuousLinearMap.inr ℂ P F).hasFDerivAt.comp x (hGd t ht x hx).hasFDerivAt
        exact h1)
      (fun p hp => (continuousAt_const.prodMk ((h.analyticAt_darbouxField hp.1 hp.2).continuousAt
        |>.comp_of_eq (f := fun p : ℝ × (P × F) => ((p.1 : ℂ), p.2)) hcast.continuousAt rfl)
        ).continuousWithinAt)
      (ContinuousOn.congr (f := fun p : ℝ × (P × F) => (ContinuousLinearMap.inr ℂ P F).comp
          ((fderiv ℂ G ((p.1 : ℂ), p.2)).comp (ContinuousLinearMap.inr ℂ ℂ (P × F))))
        (fun p hp => (continuousAt_const.clm_comp
          (((h.analyticAt_darbouxField hp.1 hp.2).fderiv.continuousAt.comp_of_eq
            (f := fun p : ℝ × (P × F) => ((p.1 : ℂ), p.2)) hcast.continuousAt rfl).clm_comp
              continuousAt_const)).continuousWithinAt)
        fun p hp => congrArg (fun L => (ContinuousLinearMap.inr ℂ P F).comp L)
          (hG' p.1 hp.1 p.2 hp.2))
      (fun t ht => Prod.ext rfl (moserField_eq_zero (hα0 _ hbase ha0)))
      (fun t ht => by
        show (ContinuousLinearMap.inr ℂ P F).comp _ = 0
        rw [show fderiv ℂ (fun y => G ((t : ℂ), y)) (b₀, 0) = 0 from
          fderiv_moserField_eq_zero (h.analyticOn _ hb) (hαa _ hbase) (hα0 _ hbase ha0)
            (hαd _ hbase ha0 hω₀) hω₀, ContinuousLinearMap.comp_zero])
  -- the parameter stays
  have hfst : ∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, (φ t x).1 = x.1 := fun x hx t ht => by
    have hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => (φ s x).1) (0 : P) (Icc 0 1) r :=
      fun r hr => ((ContinuousLinearMap.fst ℂ P F).hasFDerivAt.restrictScalars ℝ
        ).comp_hasDerivWithinAt r (hφd x hx r hr)
    rw [constant_of_has_deriv_right_zero (fun r hr => (hd r hr).continuousWithinAt)
      (fun r hr => (hd r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hr)) t ht, hφ0 x hx]
  have hfib : ∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, (x.1, (φ t x).2) = φ t x := fun x hx t ht =>
    Prod.ext (hfst x hx t ht).symm rfl
  have hcurve : ∀ x ∈ W, IsMoserCurve J a U ω x.1 fun t => (φ t x).2 := fun x hx t ht => by
    rw [hfib x hx t ht]
    exact ⟨hVM (hφV t ht hx), ((ContinuousLinearMap.snd ℂ P F).hasFDerivAt.restrictScalars ℝ
      ).comp_hasDerivWithinAt t (hφd x hx t ht)⟩
  have hsnd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ W, HasFDerivAt (fun y => (φ t y).2)
      ((ContinuousLinearMap.snd ℂ P F).comp (fderiv ℂ (φ t) x)) x := fun t ht x hx =>
    (ContinuousLinearMap.snd ℂ P F).hasFDerivAt.comp x
      ((hφdiff t ht).differentiableAt (hWo.mem_nhds hx)).hasFDerivAt
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨W, fun t x => (φ t x).2, hWo, hbW,
    fun x hx => (hsnd 1 h01 x hx).differentiableAt.differentiableWithinAt, ?_,
    fun x hx => ⟨hcurve x hx, by simp [hφ0 x hx], fun u w => ?_⟩⟩
  · rw [(hsnd 1 h01 _ hbW).fderiv, (hφb 1 h01).2, ContinuousLinearMap.comp_id]
  let A : ℝ → F →L[ℂ] F := fun t => ((ContinuousLinearMap.snd ℂ P F).comp
    (fderiv ℂ (φ t) x)).comp (ContinuousLinearMap.inr ℂ P F)
  -- fibre vectors stay fibre vectors
  have hvert : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℂ (φ t) x (0, c) = ((0 : P), A t c) := by
    intro c t ht
    have hd : ∀ r ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => (fderiv ℂ (φ s) x (0, c)).1) (0 : P) (Icc 0 1) r :=
      fun r hr => ((ContinuousLinearMap.fst ℂ P F).hasFDerivAt.restrictScalars ℝ
        ).comp_hasDerivWithinAt r ((hφvar x hx (0, c)).2 r hr)
    refine Prod.ext ?_ rfl
    rw [constant_of_has_deriv_right_zero (fun r hr => (hd r hr).continuousWithinAt)
      (fun r hr => (hd r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hr)) t ht, (hφvar x hx (0, c)).1]
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : F, HasDerivWithinAt (fun r => A r c)
      (fderiv ℂ (fun y => G ((t : ℂ), y)) (x.1, (φ t x).2) (0, A t c)) (Icc 0 1) t := by
    intro t ht c
    have hd : HasDerivWithinAt (fun r => A r c)
        ((v' t (φ t x) (fderiv ℂ (φ t) x (0, c))).2) (Icc 0 1) t :=
      ((ContinuousLinearMap.snd ℂ P F).hasFDerivAt.restrictScalars ℝ
        ).comp_hasDerivWithinAt t ((hφvar x hx (0, c)).2 t ht)
    rw [hvert c t ht, ← hfib x hx t ht] at hd
    exact hd
  have key := moser_pullback_eq (U := M) (α := conePrimitive a fun y => ω y - J)
    h.isOpen_moserDomain (J : F →L[ℂ] F →L[ℂ] ℂ) h.skew_const
    (fun y hy => (h.analyticOn y (segmentDomain_subset hy.1)).differentiableAt)
    (fun y hy => h.skew y (segmentDomain_subset hy.1))
    (fun y hy => h.closed y (segmentDomain_subset hy.1))
    (fun y hy => (hαa y hy.1).differentiableAt) (fun y hy => hαp y hy.1) (v := G)
    (fun t ht y hy => moserForm_moserField (hy.2 t ht)) hGd
    (fun t ht => (hcurve x hx t ht).1) (fun t ht => (hcurve x hx t ht).2) hA
    (by ext c; exact congrArg Prod.snd (hφvar x hx (0, c)).1) u w
  rw [(hsnd 1 h01 x hx).fderiv]
  exact key

end IsDarbouxData

/-- **Darboux coordinates along the zero section, in families.** Near all the base points there is
one holomorphic map of the fibres which fixes the kernel of `a`, is injective with open image on
each fibre, pulls the forms back to the constant form, and sends a point to the end of its curve
of Moser's field, the only such curve from it. -/
theorem exists_darboux (h : IsDarbouxData J a U ω) {D : Set P} (hD : ∀ b ∈ D, (b, (0 : F)) ∈ U)
    (hω₀ : ∀ b ∈ D, ω (b, 0) = (J : F →L[ℂ] F →L[ℂ] ℂ)) :
    ∃ (S : Set (P × F)) (Φ : P × F → F), IsOpen S ∧ S ⊆ U ∧ AnalyticOnNhd ℂ Φ S ∧
      (∀ b ∈ D, (b, (0 : F)) ∈ S ∧ Φ (b, 0) = 0 ∧ ∀ u, fderiv ℂ Φ (b, 0) (0, u) = u) ∧
      (∀ x ∈ S, (x.1, Φ x) ∈ U ∧ (a (Φ x) = 0 ↔ a x.2 = 0) ∧ (a x.2 = 0 → Φ x = x.2) ∧
        (∀ u w, ω (x.1, Φ x) (fderiv ℂ Φ x (0, u)) (fderiv ℂ Φ x (0, w)) = J u w) ∧
        (∃ γ, IsMoserCurve J a U ω x.1 γ ∧ γ 0 = x.2 ∧ γ 1 = Φ x) ∧
        ∀ γ, IsMoserCurve J a U ω x.1 γ → γ 0 = x.2 → γ 1 = Φ x) ∧
      (∀ b z₁ z₂, (b, z₁) ∈ S → (b, z₂) ∈ S → Φ (b, z₁) = Φ (b, z₂) → z₁ = z₂) ∧
      ∀ b, IsOpen ((fun z => Φ (b, z)) '' {z | (b, z) ∈ S}) := by
  classical
  have := FiniteDimensional.complete ℂ F
  choose W φ hWo hbW hdiff hfd hW using fun b : D => h.exists_local_flow (hD b b.2) (hω₀ b b.2)
  let Φ : P × F → F := fun x =>
    if hγ : ∃ γ, IsMoserCurve J a U ω x.1 γ ∧ γ 0 = x.2 then Classical.choose hγ 1 else x.2
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hΦ : ∀ x γ, IsMoserCurve J a U ω x.1 γ → γ 0 = x.2 → γ 1 = Φ x := fun x γ hγ h0 => by
    have hex : ∃ δ, IsMoserCurve J a U ω x.1 δ ∧ δ 0 = x.2 := ⟨γ, hγ, h0⟩
    obtain ⟨hc1, hc2⟩ := Classical.choose_spec hex
    simp only [Φ, dif_pos hex]
    exact h.eqOn_of_isMoserCurve hγ hc1 (Or.inl (h0.trans hc2.symm)) h01
  set S : Set (P × F) := ⋃ b, W b with hS
  have hloc : ∀ x ∈ S, ∃ b, x ∈ W b ∧ Φ =ᶠ[𝓝 x] φ b 1 := fun x hx => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    exact ⟨b, hb, eventually_of_mem ((hWo b).mem_nhds hb) fun y hy =>
      (hΦ y _ (hW b y hy).1 (hW b y hy).2.1).symm⟩
  have hcurve : ∀ x ∈ S, ∃ γ, IsMoserCurve J a U ω x.1 γ ∧ γ 0 = x.2 ∧ γ 1 = Φ x := fun x hx => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    exact ⟨_, (hW b x hb).1, (hW b x hb).2.1, hΦ x _ (hW b x hb).1 (hW b x hb).2.1⟩
  have hpull : ∀ x ∈ S, ∀ u w,
      ω (x.1, Φ x) (fderiv ℂ Φ x (0, u)) (fderiv ℂ Φ x (0, w)) = J u w := fun x hx u w => by
    obtain ⟨b, hb, he⟩ := hloc x hx
    rw [he.fderiv_eq, he.eq_of_nhds]
    exact (hW b x hb).2.2 u w
  have hmem : ∀ x ∈ S, x ∈ moserDomain J a U ω := fun x hx => by
    obtain ⟨γ, hγ, h0, -⟩ := hcurve x hx
    simpa [h0] using (hγ 0 h00).1
  have hfix : ∀ x ∈ S, a x.2 = 0 → Φ x = x.2 := fun x hx h0 =>
    (hΦ x _ (h.isMoserCurve_const (hmem x hx) h0) rfl).symm
  have han : AnalyticOnNhd ℂ Φ S :=
    StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn (isOpen_iUnion hWo) fun x hx => by
      obtain ⟨b, hb, he⟩ := hloc x hx
      exact (((hdiff b).differentiableAt ((hWo b).mem_nhds hb)).congr_of_eventuallyEq he
        ).differentiableWithinAt
  refine ⟨S, Φ, isOpen_iUnion hWo, fun x hx => segmentDomain_subset (hmem x hx).1, han,
    fun b hb => ?_, fun x hx => ⟨?_, ⟨fun h0 => ?_, fun h0 => by rw [hfix x hx h0, h0]⟩,
      hfix x hx, hpull x hx, hcurve x hx, hΦ x⟩, fun b z₁ z₂ h₁ h₂ he => ?_, fun b => ?_⟩
  · have hx : (b, (0 : F)) ∈ W ⟨b, hb⟩ := hbW ⟨b, hb⟩
    refine ⟨mem_iUnion.2 ⟨_, hx⟩, hfix _ (mem_iUnion.2 ⟨_, hx⟩) (map_zero a), fun u => ?_⟩
    have he : Φ =ᶠ[𝓝 (b, (0 : F))] φ ⟨b, hb⟩ 1 :=
      eventually_of_mem ((hWo _).mem_nhds hx) fun y hy =>
        (hΦ y _ (hW _ y hy).1 (hW _ y hy).2.1).symm
    rw [he.fderiv_eq, hfd ⟨b, hb⟩]
    rfl
  · obtain ⟨γ, hγ, -, h1⟩ := hcurve x hx
    rw [← h1]
    exact segmentDomain_subset (hγ 1 h01).1.1
  · obtain ⟨γ, hγ, hγ0, h1⟩ := hcurve x hx
    have hconst := h.isMoserCurve_const (x := (x.1, γ 1)) (hγ 1 h01).1 (h1 ▸ h0)
    rw [← hγ0, h.eqOn_of_isMoserCurve hγ hconst (Or.inr rfl) h00, h1]
    exact h0
  · obtain ⟨γ₁, hγ₁, h₁0, h₁1⟩ := hcurve _ h₁
    obtain ⟨γ₂, hγ₂, h₂0, h₂1⟩ := hcurve _ h₂
    exact h₁0.symm.trans ((h.eqOn_of_isMoserCurve hγ₁ hγ₂
      (Or.inr (h₁1.trans (he.trans h₂1.symm))) h00).trans h₂0)
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    set A : F →L[ℂ] F := (fderiv ℂ Φ (b, z)).comp (ContinuousLinearMap.inr ℂ P F) with hA
    have hinj : Injective (A : F →ₗ[ℂ] F) := (injective_iff_map_eq_zero _).2 fun u hu =>
      J.injective (by
        ext w
        rw [map_zero, _root_.zero_apply, ← hpull (b, z) hz u w]
        have hu' : fderiv ℂ Φ (b, z) (0, u) = 0 := hu
        rw [hu', map_zero, _root_.zero_apply])
    let e : F ≃L[ℂ] F := (LinearEquiv.ofInjectiveEndo (A : F →ₗ[ℂ] F) hinj).toContinuousLinearEquiv
    have he : (e : F →L[ℂ] F) = A := by ext u; rfl
    have hs : HasStrictFDerivAt (fun z => Φ (b, z)) (e : F →L[ℂ] F) z := by
      rw [he]
      exact ((han (b, z) hz).hasStrictFDerivAt).comp z ((hasStrictFDerivAt_const b z).prodMk
        (hasStrictFDerivAt_id z))
    rw [← hs.map_nhds_eq_of_equiv]
    exact image_mem_map (((isOpen_iUnion hWo).preimage (by fun_prop)).mem_nhds hz)

end FarTopology.SkeinFloer
