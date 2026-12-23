import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.Linking.GaussPhase
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSquare

/-!
# Linking numbers of a band sum

A band sum links every loop as the two summands do with fixed signs, and its framing number is
the sum of theirs plus or minus twice their linking number.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

/-- A smooth closed curve without double points with a unit framing. -/
structure IsFramedLoop (γ u : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  simple : IsSimpleLoop γ
  smooth : ContDiff ℝ ∞ γ
  deriv_ne_zero : ∀ t, deriv γ t ≠ 0
  isFraming : IsFraming γ u

/-- The unit vector field in the direction of `v`. -/
def unitField (v : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ‖v t‖⁻¹ • v t

lemma IsFraming.ne_zero {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} (hv : IsFraming γ v) (t : ℝ) :
    v t ≠ 0 := fun h => hv.ne_smul_deriv t 0 (by simp [h])

lemma IsFraming.smul_pos {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} (hv : IsFraming γ v) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hp : Function.Periodic c 1) (h0 : ∀ t, 0 < c t) :
    IsFraming γ fun t => c t • v t where
  smooth := hc.smul hv.smooth
  periodic t := by simp [hp t, hv.periodic t]
  ne_smul_deriv t d h := hv.ne_smul_deriv t ((c t)⁻¹ * d) (by
    rw [mul_smul, ← h, inv_smul_smul₀ (h0 t).ne'])

lemma IsFraming.unit {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} (hv : IsFraming γ v) :
    IsFraming γ (unitField v) :=
  hv.smul_pos ((hv.smooth.norm ℝ hv.ne_zero).inv fun t => norm_ne_zero_iff.2 (hv.ne_zero t))
    (fun t => by simp [hv.periodic t]) fun t => inv_pos.2 (norm_pos_iff.2 (hv.ne_zero t))

/-- A framing and the unit field along it have the same small shifts up to deformation. -/
lemma HasPushOffLinking.unit {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hp : Function.Periodic γ 1) (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k)
    (hreg : ∀ t, deriv γ t ≠ 0) (hv : IsFraming γ v) {k : ℤ} (h : HasPushOffLinking γ v k) :
    HasPushOffLinking γ (unitField v) k := by
  let c : ℝ → ℝ → ℝ := fun s t =>
    1 - Real.smoothTransition s + Real.smoothTransition s * ‖v t‖⁻¹
  have hc : ContDiff ℝ ∞ (Function.uncurry c) := by
    have hn : ContDiff ℝ ∞ fun t => ‖v t‖⁻¹ :=
      (hv.smooth.norm ℝ hv.ne_zero).inv fun t => norm_ne_zero_iff.2 (hv.ne_zero t)
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact (contDiff_const.sub hs).add (hs.mul (hn.comp contDiff_snd))
  have hpos : ∀ s t, 0 < c s t := fun s t => by
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    have h2 : 0 < ‖v t‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hv.ne_zero t))
    rcases h0.eq_or_lt with e | e
    · simp [c, ← e]
    · simp only [c]
      nlinarith [mul_pos e h2]
  have := HasPushOffLinking.of_family (Γ := fun _ => γ) (W := fun s t => c s t • v t)
    (hγ.comp contDiff_snd) (hc.smul (hv.smooth.comp contDiff_snd)) (fun _ => hp)
    (fun _ => hinj) (fun _ => hreg)
    (fun s => hv.smul_pos (hc.comp (contDiff_const.prodMk contDiff_id))
      (fun t => by simp [c, hv.periodic t]) (hpos s)) (k := k) (by simpa [c] using h)
  simpa [c, show unitField v = fun t => ‖v t‖⁻¹ • v t from rfl] using this

/-- The data of a band sum `γ` of `γ₁` and `γ₂` in the chart `φ`, with unit framings. -/
structure IsBandSum (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (γ₁ u₁ γ₂ u₂ γ u : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  chart : IsBandChart φ
  loop₁ : IsFramedLoop γ₁ u₁
  loop₂ : IsFramedLoop γ₂ u₂
  loop : IsFramedLoop γ u
  side₁ : φ ⁻¹' range γ₁ ∩ bandCube = bandSide (-1)
  side₂ : φ ⁻¹' range γ₂ ∩ bandCube = bandSide 1
  disjoint : Disjoint (range γ₁) (range γ₂)
  inside : φ ⁻¹' range γ ∩ bandCube ⊆ {q | q 2 = 0}
  outside : range γ \ φ '' bandCube = (range γ₁ ∪ range γ₂) \ φ '' bandCube
  vertical₁ : ∀ t, ∀ q ∈ bandSquare, φ q = γ₁ t → u₁ t = chart.vertical q
  vertical₂ : ∀ t, ∀ q ∈ bandSquare, φ q = γ₂ t → u₂ t = chart.vertical q
  vertical : ∀ t, ∀ q ∈ bandSquare, φ q = γ t → u t = chart.vertical q
  keeps₁ : ∀ t s, γ t ∉ φ '' bandCube → γ t = γ₁ s → u t = u₁ s
  keeps₂ : ∀ t s, γ t ∉ φ '' bandCube → γ t = γ₂ s → u t = u₂ s

lemma IsFramedLoop.isClosed_range {γ u : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsFramedLoop γ u) :
    IsClosed (range γ) := by
  have : range γ = γ '' Icc 0 1 := (h.simple.periodic.image_Icc one_pos 0).symm.trans (by norm_num)
  rw [this]
  exact (isCompact_Icc.image h.simple.continuous).isClosed

lemma IsFramedLoop.field_eq {γ u : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsFramedLoop γ u) {s t : ℝ}
    (e : γ s = γ t) : u s = u t := by
  obtain ⟨k, rfl⟩ := h.simple.eq_imp s t e
  simpa using (h.isFraming.periodic.int_mul k s).symm

/-- Small shifts along a continuous periodic field keep away from a disjoint closed set. -/
lemma eventually_shift_notMem {γ u : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ)
    (hγp : Function.Periodic γ 1) (hu : Continuous u) (hup : Function.Periodic u 1)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsClosed S) (hd : ∀ t, γ t ∉ S) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t, γ t + r • u t ∉ S := by
  have hc : Continuous fun p : ℝ × ℝ => γ p.2 + p.1 • u p.2 :=
    (hγ.comp continuous_snd).add (continuous_fst.smul (hu.comp continuous_snd))
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun r t => γ t + r • u t ∉ S) fun t (_ : t ∈ Icc (0 : ℝ) 1) =>
      hc.continuousAt.eventually_mem (hS.isOpen_compl.mem_nhds
        (show γ t + (0 : ℝ) • u t ∈ Sᶜ by simpa using hd t))] with r hr t
  have hper : Function.Periodic (fun t => γ t + r • u t) 1 := fun x => by simp [hγp x, hup x]
  obtain ⟨t', ht', e⟩ := hper.exists_mem_Ico₀ one_pos t
  rw [e]
  exact hr t' (Ico_subset_Icc_self ht')

/-- The winding of a function along `γ` is `a` times that along `γ₁` plus `b` times that along
`γ₂`, if it has no zero and is continuous on the square of the chart. -/
def AddsWindings (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (γ₁ γ₂ γ : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : ℤˣ) : Prop :=
  ∀ {h : EuclideanSpace ℝ (Fin 3) → ℂ}, (∀ x, h x ≠ 0) →
    Continuous (fun q => h (φ (clampSquare q))) → ∀ {k₁ k₂ k : ℤ},
    HasLogShift (fun t => h (γ₁ t)) k₁ → HasLogShift (fun t => h (γ₂ t)) k₂ →
    HasLogShift (fun t => h (γ t)) k → k = a * k₁ + b * k₂

/-- A function that has no zero and is continuous on the square of a chart has a logarithm
there. -/
lemma IsBandChart.exists_log {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsBandChart φ) {h : EuclideanSpace ℝ (Fin 3) → ℂ} (h0 : ∀ x, h x ≠ 0)
    (hc : Continuous fun q => h (φ (clampSquare q))) :
    ∃ Λ : EuclideanSpace ℝ (Fin 3) → ℂ, ContinuousOn Λ (φ '' bandSquare) ∧
      ∀ x ∈ φ '' bandSquare, Complex.exp (Λ x) = h x := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun q => ⟨h (φ (clampSquare q)), h0 _⟩, hc.subtype_mk _⟩ : C(EuclideanSpace ℝ (Fin 3), _))
    (0 : EuclideanSpace ℝ (Fin 3)) (Complex.log (h (φ (clampSquare 0))))
    (Subtype.ext (by simp [Complex.exp_log (h0 _)]))
  refine ⟨fun x => F (Function.invFun φ x), ?_, ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact (F.continuous.continuousAt.comp (hφ.continuous_invFun q)).continuousWithinAt
  · rintro _ ⟨q, hq, rfl⟩
    have := congrArg Subtype.val (congrFun hF q)
    simp only [Function.comp, ContinuousMap.coe_mk] at this
    simp only [Function.leftInverse_invFun hφ.injective q, this, clampSquare_of_mem hq]

namespace IsBandSum

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {γ₁ u₁ γ₂ u₂ γ u : ℝ → EuclideanSpace ℝ (Fin 3)} (H : IsBandSum φ γ₁ u₁ γ₂ u₂ γ u)

include H

lemma mem_square_of_mem {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ range γ ∨ x ∈ range γ₁ ∨ x ∈ range γ₂) (hc : x ∈ φ '' bandCube) :
    x ∈ φ '' bandSquare := by
  obtain ⟨q, hq, rfl⟩ := hc
  refine ⟨q, ⟨hq, ?_⟩, rfl⟩
  rcases hx with h | h | h
  · exact H.inside ⟨h, hq⟩
  · exact (H.side₁ ▸ ⟨h, hq⟩ : q ∈ bandSide (-1)).2.2
  · exact (H.side₂ ▸ ⟨h, hq⟩ : q ∈ bandSide 1).2.2

omit H in
lemma isConnected_bandSide {a : ℝ} : IsConnected (bandSide a) := by
  have he : bandSide a = (fun y : ℝ => (!₂[a, y, 0] : EuclideanSpace ℝ (Fin 3))) '' Icc (-2) 2 := by
    ext q
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨q 1, abs_le.1 h1, by ext i; fin_cases i <;> simp [h0, h2]⟩
    · rintro ⟨y, hy, rfl⟩
      simp [bandSide, abs_le.2 hy]
  rw [he]
  exact (isConnected_Icc (by norm_num)).image _ (by fun_prop)

omit H in
lemma isConnected_inter_square (hφ : IsBandChart φ) {δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hδ : IsSimpleLoop δ) {a : ℝ} (hpre : φ ⁻¹' range δ ∩ bandCube = bandSide a) :
    IsConnected (range δ ∩ φ '' bandSquare) ∧ ¬ range δ ⊆ φ '' bandSquare := by
  have he : range δ ∩ φ '' bandSquare = φ '' bandSide a := by
    ext x
    constructor
    · rintro ⟨hx, q, hq, rfl⟩
      exact ⟨q, hpre ▸ ⟨hx, hq.1⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have := hpre.symm ▸ hq
      exact ⟨this.1, q, ⟨this.2, hq.2.2⟩, rfl⟩
  refine ⟨he ▸ isConnected_bandSide.image φ hφ.smooth.continuous.continuousOn, fun hsub => ?_⟩
  have hmem : ∀ t, Function.invFun φ (δ t) ∈ bandSide a ∧ φ (Function.invFun φ (δ t)) = δ t :=
    fun t => by
      obtain ⟨q, hq, e⟩ := hsub (mem_range_self t)
      rw [← e, Function.leftInverse_invFun hφ.injective q]
      exact ⟨hpre ▸ ⟨⟨t, e.symm⟩, hq.1⟩, rfl⟩
  refine IsSimpleLoop.false_of_real (f := fun t => Function.invFun φ (δ t) 1)
    ⟨continuous_iff_continuousAt.2 fun t => ?_, fun t => by simp [hδ.periodic t], ?_⟩
  · have := (hφ.continuous_invFun (Function.invFun φ (δ t)))
    rw [(hmem t).2] at this
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt.comp
      this).comp hδ.continuous.continuousAt
  · intro s t h
    refine hδ.eq_imp s t ?_
    rw [← (hmem s).2, ← (hmem t).2]
    congr 1
    ext i
    fin_cases i
    · exact (hmem s).1.1.trans (hmem t).1.1.symm
    · exact h
    · exact (hmem s).1.2.2.trans (hmem t).1.2.2.symm

/-- Windings along the band sum add up with signs that do not depend on the function. -/
lemma exists_addsWindings : ∃ a b : ℤˣ, AddsWindings φ γ₁ γ₂ γ a b := by
  obtain ⟨c₁, o₁⟩ := isConnected_inter_square H.chart H.loop₁.simple H.side₁
  obtain ⟨c₂, o₂⟩ := isConnected_inter_square H.chart H.loop₂.simple H.side₂
  have hout : range γ \ φ '' bandSquare = (range γ₁ ∪ range γ₂) \ φ '' bandSquare := by
    have hsub : φ '' bandSquare ⊆ φ '' bandCube := image_mono inter_subset_left
    refine Subset.antisymm (fun x ⟨hx, hn⟩ => ⟨?_, hn⟩) fun x ⟨hx, hn⟩ => ⟨?_, hn⟩
    · exact (H.outside ▸ ⟨hx, fun hc => hn (H.mem_square_of_mem (.inl hx) hc)⟩ :
        x ∈ (range γ₁ ∪ range γ₂) \ φ '' bandCube).1
    · exact (H.outside.symm ▸ ⟨hx, fun hc => hn (H.mem_square_of_mem (.inr hx) hc)⟩ :
        x ∈ range γ \ φ '' bandCube).1
  obtain ⟨a, b, hab⟩ := exists_eq_add_of_bandSum H.loop₁.simple H.loop₂.simple H.loop.simple
    H.chart.isClosed_image H.disjoint c₁ c₂ o₁ o₂ hout
  refine ⟨a, b, fun {h} h0 hc {k₁ k₂ k} w₁ w₂ w => ?_⟩
  obtain ⟨Λ, hΛ, heΛ⟩ := H.chart.exists_log h0 hc
  exact hab hΛ heΛ w₁ w₂ w

lemma range_subset {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ range γ) :
    x ∈ φ '' bandSquare ∨ x ∈ range γ₁ ∨ x ∈ range γ₂ := by
  by_cases hc : x ∈ φ '' bandCube
  · exact .inl (H.mem_square_of_mem (.inl hx) hc)
  · exact .inr (H.outside ▸ ⟨hx, hc⟩ : x ∈ (range γ₁ ∪ range γ₂) \ φ '' bandCube).1

/-- A loop avoiding the band links the band sum as it links the summands, up to the signs. -/
lemma linkingNumber_eq {a b : ℤˣ} (hab : AddsWindings φ γ₁ γ₂ γ a b)
    {δ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : AreDisjointLoops δ γ)
    (h₁ : AreDisjointLoops δ γ₁) (h₂ : AreDisjointLoops δ γ₂)
    (hQ : ∀ t, δ t ∉ φ '' bandSquare) :
    linkingNumber h = a * linkingNumber h₁ + b * linkingNumber h₂ :=
  hab (gaussPhase_ne_zero δ)
    (continuous_gaussPhase_comp h.contDiff_left h.periodic_left
      (H.chart.smooth.continuous.comp continuous_clampSquare)
      fun q s e => hQ s ⟨_, clampSquare_mem q, e.symm⟩)
    (hasLogShift_gaussPhase h₁) (hasLogShift_gaussPhase h₂) (hasLogShift_gaussPhase h)

/-- All small shifts along the unit fields miss the band and the two summands. -/
lemma eventually_notMem : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    (∀ q ∈ bandSquare,
      φ q + r • H.chart.vertical q ∉ φ '' bandSquare ∪ (range γ₁ ∪ range γ₂)) ∧
    (∀ t, γ₁ t + r • u₁ t ∉ φ '' bandSquare ∪ (range γ₁ ∪ range γ₂)) ∧
    (∀ t, γ₂ t + r • u₂ t ∉ φ '' bandSquare ∪ (range γ₁ ∪ range γ₂)) ∧
    ∀ t, γ t + r • u t ∉ φ '' bandSquare ∪ (range γ₁ ∪ range γ₂) := by
  have self : ∀ {δ v}, IsFramedLoop δ v → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t, δ t + r • v t ∉ range δ :=
    fun {δ v} hδ => ((eventually_areDisjointLoops_pushOff (Γ := fun _ => δ) (W := fun _ => v)
      (hδ.smooth.comp contDiff_snd) (hδ.isFraming.smooth.comp contDiff_snd)
      (fun _ => hδ.simple.periodic) (fun _ => hδ.isFraming.periodic) (fun _ => hδ.simple.eq_imp)
      (fun _ => hδ.deriv_ne_zero) fun _ => hδ.isFraming.ne_smul_deriv).filter_mono
        (nhdsWithin_mono _ fun _ => ne_of_gt)).mono fun r hr t ⟨s, hs⟩ =>
          (hr 0 (left_mem_Icc.2 zero_le_one)).apply_ne s t hs
  have other₁ := (eventually_shift_notMem H.loop₁.simple.continuous H.loop₁.simple.periodic
    H.loop₁.isFraming.smooth.continuous H.loop₁.isFraming.periodic H.loop₂.isClosed_range
    fun t h => disjoint_left.1 H.disjoint (mem_range_self t) h).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have other₂ := (eventually_shift_notMem H.loop₂.simple.continuous H.loop₂.simple.periodic
    H.loop₂.isFraming.smooth.continuous H.loop₂.isFraming.periodic H.loop₁.isClosed_range
    fun t h => disjoint_left.1 H.disjoint h (mem_range_self t)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [H.chart.eventually_square_notMem,
    H.chart.eventually_square_notMem_range H.loop₁.simple (H.loop₁.smooth.of_le (by simp))
      H.loop₁.deriv_ne_zero H.side₁,
    H.chart.eventually_square_notMem_range H.loop₂.simple (H.loop₂.smooth.of_le (by simp))
      H.loop₂.deriv_ne_zero H.side₂,
    H.chart.eventually_curve_notMem H.loop₁.simple (H.loop₁.smooth.of_le (by simp))
      H.loop₁.deriv_ne_zero H.side₁ H.loop₁.isFraming.smooth.continuous H.loop₁.isFraming.periodic
      H.vertical₁,
    H.chart.eventually_curve_notMem H.loop₂.simple (H.loop₂.smooth.of_le (by simp))
      H.loop₂.deriv_ne_zero H.side₂ H.loop₂.isFraming.smooth.continuous H.loop₂.isFraming.periodic
      H.vertical₂,
    self H.loop₁, self H.loop₂, other₁, other₂] with r q0 q1 q2 c1 c2 s1 s2 o1 o2
  have hq : ∀ q ∈ bandSquare,
      φ q + r • H.chart.vertical q ∉ φ '' bandSquare ∪ (range γ₁ ∪ range γ₂) := by
    intro q hq
    rintro (h | h | h)
    exacts [q0 q hq h, q1 q hq h, q2 q hq h]
  have g1 : ∀ t, γ₁ t + r • u₁ t ∉ φ '' bandSquare ∪ (range γ₁ ∪ range γ₂) := by
    intro t
    rintro (h | h | h)
    · obtain ⟨q, hq', e⟩ := c1 t h
      exact hq q hq' (.inl (by rwa [← H.vertical₁ t q hq' e, e]))
    · exact s1 t h
    · exact o1 t h
  have g2 : ∀ t, γ₂ t + r • u₂ t ∉ φ '' bandSquare ∪ (range γ₁ ∪ range γ₂) := by
    intro t
    rintro (h | h | h)
    · obtain ⟨q, hq', e⟩ := c2 t h
      exact hq q hq' (.inl (by rwa [← H.vertical₂ t q hq' e, e]))
    · exact o2 t h
    · exact s2 t h
  refine ⟨hq, g1, g2, fun t => ?_⟩
  by_cases hc : γ t ∈ φ '' bandCube
  · obtain ⟨q, hq', e⟩ := H.mem_square_of_mem (.inl (mem_range_self t)) hc
    rw [← e, H.vertical t q hq' e]
    exact hq q hq'
  · rcases (H.outside ▸ ⟨mem_range_self t, hc⟩ :
        γ t ∈ (range γ₁ ∪ range γ₂) \ φ '' bandCube).1 with ⟨s, e⟩ | ⟨s, e⟩
    · rw [H.keeps₁ t s hc e.symm, ← e]
      exact g1 s
    · rw [H.keeps₂ t s hc e.symm, ← e]
      exact g2 s

open scoped Classical in
/-- The common unit field on the square and the two summands. -/
def field (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if x ∈ φ '' bandSquare then H.chart.vertical (Function.invFun φ x)
  else if h : x ∈ range γ₁ then u₁ h.choose
  else if h : x ∈ range γ₂ then u₂ h.choose
  else 0

lemma field_chart {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ bandSquare) :
    H.field (φ q) = H.chart.vertical q := by
  rw [field, if_pos (mem_image_of_mem φ hq), Function.leftInverse_invFun H.chart.injective q]

lemma field_left (t : ℝ) : H.field (γ₁ t) = u₁ t := by
  by_cases h : γ₁ t ∈ φ '' bandSquare
  · obtain ⟨q, hq, e⟩ := h
    rw [← e, H.field_chart hq, H.vertical₁ t q hq e]
  · rw [field, if_neg h, dif_pos (mem_range_self t)]
    exact H.loop₁.field_eq (mem_range_self (f := γ₁) t).choose_spec

lemma field_right (t : ℝ) : H.field (γ₂ t) = u₂ t := by
  by_cases h : γ₂ t ∈ φ '' bandSquare
  · obtain ⟨q, hq, e⟩ := h
    rw [← e, H.field_chart hq, H.vertical₂ t q hq e]
  · rw [field, if_neg h, dif_neg fun h' => disjoint_left.1 H.disjoint h' (mem_range_self t),
      dif_pos (mem_range_self t)]
    exact H.loop₂.field_eq (mem_range_self (f := γ₂) t).choose_spec

lemma field_sum (t : ℝ) : H.field (γ t) = u t := by
  by_cases hc : γ t ∈ φ '' bandCube
  · obtain ⟨q, hq, e⟩ := H.mem_square_of_mem (.inl (mem_range_self t)) hc
    rw [← e, H.field_chart hq, H.vertical t q hq e]
  · rcases (H.outside ▸ ⟨mem_range_self t, hc⟩ :
        γ t ∈ (range γ₁ ∪ range γ₂) \ φ '' bandCube).1 with ⟨s, e⟩ | ⟨s, e⟩
    · rw [← e, H.field_left, H.keeps₁ t s hc e.symm]
    · rw [← e, H.field_right, H.keeps₂ t s hc e.symm]

/-- The framing number of a band sum is the sum of those of the summands plus or minus twice their
linking number. -/
lemma pushOffLinking_eq {a b : ℤˣ} (hab : AddsWindings φ γ₁ γ₂ γ a b)
    (hd : AreDisjointLoops γ₁ γ₂) {k₁ k₂ k : ℤ} (h₁ : HasPushOffLinking γ₁ u₁ k₁)
    (h₂ : HasPushOffLinking γ₂ u₂ k₂) (h : HasPushOffLinking γ u k) :
    k = k₁ + k₂ + 2 * ((a * b : ℤˣ) : ℤ) * linkingNumber hd := by
  obtain ⟨ρ, hρ, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (H.eventually_notMem.and (h₁.and (h₂.and h)))
  have hr : ρ / 2 ∈ Ioo (0 : ℝ) ρ := ⟨half_pos hρ, half_lt_self hρ⟩
  obtain ⟨⟨hq, g1, g2, g⟩, e1, e2, e⟩ := hIoo hr
  set r := ρ / 2
  have smooth_shift : ∀ {δ v}, IsFramedLoop δ v → ∀ c : ℝ,
      ContDiff ℝ 1 (fun t => δ t + c • v t) ∧ Function.Periodic (fun t => δ t + c • v t) 1 :=
    fun hδ c => ⟨(hδ.smooth.add (hδ.isFraming.smooth.const_smul c)).of_le (by simp), fun t => by
      simp [hδ.simple.periodic t, hδ.isFraming.periodic t]⟩
  have sub : ∀ s, γ s ∈ φ '' bandSquare ∪ (range γ₁ ∪ range γ₂) := fun s =>
    H.range_subset (mem_range_self s)
  have dis : ∀ {δ v δ' v'} (_ : IsFramedLoop δ v) (_ : IsFramedLoop δ' v') (c : ℝ),
      (∀ s t, δ' s ≠ δ t + c • v t) → AreDisjointLoops δ' fun t => δ t + c • v t :=
    fun {δ v δ' v'} hδ hδ' c hne =>
      ⟨hδ'.smooth.of_le (by simp), (smooth_shift hδ c).1, hδ'.simple.periodic,
        (smooth_shift hδ c).2, hne⟩
  have d01 := dis H.loop₁ H.loop r fun s t e => g1 t (e ▸ sub s)
  have d02 := dis H.loop₂ H.loop r fun s t e => g2 t (e ▸ sub s)
  have d00 := dis H.loop H.loop r fun s t e => g t (e ▸ sub s)
  have d11 := dis H.loop₁ H.loop₁ r fun s t e => g1 t (e ▸ .inr (.inl (mem_range_self s)))
  have d22 := dis H.loop₂ H.loop₂ r fun s t e => g2 t (e ▸ .inr (.inr (mem_range_self s)))
  have d21 := dis H.loop₁ H.loop₂ r fun s t e => g1 t (e ▸ .inr (.inr (mem_range_self s)))
  have d12 := dis H.loop₂ H.loop₁ r fun s t e => g2 t (e ▸ .inr (.inl (mem_range_self s)))
  have heval : ∀ {δ δ'} (hd : AreDisjointLoops δ δ') {m : ℤ},
      gaussLinkingIntegral δ δ' = m → linkingNumber hd = m :=
    fun hd _ hm => linkingNumber_eq_of_eq_intCast hd hm
  -- The first argument is the band sum, the second is pushed.
  have hA : linkingNumber d00 = a * linkingNumber d01 + b * linkingNumber d02 := by
    have hl := H.loop.smooth.of_le (m := 1) (by simp)
    refine hab (h := fun x => gaussPhase γ (x + r • H.field x))
      (fun x => gaussPhase_ne_zero _ _) ?_ ?_ ?_ ?_
    · have hf : (fun q => φ (clampSquare q) + r • H.field (φ (clampSquare q))) =
          fun q => φ (clampSquare q) + r • H.chart.vertical (clampSquare q) :=
        funext fun q => by rw [H.field_chart (clampSquare_mem q)]
      refine continuous_gaussPhase_comp hl H.loop.simple.periodic ?_ fun q s e => ?_
      · rw [hf]
        exact (H.chart.smooth.continuous.comp continuous_clampSquare).add
          ((H.chart.continuous_vertical.comp continuous_clampSquare).const_smul r)
      · rw [H.field_chart (clampSquare_mem q)] at e
        exact hq _ (clampSquare_mem q) (e ▸ sub s)
    · simpa only [H.field_left] using hasLogShift_gaussPhase d01
    · simpa only [H.field_right] using hasLogShift_gaussPhase d02
    · simpa only [H.field_sum] using hasLogShift_gaussPhase d00
  have hB : linkingNumber d01 = a * linkingNumber d11 + b * linkingNumber d21 := by
    rw [← linkingNumber_comm d01, ← linkingNumber_comm d11, ← linkingNumber_comm d21]
    exact H.linkingNumber_eq hab d01.symm d11.symm d21.symm fun t h => g1 t (.inl h)
  have hC : linkingNumber d02 = a * linkingNumber d12 + b * linkingNumber d22 := by
    rw [← linkingNumber_comm d02, ← linkingNumber_comm d12, ← linkingNumber_comm d22]
    exact H.linkingNumber_eq hab d02.symm d12.symm d22.symm fun t h => g2 t (.inl h)
  -- Withdrawing the shift between different summands.
  have back : ∀ {δ v δ'} (_ : IsFramedLoop δ v) (hd : AreDisjointLoops δ' δ)
      (hr' : AreDisjointLoops δ' fun t => δ t + r • v t),
      (∀ c ∈ Ioo (0 : ℝ) ρ, ∀ t, δ t + c • v t ∉ range δ') →
      linkingNumber hr' = linkingNumber hd := by
    intro δ v δ' hδ hd hr' hav
    refine linkingNumber_eq_of_hasLogShift hr' ?_
    have hne : ∀ w t s, δ' s ≠ δ t + (Real.smoothTransition w * r) • v t := fun w t s e => by
      rcases (Real.smoothTransition.nonneg w).eq_or_lt with h0 | h0
      · exact hd.apply_ne s t (by simpa [← h0] using e)
      · exact hav _ ⟨mul_pos h0 hr.1,
          (mul_le_of_le_one_left hr.1.le (Real.smoothTransition.le_one w)).trans_lt hr.2⟩ t ⟨s, e⟩
    have := hasLogShift_of_homotopy (a := 0) (k := linkingNumber hd)
      (F := fun w t => gaussPhase δ' (δ t + (Real.smoothTransition w * r) • v t))
      (continuous_gaussPhase_comp hd.contDiff_left hd.periodic_left
        ((hδ.simple.continuous.comp continuous_snd).add
          (((Real.smoothTransition.continuous.comp continuous_fst).mul continuous_const).smul
            (hδ.isFraming.smooth.continuous.comp continuous_snd))) fun p s => hne p.1 p.2 s)
      (fun w t => by simp [hδ.simple.periodic t, hδ.isFraming.periodic t])
      (fun w t => gaussPhase_ne_zero _ _) (by simpa using hasLogShift_gaussPhase hd) 1
    simpa using this
  have b21 := back H.loop₁ hd.symm d21 fun c hc t h => (hIoo hc).1.2.1 t (.inr (.inr h))
  have b12 := back H.loop₂ hd d12 fun c hc t h => (hIoo hc).1.2.2.1 t (.inr (.inl h))
  rw [heval d00 e] at hA
  rw [heval d11 e1, b21, linkingNumber_comm hd] at hB
  rw [heval d22 e2, b12] at hC
  have ha : (a : ℤ) * a = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hb : (b : ℤ) * b = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [hA, hB, hC, Units.val_mul]
  linear_combination k₁ * ha + k₂ * hb

end IsBandSum

end Canon
