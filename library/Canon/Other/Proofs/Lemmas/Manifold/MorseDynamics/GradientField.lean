import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroCoordinates
import Canon.Other.Proofs.Lemmas.Topology.Flow.Branches

/-!
# Changing a gradient-like field away from the critical points

A small change of a gradient-like field supported away from the critical points is gradient-like
and keeps the linear zeros, and orbits that avoid the change are unaffected. The points coming from
sources are dense, and the sources with the branches into finitely many saddles of index one form a
compact set when these branches come from sources.
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff Topology

namespace Canon

open MorseDynamics FlowAttractor

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {X Y : M → EuclideanSpace ℝ (Fin n)} {p : M} {i : ℕ}

/-- The field of a gradient-like field vanishes only at critical points. -/
theorem IsGradientLike.isCriticalPoint_of_field_eq_zero (h : IsGradientLike f X) (hp : X p = 0) :
    IsCriticalPoint (𝓡 n) f p := by
  by_contra hc
  have := h.2.1 p hc
  rw [hp, map_zero] at this
  exact lt_irrefl _ this

/-- The signs of an index beyond the dimension are those of the dimension. -/
theorem morseSign_min (i : ℕ) (l : Fin n) : morseSign (min i n) l = morseSign i l := by
  simp [morseSign, l.isLt]

/-- Every critical point is a linear zero of a gradient-like field. -/
theorem IsGradientLike.exists_isLinearZero (h : IsGradientLike f X)
    (hp : IsCriticalPoint (𝓡 n) f p) : ∃ i, IsLinearZero X p i := by
  obtain ⟨i, φ, ⟨h₁, h₂, h₃, -⟩, hX⟩ := h.2.2 p hp
  exact ⟨min i n, min_le_right _ _, φ, h₁, h₂, h₃, fun x hx l => by rw [morseSign_min, hX x hx l]⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- A linear chart restricts to a linear chart of any field equal to the given one near the
zero. -/
theorem IsLinearChart.congr {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : IsLinearChart X p i φ) {U : Set M} (hU : IsOpen U) (hp : p ∈ U) (hXY : EqOn Y X U) :
    IsLinearChart Y p i (φ.restr U) where
  mem_atlas := restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 n)) hc.mem_atlas hU
  mem_source := by rw [φ.restr_source' U hU]; exact ⟨hc.mem_source, hp⟩
  map_center := hc.map_center
  differential_apply x hx l := by
    rw [φ.restr_source' U hU] at hx
    rw [hXY hx.2]
    exact hc.differential_apply x hx.1 l

omit [IsManifold (𝓡 n) ∞ M] in
/-- Being a linear zero depends only on the field near the point. -/
theorem IsLinearZero.congr (h : IsLinearZero X p i) (hXY : ∀ᶠ x in 𝓝 p, Y x = X x) :
    IsLinearZero Y p i := by
  obtain ⟨φ, hc⟩ := h.exists_chart
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hXY
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc.congr hUo hpU hU
  exact ⟨h.1, _, h₁, h₂, h₃, h₄⟩

/-- A change supported away from the critical points and smaller than the field keeps it
gradient-like. -/
theorem IsGradientLike.add [T2Space M] (h : IsGradientLike f X)
    {Z : M → EuclideanSpace ℝ (Fin n)}
    (hZ : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M))
    {B : Set M} (hB : IsCompact B) (hB0 : ∀ x ∉ B, Z x = 0)
    (hBc : ∀ x ∈ B, ¬IsCriticalPoint (𝓡 n) f x)
    (hlt : ∀ x ∈ B, |differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Z x)| <
      differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x)) :
    IsGradientLike f fun x => X x + Z x := by
  refine ⟨h.1.add_section hZ, fun x hx => ?_, fun p hp => ?_⟩
  · by_cases hxB : x ∈ B
    · change 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x + Z x)
      rw [map_add]
      linarith [hlt x hxB, neg_abs_le (differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Z x))]
    · change 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x + Z x)
      rw [hB0 x hxB, add_zero]
      exact h.2.1 x hx
  · obtain ⟨i, φ, ⟨h₁, h₂, h₃, h₄⟩, hX⟩ := h.2.2 p hp
    have hsrc := φ.restr_source' Bᶜ hB.isClosed.isOpen_compl
    refine ⟨i, φ.restr Bᶜ, ⟨restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 n)) h₁
      hB.isClosed.isOpen_compl, ?_, h₃,
      fun x hx => h₄ x ?_⟩, fun x hx l => ?_⟩
    · rw [hsrc]; exact ⟨h₂, fun hpB => hBc p hpB hp⟩
    · rw [hsrc] at hx; exact hx.1
    · rw [hsrc] at hx
      change (differential (𝓡 n) (𝓡 n) φ x (X x + Z x)) l = _
      rw [hB0 x hx.2, add_zero]
      exact hX x hx.1 l

variable [T2Space M] {φ ψ : ℝ → M → M} {x : M}

/-- Flows of two fields agree along an orbit piece on which the fields agree. -/
theorem IsFlowOf.eqOn_of_forall_eq (hφ : IsFlowOf φ X) (hψ : IsFlowOf ψ Y)
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M))
    {a b : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b) (hXY : ∀ t ∈ Ioo a b, Y (φ t x) = X (φ t x)) :
    EqOn (fun t => ψ t x) (fun t => φ t x) (Ioo a b) := by
  refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 n) h0 (hY.of_le (by simp))
    ((hψ.isIntegralCurve x).isMIntegralCurveOn _) (fun t ht => ?_)
    (by rw [hψ.map_zero, hφ.map_zero])
  refine (hφ.isIntegralCurve x t).hasMFDerivWithinAt.congr_mfderiv ?_
  exact congrArg (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)) (hXY t ht).symm

/-- An orbit on which the fields agree is an orbit of both flows. -/
theorem IsFlowOf.eq_of_forall_eq (hφ : IsFlowOf φ X) (hψ : IsFlowOf ψ Y)
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M))
    (hXY : ∀ t, Y (φ t x) = X (φ t x)) (t : ℝ) : ψ t x = φ t x :=
  hφ.eqOn_of_forall_eq hψ hY (a := -|t| - 1) (b := |t| + 1)
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ (fun s _ => hXY s)
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- Only the zero tends forwards to a linear zero of index zero. -/
theorem IsLinearZero.eq_of_tendsto_atTop (h : IsLinearZero X p 0) (hF : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hx : Tendsto (fun t => φ t x) atTop (𝓝 p)) : x = p := by
  obtain ⟨χ, hc⟩ := h.exists_chart
  obtain ⟨r, hr, hsub⟩ := exists_coordBox_subset
    (χ.open_target.mem_nhds (hc.map_center ▸ χ.map_source hc.mem_source))
  obtain ⟨t, h1, -, h3⟩ := (hc.tendsto_atTop_iff hF hX hr hsub).1 hx
  have hz : χ (φ t x) = χ p := by
    rw [hc.map_center]
    ext l
    exact h3 l (by simp [morseSign])
  have := congrArg (φ (-t)) (χ.injOn h1 hc.mem_source hz)
  rwa [hF.neg_apply, hc.flow_center hF hX] at this

namespace IsGradientLike

variable [CompactSpace M]

/-- The points that tend backwards to a linear zero of index zero are dense. -/
theorem dense_setOf_tendsto_atBot_zero (h : IsGradientLike f X) (hf : IsMorseFunction (𝓡 n) f)
    (hF : IsFlowOf φ X) :
    Dense {x | ∃ p, IsLinearZero X p 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p)} := by
  let ι := {p // IsCriticalPoint (𝓡 n) f p ∧ ¬IsLinearZero X p 0}
  have : Countable ι :=
    (hf.finite_setOf_isCriticalPoint.subset fun p hp => hp.1).countable.to_subtype
  have hz : ∀ q : ι, ∃ i, 0 < i ∧ IsLinearZero X q.1 i := fun q => by
    obtain ⟨i, hi⟩ := h.exists_isLinearZero q.2.1
    exact ⟨i, Nat.pos_of_ne_zero fun h0 => q.2.2 (h0 ▸ hi), hi⟩
  choose idx hpos hlin using hz
  choose χ hχ using fun q => (hlin q).exists_chart
  choose r hr hsub using fun q => exists_coordBox_subset
    ((χ q).open_target.mem_nhds ((hχ q).map_center ▸ (χ q).map_source (hχ q).mem_source))
  have : ∀ q : ι, Nontrivial (Expanded n (idx q) (-1)) := fun q => by
    have : Nonempty {l : Fin n // morseSign (idx q) l = -1} :=
      ⟨⟨⟨0, (hpos q).trans_le (hlin q).1⟩, by simp [morseSign, hpos q]⟩⟩
    infer_instance
  refine (dense_setOf_forall_not_tendsto fun q : ι => linearRestPoint (hχ q) hF h.1 (Or.inr rfl)
    (half_pos (hr q)) (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hsub q)).mono fun x hx => ?_
  obtain ⟨p, hp, hlim⟩ := h.exists_tendsto_atBot hF hf x
  refine ⟨p, by_contra fun hp0 => hx ⟨p, hp, hp0⟩ ?_, hlim⟩
  simpa [Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot

/-- The sources with the branches into some saddles of index one form a compact set, when these
branches come from sources. -/
theorem isCompact_branches (h : IsGradientLike f X) (hf : IsMorseFunction (𝓡 n) f)
    (hF : IsFlowOf φ X) {Q : Set M} (hQ : Q.Finite) (hQ1 : ∀ q ∈ Q, IsLinearZero X q 1)
    (hb : ∀ x, ∀ q ∈ Q, x ≠ q → Tendsto (fun t => φ t x) atTop (𝓝 q) →
      ∃ p, IsLinearZero X p 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p)) :
    IsCompact ({p | IsCriticalPoint (𝓡 n) f p ∧ IsLinearZero X p 0} ∪
      {x | ∃ q ∈ Q, Tendsto (fun t => φ t x) atTop (𝓝 q)}) := by
  set S := {p | IsCriticalPoint (𝓡 n) f p ∧ IsLinearZero X p 0}
  have := hQ.to_subtype
  choose χ hχ using fun q : Q => (hQ1 q q.2).exists_chart
  choose r hr hsub using fun q => exists_coordBox_subset
    ((χ q).open_target.mem_nhds ((hχ q).map_center ▸ (χ q).map_source (hχ q).mem_source))
  let ψ := fun q : Q => linearRestPoint (hχ q) hF h.1 (d := -1) (Or.inr rfl) (half_pos (hr q))
    (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hsub q)
  have e : S ∪ {x | ∃ q ∈ Q, Tendsto (fun t => φ t x) atTop (𝓝 q)} = attractor ψ S := by
    rw [attractor_eq]
    congr 1
    ext x
    constructor
    · rintro ⟨q, hq, hlim⟩
      exact ⟨⟨q, hq⟩, by simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop⟩
    · rintro ⟨q, hlim⟩
      exact ⟨q, q.2, by simpa [Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot⟩
  rw [e]
  refine isCompact_attractor ψ (fun p hp => ?_) (forall_branch ψ fun q x hne hlim => ?_)
    (hf.finite_setOf_isCriticalPoint.subset fun p hp => hp.1)
  · obtain ⟨χ₀, hχ₀⟩ := hp.2.exists_chart
    obtain ⟨r₀, hr₀, hsub₀⟩ := exists_coordBox_subset
      (χ₀.open_target.mem_nhds (hχ₀.map_center ▸ χ₀.map_source hχ₀.mem_source))
    have : IsEmpty {l : Fin n // morseSign 0 l = -1} :=
      ⟨fun l => by have := l.2; simp [morseSign] at this; linarith⟩
    exact (linearRestPoint hχ₀ hF h.1 (Or.inr rfl) (half_pos hr₀)
      (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hsub₀)).isStable
  · obtain ⟨p, hp, hlim'⟩ := hb x q q.2 hne
      (by simpa [Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot)
    obtain ⟨p', hp', hlim''⟩ := h.exists_tendsto_atBot hF hf x
    refine ⟨p, ⟨tendsto_nhds_unique hlim'' hlim' ▸ hp', hp⟩, ?_⟩
    simpa [Function.comp_def] using hlim'.comp tendsto_neg_atTop_atBot

end IsGradientLike

end Canon
