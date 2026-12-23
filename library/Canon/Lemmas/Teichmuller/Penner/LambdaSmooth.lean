/-
Lengths of horocycles, arcs and closed curves as smooth functions of lambda lengths.
-/
import Canon.Lemmas.Teichmuller.Fuchsian
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.WPVectors
import Canon.Teichmuller.MondelloBracket
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Smooth functions of lambda lengths

In the vector model of an ideal triangulation the horocycle lengths, the lambda lengths of all
arcs and the absolute traces of all closed curves are smooth in the lambda lengths of the
triangulation, as no deck transformation is elliptic and no arc returns to its first cusp.  So
they are smooth functions on decorated Teichmüller space.

## Main statements

* `Teichmuller.DecoratedSpace.isSmooth_horocycleLength`, `isSmooth_exp_signedLength`,
  `isSmooth_two_cosh_lengthFunction`: the three kinds of lengths are smooth.
* `Teichmuller.DecoratedSpace.IsSmooth.add`, `mul`, `sum`, `prod`: smooth functions form an
  algebra.
* `Teichmuller.eq_zero_of_eval_lambdaLength_eq_zero`: the lambda lengths of one triangulation are
  algebraically independent.
-/

open UpperHalfPlane Topology Filter FareySet FareySet.IdealTriangulation
open scoped MatrixGroups ContDiff

noncomputable section

namespace Teichmuller

/-- An isometric line does not run into one cusp at both ends. -/
theorem not_tendsto_atImInfty_atTop_of_isometry {γ : ℝ → ℍ} (hγ : Isometry γ)
    (h : Tendsto γ atBot atImInfty) : ¬ Tendsto γ atTop atImInfty := fun h' => by
  obtain ⟨t, h1, h2⟩ := ((atImInfty_basis.tendsto_right_iff.1 h' ((γ 0).im + 1) trivial).and
    (eventually_ge_atTop (0 : ℝ))).exists
  have h1 : (γ 0).im + 1 ≤ (γ t).im := h1
  rw [(geodesic_re_im hγ h t).2] at h1
  nlinarith [mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (neg_nonpos.2 h2))
    (γ 0).im_pos.le, (γ 0).im_pos]

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X} {K : Type*} [Fintype K]
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar}
  {g k n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) K} {π : C × C × C → Fin n × Fin 3}

/-- The determinant of two horocycle vectors is smooth in positive lambda lengths. -/
theorem contDiffOn_vecDet_pennerVec (T : FareySet.IdealTriangulation G p cusp K)
    (B : Developing.BaseFace T) (a b : C) :
    ContDiffOn ℝ ∞ (fun z => vecDet (pennerVec T z B a) (pennerVec T z B b))
      {y : K → ℝ | ∀ e, 0 < y e} := by
  have hdet : ContDiff ℝ ∞ fun u : K → ℝ => vecDet (pennerVec T (fun e => Real.exp (u e)) B a)
      (pennerVec T (fun e => Real.exp (u e)) B b) := by
    simp only [← Penner.det_logVec, Penner.det_pair]
    exact ((Penner.contDiff_logVec a 0).mul (Penner.contDiff_logVec b 1)).sub
      ((Penner.contDiff_logVec a 1).mul (Penner.contDiff_logVec b 0))
  refine (hdet.comp_contDiffOn (contDiffOn_pi.2 fun e =>
    (contDiff_apply ℝ ℝ e).contDiffOn.log fun y hy => (hy e).ne')).congr fun y hy => ?_
  have e : (fun e => Real.exp (Real.log (y e))) = y := funext fun e => Real.exp_log (hy e)
  simp only [Function.comp_apply, e]

omit [Fintype K] in
/-- A deck transformation of a decorated point is not elliptic. -/
theorem IsVectorModel.two_le_abs_trace {u : C → ℝ × ℝ} {Φ : X ≃ₜ ℍ} {x : DecoratedSpace j}
    {T : FareySet.IdealTriangulation G p cusp K} (hx : IsVectorModel T j u Φ x) {a : G}
    {N : SL(2, ℝ)} (hN : ∀ c, mobVec N (u c) = u (a • c) ∨ mobVec N (u c) = -u (a • c))
    (hne : ∀ c d, c ≠ d → vecDet (u c) (u d) ≠ 0) : 2 ≤ |N 0 0 + N 1 1| := by
  by_contra hlt
  have hlt : |N 0 0 + N 1 1| < 2 := not_le.1 hlt
  obtain ⟨z, hz⟩ := exists_fix_of_trace_sq_lt N (by
    nlinarith [sq_abs (N 0 0 + N 1 1), abs_nonneg (N 0 0 + N 1 1)])
  obtain rfl : a = 1 := by
    have he : a • Φ.symm z = Φ.symm z := Φ.injective (by
      rw [hx.map_smul a N hN, Φ.apply_symm_apply, hz])
    have := T.isQuotientCoveringMap.isCancelSMul
    exact IsCancelSMul.right_cancel a 1 (Φ.symm z) (by rw [he, one_smul])
  obtain ⟨c₁, c₂, -, h12, -, -⟩ := T.exists_three
  have h := hne c₁ c₂ h12
  rw [abs_trace_eq N h (w₁ := u c₁) (w₂ := u c₂) (by simpa using hN c₁) (by simpa using hN c₂),
    div_self h, one_mul, ← two_mul, abs_mul, abs_two,
    mul_div_assoc, div_self (abs_ne_zero.2 h), mul_one] at hlt
  exact lt_irrefl _ hlt

/-- The absolute trace of a closed curve is a smooth function of the lambda lengths. -/
theorem exists_contDiffOn_trace (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp K) (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (c : C(Circle, S)) :
    ∃ t : (K → ℝ) → ℝ, ContDiffOn ℝ ∞ t {y | ∀ e, 0 < y e} ∧ ∀ x : DecoratedSpace j,
      2 * Real.cosh (FiniteAreaSpace.lengthFunction c x.forget / 2) =
        t fun e => Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) := by
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := T)
  obtain ⟨l, a, hl, ha⟩ := T.isQuotientCoveringMap.exists_deck_of_closedCurve c
  obtain ⟨c₁, c₂, c₃, h12, -, -⟩ := T.exists_three
  have h12' : a • c₁ ≠ a • c₂ := fun h => h12 (MulAction.injective a h)
  let w : C → C → (K → ℝ) → ℝ := fun d d' z => vecDet (pennerVec T z B d) (pennerVec T z B d')
  let num : (K → ℝ) → ℝ := fun z =>
    w (a • c₁) c₂ z + w c₁ c₂ z / w (a • c₁) (a • c₂) z * w c₁ (a • c₂) z
  have hne : ∀ {z : K → ℝ}, (∀ e, 0 < z e) → ∀ d d', d ≠ d' → w d d' z ≠ 0 :=
    fun hz d d' h => vecDet_pennerVec_ne_zero T hz B h
  have key : ∀ {z : K → ℝ}, (∀ e, 0 < z e) → ∃ (Φ : X ≃ₜ ℍ) (x : DecoratedSpace j) (N : SL(2, ℝ)),
      IsVectorModel T j (pennerVec T z B) Φ x ∧
      (∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = z e) ∧
      (∀ d, mobVec N (pennerVec T z B d) = pennerVec T z B (a • d) ∨
        mobVec N (pennerVec T z B d) = -pennerVec T z B (a • d)) ∧
      |N 0 0 + N 1 1| = |num z| / |w c₁ c₂ z| ∧ 2 ≤ |N 0 0 + N 1 1| := fun {z} hz => by
    obtain ⟨Φ, x, hx, hlam⟩ := exists_isVectorModel_pennerVec (j := j) hS T hπ hL B hz
    obtain ⟨N, hN⟩ := hx.exists_matrix a
    exact ⟨Φ, x, N, hx, hlam, hN, abs_trace_eq N (hne hz _ _ h12) (hN c₁) (hN c₂),
      hx.two_le_abs_trace hN (fun d d' h => hne hz d d' h)⟩
  refine ⟨fun z => |num z| / |w c₁ c₂ z|, ?_, fun x => ?_⟩
  · have hw := fun d d' => contDiffOn_vecDet_pennerVec T B d d'
    refine (ContDiffOn.abs ((hw _ _).add (((hw _ _).div (hw _ _) fun z hz =>
      hne hz _ _ h12').mul (hw _ _))) fun z hz h0 => ?_).div
        ((hw _ _).abs fun z hz => hne hz _ _ h12) fun z hz => abs_ne_zero.2 (hne hz _ _ h12)
    obtain ⟨-, -, N, -, -, -, he, h2⟩ := key hz
    rw [he, show num z = 0 from h0, abs_zero, zero_div] at h2
    norm_num at h2
  · set y := fun e => Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2)
    obtain ⟨Φ, x', N, hx, hlam, hN, he, h2⟩ := key (z := y) fun e => Real.exp_pos _
    obtain rfl : x' = x := eq_of_signedLength_eq hS T hπ hL fun e => by
      linarith [Real.exp_injective (hlam e)]
    rw [hx.lengthFunction_eq hl ha hN, mul_div_cancel_left₀ _ two_ne_zero,
      Real.cosh_arcosh (le_max_left _ _), max_eq_right (by linarith)]
    show _ = |num y| / |w c₁ c₂ y|
    rw [← he]
    ring

/-- The length of a horocycle is a smooth function of the lambda lengths. -/
theorem exists_contDiffOn_horocycleLength (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp K) (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (q : Puncture j) :
    ∃ h : (K → ℝ) → ℝ, ContDiffOn ℝ ∞ h {y | ∀ e, 0 < y e} ∧ ∀ x : DecoratedSpace j,
      (x.horocycleLength q : ℝ) =
        h fun e => Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) := by
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := T)
  obtain ⟨pt, hpt, hrange, -⟩ := T.exists_punctureMap hS
  obtain ⟨c, hc⟩ : q.1 ∈ Set.range pt := by rw [hrange]; exact q.2
  obtain ⟨d, hcd⟩ : ∃ d, c ≠ d := by
    obtain ⟨x, y, -, hxy, -, -⟩ := T.exists_three
    rcases eq_or_ne c x with rfl | h
    · exact ⟨y, hxy⟩
    · exact ⟨x, h⟩
  obtain ⟨a, ha1, ha, -⟩ := exists_stabilizer_forwards hS T hcd
  have hdd : d ≠ a • d := fun h => ha1 (T.eq_one_of_smul_eq a c d hcd
    (MulAction.mem_stabilizer_iff.1 (ha ▸ Subgroup.mem_zpowers a)) h.symm)
  have hw := fun d d' => contDiffOn_vecDet_pennerVec T B d d'
  refine ⟨fun z => |vecDet (pennerVec T z B d) (pennerVec T z B (a • d))| /
    vecDet (pennerVec T z B c) (pennerVec T z B d) ^ 2,
    ((hw _ _).abs fun z hz => vecDet_pennerVec_ne_zero T hz B hdd).div ((hw _ _).pow 2)
      fun z hz => pow_ne_zero 2 (vecDet_pennerVec_ne_zero T hz B hcd), fun x => ?_⟩
  obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength hS T hπ hL B
    (lam := fun e => ⟨Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2),
      Real.exp_pos _⟩) fun e => rfl
  exact hx.horocycleLength_eq
    (vecDet_pennerVec_ne_zero T (fun e => Real.exp_pos _) B hcd) ha1 ha (hc ▸ hpt c)

/-- **An arc runs between two cusps.**  If a set has a signed length at one point, it is the
image of an embedded line with a lift between two different cusps. -/
theorem exists_lift_between_cusps (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp K) {A : Set S}
    {x₀ : DecoratedSpace j} {δ : ℝ} (hδ : DecoratedSpace.HasSignedLength x₀ A δ) :
    ∃ (a : C(ℝ, S)) (l : C(ℝ, X)) (c₀ c₁ : C), IsEmbedding a ∧ Set.range a = A ∧
      (∀ t, p (l t) = a t) ∧ Tendsto l atBot (cusp c₀) ∧ Tendsto l atTop (cusp c₁) ∧ c₀ ≠ c₁ := by
  have : T2Space Sbar := hS.1.t2Space
  have := t2Space_of_isPuncturedSurface hS
  obtain ⟨p₁, hp₁, a, l₁, γ, g₀, g₁, q₀, q₁, hfor, ha, hA, hl₁, hg₀, hg₁, hγ, hl₁₀, hl₁₁, hγ₀,
    hγ₁, -, -⟩ := hδ
  obtain ⟨e₀, he₀⟩ := T.isQuotientCoveringMap.surjective (a 0)
  obtain ⟨lA, ⟨-, hlA⟩, -⟩ :=
    T.isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts a 0 e₀ he₀
  have hlA : ∀ t, p (lA t) = a t := congrFun hlA
  have hco : ∀ {L : Filter ℝ} [L.NeBot] {q : Puncture j} {g : SL(2, ℝ)},
      IsCuspCoordinate j p₁ q g → Tendsto (fun t => g⁻¹ • l₁ t) L atImInfty →
      (∀ s ∈ L, ∃ s' ∈ L, s' ⊆ s ∧ IsPreconnected s') → ∃ c, Tendsto lA L (cusp c) := by
    intro L _ q g hg hl hconn
    have hj : Tendsto (fun t => j (a t)) L (𝓝 q.1) := by
      simpa [Function.comp_def, hl₁] using hg.1.comp hl
    refine T.exists_le_cusp (map lA L) inferInstance (tendsto_map'_iff.2 ?_) fun A hA => ?_
    · refine hasBasis_cocompact.tendsto_right_iff.2 fun Q hQ => ?_
      have hmem : (j '' Q)ᶜ ∈ 𝓝 q.1 := (hQ.image hS.2.1.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨s, _, hs⟩ => q.2 ⟨s, hs⟩
      exact (hj.eventually hmem).mono fun t ht hQt => ht ⟨a t, hlA t ▸ hQt, rfl⟩
    · obtain ⟨s', hs', hsub, hpre⟩ := hconn _ (mem_map.1 hA)
      exact ⟨lA '' s', image_mem_map hs', Set.image_subset_iff.2 hsub,
        hpre.image _ lA.continuous.continuousOn⟩
  obtain ⟨c₀, hc₀⟩ := hco hg₀ hl₁₀ fun s hs => by
    obtain ⟨b, hb⟩ := mem_atBot_sets.1 hs
    exact ⟨Set.Iic b, Iic_mem_atBot b, hb, isPreconnected_Iic⟩
  obtain ⟨c₁, hc₁⟩ := hco hg₁ hl₁₁ fun s hs => by
    obtain ⟨b, hb⟩ := mem_atTop_sets.1 hs
    exact ⟨Set.Ici b, Ici_mem_atTop b, hb, isPreconnected_Ici⟩
  refine ⟨a, lA, c₀, c₁, ha, hA, hlA, hc₀, hc₁, ?_⟩
  rintro rfl
  -- otherwise the geodesic would run into one cusp at both ends
  obtain ⟨Φ, u, hx, -, -⟩ := exists_isVectorModel_of_point hS T x₀
  obtain ⟨hp, hfor₀⟩ := hx.forget_eq
  obtain ⟨⟨Δ, hΔ⟩, -⟩ := id hp
  obtain ⟨h, f, hh, hhf⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 (hfor.trans hfor₀)
  have hfp : ∀ z, (p ∘ Φ.symm) (f z) = h (p₁ z) := fun z => (congrFun hhf z).symm
  obtain ⟨d₀, hd₀, him₀⟩ := hg₀.exists_of_isometry hS hh f.isometry hfp
  obtain ⟨d₁, hd₁, him₁⟩ := hg₁.exists_of_isometry hS hh f.isometry hfp
  obtain ⟨F, hFp, -, hFkeep⟩ := hΔ.exists_lift_of_isotopicB hS hh
  obtain ⟨d, hd, hd0⟩ := (hΔ.2.2.2 (f (l₁ 0)) (F (Φ (lA 0)))).1 (by
    rw [hfp, hl₁, hFp]
    simp [hlA])
  have cov : IsCoveringMap (p ∘ Φ.symm) :=
    isCoveringMap_of_orbits Δ _ hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2
  have hlift : (fun t => d • f (l₁ t)) = fun t => F (Φ (lA t)) :=
    cov.eq_of_comp_eq ((continuous_const_smul d).comp (f.continuous.comp l₁.continuous))
      (F.continuous.comp (Φ.continuous.comp lA.continuous))
      (funext fun t => by
        simp only [Function.comp_apply] at hfp hFp ⊢
        rw [show p (Φ.symm (d • f (l₁ t))) = p (Φ.symm (f (l₁ t))) from hΔ.apply_smul hd _,
          hfp, hl₁, hFp]
        simp [hlA]) 0 hd0
  obtain ⟨q, gc, t₀, -, ht₀, hu₀, hgc, -⟩ := hx.exists_coordinate c₀
  have hgc' := hgc.isCuspChart hΔ hS hp
  have hinv : ∀ γ ∈ Δ, ∀ z, (j ∘ p ∘ Φ.symm) (γ • z) = (j ∘ p ∘ Φ.symm) z :=
    fun _ hγ z => hΔ.comp_smul hγ z
  have hfib := hΔ.exists_smul_of_comp_eq (ι := j) hS.2.1.injective
  have hup : ∀ {L : Filter ℝ}, Tendsto lA L (cusp c₀) →
      Tendsto (fun t => gc⁻¹ • Φ (lA t)) L atImInfty := fun {L} hL => by
    have e : ∀ z, horoHeight z (u c₀) = horoHeight z (mobVec gc (t₀, 0)) := fun z => by
      rcases hu₀ with h | h <;> rw [h]
      rw [horoHeight_neg]
    have h1 : Tendsto (fun t => Φ (lA t)) L (comap (fun z => horoHeight z (u c₀)) (𝓝 0)) := by
      rw [← hx.map_cusp c₀]
      exact tendsto_map.comp hL
    rw [funext e, comap_horoHeight_mobVec gc ht₀.ne', map_eq_comap_of_inverse
      (n := fun z : ℍ => gc⁻¹ • z) (funext fun z => smul_inv_smul gc z)
      (funext fun z => inv_smul_smul gc z)] at h1
    exact tendsto_comap.comp h1
  have main : ∀ {L : Filter ℝ} [L.NeBot] {q' : Puncture j} {gi di : SL(2, ℝ)} {β : ℝ → ℍ},
      IsCuspCoordinate j (p ∘ Φ.symm) q' di → (∀ z, (di⁻¹ • f z).im = (gi⁻¹ • z).im) →
      Tendsto (fun t => gi⁻¹ • l₁ t) L atImInfty → Tendsto lA L (cusp c₀) →
      Tendsto (fun t => gi⁻¹ • β t) L atImInfty →
      Tendsto (fun t => gc⁻¹ • d • f (β t)) L atImInfty := by
    intro L _ q' gi di β hdi him hl hL hβ
    have hmove : ∀ β' : ℝ → ℍ, Tendsto (fun t => gi⁻¹ • β' t) L atImInfty →
        Tendsto (fun t => (d * di)⁻¹ • d • f (β' t)) L atImInfty := fun β' h' =>
      atImInfty_basis.tendsto_right_iff.2 fun B _ =>
        (atImInfty_basis.tendsto_right_iff.1 h' B trivial).mono fun t ht => by
          simpa [mul_inv_rev, mul_smul, him] using ht
    have h1 : Tendsto (fun t => gc⁻¹ • d • f (l₁ t)) L atImInfty := by
      simp only [congrFun hlift]
      exact tendsto_smul_of_keeps (hFkeep q.1 q.2 gc hgc') (hup hL)
    obtain ⟨-, hheight⟩ := ((hdi.isCuspChart hΔ hS hp).translate hinv hd).heights_eq hgc'
      (comp_ne_of_notMem_range q'.2) hfib hinv (hmove _ hl) h1
    exact atImInfty_basis.tendsto_right_iff.2 fun B _ =>
      (atImInfty_basis.tendsto_right_iff.1 (hmove _ hβ) B trivial).mono fun t ht => by
        show B ≤ (gc⁻¹ • d • f (β t)).im
        rw [hheight]
        exact ht
  exact not_tendsto_atImInfty_atTop_of_isometry
    ((isometry_smul ℍ gc⁻¹).comp ((isometry_smul ℍ d).comp (f.isometry.comp hγ)))
    (main hd₀ him₀ hl₁₀ hc₀ hγ₀) (main hd₁ him₁ hl₁₁ hc₁ hγ₁)

/-- The lambda length of a set is a smooth function of the lambda lengths of a triangulation. -/
theorem exists_contDiffOn_exp_signedLength (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp K) (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (A : Set S) :
    ∃ t : (K → ℝ) → ℝ, ContDiffOn ℝ ∞ t {y | ∀ e, 0 < y e} ∧ ∀ x : DecoratedSpace j,
      Real.exp (DecoratedSpace.signedLength x A / 2) =
        t fun e => Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) := by
  by_cases hA : ∃ (x : DecoratedSpace j) (δ : ℝ), DecoratedSpace.HasSignedLength x A δ
  · obtain ⟨x₀, δ, hδ⟩ := hA
    obtain ⟨a, l, c₀, c₁, ha, rfl, hl, h0, h1, hne⟩ := exists_lift_between_cusps hS T hδ
    obtain ⟨B⟩ := Developing.nonempty_baseFace (T := T)
    refine ⟨fun z => |vecDet (pennerVec T z B c₁) (pennerVec T z B c₀)|,
      (contDiffOn_vecDet_pennerVec T B _ _).abs fun z hz =>
        vecDet_pennerVec_ne_zero T hz B hne.symm, fun x => ?_⟩
    obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength hS T hπ hL B
      (lam := fun e => ⟨Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2),
        Real.exp_pos _⟩) fun e => rfl
    have hd := vecDet_pennerVec_ne_zero T
      (lam := fun e => Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2))
      (fun e => Real.exp_pos _) B hne.symm
    rw [(hx.hasSignedLength ha l hl h0 h1 hd).signedLength_eq hS,
      mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (abs_pos.2 hd)]
  · refine ⟨fun _ => 1, contDiffOn_const, fun x => ?_⟩
    have he : {δ | DecoratedSpace.HasSignedLength x A δ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun δ hδ => hA ⟨x, δ, hδ⟩
    rw [DecoratedSpace.signedLength, he, Real.sSup_empty, zero_div, Real.exp_zero]

namespace DecoratedSpace

omit [TopologicalSpace X] [Group G] [CircularOrder C] [MulAction G C] [MulAction G X]
  [SimplyConnectedSpace X] [Fintype K]

/-- A function that is smooth in the coordinates of every lifted triangulation is smooth. -/
theorem isSmooth_of_forall_lift (hS : Surface.IsPuncturedSurface j g k)
    (f : DecoratedSpace j → ℝ)
    (h : ∀ (G' C' X' E : Type) [Group G'] [CircularOrder C'] [MulAction G' C']
      [TopologicalSpace X'] [MulAction G' X'] [SimplyConnectedSpace X'] [Fintype E]
      (p' : X' → S) (cusp' : C' → Filter X') (T : FareySet.IdealTriangulation G' p' cusp' E)
      (m : ℕ) (T₁ : Surface.IdealTriangulation S (Fin m) E) (π' : C' × C' × C' → Fin m × Fin 3),
      IsCornerMap G' T.label T₁.side π' → HasFaceLifts p' cusp' T.label T₁ π' →
      ∃ t : (E → ℝ) → ℝ, ContDiffOn ℝ ∞ t {y | ∀ e, 0 < y e} ∧
        ∀ x, f x = t fun e => Real.exp (signedLength x (T₁.edgeSet e) / 2)) :
    IsSmooth fun x => (f x : ℂ) := by
  intro F E _ T
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨G', C', X', _, _, _, _, _, _, p', cusp', T', m, T₁, π', -, hπ, hL, hedge⟩ :=
    exists_isLiftOfSide_hasFaceLifts T
  obtain ⟨t, ht, htx⟩ := h G' C' X' E p' cusp' T' m T₁ π' hπ hL
  refine ⟨fun y => (t y : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn ht, fun x => ?_⟩
  simp only [htx, hedge]

/-- Horocycle lengths are smooth. -/
theorem isSmooth_horocycleLength (hS : Surface.IsPuncturedSurface j g k) (q : Puncture j) :
    IsSmooth fun x : DecoratedSpace j => ((x.horocycleLength q : ℝ) : ℂ) :=
  isSmooth_of_forall_lift hS _ fun _ _ _ _ _ _ _ _ _ _ _ _ _ T _ _ _ hπ hL =>
    exists_contDiffOn_horocycleLength hS T hπ hL q

/-- Lambda lengths of all sets are smooth. -/
theorem isSmooth_exp_signedLength (hS : Surface.IsPuncturedSurface j g k) (A : Set S) :
    IsSmooth fun x : DecoratedSpace j => ((Real.exp (signedLength x A / 2) : ℝ) : ℂ) :=
  isSmooth_of_forall_lift hS _ fun _ _ _ _ _ _ _ _ _ _ _ _ _ T _ _ _ hπ hL =>
    exists_contDiffOn_exp_signedLength hS T hπ hL A

/-- Twice the hyperbolic cosines of half lengths of closed curves are smooth. -/
theorem isSmooth_two_cosh_lengthFunction (hS : Surface.IsPuncturedSurface j g k)
    (c : C(Circle, S)) :
    IsSmooth fun x : DecoratedSpace j =>
      ((2 * Real.cosh (FiniteAreaSpace.lengthFunction c x.forget / 2) : ℝ) : ℂ) :=
  isSmooth_of_forall_lift hS _ fun _ _ _ _ _ _ _ _ _ _ _ _ _ T _ _ _ hπ hL =>
    exists_contDiffOn_trace hS T hπ hL c

/-- A constant is smooth. -/
theorem IsSmooth.const (z : ℂ) : IsSmooth fun _ : DecoratedSpace j => z :=
  fun _ _ _ _ => ⟨fun _ => z, contDiffOn_const, fun _ => rfl⟩

/-- A sum of two smooth functions is smooth. -/
theorem IsSmooth.add {f f' : DecoratedSpace j → ℂ} (hf : IsSmooth f) (hf' : IsSmooth f') :
    IsSmooth (f + f') := by
  intro F E _ T
  obtain ⟨t, ht, et⟩ := hf F E T
  obtain ⟨t', ht', et'⟩ := hf' F E T
  exact ⟨t + t', ht.add ht', fun x => by simp [et x, et' x]⟩

/-- A product of two smooth functions is smooth. -/
theorem IsSmooth.mul {f f' : DecoratedSpace j → ℂ} (hf : IsSmooth f) (hf' : IsSmooth f') :
    IsSmooth (f * f') := by
  intro F E _ T
  obtain ⟨t, ht, et⟩ := hf F E T
  obtain ⟨t', ht', et'⟩ := hf' F E T
  exact ⟨t * t', ht.mul ht', fun x => by simp [et x, et' x]⟩

/-- A finite sum of smooth functions is smooth. -/
theorem IsSmooth.sum {κ : Type*} {s : Finset κ} {f : κ → DecoratedSpace j → ℂ}
    (hf : ∀ i ∈ s, IsSmooth (f i)) : IsSmooth (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsSmooth (fun _ _ h h' => h.add h') (IsSmooth.const 0) hf

/-- A finite product of smooth functions is smooth. -/
theorem IsSmooth.prod {κ : Type*} {s : Finset κ} {f : κ → DecoratedSpace j → ℂ}
    (hf : ∀ i ∈ s, IsSmooth (f i)) : IsSmooth (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsSmooth (fun _ _ h h' => h.mul h') (IsSmooth.const 1) hf

end DecoratedSpace

omit [TopologicalSpace X] [Group G] [CircularOrder C] [MulAction G C] [MulAction G X]
  [SimplyConnectedSpace X] [Fintype K] in
/-- **The lambda lengths of one triangulation are algebraically independent.**  A polynomial in
them that vanishes on the whole decorated space is zero. -/
theorem eq_zero_of_eval_lambdaLength_eq_zero (hS : Surface.IsPuncturedSurface j g k)
    {F E : Type*} (T : Surface.IdealTriangulation S F E) {P : MvPolynomial E ℂ}
    (hP : ∀ x : DecoratedSpace j, MvPolynomial.eval
      (fun e => ((Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2) : ℝ) : ℂ)) P = 0) :
    P = 0 := by
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength (j := j) hS T
  refine MvPolynomial.funext_set (fun _ => Complex.ofReal '' Set.Ioi 0)
    (fun _ => Set.Infinite.image Complex.ofReal_injective.injOn (Set.Ioi_infinite 0))
    fun v hv => ?_
  choose r hr hrv using fun e => hv e (Set.mem_univ e)
  have h := hP (Ψ.symm fun e => ⟨r e, hr e⟩)
  have e : (fun e => ((Real.exp (DecoratedSpace.signedLength
      (Ψ.symm fun e => ⟨r e, hr e⟩) (T.edgeSet e) / 2) : ℝ) : ℂ)) = v :=
    funext fun e => by rw [← hΨ, Homeomorph.apply_symm_apply, ← hrv e]
  rw [e] at h
  rw [h, map_zero]

end Teichmuller
