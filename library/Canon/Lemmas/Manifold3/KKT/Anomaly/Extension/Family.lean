/-
Families of propagators from transgression forms.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.Extension.Diagonal

/-!
# Families of propagators from transgression forms

Let `η` be a propagator and `Θ` a transgression form on `ℝ × (M × ℝ³)`, zero at the parameter
zero.  Then there is a family of propagators that starts at `η` and whose boundary data on the
diagonal is the solid angle of the direction plus the exterior derivative of `Θ`: one adds to
`η` the exterior derivative of the potential that reads `Θ` through a secant of the framing and
is cut off near the diagonal.

## Main result

* `Manifold3.KKT.exists_isFamily_of_isTransgression`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The parameters of the polar coordinates. -/
private abbrev P3 : Type := ℝ × EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : EuclideanSpace ℝ (Fin 3) → M} {r : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A form on pairs with the given boundary value, plus a form whose pull-back extends, extends
with the sum of the values. -/
theorem extendsAs_add {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {Φ : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
    {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → E3}
    (h : HasBoundaryValue η Q dom depth G) {B C : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ}
    (hQ : ∀ q ∈ dom, (∀ i, 0 < depth i q) →
      MDifferentiableAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q)
    (hC : ContDiffOn ℝ ∞ C (univ ×ˢ dom))
    (hpos : ∀ q : ℝ × P, q.2 ∈ dom → (∀ i, 0 < depth i q.2) →
      C q = pullback 𝓘(ℝ, ℝ × P) familyModel (fun w => (w.1, Q w.2)) Φ q)
    (hface : ∀ i, ∀ q : ℝ × P, q.2 ∈ dom → depth i q.2 = 0 → ∀ a b : ℝ × P, depth i a.2 = 0 →
      depth i b.2 = 0 → solidAngleForm (G q.2) ![fderiv ℝ G q.2 a.2, fderiv ℝ G q.2 b.2] +
        C q ![a, b] = B q ![a, b]) :
    ExtendsAs (pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd η + Φ) Q dom depth B := by
  obtain ⟨F, hF, hFi, hFf⟩ := h
  refine ⟨fun q => (F q.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ P) + C q, ?_,
    fun q hq hd => ?_, fun i q hq h0 a b ha hb => ?_⟩
  · exact (contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hF.comp contDiffOn_snd fun q hq => hq.2).prodMk
        (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ P)))).add hC
  · have hQ' := hQ q.2 hq hd
    have hu : MDifferentiableAt 𝓘(ℝ, ℝ × P) 𝓘(ℝ, ℝ) (fun w : ℝ × P => w.1) q :=
      differentiableAt_fst.mdifferentiableAt
    have hs : MDifferentiableAt 𝓘(ℝ, ℝ × P) 𝓘(ℝ, P) (fun w : ℝ × P => w.2) q :=
      differentiableAt_snd.mdifferentiableAt
    have hQs : MDifferentiableAt 𝓘(ℝ, ℝ × P) ((𝓡 3).prod (𝓡 3)) (fun w : ℝ × P => Q w.2) q :=
      hQ'.comp q hs
    have hp : MDifferentiableAt 𝓘(ℝ, ℝ × P) familyModel (fun w : ℝ × P => (w.1, Q w.2)) q :=
      hu.prodMk hQs
    have hη : pullback 𝓘(ℝ, ℝ × P) familyModel (fun w => (w.1, Q w.2))
        (pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd η) q =
        pullback 𝓘(ℝ, ℝ × P) ((𝓡 3).prod (𝓡 3)) (fun w : ℝ × P => Q w.2) η q :=
      (pullback_comp_at (f := fun w : ℝ × P => (w.1, Q w.2))
        (g := (Prod.snd : ℝ × (M × M) → M × M)) mdifferentiableAt_snd hp η).symm
    have hη' : pullback 𝓘(ℝ, ℝ × P) ((𝓡 3).prod (𝓡 3)) (fun w : ℝ × P => Q w.2) η q =
        (F q.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ P) := by
      refine (pullback_comp_at (f := fun w : ℝ × P => w.2) hQ' hs η).trans ?_
      have hsd : mfderiv 𝓘(ℝ, ℝ × P) 𝓘(ℝ, P) (fun w : ℝ × P => w.2) q =
          ContinuousLinearMap.snd ℝ ℝ P := by
        rw [mfderiv_eq_fderiv]
        exact fderiv_snd
      ext v
      rw [pullback_apply, hsd, hFi q.2 hq hd]
      rfl
    show (F q.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ P) + C q =
      pullback 𝓘(ℝ, ℝ × P) familyModel (fun w => (w.1, Q w.2))
        (pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd η + Φ) q
    rw [pullback_add, hpos q hq hd]
    show _ = pullback 𝓘(ℝ, ℝ × P) familyModel (fun w => (w.1, Q w.2))
        (pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd η) q + _
    rw [hη, hη']
    rfl
  · rw [← hface i q hq h0 a b ha hb, ← hFf i q.2 hq h0 a.2 b.2 ha hb]
    show F q.2 (ContinuousLinearMap.snd ℝ ℝ P ∘ ![a, b]) + C q ![a, b] = _
    congr 2
    funext j
    fin_cases j <;> rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The image of a small ball by a parametrisation of the end is open. -/
theorem isOpen_image_ball (he : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e (Metric.ball 0 1))
    (hr : r ≤ 1) : IsOpen (e '' Metric.ball 0 r) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [← he.isLocalHomeomorphOn.map_nhds_eq (Metric.ball_subset_ball hr hw)]
  exact image_mem_map (Metric.isOpen_ball.mem_nhds hw)

variable [T2Space M] [CompactSpace M]

/-- A symmetric cut-off supported where the secant does not vanish off the diagonal and away from
`a`, one near the diagonal of the complement of an open set around `a`. -/
theorem exists_cutOff {a : M} {D : M × M → E3}
    (hnear : ∀ x, x ≠ a → ∀ᶠ p : M × M in 𝓝 (x, x), p.1 = p.2 ∨ D p ≠ 0)
    {Z : Set M} (hZ : IsOpen Z) (haZ : a ∈ Z) :
    ∃ χ : M × M → ℝ, ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ x y, χ (y, x) = χ (x, y)) ∧
      tsupport χ ⊆ {p | (p.1 = p.2 ∨ D p ≠ 0) ∧ p.1 ≠ a ∧ p.2 ≠ a} ∧
      ∀ x, x ∉ Z → ∀ᶠ y in 𝓝 x, χ (y, y) = 1 := by
  set W₀ : Set (M × M) := {p | p.1 = p.2 ∨ D p ≠ 0} with hW₀
  set W : Set (M × M) := interior W₀ ∩ ({a}ᶜ ×ˢ {a}ᶜ) with hW
  have hWo : IsOpen W :=
    isOpen_interior.inter (isOpen_compl_singleton.prod isOpen_compl_singleton)
  set S : Set (M × M) := (fun x => (x, x)) '' Zᶜ with hS
  have hSc : IsCompact S := hZ.isClosed_compl.isCompact.image (continuous_id.prodMk continuous_id)
  have hSW : S ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    have hxa : x ≠ a := fun h => hx (h ▸ haZ)
    exact ⟨mem_interior_iff_mem_nhds.2 (hnear x hxa), hxa, hxa⟩
  obtain ⟨V, hVo, hSV, hVW⟩ := normal_exists_closure_subset hSc.isClosed hWo hSW
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := (⊤ : ℕ∞)) ((𝓡 3).prod (𝓡 3)) hSc.isClosed
    (hSV.trans (hVo.subset_interior_iff.2 subset_closure))
  have hfs : tsupport (f : M × M → ℝ) ⊆ closure V :=
    closure_minimal (fun p hp => by_contra fun h => hp (hf0 p h)) isClosed_closure
  refine ⟨fun p => f p * f p.swap, ?_, fun x y => mul_comm _ _, ?_, fun x hx => ?_⟩
  · exact f.contMDiff.mul (f.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst))
  · refine ((tsupport_mul_subset_left).trans hfs).trans fun p hp => ?_
    have h := interior_subset (s := W₀) (hVW hp).1
    exact ⟨h, (hVW hp).2.1, (hVW hp).2.2⟩
  · have h1 : ∀ᶠ p in 𝓝 (x, x), f p = 1 := eventually_nhdsSet_iff_forall.1 hf1 _ ⟨x, hx, rfl⟩
    have hc : Tendsto (fun y : M => (y, y)) (𝓝 x) (𝓝 (x, x)) :=
      (continuous_id.prodMk continuous_id).tendsto x
    filter_upwards [hc.eventually h1] with y hy
    show f (y, y) * f (y, y) = 1
    rw [hy, one_mul]

omit [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The pairs of points off `a` form an open set. -/
theorem isOpen_pairsOff (a : M) : IsOpen {q : ℝ × (M × M) | q.2.1 ≠ a ∧ q.2.2 ≠ a} :=
  (isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const).inter
    (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)

variable {o : Orientation (𝓡 3) M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Θ : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ}

/-- **A family of propagators from a transgression form.** -/
theorem exists_isFamily_of_isTransgression (hη : IsPropagator o e r τ η)
    (hΘ : IsTransgression e r Θ) (hB : IsBoundaryData e B)
    (hBΘ : ∀ (u : ℝ) (x : M) (d : E3), x ≠ e 0 → d ≠ 0 → ∀ (s s' : ℝ) (a a' v v' : E3),
      B (u, x, d) ![(s, a, v), (s', a', v')] = solidAngleForm d ![v, v'] +
        Manifold.extDeriv familyModel Θ (u, x, d) ![(s, a, v), (s', a', v')]) :
    ∃ Ω, IsFamily o e r τ B Ω ∧
      ∀ x y : M, x ≠ y → slice Ω 0 (x, y) = η (x, y) := by
  classical
  obtain ⟨hstd, hηs, hηc, hηa, hηd, hηi, hηf⟩ := hη
  have hel : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e (Metric.ball 0 1) := hstd.1.1
  have hinj : InjOn e (Metric.ball 0 1) := hstd.1.2.1
  obtain ⟨hr0, hr1⟩ : 0 < r ∧ r ≤ 1 := ⟨hstd.2.1, hstd.2.2.1⟩
  have hτ := hstd.2.2.2.1
  obtain ⟨D, hDs, hDsymm, hD0, hDd⟩ := exists_secant hτ
  set Z := e '' Metric.ball 0 r with hZdef
  have hZo : IsOpen Z := isOpen_image_ball hel hr1
  obtain ⟨χ, hχs, hχsymm, hχt, hχ1⟩ := exists_cutOff
    (fun x hx => eventually_eq_or_secant_ne_zero hDs hD0 hDd hx) hZo
    (show e 0 ∈ Z from ⟨0, Metric.mem_ball_self hr0, rfl⟩)
  have hχD : tsupport χ ⊆ {p | p.1 = p.2 ∨ D p ≠ 0} := fun p hp => (hχt hp).1
  -- the form with value zero at direction zero
  set Θ₀ : (q : ℝ × (M × E3)) → TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ :=
    fun q => if q.2.2 = 0 then 0 else Θ q with hΘ₀
  have hne : IsOpen {q : ℝ × (M × E3) | q.2.2 ≠ 0} :=
    isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const
  have hval : ∀ q : ℝ × (M × E3), q.2.2 ≠ 0 → Θ₀ q = Θ q := fun q hq => if_neg hq
  have h00 : ∀ u x, Θ₀ (u, x, 0) = 0 := fun u x => if_pos rfl
  have hT : IsTransgression e r Θ₀ :=
    { smooth := hΘ.smooth.congr hne hval
      basic := fun u x d c hd hc s t a v => by
        rw [hval (u, x, c • d) (smul_ne_zero hc.ne' hd), hval (u, x, d) hd]
        exact hΘ.basic u x d c hd hc s t a v
      odd := fun u x d hd s a v => by
        rw [hval (u, x, -d) (neg_ne_zero.2 hd), hval (u, x, d) hd]
        exact hΘ.odd u x d hd s a v
      nearInfinity := fun u w d hd hw => by
        rw [hval (u, e w, d) hd]
        exact hΘ.nearInfinity u w d hd hw
      initial := fun x d hd a v => by
        rw [hval (0, x, d) hd]
        exact hΘ.initial x d hd a v }
  have hb : ∀ (u : ℝ) (x : M) (d : E3) (c : ℝ), 0 < c → ∀ (s t : ℝ) (a v : E3),
      Θ₀ (u, x, c • d) ![(s, a, c • v + t • d)] = Θ₀ (u, x, d) ![(s, a, v)] := by
    intro u x d c hc s t a v
    rcases eq_or_ne d 0 with rfl | hd
    · rw [smul_zero c, h00 u x]
      rfl
    · exact hT.basic u x d c hd hc s t a v
  -- the potential, its derivative and where they are smooth
  set p₁ := secantPotential D Θ₀ χ with hp₁
  set Φ := Manifold.extDeriv familyModel p₁ with hΦ
  set U₀ : Set (ℝ × (M × M)) := {q | (q.2.1 ≠ q.2.2 ∧ q.2.1 ≠ e 0 ∧ q.2.2 ≠ e 0) ∨
    q.2 ∉ tsupport χ ∨ q.2 ∈ Z ×ˢ Z} with hU₀
  have hp₁s : IsSmoothFormOn familyModel U₀ p₁ :=
    isSmoothFormOn_secantPotential hT h00 hZo hDs hχs hχD
  set S : Set (ℝ × (M × M)) :=
    {q | q.2.1 ≠ q.2.2 ∧ q.2.1 ≠ e 0 ∧ q.2.2 ≠ e 0} with hS
  have hSo : IsOpen S :=
    (isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).inter
      (isOpen_pairsOff (e 0))
  have hO2 : IsOpen {q : ℝ × (M × M) | q.2 ∉ tsupport χ} :=
    (isClosed_tsupport χ).isOpen_compl.preimage continuous_snd
  have hO3 : IsOpen {q : ℝ × (M × M) | q.2 ∈ Z ×ˢ Z} :=
    (hZo.prod hZo).preimage continuous_snd
  have hU₀o : IsOpen U₀ := hSo.union (hO2.union hO3)
  have hzero : ∀ q : ℝ × (M × M), q.2 ∉ tsupport χ ∨ q.2 ∈ Z ×ˢ Z → Φ q = 0 := by
    intro q hq
    have h0 : Manifold.extDeriv familyModel
        (0 : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ) q = 0 := by
      simpa using congrFun (Manifold.extDeriv_smul (I := familyModel) 0
        (0 : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ)) q
    rcases hq with hq | hq
    · rw [hΦ, extDeriv_congr_of_eqOn hO2 (η' := 0)
        (fun y hy => secantPotential_eq_zero (image_eq_zero_of_notMem_tsupport hy)) hq, h0]
    · rw [hΦ, extDeriv_congr_of_eqOn hO3 (η' := 0)
        (fun y hy => secantPotential_eq_zero_of_mem hT h00 hy) hq, h0]
  -- the propagator on the pairs, pulled back
  set S' : Set (M × M) := {p | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0} with hS'
  have hS'o : IsOpen S' := (isOpen_ne_fun continuous_fst continuous_snd).inter
    ((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))
  have hηS : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) S' η := fun p hp =>
    contDiffWithinAt_formInChartB_of_contDiffOn hS'o hp (hηs p)
  have hsnd : ∀ q : ℝ × (M × M),
      ContMDiffAt familyModel ((𝓡 3).prod (𝓡 3)) ∞ (Prod.snd : ℝ × (M × M) → M × M) q :=
    fun q => contMDiffAt_snd
  set pr := pullback familyModel ((𝓡 3).prod (𝓡 3)) (Prod.snd : ℝ × (M × M) → M × M) η with hpr
  have hprs : IsSmoothFormOn familyModel S pr :=
    hηS.pullback hSo (fun q _ => hsnd q) fun q hq => hq
  have hΦS : IsSmoothFormOn familyModel S Φ :=
    (hp₁s.extDeriv hU₀o).mono subset_union_left
  have hpath : ∀ w : E3, ‖w‖ < r → ContMDiffAt (𝓡 3) (𝓡 3) ∞ e w := fun w hw =>
    (hel ⟨w, mem_ball_zero_iff.2 (hw.trans_le hr1)⟩).contMDiffAt
  have hmemZ : ∀ w : E3, ‖w‖ < r → e w ∈ Z := fun w hw => ⟨w, mem_ball_zero_iff.2 hw, rfl⟩
  refine ⟨pr + Φ, ⟨hstd, hB, fun p₀ => ?_, fun q h1 h2 h3 => ?_, ?_, fun x₀ => ?_, fun x₀ => ?_,
    ?_, ?_⟩, ?_⟩
  · exact contDiffOn_formInChartB_of_forall (hprs.add hΦS) p₀
  · have hq : q ∈ S := ⟨h1, h2, h3⟩
    rw [hprs.extDeriv_add hΦS hq, hΦ, extDeriv_extDeriv_apply hU₀o hp₁s (Or.inl hq),
      hηS.extDeriv_pullback hSo (fun q _ => hsnd q) (fun q hq => hq) hq, add_zero]
    ext v
    rw [pullback_apply, hηc q.2 h1 h2 h3]
    rfl
  · -- antisymmetry
    intro u x y hxy hx hy s s' a b a' b'
    set σ : ℝ × (M × M) → ℝ × (M × M) := fun q => (q.1, q.2.2, q.2.1) with hσ
    have hσs : ∀ q, ContMDiffAt familyModel familyModel ∞ σ q := fun q =>
      contMDiffAt_fst.prodMk ((contMDiffAt_snd.comp q contMDiffAt_snd).prodMk
        (contMDiffAt_fst.comp q contMDiffAt_snd))
    have hq : ((u, x, y) : ℝ × (M × M)) ∈ S := ⟨hxy, hx, hy⟩
    have hq' : σ (u, x, y) ∈ U₀ := Or.inl ⟨hxy.symm, hy, hx⟩
    have hm : ∀ p : M × M, p.1 ≠ e 0 → p.2 ≠ e 0 →
        MDifferentiableAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) D p := fun p h h' =>
      (hDs p h h').mdifferentiableAt (by simp)
    have hanti : pullback familyModel familyModel σ Φ (u, x, y) = -Φ (u, x, y) := by
      rw [hΦ, ← extDeriv_pullback_apply (Eventually.of_forall hσs)
        ((hp₁s _ hq').differentiableWithinAt (by simp)),
        extDeriv_congr_of_eqOn hSo (η' := (-1 : ℝ) • p₁) (fun q hq => ?_) hq,
        Manifold.extDeriv_smul]
      · simp
      · rw [Pi.smul_apply, neg_one_smul]
        exact secantPotential_swap hT h00 hDsymm hχsymm q (hm _ hq.2.1 hq.2.2)
          (hm _ hq.2.2 hq.2.1)
    have hmf : ∀ (t : ℝ) (c d : E3), mfderiv familyModel familyModel σ (u, x, y) (t, c, d) =
        (t, d, c) := by
      intro t c d
      have h1 : MDifferentiableAt familyModel (𝓡 3) (fun q : ℝ × (M × M) => q.2.2) (u, x, y) :=
        mdifferentiableAt_snd.comp _ mdifferentiableAt_snd
      have h2 : MDifferentiableAt familyModel (𝓡 3) (fun q : ℝ × (M × M) => q.2.1) (u, x, y) :=
        mdifferentiableAt_fst.comp _ mdifferentiableAt_snd
      rw [hσ]
      erw [mdifferentiableAt_fst.mfderiv_prod (h1.prodMk h2), h1.mfderiv_prod h2, mfderiv_fst,
        show (fun q : ℝ × (M × M) => q.2.2) = Prod.snd ∘ Prod.snd from rfl,
        mfderiv_comp (u, x, y) mdifferentiableAt_snd mdifferentiableAt_snd,
        show (fun q : ℝ × (M × M) => q.2.1) = Prod.fst ∘ Prod.snd from rfl,
        mfderiv_comp (u, x, y) mdifferentiableAt_fst mdifferentiableAt_snd,
        mfderiv_snd, mfderiv_snd, mfderiv_fst]
      rfl
    have h1 : Φ (u, y, x) ![(s, b, a), (s', b', a')] =
        -Φ (u, x, y) ![(s, a, b), (s', a', b')] := by
      refine Eq.trans ?_ (congrArg (fun L => L ![(s, a, b), (s', a', b')]) hanti)
      show _ = Φ (σ (u, x, y)) _
      congr 1
      funext i
      fin_cases i
      · exact (hmf s a b).symm
      · exact (hmf s' a' b').symm
    have hmid : ∀ (p : M × M) (t t' : ℝ) (c c' : E3 × E3),
        pr (u, p) ![(t, c), (t', c')] = η p ![c, c'] := by
      intro p t t' c c'
      rw [hpr, pullback_apply]
      congr 1
      funext i
      fin_cases i <;> (erw [mfderiv_snd]; rfl)
    show pr (u, y, x) _ + Φ (u, y, x) _ = -(pr (u, x, y) _ + Φ (u, x, y) _)
    rw [hmid, hmid, h1, hηa x y hxy hx hy a b a' b']
    ring
  · -- the diagonal
    set dp := diagonalPotential τ D Θ₀ χ x₀ with hdp
    have hoff : ∀ q : P3, q.2 ∈ polarDomain x₀ ∩ {q | (extChartAt (𝓡 3) x₀).symm (polarMap q).1 ≠
        e 0 ∧ (extChartAt (𝓡 3) x₀).symm (polarMap q).2 ≠ e 0} → q ∈ polarOff x₀ (e 0) :=
      fun q hq => ⟨⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2.1, hq.2.2⟩, hq.1.2.2.2⟩
    refine extendsAs_add (hηd x₀).1
      (C := show P3 → P3 [⋀^Fin 2]→L[ℝ] ℝ from Manifold.extDeriv 𝓘(ℝ, P3) dp)
      (fun q hq _ => ?_) ?_ (fun q hq hpos => ?_) (fun i q hq h0 w₁ w₂ h₁ h₂ => ?_)
    · exact (((contMDiffAt_polarPair (hoff (0, q) hq)).comp q
        (f := fun q : E3 × ℝ × E3 => ((0 : ℝ), q))
        ((contDiffAt_const.prodMk contDiffAt_id).contMDiffAt))).mdifferentiableAt (by simp)
    · exact (contDiffOn_extDeriv_diagonalPotential hT.smooth hDs hD0 hDd hχs hχD x₀).mono
        fun q hq => hoff q hq.2
    · have hq' := hoff q hq
      have hs : 0 < q.2.2.1 := hpos 0
      set W : Set P3 := polarOff x₀ (e 0) ∩ {q | 0 < q.2.2.1}
      have hWo : IsOpen W := (isOpen_polarOff x₀ (e 0)).inter
        (isOpen_lt continuous_const (by fun_prop))
      have hmap : ∀ x : P3, x ∈ W →
          ((x.1, polarPair x₀ x.2) : ℝ × (M × M)) ∈ U₀ := fun x hx =>
        Or.inl ⟨polarPair_ne hx.1 hx.2.ne', hx.1.1.2, hx.1.2.1.2⟩
      have hf : ∀ x ∈ W, ContMDiffAt 𝓘(ℝ, P3) familyModel ∞
          (fun q : P3 => (q.1, polarPair x₀ q.2)) x := fun x hx =>
        contDiffAt_fst.contMDiffAt.prodMk (contMDiffAt_polarPair hx.1)
      have := hp₁s.extDeriv_pullback hWo hf hmap (x := q) ⟨hq', hs⟩
      rw [extDeriv_congr_of_eqOn hWo
        (fun x hx => pullback_secantPotential_eq hb hDs hD0 hDd hx.1 hx.2) ⟨hq', hs⟩] at this
      exact this
    · have hq' := hoff q hq
      have hxa := hq'.1.2
      have hflat : ∀ᶠ x : M in 𝓝 ((extChartAt (𝓡 3) x₀).symm q.2.1),
          χ (x, x) = 1 ∨ ∀ u d, Θ₀ (u, x, d) = 0 := by
        by_cases hz : (extChartAt (𝓡 3) x₀).symm q.2.1 ∈ Z
        · exact eventually_of_mem (hZo.mem_nhds hz)
            fun x hx => Or.inr fun u d => hT.eq_zero_of_mem h00 u hx d
        · exact (hχ1 _ hz).mono fun x hx => Or.inl hx
      have hkey := extDeriv_diagonalPotential_apply hT.smooth hτ hDs hD0 hDd hχs hχD hq' h0 hflat
        w₁ w₂ h₁ h₂
      have hd0 : framedDirection x₀ τ (q.2.1, q.2.2.2) ≠ 0 := fun h =>
        hq'.2.2 (eq_zero_of_framedDirection_eq_zero hq'.1.1 h)
      set G : E3 × ℝ × E3 → E3 := fun q => framedDirection x₀ τ (q.1, q.2.2) with hG
      have hGd : DifferentiableAt ℝ G q.2 :=
        DifferentiableAt.comp (g := framedDirection x₀ τ) q.2
          ((contDiffAt_framedDirection (w := (q.2.1, q.2.2.2)) isOpen_compl_singleton hτ x₀ hq'.1.1 hxa).differentiableAt
            (by simp)) (by fun_prop)
      have hG' : DifferentiableAt ℝ (fun w : P3 => G w.2) q := hGd.comp q differentiableAt_snd
      have hw : ∀ w : P3, ∃ s a, mfderiv 𝓘(ℝ, P3) familyModel (framedPoint τ x₀) q w =
          (s, a, fderiv ℝ G q.2 w.2) := by
        intro w
        refine ⟨mfderiv 𝓘(ℝ, P3) 𝓘(ℝ, ℝ) (fun x : P3 => x.1) q w,
          mfderiv 𝓘(ℝ, P3) (𝓡 3) (fun x : P3 => (extChartAt (𝓡 3) x₀).symm x.2.1) q w,
          (mfderiv_triple (g := fun w : P3 => G w.2)
          (differentiableAt_fst.mdifferentiableAt)
          ((contMDiffAt_polarFirst x₀ hq'.1.1).mdifferentiableAt (by simp))
          hG'.mdifferentiableAt w).trans ?_⟩
        refine Prod.ext rfl (Prod.ext rfl ?_)
        show mfderiv 𝓘(ℝ, P3) (𝓡 3) (fun w : P3 => G w.2) q w = fderiv ℝ G q.2 w.2
        rw [mfderiv_eq_fderiv, fderiv_fun_comp q hGd differentiableAt_snd, fderiv_snd]
        rfl
      obtain ⟨s₁, a₁, e₁⟩ := hw w₁
      obtain ⟨s₂, a₂, e₂⟩ := hw w₂
      show solidAngleForm (G q.2) ![fderiv ℝ G q.2 w₁.2, fderiv ℝ G q.2 w₂.2] +
        Manifold.extDeriv 𝓘(ℝ, P3) dp q ![w₁, w₂] =
        B (framedPoint τ x₀ q) (mfderiv 𝓘(ℝ, P3) familyModel (framedPoint τ x₀) q ∘ ![w₁, w₂])
      have hv : mfderiv 𝓘(ℝ, P3) familyModel (framedPoint τ x₀) q ∘ ![w₁, w₂] =
          ![(s₁, a₁, fderiv ℝ G q.2 w₁.2), (s₂, a₂, fderiv ℝ G q.2 w₂.2)] :=
        funext fun j => by fin_cases j <;> assumption
      rw [hdp, hkey, pullback_apply, extDeriv_congr_of_eqOn hne hval
        (show framedPoint τ x₀ q ∈ {q : ℝ × (M × E3) | q.2.2 ≠ 0} from hd0)]
      show _ + Manifold.extDeriv familyModel Θ (framedPoint τ x₀ q)
        (mfderiv 𝓘(ℝ, P3) familyModel (framedPoint τ x₀) q ∘ ![w₁, w₂]) = _
      rw [hv]
      exact (hBΘ _ _ _ hxa hd0 _ _ _ _ _ _).symm
  · -- the first point at infinity
    set Q : ℝ × E3 × E3 → M × M :=
      fun q => (e (q.1 • q.2.1), (extChartAt (𝓡 3) x₀).symm q.2.2) with hQ
    set V : Set (ℝ × E3 × E3) :=
      {q | ‖q.1 • q.2.1‖ < r ∧ q.2.2 ∈ (extChartAt (𝓡 3) x₀).target} with hV
    have hVo : IsOpen V :=
      (isOpen_lt (by fun_prop : Continuous fun q : ℝ × E3 × E3 => ‖q.1 • q.2.1‖)
        continuous_const).inter
      ((isOpen_extChartAt_target x₀).preimage
        (by fun_prop : Continuous fun q : ℝ × E3 × E3 => q.2.2))
    have hQs : ∀ q ∈ V, ContMDiffAt 𝓘(ℝ, ℝ × E3 × E3) ((𝓡 3).prod (𝓡 3)) ∞ Q q := fun q hq =>
      ((hpath _ hq.1).comp q (f := fun q : ℝ × E3 × E3 => q.1 • q.2.1)
        (ContDiffAt.contMDiffAt (by fun_prop))).prodMk
        (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hq.2)).comp q
            (f := fun q : ℝ × E3 × E3 => q.2.2) (ContDiffAt.contMDiffAt (by fun_prop)))
    set Qu : ℝ × (ℝ × E3 × E3) → ℝ × (M × M) := fun q => (q.1, Q q.2) with hQu
    have hQus : ∀ q, q.2 ∈ V → ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × E3 × E3)) familyModel ∞ Qu q :=
      fun q hq => contDiffAt_fst.contMDiffAt.prodMk
        ((hQs _ hq).comp q (f := fun q : ℝ × (ℝ × E3 × E3) => q.2) contDiffAt_snd.contMDiffAt)
    set W : Set (ℝ × (ℝ × E3 × E3)) := Prod.snd ⁻¹' V ∩ Qu ⁻¹' U₀
    have hWo : IsOpen W := by
      refine ContinuousOn.isOpen_inter_preimage (fun q hq => ?_)
        (hVo.preimage continuous_snd) hU₀o
      exact (hQus q hq).continuousAt.continuousWithinAt
    have hC := (hp₁s.extDeriv hU₀o).pullback (I := 𝓘(ℝ, ℝ × (ℝ × E3 × E3))) hWo
      (fun q hq => hQus q hq.1) (fun q hq => hq.2)
    have hdom : ∀ q : ℝ × (ℝ × E3 × E3), q.2 ∈ {q : ℝ × E3 × E3 | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧
        ‖q.1 • q.2.1‖ < r ∧ q.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
        (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e 0 ∧
        (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e (q.1 • q.2.1)} → q ∈ W := by
      rintro ⟨u, s, α, z⟩ ⟨hs0, hα, hlt, hz, hza, hne'⟩
      refine ⟨⟨hlt, hz⟩, ?_⟩
      rcases eq_or_lt_of_le hs0 with h | h
      · refine Or.inr (Or.inl fun hm => (hχt hm).2.1 ?_)
        simp only [] at h
        simp [hQu, hQ, ← h]
      · refine Or.inl ⟨hne'.symm, fun he' => ?_, hza⟩
        exact smul_ne_zero h.ne' hα (hinj (mem_ball_zero_iff.2 (hlt.trans_le hr1))
          (Metric.mem_ball_self one_pos) he')
    refine extendsAs_add (hηd x₀).2
      (C := show ℝ × (ℝ × E3 × E3) → (ℝ × (ℝ × E3 × E3)) [⋀^Fin 2]→L[ℝ] ℝ from
        pullback 𝓘(ℝ, ℝ × (ℝ × E3 × E3)) familyModel Qu Φ)
      (fun q hq _ => (hQs q ⟨hq.2.2.1, hq.2.2.2.1⟩).mdifferentiableAt (by simp))
      ((contDiffOn_of_isSmoothFormOn hC).mono fun q hq => hdom q hq.2)
      (fun q _ _ => rfl) (fun i q hq h0 w₁ w₂ _ _ => ?_)
    have hz : Φ (Qu q) = 0 := hzero _ (Or.inl fun hm => (hχt hm).2.1 (by
      have : q.2.1 = 0 := h0
      simp [hQu, hQ, this]))
    show solidAngleForm _ _ + Φ (Qu q) _ = solidAngleForm _ _
    rw [hz]
    refine (add_zero _).trans ?_
    congr 1
    funext j
    fin_cases j <;> rfl
  · -- both points at infinity
    refine extendsAs_add hηi (C := 0) (fun q hq _ => ?_) contDiffOn_const (fun q hq _ => ?_)
      (fun i q hq h0 w₁ w₂ _ _ => ?_)
    · exact MDifferentiableAt.prodMk
        (((hpath _ hq.2.2.2.2.2.1).mdifferentiableAt (by simp)).comp q
          (f := fun q : ℝ × ℝ × E3 × E3 => q.1 • q.2.2.1)
          (DifferentiableAt.mdifferentiableAt (by fun_prop)))
        (((hpath _ hq.2.2.2.2.2.2).mdifferentiableAt (by simp)).comp q
          (f := fun q : ℝ × ℝ × E3 × E3 => q.1 • (q.2.2.1 + q.2.1 • q.2.2.2))
          (DifferentiableAt.mdifferentiableAt (by fun_prop)))
    · ext v
      show (0 : ℝ) = Φ _ _
      rw [hzero _ (Or.inr ⟨hmemZ _ hq.2.2.2.2.2.1, hmemZ _ hq.2.2.2.2.2.2⟩)]
      rfl
    · refine (add_zero _).trans ?_
      show _ = solidAngleForm _ _
      congr 1
      funext j
      fin_cases j <;> rfl
  · -- both points at infinity, the first one faster
    refine extendsAs_add hηf (C := 0) (fun q hq _ => ?_) contDiffOn_const (fun q hq _ => ?_)
      (fun i q hq h0 w₁ w₂ _ _ => ?_)
    · exact MDifferentiableAt.prodMk
        (((hpath _ hq.2.2.2.2.2.1).mdifferentiableAt (by simp)).comp q
          (f := fun q : ℝ × ℝ × E3 × E3 => (q.1 * q.2.1) • q.2.2.1)
          (DifferentiableAt.mdifferentiableAt (by fun_prop)))
        (((hpath _ hq.2.2.2.2.2.2).mdifferentiableAt (by simp)).comp q
          (f := fun q : ℝ × ℝ × E3 × E3 => q.1 • q.2.2.2)
          (DifferentiableAt.mdifferentiableAt (by fun_prop)))
    · ext v
      show (0 : ℝ) = Φ _ _
      rw [hzero _ (Or.inr ⟨hmemZ _ hq.2.2.2.2.2.1, hmemZ _ hq.2.2.2.2.2.2⟩)]
      rfl
    · refine (add_zero _).trans ?_
      show _ = solidAngleForm _ _
      congr 1
      funext j
      fin_cases j <;> rfl
  · -- the start
    intro x y hxy
    set ι : M × M → ℝ × (M × M) := fun p => ((0 : ℝ), p) with hι
    have hιs : ∀ p, ContMDiffAt ((𝓡 3).prod (𝓡 3)) familyModel ∞ ι p := fun p =>
      contMDiffAt_const.prodMk contMDiffAt_id
    have hmf : ∀ (p : M × M) (c : E3 × E3),
        mfderiv ((𝓡 3).prod (𝓡 3)) familyModel ι p c = ((0 : ℝ), c) := by
      intro p c
      erw [mfderiv_prod_right]
      rfl
    have hdz : pullback ((𝓡 3).prod (𝓡 3)) familyModel ι Φ (x, y) = 0 := by
      by_cases hoff : x = e 0 ∨ y = e 0
      · ext v
        rw [pullback_apply, hzero (ι (x, y)) (Or.inl fun hm => hoff.elim (hχt hm).2.1 (hχt hm).2.2)]
        rfl
      obtain ⟨hx, hy⟩ := not_or.1 hoff
      rw [hΦ, ← extDeriv_pullback_apply (Eventually.of_forall hιs)
        ((hp₁s (ι (x, y)) (Or.inl ⟨hxy, hx, hy⟩)).differentiableWithinAt (by simp)),
        extDeriv_congr_of_eqOn hS'o (η' := (0 : ℝ) • (0 : (p : M × M) →
          TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ)) (fun p hp => ?_)
          (show (x, y) ∈ S' from ⟨hxy, hx, hy⟩), Manifold.extDeriv_smul, zero_smul]
      · rfl
      · ext v
        obtain ⟨⟨c, d⟩, rfl⟩ : ∃ w : E3 × E3, v = ![w] :=
          ⟨v 0, funext fun i => by fin_cases i; rfl⟩
        have h := secantPotential_initial (χ := χ) hT h00 p
          ((hDs p hp.2.1 hp.2.2).mdifferentiableAt (by simp)) c d
        rw [Pi.smul_apply, zero_smul]
        show secantPotential D Θ₀ χ (ι p) _ = 0
        refine Eq.trans ?_ h
        congr 1
        funext i
        fin_cases i
        exact hmf p (c, d)
    ext v
    show pr (0, x, y) (fun i => ((0 : ℝ), v i)) + Φ (0, x, y) (fun i => ((0 : ℝ), v i)) = _
    have h1 : Φ (0, x, y) (fun i => ((0 : ℝ), v i)) = 0 := by
      refine Eq.trans ?_ (congrArg (fun L => L v) hdz)
      show _ = Φ (ι (x, y)) _
      congr 1
      funext i
      exact (hmf (x, y) (v i)).symm
    rw [h1, add_zero]
    refine congrArg (η (x, y)) (funext fun i => ?_)
    erw [mfderiv_snd]
    rfl

end Manifold3.KKT

end
