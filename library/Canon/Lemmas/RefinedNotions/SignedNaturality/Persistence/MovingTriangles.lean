/-
Signs of triangles for a moving complex structure in a steady system.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.TriangleDeform
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.TriangleFields
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.TrianglePotentials

/-!
# Triangles for a moving complex structure

Diffeomorphisms that move with a parameter carry three tori to others, and frames of the image tori
move with them.  In a steady system the signs of a triangle that these frames define at the complex
structures of the images are near the first parameter those that the first frames define at the
pulled back structures: one border frames a path of framed representatives.

## Main results

* `RefinedNotions.isContinuousTriangleFamily_withFrame`: moving frames give continuous families.
* `RefinedNotions.eventually_triangleOrientationSign_eq`: the signs agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation
open HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation FarFloer.Sutured FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep IsOverTriangle
  IsContinuousTriangleFamily triangleOperator triangleSections triangleTargets triangleForms)

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {r : StripRep d X} {k : ℤ} {R R' : ℝ}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- A framed representative is framed beyond a larger time. -/
theorem IsFramedTriangle.mono (h : IsFramedTriangle F r x y v k R) (hR : R ≤ R') :
    IsFramedTriangle F r x y v k R' where
  __ := h
  one_le := h.one_le.trans hR
  left s hs t ht := h.left s hs t (ht.trans (neg_le_neg hR))
  corner s hs t ht := h.corner s hs t (ht.trans (neg_le_neg hR))
  right s hs t ht := h.right s hs t (hR.trans ht)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Representatives that stand still at a point settle there uniformly. -/
theorem hasUniformEnd_of_still {q : ℝ → StripRep d X} {z : X} {σ : ℤˣ}
    (f S : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (h : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, R ≤ ((σ : ℤ) : ℝ) * t →
        (q τ).map (s, t) = z ∧ (q τ).frame (s, t) = f τ s ∧ (q τ).potential (s, t) = S τ s) :
    StripRep.HasUniformEnd q z σ := by
  refine fun ε hε => ⟨R, fun τ hτ s hs t t' ht ht' => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h τ hτ s hs t ht
  obtain ⟨f1, f2, f3⟩ := h τ hτ s hs t' ht'
  rw [frameInChart_eq, frameInChart_eq, e1, e2, e3, f1, f2, f3]
  simp only [sub_self, norm_zero, hε, and_true]
  exact mem_extChartAt_source z

/-- **Moving frames and potentials** that stand still near the corners give continuous families. -/
theorem isContinuousTriangleFamily_withFrame (hr : IsOverTriangle r K₀ ψ)
    (hrF : IsFramedTriangle F r x y v k R) {N S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {a b c : ℝ → Fin d → ℝ}
    (hN : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => N q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ triangleStrip))
    (hS : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => S q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ triangleStrip))
    (hNR : ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, N τ (s, t) = N τ (s, -R) ∧
      N τ (s, -t) = N τ (s, R) ∧ N τ (cornerPoint (s, t)) = N τ (cornerPoint (s, -R)))
    (hSR : ∀ τ, IsTriangleStaticPotential (a τ) (b τ) (c τ) R (S τ))
    (hK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ triangleStrip,
      FarFloer.ContactIndependence.frameStructure (withFrame r (N τ) (S τ)) (K τ) p =
        Gauge.mulI d) :
    IsContinuousTriangleFamily (fun τ => withFrame r (N τ) (S τ)) K x y v := by
  have hR := hrF.one_le
  have hneg {t : ℝ} (ht : R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t) : t ≤ -R := by
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at ht
    linarith
  have hst {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ≠ 0) : (s, t) ∈ triangleStrip :=
    ⟨⟨hs, mem_univ _⟩, fun h => ht (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
  have hcp {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ≤ -R) : cornerPoint (s, t) ∈ triangleStrip :=
    (cornerPoint_mem (q := (s, t)) ⟨hs, mem_univ _⟩ (show t < 0 by linarith)).1
  have hu (e : ℝ × ℝ → ℝ × ℝ) (σ : ℤˣ) (he : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, R ≤ ((σ : ℤ) : ℝ) * t →
      e (s, t) ∈ triangleStrip) : FarFloer.ContactIndependence.HasUniformStructure
        (fun τ => withFrame r (N τ) (S τ)) K e σ := fun ε hε => ⟨R, fun τ hτ s hs t t' ht ht' => by
    rw [hK τ hτ _ (he s hs t ht), hK τ hτ _ (he s hs t' ht'), sub_self, norm_zero]
    exact hε⟩
  refine ⟨?_, hS,
    hasUniformEnd_of_still (R := R) (fun τ s => r.frame (s, -R) * N τ (s, -R))
      (fun τ _ => diagI (a τ)) fun τ _ s hs t ht => ⟨(hrF.left s hs t (hneg ht)).1,
        congrArg₂ (· * ·) ((hrF.left s hs t (hneg ht)).2.trans (hrF.left s hs _ le_rfl).2.symm)
          (hNR τ s hs t (hneg ht)).1, ((hSR τ).2 s t).1 (hneg ht)⟩,
    hasUniformEnd_of_still (R := R) (fun τ s => r.frame (s, R) * N τ (s, R))
      (fun τ _ => diagI (c τ)) fun τ _ s hs t ht => ?_,
    hasUniformEnd_of_still (R := R)
      (fun τ s => r.frame (cornerPoint (s, -R)) * N τ (cornerPoint (s, -R)))
      (fun τ _ => diagI (b τ)) fun τ hτ s hs t ht => ⟨(hrF.corner s hs t (hneg ht)).1,
        congrArg₂ (· * ·) ((hrF.corner s hs t (hneg ht)).2.trans (hrF.corner s hs _ le_rfl).2.symm)
          (hNR τ s hs t (hneg ht)).2.2, ?_⟩,
    hu _ _ fun s hs t ht => hst hs (by have := hneg ht; linarith),
    hu _ _ fun s hs t ht => hst hs (by simp at ht; linarith),
    hu _ _ fun s hs t ht => hcp hs (hneg ht)⟩
  · exact hr.2.2.1.continuousOn.comp
      (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.2.1, N a.1 a.2.1 a.2.2))
      (((continuous_fst.comp continuous_snd).continuousOn).prodMk
        ((hN.comp (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.1, a.2.1))
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          fun a ha => ⟨ha.1, ha.2.1⟩).clm_apply (continuous_snd.comp continuous_snd).continuousOn))
      fun a ha => ⟨ha.2.1, mem_univ _⟩
  · have ht' : R ≤ t := by simpa using ht
    have e := (hNR τ s hs (-t) (neg_le_neg ht')).2.1
    rw [neg_neg] at e
    exact ⟨(hrF.right s hs t ht').1, congrArg₂ (· * ·)
      ((hrF.right s hs t ht').2.trans (hrF.right s hs _ le_rfl).2.symm) e, ((hSR τ).2 s t).2.1 ht'⟩
  · rw [← ((hSR τ).2 s t).2.2 hs (hneg ht), cornerPotential, ← hK τ hτ _ (hcp hs (hneg ht))]
    rfl

/-- A change of the frame by one keeps a framed representative. -/
theorem IsFramedTriangle.withFrame_of_one {N S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : IsFramedTriangle F r x y v k R) (hN : ∀ p ∈ triangleStrip, N p = 1) :
    IsFramedTriangle F (withFrame r N S) x y v k R := by
  have e {p : ℝ × ℝ} (hp : p ∈ triangleStrip) : (withFrame r N S).frame p = r.frame p :=
    (congrArg (r.frame p * ·) (hN p hp)).trans (mul_one _)
  have hR := h.one_le
  have m1 (t : ℝ) : ((1 : ℝ), t) ∈ triangleStrip := ⟨⟨by simp, mem_univ _⟩, by simp⟩
  have hst {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ≠ 0) : (s, t) ∈ triangleStrip :=
    ⟨⟨hs, mem_univ _⟩, fun h => ht (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
  exact ⟨hR, fun p hp w => e hp ▸ h.map_smul_I p hp w, fun t w => e (m1 t) ▸ h.edge_one t w,
    fun t ht w => e (edge_mem_triangleStrip ht.ne).1 ▸ h.edge_lower t ht w,
    fun t ht w => e (edge_mem_triangleStrip ht.ne').1 ▸ h.edge_upper t ht w,
    fun s hs t ht => e (hst hs (by linarith)) ▸ h.left s hs t ht,
    fun s hs t ht => e (cornerPoint_mem (q := (s, t)) ⟨hs, mem_univ _⟩
      (show t < 0 by linarith)).1 ▸ h.corner s hs t ht,
    fun s hs t ht => e (hst hs (by linarith)) ▸ h.right s hs t ht⟩

section Complex

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- **The sign of a framed representative** at the complex structure is that of its potential. -/
theorem IsFramedTriangle.triangleOrientationSign_eq (h : IsFramedTriangle F r x y v k R)
    (hF : F.ExtendsLocally) (hsgn : IsTriangleModelSigns sgn)
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K₀) (hI : IsComplexFamily K₀) (hr : IsOverTriangle r K₀ ψ)
    {b : StripBorder d} (hb : b.IsFraming (triangleOperator r K₀) (triangleSections d)
      (triangleTargets d) (triangleForms d)) :
    triangleOrientationSign sgn F x y v K₀ r b =
      sgn (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) r.potential b := by
  rw [SignedNecks.triangleOrientationSign_complex hF hsgn hK hI hr h.isTriangleGauge hb,
    triangleGaugeSign, gaugePotential_one]
  simp only [Ring.inverse_one]
  rfl

variable {Y : ℝ → Type*} [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace (Fin d → ℂ) (Y a)]
  [∀ a, IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (Y a)] [∀ a, IsManifold 𝓘(ℂ, Fin d → ℂ) ω (Y a)]
  {Tα' Tβ' Tγ' : ∀ a, Set (Y a)} {Φ : ∀ a, X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Y a}
  {F' : ∀ a, FramedTriple (d := d) (Tα' a) (Tβ' a) (Tγ' a)}
  {A B C : ℝ → X → Matrix (Fin d) (Fin d) ℝ} {t₀ : ℝ} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- **Signs of triangles near the parameter** for a steady system. -/
theorem eventually_triangleOrientationSign_eq (hM : AreMovingTriples Φ F F' A B C t₀)
    (hst : IsSteady s) (hs : IsSignSystem s) (hsgn : IsTriangleSignSystem s sgn)
    (hK : ∀ a, Intertwines (Φ a) (K a) (complexPath d (Y a))) (hK₀ : K t₀ = complexPath d X)
    (hKc : ∀ z : X, ContinuousOn (fun b : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (K b.1) z b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)))
    (ht : ∀ᶠ a in 𝓝 t₀, IsTamedTriangleFamily Tα Tβ Tγ fun _ => K a 0)
    (ht' : ∀ a, IsTamedTriangleFamily (Tα' a) (Tβ' a) (Tγ' a) fun _ => complexPath d (Y a) 0)
    (hrF : IsFramedTriangle F r x y v k R) (hr : IsOverTriangle r K₀ ψ) :
    ∀ᶠ a in 𝓝 t₀, ∃ (q : StripRep d X) (b : StripBorder d), IsOverTriangle q (fun _ => K a 0) ψ ∧
      b.IsFraming (triangleOperator q fun _ => K a 0) (triangleSections d) (triangleTargets d)
        (triangleForms d) ∧
      triangleOrientationSign sgn (F' a) (Φ a x) (Φ a y) (Φ a v) (fun _ => complexPath d (Y a) 0)
          (pushRep (Φ a) q) b =
        triangleOrientationSign sgn F x y v (fun _ => K a 0) q b := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hF : F.ExtendsLocally :=
    ⟨hM.ab.extendsLocally, hM.bc.extendsLocally, hM.ac.extendsLocally⟩
  have hF' a : (F' a).ExtendsLocally :=
    ⟨hM.ab.extendsLocally' a, hM.bc.extendsLocally' a, hM.ac.extendsLocally' a⟩
  have hz a : ∀ z : ℂ, Intertwines (Φ a) (fun _ => (fun _ : ℂ => K a 0) z)
      fun _ => (fun _ : ℂ => complexPath d (Y a) 0) z := fun _ _ p w => hK a 0 p w
  obtain ⟨R₁, N, -, hNc, hNs, hN₀, hNF, hNR, hNu⟩ := hM.exists_fields hK hK₀ hKc hr hrF
  obtain ⟨R₂, D, S, hS, hSn, hSc⟩ := exists_moving_trianglePotential d
  obtain ⟨hxI, hyI, hvI⟩ := mem_inter_of_isOverTriangle hr
  choose L hL using fun a =>
    exists_isOverTriangle_pushRep (Φ a) (hM.ab.image_α a) (hM.ab.image_β a) (hM.ac.image_β a) hr
  have hmem a := mem_inter_of_isOverTriangle (hL a)
  -- the moving ends and the potentials between them
  let e (a : ℝ) : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) :=
    ((F' a).ab.angle (Φ a x), (F' a).bc.angle (Φ a y), shiftEnd k ((F' a).ac.angle (Φ a v)))
  have he : Continuous e := (hM.ab.continuous_angle x hxI).prodMk
    ((hM.bc.continuous_angle y hyI).prodMk
      ((continuous_shiftEnd k).comp (hM.ac.continuous_angle v hvI)))
  have hge a : IsGeneric (e a).1 ∧ IsGeneric (e a).2.1 ∧ IsGeneric (e a).2.2 :=
    ⟨(F' a).ab.isGeneric _ (hmem a).1, (F' a).bc.isGeneric _ (hmem a).2.1,
      ((F' a).ac.isGeneric _ (hmem a).2.2).shiftEnd k⟩
  let q (a : ℝ) : StripRep d X := withFrame r (N a) (S (e a))
  have hY {a : ℝ} (ha : ∀ p ∈ triangleStrip, IsUnit (N a p)) := ((hNF a (S (e a))).mono
    (le_max_left R₁ R₂)).isOverTriangle (r := pushRep (Φ a) r) (hL a) (hNs a) ha
      (hS (e a)).1.contDiffOn ((hS (e a)).2.mono (le_max_right _ _))
      (K' := fun _ => complexPath d (Y a) 0) fun _ _ _ _ => rfl
  have hq {a : ℝ} (ha : ∀ p ∈ triangleStrip, IsUnit (N a p)) :
      IsOverTriangle (q a) (fun _ => K a 0) ψ :=
    (SignedNaturality.isOverTriangle_pushRep_iff (hz a) (hM.ab.image_α a) (hM.ab.image_β a)
      (hM.ac.image_β a) rfl rfl rfl).1 (hY ha)
  have hκ {a : ℝ} (ha : ∀ p ∈ triangleStrip, IsUnit (N a p)) : ∀ p ∈ triangleStrip,
      FarFloer.ContactIndependence.frameStructure (q a) (fun _ => K a 0) p = Gauge.mulI d :=
    fun p hp => (SignedNaturality.frameStructure_pushRep (hz a) (q a) p).symm.trans
      (frameStructure_eq_mulI (fun _ _ _ _ => rfl) hp ((hY ha).2.1 p hp).2
        ((hNF a (S (e a))).map_smul_I p hp))
  have hop {a : ℝ} (ha : ∀ p ∈ triangleStrip, IsUnit (N a p)) :
      triangleOperator (q a) (fun _ => K a 0) = triangleModelOperator (S (e a)) := by
    funext ξ p
    by_cases hp : p ∈ triangleStrip
    · simp only [triangleOperator, triangleModelOperator, if_pos hp, hκ ha p hp]
      rfl
    · simp only [triangleOperator, triangleModelOperator, if_neg hp]
  -- one border for all near parameters
  have hT₀ := ht.self_of_nhds
  obtain ⟨b, hb⟩ := (triangleSpaces d).exists_framing (hT₀.realises hF (hq hNu.self_of_nhds))
    (hT₀.isFredholm hF (hq hNu.self_of_nhds))
  change b.IsFraming (triangleOperator (q t₀) fun _ => K t₀ 0) (triangleSections d)
    (triangleTargets d) (triangleForms d) at hb
  rw [hop hNu.self_of_nhds] at hb
  obtain ⟨ρ, hρ, hnear⟩ := hst.exists_sign_eq_triangle hs hsgn (hge t₀).1 (hge t₀).2.1 (hge t₀).2.2
    (hS _).1 hb
  have hall : ∀ᶠ a in 𝓝 t₀, IsTamedTriangleFamily Tα Tβ Tγ (fun _ => K a 0) ∧
      (∀ p ∈ triangleStrip, IsUnit (N a p)) ∧ IsTriangleFraming b (S (e a)) ∧
        sgn (e a).1 (e a).2.1 (e a).2.2 (S (e a)) b =
          sgn (e t₀).1 (e t₀).2.1 (e t₀).2.2 (S (e t₀)) b := by
    have hD : ∀ᶠ a in 𝓝 t₀, D * dist (e a) (e t₀) < ρ :=
      (continuous_const.mul (he.dist continuous_const)).continuousAt.eventually_lt
        continuousAt_const (by simpa using hρ)
    filter_upwards [ht, hNu, he.continuousAt.eventually (Metric.closedBall_mem_nhds _ hρ), hD]
      with a h₁ h₂ h₃ h₄
    have h₃' : dist (e a) (e t₀) ≤ ρ := h₃
    simp only [Prod.dist_eq, max_le_iff] at h₃'
    exact ⟨h₁, h₂, hnear _ _ _ _ (hge a).1 (hge a).2.1 (hge a).2.2 h₃'.1 h₃'.2.1 h₃'.2.2 (hS _).1
      ((hSn _ _).mono h₄.le)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  have hb' {a : ℝ} (ha : a ∈ Metric.ball t₀ ε) : b.IsFraming (triangleOperator (q a) fun _ => K a 0)
      (triangleSections d) (triangleTargets d) (triangleForms d) := by
    rw [hop (hball a ha).2.1]
    exact (hball a ha).2.2.1
  refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun a ha =>
    ⟨q a, b, hq (hball a ha).2.1, hb' ha, ?_⟩⟩
  -- the path from the first parameter
  let α (τ : ℝ) : ℝ := t₀ + τ * (a - t₀)
  have hαc : Continuous α := by fun_prop
  have hα {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : α τ ∈ Metric.ball t₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq] at ha ⊢
    simp only [α, add_sub_cancel_left, abs_mul, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans_lt ha
  have hT : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedTriangleFamily Tα Tβ Tγ (fun _ => K (α τ) 0) ∧
      IsOverTriangle (q (α τ)) (fun _ => K (α τ) 0) ψ := fun τ hτ =>
    ⟨(hball _ (hα hτ)).1, hq (hball _ (hα hτ)).2.1⟩
  have hcoef (x₀ : X) : ContinuousOn (fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) =>
      coefficients (fun _ => K (α a.1) 0) x₀ (0, a.2.2))
        (Icc 0 1 ×ˢ (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) :=
    (hKc x₀).comp (f := fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) => (α a.1, ((0 : ℝ), a.2.2)))
      (by fun_prop) fun a ha => ⟨mem_univ _, h0, ha.2.2⟩
  have hfam : IsContinuousTriangleFamily (fun τ => q (α τ)) (fun τ _ => K (α τ) 0) x y v := by
    refine isContinuousTriangleFamily_withFrame hr (hrF.mono (le_max_left R (max R₁ R₂)))
      (hNc.comp (f := fun a : ℝ × (ℝ × ℝ) => (α a.1, a.2)) (by fun_prop)
        fun a ha => ⟨mem_univ _, ha.2⟩)
      (hSc.comp (f := fun a : ℝ × (ℝ × ℝ) => (e (α a.1), a.2))
        (((he.comp hαc).comp continuous_fst).prodMk continuous_snd).continuousOn
        fun a ha => ⟨mem_univ _, ha.2⟩) (fun τ s hs t ht => ?_)
      (fun τ => (hS (e (α τ))).2.mono ((le_max_right _ _).trans (le_max_right _ _)))
      fun τ hτ => hκ (hball _ (hα hτ)).2.1
    have hM₁ : R₁ ≤ max R (max R₁ R₂) := (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨e1, e2, e3⟩ := hNR (α τ) s hs t (ht.trans (neg_le_neg hM₁))
    obtain ⟨f1, f2, f3⟩ := hNR (α τ) s hs _ (neg_le_neg hM₁)
    rw [neg_neg] at f2
    exact ⟨e1.trans f1.symm, e2.trans f2.symm, e3.trans f3.symm⟩
  have hσ : TransportSign (fun τ => triangleOperator (q (α τ)) fun _ => K (α τ) 0)
      (triangleSections d) (triangleTargets d) (triangleForms d) b b 1 := by
    obtain ⟨L, hLc, hL⟩ := (isTriangleFredholmFamily_scaled (r := fun τ => q (α τ))
      (K := fun τ _ => K (α τ) 0) hT hcoef hfam hF).comp (γ := fun τ => (τ, (1 : ℝ)))
        (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, h1⟩
    exact transportSign_congr (fun τ hτ u _ => by
        rw [← (hT τ hτ).1.triangleOperator_scaled_one (hT τ hτ).2]) <|
      transportSign_of_framing (triangleSpaces d) (fun τ hτ => (hL τ hτ).1)
        (fun τ hτ => (hL τ hτ).2) hLc fun τ hτ => by
          have h := hb' (hα hτ)
          rwa [← (hT τ hτ).1.triangleOperator_scaled_one (hT τ hτ).2] at h
  have hX := SignedNecks.triangleOrientationSign_deform hF hsgn.isModelSign
    (r := fun τ => q (α τ)) (K := fun τ _ => K (α τ) 0) hT hcoef hfam (hb' (hα h0)) (hb' (hα h1)) hσ
  have e₀ : triangleOrientationSign sgn F x y v (fun _ => K (α 0) 0) (q (α 0)) b =
      sgn (e t₀).1 (e t₀).2.1 (e t₀).2.2 (S (e t₀)) b := by
    have hb₀ := hb' (hα h0)
    rw [show α 0 = t₀ by simp [α]] at hb₀ ⊢
    rw [(hrF.withFrame_of_one hN₀).triangleOrientationSign_eq hF hsgn.isModelSign hT₀
      (fun _ _ _ _ => by rw [hK₀]; rfl) (hq hNu.self_of_nhds) hb₀]
    simp only [e, hM.ab.angle_eq x hxI, hM.bc.angle_eq y hyI, hM.ac.angle_eq v hvI]
    rfl
  simp only [show α 1 = a by simp [α], one_mul, e₀] at hX
  rw [(hNF a _).triangleOrientationSign_eq (hF' a) hsgn.isModelSign (ht' a) (fun _ _ _ _ => rfl)
    (hY (hball a ha).2.1)
    (by rw [SignedNaturality.triangleOperator_pushRep (hz a)]; exact hb' ha)]
  exact (hball a ha).2.2.2.trans hX.symm

end Complex

end RefinedNotions
