/-
Representatives on the triangle with turned frames.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ReframeFamily
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.TriangleDeform

/-!
# Turned frames on the triangle

A field of invertible maps that is the identity on the edges and near the three ends turns the
frame of a representative on the triangle.  When the potential is changed away from the ends only,
the turned representative lies over the same class, and continuous families remain continuous.  So
the scalings of a tamed family to the family `i` can be read in frames that move with the scaling.

## Main definitions

* `RefinedNotions.SignedNecks.turnRep`: the turned representative.

## Main results

* `RefinedNotions.SignedNecks.triangleOrientationSign_eq_turned`: the orientation along the turned
  scalings.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FarFloer.Signs
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (convergesAtEnd_congr_tail)
open FarFloer.ContactIndependence (IsOverTriangle IsContinuousTriangleFamily HasUniformStructure
  triangleOperator triangleSections triangleTargets triangleForms triangleStrip cornerPoint
  cornerRep)

noncomputable section

namespace RefinedNotions.SignedNecks

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The representative `r` with its frame turned by `Q` and the potential `P`. -/
def turnRep (r : StripRep d X) (Q P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : StripRep d X :=
  (r.map, fun p => (r.frame p).comp (Q p), fun p => (Ring.inverse (Q p)).comp (r.coframe p), P)

/-- The field `Q` is the identity and the field `P` the potential of `r` at the point `p`. -/
def KeepsRep (r : StripRep d X) (Q P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    Prop :=
  Q p = 1 ∧ P p = r.potential p

/-- Beyond the time `T` at the three ends the fields `Q` and `P` keep the representative. -/
def KeepsEnds (r : StripRep d X) (Q P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) : Prop :=
  ∀ q ∈ strip, (T ≤ |q.2| → KeepsRep r Q P q) ∧ (q.2 ≤ -T → KeepsRep r Q P (cornerPoint q))

variable {r : StripRep d X} {Q P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p q : ℝ × ℝ} {T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {z : X} {σ : ℤˣ}

/-- The structures in the turned frame. -/
theorem frameStructure_turnRep :
    FarFloer.ContactIndependence.frameStructure (turnRep r Q P) K p =
      Ring.inverse (Q p) * FarFloer.ContactIndependence.frameStructure r K p * Q p :=
  rfl

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- Where the fields keep the representative so does the turned one. -/
theorem KeepsRep.turnRep_eq (h : KeepsRep r Q P p) :
    (turnRep r Q P).frame p = r.frame p ∧ (turnRep r Q P).coframe p = r.coframe p ∧
      (turnRep r Q P).potential p = r.potential p := by
  refine ⟨?_, ?_, h.2⟩
  · show (r.frame p).comp (Q p) = _
    rw [h.1]
    rfl
  · show (Ring.inverse (Q p)).comp (r.coframe p) = _
    rw [h.1, Ring.inverse_one]
    rfl

/-- A time of the end `σ` is a time in absolute value. -/
theorem le_abs_of_end (h : T ≤ ((σ : ℤ) : ℝ) * q.2) : T ≤ |q.2| := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h
  exacts [h.trans (le_abs_self _), h.trans (neg_le_abs _)]

/-- The outer ends of the turned representative. -/
theorem hasEnd_turnRep (hr : r.HasEnd z σ) (h : KeepsEnds r Q P T) :
    (turnRep r Q P).HasEnd z σ := by
  obtain ⟨l, l', hl, hls, hsrc, hm, hf, hp⟩ := hr
  refine ⟨l, l', hl, hls, hsrc, hm, convergesAtEnd_congr_tail hf (R₀ := T) fun q hq hT => ?_,
    convergesAtEnd_congr_tail hp (R₀ := T) fun q hq hT => ?_⟩
  · have e := ((h q hq).1 (le_abs_of_end hT.le)).turnRep_eq.1
    simp only [StripRep.frameInChart, e]
    rfl
  · exact ((h q hq).1 (le_abs_of_end hT.le)).2

/-- The middle end of the turned representative. -/
theorem hasEnd_cornerRep_turnRep (hr : (cornerRep r K).HasEnd z (-1)) (h : KeepsEnds r Q P T) :
    (cornerRep (turnRep r Q P) K).HasEnd z (-1) := by
  obtain ⟨l, l', hl, hls, hsrc, hm, hf, hp⟩ := hr
  have hT' : ∀ {q : ℝ × ℝ}, T < (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 → q.2 ≤ -T := fun h => by
    simp at h
    linarith
  refine ⟨l, l', hl, hls, hsrc, hm, convergesAtEnd_congr_tail hf (R₀ := T) fun q hq hT => ?_,
    convergesAtEnd_congr_tail hp (R₀ := T) fun q hq hT => ?_⟩
  · have e := ((h q hq).2 (hT' hT)).turnRep_eq.1
    show _ = (_ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r.frame (cornerPoint q))
    rw [← e]
    rfl
  · have e := ((h q hq).2 (hT' hT)).turnRep_eq
    simp only [cornerRep, FarFloer.ContactIndependence.frameStructure]
    show (FarFloer.ContactIndependence.scaleBy _ (((turnRep r Q P).coframe (cornerPoint q)).comp
      (ContinuousLinearMap.comp _ ((turnRep r Q P).frame (cornerPoint q))))).comp
        ((turnRep r Q P).potential (cornerPoint q)) = _
    rw [e.1, e.2.1, e.2.2]
    rfl

section Over

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- **The turned representative lies over the class.** -/
theorem isOverTriangle_turnRep (hr : IsOverTriangle r K ψ) (hu : ∀ p ∈ triangleStrip, IsUnit (Q p))
    (hQ : ContDiffOn ℝ ∞ Q triangleStrip) (hP : ContDiffOn ℝ ∞ P triangleStrip)
    (he : ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → Q p = 1) (h : KeepsEnds r Q P T) :
    IsOverTriangle (turnRep r Q P) K ψ := by
  obtain ⟨hu', hf, hs, -, hedge, hx, hv, hy⟩ := hr
  have hframe : ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 →
      (turnRep r Q P).frame p = r.frame p := fun p hp h => by
    show (r.frame p).comp (Q p) = _
    rw [he p hp h]
    rfl
  have h0 : ∀ t : ℝ, t ≠ 0 → ((0 : ℝ), t) ∈ triangleStrip := fun t ht =>
    ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩,
      fun h => ht (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
  have h1 : ∀ t : ℝ, ((1 : ℝ), t) ∈ triangleStrip := fun t =>
    ⟨⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, fun h =>
      one_ne_zero (congrArg Prod.fst (mem_singleton_iff.1 h))⟩
  refine ⟨hu', fun p hp => ⟨?_, ?_⟩, ?_, hP, fun t => ⟨?_, fun ht => ?_, fun ht => ?_⟩,
    hasEnd_turnRep hx h, hasEnd_turnRep hv h, hasEnd_cornerRep_turnRep hy h⟩
  · show ((r.frame p).comp (Q p)).comp ((Ring.inverse (Q p)).comp (r.coframe p)) = _
    ext w : 1
    have e : Q p (Ring.inverse (Q p) (r.coframe p w)) = r.coframe p w :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu p hp)) _
    show r.frame p (Q p (Ring.inverse (Q p) (r.coframe p w))) = w
    rw [e]
    exact DFunLike.congr_fun (hf p hp).1 w
  · show ((Ring.inverse (Q p)).comp (r.coframe p)).comp ((r.frame p).comp (Q p)) = _
    ext w : 1
    show Ring.inverse (Q p) (r.coframe p (r.frame p (Q p w))) = w
    rw [show r.coframe p (r.frame p (Q p w)) = Q p w from DFunLike.congr_fun (hf p hp).2 _]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu p hp)) w
  · refine hs.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, Q a.1 a.2))
      (contMDiffOn_iff_contDiffOn.2 (contDiff_fst.contDiffOn.prodMk ?_))
      fun a ha => ⟨ha.1, mem_univ _⟩
    exact (hQ.comp contDiff_fst.contDiffOn fun a ha => ha.1).clm_apply contDiff_snd.contDiffOn
  · rw [hframe _ (h1 t) (Or.inr rfl)]
    exact (hedge t).1
  · rw [hframe _ (h0 t ht.ne) (Or.inl rfl)]
    exact (hedge t).2.1 ht
  · rw [hframe _ (h0 t ht.ne') (Or.inl rfl)]
    exact (hedge t).2.2 ht

/-- **Continuous families remain continuous.** -/
theorem isContinuousTriangleFamily_turnRep {r : ℝ → StripRep d X}
    {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {Q P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hc : IsContinuousTriangleFamily r K x y v)
    (hQ : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Q a.1 a.2) (Icc 0 1 ×ˢ triangleStrip))
    (hP : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => P a.1 a.2) (Icc 0 1 ×ˢ triangleStrip))
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, KeepsEnds (r τ) (Q τ) (P τ) T) :
    IsContinuousTriangleFamily (fun τ => turnRep (r τ) (Q τ) (P τ)) K x y v := by
  obtain ⟨hf, -, hx, hv, hy, hs₁, hs₂, hs₃⟩ := hc
  have hout : ∀ {z : X} {σ : ℤˣ}, StripRep.HasUniformEnd r z σ →
      StripRep.HasUniformEnd (fun τ => turnRep (r τ) (Q τ) (P τ)) z σ := fun {z σ} h' ε hε => by
    obtain ⟨R, hR⟩ := h' ε hε
    refine ⟨max R T, fun τ hτ s hs t t' ht ht' => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ :=
      hR τ hτ s hs t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')
    have e : ∀ {u : ℝ}, max R T ≤ ((σ : ℤ) : ℝ) * u → KeepsRep (r τ) (Q τ) (P τ) (s, u) :=
      fun hu => (h τ hτ (s, _) ⟨hs, mem_univ _⟩).1
        (le_abs_of_end (σ := σ) (q := (s, _)) ((le_max_right _ _).trans hu))
    refine ⟨h₁, h₂, ?_, by rw [(e ht).turnRep_eq.2.2, (e ht').turnRep_eq.2.2]; exact h₄⟩
    simp only [StripRep.frameInChart, (e ht).turnRep_eq.1, (e ht').turnRep_eq.1]
    exact h₃
  have hstr : ∀ {e : ℝ × ℝ → ℝ × ℝ} {σ : ℤˣ}, (∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      T ≤ ((σ : ℤ) : ℝ) * t → KeepsRep (r τ) (Q τ) (P τ) (e (s, t))) →
      HasUniformStructure r K e σ →
      HasUniformStructure (fun τ => turnRep (r τ) (Q τ) (P τ)) K e σ := fun {e σ} hk h' ε hε => by
    obtain ⟨R, hR⟩ := h' ε hε
    refine ⟨max R T, fun τ hτ s hs t t' ht ht' => ?_⟩
    have h₁ := hR τ hτ s hs t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')
    rw [frameStructure_turnRep, frameStructure_turnRep,
      (hk τ hτ s hs t ((le_max_right _ _).trans ht)).1,
      (hk τ hτ s hs t' ((le_max_right _ _).trans ht')).1, Ring.inverse_one, one_mul, mul_one,
      one_mul, mul_one]
    exact h₁
  have hcor : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, T ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t →
      KeepsRep (r τ) (Q τ) (P τ) (cornerPoint (s, t)) := fun τ hτ s hs t ht =>
    (h τ hτ (s, t) ⟨hs, mem_univ _⟩).2 (by simp at ht; show t ≤ -T; linarith)
  have hid : ∀ {σ : ℤˣ}, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      T ≤ ((σ : ℤ) : ℝ) * t → KeepsRep (r τ) (Q τ) (P τ) (id (s, t)) := fun {σ} τ hτ s hs t ht =>
    (h τ hτ (s, t) ⟨hs, mem_univ _⟩).1 (le_abs_of_end (σ := σ) (q := (s, t)) ht)
  refine ⟨?_, hP, hout hx, hout hv, fun ε hε => ?_, hstr hid hs₁, hstr hid hs₂, hstr hcor hs₃⟩
  · refine hf.comp (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.1, a.2.1, Q a.1 a.2.1 a.2.2))
      (continuous_fst.continuousOn.prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk
        ?_)) fun a ha => ⟨ha.1, ha.2.1, mem_univ _⟩
    exact (hQ.comp (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.1, a.2.1)) (by fun_prop)
      fun a ha => ⟨ha.1, ha.2.1⟩).clm_apply (continuous_snd.comp continuous_snd).continuousOn
  · obtain ⟨R, hR⟩ := hy ε hε
    refine ⟨max R T, fun τ hτ s hs t t' ht ht' => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ :=
      hR τ hτ s hs t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')
    have e : ∀ {u : ℝ}, max R T ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * u →
        (cornerRep (turnRep (r τ) (Q τ) (P τ)) (K τ)).frameInChart y (s, u) =
            (cornerRep (r τ) (K τ)).frameInChart y (s, u) ∧
          (cornerRep (turnRep (r τ) (Q τ) (P τ)) (K τ)).potential (s, u) =
            (cornerRep (r τ) (K τ)).potential (s, u) := fun {u} hu => by
      have e' := hcor τ hτ s hs u ((le_max_right _ _).trans hu)
      have e := e'.turnRep_eq
      refine ⟨?_, ?_⟩
      · show (_ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
          ((turnRep (r τ) (Q τ) (P τ)).frame (cornerPoint (s, u))) = _
        rw [e.1]
        rfl
      · show (FarFloer.ContactIndependence.scaleBy _ (FarFloer.ContactIndependence.frameStructure
          (turnRep (r τ) (Q τ) (P τ)) (K τ) (cornerPoint (s, u)))).comp
            ((turnRep (r τ) (Q τ) (P τ)).potential (cornerPoint (s, u))) = _
        rw [e.2.2, frameStructure_turnRep, e'.1, Ring.inverse_one, one_mul, mul_one]
        rfl
    refine ⟨h₁, h₂, ?_, ?_⟩
    · rw [(e ht).1, (e ht').1]
      exact h₃
    · rw [(e ht).2, (e ht').2]
      exact h₄

/-- The potential moved for a change between equal frames is the one moved with the scaling. -/
theorem movedTriangleRep_self (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ)
    (t : ℝ) (hp : p ∈ triangleStrip) :
    (movedTriangleRep r r K t).potential p = (scaledTriangleRep r K t).potential p := by
  have hone : ∀ q ∈ triangleStrip, FloerAnalysis.Orientation.frameChange r r 0 q = 1 :=
    fun q hq => by
      rw [frameChange_zero_eq]
      exact (hr.2.1 q hq).2
  have hd : fderivWithin ℝ (FloerAnalysis.Orientation.frameChange r r 0) strip p = 0 := by
    have he : FloerAnalysis.Orientation.frameChange r r 0 =ᶠ[nhdsWithin p strip]
        fun _ => (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (isOpen_compl_singleton.mem_nhds hp.2)] with q hq hq0
      exact hone q ⟨hq, hq0⟩
    rw [he.fderivWithin_eq (hone p hp), fderivWithin_const_apply]
  have e : (scaledTriangleRep r K 1).potential p = r.potential p :=
    scaledTriangleRep_potential_of_eq (hK.frameStructure_scaled_one r hp)
      (hK.frameStructure_mul_self hr hp)
  show r.potential p + FloerAnalysis.Orientation.frameChange r r 0 p *
    (movedTerm r r K t p - movedTerm r r K 1 p) = _
  rw [movedTerm, movedTerm, hone p hp, hd, e]
  simp

/-- The fields `Q τ` and `P τ` turn the representative `r` with the scaling of `K`: they are
continuous in all variables, `Q τ` is invertible, and the identity on the edges, near the ends and
at the parameter one, where `P τ` is the potential moved with the scaling. -/
structure IsTurning (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (Q P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  isUnit : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ triangleStrip, IsUnit (Q τ p)
  contDiffOn : ∀ τ ∈ Icc (0 : ℝ) 1,
    ContDiffOn ℝ ∞ (Q τ) triangleStrip ∧ ContDiffOn ℝ ∞ (P τ) triangleStrip
  continuousOn : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (Q a.1 a.2, P a.1 a.2))
    (Icc 0 1 ×ˢ triangleStrip)
  edge : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → Q τ p = 1
  ends : ∃ T : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, KeepsEnds (scaledTriangleRep r K τ) (Q τ) (P τ) T
  one : ∀ p ∈ triangleStrip, KeepsRep r (Q 1) (P 1) p

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTriple (d := d) Tα Tβ Tγ}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {b f : StripBorder d}
  {Q P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **The orientation along turned scalings.**  A border transported along the scalings of a tamed
family, read in turned frames, has the sign read in a gauge at the family `i`. -/
theorem triangleOrientationSign_eq_turned (hF : F.ExtendsLocally) (hsgn : IsTriangleModelSigns sgn)
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ) (hQ : IsTurning r K Q P)
    (hG : IsTriangleGauge F (turnRep r (Q 0) (P 0)) x y v k G)
    (hf : f.IsFraming (triangleOperator (turnRep r (Q 0) (P 0)) (scaledFamily 0 K))
      (triangleSections d) (triangleTargets d) (triangleForms d))
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    {σ : ℤ} (hσ : TransportSign
      (fun τ => triangleOperator (turnRep r (Q τ) (P τ)) (scaledFamily τ K)) (triangleSections d)
      (triangleTargets d) (triangleForms d) f b σ) :
    triangleOrientationSign sgn F x y v K r b =
      σ * triangleGaugeSign sgn F (turnRep r (Q 0) (P 0)) x y v k G f := by
  classical
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨T, hT⟩ := hQ.ends
  -- the fields, made exact at the parameter one
  let Q' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ => if τ = 1 then 1 else Q τ
  let P' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ => if τ = 1 then r.potential else P τ
  have hQ' : ∀ τ, ∀ p ∈ triangleStrip, Q' τ p = Q τ p ∧ P' τ p = P τ p := fun τ p hp => by
    simp only [Q', P']
    split
    · next h => subst h; exact ⟨(hQ.one p hp).1.symm, (hQ.one p hp).2.symm⟩
    · exact ⟨rfl, rfl⟩
  have h0 : Q' 0 = Q 0 ∧ P' 0 = P 0 := by simp [Q', P']
  have h1 : turnRep r (Q' 1) (P' 1) = r := by
    simp only [Q', P', if_true]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun p => ?_) rfl))
    show (Ring.inverse (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))).comp (r.coframe p) = r.coframe p
    rw [Ring.inverse_one]
    rfl
  have hm : ∀ p ∈ triangleStrip, r.map p = r.map p := fun _ _ => rfl
  have hid : ∀ {ξ : ℝ × ℝ → Fin d → ℂ}, (∀ p ∉ triangleStrip, ξ p = 0) → r.reframe r 0 ξ = ξ :=
    fun {ξ} hξ => funext fun p => by
      rw [reframe_zero_eq, frameChange_zero_eq]
      by_cases hp : p ∈ triangleStrip
      · exact DFunLike.congr_fun (hr.2.1 p hp).2 (ξ p)
      · simp [hξ p hp]
  have hop : ∀ ξ ∈ triangleSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      triangleOperator r K (r.reframe r 0 ξ) p = r.reframe r 0 (triangleOperator r K ξ) p :=
    fun ξ hξ p _ => by
      rw [hid hξ.1.1, hid (ξ := triangleOperator r K ξ) fun p hp => if_neg hp]
  have hends : ∀ τ ∈ Icc (0 : ℝ) 1,
      KeepsEnds (movedTriangleRep r r K τ) (Q' τ) (P' τ) (max T 1) := fun τ hτ q hq => by
    have key : ∀ p ∈ triangleStrip, KeepsRep (scaledTriangleRep r K τ) (Q τ) (P τ) p →
        KeepsRep (movedTriangleRep r r K τ) (Q' τ) (P' τ) p := fun p hp h =>
      ⟨(hQ' τ p hp).1.trans h.1,
        ((hQ' τ p hp).2.trans h.2).trans (movedTriangleRep_self hK hr τ hp).symm⟩
    refine ⟨fun h => key q ⟨hq, fun h' => ?_⟩ ((hT τ hτ q hq).1 ((le_max_left _ _).trans h)),
      fun h => key _ (cornerPoint_mem hq ?_).1 ((hT τ hτ q hq).2 (h.trans ?_))⟩
    · rw [mem_singleton_iff.1 h'] at h
      simp at h
      linarith [h.2]
    · linarith [le_max_right T 1]
    · linarith [le_max_left T 1]
  have hc : IsContinuousTriangleFamily (fun τ => turnRep r (Q' τ) (P' τ)) (scalingPath K) x y v :=
    isContinuousTriangleFamily_turnRep (r := movedTriangleRep r r K)
      (isContinuousTriangleFamily_movedTriangleRep hK hr hr hm hop)
      ((continuous_fst.comp_continuousOn hQ.continuousOn).congr fun a ha => (hQ' a.1 a.2 ha.2).1)
      ((continuous_snd.comp_continuousOn hQ.continuousOn).congr fun a ha => (hQ' a.1 a.2 ha.2).2)
      hends
  have hov : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedTriangleFamily Tα Tβ Tγ (scalingPath K τ) ∧
      IsOverTriangle (turnRep r (Q' τ) (P' τ)) (scalingPath K τ) ψ := fun τ hτ =>
    ⟨hK.scalingPath hτ, isOverTriangle_turnRep (r := movedTriangleRep r r K τ)
      (isOverTriangle_movedTriangleRep_path hK hr hr hm hop hτ)
      (fun p hp => (hQ' τ p hp).1 ▸ hQ.isUnit τ hτ p hp)
      ((hQ.contDiffOn τ hτ).1.congr fun p hp => (hQ' τ p hp).1)
      ((hQ.contDiffOn τ hτ).2.congr fun p hp => (hQ' τ p hp).2)
      (fun p hp h => (hQ' τ p hp).1.trans (hQ.edge τ hτ p hp h)) (hends τ hτ)⟩
  have hops : ∀ τ, triangleOperator (turnRep r (Q' τ) (P' τ)) (scalingPath K τ) =
      triangleOperator (turnRep r (Q τ) (P τ)) (scaledFamily τ K) := fun τ => by
    funext ξ p
    by_cases hp : p ∈ triangleStrip
    · simp only [triangleOperator, if_pos hp, frameStructure_turnRep, (hQ' τ p hp).1,
        hK.frameStructure_scalingPath r hp τ]
      rw [show (turnRep r (Q' τ) (P' τ)).potential p = P τ p from (hQ' τ p hp).2]
      rfl
    · simp only [triangleOperator, if_neg hp]
  have hz : scalingPath K 0 = scaledFamily 0 K := scalingPath_zero K
  have e₀ := triangleOrientationSign_complex hF hsgn (hK.scaled m0)
    (isComplexFamily_scaledFamily_zero K) (r := turnRep r (Q 0) (P 0))
    (by have := (hov 0 m0).2; rwa [hz, h0.1, h0.2] at this) hG hf
  have key := triangleOrientationSign_deform hF hsgn hov hK.continuousOn_coefficients_scalingPath hc
    (b := f) (b' := b) (by rw [hops]; exact hf) (by rw [h1, scalingPath_one]; exact hb) (σ := σ)
    (by simp only [hops]; exact hσ)
  rw [h1, scalingPath_one, hz, h0.1, h0.2, e₀] at key
  exact key

end Over

end RefinedNotions.SignedNecks

end
