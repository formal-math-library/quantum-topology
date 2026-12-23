/-
Framed knots up to isotopy against isotopy classes of framed links.
-/
import Canon.Lemmas.SharedLemmasB.FramedLinkClasses
import Canon.Lemmas.Topology.SelfLinkingOrder.Unique

/-!
# Framed knots and classes of framed links

The types of framed knots of `FramedKnotType`, isotopy classes of parametrised curves with a normal
vector field, are the isotopy classes of the framed links of `ℝ³` with one component, and their
annuli are the isotopy classes of `Skein.LinkClass` with one annulus, in which the direction of the
knot is forgotten.

## Main definitions

* `SharedLemmasB.FramedLinks.ofKnot`: a framed knot as a framed link.
* `SharedLemmasB.FramedLinks.reverseKnot`: a framed knot run backwards.

## Main results

* `SharedLemmasB.FramedLinks.isotopicB_ofKnot_iff`, `exists_isotopicB_ofKnot`: framed knots up to
  isotopy are framed links with one component up to isotopy.
* `SharedLemmasB.FramedLinks.skeinClass_ofKnot_eq_iff`, `exists_skeinClass_ofKnot_eq`: framed knots
  up to isotopy and reversal are classes of one annulus.
-/

open Set Function Skein
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace SharedLemmasB.FramedLinks

/-- A framed knot as a framed link with one component. -/
def ofKnot (K : FramedKnot) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.FramedLink.ofContDiff (fun _ t => K.toFun (Circle.exp t)) (fun _ t => K.frame (Circle.exp t))
    (fun _ => K.contDiff') (fun _ t => by simp only [Circle.periodic_exp t])
    (fun _ t => K.deriv_ne_zero' t)
    (fun i j s t h => ⟨Subsingleton.elim i j, by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (K.injective' h)
      exact ⟨k, by linarith⟩⟩)
    (fun _ => K.frame_contDiff) (fun _ t => by simp only [Circle.periodic_exp t])
    (fun _ t c h => by
      have h₁ := K.frame_normal t
      rw [h, inner_smul_left] at h₁
      rcases mul_eq_zero.1 h₁ with h₂ | h₂
      · refine K.frame_ne_zero (Circle.exp t) (h.trans ?_)
        rw [show c = 0 from h₂, zero_smul]
      · exact K.deriv_ne_zero' t (inner_self_eq_zero.1 h₂))

/-- An isotopy of framed knots is an isotopy of framed links. -/
theorem isotopicB_ofKnot {K K' : FramedKnot} (h : K.Isotopic K') :
    (ofKnot K).IsotopicB (ofKnot K') := by
  obtain ⟨I, F, ⟨hI, hF⟩, ⟨-, hν⟩, a, ha, b, hb, rfl, rfl⟩ := h
  let φ : ℝ → ℝ := fun u => a + (b - a) * Real.sin (Real.pi / 2 * u) ^ 2
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  have hφI : ∀ u, φ u ∈ I := fun u => hI.uIcc_subset ha hb (by
    have h₁ := Real.sin_sq_le_one (Real.pi / 2 * u)
    have h₂ := sq_nonneg (Real.sin (Real.pi / 2 * u))
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab]
      constructor <;> simp only [φ] <;> nlinarith
    · rw [uIcc_of_ge hab]
      constructor <;> simp only [φ] <;> nlinarith)
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => (φ p.1, p.2) := (hφ.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨fun u => ofKnot (F (φ u)), fun _ => hF.comp_contDiff hp fun p => ⟨hφI p.1, mem_univ _⟩,
    fun _ => hν.comp_contDiff hp fun p => ⟨hφI p.1, mem_univ _⟩, ?_, ?_⟩
  · simp [φ]
  · simp [φ]

/-- Framed knots are isotopic as framed links exactly when they have one type. -/
theorem isotopicB_ofKnot_iff {K K' : FramedKnot} : (ofKnot K).IsotopicB (ofKnot K') ↔
    (Quot.mk FramedKnot.Isotopic K : FramedKnotType) = Quot.mk FramedKnot.Isotopic K' := by
  constructor
  · rintro ⟨G, hG, hν, h₀, h₁⟩
    have hc : ∀ (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)), (∀ u, Periodic (γ u) (2 * Real.pi)) →
        ∀ u t, γ u (Complex.arg (Circle.exp t)) = γ u t := fun γ hγ u t => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
      rw [hm, (hγ u).int_mul m]
    have h₂ : ∀ K : FramedKnot, (fun z : Circle => (ofKnot K).toFun 0 (Complex.arg z)) = K.toFun :=
      fun K => funext fun z => congrArg K.toFun (Circle.exp_arg z)
    have h₃ : ∀ K : FramedKnot,
        (fun z : Circle => (ofKnot K).framing 0 (Complex.arg z)) = K.frame :=
      fun K => funext fun z => congrArg K.frame (Circle.exp_arg z)
    have hcG := hc (fun u => (G u).toFun 0) fun u => (G u).toLink.periodic 0
    have hcν := hc (fun u => (G u).framing 0) fun u => (G u).periodic_framing 0
    refine Quot.sound (SelfLinkingOrder.isotopic_of_segment (I := Icc (0 : ℝ) 1)
      (c := fun u z => (G u).toFun 0 (Complex.arg z))
      (φ := fun u z => (G u).framing 0 (Complex.arg z)) ordConnected_Icc ?_ ?_ (fun u _ z w h => ?_)
      (fun u _ t => ?_) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ?_ ?_ ?_ ?_)
    · simpa only [hcG] using hG 0
    · simpa only [hcν] using hν 0
    · obtain ⟨-, k, hk⟩ := (G u).toLink.injective h
      rw [← Circle.exp_arg z, ← Circle.exp_arg w]
      exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    · simp only [hcG, hcν]
      exact (G u).linearIndependent_deriv_framing 0 t
    · rw [h₀, h₂]
    · rw [h₁, h₂]
    · rw [h₀, h₂, h₃, SelfLinkingOrder.normalPart_eq_self K.frame_normal]
    · rw [h₁, h₂, h₃, SelfLinkingOrder.normalPart_eq_self K'.frame_normal]
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel _ _ h => exact isotopicB_ofKnot h
    | refl _ => exact Knot.FramedLink.IsotopicB.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every framed link with one component is isotopic to a framed knot. -/
theorem exists_isotopicB_ofKnot (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K : FramedKnot, L.IsotopicB (ofKnot K) := by
  have hc : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)), Periodic γ (2 * Real.pi) →
      ∀ t, γ (Complex.arg (Circle.exp t)) = γ t := fun γ hγ t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    rw [hm, hγ.int_mul m]
  have hcL := hc _ (L.toLink.periodic 0)
  have hcν := hc _ (L.periodic_framing 0)
  obtain ⟨K, hK, hν⟩ := SelfLinkingOrder.exists_framedKnot
    (c := fun z => L.toFun 0 (Complex.arg z)) (φ := fun z => L.framing 0 (Complex.arg z))
    (fun z w h => by
      obtain ⟨-, k, hk⟩ := L.toLink.injective h
      rw [← Circle.exp_arg z, ← Circle.exp_arg w]
      exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩)
    (by simpa only [hcL] using L.toLink.contDiff 0) (by simpa only [hcν] using L.contDiff_framing 0)
    fun t => by
      simp only [hcL, hcν]
      exact L.linearIndependent_deriv_framing 0 t
  refine ⟨K, L.isotopic_add_tangent (ofKnot K) (fun i t => ?_) (fun i t => ?_) fun i t => ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    exact ((congrFun hK (Circle.exp t)).trans (hcL t)).symm
  · exact -(inner ℝ (L.framing 0 t) (deriv (L.toFun 0) t) /
      inner ℝ (deriv (L.toFun 0) t) (deriv (L.toFun 0) t))
  · obtain rfl := Subsingleton.elim i 0
    refine (congrFun hν (Circle.exp t)).trans ?_
    rw [SelfLinkingOrder.normalPart_exp]
    simp only [hcL, hcν, neg_smul, sub_eq_add_neg]

/-- A framed knot run backwards. -/
def reverseKnot (K : FramedKnot) : FramedKnot where
  toFun z := K.toFun z⁻¹
  injective' z w h := inv_injective (K.injective' h)
  contDiff' := by
    simp only [← Circle.exp_neg]
    exact K.contDiff'.comp contDiff_neg
  deriv_ne_zero' t := by
    simp only [← Circle.exp_neg]
    rw [deriv_comp_neg fun t => K.toFun (Circle.exp t)]
    exact neg_ne_zero.2 (K.deriv_ne_zero' (-t))
  frame z := K.frame z⁻¹
  frame_contDiff := by
    simp only [← Circle.exp_neg]
    exact K.frame_contDiff.comp contDiff_neg
  frame_normal t := by
    simp only [← Circle.exp_neg]
    rw [deriv_comp_neg fun t => K.toFun (Circle.exp t), inner_neg_right, K.frame_normal, neg_zero]
  frame_ne_zero z := K.frame_ne_zero z⁻¹

/-- **Framed knots with one annulus.** Two framed knots sweep out isotopic annuli exactly when one
of them has the type of the other or of the other run backwards. -/
theorem skeinClass_ofKnot_eq_iff {K K' : FramedKnot} :
    (ofKnot K).skeinClass = (ofKnot K').skeinClass ↔
      (Quot.mk FramedKnot.Isotopic K : FramedKnotType) = Quot.mk FramedKnot.Isotopic K' ∨
      (Quot.mk FramedKnot.Isotopic (reverseKnot K) : FramedKnotType) =
        Quot.mk FramedKnot.Isotopic K' := by
  rw [skeinClass_eq_iff, ← isotopicB_ofKnot_iff, ← isotopicB_ofKnot_iff]
  have h : ∀ (σ : Equiv.Perm (Fin 1)) (ε : Fin 1 → Bool), reorient ((ofKnot K).reindex σ) ε =
      bif ε 0 then ofKnot (reverseKnot K) else ofKnot K := fun σ ε => by
    refine Knot.FramedLink.ext' (fun i t => ?_) fun i t => ?_
    · obtain rfl := Subsingleton.elim i 0
      change K.toFun (Circle.exp (Knot.Link.flip (ε 0) t)) = _
      cases ε 0
      · rfl
      · exact congrArg K.toFun (Circle.exp_neg t)
    · obtain rfl := Subsingleton.elim i 0
      change K.frame (Circle.exp (Knot.Link.flip (ε 0) t)) = _
      cases ε 0
      · rfl
      · exact congrArg K.frame (Circle.exp_neg t)
  simp only [h]
  constructor
  · rintro ⟨-, ε, h⟩
    cases hε : ε 0 <;> rw [hε] at h
    exacts [Or.inl h, Or.inr h]
  · rintro (h | h)
    exacts [⟨1, fun _ => false, h⟩, ⟨1, fun _ => true, h⟩]

/-- Every framed link with one annulus is swept out by a framed knot. -/
theorem exists_skeinClass_ofKnot_eq {b : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    {A : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hA : (A : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b) :
    ∃ K : FramedKnot,
      (ofKnot K).skeinClass = Quotient.mk (Skein.FramedLink.isotopySetoid _ _) A := by
  obtain ⟨K, hK⟩ := exists_isotopicB_ofKnot (Knot.FramedLink.ofBands b hb)
  exact ⟨K, hK.skeinClass_eq.symm.trans (Knot.FramedLink.skeinClass_ofBands b hb hA)⟩

end SharedLemmasB.FramedLinks
