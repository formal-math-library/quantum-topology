import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.Framing.RelativeTurns

/-!
# Framed links differing in one component

A component may be moved through embedded circles off the others. The framed links are then
isotopic, up to its direction, when its framing runs equally often round framings with equal
framing numbers.

## Main results

* `Canon.exists_family_with_start`;
* `Canon.SpatialFramedLink.isIsotopicUnoriented_of_moved`.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A smooth family of embedded circles can be given any parameter of its first member. -/
theorem exists_family_with_start {a : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ContDiff ℝ ∞ (uncurry a)) (hp : ∀ u, Periodic (a u) 1)
    (hf : ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ t, deriv (a u) t ≠ 0) ∧ ∀ s t, a u s = a u t → ∃ k : ℤ, t = s + k)
    (hγ : ContDiff ℝ ∞ γ) (pγ : Periodic γ 1) (dγ : ∀ t, deriv γ t ≠ 0)
    (iγ : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) (hsub : range γ ⊆ range (a 0)) :
    ∃ a' : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ (uncurry a') ∧
      (∀ u, Periodic (a' u) 1) ∧ (∀ u, range (a' u) = range (a u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        (∀ t, deriv (a' u) t ≠ 0) ∧ ∀ s t, a' u s = a' u t → ∃ k : ℤ, t = s + k) ∧
      a' 0 = γ := by
  obtain ⟨hd0, hi0⟩ := hf 0 (left_mem_Icc.2 zero_le_one)
  have has : ∀ u, ContDiff ℝ ∞ (a u) := fun u =>
    ha.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨r, g, hg⟩ := exists_circleReparam hγ (has 0) pγ (hp 0) dγ hd0 iγ hi0 hsub
  set b : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t => a u (g.toFun t) with hb
  have hbs : ContDiff ℝ ∞ (uncurry b) :=
    ha.comp (contDiff_fst.prodMk (g.smooth.comp contDiff_snd))
  have hbp : ∀ u, Periodic (b u) 1 := fun u t => by simp only [hb, g.map_add_one, hp u (g.toFun t)]
  have hbf : ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ t, deriv (b u) t ≠ 0) ∧ ∀ s t, b u s = b u t → ∃ k : ℤ, t = s + k := fun u hu => by
    refine ⟨fun t => ?_, fun s t e => ?_⟩
    · rw [show deriv (b u) t = deriv g.toFun t • deriv (a u) (g.toFun t) from
        (((has u).differentiable (by simp) _).hasDerivAt.scomp t
          (g.differentiable t).hasDerivAt).deriv]
      exact smul_ne_zero (g.deriv_pos t).ne' ((hf u hu).1 _)
    · obtain ⟨k, hk⟩ := (hf u hu).2 _ _ e
      exact ⟨k, g.strictMono.injective (by rw [hk, g.map_add_int])⟩
  cases r
  · exact ⟨b, hbs, hbp, fun u => g.toOrderIso.surjective.range_comp (a u), hbf,
      funext fun t => by simpa [hb] using (hg t).symm⟩
  · refine ⟨fun u t => b u (-t), hbs.comp (contDiff_fst.prodMk contDiff_snd.neg), fun u t => ?_,
      fun u => ?_, fun u hu => ⟨fun t => ?_, fun s t e => ?_⟩, funext fun t => ?_⟩
    · simp only [neg_add, ← sub_eq_add_neg, (hbp u).sub_eq (-t)]
    · show range ((a u ∘ g.toFun) ∘ Neg.neg) = _
      rw [
        neg_surjective.range_comp, show range (a u ∘ g.toFun) = range (a u) from
          g.toOrderIso.surjective.range_comp (a u)]
    · rw [deriv_comp_neg, neg_ne_zero]
      exact (hbf u hu).1 _
    · obtain ⟨k, hk⟩ := (hbf u hu).2 _ _ e
      exact ⟨-k, by push_cast; linarith⟩
    · simpa [hb] using (hg (-t)).symm

/-- Two smooth families of embedded circles, the second starting where the first ends, make one. -/
theorem exists_family_concat {a b₀ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {K : Set (EuclideanSpace ℝ (Fin 3))} (ha : ContDiff ℝ ∞ (uncurry a))
    (hp : ∀ u, Periodic (a u) 1)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, (∀ t, deriv (a u) t ≠ 0) ∧
      (∀ s t, a u s = a u t → ∃ k : ℤ, t = s + k) ∧ Disjoint (range (a u)) K)
    (hb₀ : ContDiff ℝ ∞ (uncurry b₀)) (hbp₀ : ∀ u, Periodic (b₀ u) 1)
    (hfam₀ : ∀ u ∈ Icc (0 : ℝ) 1, (∀ t, deriv (b₀ u) t ≠ 0) ∧
      (∀ s t, b₀ u s = b₀ u t → ∃ k : ℤ, t = s + k) ∧ Disjoint (range (b₀ u)) K)
    (hjoint : range (a 1) = range (b₀ 0)) :
    ∃ C : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ (uncurry C) ∧
      (∀ u, Periodic (C u) 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (∀ t, deriv (C u) t ≠ 0) ∧
        (∀ s t, C u s = C u t → ∃ k : ℤ, t = s + k) ∧ Disjoint (range (C u)) K) ∧
      range (C 0) = range (a 0) ∧ range (C 1) = range (b₀ 1) := by
  have e1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨b, hb, hbp, hbr, hbf, hb0⟩ := exists_family_with_start hb₀ hbp₀
    (fun u hu => ⟨(hfam₀ u hu).1, (hfam₀ u hu).2.1⟩) (ha.comp (contDiff_const.prodMk contDiff_id))
    (hp 1) (hfam 1 e1).1 (hfam 1 e1).2.1 hjoint.le
  -- both families stand still near the joint
  set θ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u) with hθ
  set η : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2) with hη
  have hb0' : ∀ t, b 0 t = a 1 t := congrFun hb0
  let C : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t => a (θ u) t + b (η u) t - a 1 t
  refine ⟨C, ?_, fun u t => ?_, fun u hu => ?_, ?_, ?_⟩
  · exact ((ha.comp (((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_fst))).prodMk contDiff_snd)).add (hb.comp
        (((Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_fst).sub contDiff_const))).prodMk contDiff_snd))).sub
      (ha.comp (contDiff_const.prodMk contDiff_snd))
  · simp only [C, hp _ t, hbp _ t]
  · rcases le_or_gt u (2 / 3) with hu' | hu'
    · have e : C u = a (θ u) := funext fun t => by
        simp only [C]
        rw [show η u = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), hb0',
          add_sub_cancel_right]
      rw [e]
      exact hfam _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · have e : C u = b (η u) := funext fun t => by
        simp only [C]
        rw [show θ u = 1 from Real.smoothTransition.one_of_one_le (by linarith), add_sub_cancel_left]
      rw [e]
      have hm : η u ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      exact ⟨(hbf _ hm).1, (hbf _ hm).2, hbr (η u) ▸ (hfam₀ _ hm).2.2⟩
  · exact congrArg range (funext fun t => by
      simp only [C]
      rw [show η 0 = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num),
        show θ 0 = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num), hb0',
        add_sub_cancel_right])
  · rw [← hbr 1]
    exact congrArg range (funext fun t => by
      simp only [C]
      rw [show η 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num),
        show θ 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num), add_sub_cancel_left])

namespace SpatialFramedLink

/-- Framed links with all components but one alike are isotopic up to the direction of that one,
when it moves from one to the other off the rest and its two framings turn equally often round
framings with one framing number. -/
theorem isIsotopicUnoriented_of_moved {P Q : SpatialFramedLink}
    (e : Fin P.numComponents ≃ Fin Q.numComponents) (i₀ : Fin P.numComponents)
    (hsame : ∀ i, i ≠ i₀ → Q.curve (e i) = P.curve i ∧ Q.framing (e i) = P.framing i)
    {A : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hA : ContDiff ℝ ∞ (uncurry A))
    (hAp : ∀ u, Periodic (A u) 1)
    (hAf : ∀ u ∈ Icc (0 : ℝ) 1, (∀ t, deriv (A u) t ≠ 0) ∧
      (∀ s t, A u s = A u t → ∃ k : ℤ, t = s + k) ∧
      ∀ i, i ≠ i₀ → ∀ s t, A u s ≠ P.curve i t)
    (hA0 : A 0 = P.curve i₀) (hA1 : range (A 1) ⊆ range (Q.curve (e i₀)))
    {v w : ℝ → EuclideanSpace ℝ (Fin 3)} {n k : ℤ} (hv : IsFraming (P.curve i₀) v)
    (hw : IsFraming (Q.curve (e i₀)) w) (hvn : HasPushOffLinking (P.curve i₀) v n)
    (hwn : HasPushOffLinking (Q.curve (e i₀)) w n)
    (hvk : IsTurnedBy (P.curve i₀) v k (P.framing i₀))
    (hwk : IsTurnedBy (Q.curve (e i₀)) w k (Q.framing (e i₀))) :
    P.IsIsotopicUnoriented Q := by
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family
    (H := fun i u => if i = i₀ then A u else P.curve i) (a := 0) (b := 1)
    (fun i => by
      by_cases h : i = i₀
      · simp only [h, if_true]
        exact hA
      · simp only [h, if_false]
        exact (P.smooth i).comp contDiff_snd)
    fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      refine ⟨⟨P.numComponents, fun i => if i = i₀ then A u else P.curve i, fun i => ?_,
        fun i => ?_, fun i => ?_, fun i j s t h => ?_⟩, Equiv.refl _, fun _ => rfl⟩
      · split_ifs
        exacts [hA.comp (contDiff_const.prodMk contDiff_id), P.smooth i]
      · split_ifs
        exacts [hAp u, P.periodic i]
      · split_ifs
        exacts [(hAf u hu).1, P.deriv_ne_zero i]
      · by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;>
          simp only [hi, hj, if_true, if_false] at h
        · exact ⟨hi.trans hj.symm, (hAf u hu).2.1 s t h⟩
        · exact absurd h ((hAf u hu).2.2 j hj s t)
        · exact absurd h.symm ((hAf u hu).2.2 i hi t s)
        · exact P.eq_imp i j s t h
  obtain ⟨r, g, hg⟩ := exists_circleReparam (γ := A 1)
    (hA.comp (contDiff_const.prodMk contDiff_id)) (Q.smooth (e i₀)) (hAp 1) (Q.periodic _)
    (hAf 1 (right_mem_Icc.2 zero_le_one)).1 (Q.deriv_ne_zero _)
    (hAf 1 (right_mem_Icc.2 zero_le_one)).2.1 (fun s t h => (Q.eq_imp _ _ s t h).2) hA1
  let V := update P.framing i₀ v
  let W := update Q.framing (e i₀) w
  have hV : ∀ i, IsFraming (P.curve i) (V i) := fun i => by
    rcases eq_or_ne i i₀ with rfl | h
    · simpa [V] using hv
    · simpa [V, h] using P.isFraming i
  have hW : ∀ j, IsFraming (Q.curve j) (W j) := fun j => by
    rcases eq_or_ne j (e i₀) with rfl | h
    · simpa [W] using hw
    · simpa [W, h] using Q.isFraming j
  let P' : SpatialFramedLink := ⟨P.toLink, V, hV⟩
  let Q' : SpatialFramedLink := ⟨Q.toLink, W, hW⟩
  let r' : Fin P.numComponents → Bool := fun i => decide (i = i₀) && r
  let g' : Fin P.numComponents → CircleReparam := fun i => if i = i₀ then g else .id
  let k' : Fin P.numComponents → ℤ := fun i => if i = i₀ then k else 0
  have hcurve : ∀ (i : Fin P.numComponents) (t : ℝ),
      ψ.toFun 1 (if r' i then P.curve i (-t) else P.curve i t) =
        Q.curve (e i) ((g' i).toFun t) := by
    intro i t
    rcases eq_or_ne i i₀ with rfl | h
    · have := hψ i (if r then -t else t)
      simp only [if_true, hA0] at this
      simp only [r', g', decide_true, Bool.true_and, if_true, ← apply_ite (P.curve i), this, hg]
    · simpa [r', g', h, (hsame i h).1, CircleReparam.id] using hψ i t
  have hnum : ∀ i : Fin P.numComponents, Q'.framingNumber (e i) = P'.framingNumber i := by
    intro i
    refine Q'.framingNumber_eq_of_hasPushOffLinking _ ?_
    show HasPushOffLinking (Q.curve (e i)) (W (e i)) (P'.framingNumber i)
    rcases eq_or_ne i i₀ with rfl | h
    · rw [P'.framingNumber_eq_of_hasPushOffLinking i
        (show HasPushOffLinking (P.curve i) (V i) n by simpa [V] using hvn)]
      simpa [W] using hwn
    · have := P'.hasPushOffLinking_framingNumber i
      simpa [P', V, W, h, (hsame i h).1, (hsame i h).2] using this
  have hturn : ∀ i : Fin P.numComponents,
      IsTurnedBy (P.curve i) (V i) (k' i) (P.framing i) ∧
        IsTurnedBy (Q.curve (e i)) (W (e i)) (k' i) (Q.framing (e i)) := by
    intro i
    rcases eq_or_ne i i₀ with rfl | h
    · simpa [V, W, k'] using And.intro hvk hwk
    · simpa [V, W, k', h] using
        And.intro ((P.isFraming i).isTurnedBy (P.smooth i) (P.periodic i) (P.deriv_ne_zero i))
          ((Q.isFraming (e i)).isTurnedBy (Q.smooth _) (Q.periodic _) (Q.deriv_ne_zero _))
  have hvia : (P'.reverseComponents r').IsIsotopicVia Q' e :=
    isIsotopicVia_of_framingNumber_eq (F := P'.reverseComponents r') (G := Q') e ψ g' hcurve
      fun i => (hnum i).trans (P'.framingNumber_reverseComponents r' i).symm
  refine ⟨r', e, hvia.turned k' (fun i => (P.reverseComponents r').isFraming i) Q.isFraming
    (fun i => ?_) fun i => (hturn i).2⟩
  show IsTurnedBy (fun t => if r' i then P.curve i (-t) else P.curve i t)
    (fun t => if r' i then V i (-t) else V i t) (k' i)
    (fun t => if r' i then P.framing i (-t) else P.framing i t)
  cases r' i
  · simpa using (hturn i).1
  · simpa using (hturn i).1.comp_neg

end SpatialFramedLink

end Canon

end
