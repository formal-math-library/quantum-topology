/-
An open book with another page as the first.
-/
import Canon.Lemmas.Knot.TubeCone.Basic
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Rotate
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Monodromy

/-!
# Another page as the first

The angle of an open book can be counted from any page.  The page turn carries a tube about the
binding, an annulus of a page and the map that removes its twist to those for the new angle.

## Main results

* `RefinedNotions.OpenBookClass.exists_isUntwisted_turn`: an open book, an annulus and the map that
  removes its twist, turned by an angle.
* `RefinedNotions.OpenBookClass.isSupportingOpenBook_rotate`: the turned open book supports the same
  contact structures.
-/

open Set Function Filter Topology Manifold Manifold3 FurtherProofs.ContactClass
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {ρ : M → ℂ} {A : ℂ → M} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

section Turned

variable (h : IsTurnedBook o T ρ H) (a : ℝ)

include h

/-- The page turns keep the orientation. -/
theorem preserves_turn : o.Preserves o (H a) :=
  o.preserves_of_diffeomorph_family H h.contMDiff (Diffeomorph.ext h.turn_zero) a

/-- The new angle of a turned point is the angle of the point. -/
theorem angle_turn_turn {q : M} (hq : q ∉ L.carrier) :
    (Circle.exp (-a) : ℂ) * ρ (H a q) = ρ q := by
  rw [h.angle_turn a hq, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel,
    Circle.exp_zero, Circle.coe_one, one_mul]

/-- The page turns commute. -/
theorem turn_turn_comm (s t : ℝ) (q : M) : H s (H t q) = H t (H s q) := by
  rw [← h.map_add, add_comm, h.map_add]

/-- A turn is undone by the opposite turn. -/
theorem turn_turn_neg (q : M) : H a (H (-a) q) = q := by
  rw [← h.map_add, add_neg_cancel, h.turn_zero]

/-- A turn undoes the opposite turn. -/
theorem turn_neg_turn (q : M) : H (-a) (H a q) = q := by
  rw [← h.map_add, neg_add_cancel, h.turn_zero]

/-- The cut turns with the annulus. -/
theorem mem_cutRing_turn_iff {q : M} : q ∈ cutRing H (H a ∘ A) ↔ H (-a) q ∈ cutRing H A := by
  have h1 : cutRing H (H a ∘ A) = H a '' cutRing H A := by
    rw [cutRing, cutRing, image_image]
    exact image_congr fun z _ => turn_turn_comm h _ a _
  rw [h1]
  refine ⟨?_, fun hq => ⟨_, hq, turn_turn_neg h a q⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [turn_neg_turn h]

variable [T2Space M]

/-- **The turned open book.**  The tube about the binding is turned with the pages. -/
theorem exists_isTurnedBook_turn : ∃ T₁ : Knot.Tube L, (∀ i p, T₁ i p = H a (T i p)) ∧
    IsTurnedBook o T₁ (fun q => (Circle.exp (-a) : ℂ) * ρ q) H := by
  have hT₀ := h.preservesOrientation.mapDiffeo (preserves_turn h a)
  let T₁ : Knot.Tube L := (T.mapDiffeo (H a)).copy L fun i t =>
    (h.turn_of_mem a (mem_iUnion.2 ⟨i, t, rfl⟩)).symm
  refine ⟨T₁, fun i p => rfl, fun x hx => ?_, fun x hx => ?_, hT₀, fun i t w hw => ?_,
    h.contMDiff, h.map_add, ⟨h.isPageTurn.1, h.turn_zero, fun t x => h.turn_of_mem t,
    fun t x hx => ?_⟩, fun i p hp u => ?_⟩
  · exact (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ =>
      (Circle.exp (-a) : ℂ) * z).contMDiff.contMDiffAt.comp x (h.contMDiffAt_angle x hx)
  · rw [norm_mul, Circle.norm_coe, one_mul, h.norm_angle x hx]
  · exact (angle_turn_turn h a (FarFloer.Contact.notMem_iUnion_range_of_ne_zero T i t hw)).trans
      (h.angle_tube i t w hw)
  · exact (congrArg ((Circle.exp (-a) : ℂ) * ·) (h.angle_turn t hx)).trans (mul_left_comm _ _ _)
  · exact (turn_turn_comm h u a _).trans (congrArg (H a) (h.turn_tube i p hp u))

/-- **The turned annulus.** -/
theorem isTwistAnnulus_turn (hA : IsTwistAnnulus o L ρ A) :
    IsTwistAnnulus o L (fun q => (Circle.exp (-a) : ℂ) * ρ q) (H a ∘ A) :=
  hA.image h.contMDiffAt_angle (H a).bijective
    (fun q => ⟨fun hq => by
      by_contra hc
      exact h.turn_notMem a hc hq, fun hq => by rwa [h.turn_of_mem a hq]⟩)
    (fun q hq => by
      filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hq] with x hx
      exact angle_turn_turn h a hx)
    (fun q _ => (H a).isLocalDiffeomorph q) fun q _ => preserves_turn h a q

end Turned

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {L' : Knot.Link (𝓡 3) N n} {o' : Manifold.Orientation (𝓡 3) N}
  {T' : Knot.Tube L'} {ρ' : N → ℂ} {H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {ι : M → N}

/-- **The turned map that removes a twist.** -/
theorem isUntwisted_turn (h : IsTurnedBook o T ρ H) (h' : IsTurnedBook o' T' ρ' H')
    (hU : IsUntwisted o T ρ H o' T' ρ' H' A ι) (a : ℝ) {T₁ : Knot.Tube L} {T₁' : Knot.Tube L'}
    (hT : ∀ i p, T₁ i p = H a (T i p)) (hT' : ∀ i p, T₁' i p = H' a (T' i p)) :
    IsUntwisted o T₁ (fun q => (Circle.exp (-a) : ℂ) * ρ q) H o' T₁'
      (fun q => (Circle.exp (-a) : ℂ) * ρ' q) H' (H a ∘ A) (H' a ∘ ι ∘ H (-a)) := by
  have hloc : ∀ q ∉ cutRing H (H a ∘ A), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι (H (-a) q) :=
    fun q hq => hU.isLocalDiffeomorphAt _ fun hc => hq ((mem_cutRing_turn_iff h a).2 hc)
  refine ⟨(H' a).bijective.comp (hU.bijective.comp (H (-a)).bijective), fun q hq => ?_,
    fun q hq => ?_, fun i p => ?_, fun q => ?_, fun q t hq => ?_, fun z hz => ?_⟩
  · exact (((H (-a)).isLocalDiffeomorph q).comp _ _ (hloc q hq)).comp _ _
      ((H' a).isLocalDiffeomorph _)
  · exact (preserves_turn h' a _).comp ((hU.preservesAt _ fun hc =>
      hq ((mem_cutRing_turn_iff h a).2 hc)).comp (preserves_turn h (-a) q)
        ((hloc q hq).contMDiffAt.mdifferentiableAt (by simp))
        ((H (-a)).contMDiff.mdifferentiable (by simp) q))
      ((H' a).contMDiff.mdifferentiable (by simp) _)
      ((((H (-a)).isLocalDiffeomorph q).comp _ _
        (hloc q hq)).contMDiffAt.mdifferentiableAt (by simp))
  · change _ = H' a (ι (H (-a) (T₁ i p)))
    rw [hT, hT', turn_neg_turn h, hU.tube_apply]
  · change (Circle.exp (-a) : ℂ) * ρ' (H' a (ι (H (-a) q))) = Circle.exp (-a) * ρ q
    by_cases hq : q ∈ L.carrier
    · rw [h.turn_of_mem _ hq, h'.turn_of_mem a (hU.mem_carrier_iff.2 hq), hU.angle_apply]
    · have h1 := h.turn_notMem (-a) hq
      rw [angle_turn_turn h' a fun hc => h1 (hU.mem_carrier_iff.1 hc), hU.angle_apply,
        h.angle_turn (-a) hq]
  · change H' t (H' a (ι (H (-a) q))) = H' a (ι (H (-a) (H t q)))
    rw [turn_turn_comm h' t, turn_turn_comm h (-a), hU.turn_apply _ _ fun s hs hc => hq s hs ?_]
    rw [mem_cutRing_turn_iff h, turn_turn_comm h]
    exact hc
  · change H' π (H' a (ι (H (-a) (H (-π) (H a (A z)))))) =
      H' a (ι (H (-a) (H a (A (planeUntwist z)))))
    rw [turn_turn_comm h' π, turn_turn_comm h (-π), turn_neg_turn h, turn_neg_turn h,
      hU.turn_annulus z hz]

/-- **Another page as the first.**  An open book, an annulus of its page, and the map that removes
the twist of the annulus, turned by the angle `a`. -/
theorem exists_isUntwisted_turn [T2Space M] [T2Space N] (h : IsTurnedBook o T ρ H)
    (hA : IsTwistAnnulus o L ρ A) (h' : IsTurnedBook o' T' ρ' H')
    (hU : IsUntwisted o T ρ H o' T' ρ' H' A ι) (a : ℝ) :
    ∃ (T₁ : Knot.Tube L) (T₁' : Knot.Tube L'),
      (∀ i p, T₁ i p = H a (T i p)) ∧ (∀ i p, T₁' i p = H' a (T' i p)) ∧
      IsTurnedBook o T₁ (fun q => (Circle.exp (-a) : ℂ) * ρ q) H ∧
      IsTwistAnnulus o L (fun q => (Circle.exp (-a) : ℂ) * ρ q) (H a ∘ A) ∧
      IsTurnedBook o' T₁' (fun q => (Circle.exp (-a) : ℂ) * ρ' q) H' ∧
      IsUntwisted o T₁ (fun q => (Circle.exp (-a) : ℂ) * ρ q) H o' T₁'
        (fun q => (Circle.exp (-a) : ℂ) * ρ' q) H' (H a ∘ A) (H' a ∘ ι ∘ H (-a)) := by
  obtain ⟨T₁, hT, h₁⟩ := exists_isTurnedBook_turn h a
  obtain ⟨T₁', hT', h₁'⟩ := exists_isTurnedBook_turn h' a
  exact ⟨T₁, T₁', hT, hT', h₁, isTwistAnnulus_turn h a hA, h₁', isUntwisted_turn h h' hU a hT hT'⟩

/-- **The turned open book supports the same contact structures.** -/
theorem isSupportingOpenBook_rotate {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsSupportingOpenBook o α L ρ) (u : Circle) :
    IsSupportingOpenBook o α L fun q => (u : ℂ) * ρ q := by
  obtain ⟨hn, hb, α', hα, h0, h1⟩ := h
  have := hα.1
  have := hα.2.1
  have hu : (u : ℂ) = Complex.exp (Complex.arg u * Complex.I) := by
    rw [← Circle.coe_exp, Circle.exp_arg]
  refine ⟨hn, ?_, α', hα, h0, fun x hx b hbo hb0 hb1 => ?_⟩
  · rw [hu]
    exact isOpenBook_rotate hb _
  · have hd : HasFDerivAt (fun z : ℂ => (u : ℂ) * z) (ContinuousLinearMap.mul ℝ ℂ u) (ρ x) :=
      (ContinuousLinearMap.mul ℝ ℂ u).hasFDerivAt
    have h2 : ∀ v, conj ((u : ℂ) * ρ x) *
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun q => (u : ℂ) * ρ q) x v) =
          conj (ρ x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x v) := fun v => by
      have h3 := mfderiv_comp_apply x hd.differentiableAt.mdifferentiableAt
        ((hb.1 x hx).1.mdifferentiableAt (by simp)) v
      rw [mfderiv_eq_fderiv, hd.fderiv] at h3
      refine (congrArg (conj ((u : ℂ) * ρ x) * ·) h3).trans ?_
      change conj ((u : ℂ) * ρ x) * ((u : ℂ) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x v)) = _
      rw [map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe,
        Complex.ofReal_one, one_mul]
    refine h1 x hx b hbo (fun k hk => ?_) ?_
    · rw [← h2]
      exact hb0 k hk
    · rw [← h2]
      exact hb1

end RefinedNotions.OpenBookClass
