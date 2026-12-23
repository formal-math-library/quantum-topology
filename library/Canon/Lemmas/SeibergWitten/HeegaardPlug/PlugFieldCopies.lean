/-
The field of a plug in the handles of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BaseFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatHandle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExchange

/-!
# The field of a plug in handles

The handles of an aligned field lie in the flat balls about the zeros of the plug. There the field
of the plug is linear, so that it is the same in all handles on one side of the plug. It is enough
to know these balls for another field with the same one-form.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsFlat.inFrame_field_handle_eq`
-/

open Complex Manifold Matrix Metric
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {thin₀ : Set (S × ℝ)} {F₀ : PlugField o ι a b c thin₀ T L}

/-- In a handle the two-form of the field of the plug is that of a linear zero. -/
private theorem IsFlat.extDeriv_handle (hN : N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper))
    (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    extDeriv (𝓡 3) F₀.form (N.handle j p) ![mfderiv (𝓡 3) (𝓡 3) (N.handle j) p v,
      mfderiv (𝓡 3) (𝓡 3) (N.handle j) p w] =
        zeroSign j * μ ^ 2 / 2 * (![p 0, p 1, -2 * p 2] ⬝ᵥ (v.ofLp ⨯₃ w.ofLp)) := by
  have hF : F₀.IsFlatZero (zeroSign j) F₀.scale (Sum.elim F₀.lower F₀.upper j) := by
    cases j
    exacts [F₀.isFlatZero_lower _, F₀.isFlatZero_upper _]
  obtain ⟨l, E, hl, hμ, hE, h⟩ := hN.exists_linear j
  set f := Sum.elim F₀.lower F₀.upper j
  have h1 : E p ∈ f.source := by
    rw [hF.source_eq]
    have h2 := EuclideanSpace.real_norm_sq_eq p
    rw [Fin.sum_univ_three] at h2
    have h3 : ‖(E p).1‖ ^ 2 + (E p).2 ^ 2 = (l * ‖p‖) ^ 2 := by
      rw [(hE p).1, (hE p).2.1, mul_pow, mul_pow, h2]
      ring
    exact h3.trans_lt (pow_lt_one₀ (by positivity) (h p hp).1 two_ne_zero)
  have h2 (v : EuclideanSpace ℝ (Fin 3)) : mfderiv (𝓡 3) (𝓡 3) (N.handle j) p v =
      F₀.vector ![F₀.scale * (E v).1.re, F₀.scale * (E v).1.im, F₀.scale * (E v).2] (f (E p)) := by
    have h3 : N.handle j =ᶠ[nhds p] f ∘ E :=
      (isOpen_ball.eventually_mem hp).mono fun q hq => (h q hq).2
    have h4 := (hF.isSmoothChart.mdifferentiable.mdifferentiableAt h1).hasMFDerivAt.comp p
      E.toContinuousLinearMap.hasMFDerivAt
    exact (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v)
      (h3.mfderiv_eq.trans h4.mfderiv)).trans (hF.mfderiv_apply _ h1 (E v))
  have h3 (v w : EuclideanSpace ℝ (Fin 3)) :
      (E v).1.re * (E w).1.im - (E v).1.im * (E w).1.re = l ^ 2 * (v 0 * w 1 - v 1 * w 0) := by
    rw [← (hE v).2.2.2 w, mul_im, conj_re, conj_im]
    ring
  have h4 := F₀.extDeriv_apply (f (E p))
    ![F₀.scale * (E v).1.re, F₀.scale * (E v).1.im, F₀.scale * (E v).2]
    ![F₀.scale * (E w).1.re, F₀.scale * (E w).1.im, F₀.scale * (E w).2]
  rw [hF.field_apply _ h1] at h4
  refine (congr (congrArg (fun x => (extDeriv (𝓡 3) F₀.form x :
    (Fin 2 → EuclideanSpace ℝ (Fin 3)) → ℝ)) (h p hp).2)
      (congrArg₂ (fun v w => ![v, w]) (h2 v) (h2 w))).trans (h4.trans ?_)
  simp only [cross_apply, vec3_dotProduct, (hE _).2.1]
  simp
  linear_combination zeroSign j * F₀.scale ^ 2 * l / 2 * (w 2 * h3 p v + v 2 * h3 w p -
    2 * p 2 * h3 v w) + zeroSign j / 2 * (w 2 * (p 0 * v 1 - p 1 * v 0) +
      v 2 * (w 0 * p 1 - w 1 * p 0) - 2 * p 2 * (v 0 * w 1 - v 1 * w 0)) * hμ

/-- **The field of the plug is the same in two handles on one side**, in frames that agree there. -/
theorem IsFlat.inFrame_field_handle_eq (hN : N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper))
    (hF : F₀.form = F.form) {i j : Fin g ⊕ Fin g} (hij : i.isLeft = j.isLeft) {G G' : ExactField o}
    {r : ℝ} (h : IsFrameIdentification G.frame G'.frame (N.exchange i j r))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) (hr : p ∈ ball 0 r) :
    (F.inFrame G').field (N.handle j p) = (F.inFrame G).field (N.handle i p) := by
  have h0 : (zeroSign j : ℝ) = zeroSign i := by
    cases i <;> cases j <;> simp_all [zeroSign]
  have h1 : N.handle i p ∈ (N.exchange i j r).source := N.mem_source_exchange.2 ⟨p, hp, hr, rfl⟩
  have hi := (N.isScaled i).isSmoothChart.mdifferentiable
  have hpi : p ∈ (N.handle i).source := (N.isScaled i).source_eq ▸ hp
  have h2 (k : Fin 3) : ∃ y : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) (𝓡 3) (N.handle i) p y = G.frame k (N.handle i p) ∧
        mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y = G'.frame k (N.handle j p) := by
    obtain ⟨y, hy⟩ := hi.mfderiv_surjective hpi (G.frame k (N.handle i p))
    refine ⟨y, hy, ?_⟩
    have h3 := Filter.EventuallyEq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
      (show N.exchange i j r ∘ N.handle i =ᶠ[nhds p] N.handle j from
        (isOpen_ball.eventually_mem hp).mono fun q hq => N.exchange_handle r hq)
    rw [mfderiv_comp p ((h.contMDiffOn.contMDiffAt ((N.exchange i j r).open_source.mem_nhds
      h1)).mdifferentiableAt (by simp)) (hi.mdifferentiableAt hpi)] at h3
    have h4 := h.mfderiv_eq _ h1 k
    rw [N.exchange_handle r hp, ← hy] at h4
    exact (DFunLike.congr_fun h3 y).symm.trans h4
  choose y h3 h4 using h2
  funext k
  change extDeriv (𝓡 3) F.form _ ![G'.frame _ _, G'.frame _ _] =
    extDeriv (𝓡 3) F.form _ ![G.frame _ _, G.frame _ _]
  rw [← h3, ← h3, ← h4, ← h4, ← hF, hN.extDeriv_handle j hp, hN.extDeriv_handle i hp, h0]

end SeibergWitten.HeegaardPlug.AlignedField
