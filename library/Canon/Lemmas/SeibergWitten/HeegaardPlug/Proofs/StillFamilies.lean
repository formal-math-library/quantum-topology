/-
Variants of the field of a plug between its static fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnedFamily
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillNecks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StraightWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedNecks

/-!
# Variants between static fields

A static field leads the lines of the points of a generator to the handles. For all fine fields the
static fields have turned handles, and families of fields with turned handles are variants of the
plug, after we add differentials to their one-forms. So any two static fields are joined by variants
of the plug.

## Main results

In the namespace `SeibergWitten.HeegaardPlug.IsAligning`:

* `holds_exists_functions`: fields with turned handles are variants.
* `holds_exists_isVariantFamily`: **static fields are joined by variants.**
-/

open Filter HeegaardFloer Manifold Set SymmetricProductSpace
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w δ₀ : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- Static fields have bent necks. -/
theorem IsAligning.holds_hasBentNecks (hA : IsAligning F w A P ν ε δ δ₀)
    (hD : IsPlugDiagram a b c T) (hw : 0 < w) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {x' : Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ points x) :
    HoldsForFineFields F w A P ν ε δ fun η N => ∀ G, N.IsStill η x' G → N.HasBentNecks G := by
  obtain ⟨d₀, hd₀⟩ := exists_isStill (o := o) (ι := ι) (c := c) (T := T) (L := L) hD hx hw hA.pos
    (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) hx' one_pos one_pos
  refine .of_isFlat ⟨0, max d₀ 3, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩
  obtain ⟨K, hK⟩ := hd₀ d (le_of_max_le_left hd) H
  filter_upwards [hA.eventually_le] with n hδ
  refine .of_forall fun α H' hH' _ => ?_
  filter_upwards [eventually_ge_atTop (H.radius (d + 1) + 1),
    eventually_gt_atTop (H'.radius d + w * 1 / (π * H'.core ^ 2))] with B hB1 hB2
  obtain ⟨η₁, hη₁, h1⟩ := hK H' hH'.stretch_eq hH'.radius_eq (thin n) (F n) (A n) (ε n) (δ n) B
    ⟨hA.pos_right n, hδ⟩ hB1
  filter_upwards [Ioc_mem_nhdsGT hη₁, Ioc_mem_nhdsGT one_pos] with η hη hη1
  filter_upwards [h1 η hη, self_mem_nhdsWithin] with μ h1 hμ N _ G hG
  obtain ⟨ξ, V, hξ, hV, -⟩ := (h1 N).2 G hG
  exact hG.hasBentNecks hξ hV hμ hη1.2 (by linarith [le_of_max_le_right hd]) hw
    fun p hp hp' => (H'.norm_neckPoint_le hw.le hp' hp).trans_lt hB2

variable (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F) (hD : IsPlugDiagram a b c T)
  (ht : (F 0).HasTime)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
include hA hF hD ht hv hw

omit [CompactSpace S] [Nonempty S] in
/-- **Fields with turned handles** are variants of the plug, after we add differentials to their
one-forms. The field of the plug and all fields with bent necks have turned handles. -/
theorem IsAligning.holds_exists_functions {μ' : ℝ} (hμ' : 0 < μ') :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ N => ∃ (l C : ℝ) (u u' : M → ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u' ∧
      (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (t : V → ℝ) (K₀ : V → ExactField o),
        ContDiff ℝ ∞ t → (IsSmoothFunctionFamily fun p x k => (K₀ p).form x fun _ => N.frame k x) →
        (∀ p, t p ∈ Icc (0 : ℝ) 1 ∧ N.HasTurnedHandles l C (t p) (K₀ p)) →
        ∃ K, (F n).IsVariantFamily (A n) L μ' K ∧ ∀ p, (K p).frame = N.frame ∧
          (K p).form = (K₀ p).form + differential (𝓡 3) u + t p • differential (𝓡 3) u' ∧
            (K p).field = (K₀ p).field) ∧
      (∀ G : ExactField o, G.frame = N.frame → G.form = (F n).form → N.HasTurnedHandles l C 0 G) ∧
      ∀ G, N.HasBentNecks G → N.HasTurnedHandles l C 1 G := by
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun _ d H a₀ a₁ b₁ _ _ _ _ _ => ?_⟩
  filter_upwards [hF.exists_isVariantFamily hD ht hv hA.toIsShrinking] with n hn
  refine .of_forall fun α H' _ _ => ?_
  obtain ⟨l, hl⟩ := exists_gt (max H'.core (w / (π * H'.core ^ 2)))
  obtain ⟨hl, hl'⟩ := max_lt_iff.1 hl
  obtain ⟨C₁, hC₁⟩ := AlignedField.exists_hasTurnedHandles (o := o) (ι := ι) (a := a) (b := b)
    (c := c) (T := T) (L := L) H' hw hl hl'
  obtain ⟨C, hC⟩ := exists_gt (max C₁ 2)
  obtain ⟨hC, hC2⟩ := max_lt_iff.1 hC
  obtain ⟨B₀, hB₀⟩ := hn H' l C hl
  filter_upwards [eventually_ge_atTop B₀, eventually_gt_atTop C] with B hB hBC
  refine .of_forall fun η => ?_
  filter_upwards [hB₀ B hB μ' hμ', self_mem_nhdsWithin] with μ h hμ N hN
  obtain ⟨u, u', hu, hu', h⟩ := h P ν (ε n) (δ n) N hN
  refine ⟨l, C, u, u', hu, hu', h, fun G hG hG' => ?_, fun G hG => hC₁ C hC.le N G hμ hBC hG⟩
  have h3 {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ H'.shell l 0) : False :=
    (H'.core_pos.trans (H'.core_lt_norm_of_mem_shell hl hp)).not_ge hp.1
  have h4 : N.HasTurnedHandles l 0 0 G :=
    ⟨hG, fun x _ => by simp [hG'], fun _ _ hp => (h3 hp).elim, fun _ _ hp => (h3 hp).elim⟩
  exact h4.mono hl (hF.form_eq n).symm (F 0).scale_pos (F 0).isFlatZero hN (by linarith) hC2.le hBC

/-- **Static fields are joined by variants** of the field of the plug. Their one-forms are those of
the segment, up to one differential for all static fields. -/
theorem IsAligning.holds_exists_isVariantFamily {J : Type*} [Finite J]
    {x : J → SymmetricProductSpace S g} (hx : ∀ j, x j ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {x' : J → Fin g ⊕ Fin g → ℝ} (hx' : ∀ j i, P i (x' j i) ∈ points (x j)) {μ' : ℝ}
    (hμ' : 0 < μ') :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      ∀ (i j : J) (G G' : ExactField o), N.IsStill η (x' i) G → N.IsStill η (x' j) G' →
        ∃ K : ℝ → ExactField o, (F n).IsVariantFamily (A n) L μ' K ∧ ∀ p, (K p).frame = N.frame ∧
          (K p).form = AffineMap.lineMap G.form G'.form (Real.smoothTransition p) +
            differential (𝓡 3) f := by
  refine ((HoldsForFineFields.finite_forall fun j =>
    hA.holds_hasBentNecks hD hw (hx j) (hx' j)).and
      (hA.holds_exists_functions hF hD ht hv hw hμ')).mono ?_
  rintro n d H μ B η N - ⟨hN, l, C, u, u', hu, hu', h1, -, h2⟩
  refine ⟨u + u', hu.add hu', fun i j G G' hG hG' => ?_⟩
  have hconst {G : ExactField o} : IsSmoothFunctionFamily
      fun (_ : ℝ) x k => G.form x fun _ => N.frame k x :=
    contMDiff_pi_space.2 fun k =>
      (VortexSurface.contMDiff_apply_frame N.isFrame G.isSmoothForm k).comp contMDiff_snd
  obtain ⟨K₀, h3, h4, h5⟩ := AlignedField.HasTurnedHandles.exists_combination
    (fun _ : ℝ => h2 G (hN i G hG)) (fun _ => h2 G' (hN j G' hG')) hconst hconst
    Real.smoothTransition.contDiff
    fun p => ⟨Real.smoothTransition.nonneg p, Real.smoothTransition.le_one p⟩
  obtain ⟨K, hK, h6⟩ := h1 (fun _ : ℝ => 1) K₀ contDiff_const h4 fun p =>
    ⟨⟨zero_le_one, le_rfl⟩, by simpa using h3 p⟩
  have h7 : differential (𝓡 3) (u + u') = differential (𝓡 3) u + differential (𝓡 3) u' :=
    (congrArg (Manifold.extDeriv (𝓡 3)) (by ext; rfl)).trans
      (Manifold.extDeriv_add (isSmoothForm_functionForm hu) (isSmoothForm_functionForm hu'))
  refine ⟨K, hK, fun p => ⟨(h6 p).1, ?_⟩⟩
  rw [(h6 p).2.1, (h5 p).1, h7, one_smul, add_assoc, AffineMap.lineMap_apply_module]

end SeibergWitten.HeegaardPlug
