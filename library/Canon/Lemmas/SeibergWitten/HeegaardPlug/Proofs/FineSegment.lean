/-
The way from the field of a plug to a static field, for fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SegmentVariant
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillNecks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedNecks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantEnergy
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# From the field of a plug to a static field, for fine fields

A static field leads the lines of the points of a generator to the handles. For all fine fields the
segment from the field of the plug to the static field consists of variants of the plug, after we
add the differentials of two functions to the one-forms. They do not depend on the static field.

## Main results

* `SeibergWitten.HeegaardPlug.IsAligning.holds_exists_isMildSegment`: the segment.
* `SeibergWitten.HeegaardPlug.IsAligning.holds_exists_function`: one function for all segments.
-/

open Filter HeegaardFloer Manifold Set SymmetricProductSpace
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
private theorem holds_hasBentNecks (hA : IsAligning F w A P ν ε δ δ₀) (hD : IsPlugDiagram a b c T)
    (hw : 0 < w) {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {x' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x) :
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
  exact hG.hasBentNecks hξ hV hμ hη1.2 (lt_of_lt_of_le (by norm_num) (le_of_max_le_right hd)) hw
    fun p hp hp' => (H'.norm_neckPoint_le hw.le hp' hp).trans_lt hB2

section

variable (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F) (hD : IsPlugDiagram a b c T)
  (ht : (F 0).HasTime)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
include hA hF hD ht hv hw

omit [CompactSpace S] [Nonempty S] in
/-- The ways from the field of the plug to the fields with bent necks. -/
private theorem holds_exists_forall {μ' : ℝ} (hμ' : 0 < μ') :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ N => ∃ u u' : M → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u' ∧ ∀ G, N.HasBentNecks G →
        ∃ G' : ℝ → ExactField o, IsMildSegment G' ∧ (∀ s, (G' s).frame = N.frame ∧
          (G' s).form = (1 - s) • (F n).form + s • G.form + differential (𝓡 3) u +
            s • differential (𝓡 3) u' ∧
          extDeriv (𝓡 3) (G' s).form =
            (1 - s) • extDeriv (𝓡 3) (F n).form + s • extDeriv (𝓡 3) G.form) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G' s) L μ') ∧
          ∀ y, (G' 0).field y = 0 → u y = 0 ∧ differential (𝓡 3) u y = 0 := by
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun _ d H a₀ a₁ b₁ _ _ _ _ _ => ?_⟩
  filter_upwards [hF.exists_isVariant_of_hasTurnedHandles hD ht hv hA.toIsShrinking, hv]
    with n hn hvn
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
  obtain ⟨u, u', hu, hu', hu0, h1, h2⟩ := h P ν (ε n) (δ n) N hN
  refine ⟨u, u', hu, hu', fun G hG => ?_⟩
  choose E hE hE' using fun s : ℝ => exists_exactField N.isPositiveFrame
    (((F n).isSmoothForm.const_smul (1 - s)).add (G.isSmoothForm.const_smul s))
  choose G' hG' hG'' using fun s : ℝ => exists_exactField N.isPositiveFrame
    (((E s).isSmoothForm.add (isSmoothForm_differential hu)).add
      ((isSmoothForm_differential hu').const_smul s))
  -- the field of the plug has turned handles, and so has the segment
  have h3 : N.HasTurnedHandles l 0 0 (E 0) := by
    have h3 {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ H'.shell l 0) : False :=
      (H'.core_pos.trans (H'.core_lt_norm_of_mem_shell hl hp)).not_ge hp.1
    exact ⟨hE 0, fun x _ => by simp [hE'], fun _ _ hp => (h3 hp).elim, fun _ _ hp => (h3 hp).elim⟩
  have h4 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : N.HasTurnedHandles l C s (E s) := by
    have h4 := (h3.mono hl (hF.form_eq n).symm (F 0).scale_pos (F 0).isFlatZero hN
        (zero_le_two.trans hC2.le)
      hC2.le hBC).combination (hC₁ C hC.le N G hμ hBC hG) hs (hE s) (by rw [hE', hE']; simp)
    simpa using h4
  have h5 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := h1 s hs (E s) (h4 s hs) (G' s) (hG' s) (hG'' s)
  have h6 : IsMildSegment G' := by
    refine ⟨h2 id E G' contDiff_id ?_ (fun s hs => ⟨hs, h4 s hs⟩) fun s => ⟨hG' s, hG'' s⟩,
      fun s => (hG' s).trans (hG' 0).symm, fun s x => ?_⟩
    · refine (ExactField.isSmoothFunctionFamily_form_of_segment (G := E)
        (fun s => (hE s).trans (hE 0).symm) fun s x => ?_).congr fun p => by simp only [hE]
      simp [hE']
    · simp only [hG'', hE', Pi.add_apply, Pi.smul_apply]
      module
  refine ⟨G', h6, fun s => ⟨hG' s, by rw [hG'', hE'], ?_⟩, h5, fun y hy => ?_⟩
  · rw [ExactField.extDeriv_form_eq hu hu' (hG'' s), hE', Manifold.extDeriv_add
      ((F n).isSmoothForm.const_smul _) (G.isSmoothForm.const_smul s), Manifold.extDeriv_smul,
      Manifold.extDeriv_smul]
  have h7 := h5 0 ⟨le_rfl, zero_le_one⟩
  have h9 : u y = 0 ∧ (F n).field y = 0 := by
    obtain ⟨i, rfl | rfl⟩ := h7.eq_of_field_eq_zero y hy
    · exact ⟨(congrArg u (hF.zero_eq n (.inl i))).trans (hu0 (.inl i)),
        (hvn.isSimpleZero_lower i).1⟩
    · exact ⟨(congrArg u (hF.zero_eq n (.inr i))).trans (hu0 (.inr i)),
        (hvn.isSimpleZero_upper i).1⟩
  have h10 := congrFun (hG'' 0) y
  rw [h7.hasMildZeros.form_eq_zero y hy] at h10
  simpa [hE', h9.1, hvn.hasMildZeros.form_eq_zero y h9.2] using h10.symm

/-- **The way from the field of the plug to a static field** consists of variants of the plug, with
mild zeros. -/
theorem IsAligning.holds_exists_isMildSegment {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {x' : Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ points x) {μ' : ℝ} (hμ' : 0 < μ') :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ : ExactField o,
      N.IsStill η x' G → G₀.frame = N.frame → G₀.form = (F n).form →
        ∃ G' : ℝ → ExactField o, IsMildSegment G' ∧ (∀ s, (G' s).frame = N.frame ∧
          (G' s).field = G₀.field + s • (G.field - G₀.field)) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G' s) L μ') ∧
          ∀ m, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m → (∀ y, m y ⬝ᵥ m y = 1) → ∀ b,
            G₀.IsZeroEnergy m b → (G' 0).IsZeroEnergy m b := by
  refine ((holds_hasBentNecks hA hD hw hx hx').and
    (holds_exists_forall hA hF hD ht hv hw hμ')).mono ?_
  rintro n d H μ B η N - ⟨hN, u, u', hu, -, h⟩ G G₀ hG hG₀ hG₀'
  obtain ⟨G', h1, h2, h3, h4⟩ := h G (hN G hG)
  refine ⟨G', h1, fun s => ⟨(h2 s).1, funext₂ fun y k => ?_⟩, h3, fun m hm hm1 e he =>
    (h3 0 ⟨le_rfl, zero_le_one⟩).isZeroEnergy (hG₀.trans (h2 0).1.symm) hu ?_ h4 hm hm1 he⟩
  · have h5 (v : Fin 2 → TangentSpace (𝓡 3) y) : extDeriv (𝓡 3) (G' s).form y v =
        (1 - s) * extDeriv (𝓡 3) (F n).form y v + s * extDeriv (𝓡 3) G.form y v :=
      congrArg (fun B => B y v) (h2 s).2.2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ExactField.field_apply, (h2 s).1,
      (hN G hG).frame_eq, hG₀, hG₀', h5, smul_eq_mul]
    ring
  · rw [(h2 0).2.1, hG₀', sub_zero, one_smul, zero_smul, zero_smul, add_zero, add_zero]

/-- **The ways from the field of the plug to static fields** change the one-forms of all static
fields by one differential. -/
theorem IsAligning.holds_exists_function {J : Type*} [Finite J] {x : J → SymmetricProductSpace S g}
    (hx : ∀ j, x j ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {x' : J → Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j i, P i (x' j i) ∈ points (x j)) {μ' : ℝ} (hμ' : 0 < μ') :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      ∀ (j : J) (G : ExactField o), N.IsStill η (x' j) G → ∃ G' : ℝ → ExactField o,
        IsMildSegment G' ∧ (∀ s, (G' s).frame = N.frame) ∧ (G' 1).field = G.field ∧
          (∀ G₀ : ExactField o, G₀.frame = N.frame → G₀.form = (F n).form →
            (G' 0).field = G₀.field) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G' s) L μ') ∧
            (G' 1).form = G.form + differential (𝓡 3) f := by
  refine ((HoldsForFineFields.finite_forall fun j => holds_hasBentNecks hA hD hw (hx j) (hx' j)).and
    (holds_exists_forall hA hF hD ht hv hw hμ')).mono ?_
  rintro n d H μ B η N - ⟨hN, u, u', hu, hu', h⟩
  refine ⟨u + u', hu.add hu', fun j G hG => ?_⟩
  obtain ⟨G', h1, h2, h3, -⟩ := h G (hN j G hG)
  refine ⟨G', h1, fun s => (h2 s).1, funext₂ fun y k => ?_, fun G₀ hG₀ hG₀' =>
    funext₂ fun y k => ?_, h3, ?_⟩
  · have h5 := (h2 1).2.2
    rw [sub_self, zero_smul, zero_add, one_smul] at h5
    rw [ExactField.field_apply, ExactField.field_apply, h5, (h2 1).1, (hN j G hG).frame_eq]
  · have h5 := (h2 0).2.2
    rw [sub_zero, one_smul, zero_smul, add_zero, ← hG₀'] at h5
    rw [ExactField.field_apply, ExactField.field_apply, h5, (h2 0).1, hG₀]
  · have h6 : differential (𝓡 3) (u + u') = differential (𝓡 3) u + differential (𝓡 3) u' :=
      (congrArg (Manifold.extDeriv (𝓡 3)) (by ext; rfl)).trans
        (Manifold.extDeriv_add (isSmoothForm_functionForm hu) (isSmoothForm_functionForm hu'))
    rw [(h2 1).2.1, h6, sub_self, zero_smul, zero_add, one_smul, one_smul, add_assoc]

end

end SeibergWitten.HeegaardPlug
