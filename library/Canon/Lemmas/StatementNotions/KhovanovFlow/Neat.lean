/-
Smooth families of framed neat immersions of a flow category.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Composites
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronSpan
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Exists
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Smooth
import Canon.StatementNotions.FlowFraming

/-!
# Smooth families of framed neat immersions

The framed neat immersions of the flow category of a diagram on the cube are framings as far as
topology goes, and a smooth family of them is transverse.  If they are embeddings, then they have
thickenings.

## Main definitions

* `StatementNotions.FlowCategory.IsFramedFamily.framing`: the framings of a smooth family.

## Main results

* `StatementNotions.FlowCategory.IsFramedFamily.isTransverseFamily`: the family is transverse.
* `StatementNotions.FlowCategory.IsFramedFamily.isThickening_iff`: the two notions of a thickening are
  the same.
* `StatementNotions.FlowCategory.IsFramedFamily.exists_isThickening`: embeddings have thickenings.
-/

universe u

open CategoryTheory
open scoped ContDiff

namespace StatementNotions.FlowCategory

open KhovanovFlow

variable {n N b : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- The difference of the levels of two objects is the number of the coordinates between them. -/
theorem level_eq_add_card {x y : FlowCategory F} (f : x ⟶ y) :
    x.level b = y.level b + (dropped x.vertex y.vertex).card := by
  rw [level, level, ← card_dropped_add_weight f.1.1]
  ring

namespace IsFramedFamily

variable {ι : unitInterval → PointMap F d} {φ : unitInterval → FrameMap F d}

/-- The points and the vectors of a smooth family are continuous. -/
theorem continuous (h : IsFramedFamily b ι φ) (t : unitInterval) (x y : FlowCategory F) :
    (Continuous fun f : x ⟶ y => ι t f) ∧ ∀ k, Continuous fun f : x ⟶ y => φ t f k := by
  have hc : ∀ f : (x ⟶ y) → FlowSpace d, (∀ s : x.Sheet y, Continuous fun
      p : permutohedron (dropped x.vertex y.vertex) => f (show x ⟶ y from (s, p))) → Continuous f :=
    fun f hf => (continuous_of_sheet (T := Unit) (f := fun z => f z.2)
      fun s => (hf s).comp continuous_snd).comp (Continuous.prodMk_right ())
  have hv : ∀ {U : Set (ℝ × (Fin n → ℝ))} {v : ℝ × (Fin n → ℝ) → FlowSpace d}
      {P : Set (Fin n → ℝ)}, ContDiffOn ℝ ∞ v U → (∀ p : P, ((t : ℝ), (p : Fin n → ℝ)) ∈ U) →
        Continuous fun p : P => v (t, p) := fun hv hP =>
    hv.continuousOn.comp_continuous (by fun_prop) hP
  refine ⟨hc _ fun s => ?_, fun k => hc _ fun s => ?_⟩
  · obtain ⟨U, v, w, -, hvU, hwU, hU⟩ := h.2 s
    simpa only [← (hU t _).2.1] using hv hvU fun p => (hU t p).1
  · obtain ⟨U, v, w, -, hvU, hwU, hU⟩ := h.2 s
    simpa only [← (hU t _).2.2.1] using hv (hwU k) fun p => (hU t p).1

/-- The framings that a smooth family of framed neat immersions consists of. -/
def framing (h : IsFramedFamily b ι φ) (hN : b + n ≤ N) (t : unitInterval) :
    FlowFraming (FlowCategory F) (level b) d where
  immersion := ι t
  frame := φ t
  finite := inferInstance
  compactSpace := inferInstance
  eq_id_or_lt _ _ f := (eq_id_or_weight_lt f).imp_right (Nat.add_lt_add_left · b)
  level_le x := (Nat.add_le_add_left x.vertex.weight_le b).trans hN
  continuous_immersion x y := (h.continuous t x y).1
  continuous_frame x y := (h.continuous t x y).2
  isBetween_immersion _ _ f := (h.1 t f).1
  isBetween_frame _ _ f := (h.1 t f).2.1
  frame_eq_zero _ _ f := (h.1 t f).2.2.1
  immersion_comp _ _ _ f f' := ((h.1 t f).2.2.2.1 f').1
  frame_comp _ _ _ f f' k := congrFun ((h.1 t f).2.2.2.1 f').2 k
  immersion_nonneg _ _ f := (h.1 t f).2.2.2.2.1
  immersion_eq_zero_iff _ _ f := (h.1 t f).2.2.2.2.2

/-- **Smooth families of framed neat immersions are transverse.** -/
theorem isTransverseFamily (h : IsFramedFamily b ι φ) (hN : b + n ≤ N) :
    IsTransverseFamily (h.framing hN) := by
  intro x y s
  obtain ⟨U, v, w, hU, hvU, hwU, hp⟩ := h.2 s
  have hv₁ : ∀ (t : unitInterval) (p : permutohedron (dropped x.vertex y.vertex)),
      ContDiffAt ℝ 1 v (t, p) := fun t p =>
    (hvU.contDiffAt (hU.mem_nhds (hp t p).1)).of_le (by norm_num)
  refine ⟨v, w, fun t p => ⟨hv₁ t p, fun k =>
    ((hwU k).contDiffAt (hU.mem_nhds (hp t p).1)).of_le (by norm_num)⟩, fun t p => ?_⟩
  obtain ⟨-, hv, hw, hinj, hface, hindep⟩ := hp t p
  have hd : fderiv ℝ (fun q => v (t, q)) p = (fderiv ℝ v (t, p)).comp (.inr ℝ ℝ (Fin n → ℝ)) :=
    (((hv₁ t p).differentiableAt one_ne_zero).hasFDerivAt.comp (p : Fin n → ℝ)
      (hasFDerivAt_prodMk_right (t : ℝ) (p : Fin n → ℝ))).fderiv
  simp only [vectorSpan_permutohedron, hd] at hinj hface
  refine ⟨hv.symm, (funext hw).symm, fun τ hτ c hc => ?_, fun i hi hi' h0 => ?_⟩
  · have hsum : ∑ k : FrameIndex d (y.level b) (x.level b), c k • w k (t, p) =
        ∑ k, c k • w k (t, p) := by
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun k hk => ?_)
        fun _ => rfl
      rw [hw k, (h.1 t _).2.2.1 k fun h => hk ⟨⟨k, h⟩, rfl⟩, smul_zero]
    have h₀ : ∀ k : FrameIndex d (y.level b) (x.level b), c k = 0 := by
      refine Fintype.linearIndependent_iff.1 hindep (fun k => c k) ?_
      simp only [← map_smul, ← map_sum]
      rw [hsum, eq_neg_of_add_eq_zero_right hc, map_neg, neg_eq_zero, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨τ, vectorSpan_permutohedron (dropped x.vertex y.vertex) ▸ hτ, congrArg (· τ) hd⟩
    refine ⟨hinj τ hτ ?_, fun k hk hk' => h₀ ⟨k, hk, hk'⟩⟩
    rw [← hsum, Finset.sum_eq_zero fun k _ => by rw [h₀ k, zero_smul], add_zero] at hc
    exact hc
  · obtain ⟨τ, hτ, h⟩ := hface i hi hi' h0
    refine ⟨τ, hτ, ?_⟩
    change fderiv ℝ v (t, p) (0, τ) = _ at h
    rw [h]
    simp

/-- The two notions of a thickening are the same. -/
theorem isThickening_iff (h : IsFramedFamily b ι φ) (hN : b + n ≤ N) (t : unitInterval) {ε R : ℝ} :
    IsThickening b (ι t) (φ t) ε R ↔
      ∃ T : (h.framing hN t).Thickening, T.radius = ε ∧ T.bound = R := by
  refine ⟨fun ⟨hε, hR, H⟩ => exists_thickening _ (fun _ _ f => level_eq_add_card f) hε hR
    (fun x y f c hxy hc => (H f c hxy hc).1) (fun x y f c hxy hc i => ⟨(H f c hxy hc).2.1 i,
      (H f c hxy hc).2.2.1 i⟩) fun x y x' y' f f' c c' hx hy hxy hc hc' =>
        (H f c hxy hc).2.2.2 f' c' hx hy hc', ?_⟩
  rintro ⟨T, rfl, rfl⟩
  exact ⟨T.radius_pos, T.bound_pos, fun x y f c hxy hc => ⟨T.tube_lt f c hxy hc,
    fun i => (T.tube_nonneg f c hxy hc i).1, fun i => (T.tube_nonneg f c hxy hc i).2,
    fun x' y' f' c' hx hy hc' => T.tube_injective f f' c c' hx hy hxy hc hc'⟩⟩

/-- **Framed neat embeddings have thickenings.** -/
theorem exists_isThickening {ι : PointMap F d} {φ : FrameMap F d} (hN : b + n ≤ N)
    (h : IsFramedFamily b (fun _ => ι) fun _ => φ) (hι : IsEmbedding b ι) :
    ∃ ε R, IsThickening b ι φ ε R := by
  obtain ⟨ε, hε⟩ := ((h.isTransverseFamily hN).isTubular
    fun _ _ f => level_eq_add_card f).eventually_exists_thickening
      (fun _ _ f => level_eq_add_card f) (fun _ _ _ _ _ f f' => hι f f') |>.exists
  obtain ⟨R, hR⟩ := hε.exists
  exact ⟨ε, R, (h.isThickening_iff hN 0).2 (hR 0)⟩

end IsFramedFamily

namespace IsIsotopy

variable {ι : unitInterval → PointMap F d} {φ : unitInterval → FrameMap F d}

/-- The framings that an isotopy consists of. -/
abbrev framing (h : IsIsotopy b ι φ) (hN : b + n ≤ N) (t : unitInterval) :
    FlowFraming (FlowCategory F) (level b) d :=
  h.1.framing hN t

/-- The two notions of a thickening are the same, for an isotopy. -/
theorem isThickening_iff (h : IsIsotopy b ι φ) (hN : b + n ≤ N) (t : unitInterval) {ε R : ℝ} :
    IsThickening b (ι t) (φ t) ε R ↔
      ∃ T : (h.framing hN t).Thickening, T.radius = ε ∧ T.bound = R :=
  h.1.isThickening_iff hN t

end IsIsotopy

end StatementNotions.FlowCategory
