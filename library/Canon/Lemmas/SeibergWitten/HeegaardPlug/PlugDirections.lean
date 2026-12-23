/-
The directions of a moving field, of the field of the plug and of the aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnBases
import Canon.Lemmas.SeibergWitten.LargeField.MeanValueFamily

/-!
# Directions that are nowhere opposite

The field of the plug is nowhere opposite to the aligned field. So we can turn the direction of a
field into that of the field of the plug, and this one into that of the aligned field, if the first
two are nowhere opposite. We compare the directions in the frame of the first field, which moves.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_le_exchangeUnit_plug`: the directions stay away
  from being opposite.
* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.exists_le_exchangeUnit_plug`: the same along
  one turn about a handle.
-/

open Manifold Matrix Metric FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A field at rest in a moving frame. -/
theorem ExactField.isSmoothFunctionFamily_inFrame_field (G : ExactField o) {K : V → ExactField o}
    (hK : IsFrameFamily fun s => (K s).frame) :
    IsSmoothFunctionFamily fun s => (G.inFrame (K s)).field := by
  have h1 (i j : Fin 3) : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : V × M =>
      frameMatrix G.isFrame (K p.1).frame p.2 i j := hK.frameMatrix G.isFrame i j
  have h2 (i : Fin 3) : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : V × M => G.field p.2 i :=
    (contMDiff_pi_space.1 G.contMDiff i).comp contMDiff_snd
  refine contMDiff_pi_space.2 fun k => ?_
  simp only [inFrame_field_apply, vec3_dotProduct, cross_apply, cons_val_zero, cons_val_one,
    cons_val]
  exact (((h2 0).mul (((h1 _ _).mul (h1 _ _)).sub ((h1 _ _).mul (h1 _ _)))).add
    ((h2 1).mul (((h1 _ _).mul (h1 _ _)).sub ((h1 _ _).mul (h1 _ _))))).add
      ((h2 2).mul (((h1 _ _).mul (h1 _ _)).sub ((h1 _ _).mul (h1 _ _))))

private theorem ExactField.inFrame_field_eq_zero_iff (G K : ExactField o) (x : M) :
    (G.inFrame K).field x = 0 ↔ G.field x = 0 :=
  field_eq_zero_iff rfl

namespace AlignedField

variable {N : AlignedField F A H P ν ε δ μ B}

/-- The zeros of the field of the plug are zeros of `N`. -/
private theorem field_eq_zero_of_eq (hH : H.core < B) {x : M}
    (hx : ∃ i, x = F.lower i 0 ∨ x = F.upper i 0) : N.field x = 0 := by
  have h0 (j) : N.field (N.handle j 0) = 0 := by
    rw [(N.isScaled j).field_apply 0 (mem_ball_self (H.core_pos.trans hH)), H.field_zero, smul_zero]
  obtain ⟨i, rfl | rfl⟩ := hx
  · simpa using (congrArg N.field (N.handle_zero (.inl i))).symm.trans (h0 _)
  · simpa using (congrArg N.field (N.handle_zero (.inr i))).symm.trans (h0 _)

/-- Two fields that are nowhere opposite, in one frame. -/
private theorem field_eq_zero_of_mem_segment {K G G' : ExactField o} {x : M}
    (hG : (G.inFrame K).field x = 0 → N.field x = 0)
    (hG' : (G'.inFrame K).field x = 0 → N.field x = 0)
    (h : G.field x ≠ 0 → ∀ k : ℝ, 0 ≤ k →
      G.vector (G.field x) x ≠ -k • G'.vector (G'.field x) x)
    (hx : (0 : Fin 3 → ℝ) ∈ segment ℝ ((G.inFrame K).field x) ((G'.inFrame K).field x)) :
    N.field x = 0 := by
  obtain ⟨a, b, ha, hb, hab, hx⟩ := hx
  by_contra hN
  obtain ⟨k, hk, h1⟩ := ExactField.exists_vector_eq_smul_vector (F := G) (N := G.inFrame K)
    (x := x) rfl
  obtain ⟨k', hk', h2⟩ := ExactField.exists_vector_eq_smul_vector (F := G') (N := G'.inFrame K)
    (x := x) rfl
  have h0 : G.field x ≠ 0 := fun h0 => hN (hG ((G.inFrame_field_eq_zero_iff K x).2 h0))
  obtain ha | ha := ha.eq_or_lt
  · rw [← ha, zero_add] at hab
    rw [← ha, hab, zero_smul, zero_add, one_smul] at hx
    exact hN (hG' hx)
  refine h h0 (b * k' / (a * k)) (by positivity) ?_
  have h3 := congrArg (K.coord x).symm hx
  rw [map_add, map_smul, map_smul, map_zero, K.coord_symm_apply, K.coord_symm_apply] at h3
  have h4 : (a * k) • G.vector (G.field x) x = -((b * k') • G'.vector (G'.field x) x) := by
    rw [eq_neg_iff_add_eq_zero, mul_smul, mul_smul, ← h1, ← h2]
    exact h3
  rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← h4, inv_smul_smul₀ (by positivity)]

/-- **The field of the plug between a moving field and the aligned field**: if the moving field is
nowhere opposite to the field of the plug, then the directions stay away from being opposite, and
so do those of the field of the plug and of the aligned field. -/
theorem exists_le_exchangeUnit_plug [CompactSpace M] (hH : H.core < B) {K : V → ExactField o}
    (hK : IsFrameFamily fun s => (K s).frame) (hf : IsSmoothFunctionFamily fun s => (K s).field)
    {C : Set V} (hC : IsCompact C) (h0 : ∀ s ∈ C, ∀ x, (K s).field x = 0 → N.field x = 0)
    (h : ∀ s ∈ C, ∀ x, (K s).field x ≠ 0 → ∀ k : ℝ, 0 ≤ k →
      (K s).vector ((K s).field x) x ≠ -k • F.vector (F.field x) x) :
    ∃ k > 0, ∀ s ∈ C, ∀ x, k ≤ 1 + N.exchangeUnit (F.inFrame (K s)).field x ⬝ᵥ
        N.exchangeUnit (K s).field x ∧
      k ≤ 1 + N.exchangeUnit (N.inFrame (K s)).field x ⬝ᵥ
        N.exchangeUnit (F.inFrame (K s)).field x := by
  have hF (s : V) (x : M) (hx : (F.inFrame (K s)).field x = 0) : N.field x = 0 :=
    field_eq_zero_of_eq hH (F.eq_of_field_eq_zero x ((F.inFrame_field_eq_zero_iff (K s) x).1 hx))
  have hN (s : V) (x : M) (hx : (N.inFrame (K s)).field x = 0) : N.field x = 0 :=
    (N.inFrame_field_eq_zero_iff (K s) x).1 hx
  have hFc := (F.isSmoothFunctionFamily_inFrame_field hK).continuous
  have hNc := (N.isSmoothFunctionFamily_inFrame_field hK).continuous
  obtain ⟨k, hk, h1⟩ := exists_le_one_add_exchangeUnit (N := N) hH hC
    (v := fun s => (K s).field) (v' := fun s => (F.inFrame (K s)).field) hf.continuous hFc
    fun s hs x hx => field_eq_zero_of_mem_segment (K := K s) (G := K s) (G' := F.toExactField)
      (by rw [ExactField.inFrame_eq_self rfl]; exact h0 s hs x) (hF s x) (h s hs x)
      (by rw [ExactField.inFrame_eq_self rfl]; exact hx)
  obtain ⟨k', hk', h2⟩ := exists_le_one_add_exchangeUnit (N := N) hH hC
    (v := fun s => (N.inFrame (K s)).field) (v' := fun s => (F.inFrame (K s)).field) hNc hFc
    fun s hs x hx => field_eq_zero_of_mem_segment (K := K s) (hN s x) (hF s x) (N.vector_ne x) hx
  refine ⟨min k k', lt_min hk hk', fun s hs x => ⟨(min_le_left k k').trans ?_,
    (min_le_right k k').trans (h2 s hs x)⟩⟩
  rw [dotProduct_comm]
  exact h1 s hs x

namespace IsTurnWay

variable {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
  {G G₀ G₁ : ExactField o} {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o}
  (h : N.IsTurnWay y x j ζ G G₀ G₁ Θ K K') (hH : H.core < B)
include h

private theorem isMildPath : IsMildPath fun u : ℝ => K (u, 0) :=
  h.isVariantFamily.isMildPath (γ := fun u : ℝ => (u, (0 : ℝ))) (contDiff_id.prodMk contDiff_const)

include hH

private theorem eq_zero (u : ℝ) (z : M) (hz : (K (u, 0)).field z = 0) : N.field z = 0 :=
  field_eq_zero_of_eq hH ((h.isVariantFamily.isVariant (u, 0)).eq_of_field_eq_zero z hz)

/-- **The directions along the closed way** and those of the field of the plug and of the aligned
field in the same frames are smooth. -/
theorem isSmoothFunctionFamily_exchangeUnit [T2Space M] (hB : 1 / 10 < B) :
    IsSmoothFunctionFamily (fun u : ℝ => N.exchangeUnit (K (u, 0)).field) ∧
      IsSmoothFunctionFamily (fun u : ℝ => N.exchangeUnit (F.inFrame (K (u, 0))).field) ∧
        IsSmoothFunctionFamily fun u : ℝ => N.exchangeUnit (N.inFrame (K (u, 0))).field := by
  have h1 {v : ℝ → M → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v)
      (h0 : ∀ u z, v u z = 0 → N.field z = 0) :
      IsSmoothFunctionFamily fun u => N.exchangeUnit (v u) :=
    contMDiff_exchangeUnit_prod hB hH hv h0
  refine ⟨h1 h.isMildPath.isSmoothFunctionFamily_field (h.eq_zero hH),
    h1 (F.isSmoothFunctionFamily_inFrame_field h.isMildPath.isFrameFamily) fun u z hz => ?_,
    h1 (N.isSmoothFunctionFamily_inFrame_field h.isMildPath.isFrameFamily) fun u z hz => ?_⟩
  · exact field_eq_zero_of_eq hH (F.eq_of_field_eq_zero z ((F.inFrame_field_eq_zero_iff _ z).1 hz))
  · exact (N.inFrame_field_eq_zero_iff _ z).1 hz

/-- **The field of the plug along the closed way** is nowhere opposite to the fields of this way. -/
theorem exists_le_exchangeUnit_plug [CompactSpace M] :
    ∃ k > 0, ∀ u ∈ Icc (0 : ℝ) 6, ∀ z, k ≤ 1 + N.exchangeUnit (F.inFrame (K (u, 0))).field z ⬝ᵥ
        N.exchangeUnit (K (u, 0)).field z ∧
      k ≤ 1 + N.exchangeUnit (N.inFrame (K (u, 0))).field z ⬝ᵥ
        N.exchangeUnit (F.inFrame (K (u, 0))).field z :=
  AlignedField.exists_le_exchangeUnit_plug hH h.isMildPath.isFrameFamily
    h.isMildPath.isSmoothFunctionFamily_field isCompact_Icc (fun u _ => h.eq_zero hH u)
    fun u _ => h.vector_ne u

end IsTurnWay

end AlignedField

end SeibergWitten.HeegaardPlug
