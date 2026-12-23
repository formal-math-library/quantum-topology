/-
The faces summed over the connected graphs.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceExchange
import Canon.Lemmas.Jacobi.PointClusters.WedgeForm

/-!
# The faces summed over the connected graphs

Summed against the classes of the connected named graphs without loop, every face that is not the
one block of all vertices gives zero: by the vanishing rules, and by IHX on a pair of vertices.

## Main results

* `Manifold3.KKT.BlockMap.sum_integral_faceDensity_smul_eq_zero`
* `Manifold3.KKT.BlockMap.sum_integral_faceDensity_eq_full`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi Jacobi.PointClusters Jacobi.Diagram

noncomputable section

namespace Manifold3.KKT

/-- Twice the number of chosen elements is the number of elements. -/
theorem two_mul_card_chosen {H : Type*} [Fintype H] [DecidableEq H] {p : H → H} {T : Finset H}
    (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) : 2 * T.card = Fintype.card H := by
  have h : Tᶜ = T.map ⟨p, hp.injective⟩ := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hx => ⟨p x, (hT _).2 (by rwa [hp x]), hp x⟩, fun ⟨y, hy, e⟩ => e ▸ (hT y).1 hy⟩
  rw [← Finset.card_add_card_compl T, h, Finset.card_map, two_mul]

namespace BlockMap

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι} (f : BlockMap cl)
  {γ : Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} {t : ℝ} {W : (Fin m → R3) → ℝ}

/-- The face of a named graph with its normalisation. -/
def graphFace (W : (Fin m → R3) → ℝ)
    (γ : Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (t : ℝ)
    (D : Diagram (Fin m) Empty) : ℝ :=
  ((2 : ℝ) ^ D.tailSlots.card)⁻¹ * ∫ q, f.faceDensity (slotPair_involutive D)
    (mem_tailSlots_iff D) W (pairForms D.slotPair γ) t q

omit [DecidableEq ι] in
theorem IsPairFace.unique {v w v' w' : Fin m} (h : f.IsPairFace v w) (h' : f.IsPairFace v' w') :
    v = v' ∧ w = w' := by
  have hne : f.first (some w') ≠ some w' := by
    rw [h'.2.1]; exact fun e => h'.1 (Option.some_inj.1 e)
  have hw : w' = w := Option.some_inj.1 (h.2.2 _ hne)
  have hv := h'.2.1
  rw [hw, h.2.1] at hv
  exact ⟨Option.some_inj.1 hv, hw.symm⟩

/-- **Summed against the classes, a face that is not the full one gives zero.** -/
theorem sum_integral_faceDensity_smul_eq_zero (hγ : f.HasFaceShape γ I U) (ht : t ∈ I)
    (hWU : tsupport W ⊆ U) (hf : f.Nontrivial) (hfull : ¬f.IsFullFace)
    {S : Finset (Diagram (Fin m) Empty)} (hS : ∀ D, D ∈ S ↔ D.IsLoopFree ∧ D.Connected)
    (hi : ∀ D ∈ S, Integrable (f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
      (pairForms D.slotPair γ) t)) :
    ∑ D ∈ S, f.graphFace W γ t D • Space.of ℝ m D = 0 := by
  classical
  have hzero : ∀ D ∈ S, (∀ v w, f.IsPairFace v w → ¬IsSingleEdge D v w) →
      f.graphFace W γ t D • Space.of ℝ m D = 0 := fun D hD hpair => by
    obtain ⟨h1, h2⟩ := (hS D).1 hD
    rw [graphFace, f.integral_faceDensity_eq_zero h1 h2 _ _ hγ ht hWU hf hfull hpair (hi D hD),
      mul_zero, zero_smul]
  by_cases hex : ∃ v w, f.IsPairFace v w
  swap
  · exact Finset.sum_eq_zero fun D hD => hzero D hD fun v w h => absurd ⟨v, w, h⟩ hex
  obtain ⟨v, w, hvw⟩ := hex
  rw [← Finset.sum_filter_add_sum_filter_not S fun D => IsSingleEdge D v w,
    Finset.sum_eq_zero (s := S.filter fun D => ¬IsSingleEdge D v w) fun D hD => ?_, add_zero]
  swap
  · obtain ⟨hD, hns⟩ := Finset.mem_filter.1 hD
    refine hzero D hD fun v' w' h' => ?_
    obtain ⟨rfl, rfl⟩ := hvw.unique f h'
    exact hns
  refine sum_singleEdge_eq_zero hvw.1 (f.graphFace W γ t) (fun D hD hone x y hx hy => ?_) _
    fun D => by rw [Finset.mem_filter, hS]
  have hcard : (exchange D (v, x) (w, y)).tailSlots.card = D.tailSlots.card := by
    have h1 := two_mul_card_chosen (slotPair_involutive (exchange D (v, x) (w, y)))
      (mem_tailSlots_iff _)
    have h2 := two_mul_card_chosen (slotPair_involutive D) (mem_tailSlots_iff D)
    omega
  rw [graphFace, graphFace, hcard, integral_congr_ae (f.faceDensity_exchange hvw hD hone hx hy
    (slotPair_involutive D) (mem_tailSlots_iff D) _ (mem_tailSlots_iff _) hγ ht hWU), integral_neg,
    mul_neg]

/-- **Only the faces of the full block survive.** -/
theorem sum_integral_faceDensity_eq_full [Fintype (BlockMap cl)]
    [DecidablePred (Nontrivial (cl := cl))] [DecidablePred (IsFullFace (cl := cl))]
    {γ : BlockMap cl → Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
    (hγ : ∀ f : BlockMap cl, f.Nontrivial → f.HasFaceShape (γ f) I U) (ht : t ∈ I)
    (hWU : tsupport W ⊆ U)
    {S : Finset (Diagram (Fin m) Empty)} (hS : ∀ D, D ∈ S ↔ D.IsLoopFree ∧ D.Connected)
    (hi : ∀ f : BlockMap cl, f.Nontrivial → ∀ D ∈ S, Integrable (f.faceDensity
      (slotPair_involutive D) (mem_tailSlots_iff D) W (pairForms D.slotPair (γ f)) t)) :
    ∑ D ∈ S, (∑ f : BlockMap cl with f.Nontrivial, f.graphFace W (γ f) t D) • Space.of ℝ m D =
      ∑ D ∈ S, (∑ f : BlockMap cl with f.Nontrivial ∧ f.IsFullFace, f.graphFace W (γ f) t D) •
        Space.of ℝ m D := by
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_comm (s := S),
    ← Finset.filter_filter (fun f : BlockMap cl => f.Nontrivial),
    Finset.sum_filter_of_ne (p := fun f : BlockMap cl => f.IsFullFace)]
  intro f hf hne
  by_contra hfull
  exact hne (f.sum_integral_faceDensity_smul_eq_zero (hγ f (Finset.mem_filter.1 hf).2) ht hWU
    (Finset.mem_filter.1 hf).2 hfull hS (hi f (Finset.mem_filter.1 hf).2))

end BlockMap

end Manifold3.KKT

end
