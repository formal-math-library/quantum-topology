/-
The coloured faces summed over all connected graphs: only the full face survives.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.FaceSum
import Canon.Lemmas.StatementNotions.AxelrodSinger.MarkedEdge

/-!
# The faces with colours, summed over all connected graphs

Summed over the connected graphs, self-loops included, the faces of the pairs cancel.  The block
of all vertices needs every edge to be seen, so that only the graphs without self-loop have it;
there it is the weight of the graph times the face of the scalar form.  No condition is put on the
contraction of the tensor with the bracket.

## Main results

* `StatementNotions.AxelrodSinger.HasLoopShape.sum_colourGraphFace`: one face.
* `StatementNotions.AxelrodSinger.sum_colourFaces`: all faces of a piece.
-/

open MeasureTheory Set Filter Jacobi Jacobi.PointClusters Jacobi.Diagram
open Manifold3.KKT Gauge.AxelrodSinger
open scoped Classical

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ} {ι : Type*} [DecidableEq ι]
  {cl : Option (Fin m) → ι} {f : BlockMap cl} {σ : κ → κ → κ → ℝ}

omit [DecidableEq ι] in
/-- The colourings with every edge seen on a full face give the weight of a graph without
self-loop. -/
theorem sum_allSeen (hfull : f.IsFullFace) (D : Diagram (Fin m) Empty) :
    ∑ c, (if ∀ h, IsSeenEdge f D.slotPair c h then vertexWeight σ c else 0) =
      if D.IsLoopFree then pairedWeight σ D.slotPair else 0 := by
  obtain ⟨v, hv⟩ := hfull
  split_ifs with hD
  · refine Finset.sum_congr rfl fun c _ => if_congr (forall_congr' fun h => ?_) rfl rfl
    exact ⟨fun hs => hs.2.2, fun e =>
      ⟨(Vacuum.isLoopFree_iff D).1 hD h, (hv _).trans (hv _).symm, e⟩⟩
  · exact Finset.sum_eq_zero fun c _ => if_neg fun h =>
      hD ((Vacuum.isLoopFree_iff D).2 fun s => (h s).1)

variable {γ : κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {ω : Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {ρ : κ → κ → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} {t : ℝ} {W : (Fin m → R3) → ℝ}

/-- **Summed over all connected graphs only the full face survives**, on the graphs without
self-loop. -/
theorem HasLoopShape.sum_colourGraphFace (hγ : HasLoopShape f γ ω ρ I U) (hσ : IsBracketTensor σ)
    (ht : t ∈ I) (hWU : tsupport W ⊆ U) (hf : f.Nontrivial) {S : Finset (Diagram (Fin m) Empty)}
    (hS : ∀ D, D ∈ S ↔ D.Connected)
    (hi : ∀ D ∈ S, ∀ c : Fin m × Fin 3 → κ, Integrable (f.faceDensity (slotPair_involutive D)
      (mem_tailSlots_iff D) W (colouringForms D.slotPair γ c) t)) :
    ∑ D ∈ S, colourGraphFace f σ W γ t D =
      if f.IsFullFace then ∑ D ∈ S with D.IsLoopFree,
        pairedWeight σ D.slotPair * f.graphFace W ω t D else 0 := by
  set F := fun (D : Diagram (Fin m) Empty) (c : Fin m × Fin 3 → κ) =>
    f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
      (colouringForms D.slotPair γ c) t with hF
  set P : Diagram (Fin m) Empty → (Fin m × Fin 3 → κ) → Prop := fun D c =>
    ∃ v w, f.IsPairFace v w ∧ ∃! i, IsSeenEdge f D.slotPair c (v, i) with hP
  set Q : Diagram (Fin m) Empty → (Fin m × Fin 3 → κ) → Prop := fun D c =>
    f.IsFullFace ∧ ∀ h, IsSeenEdge f D.slotPair c h with hQ
  set A : Diagram (Fin m) Empty → ℝ := fun D => ∫ q, f.faceDensity (slotPair_involutive D)
    (mem_tailSlots_iff D) W (pairForms D.slotPair ω) t q with hA
  -- the pairs cancel
  have hpairs : ∑ D ∈ S, ∑ c, (if P D c then vertexWeight σ c else 0) * ∫ q, F D c q = 0 := by
    by_cases hex : ∃ v w, f.IsPairFace v w
    swap
    · have : ∀ D c, ¬P D c := fun D c ⟨v, w, h, _⟩ => hex ⟨v, w, h⟩
      simp [this]
    obtain ⟨v, w, hvw⟩ := hex
    have hPiff : ∀ D c, P D c ↔ ∃! i, IsSeenEdge f D.slotPair c (v, i) := fun D c =>
      ⟨fun ⟨v', w', h, hu⟩ => by obtain ⟨rfl, rfl⟩ := hvw.unique f h; exact hu,
        fun hu => ⟨v, w, hvw, hu⟩⟩
    simp only [hPiff, ← integral_const_mul]
    rw [Finset.sum_congr rfl fun D hD => (integral_finsetSum _ fun c _ =>
        (hi D hD c).const_mul _).symm,
      ← integral_finsetSum _ fun D hD => integrable_finsetSum _ fun c _ => (hi D hD c).const_mul _]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_cross_ne f, f.ae_block_ne] with q hc hbn
    by_cases hW0 : W (f.scaleMap 0 q) = 0
    · simp [BlockMap.faceDensity, hW0]
    exact hγ.sum_oneSeen_eq_zero ht ⟨hWU (subset_tsupport _ hW0), hbn, hc⟩ hσ hvw hS W
  have hdisj : ∀ D c, Q D c → ¬P D c := by
    rintro D c ⟨-, hc⟩ ⟨v, w, hvw, i, -, hu⟩
    exact absurd ((hu 0 (hc _)).trans (hu 1 (hc _)).symm) (by decide)
  have hterm : ∀ D ∈ S, ∀ c, vertexWeight σ c * ∫ q, F D c q =
      (if P D c then vertexWeight σ c else 0) * (∫ q, F D c q) +
        (if Q D c then vertexWeight σ c else 0) * A D := by
    intro D hD c
    by_cases hq : Q D c
    · rw [if_neg (hdisj D c hq), if_pos hq, zero_mul, zero_add]
      exact congrArg (_ * ·) (integral_colouringForms_of_full hγ.colour ht hWU
        ((Vacuum.isLoopFree_iff D).2 fun s => (hq.2 s).1) hq.1 fun h => (hq.2 h).2.2)
    by_cases hp : P D c
    · rw [if_pos hp, if_neg hq, zero_mul, add_zero]
    · rw [if_neg hp, if_neg hq, zero_mul, zero_mul, add_zero]
      exact mul_eq_zero_of_right _ (HasLoopShape.integral_eq_zero ((hS D).1 hD) _ _ hγ ht hWU hf
        (fun v w h hu => hp ⟨v, w, h, hu⟩) hq (hi D hD c))
  have hsum : ∑ D ∈ S, ∫ q, colourFaceDensity f σ W γ t D q =
      ∑ D ∈ S, (∑ c, if Q D c then vertexWeight σ c else 0) * A D := by
    have h1 : ∀ D ∈ S, ∫ q, colourFaceDensity f σ W γ t D q =
        ∑ c, (if P D c then vertexWeight σ c else 0) * (∫ q, F D c q) +
          (∑ c, if Q D c then vertexWeight σ c else 0) * A D := fun D hD => by
      unfold colourFaceDensity
      rw [integral_finsetSum _ fun c _ => (hi D hD c).const_mul _]
      simp only [integral_const_mul]
      rw [Finset.sum_congr rfl fun c _ => hterm D hD c, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, hpairs, zero_add]
  -- the normalisation is the same for all graphs
  have hcard : ∀ D D' : Diagram (Fin m) Empty, D.tailSlots.card = D'.tailSlots.card :=
    fun D D' => by
      have h1 := two_mul_card_chosen (slotPair_involutive D) (mem_tailSlots_iff D)
      have h2 := two_mul_card_chosen (slotPair_involutive D') (mem_tailSlots_iff D')
      omega
  rcases S.eq_empty_or_nonempty with rfl | ⟨D₀, -⟩
  · simp
  have hnorm : ∑ D ∈ S, colourGraphFace f σ W γ t D = ((2 : ℝ) ^ D₀.tailSlots.card)⁻¹ *
      ∑ D ∈ S, ∫ q, colourFaceDensity f σ W γ t D q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ => by rw [colourGraphFace, hcard D D₀]
  rw [hnorm, hsum]
  by_cases hfull : f.IsFullFace
  · rw [if_pos hfull, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hQ' : ∑ c, (if Q D c then vertexWeight σ c else 0) =
        if D.IsLoopFree then pairedWeight σ D.slotPair else 0 := by
      simp only [hQ, hfull, true_and]
      exact sum_allSeen hfull D
    rw [hQ', BlockMap.graphFace, hcard D D₀]
    split_ifs <;> ring
  · simp [hQ, hfull]

/-- **Over all faces of a piece only those of the full block survive.** -/
theorem sum_colourFaces [Fintype (BlockMap cl)]
    {γ : BlockMap cl → κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
    {ω : BlockMap cl → Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
    {ρ : BlockMap cl → κ → κ → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
    (hσ : IsBracketTensor σ) (ht : t ∈ I) (hWU : tsupport W ⊆ U)
    (hγ : ∀ f : BlockMap cl, f.Nontrivial → HasLoopShape f (γ f) (ω f) (ρ f) I U)
    {S : Finset (Diagram (Fin m) Empty)} (hS : ∀ D, D ∈ S ↔ D.Connected)
    (hi : ∀ f : BlockMap cl, f.Nontrivial → ∀ D ∈ S, ∀ c : Fin m × Fin 3 → κ,
      Integrable (f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
        (colouringForms D.slotPair (γ f) c) t)) :
    ∑ D ∈ S, ∑ f : BlockMap cl with f.Nontrivial, colourGraphFace f σ W (γ f) t D =
      ∑ D ∈ S with D.IsLoopFree, ∑ f : BlockMap cl with f.Nontrivial ∧ f.IsFullFace,
        pairedWeight σ D.slotPair * f.graphFace W (ω f) t D := by
  rw [Finset.sum_comm, Finset.sum_comm (s := S.filter _),
    ← Finset.filter_filter (fun f : BlockMap cl => f.Nontrivial), Finset.sum_filter
      (p := fun f : BlockMap cl => f.IsFullFace)]
  refine Finset.sum_congr rfl fun f hf => ?_
  exact (hγ f (Finset.mem_filter.1 hf).2).sum_colourGraphFace hσ ht hWU
    (Finset.mem_filter.1 hf).2 hS (hi f (Finset.mem_filter.1 hf).2)

end StatementNotions.AxelrodSinger

end
