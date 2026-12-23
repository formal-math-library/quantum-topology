/-
Parts of sets that are arcs over the crossing in a box.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Sheeted

/-!
# Arcs in the box

Where a set is in the box a union of arcs over parts of the crossing, so is each of its open and
closed parts, and the Euler characteristic of such a part off the square of the window is twice
that in the box.

## Main results

* `Manifold3.JunkSwap.exists_hasEulerChar_arcs`
-/

noncomputable section

open Set Filter Topology Real Metric
open scoped Manifold ContDiff
open Circle (phase CrossingFlows crossingBox crossingSet)

namespace Manifold3.JunkSwap

open Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  {f g : C(N, Circle)} {r w δ : ℝ}

/-- Twice the Euler characteristic in the box is that off the square, for parts of a set which is
there a disjoint union of arcs over parts of the crossing. -/
theorem exists_hasEulerChar_arcs [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]
    (D : CrossingFlows f g r) (hfg : Circle.IsTransversePair f g) {ι : Type*} [Fintype ι]
    (hδ : |δ| ≤ r / 2) {Z P : Set N} (hPZ : P ⊆ Z)
    (hP : IsClopen (Subtype.val ⁻¹' P : Set Z)) (K : ι → Set N) (Q : ι → Set (ℝ × ℝ))
    (hK : ∀ k, IsCrossingPart f g (K k)) (hQ : ∀ k, IsArc w (r / 2) (Q k))
    (hQc : ∀ k, IsClosed (Q k)) (hQne : ∀ k, (Q k ∩ ball (0 : ℝ × ℝ) (r / 2)).Nonempty)
    (hd : ∀ k l, k ≠ l → Disjoint (boxPart D δ (K k) (Q k)) (boxPart D δ (K l) (Q l)))
    (hZ : Z ∩ shiftBox f g r δ = ⋃ k, boxPart D δ (K k) (Q k)) :
    ∃ c, HasEulerChar ↥(P ∩ shiftBox f g r δ) c ∧
      HasEulerChar ↥(P ∩ (shiftBox f g r δ ∩ hole f g δ w)) (2 * c) := by
  choose q hq using hQne
  set B := shiftBox f g r δ
  have hball : ∀ {p : ℝ × ℝ}, p ∈ ball (0 : ℝ × ℝ) (r / 2) ↔ |p.1| < r / 2 ∧ |p.2| < r / 2 :=
    fun {p} => by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  -- the points of the arcs
  have hplace : ∀ {c : N}, c ∈ crossingSet f g → ∀ {p : ℝ × ℝ}, p ∈ ball (0 : ℝ × ℝ) (r / 2) →
      D.place c (p.1 + δ, p.2) ∈ B ∧ D.foot (D.place c (p.1 + δ, p.2)) = c ∧
        phase f (D.place c (p.1 + δ, p.2)) - δ = p.1 ∧
        phase g (D.place c (p.1 + δ, p.2)) = p.2 := fun {c} hc {p} hp => by
    obtain ⟨h1, h2⟩ := hball.1 hp
    have h1' : |p.1 + δ| < r := (abs_add_le _ _).trans_lt (by linarith)
    have h2' : |p.2| < r := by linarith [D.pos]
    obtain ⟨e1, e2⟩ := D.phase_place hc (q := (p.1 + δ, p.2)) h1' h2'
    refine ⟨⟨?_, ?_⟩, D.foot_place hc h1' h2', by rw [e1]; ring, e2⟩
    · rw [e1, add_sub_cancel_right]; exact h1
    · rw [e2]; exact h2
  have hmemZ : ∀ k, ∀ {c : N}, c ∈ K k → ∀ {p : ℝ × ℝ}, p ∈ Q k ∩ ball (0 : ℝ × ℝ) (r / 2) →
      D.place c (p.1 + δ, p.2) ∈ Z := fun k {c} hc {p} hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hplace ((hK k).subset hc) hp.2
    exact (hZ.superset (mem_iUnion.2 ⟨k, h1, by rw [h2]; exact hc, by rw [h3, h4]; exact hp.1⟩)).1
  set K' : ι → Set N := fun k => {c | c ∈ K k ∧ D.place c ((q k).1 + δ, (q k).2) ∈ P}
  -- the part contains whole arcs
  have hiff : ∀ k, ∀ {x : N}, x ∈ boxPart D δ (K k) (Q k) → (x ∈ P ↔ D.foot x ∈ K' k) :=
    fun k {x} ⟨hxB, hxK, hxQ⟩ => by
    have hp : (phase f x - δ, phase g x) ∈ Q k ∩ ball (0 : ℝ × ℝ) (r / 2) := ⟨hxQ, hball.2 hxB⟩
    have key := mem_iff_mem_of_isPreconnected hP
      ((hQ k).isPreconnected.image (fun p => D.place (D.foot x) (p.1 + δ, p.2))
        (D.continuous_place.comp (continuous_const.prodMk
          ((continuous_fst.add continuous_const).prodMk continuous_snd))).continuousOn)
      (by rintro _ ⟨p, hp, rfl⟩; exact hmemZ k hxK hp)
      (a := x) (b := D.place (D.foot x) ((q k).1 + δ, (q k).2))
      ⟨_, hp, by simp only [sub_add_cancel]; exact D.place_foot⟩
      ⟨q k, hq k, rfl⟩
    exact key.trans ⟨fun h => ⟨hxK, h⟩, fun h => h.2⟩
  have hK' : ∀ k, IsCrossingPart f g (K' k) := fun k => by
    refine ⟨fun c hc => (hK k).subset hc.1, ?_⟩
    let F : (Subtype.val ⁻¹' K k : Set (crossingSet f g)) → Z :=
      fun c => ⟨_, hmemZ k c.2 (hq k)⟩
    have hF : Continuous F := (D.continuous_place.comp
      ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const)).subtype_mk _
    rw [show (Subtype.val ⁻¹' K' k : Set (crossingSet f g)) =
        Subtype.val '' (F ⁻¹' (Subtype.val ⁻¹' P)) from Set.ext fun c =>
      ⟨fun hc => ⟨⟨c, hc.1⟩, hc.2, rfl⟩, fun ⟨d, hd, hdc⟩ => hdc ▸ ⟨d.2, hd⟩⟩]
    exact ⟨(hK k).isClopen.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
        (hP.isClosed.preimage hF),
      (hK k).isClopen.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (hP.isOpen.preimage hF)⟩
  choose c hc using fun k => (hK' k).exists_hasEulerChar D hfg.contMDiff_left hfg.contMDiff_right
  -- the arcs in a part of the box
  have hsub : ∀ k, ∀ {H : Set N}, boxPart D δ (K' k) (Q k) ∩ H ⊆ boxPart D δ (K k) (Q k) :=
    fun k _ x hx => ⟨hx.1.1, hx.1.2.1.1, hx.1.2.2⟩
  have hsum : ∀ (H : Set N) (R : Set (ℝ × ℝ)),
      (∀ x ∈ B, x ∈ H ↔ (phase f x - δ, phase g x) ∈ R) → ∀ n : ι → ℤ,
      (∀ k, HasEulerChar (↥(K' k) × ↥(Q k ∩ R ∩ ball (0 : ℝ × ℝ) (r / 2))) (n k)) →
      HasEulerChar ↥(P ∩ (B ∩ H)) (∑ k, n k) := by
    intro H R hR n hn
    refine hasEulerChar_iUnion_of_isClosed (fun k => boxPart D δ (K' k) (Q k) ∩ H) ?_ (fun k => ?_)
      (fun k l hkl => (hd k l hkl).mono (hsub k) (hsub l)) n fun k => ?_
    · ext x
      constructor
      · rintro ⟨hx, hxB, hxH⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hZ.subset ⟨hPZ hx, hxB⟩)
        exact mem_iUnion.2 ⟨k, ⟨hxB, (hiff k hk).1 hx, hk.2.2⟩, hxH⟩
      · intro hx
        obtain ⟨k, ⟨hxB, hxK, hxQ⟩, hxH⟩ := mem_iUnion.1 hx
        exact ⟨(hiff k ⟨hxB, hxK.1, hxQ⟩).2 hxK, hxB, hxH⟩
    · set W := ↥(P ∩ (B ∩ H))
      have hbox : ∀ x : W, (x : N) ∈ crossingBox f g r :=
        fun x => mem_crossingBox_of_shiftBox D hδ x.2.2.1
      have hfoot : Continuous fun x : W => D.foot (x : N) := continuous_iff_continuousAt.2 fun x =>
        ((D.continuousOn_foot x (hbox x)).continuousAt
          ((Circle.isOpen_crossingBox f g r).mem_nhds (hbox x))).comp
            continuous_subtype_val.continuousAt
      have hτ : Continuous fun x : W => (phase f (x : N) - δ, phase g (x : N)) :=
        continuous_iff_continuousAt.2 fun x => ContinuousAt.comp
          (g := fun y => (phase f y - δ, phase g y))
          (((Circle.continuousAt_phase f.continuous (D.abs_lt_half (hbox x).1)).sub
            continuousAt_const).prodMk
            (Circle.continuousAt_phase g.continuous (D.abs_lt_half (hbox x).2)))
          continuous_subtype_val.continuousAt
      rw [show (Subtype.val ⁻¹' (boxPart D δ (K' k) (Q k) ∩ H) : Set W) =
          (fun x : W => D.foot (x : N)) ⁻¹' K' k ∩
            (fun x : W => (phase f (x : N) - δ, phase g (x : N))) ⁻¹' Q k from Set.ext fun x =>
        ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩, fun h => ⟨⟨x.2.2.1, h.1, h.2⟩, x.2.2.2⟩⟩]
      exact ((hK' k).isClosed.preimage hfoot).inter ((hQc k).preimage hτ)
    · rw [show boxPart D δ (K' k) (Q k) ∩ H = boxPart D δ (K' k) (Q k ∩ R) from Set.ext fun x =>
        ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, (hR x h.1.1).1 h.2⟩,
          fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, (hR x h.1).2 h.2.2.2⟩⟩]
      exact hasEulerChar_boxPart D hδ (hK' k).subset (hn k)
  refine ⟨∑ k, c k, ?_, ?_⟩
  · have h := hsum univ univ (fun _ _ => iff_of_true trivial trivial) c fun k => by
      rw [inter_univ]
      exact ((hQ k).hasEulerChar (hc k)).1
    rwa [inter_univ] at h
  · rw [Finset.mul_sum]
    refine hsum (hole f g δ w) {p | w < ‖p‖} (fun x _ => ?_) (fun k => 2 * c k) fun k =>
      ((hQ k).hasEulerChar (hc k)).2
    simp only [hole, mem_ofPred_eq, Prod.norm_def, Real.norm_eq_abs, lt_max_iff, not_and_or,
      not_le]

end Manifold3.JunkSwap

end
