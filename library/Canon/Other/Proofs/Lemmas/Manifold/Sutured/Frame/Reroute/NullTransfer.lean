import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.NullOffBands
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Classes
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Counts

/-!
# Classes that vanish off the discs of index zero after a rerouting

With a single component the discs of index zero are the old ones, except that the disc, if it is
one, is replaced by that component. The two cut off what is swept, so the class of the new one has a
lift off the old one, and a class that vanishes off the new discs of index zero vanishes off the
old.

## Main results

* `Canon.Sutured.Frame.Smoothed.isNullOffBands_of_frame`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {F : Frame O P} {b : N → ℝ} {s : ℝ} {D B G X : Set N}

/-- A map vanishes off the discs of index zero just when its class has a lift there. -/
private theorem isNullOffBands_iff (F : Frame O P) {φ : N → ℂ} (hn : ∀ x ∈ P.side, ‖φ x‖ = 1) :
    F.IsNullOffBands φ ↔ HasLiftOn (sheetClass φ) (P.side \ ⋃₀ (F.freeDiscs \ F.posDiscs)) :=
  exists_congr fun _ => and_congr_right fun _ => forall₂_congr fun x hx => by
    rw [Circle.ext_iff, coe_sheetClass (hn x hx.1), Circle.coe_exp]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [T2Space N] in
/-- A disc of index zero is one that reaches no core and crosses at most twice. -/
private theorem mem_zeroDiscs (F : Frame O P) {E : Set N} :
    E ∈ F.freeDiscs \ F.posDiscs ↔ E ∈ F.discs ∧
      (¬ ∃ i, (E ∩ {y | F.core i y = 0}).Nonempty) ∧ ¬ 2 < (E ∩ P.sutures).ncard :=
  ⟨fun he => ⟨he.1.1, fun hm => he.1.2 ⟨he.1.1, hm⟩, fun h2 => he.2 ⟨he.1, h2⟩⟩,
    fun he => ⟨⟨he.1, fun hq => he.2.1 hq.2⟩, fun h2 => he.2.2 h2.2⟩⟩

/-- With a single component what vanishes off the new discs of index zero vanishes off the old. -/
theorem Smoothed.isNullOffBands_of_frame (σ : F.Smoothed b s D B G X)
    (h : F.IsReroute b s D B G X) (h1 : connectedComponentIn (B ∪ G) '' (B ∪ G) = {B ∪ G})
    {φ : N → ℂ} (hφ : Continuous φ) (hn : ∀ x ∈ P.side, ‖φ x‖ = 1)
    (hl : (σ.frame h).IsNullOffBands φ) : F.IsNullOffBands φ := by
  rw [F.isNullOffBands_iff hn]
  replace hl := ((σ.frame h).isNullOffBands_iff hn).1 hl
  set p : Set N → Prop := fun E =>
    (¬ ∃ i, (E ∩ {y | F.core i y = 0}).Nonempty) ∧ ¬ 2 < (E ∩ P.sutures).ncard
  have hp : ∀ E, p (σ.shift '' E) ↔ p E := fun E =>
    and_congr (not_congr (σ.meets_iff E)) (by rw [← σ.inter_sutures])
  have hpD : p (B ∪ G) → p D := fun hq => by
    refine ⟨fun hm => hq.1 ?_, ?_⟩
    · obtain ⟨C, hC, hm'⟩ := h.bottom_unique.1.2 hm
      rw [h1, mem_singleton_iff] at hC
      exact hC ▸ hm'
    · rw [h.ncard_crossings, h1, finsum_mem_singleton]
      exact hq.2
  set E₀ : Set N := σ.shift ⁻¹' (B ∪ G)
  -- the new discs of index zero are old ones or the new component
  have hnew : ∀ E ∈ (σ.frame h).freeDiscs \ (σ.frame h).posDiscs,
      E ∈ (F.freeDiscs \ F.posDiscs) \ {D} ∨ (E = E₀ ∧ D ∈ F.freeDiscs \ F.posDiscs) := by
    intro E hE
    obtain ⟨hEd, hEp⟩ := ((σ.frame h).mem_zeroDiscs).1 hE
    change p E at hEp
    rcases (σ.image_discs h p).subset ⟨E, ⟨hEd, (hp E).2 hEp⟩, rfl⟩ with ⟨⟨hC, hne⟩, hC'⟩ | hC
    · have hfix : σ.shift '' E = E := by
        ext y
        constructor
        · intro hy
          obtain ⟨x, hx, rfl⟩ := hy
          have hy' : σ.shift x ∈ discSet P F.core F.disc \ D :=
            ⟨F.subset_discSet hC (mem_image_of_mem _ hx), fun hD => hne
              ((F.eq_of_mem_discs hC (mem_image_of_mem _ hx)).symm.trans
                (F.eq_of_mem_discs h.mem_discs hD))⟩
          rw [σ.shift.injective ((σ.shift_discs _).2 hy')]
          exact hx
        · intro hy
          have hy' : σ.shift y ∈ discSet P F.core F.disc \ D :=
            ⟨F.subset_discSet hC (mem_image_of_mem _ hy), fun hD => hne
              ((F.eq_of_mem_discs hC (mem_image_of_mem _ hy)).symm.trans
                (F.eq_of_mem_discs h.mem_discs hD))⟩
          exact ⟨y, hy, σ.shift.injective ((σ.shift_discs _).2 hy')⟩
      exact .inl ⟨F.mem_zeroDiscs.2 ⟨hfix ▸ hC, hEp⟩, fun he => hne (hfix.trans he)⟩
    · have hC0 : σ.shift '' E = B ∪ G := mem_singleton_iff.1 (h1.subset hC.1)
      refine .inr ⟨?_, F.mem_zeroDiscs.2 ⟨h.mem_discs, hpD (hC0 ▸ hC.2)⟩⟩
      show E = σ.shift ⁻¹' (B ∪ G)
      rw [← hC0, σ.shift.injective.preimage_image]
  by_cases hex : ∃ E ∈ (σ.frame h).freeDiscs \ (σ.frame h).posDiscs,
      E ∉ F.freeDiscs \ F.posDiscs
  · obtain ⟨E, hE, hEn⟩ := hex
    obtain ⟨rfl, hD⟩ := (hnew E hE).resolve_left fun h' => hEn h'.1
    set Z' := (σ.frame h).freeDiscs \ (σ.frame h).posDiscs
    obtain ⟨Q, ψ, hQ, hψ, hψD, hψ1, hψe⟩ := (σ.frame h).exists_germSheet hE.1
    have hl' : HasLiftOn (sheetClass φ) (P.side \ (⋃₀ (Z' \ {E₀}) ∪ E₀)) := hl.mono
      fun x hx => ⟨hx.1, fun ⟨C, hC, hxC⟩ => hx.2 (by
        by_cases e : C = E₀
        exacts [.inr (e ▸ hxC), .inl ⟨C, ⟨hC, e⟩, hxC⟩])⟩
    have hA : HasLiftOn (sheetClass ψ) (P.side \ D) := by
      have hs' : -s = 1 ∨ -s = -1 := by rcases h.sign_eq with rfl | rfl <;> norm_num
      refine hasLiftOn_sheetClass_of_side hψ.contMDiff.continuous
        (fun x hx => hψ.norm_eq_one x (show 0 ≤ Q.height x by rw [hQ]; exact hx)) hs' sdiff_subset
        (Y := σ.shift ⁻¹' X) (fun z hz h0 => ?_) (fun z hz h0 => ?_)
      · have hT : σ.shift z ∉ D \ B ∪ G := fun hm => hm.elim
          (fun hd => hz.2 ((σ.shift_discs z).1.1 hd.1))
          fun hG => h0 ((hψ1 z hz.1).2 (Or.inr hG))
        filter_upwards [σ.shift.continuous.continuousAt.eventually (h.eventually_swept _
          ((σ.shift_keeps z).1.2 hz.1) hT)] with y hy hys
        exact hy ((σ.shift_keeps y).1.2 hys)
      · have hT : σ.shift z ∈ B ∪ G := (hψ1 z hz.1).1 h0
        have hTB : σ.shift z ∉ B := fun hB => hz.2 ((σ.shift_discs z).1.1 (h.subset_disc hB))
        filter_upwards [σ.swept_iff z ⟨hT.resolve_left hTB, hTB⟩, hψe z hT] with y hy he hys
        rw [mem_preimage, hy hys, he, show (σ.frame h).disc y = σ.disc y from rfl, neg_mul,
          neg_nonneg]
    refine ((σ.frame h).hasLiftOn_across (𝔅 := Z' \ {E₀})
      (sdiff_subset.trans sdiff_subset) hE.1 (fun h' => h'.2 rfl)
      hQ hψ hψD (continuousOn_sheetClass hφ.continuousOn hn) hl' hA).mono fun x hx =>
        ⟨⟨hx.1, ?_⟩, hx.1, fun hxD => hx.2 ⟨D, hD, hxD⟩⟩
    rintro ⟨C, hC, hxC⟩
    rcases hnew C hC.1 with h' | h'
    exacts [hx.2 ⟨C, h'.1, hxC⟩, hC.2 h'.1]
  · push Not at hex
    exact hl.mono fun x hx => ⟨hx.1, fun ⟨C, hC, hxC⟩ => hx.2 ⟨C, hex C hC, hxC⟩⟩

end Canon.Sutured.Frame

end
