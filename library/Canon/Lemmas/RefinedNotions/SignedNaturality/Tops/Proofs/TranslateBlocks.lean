/-
A block of families of circles with a small translate of one of them.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.GuardFaces
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.MoveChain
import Canon.Lemmas.FloerAnalysis.Diagram.AddFamilyAdmissible
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.TippedFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.TopDegree

/-!
# Blocks with a translate

A small translate of a family of an admissible multi-diagram keeps it admissible, when points off
its bands see all regions.  So a block together with a translate of one of its families is a block.

## Main results

* `RefinedNotions.SignedNaturality.isAdmissible_addTranslate`: admissible multi-diagrams.
* `RefinedNotions.SignedNaturality.isBlock_addTranslate`: blocks.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy Manifold3
open FurtherTheory.FloerNaturality hiding IsBlock
open FurtherProofs.FloerNaturality

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {M : MultiDiagram N} {j : Fin N} {G : Fin M.d → ℝ × ℝ → M.Surface} {u : ℝ × ℝ}
  (hM : IsMarkedTranslate M j G u) (h : M.IsFurtherFamily (bandCurve G u))
include hM

/-- **A small translate** of one of its families keeps a multi-diagram admissible. -/
theorem isAdmissible_addTranslate (hadm : M.IsAdmissible) : (M.addFamily h).IsAdmissible := by
  obtain ⟨hj, hu, hu0, Q, hw, hG, hQ⟩ := hM
  have hsys := hG.isBandSystem
  refine isAdmissible_of_nonneg fun φ hφ hpos => ?_
  obtain ⟨c, ψ, hψ, hval⟩ := M.exists_periodic_add_bandWeight (i₀ := j)
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (hw hp')⟩
    (fun m s => by rw [hj, hG.bandCurve_exp (by simp)]; simp [wave]) hu h hφ
  have hsub := (iUnion_circleSet_addFamily (h := h)).symm.subset
  set Γ := ⋃ i, ⋃ c, range (M.curve i c)
  -- points off the bands see that the first summand vanishes
  have hψ0 : ∀ p ∉ Γ, ψ p = 0 := by
    have hψc : ContinuousOn ψ Γᶜ := (hψ.isSplit j).continuousOn.mono (compl_subset_compl.2
      (union_subset (subset_iUnion (fun a => circleSet (M.curve a)) j)
        (iUnion₂_subset fun a _ => subset_iUnion (fun a => circleSet (M.curve a)) a)))
    have hψp : ∀ p ∉ Γ, 0 ≤ ψ p := fun p hp => by
      obtain ⟨z, hz, hzp⟩ := hQ p hp
      have hzΓ := connectedComponentIn_subset _ _ hzp
      have hzoff : z ∉ ⋃ i, ⋃ c, range ((M.addFamily h).curve i c) := by
        rw [iUnion_circleSet_addFamily]
        rintro (hm | hm)
        · exact hzΓ hm
        · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
          rw [hG.range_bandCurve] at hk
          obtain ⟨t, rfl⟩ := hk
          exact hG.notMem k (t, _) ((abs_wave_le u t).trans_lt hu) hz
      have h0 := hval z hzoff
      rw [Finset.sum_eq_zero fun k _ => by
        rw [bandWeight, dif_neg, mul_zero]
        rintro ⟨q, hq, rfl⟩
        exact hG.notMem k q (abs_lt.2 hq.2) hz, add_zero] at h0
      rw [eq_of_continuousOn_of_isPreconnected hψc isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) (mem_connectedComponentIn hp) hzp, ← h0]
      exact hpos z hzoff
    intro p hp
    by_contra hne
    obtain ⟨-, q, hq, hlt⟩ := hadm ψ hψ ⟨p, hp, hne⟩
    exact (hψp q hq).not_gt hlt
  -- each chain takes both signs
  have hc : ∀ k, c k = 0 := fun k => by
    have key : ∀ t z, |z| < 1 → G k (t, z) ∉ ⋃ i, ⋃ c, range ((M.addFamily h).curve i c) →
        0 ≤ c k * graphWeight (wave u t) z := fun t z hz hoff => by
      have h0 := hpos _ hoff
      rwa [hval _ hoff, hψ0 _ fun hm => hoff (hsub (.inl hm)), zero_add,
        Finset.sum_eq_single k (fun l _ hl => by
          rw [hsys.bandWeight_apply_of_ne hl ⟨mem_univ _, abs_lt.1 hz⟩, mul_zero])
          (fun hk => absurd (Finset.mem_univ k) hk),
        hsys.bandWeight_apply (periodic_wave u) ⟨mem_univ _, abs_lt.1 hz⟩] at h0
    obtain ⟨⟨t, z, hz, h₁, h₂⟩, t', z', hz', h₁', h₂'⟩ :=
      exists_between_waves (D := M.addFamily h) hG (v := 0) (v' := u) (by simp) (by simpa using hu)
        hu0.symm k
    have hw0 : ∀ t, wave (0 : ℝ × ℝ) t = 0 := fun t => by simp [wave]
    rw [hw0, sub_zero, sub_zero] at h₂ h₂'
    have a₁ := key t z hz h₁
    have a₂ := key t' z' hz' h₁'
    rw [h₂] at a₁
    rw [h₂'] at a₂
    omega
  intro p hp
  rw [hval p hp, hψ0 p fun hm => hp (hsub (.inl hm))]
  simp [hc]

/-- **A block with a small translate** of one of its families is a block. -/
theorem isBlock_addTranslate (hB : IsBlock M) : IsBlock (M.addFamily h) := by
  have hs := fun c => (isDiagramFamily_iff_isSystem (D := (M.addFamily h).pair j.castSucc
    (Fin.last N) (Fin.castSucc_ne_last j)) hB.k_eq).1 (isDiagramFamily_curve (M.addFamily h)
      (Fin.castSucc_ne_last j) c)
  refine ⟨hB.k_eq, isAdmissible_addTranslate hM h hB.isAdmissible, ?_⟩
  obtain ⟨hj, hu, -, Q, hw, hG, -⟩ := hM
  have hiso := isSmoothCircleIsotopy_mono (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (v' := u)
    (by simp) hu) hw
  have key : ∀ a, MOV.SystemsJoined (range M.w) ((M.addFamily h).curve a) (M.curve j) := fun a => by
    cases a using Fin.lastCases with
    | last =>
      have h₁ := hs (Fin.last N)
      have h₂ := hs j.castSucc
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h₁ h₂ ⊢
      exact .single ⟨h₁, h₂, .inl (hj ▸ MOV.isSmoothCircleIsotopy_symm hiso)⟩
    | cast a =>
      simp only [Fin.snoc_castSucc]
      exact hB.joined a j
  exact fun a b => (key a).trans (key b).symm

end RefinedNotions.SignedNaturality
