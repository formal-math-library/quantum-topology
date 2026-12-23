/-
The five relators of the stated skein module of the bigon under relabelling of the right edge.
-/
import Canon.Lemmas.Skein.BigonRightEnds

/-!
# Relabelling the right edge of the bigon and the defining relations

Replacing the word of states on the right edge of a stated tangle of the bigon is compatible
with the five pictures that define the stated skein module.

* A skein triple and a union with a trivial loop do not touch the ends: the tangles involved
  have the same word on the right edge, and relabelling them by one word gives a skein triple,
  respectively a union with a trivial loop.
* A trivial arc and an exchange of states happen at two consecutive ends on one edge.  At the
  left edge nothing changes on the right edge.  At the right edge the two ends are two
  consecutive letters of the word, inserted at a place `k`, and relabelling by a word with two
  letters inserted at the place `k` gives the same picture with these two letters as states.

## Main statements

* `Skein.Bigon.IsRightRelabel.isSkeinTriple`, `Skein.Bigon.IsRightRelabel.eq_of_isSkeinTriple`
* `Skein.Bigon.IsRightRelabel.isTrivialLoopUnion`
* `Skein.Bigon.IsRightRelabel.isTrivialArcUnion`
* `Skein.Bigon.IsRightRelabel.isStateExchange`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### The ends of a tangle with two more ends -/

section AddEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {X : Set S} {L : Type*} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- **The ends of a tangle whose states are those of another tangle and two more ends.**  If the
states of a labelled boundary tangle are those of another one together with the images of the
two standard ends, which do not meet the other tangle, then there is a bijection of the ends of
its rectangles with the two standard ends and the ends of the rectangles of the other tangle
that keeps the end segments and the labels. -/
theorem IsTangleParam.exists_addEquiv_of_bandEnds_eq (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hinj : InjOn ψ standardHalfDisc) (hf : Continuous f)
    (hU : Disjoint (Prod.map ψ f '' upperEnd) (bandSystemSet c a))
    (hV : Disjoint (Prod.map ψ f '' lowerEnd) (bandSystemSet c a))
    {σ : Fin m → Bool → L} {σ' : Fin m' → Bool → L} {μ ν : L}
    (hσ' : bandEnds a' σ' =
      addEnds (bandEnds a σ) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν) :
    ∃ g : Fin (m + 1) × Bool ≃ Fin m' × Bool,
      endSegment a' (g (0, false)) = Prod.map ψ f '' upperEnd ∧
      endSegment a' (g (0, true)) = Prod.map ψ f '' lowerEnd ∧
      (∀ k b, endSegment a' (g (k.succ, b)) = endSegment a (k, b)) ∧
      σ' (g (0, false)).1 (g (0, false)).2 = μ ∧ σ' (g (0, true)).1 (g (0, true)).2 = ν ∧
      ∀ k b, σ' (g (k.succ, b)).1 (g (k.succ, b)).2 = σ k b := by
  have hE : ⋃ e, endSegment a' e =
      Prod.map ψ f '' upperEnd ∪ Prod.map ψ f '' lowerEnd ∪ ⋃ e, endSegment a e := by
    rw [h'.iUnion_endSegment, ← h'.setOf_exists_mem_bandEnds σ', hσ', setOf_exists_mem_addEnds,
      h.setOf_exists_mem_bandEnds σ, h.iUnion_endSegment]
  obtain ⟨g, hgU, hgV, hgk⟩ := h.exists_addEquiv h' (isConnected_image_upperEnd hf)
    (isClosed_image_upperEnd hf) (isConnected_image_lowerEnd hf) (isClosed_image_lowerEnd hf)
    (disjoint_image_upperEnd_lowerEnd hinj) hU hV hE
  refine ⟨g, hgU, hgV, hgk, ?_, ?_, fun k b => ?_⟩
  · exact h'.label_eq_of_mem_addEnds hσ' (hgU ▸ mem_image_upperEnd)
      (Or.inl (Or.inr ⟨mem_image_upperEnd, rfl⟩))
  · exact h'.label_eq_of_mem_addEnds hσ' (hgV ▸ mem_image_lowerEnd)
      (Or.inr ⟨mem_image_lowerEnd, rfl⟩)
  · exact h'.label_eq_of_mem_addEnds hσ' (hgk k b ▸ endMid_mem a (k, b))
      (Or.inl (Or.inl (mem_bandEnds_iff.2 ⟨(k, b), rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩)))

end AddEnds

namespace Bigon

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- A chart of the bigon at a boundary point carries the boundary line of the half-plane into
one edge: the images of its points have the first coordinate of the image of the origin. -/
theorem fst_halfPlanePt_eq (hψ : IsOrientedHalfDisc orientation ψ) (b : ℝ) :
    ((ψ (halfPlanePt 0 b)).1 : ℝ) = ((ψ 0).1 : ℝ) := by
  have hb : ψ (halfPlanePt 0 b) ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (hψ.2.2.2 _).2 (by rw [halfPlanePt_val_zero, max_self])
  have h0 : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
  have hcc := hψ.connectedComponentIn_eq b
  rw [connectedComponentIn_boundary_strip hb, connectedComponentIn_boundary_strip h0] at hcc
  exact (Set.ext_iff.1 hcc (ψ (halfPlanePt 0 b))).1 rfl

/-- **Two more ends on the left edge.**  If the states of a tangle of the bigon are those of
another tangle and two more ends on the left edge, then the two tangles have the same word on
the right edge, and relabelling both by one word gives states that differ by the same two
ends. -/
theorem rightWord_addEnds_left
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    (hψ : IsOrientedHalfDisc orientation ψ) (hf : IsHeightChange f)
    (hU : Disjoint (Prod.map ψ f '' upperEnd) (bandSystemSet c a))
    (hV : Disjoint (Prod.map ψ f '' lowerEnd) (bandSystemSet c a))
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ} {u l : ℤˣ}
    (hσ' : bandEnds a' σ' =
      addEnds (bandEnds a σ) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) u l)
    (h0 : ((ψ 0).1 : ℝ) = 0) :
    rightWord a' σ' = rightWord a σ ∧ ∀ s : List ℤˣ, bandEnds a' (relabelRight a' σ' s) =
      addEnds (bandEnds a (relabelRight a σ s)) (Prod.map ψ f '' upperEnd)
        (Prod.map ψ f '' lowerEnd) u l := by
  obtain ⟨g, hgU, hgV, hgk, hlu, hll, hlk⟩ :=
    h.exists_addEquiv_of_bandEnds_eq h' hψ.2.2.1 hf.1.continuous hU hV hσ'
  have hnU : ¬ IsRightEnd a' (g (0, false)) := by
    unfold IsRightEnd
    rw [← h'.fst_eq_of_mem_endSegment (hgU ▸ mem_image_upperEnd :
      (ψ (halfPlanePt 0 (-1)), f 1) ∈ endSegment a' (g (0, false))), fst_halfPlanePt_eq hψ, h0]
    norm_num
  have hnV : ¬ IsRightEnd a' (g (0, true)) := by
    unfold IsRightEnd
    rw [← h'.fst_eq_of_mem_endSegment (hgV ▸ mem_image_lowerEnd :
      (ψ (halfPlanePt 0 1), f 0) ∈ endSegment a' (g (0, true))), fst_halfPlanePt_eq hψ, h0]
    norm_num
  have hinj : Function.Injective fun e : Fin m × Bool => g (e.1.succ, e.2) := by
    intro e e' hee
    have := g.injective hee
    exact Prod.ext (Fin.succ_injective _ (Prod.mk.inj this).1) (Prod.mk.inj this).2
  have hL : rightEnds a' = (rightEnds a).map fun e => g (e.1.succ, e.2) := by
    refine rightEnds_eq_map h h' (fun e => hgk e.1 e.2) fun e' he' => ?_
    obtain ⟨⟨i, b⟩, rfl⟩ := g.surjective e'
    induction i using Fin.cases with
    | zero =>
      cases b
      · exact absurd he' hnU
      · exact absurd he' hnV
    | succ k => exact ⟨(k, b), rfl⟩
  refine ⟨?_, fun s => ?_⟩
  · unfold rightWord
    rw [hL, List.map_map]
    exact List.map_congr_left fun e _ => hlk e.1 e.2
  · refine bandEnds_eq_addEnds_of_equiv g hgU hgV hgk ?_ ?_ fun k b => ?_
    · rw [relabelRight_of_not_isRightEnd σ' s hnU, hlu]
    · rw [relabelRight_of_not_isRightEnd σ' s hnV, hll]
    · exact relabelRight_map h' (fun e => hgk e.1 e.2) hinj hL (fun e => hlk e.1 e.2) s (k, b)

/-- **Two more consecutive ends on the right edge.**  If the states of a tangle of the bigon are
those of another tangle and two more ends on the right edge, the higher one with the state `u`
and the lower one with the state `l`, with no end of the other tangle between them, then the
word of the first on the right edge is that of the other with `l, u` inserted at a place `k`,
and relabelling the first by a word `s` with `b', b` inserted at the place `k` gives the states
of the other relabelled by `s` together with the two ends with the states `b` and `b'`. -/
theorem rightWord_addEnds_right
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    (hψ : IsOrientedHalfDisc orientation ψ) (hf : IsHeightChange f)
    (hU : Disjoint (Prod.map ψ f '' upperEnd) (bandSystemSet c a))
    (hV : Disjoint (Prod.map ψ f '' lowerEnd) (bandSystemSet c a))
    (hno : NoEndBetween ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (bandSystemSet c a) (ψ 0)
      (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd))
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ} {u l : ℤˣ}
    (hσ' : bandEnds a' σ' =
      addEnds (bandEnds a σ) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) u l)
    (h1 : ((ψ 0).1 : ℝ) = 1) :
    ∃ k ≤ (rightWord a σ).length,
      rightWord a' σ' = (rightWord a σ).take k ++ l :: u :: (rightWord a σ).drop k ∧
      ∀ (s : List ℤˣ) (b b' : ℤˣ), s.length = (rightWord a σ).length →
        bandEnds a' (relabelRight a' σ' (s.take k ++ b' :: b :: s.drop k)) =
          addEnds (bandEnds a (relabelRight a σ s)) (Prod.map ψ f '' upperEnd)
            (Prod.map ψ f '' lowerEnd) b b' := by
  obtain ⟨g, hgU, hgV, hgk, hlu, hll, hlk⟩ :=
    h.exists_addEquiv_of_bandEnds_eq h' hψ.2.2.1 hf.1.continuous hU hV hσ'
  have hf01 : f 0 < f 1 := strictMono_of_deriv_pos hf.2 zero_lt_one
  have hpU : (ψ (halfPlanePt 0 (-1)), f 1) ∈ endSegment a' (g (0, false)) :=
    hgU ▸ mem_image_upperEnd
  have hpV : (ψ (halfPlanePt 0 1), f 0) ∈ endSegment a' (g (0, true)) :=
    hgV ▸ mem_image_lowerEnd
  have hrU : IsRightEnd a' (g (0, false)) := by
    unfold IsRightEnd
    rw [← h'.fst_eq_of_mem_endSegment hpU, fst_halfPlanePt_eq hψ, h1]
  have hrV : IsRightEnd a' (g (0, true)) := by
    unfold IsRightEnd
    rw [← h'.fst_eq_of_mem_endSegment hpV, fst_halfPlanePt_eq hψ, h1]
  have hne : g (0, true) ≠ g (0, false) := fun e => by simpa using g.injective e
  have hgv : ∀ e : Fin m × Bool, g (e.1.succ, e.2) ≠ g (0, true) := fun e he =>
    Fin.succ_ne_zero e.1 (congrArg Prod.fst (g.injective he))
  have hgu : ∀ e : Fin m × Bool, g (e.1.succ, e.2) ≠ g (0, false) := fun e he =>
    Fin.succ_ne_zero e.1 (congrArg Prod.fst (g.injective he))
  have hinj : Function.Injective fun e : Fin m × Bool => g (e.1.succ, e.2) := by
    intro e e' hee
    have := g.injective hee
    exact Prod.ext (Fin.succ_injective _ (Prod.mk.inj this).1) (Prod.mk.inj this).2
  have hvu : endHeight a' (g (0, true)) < endHeight a' (g (0, false)) :=
    (h'.snd_lt_snd_iff_of_connectedComponentIn_eq hne (hrV.connectedComponentIn_eq hrU)
      hpV hpU).1 hf01
  have hψ0 : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
  have hbetween : ∀ e, IsRightEnd a e →
      endHeight a' (g (e.1.succ, e.2)) < endHeight a' (g (0, true)) ∨
        endHeight a' (g (0, false)) < endHeight a' (g (e.1.succ, e.2)) := by
    intro e he
    have hmid : a e.1 (endParam e.2, 0) ∈ endSegment a' (g (e.1.succ, e.2)) :=
      hgk e.1 e.2 ▸ endMid_mem a e
    have hr' : IsRightEnd a' (g (e.1.succ, e.2)) :=
      (isRightEnd_iff_of_endSegment_eq h' (hgk e.1 e.2)).2 he
    have hbd : (a e.1 (endParam e.2, 0)).1 ∈
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      (mem_boundary_strip_iff _).2 (Or.inr he)
    have hcc : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (a e.1 (endParam e.2, 0)).1 =
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (ψ 0) := by
      rw [connectedComponentIn_boundary_strip hbd, connectedComponentIn_boundary_strip hψ0, h1,
        show ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 from he]
    have hnot : endHeight a e ∉ Icc (f 0) (f 1) :=
      hno _ (h.endSegment_subset e (endMid_mem a e)).1 hbd hcc _ mem_image_lowerEnd _
        mem_image_upperEnd
    rcases lt_or_ge (endHeight a e) (f 0) with hlt | hge
    · exact Or.inl ((h'.snd_lt_snd_iff_of_connectedComponentIn_eq (hgv e)
        (hr'.connectedComponentIn_eq hrV) hmid hpV).1 hlt)
    · have hlt : f 1 < endHeight a e := not_le.1 fun hle => hnot ⟨hge, hle⟩
      exact Or.inr ((h'.snd_lt_snd_iff_of_connectedComponentIn_eq (hgu e).symm
        (hrU.connectedComponentIn_eq hr') hpU hmid).1 hlt)
  obtain ⟨k, hk, hL⟩ := exists_rightEnds_eq_insert h h'
    (g := fun e : Fin m × Bool => g (e.1.succ, e.2)) (fun e => hgk e.1 e.2) hrV hrU
    (fun e' _ => by
      obtain ⟨⟨i, b⟩, rfl⟩ := g.surjective e'
      induction i using Fin.cases with
      | zero =>
        cases b
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      | succ j => exact Or.inr (Or.inr ⟨(j, b), rfl⟩)) hvu hbetween
  have hk' : k ≤ (rightWord a σ).length := by
    unfold rightWord
    rwa [List.length_map]
  refine ⟨k, hk', ?_, fun s b b' hs => ?_⟩
  · unfold rightWord
    rw [hL, List.map_append, List.map_cons, List.map_cons, List.map_map, List.map_map, hll, hlu,
      ← List.map_take, ← List.map_drop]
    congr 1
    · exact List.map_congr_left fun e _ => hlk e.1 e.2
    · congr 2
      exact List.map_congr_left fun e _ => hlk e.1 e.2
  · obtain ⟨r1, r2, r3⟩ := relabelRight_insert h' (fun e => hgk e.1 e.2) hinj hgv hgu hne hk hL
      (fun e => hlk e.1 e.2) (hs ▸ hk' : k ≤ s.length) b b'
    exact bandEnds_eq_addEnds_of_equiv g hgU hgV hgk r3 r2 fun j b₀ => r1 (j, b₀)

/-! ### Skein triples and trivial loops -/

/-- Skein triples are relabelled to skein triples: if the three tangles of a skein triple are
relabelled on the right edge by one word, the three relabelled tangles form a skein triple. -/
theorem IsRightRelabel.isSkeinTriple
    {Tp TA TB Tp' TA' TB' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    {μ s : List ℤˣ} (h : StatedTangle.IsSkeinTriple orientation Tp TA TB)
    (hp : IsRightRelabel Tp Tp' μ s) :
    IsRightRelabel TA TA' μ s → IsRightRelabel TB TB' μ s →
      StatedTangle.IsSkeinTriple orientation Tp' TA' TB' := by
  intro hA hB
  obtain ⟨φ, hφ, ⟨n, m, c, a, hpar, hBp, hover, hunder⟩, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨np, mp, cp, ap, σp, hparp, hTp, -, -, hTp'⟩ := hp
  obtain ⟨nA, mA, cA, aA, σA, hparA, hTA, -, -, hTA'⟩ := hA
  obtain ⟨nB, mB, cB, aB, σB, hparB, hTB, -, -, hTB'⟩ := hB
  have e1 : Tp'.1.1 = Tp.1.1 := by rw [hTp', hTp]
  have e2 : TA'.1.1 = TA.1.1 := by rw [hTA', hTA]
  have e3 : TB'.1.1 = TB.1.1 := by rw [hTB', hTB]
  have s1 : Tp'.1.2 = TA'.1.2 := by
    rw [hTp', hTA']
    exact (bandEnds_relabelRight_eq_of_bandEnds_eq hparp hparA
      ((congrArg Prod.snd hTp).symm.trans (h6.trans (congrArg Prod.snd hTA))) s).symm
  have s2 : Tp'.1.2 = TB'.1.2 := by
    rw [hTp', hTB']
    exact (bandEnds_relabelRight_eq_of_bandEnds_eq hparp hparB
      ((congrArg Prod.snd hTp).symm.trans (h7.trans (congrArg Prod.snd hTB))) s).symm
  refine ⟨φ, hφ, ⟨n, m, c, a, hpar, e1.trans hBp, hover, hunder⟩, ?_⟩
  rw [e1, e2, e3]
  exact ⟨h1, h2, h3, h4, h5, s1, s2⟩

/-- The three tangles of a skein triple have the same word on the right edge. -/
theorem IsRightRelabel.eq_of_isSkeinTriple
    {Tp TA TB Tp' TA' TB' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    {μp μA μB sp sA sB : List ℤˣ} (h : StatedTangle.IsSkeinTriple orientation Tp TA TB)
    (hp : IsRightRelabel Tp Tp' μp sp) (hA : IsRightRelabel TA TA' μA sA)
    (hB : IsRightRelabel TB TB' μB sB) : μp = μA ∧ μp = μB := by
  obtain ⟨φ, -, -, -, -, -, -, -, h6, h7⟩ := h
  obtain ⟨np, mp, cp, ap, σp, hparp, hTp, rfl, -, -⟩ := hp
  obtain ⟨nA, mA, cA, aA, σA, hparA, hTA, rfl, -, -⟩ := hA
  obtain ⟨nB, mB, cB, aB, σB, hparB, hTB, rfl, -, -⟩ := hB
  exact ⟨(rightWord_eq_of_bandEnds_eq hparp hparA
      ((congrArg Prod.snd hTp).symm.trans (h6.trans (congrArg Prod.snd hTA)))).symm,
    (rightWord_eq_of_bandEnds_eq hparp hparB
      ((congrArg Prod.snd hTp).symm.trans (h7.trans (congrArg Prod.snd hTB)))).symm⟩

/-- A tangle and its union with a trivial loop have the same word on the right edge, and
relabelling both by one word gives a tangle and its union with the same loop. -/
theorem IsRightRelabel.isTrivialLoopUnion
    {T T' T₁ T₁' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    {μ μ' s s' : List ℤˣ} (h : StatedTangle.IsTrivialLoopUnion orientation T T')
    (hT : IsRightRelabel T T₁ μ s) (hT' : IsRightRelabel T' T₁' μ' s') :
    μ = μ' ∧ (s = s' → StatedTangle.IsTrivialLoopUnion orientation T₁ T₁') := by
  obtain ⟨φ, hφ, hdisj, hB', he'⟩ := h
  obtain ⟨n, m, c, a, σ, hpar, hTeq, rfl, -, hT₁⟩ := hT
  obtain ⟨n', m', c', a', σ', hpar', hTeq', rfl, -, hT₁'⟩ := hT'
  have hσ : bandEnds a σ = bandEnds a' σ' :=
    (congrArg Prod.snd hTeq).symm.trans (he'.symm.trans (congrArg Prod.snd hTeq'))
  refine ⟨(rightWord_eq_of_bandEnds_eq hpar hpar' hσ).symm, ?_⟩
  rintro rfl
  have e1 : T₁.1.1 = T.1.1 := by rw [hT₁, hTeq]
  have e1' : T₁'.1.1 = T'.1.1 := by rw [hT₁', hTeq']
  refine ⟨φ, hφ, e1 ▸ hdisj, ?_, ?_⟩
  · rw [e1', e1, hB']
  · rw [hT₁', hT₁]
    exact bandEnds_relabelRight_eq_of_bandEnds_eq hpar hpar' hσ s

/-! ### Trivial arcs -/

/-- A trivial arc, higher end `u`, lower end `l`.  Either it is at the left edge: the words on
the right edge agree and the relabelled tangles differ by the same arc; or it is at the right
edge: the word of `T'` is that of `T` with `l, u` inserted at a place `k`, and the tangle `T'`
relabelled by `s` with `b', b` inserted at `k` is the tangle `T` relabelled by `s` together with
a trivial arc with the states `b` (higher end) and `b'` (lower end). -/
theorem IsRightRelabel.isTrivialArcUnion
    {T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)} {u l : ℤˣ}
    {μ μ' : List ℤˣ} (h : StatedTangle.IsTrivialArcUnion orientation u l T T')
    {T₀ T₀' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : IsRightRelabel T T₀ μ μ) (hT' : IsRightRelabel T' T₀' μ' μ') :
    (μ' = μ ∧ ∀ (s : List ℤˣ) T₁ T₁', IsRightRelabel T T₁ μ s → IsRightRelabel T' T₁' μ s →
        StatedTangle.IsTrivialArcUnion orientation u l T₁ T₁') ∨
      ∃ k ≤ μ.length, μ' = μ.take k ++ l :: u :: μ.drop k ∧
        ∀ (s : List ℤˣ) (b b' : ℤˣ) T₁ T₁', IsRightRelabel T T₁ μ s →
          IsRightRelabel T' T₁' μ' (s.take k ++ b' :: b :: s.drop k) →
          StatedTangle.IsTrivialArcUnion orientation b b' T₁ T₁' := by
  obtain ⟨ψ, f, hψ, hf, hdisj, hno, hB', he'⟩ := h
  obtain ⟨n, m, c, a, σ, hpar, hTeq, rfl, -, -⟩ := hT
  obtain ⟨n', m', c', a', σ', hpar', hTeq', rfl, -, -⟩ := hT'
  have hB : T.1.1 = bandSystemSet c a := congrArg Prod.fst hTeq
  have he : T.1.2 = bandEnds a σ := congrArg Prod.snd hTeq
  have hU : Disjoint (Prod.map ψ f '' upperEnd) (bandSystemSet c a) :=
    hB ▸ hdisj.mono_left (image_mono upperEnd_subset_standardHalfBall)
  have hV : Disjoint (Prod.map ψ f '' lowerEnd) (bandSystemSet c a) :=
    hB ▸ hdisj.mono_left (image_mono lowerEnd_subset_standardHalfBall)
  have he'' : T'.1.2 = bandEnds a' σ' := congrArg Prod.snd hTeq'
  have hσ' : bandEnds a' σ' = addEnds (bandEnds a σ) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) u l := by
    rw [← he'', he', he]
  -- two relabelled tangles whose states differ by the two ends differ by the arc
  have key : ∀ (s s' : List ℤˣ) (b b' : ℤˣ)
      (T₁ T₁' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)),
      IsRightRelabel T T₁ (rightWord a σ) s → IsRightRelabel T' T₁' (rightWord a' σ') s' →
      bandEnds a' (relabelRight a' σ' s') = addEnds (bandEnds a (relabelRight a σ s))
        (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) b b' →
      StatedTangle.IsTrivialArcUnion orientation b b' T₁ T₁' := by
    intro s s' b b' T₁ T₁' h₁ h₁' hst
    obtain ⟨-, -, hT₁⟩ := (isRightRelabel_iff hpar hTeq).1 h₁
    obtain ⟨-, -, hT₁'⟩ := (isRightRelabel_iff hpar' hTeq').1 h₁'
    have e1 : T₁.1.1 = T.1.1 := by rw [hT₁, hTeq]
    have e1' : T₁'.1.1 = T'.1.1 := by rw [hT₁', hTeq']
    refine ⟨ψ, f, hψ, hf, e1 ▸ hdisj, e1 ▸ hno, ?_, ?_⟩
    · rw [e1', e1, hB']
    · rw [hT₁', hT₁]
      exact hst
  rcases (mem_boundary_strip_iff (ψ 0)).1 ((hψ.2.2.2 0).2 rfl) with h0 | h1
  · obtain ⟨hw, hst⟩ := rightWord_addEnds_left hpar hpar' hψ hf hU hV hσ' h0
    exact Or.inl ⟨hw, fun s T₁ T₁' h₁ h₁' => key s s u l T₁ T₁' h₁ (hw ▸ h₁') (hst s)⟩
  · obtain ⟨k, hk, hw, hst⟩ :=
      rightWord_addEnds_right hpar hpar' hψ hf hU hV (hB ▸ hno) hσ' h1
    exact Or.inr ⟨k, hk, hw, fun s b b' T₁ T₁' h₁ h₁' => key s _ b b' T₁ T₁' h₁ h₁'
      (hst s b b' ((isRightRelabel_iff hpar hTeq).1 h₁).2.1)⟩

/-! ### Exchanges of states -/

/-- A state exchange, `T₁` with the states `u` (higher end) and `l` (lower end) on the two
strands, `T₂` with these exchanged, `T₃` with the cap.  Either it is at the left edge: the three
tangles have the same word on the right edge, and relabelling keeps the exchange; or it is at
the right edge: the word of `T₁` is that of `T₃` with `l, u` inserted at a place `k`, the tangle
`T₂` is `T₁` relabelled by the word of `T₃` with `u, l` inserted at `k`, and relabelling `T₁` by
`s` with `b', b` inserted at `k`, `T₁` by `s` with `b, b'` inserted and `T₃` by `s` gives a
state exchange for `b`, `b'`. -/
theorem IsRightRelabel.isStateExchange
    {T₁ T₂ T₃ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)} {u l : ℤˣ}
    {μ₁ μ₃ : List ℤˣ} (h : StatedTangle.IsStateExchange orientation u l T₁ T₂ T₃)
    {T₁₀ T₃₀ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (h₁ : IsRightRelabel T₁ T₁₀ μ₁ μ₁) (h₃ : IsRightRelabel T₃ T₃₀ μ₃ μ₃) :
    (μ₁ = μ₃ ∧ IsRightRelabel T₂ T₂ μ₁ μ₁ ∧
        ∀ (s : List ℤˣ) T₁' T₂' T₃', IsRightRelabel T₁ T₁' μ₁ s →
          IsRightRelabel T₂ T₂' μ₁ s → IsRightRelabel T₃ T₃' μ₃ s →
          StatedTangle.IsStateExchange orientation u l T₁' T₂' T₃') ∨
      ∃ k ≤ μ₃.length, μ₁ = μ₃.take k ++ l :: u :: μ₃.drop k ∧
        IsRightRelabel T₁ T₂ μ₁ (μ₃.take k ++ u :: l :: μ₃.drop k) ∧
        ∀ (s : List ℤˣ) (b b' : ℤˣ) T₁' T₂' T₃',
          IsRightRelabel T₁ T₁' μ₁ (s.take k ++ b' :: b :: s.drop k) →
          IsRightRelabel T₁ T₂' μ₁ (s.take k ++ b :: b' :: s.drop k) →
          IsRightRelabel T₃ T₃' μ₃ s →
          StatedTangle.IsStateExchange orientation b b' T₁' T₂' T₃' := by
  obtain ⟨ψ, f, hψ, hf, h1B, h3B, hout, hB21, hno, he1, he2⟩ := h
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, hpar₁, hT₁, rfl, -, -⟩ := h₁
  obtain ⟨n₃, m₃, c₃, a₃, σ₃, hpar₃, hT₃, rfl, -, -⟩ := h₃
  have hB₃ : T₃.1.1 = bandSystemSet c₃ a₃ := congrArg Prod.fst hT₃
  have he₃ : T₃.1.2 = bandEnds a₃ σ₃ := congrArg Prod.snd hT₃
  have hB₁ : T₁.1.1 = bandSystemSet c₁ a₁ := congrArg Prod.fst hT₁
  -- the two ends do not meet the third tangle
  have hU : Disjoint (Prod.map ψ f '' upperEnd) (bandSystemSet c₃ a₃) := by
    rw [← hB₃, image_upperEnd, Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact notMem_of_inter_eq_image_endCap hψ.2.2.1 h3B (by norm_num)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hV : Disjoint (Prod.map ψ f '' lowerEnd) (bandSystemSet c₃ a₃) := by
    rw [← hB₃, image_lowerEnd, Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact notMem_of_inter_eq_image_endCap hψ.2.2.1 h3B (by norm_num)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the second tangle in the parametrisation of the first
  obtain ⟨σ₂, he₂⟩ := T₂.exists_labels_of_bands_eq hpar₁ (hB21.trans hB₁)
  have hT₂ : T₂.1 = (bandSystemSet c₁ a₁, bandEnds a₁ σ₂) := Prod.ext (hB21.trans hB₁) he₂
  have he₁ : T₁.1.2 = bandEnds a₁ σ₁ := congrArg Prod.snd hT₁
  have hσ1 : bandEnds a₁ σ₁ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) u l := by
    rw [← he₁, he1, he₃]
  have hσ2 : bandEnds a₁ σ₂ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) l u := by
    rw [← he₂, he2, he₃]
  -- three tangles with the bands of the three given ones and states that differ by the two ends
  have key : ∀ (b b' : ℤˣ) (e₁ e₂ e₃ : ℤˣ → Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ))
      (T₁' T₂' T₃' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)),
      T₁'.1 = (bandSystemSet c₁ a₁, e₁) → T₂'.1 = (bandSystemSet c₁ a₁, e₂) →
      T₃'.1 = (bandSystemSet c₃ a₃, e₃) →
      e₁ = addEnds e₃ (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) b b' →
      e₂ = addEnds e₃ (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) b' b →
      StatedTangle.IsStateExchange orientation b b' T₁' T₂' T₃' := by
    intro b b' e₁ e₂ e₃ T₁' T₂' T₃' hT₁' hT₂' hT₃' hst1 hst2
    have e1 : T₁'.1.1 = T₁.1.1 := by rw [hT₁', hT₁]
    have e2 : T₂'.1.1 = T₁'.1.1 := by rw [hT₂', hT₁']
    have e3 : T₃'.1.1 = T₃.1.1 := by rw [hT₃', hT₃]
    refine ⟨ψ, f, hψ, hf, ?_, ?_, ?_, e2, e3 ▸ hno, ?_, ?_⟩
    · rw [e1]
      exact h1B
    · rw [e3]
      exact h3B
    · rw [e1, e3]
      exact hout
    · rw [hT₁', hT₃']
      exact hst1
    · rw [hT₂', hT₃']
      exact hst2
  rcases (mem_boundary_strip_iff (ψ 0)).1 ((hψ.2.2.2 0).2 rfl) with h0 | h1
  · obtain ⟨hw₁, hst₁⟩ := rightWord_addEnds_left hpar₃ hpar₁ hψ hf hU hV hσ1 h0
    obtain ⟨hw₂, hst₂⟩ := rightWord_addEnds_left hpar₃ hpar₁ hψ hf hU hV hσ2 h0
    refine Or.inl ⟨hw₁, (isRightRelabel_iff hpar₁ hT₂).2 ⟨hw₁.trans hw₂.symm, rfl, ?_⟩,
      fun s T₁' T₂' T₃' h₁' h₂' h₃' => ?_⟩
    · rw [hw₁, ← hw₂, relabelRight_rightWord]
      exact hT₂
    · exact key u l _ _ _ T₁' T₂' T₃' ((isRightRelabel_iff hpar₁ hT₁).1 h₁').2.2
        ((isRightRelabel_iff hpar₁ hT₂).1 h₂').2.2 ((isRightRelabel_iff hpar₃ hT₃).1 h₃').2.2
        (hst₁ s) (hst₂ s)
  · obtain ⟨k, hk, hw, hst⟩ :=
      rightWord_addEnds_right hpar₃ hpar₁ hψ hf hU hV (hB₃ ▸ hno) hσ1 h1
    refine Or.inr ⟨k, hk, hw, (isRightRelabel_iff hpar₁ hT₁).2 ⟨rfl, ?_, ?_⟩,
      fun s b b' T₁' T₂' T₃' h₁' h₂' h₃' => ?_⟩
    · rw [hw]
      simp
    · rw [hst (rightWord a₃ σ₃) l u rfl, relabelRight_rightWord, ← hσ2]
      exact hT₂
    · have hs : s.length = (rightWord a₃ σ₃).length :=
        ((isRightRelabel_iff hpar₃ hT₃).1 h₃').2.1
      exact key b b' _ _ _ T₁' T₂' T₃' ((isRightRelabel_iff hpar₁ hT₁).1 h₁').2.2
        ((isRightRelabel_iff hpar₁ hT₁).1 h₂').2.2 ((isRightRelabel_iff hpar₃ hT₃).1 h₃').2.2
        (hst s b b' hs) (hst s b' b hs)

end Bigon

end Skein
