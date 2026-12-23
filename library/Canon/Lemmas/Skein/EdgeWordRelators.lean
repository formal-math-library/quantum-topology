/-
The five relators of the stated skein module of a surface under relabelling of a boundary edge.
-/
import Canon.Lemmas.Skein.BigonRightRelators
import Canon.Lemmas.Skein.EdgeWord

/-!
# Relabelling a boundary edge and the defining relations

Let `C` be a boundary edge of an oriented surface `S`, a connected component of its boundary.
Replacing the word of states over `C` of a stated tangle of `S` is compatible with the five
pictures that define the stated skein module.

* A skein triple and a union with a trivial loop do not touch the ends: the tangles involved
  have the same word over `C`, and relabelling them by one word gives a skein triple,
  respectively a union with a trivial loop.
* A trivial arc and an exchange of states happen at two consecutive ends on one boundary edge.
  At another edge nothing changes over `C`.  At the edge `C` the two ends are two consecutive
  letters of the word, inserted at a place `k`, and relabelling by a word with two letters
  inserted at the place `k` gives the same picture with these two letters as states.

This is the form for any surface and any boundary edge of
`Canon/Lemmas/Skein/BigonRightRelators.lean`.

## Main statements

* `Skein.StatedTangle.IsRelabelAt.isSkeinTriple`,
  `Skein.StatedTangle.IsRelabelAt.eq_of_isSkeinTriple`
* `Skein.StatedTangle.IsRelabelAt.isTrivialLoopUnion`
* `Skein.StatedTangle.IsRelabelAt.isTrivialArcUnion`
* `Skein.StatedTangle.IsRelabelAt.isStateExchange`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {C : Set S}
  {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
  {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A chart of the surface at a boundary point carries the boundary line of the half-plane into
one boundary edge: its points lie over the edge `C` together with the image of the origin. -/
theorem IsOrientedHalfDisc.halfPlanePt_mem_iff
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (hψ : IsOrientedHalfDisc o ψ) (b : ℝ) : ψ (halfPlanePt 0 b) ∈ C ↔ ψ 0 ∈ C := by
  have hb : ψ (halfPlanePt 0 b) ∈ I.boundary S :=
    (hψ.2.2.2 _).2 (by rw [halfPlanePt_val_zero, max_self])
  have h0 : ψ 0 ∈ I.boundary S := (hψ.2.2.2 0).2 rfl
  have hcc := hψ.connectedComponentIn_eq b
  constructor
  · intro h
    have hmem : ψ 0 ∈ connectedComponentIn (I.boundary S) (ψ (halfPlanePt 0 b)) := by
      rw [hcc]
      exact mem_connectedComponentIn h0
    rwa [(hC _ h).2] at hmem
  · intro h
    have hmem : ψ (halfPlanePt 0 b) ∈ connectedComponentIn (I.boundary S) (ψ 0) := by
      rw [← hcc]
      exact mem_connectedComponentIn hb
    rwa [(hC _ h).2] at hmem

omit [FiniteDimensional ℝ E] in
/-- **Two more ends at another edge.**  If the states of a tangle of the surface are those of
another tangle and two more ends that are not over the boundary edge `C`, then the two tangles
have the same word over `C`, and relabelling both by one word gives states that differ by the
same two ends. -/
theorem edgeWord_addEnds_of_notMem
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (h : IsTangleParam I (I.boundary S) c a) (h' : IsTangleParam I (I.boundary S) c' a')
    (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    (hU : Disjoint (Prod.map ψ f '' upperEnd) (bandSystemSet c a))
    (hV : Disjoint (Prod.map ψ f '' lowerEnd) (bandSystemSet c a))
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ} {u l : ℤˣ}
    (hσ' : bandEnds a' σ' =
      addEnds (bandEnds a σ) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) u l)
    (h0 : ψ 0 ∉ C) :
    edgeWord C a' σ' = edgeWord C a σ ∧ ∀ s : List ℤˣ, bandEnds a' (relabelAt C a' σ' s) =
      addEnds (bandEnds a (relabelAt C a σ s)) (Prod.map ψ f '' upperEnd)
        (Prod.map ψ f '' lowerEnd) u l := by
  obtain ⟨g, hgU, hgV, hgk, hlu, hll, hlk⟩ :=
    h.exists_addEquiv_of_bandEnds_eq h' hψ.2.2.1 hf.1.continuous hU hV hσ'
  have hnU : ¬ IsEdgeEnd C a' (g (0, false)) := by
    unfold IsEdgeEnd
    rw [← h'.fst_eq_of_mem_endSegment (hgU ▸ mem_image_upperEnd :
      (ψ (halfPlanePt 0 (-1)), f 1) ∈ endSegment a' (g (0, false)))]
    exact fun hmem => h0 ((hψ.halfPlanePt_mem_iff hC _).1 hmem)
  have hnV : ¬ IsEdgeEnd C a' (g (0, true)) := by
    unfold IsEdgeEnd
    rw [← h'.fst_eq_of_mem_endSegment (hgV ▸ mem_image_lowerEnd :
      (ψ (halfPlanePt 0 1), f 0) ∈ endSegment a' (g (0, true)))]
    exact fun hmem => h0 ((hψ.halfPlanePt_mem_iff hC _).1 hmem)
  have hinj : Function.Injective fun e : Fin m × Bool => g (e.1.succ, e.2) := by
    intro e e' hee
    have := g.injective hee
    exact Prod.ext (Fin.succ_injective _ (Prod.mk.inj this).1) (Prod.mk.inj this).2
  have hL : edgeEndList C a' = (edgeEndList C a).map fun e => g (e.1.succ, e.2) := by
    refine edgeEndList_eq_map hC h h' (fun e => hgk e.1 e.2) fun e' he' => ?_
    obtain ⟨⟨i, b⟩, rfl⟩ := g.surjective e'
    induction i using Fin.cases with
    | zero =>
      cases b
      · exact absurd he' hnU
      · exact absurd he' hnV
    | succ k => exact ⟨(k, b), rfl⟩
  refine ⟨?_, fun s => ?_⟩
  · unfold edgeWord
    rw [hL, List.map_map]
    exact List.map_congr_left fun e _ => hlk e.1 e.2
  · refine bandEnds_eq_addEnds_of_equiv g hgU hgV hgk ?_ ?_ fun k b => ?_
    · rw [relabelAt_of_not_isEdgeEnd σ' s hnU, hlu]
    · rw [relabelAt_of_not_isEdgeEnd σ' s hnV, hll]
    · exact relabelAt_map h' (fun e => hgk e.1 e.2) hinj hL (fun e => hlk e.1 e.2) s (k, b)

omit [FiniteDimensional ℝ E] in
/-- **Two more consecutive ends over the edge.**  If the states of a tangle of the surface are
those of another tangle and two more ends over the boundary edge `C`, the higher one with the
state `u` and the lower one with the state `l`, with no end of the other tangle between them,
then the word of the first over `C` is that of the other with `l, u` inserted at a place `k`,
and relabelling the first by a word `s` with `b', b` inserted at the place `k` gives the states
of the other relabelled by `s` together with the two ends with the states `b` and `b'`. -/
theorem edgeWord_addEnds_of_mem
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (h : IsTangleParam I (I.boundary S) c a) (h' : IsTangleParam I (I.boundary S) c' a')
    (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    (hU : Disjoint (Prod.map ψ f '' upperEnd) (bandSystemSet c a))
    (hV : Disjoint (Prod.map ψ f '' lowerEnd) (bandSystemSet c a))
    (hno : NoEndBetween I (bandSystemSet c a) (ψ 0)
      (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd))
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ} {u l : ℤˣ}
    (hσ' : bandEnds a' σ' =
      addEnds (bandEnds a σ) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) u l)
    (h1 : ψ 0 ∈ C) :
    ∃ k ≤ (edgeWord C a σ).length,
      edgeWord C a' σ' = (edgeWord C a σ).take k ++ l :: u :: (edgeWord C a σ).drop k ∧
      ∀ (s : List ℤˣ) (b b' : ℤˣ), s.length = (edgeWord C a σ).length →
        bandEnds a' (relabelAt C a' σ' (s.take k ++ b' :: b :: s.drop k)) =
          addEnds (bandEnds a (relabelAt C a σ s)) (Prod.map ψ f '' upperEnd)
            (Prod.map ψ f '' lowerEnd) b b' := by
  obtain ⟨g, hgU, hgV, hgk, hlu, hll, hlk⟩ :=
    h.exists_addEquiv_of_bandEnds_eq h' hψ.2.2.1 hf.1.continuous hU hV hσ'
  have hf01 : f 0 < f 1 := strictMono_of_deriv_pos hf.2 zero_lt_one
  have hpU : (ψ (halfPlanePt 0 (-1)), f 1) ∈ endSegment a' (g (0, false)) :=
    hgU ▸ mem_image_upperEnd
  have hpV : (ψ (halfPlanePt 0 1), f 0) ∈ endSegment a' (g (0, true)) :=
    hgV ▸ mem_image_lowerEnd
  have hrU : IsEdgeEnd C a' (g (0, false)) := by
    unfold IsEdgeEnd
    rw [← h'.fst_eq_of_mem_endSegment hpU]
    exact (hψ.halfPlanePt_mem_iff hC _).2 h1
  have hrV : IsEdgeEnd C a' (g (0, true)) := by
    unfold IsEdgeEnd
    rw [← h'.fst_eq_of_mem_endSegment hpV]
    exact (hψ.halfPlanePt_mem_iff hC _).2 h1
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
    (h'.snd_lt_snd_iff_of_connectedComponentIn_eq hne (hrV.connectedComponentIn_eq hC hrU)
      hpV hpU).1 hf01
  have hbetween : ∀ e, IsEdgeEnd C a e →
      endHeight a' (g (e.1.succ, e.2)) < endHeight a' (g (0, true)) ∨
        endHeight a' (g (0, false)) < endHeight a' (g (e.1.succ, e.2)) := by
    intro e he
    have hmid : a e.1 (endParam e.2, 0) ∈ endSegment a' (g (e.1.succ, e.2)) :=
      hgk e.1 e.2 ▸ endMid_mem a e
    have hr' : IsEdgeEnd C a' (g (e.1.succ, e.2)) :=
      (isEdgeEnd_iff_of_endSegment_eq h' (hgk e.1 e.2)).2 he
    have hbd : (a e.1 (endParam e.2, 0)).1 ∈ I.boundary S := (hC _ he).1
    have hcc : connectedComponentIn (I.boundary S) (a e.1 (endParam e.2, 0)).1 =
        connectedComponentIn (I.boundary S) (ψ 0) := (hC _ he).2.trans (hC _ h1).2.symm
    have hnot : endHeight a e ∉ Icc (f 0) (f 1) :=
      hno _ (h.endSegment_subset e (endMid_mem a e)).1 hbd hcc _ mem_image_lowerEnd _
        mem_image_upperEnd
    rcases lt_or_ge (endHeight a e) (f 0) with hlt | hge
    · exact Or.inl ((h'.snd_lt_snd_iff_of_connectedComponentIn_eq (hgv e)
        (hr'.connectedComponentIn_eq hC hrV) hmid hpV).1 hlt)
    · have hlt : f 1 < endHeight a e := not_le.1 fun hle => hnot ⟨hge, hle⟩
      exact Or.inr ((h'.snd_lt_snd_iff_of_connectedComponentIn_eq (hgu e).symm
        (hrU.connectedComponentIn_eq hC hr') hpU hmid).1 hlt)
  obtain ⟨k, hk, hL⟩ := exists_edgeEndList_eq_insert hC h h'
    (g := fun e : Fin m × Bool => g (e.1.succ, e.2)) (fun e => hgk e.1 e.2) hrV hrU
    (fun e' _ => by
      obtain ⟨⟨i, b⟩, rfl⟩ := g.surjective e'
      induction i using Fin.cases with
      | zero =>
        cases b
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      | succ j => exact Or.inr (Or.inr ⟨(j, b), rfl⟩)) hvu hbetween
  have hk' : k ≤ (edgeWord C a σ).length := by
    unfold edgeWord
    rwa [List.length_map]
  refine ⟨k, hk', ?_, fun s b b' hs => ?_⟩
  · unfold edgeWord
    rw [hL, List.map_append, List.map_cons, List.map_cons, List.map_map, List.map_map, hll, hlu,
      ← List.map_take, ← List.map_drop]
    congr 1
    · exact List.map_congr_left fun e _ => hlk e.1 e.2
    · congr 2
      exact List.map_congr_left fun e _ => hlk e.1 e.2
  · obtain ⟨r1, r2, r3⟩ := relabelAt_insert h' (fun e => hgk e.1 e.2) hinj hgv hgu hne hk hL
      (fun e => hlk e.1 e.2) (hs ▸ hk' : k ≤ s.length) b b'
    exact bandEnds_eq_addEnds_of_equiv g hgU hgV hgk r3 r2 fun j b₀ => r1 (j, b₀)

/-! ### Skein triples and trivial loops -/

/-- Skein triples are relabelled to skein triples: if the three tangles of a skein triple are
relabelled over the boundary edge `C` by one word, the three relabelled tangles form a skein
triple. -/
theorem StatedTangle.IsRelabelAt.isSkeinTriple
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    {Tp TA TB Tp' TA' TB' : StatedSurfaceTangle I S} {μ s : List ℤˣ}
    (h : StatedTangle.IsSkeinTriple o Tp TA TB) (hp : StatedTangle.IsRelabelAt C Tp Tp' μ s) :
    StatedTangle.IsRelabelAt C TA TA' μ s → StatedTangle.IsRelabelAt C TB TB' μ s →
      StatedTangle.IsSkeinTriple o Tp' TA' TB' := by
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
    exact (bandEnds_relabelAt_eq_of_bandEnds_eq hC hparp hparA
      ((congrArg Prod.snd hTp).symm.trans (h6.trans (congrArg Prod.snd hTA))) s).symm
  have s2 : Tp'.1.2 = TB'.1.2 := by
    rw [hTp', hTB']
    exact (bandEnds_relabelAt_eq_of_bandEnds_eq hC hparp hparB
      ((congrArg Prod.snd hTp).symm.trans (h7.trans (congrArg Prod.snd hTB))) s).symm
  refine ⟨φ, hφ, ⟨n, m, c, a, hpar, e1.trans hBp, hover, hunder⟩, ?_⟩
  rw [e1, e2, e3]
  exact ⟨h1, h2, h3, h4, h5, s1, s2⟩

/-- The three tangles of a skein triple have the same word over a boundary edge. -/
theorem StatedTangle.IsRelabelAt.eq_of_isSkeinTriple
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    {Tp TA TB Tp' TA' TB' : StatedSurfaceTangle I S} {μp μA μB sp sA sB : List ℤˣ}
    (h : StatedTangle.IsSkeinTriple o Tp TA TB) (hp : StatedTangle.IsRelabelAt C Tp Tp' μp sp)
    (hA : StatedTangle.IsRelabelAt C TA TA' μA sA)
    (hB : StatedTangle.IsRelabelAt C TB TB' μB sB) : μp = μA ∧ μp = μB := by
  obtain ⟨φ, -, -, -, -, -, -, -, h6, h7⟩ := h
  obtain ⟨np, mp, cp, ap, σp, hparp, hTp, rfl, -, -⟩ := hp
  obtain ⟨nA, mA, cA, aA, σA, hparA, hTA, rfl, -, -⟩ := hA
  obtain ⟨nB, mB, cB, aB, σB, hparB, hTB, rfl, -, -⟩ := hB
  exact ⟨(edgeWord_eq_of_bandEnds_eq hC hparp hparA
      ((congrArg Prod.snd hTp).symm.trans (h6.trans (congrArg Prod.snd hTA)))).symm,
    (edgeWord_eq_of_bandEnds_eq hC hparp hparB
      ((congrArg Prod.snd hTp).symm.trans (h7.trans (congrArg Prod.snd hTB)))).symm⟩

/-- A tangle and its union with a trivial loop have the same word over a boundary edge, and
relabelling both by one word gives a tangle and its union with the same loop. -/
theorem StatedTangle.IsRelabelAt.isTrivialLoopUnion
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    {T T' T₁ T₁' : StatedSurfaceTangle I S} {μ μ' s s' : List ℤˣ}
    (h : StatedTangle.IsTrivialLoopUnion o T T') (hT : StatedTangle.IsRelabelAt C T T₁ μ s)
    (hT' : StatedTangle.IsRelabelAt C T' T₁' μ' s') :
    μ = μ' ∧ (s = s' → StatedTangle.IsTrivialLoopUnion o T₁ T₁') := by
  obtain ⟨φ, hφ, hdisj, hB', he'⟩ := h
  obtain ⟨n, m, c, a, σ, hpar, hTeq, rfl, -, hT₁⟩ := hT
  obtain ⟨n', m', c', a', σ', hpar', hTeq', rfl, -, hT₁'⟩ := hT'
  have hσ : bandEnds a σ = bandEnds a' σ' :=
    (congrArg Prod.snd hTeq).symm.trans (he'.symm.trans (congrArg Prod.snd hTeq'))
  refine ⟨(edgeWord_eq_of_bandEnds_eq hC hpar hpar' hσ).symm, ?_⟩
  rintro rfl
  have e1 : T₁.1.1 = T.1.1 := by rw [hT₁, hTeq]
  have e1' : T₁'.1.1 = T'.1.1 := by rw [hT₁', hTeq']
  refine ⟨φ, hφ, e1 ▸ hdisj, ?_, ?_⟩
  · rw [e1', e1, hB']
  · rw [hT₁', hT₁]
    exact bandEnds_relabelAt_eq_of_bandEnds_eq hC hpar hpar' hσ s

/-! ### Trivial arcs -/

omit [FiniteDimensional ℝ E] in
/-- A trivial arc, higher end `u`, lower end `l`.  Either it is at another edge: the words over
the boundary edge `C` agree and the relabelled tangles differ by the same arc; or it is at the
edge `C`: the word of `T'` is that of `T` with `l, u` inserted at a place `k`, and the tangle
`T'` relabelled by `s` with `b', b` inserted at `k` is the tangle `T` relabelled by `s` together
with a trivial arc with the states `b` (higher end) and `b'` (lower end). -/
theorem StatedTangle.IsRelabelAt.isTrivialArcUnion
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    {T T' : StatedSurfaceTangle I S} {u l : ℤˣ} {μ μ' : List ℤˣ}
    (h : StatedTangle.IsTrivialArcUnion o u l T T') {T₀ T₀' : StatedSurfaceTangle I S}
    (hT : StatedTangle.IsRelabelAt C T T₀ μ μ) (hT' : StatedTangle.IsRelabelAt C T' T₀' μ' μ') :
    (μ' = μ ∧ ∀ (s : List ℤˣ) (T₁ T₁' : StatedSurfaceTangle I S),
        StatedTangle.IsRelabelAt C T T₁ μ s → StatedTangle.IsRelabelAt C T' T₁' μ s →
        StatedTangle.IsTrivialArcUnion o u l T₁ T₁') ∨
      ∃ k ≤ μ.length, μ' = μ.take k ++ l :: u :: μ.drop k ∧
        ∀ (s : List ℤˣ) (b b' : ℤˣ) (T₁ T₁' : StatedSurfaceTangle I S),
          StatedTangle.IsRelabelAt C T T₁ μ s →
          StatedTangle.IsRelabelAt C T' T₁' μ' (s.take k ++ b' :: b :: s.drop k) →
          StatedTangle.IsTrivialArcUnion o b b' T₁ T₁' := by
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
  have key : ∀ (s s' : List ℤˣ) (b b' : ℤˣ) (T₁ T₁' : StatedSurfaceTangle I S),
      StatedTangle.IsRelabelAt C T T₁ (edgeWord C a σ) s →
      StatedTangle.IsRelabelAt C T' T₁' (edgeWord C a' σ') s' →
      bandEnds a' (relabelAt C a' σ' s') = addEnds (bandEnds a (relabelAt C a σ s))
        (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) b b' →
      StatedTangle.IsTrivialArcUnion o b b' T₁ T₁' := by
    intro s s' b b' T₁ T₁' h₁ h₁' hst
    obtain ⟨-, -, hT₁⟩ := (StatedTangle.isRelabelAt_iff hC hpar hTeq).1 h₁
    obtain ⟨-, -, hT₁'⟩ := (StatedTangle.isRelabelAt_iff hC hpar' hTeq').1 h₁'
    have e1 : T₁.1.1 = T.1.1 := by rw [hT₁, hTeq]
    have e1' : T₁'.1.1 = T'.1.1 := by rw [hT₁', hTeq']
    refine ⟨ψ, f, hψ, hf, e1 ▸ hdisj, e1 ▸ hno, ?_, ?_⟩
    · rw [e1', e1, hB']
    · rw [hT₁', hT₁]
      exact hst
  by_cases h1 : ψ 0 ∈ C
  · obtain ⟨k, hk, hw, hst⟩ :=
      edgeWord_addEnds_of_mem hC hpar hpar' hψ hf hU hV (hB ▸ hno) hσ' h1
    exact Or.inr ⟨k, hk, hw, fun s b b' T₁ T₁' h₁ h₁' => key s _ b b' T₁ T₁' h₁ h₁'
      (hst s b b' ((StatedTangle.isRelabelAt_iff hC hpar hTeq).1 h₁).2.1)⟩
  · obtain ⟨hw, hst⟩ := edgeWord_addEnds_of_notMem hC hpar hpar' hψ hf hU hV hσ' h1
    exact Or.inl ⟨hw, fun s T₁ T₁' h₁ h₁' => key s s u l T₁ T₁' h₁ (hw ▸ h₁') (hst s)⟩

/-! ### Exchanges of states -/

omit [FiniteDimensional ℝ E] in
/-- A state exchange, `T₁` with the states `u` (higher end) and `l` (lower end) on the two
strands, `T₂` with these exchanged, `T₃` with the cap.  Either it is at another edge: the three
tangles have the same word over the boundary edge `C`, and relabelling keeps the exchange; or it
is at the edge `C`: the word of `T₁` is that of `T₃` with `l, u` inserted at a place `k`, the
tangle `T₂` is `T₁` relabelled by the word of `T₃` with `u, l` inserted at `k`, and relabelling
`T₁` by `s` with `b', b` inserted at `k`, `T₁` by `s` with `b, b'` inserted and `T₃` by `s` gives
a state exchange for `b`, `b'`. -/
theorem StatedTangle.IsRelabelAt.isStateExchange
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    {T₁ T₂ T₃ : StatedSurfaceTangle I S} {u l : ℤˣ} {μ₁ μ₃ : List ℤˣ}
    (h : StatedTangle.IsStateExchange o u l T₁ T₂ T₃) {T₁₀ T₃₀ : StatedSurfaceTangle I S}
    (h₁ : StatedTangle.IsRelabelAt C T₁ T₁₀ μ₁ μ₁)
    (h₃ : StatedTangle.IsRelabelAt C T₃ T₃₀ μ₃ μ₃) :
    (μ₁ = μ₃ ∧ StatedTangle.IsRelabelAt C T₂ T₂ μ₁ μ₁ ∧
        ∀ (s : List ℤˣ) (T₁' T₂' T₃' : StatedSurfaceTangle I S),
          StatedTangle.IsRelabelAt C T₁ T₁' μ₁ s → StatedTangle.IsRelabelAt C T₂ T₂' μ₁ s →
          StatedTangle.IsRelabelAt C T₃ T₃' μ₃ s →
          StatedTangle.IsStateExchange o u l T₁' T₂' T₃') ∨
      ∃ k ≤ μ₃.length, μ₁ = μ₃.take k ++ l :: u :: μ₃.drop k ∧
        StatedTangle.IsRelabelAt C T₁ T₂ μ₁ (μ₃.take k ++ u :: l :: μ₃.drop k) ∧
        ∀ (s : List ℤˣ) (b b' : ℤˣ) (T₁' T₂' T₃' : StatedSurfaceTangle I S),
          StatedTangle.IsRelabelAt C T₁ T₁' μ₁ (s.take k ++ b' :: b :: s.drop k) →
          StatedTangle.IsRelabelAt C T₁ T₂' μ₁ (s.take k ++ b :: b' :: s.drop k) →
          StatedTangle.IsRelabelAt C T₃ T₃' μ₃ s →
          StatedTangle.IsStateExchange o b b' T₁' T₂' T₃' := by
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
  have key : ∀ (b b' : ℤˣ) (e₁ e₂ e₃ : ℤˣ → Set (S × ℝ))
      (T₁' T₂' T₃' : StatedSurfaceTangle I S),
      T₁'.1 = (bandSystemSet c₁ a₁, e₁) → T₂'.1 = (bandSystemSet c₁ a₁, e₂) →
      T₃'.1 = (bandSystemSet c₃ a₃, e₃) →
      e₁ = addEnds e₃ (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) b b' →
      e₂ = addEnds e₃ (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) b' b →
      StatedTangle.IsStateExchange o b b' T₁' T₂' T₃' := by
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
  by_cases h1 : ψ 0 ∈ C
  · obtain ⟨k, hk, hw, hst⟩ :=
      edgeWord_addEnds_of_mem hC hpar₃ hpar₁ hψ hf hU hV (hB₃ ▸ hno) hσ1 h1
    refine Or.inr ⟨k, hk, hw, (StatedTangle.isRelabelAt_iff hC hpar₁ hT₁).2 ⟨rfl, ?_, ?_⟩,
      fun s b b' T₁' T₂' T₃' h₁' h₂' h₃' => ?_⟩
    · rw [hw]
      simp
    · rw [hst (edgeWord C a₃ σ₃) l u rfl, relabelAt_edgeWord, ← hσ2]
      exact hT₂
    · have hs : s.length = (edgeWord C a₃ σ₃).length :=
        ((StatedTangle.isRelabelAt_iff hC hpar₃ hT₃).1 h₃').2.1
      exact key b b' _ _ _ T₁' T₂' T₃' ((StatedTangle.isRelabelAt_iff hC hpar₁ hT₁).1 h₁').2.2
        ((StatedTangle.isRelabelAt_iff hC hpar₁ hT₁).1 h₂').2.2
        ((StatedTangle.isRelabelAt_iff hC hpar₃ hT₃).1 h₃').2.2
        (hst s b b' hs) (hst s b' b hs)
  · obtain ⟨hw₁, hst₁⟩ := edgeWord_addEnds_of_notMem hC hpar₃ hpar₁ hψ hf hU hV hσ1 h1
    obtain ⟨hw₂, hst₂⟩ := edgeWord_addEnds_of_notMem hC hpar₃ hpar₁ hψ hf hU hV hσ2 h1
    refine Or.inl ⟨hw₁, (StatedTangle.isRelabelAt_iff hC hpar₁ hT₂).2
      ⟨hw₁.trans hw₂.symm, rfl, ?_⟩, fun s T₁' T₂' T₃' h₁' h₂' h₃' => ?_⟩
    · rw [hw₁, ← hw₂, relabelAt_edgeWord]
      exact hT₂
    · exact key u l _ _ _ T₁' T₂' T₃' ((StatedTangle.isRelabelAt_iff hC hpar₁ hT₁).1 h₁').2.2
        ((StatedTangle.isRelabelAt_iff hC hpar₁ hT₂).1 h₂').2.2
        ((StatedTangle.isRelabelAt_iff hC hpar₃ hT₃).1 h₃').2.2 (hst₁ s) (hst₂ s)

end Skein
