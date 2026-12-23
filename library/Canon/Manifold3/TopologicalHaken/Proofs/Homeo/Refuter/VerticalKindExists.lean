/-
Vertical vertices pass the test of vertical vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Renumbering
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VerticalKindTest
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VerticalVertexModel

/-!
# Completeness of the test of vertical vertices

A vertex of a code that is not small, modelled on a vertical code with its fibre and with the
pairs and the tori at the circles without mirrors glued, has a passing certificate.  A renumbered
model hands these data to the vertex, so the vertices of a modelled code at vertical models pass.

## Main results

* `LowDimensionalTopology.Refuter.exists_verticalKindTest`.
* `LowDimensionalTopology.Refuter.IsModelledCode.exists_verticalKindTest`.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.SeifertBordered
open NormalSurfaces.Conjugacy (GenWord)
open FreeGroup (invRev)

noncomputable section

-- The types of codes and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

variable {c : PieceCode}

/-- The vertex with the words at a position of a vertical code passes the test there. -/
theorem exists_conjImages_position
    {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
    (hm : c.1.HasMarks m) {v : Fin c.1.toGraphCode.numVertices} {C : VerticalCode}
    {e : C.Group ≃* listedGroup (c.1.toGraphCode.vertex v)}
    (hX : IsVerticalModel C (c.markedVertex χ m v) e) {f : List GenWord}
    {E : C.Group ≃* listedGroup C.presentation}
    (hEf : E (vIncl fibre) = listedVal C.presentation [(0, true)])
    (hEc : ∀ j : Fin C.numCircles,
      E (vIncl (periph j)) = listedVal C.presentation (C.circleWord j))
    (hEm : ∀ p : Σ j, Fin (C.len j), E (vMirror p) =
      listedVal C.presentation [(C.mirrorLetter ((p.1 : ℕ), (p.2 : ℕ)), true)])
    (hE : ∀ {x : C.Group} {w : GenWord},
      E x = listedVal _ w → e x = listedVal _ (substitute f w))
    {n : ℕ} (hn : n < c.1.numEnds v) :
    ∃ q : GenWord × List Derivation, ∀ (j : Fin C.numCircles) (i : ℕ),
      i < (circleEnds (C.circle j)).length → C.endNum j i - c.1.endNumber ((v : ℕ), 0) = n →
      (c.1.endWords ((v : ℕ), n)).1 = (modelEndWords C j i).1 ∧
        conjImagesTest (c.1.toGraphCode.vertex v) ((modelEndWords C j i).gens.map (substitute f))
          (c.1.endWords ((v : ℕ), n)).gens q = true := by
  classical
  have hv := hX.valid
  -- the position with this number
  have hk : c.1.endNumber ((v : ℕ), n) ∈ C.allEnds := (hX.mem_ends _).1 (by
    simp only [PieceCode.markedVertex, List.mem_map, List.mem_range]
    exact ⟨n, hn, rfl⟩)
  have hsub : c.1.endNumber ((v : ℕ), n) - c.1.endNumber ((v : ℕ), 0) = n := by
    simp [MarkedCode.endNumber]
  have huniq : ∀ {j₀ : Fin C.numCircles} {i₀ : ℕ}, i₀ < (circleEnds (C.circle j₀)).length →
      c.1.endNumber ((v : ℕ), n) = C.endNum j₀ i₀ → ∀ (j : Fin C.numCircles) (i : ℕ),
      i < (circleEnds (C.circle j)).length → C.endNum j i - c.1.endNumber ((v : ℕ), 0) = n →
      j = j₀ ∧ i = i₀ := by
    intro j₀ i₀ hi₀ hnum j i hi hji
    refine VerticalCode.position_eq_of_endNum_eq hv hi hi₀ ?_
    obtain ⟨a, -, ha⟩ := List.mem_map.1 ((hX.mem_ends _).2 (VerticalCode.endNum_mem j hi))
    rw [← ha] at hji ⊢
    rw [← hnum]
    simp [MarkedCode.endNumber] at hji ⊢
    omega
  have hmk := (hm ((v : ℕ), n) hn).1
  rw [← PieceCode.mark_endNumber (χ := χ) (m := m) v n] at hmk
  rcases VerticalCode.mem_allEnds hv hk with ⟨j₀, hj₀, hnum⟩ | ⟨j₀, i₀, hf₀, hnum⟩
  · have hlt := (VerticalCode.position_lt hv j₀).1 hj₀
    obtain ⟨mk, hmark, z, hz⟩ := hX.torus j₀ hj₀
    rw [hnum, hmark] at hmk
    obtain ⟨hkind, h0, h1⟩ := hmk
    obtain ⟨g, hg⟩ := exists_listedVal_eq z
    have hleft : (C.circle j₀).isLeft = true := by
      rcases hcase : C.circle j₀ with p | l
      · rfl
      · exact absurd (VerticalCode.chained_inr hv hcase) hj₀
    have hM : modelEndWords C j₀ 0 = (false, C.circleWord j₀, [(0, true)], []) := by
      simp [modelEndWords, hleft]
    obtain ⟨ds, hds⟩ := exists_conjImagesTest (Q := c.1.toGraphCode.vertex v)
      (us := (modelEndWords C j₀ 0).gens.map (substitute f))
      (vs := (c.1.endWords ((v : ℕ), n)).gens) g (by simp [hM, EndWords.gens, hkind])
      (fun k hk => by
        simp only [hM, EndWords.gens, cond_false, List.map_cons, List.map_nil, List.length_cons,
          List.length_nil] at hk
        simp only [hM, EndWords.gens, hkind, cond_false, List.map_cons, List.map_nil, hg]
        interval_cases k
        · simp only [List.getD_cons_zero]
          rw [← h0, hz, ← hE (hEc j₀)]
          simp [verticalTorusEnd, periphHom, torusGen]
        · simp only [List.getD_cons_succ, List.getD_cons_zero]
          rw [← h1, hz, ← hE hEf]
          simp [verticalTorusEnd, periphHom, torusGen])
    refine ⟨(g, ds), fun j i hi hji => ?_⟩
    obtain ⟨rfl, rfl⟩ := huniq hlt hnum j i hi hji
    exact ⟨hkind.trans (congrArg Prod.fst hM).symm, hds⟩
  · have hlt := (VerticalCode.position_lt hv j₀).2 i₀ hf₀
    obtain ⟨mk, hmark, z, hz⟩ := hX.pair j₀ i₀ hf₀
    rw [hnum, hmark] at hmk
    obtain ⟨hkind, h0, h1, h2⟩ := hmk
    obtain ⟨g, hg⟩ := exists_listedVal_eq z
    have hright : (C.circle j₀).isLeft = false := by
      rcases hcase : C.circle j₀ with p | l
      · exact absurd ⟨hf₀, i₀.pos⟩ (VerticalCode.not_chained_inl hcase)
      · rfl
    have hM : modelEndWords C j₀ i₀ =
        (true, [(0, true)], C.reflWord j₀ i₀, C.reflWord j₀ ((i₀ : ℕ) + 1)) := by
      simp [modelEndWords, hright]
    have hi₀ := i₀.isLt
    obtain ⟨ds, hds⟩ := exists_conjImagesTest (Q := c.1.toGraphCode.vertex v)
      (us := (modelEndWords C j₀ i₀).gens.map (substitute f))
      (vs := (c.1.endWords ((v : ℕ), n)).gens) g (by simp [hM, EndWords.gens, hkind])
      (fun k hk => by
        simp only [hM, EndWords.gens, cond_true, List.map_cons, List.map_nil, List.length_cons,
          List.length_nil] at hk
        simp only [hM, EndWords.gens, hkind, cond_true, List.map_cons, List.map_nil, hg]
        interval_cases k
        · simp only [List.getD_cons_zero]
          rw [← h0, hz, ← hE hEf]
          simp [annulusGen, verticalAnnulusEnd_central]
        · simp only [List.getD_cons_succ, List.getD_cons_zero]
          rw [← h1, hz, ← hE (VerticalCode.reflWord_spec hEc hEm i₀.pos (i := i₀) (by omega))]
          simp [verticalAnnulusEnd_sr_zero]
        · simp only [List.getD_cons_succ, List.getD_cons_zero]
          rw [← h2, hz,
            ← hE (VerticalCode.reflWord_spec hEc hEm i₀.pos (i := (i₀ : ℕ) + 1) (by omega))]
          simp [verticalAnnulusEnd_sr_one])
    refine ⟨(g, ds), fun j i hi hji => ?_⟩
    obtain ⟨rfl, rfl⟩ := huniq hlt hnum j i hi hji
    exact ⟨hkind.trans (congrArg Prod.fst hM).symm, hds⟩

/-- **A vertical vertex passes the test.** -/
theorem exists_verticalKindTest
    {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    (hχ : IsCodeParity c χ)
    {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
    (hm : c.1.HasMarks m) {v : Fin c.1.toGraphCode.numVertices} (hkd : c.HasKindData m v)
    (hs : c.isSmall v = false) {C : VerticalCode}
    {e : C.Group ≃* listedGroup (c.1.toGraphCode.vertex v)}
    (hX : IsVerticalModel C (c.markedVertex χ m v) e)
    (hfib : (c.markedVertex χ m v).fibre = e (vIncl fibre))
    (hglue : ∀ j : Fin C.numCircles, ¬ Chained C.full C.len j →
      (C.endNum j 0 ∈ c.1.gluedEnds ↔ C.full j = false))
    (hchain : ∀ j (i : Fin (C.len j)), C.full j = false → C.endNum j i ∈ c.1.gluedEnds) :
    ∃ κ, verticalKindTest c v κ = true := by
  classical
  obtain ⟨E, hEf, hEc, hEm, hEa⟩ := C.exists_presentation_iso
  obtain ⟨cert, hcert, hsub⟩ := exists_isoTest (E.symm.trans e)
  have hval : ∀ {x : C.Group} {w : GenWord}, E x = listedVal _ w →
      e x = listedVal _ (substitute cert.1.1.1 w) := fun {x w} hx => by
    rw [← hsub, ← hx, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  have hv := hX.valid
  -- the fibre is listed
  obtain ⟨f, hf⟩ : ∃ f, (c.kind v).2.1 = some f := by
    rcases hkind : (c.kind v).2.1 with _ | f
    · exfalso
      have h1 : e (vIncl fibre) = 1 := by simp [← hfib, PieceCode.markedVertex, hkind]
      rw [EmbeddingLike.map_eq_one_iff] at h1
      exact one_ne_zero (vIncl_fibre_zpow_eq_one hv.shape.bordered hv.shape.ne_zero
        (k := 1) (by rw [zpow_one, h1]))
    · exact ⟨f, rfl⟩
  have hfv : listedVal (c.1.toGraphCode.vertex v) f.1 =
      listedVal _ (substitute cert.1.1.1 [(0, true)]) := by
    rw [← hval hEf, ← hfib]
    simp [PieceCode.markedVertex, hf]
  obtain ⟨d, hd⟩ := exists_isTrivialWord (P := c.1.toGraphCode.vertex v)
    (w := substitute cert.1.1.1 [(0, true)] ++ invRev f.1)
    (by rw [listedVal_append, listedVal_invRev, hfv, mul_inv_cancel])
  obtain ⟨ds, hds⟩ := exists_list_certificates ([] : Derivation) (n := c.1.numEnds v)
    (p := fun i d => isTrivialWord (c.1.toGraphCode.vertex v)
      (Exact.coordWord (c.1.endWords ((v : ℕ), i)) (c.fibreCoord ((v : ℕ), i)) ++ invRev f.1) d)
    fun i hi => exists_isTrivialWord (by
      rw [listedVal_append, listedVal_invRev, Exact.listedVal_coordWord (hm ((v : ℕ), i) hi).1,
        hkd.1 f (by rw [hf, Option.mem_def]) i hi, mul_inv_cancel])
  -- the ends
  have hends : ∀ n : Fin (c.1.numEnds v), ∃ q : GenWord × List Derivation,
      ∀ (j : Fin C.numCircles) (i : ℕ), i < (circleEnds (C.circle j)).length →
        C.endNum j i - c.1.endNumber ((v : ℕ), 0) = n →
        (c.1.endWords ((v : ℕ), (n : ℕ))).1 = (modelEndWords C j i).1 ∧
          conjImagesTest (c.1.toGraphCode.vertex v)
            ((modelEndWords C j i).gens.map (substitute cert.1.1.1))
            (c.1.endWords ((v : ℕ), (n : ℕ))).gens q = true := fun n =>
    exists_conjImages_position hm hX hEf hEc hEm hval n.2
  choose es hes using hends
  -- the mirrors
  have hmir : ∀ j : Fin C.numCircles, ∃ q : GenWord × Derivation,
      (circleMirror (C.circle j)).isSome = true →
      conjTest (c.1.toGraphCode.vertex v)
        (substitute cert.1.1.1 [(C.mirrorLetter ((j : ℕ), 0), true)])
        ((c.kind v).1.getD ((circleMirror (C.circle j)).getD 0 - c.mirrorOffset v) []) q =
          true := fun j => by
    rcases hmj : circleMirror (C.circle j) with _ | k
    · exact ⟨([], []), fun h => by simp at h⟩
    · have hlen : C.len j = 1 := hv.shape.full_len j (by simp [VerticalCode.full, hmj])
      have h1 := hX.mirror j k hmj ⟨0, by omega⟩
      rw [hval (hEm ⟨j, ⟨0, by omega⟩⟩)] at h1
      exact (exists_conjTest h1).imp fun q hq _ => by simpa using hq
  choose ms hms using hmir
  refine ⟨((C, cert), (List.ofFn es, List.ofFn ms), (d, ds)), ?_⟩
  have hbase : ∀ n, c.1.endNumber ((v : ℕ), n) = c.1.endNumber ((v : ℕ), 0) + n := fun n => by
    simp [MarkedCode.endNumber]
  have hmemE : ∀ k, k ∈ C.allEnds ↔ ∃ n < c.1.numEnds v, c.1.endNumber ((v : ℕ), n) = k :=
    fun k => by
      rw [← hX.mem_ends]
      simp [PieceCode.markedVertex]
  have hmemM : ∀ k, k ∈ C.allMirrors ↔ ∃ n < (c.kind v).1.length, c.mirrorOffset v + n = k :=
    fun k => by
      rw [← hX.mem_mirrors]
      simp [PieceCode.markedVertex]
  simp only [verticalKindTest, numbersTest, bitsTest, circleTest, endAtTest, fibreTest, hs, hcert,
    VerticalCode.validTest_iff.2 hv, hf, Option.getD_some, Option.isSome_some, hd, Bool.not_false,
    Bool.true_and, Bool.true_or, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, listedTest_iff]
  refine ⟨⟨⟨⟨⟨⟨fun k hk => ?_, fun i hi => (hmemE _).2 ⟨i, hi, rfl⟩⟩, fun k hk => ?_⟩,
    fun i hi => (hmemM _).2 ⟨i, hi, rfl⟩⟩, fun k hk => ?_⟩, fun j hj => ?_⟩, ?_⟩
  · obtain ⟨n, hn, rfl⟩ := (hmemE k).1 hk
    rw [hbase n]
    omega
  · obtain ⟨n, hn, rfl⟩ := (hmemM k).1 hk
    omega
  · -- the parities
    obtain ⟨a, rfl⟩ := VerticalCode.exists_letter_eq hk
    refine parityVal_injective ?_
    rw [← parity_listedVal hχ, ← listedVal_substitute_single,
      ← hval (x := E.symm (listedVal _ [(VerticalCode.letter a, true)])) (E.apply_symm_apply _)]
    have hpar : ∀ x, χ (c.1.toGraphCode.incl v (e x)) = MirrorGroup.parity _ x := hX.parity
    rw [hpar]
    rcases a with a | p
    · have hlt := VerticalCode.letter_inl_lt (c := C) a
      rw [decide_eq_false (by omega), E.symm_apply_eq.2 (hEa a).symm, MirrorGroup.parity_incl]
      rfl
    · rw [decide_eq_true (show C.genNum ≤ VerticalCode.letter (c := C) (Sum.inr p) from
          Nat.le_add_right _ _),
        show E.symm (listedVal _ [(VerticalCode.letter (c := C) (Sum.inr p), true)]) =
          vMirror p from E.symm_apply_eq.2 (hEm p).symm, MirrorGroup.parity_mirror]
      rfl
  · -- a circle
    refine ⟨⟨fun i hi => ?_, ?_⟩, ?_⟩
    · obtain ⟨n, hn, hnum⟩ := (hmemE _).1 (VerticalCode.endNum_mem (⟨j, hj⟩ : Fin C.numCircles) hi)
      have hsub : C.endNum j i - c.1.endNumber ((v : ℕ), 0) = n := by
        rw [← hnum, hbase n, Nat.add_sub_cancel_left]
      rw [hsub, List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_ofFn]
      exact hes ⟨n, hn⟩ ⟨j, hj⟩ i hi hsub
    · rcases hcase : C.circle j with p | l
      · simp only [Sum.isLeft_inl, cond_true, decide_eq_true_eq]
        have hnc : ¬ Chained C.full C.len (⟨j, hj⟩ : Fin C.numCircles) :=
          VerticalCode.not_chained_inl (p := p) hcase
        rw [Bool.eq_iff_iff, listedTest_iff, hglue ⟨j, hj⟩ hnc]
        simp [VerticalCode.full, hcase]
      · simp only [Sum.isLeft_inr, cond_false, List.all_eq_true, List.mem_range, listedTest_iff]
        intro i hi
        have hlen : i < C.len (⟨j, hj⟩ : Fin C.numCircles) := by
          simpa [VerticalCode.len, circleEnds, circleLen, hcase] using hi
        exact hchain ⟨j, hj⟩ ⟨i, hlen⟩ (by simp [VerticalCode.full, hcase, circleMirror])
    · cases hmj : (circleMirror (C.circle j)).isSome
      · simp
      · simp only [cond_true]
        rw [List.getD_eq_getElem (List.ofFn ms) _ (by rw [List.length_ofFn]; exact hj),
          List.getElem_ofFn]
        exact hms ⟨j, hj⟩ hmj
  · simpa only [List.all_eq_true, List.mem_range] using hds

variable {O : Type} [Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)} {M : ∀ x, VertexModel T χ x} {small klein : Set X}
  {χc : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
  {Ψ : listedGroup c.1.toGraphCode.presentation ≃* O}
  {pos : Fin c.1.toGraphCode.numVertices → X}

/-- **A vertex of a modelled code at a vertical model passes the test.** -/
theorem IsModelledCode.exists_verticalKindTest (h : IsModelledCode M small klein c χc m Ψ pos)
    {v : Fin c.1.toGraphCode.numVertices} (hv : pos v ∉ small) {C : VerticalCode}
    {ψ : C.Group ≃* listedGroup (M (pos v)).presentation}
    (hY : IsVerticalModel C (M (pos v)).vertex ψ)
    (hfib : (M (pos v)).vertex.fibre = ψ (vIncl fibre))
    (hmirrors : (M (pos v)).vertex.mirrors.Nodup)
    (hglued : ∀ k, k ∈ (M (pos v)).glued ↔
      k ∈ C.allEnds ∧ ∀ j, C.full j = true → k ≠ C.endNum j 0) :
    ∃ κ, verticalKindTest c v κ = true := by
  obtain ⟨φ, σ, τ, k, -, hR, hgl, -⟩ := h.exists_renumbering v
  obtain ⟨C', e, hX, hf, hcirc⟩ := hY.of_renumbering hfib hR (M (pos v)).nodup hmirrors
  refine Refuter.exists_verticalKindTest h.isCodeParity h.hasMarks (h.hasKindData v)
    (Bool.eq_false_iff.2 fun hb => hv ((h.isSmall_iff v).1 hb)) hX hf (fun j hj => ?_)
    fun j i hji => ?_
  rotate_left
  · have hk := (hX.mem_ends _).2 (VerticalCode.endNum_pair_mem hX.valid hji i)
    have hσk : σ (C'.endNum j i) ∈ (M (pos v)).vertex.ends :=
      hR.ends_eq ▸ List.mem_map_of_mem hk
    rw [hgl _ hk, hglued]
    refine ⟨(hY.mem_ends _).1 hσk, fun l hl he => ?_⟩
    obtain ⟨a, ha, -⟩ := hY.torus l (not_chained_of_full hl)
    obtain ⟨b, hb, -⟩ := hX.pair j i hji
    have h1 := hR.mark_eq _ hk
    rw [he, ha, hb] at h1
    exact absurd h1 Sum.inl_ne_inr
  obtain ⟨j₀, hj₀, hfull, hσ⟩ := hcirc j hj
  rw [hgl _ ((hX.mem_ends _).2 (VerticalCode.endNum_zero_mem hX.valid hj)), hσ, hglued, hfull]
  refine ⟨fun hk => Bool.eq_false_iff.2 fun h1 => hk.2 j₀ h1 rfl,
    fun h1 => ⟨VerticalCode.endNum_zero_mem hY.valid hj₀, fun l hl he => ?_⟩⟩
  obtain ⟨rfl, -⟩ := VerticalCode.position_eq_of_endNum_eq hY.valid
    ((VerticalCode.position_lt hY.valid j₀).1 hj₀)
    ((VerticalCode.position_lt hY.valid l).1 (not_chained_of_full hl)) he
  rw [h1] at hl
  exact Bool.noConfusion hl

end LowDimensionalTopology.Refuter
