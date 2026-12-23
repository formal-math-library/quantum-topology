/-
Horizontal vertices pass the test of horizontal vertices.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.HorizontalKind
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexModel

/-!
# Completeness of the test of horizontal vertices

The isomorphism of a horizontal vertex with its model has a certificate in the letters of the
model, and so have the conjugators at its ends and mirrors and the coordinates of its fibre: the
vertex passes the test.  A horizontal model with all ends glued makes the vertices of a modelled
code at its orbit horizontal vertices in their own numbers.

## Main results

* `LowDimensionalTopology.Fibred.IsHorizontalVertex.of_isRenumbering`.
* `LowDimensionalTopology.Refuter.exists_horizontalTest`.
* `LowDimensionalTopology.Refuter.IsModelledCode.exists_horizontalTest`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred DihedralGroup
open NormalSurfaces.Conjugacy (GenWord)
open LowDimensionalTopology.Sol (eval)

noncomputable section

namespace LowDimensionalTopology.Fibred

/-- **A renumbering carries a horizontal vertex back**, its ends and mirrors in their order. -/
theorem IsHorizontalVertex.of_isRenumbering {G G' : Type} [Group G] [Group G']
    {X : MarkedVertex G} {Y : MarkedVertex G'} {ψ : G ≃* G'} {σ τ : ℕ → ℕ} {ε : Bool} {g n : ℕ}
    {es ms : List ℕ} {e : G' ≃* HorizontalGroup ε g n}
    (h : IsHorizontalVertex Y ε g n es ms e) (hr : X.IsRenumbering Y ψ σ τ) :
    IsHorizontalVertex X ε g n X.ends X.mirrors (ψ.trans e) := by
  have hes : X.ends.map σ = es := hr.ends_eq.trans h.ends
  have hms : X.mirrors.map τ = ms := hr.mirrors_eq.trans h.mirrors
  have hlen : X.ends.length = n := by rw [← h.length_ends, ← hes, List.length_map]
  have hlenm : X.mirrors.length = numMirrors ε := by
    rw [← h.length_mirrors, ← hms, List.length_map]
  refine ⟨h.large, fun x => ?_, ?_, rfl, hlen, List.Nodup.of_map σ (hes ▸ h.nodup_ends),
    fun j => ?_, rfl, hlenm, List.Nodup.of_map τ (hms ▸ h.nodup_mirrors), fun k hk => ?_⟩
  · rw [← hr.parity_eq, h.parity, MulEquiv.trans_apply]
  · rw [MulEquiv.trans_apply, ← hr.fibre_eq, h.fibre]
  · obtain ⟨μ, x, hμ, hv⟩ := h.mark j
    have hj : (j : ℕ) < X.ends.length := hlen.symm ▸ j.2
    have he : es.getD j 0 = σ (X.ends.getD j 0) := by
      rw [← hes, List.getD_eq_getElem (X.ends.map σ) _ (by simpa using hj), List.getElem_map,
        List.getD_eq_getElem _ _ hj]
    rw [he, hr.mark_eq _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)] at hμ
    rcases hm : X.mark (X.ends.getD j 0) with μ' | μ' <;> rw [hm] at hμ
    · cases hμ
    · exact ⟨μ', x, rfl, fun v => (hv v) ▸ congrArg e (DFunLike.congr_fun (Sum.inr.inj hμ) v)⟩
  · have hj : k < X.mirrors.length := hlenm.symm ▸ hk
    have he : ms.getD k 0 = τ (X.mirrors.getD k 0) := by
      rw [← hms, List.getD_eq_getElem (X.mirrors.map τ) _ (by simpa using hj), List.getElem_map,
        List.getD_eq_getElem _ _ hj]
    have hmk := h.mirror k hk
    rwa [he, hr.mirror_eq _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)]
      at hmk

end LowDimensionalTopology.Fibred

namespace LowDimensionalTopology.Refuter

variable {c : PieceCode} {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
  {v : Fin c.1.toGraphCode.numVertices}

/-- **A horizontal vertex that is not small and has all its ends glued passes the test.** -/
theorem exists_horizontalTest (hχ : IsCodeParity c χ) (hm : c.1.HasMarks m)
    (hkind : c.HasKindData m v) (hs : c.isSmall v = false)
    (hglued : (c.markedVertex χ m v).ends ⊆ c.1.gluedEnds) {ε : Bool} {g n : ℕ} {es ms : List ℕ}
    {e : listedGroup (c.1.toGraphCode.vertex v) ≃* HorizontalGroup ε g n}
    (h : IsHorizontalVertex (c.markedVertex χ m v) ε g n es ms e) :
    ∃ κ, horizontalTest c v κ = true := by
  obtain rfl : es = (c.markedVertex χ m v).ends := h.ends.symm
  obtain rfl : ms = (c.markedVertex χ m v).mirrors := h.mirrors.symm
  have hn : c.1.numEnds v = n := by simpa [PieceCode.markedVertex] using h.length_ends
  subst hn
  obtain ⟨e₂, he₂⟩ := exists_presentationEquiv ε g (c.1.numEnds v)
  obtain ⟨I, hI, hsub⟩ := exists_isoTest (e.trans e₂.symm)
  have he : ∀ w, e (listedVal (c.1.toGraphCode.vertex v) w) =
      eval (horizontalLetter ε g (c.1.numEnds v)) (substitute I.1.1.1 w) := fun w => by
    rw [← he₂, ← hsub, MulEquiv.trans_apply, e₂.apply_symm_apply]
  have hend : ∀ i < c.1.numEnds v, ∃ q : GenWord × List Derivation,
        ((c.1.endWords ((v : ℕ), i)).1 && decide (c.1.gluedEnds.idxOf
            (c.1.endNumber ((v : ℕ), i)) < c.1.gluedEnds.length) &&
          conjImagesTest (horizontalPresentation ε g (c.1.numEnds v))
            [[(i + 2, true)], [(0, true)], [(1, true)]]
            ((c.1.endWords ((v : ℕ), i)).gens.map (substitute I.1.1.1)) q) = true := by
    intro i hi
    have hget : (c.markedVertex χ m v).ends.getD i 0 = c.1.endNumber ((v : ℕ), i) := by
      rw [List.getD_eq_getElem _ _ (by simpa [PieceCode.markedVertex] using hi)]
      simp [PieceCode.markedVertex]
    obtain ⟨μ, x, hμ, hv⟩ := h.mark ⟨i, hi⟩
    rw [hget, PieceCode.mark_endNumber] at hμ
    have hmk := (hm ((v : ℕ), i) hi).1
    rw [hμ] at hmk
    obtain ⟨hann, w0, w1, w2⟩ := hmk
    obtain ⟨g₀, hg₀⟩ := exists_listedVal_eq (e₂.symm x)
    obtain ⟨l0, l1, l2⟩ := horizontalEnd_letters (ε := ε) (g := g) (n := c.1.numEnds v) ⟨i, hi⟩
    have hmem : c.1.endNumber ((v : ℕ), i) ∈ c.1.gluedEnds := hglued (by
      simp only [PieceCode.markedVertex, List.mem_map, List.mem_range]
      exact ⟨i, hi, rfl⟩)
    have key : ∀ (u w : GenWord) (a : AnnulusEnd), μ a = listedVal (c.1.toGraphCode.vertex v) w →
        horizontalEnd ⟨i, hi⟩ a = eval (horizontalLetter ε g (c.1.numEnds v)) u →
        listedVal (horizontalPresentation ε g (c.1.numEnds v)) (substitute I.1.1.1 w) =
          listedVal (horizontalPresentation ε g (c.1.numEnds v)) g₀ *
            listedVal (horizontalPresentation ε g (c.1.numEnds v)) u *
            (listedVal (horizontalPresentation ε g (c.1.numEnds v)) g₀)⁻¹ := fun u w a ha hu =>
      e₂.injective (by
        rw [he₂, ← he, ← ha, hv, map_mul, map_mul, map_inv, hg₀, e₂.apply_symm_apply, he₂, hu])
    obtain ⟨ds, hds⟩ := exists_conjImagesTest (Q := horizontalPresentation ε g (c.1.numEnds v))
      (us := [[(i + 2, true)], [(0, true)], [(1, true)]])
      (vs := (c.1.endWords ((v : ℕ), i)).gens.map (substitute I.1.1.1)) g₀
      (by simp [EndWords.gens, hann]) fun k hk => by
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k <;> simp only [EndWords.gens, hann, cond_true, List.map_cons,
          List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
        exacts [key _ _ _ w0 l0, key _ _ _ w1 l1, key _ _ _ w2 l2]
    exact ⟨(g₀, ds), by
      simp only [hann, hds, Bool.true_and, Bool.and_true, decide_eq_true_eq]
      exact List.idxOf_lt_length_iff.2 hmem⟩
  obtain ⟨qs, hqs⟩ := exists_list_certificates ([], []) hend
  have hmirlen : (c.kind v).1.length = numMirrors ε := by
    simpa [PieceCode.markedVertex] using h.length_mirrors
  obtain ⟨qm, hqm⟩ := exists_list_certificates (([] : GenWord), ([] : Derivation))
    (n := (c.kind v).1.length)
    (p := fun k q => conjTest (horizontalPresentation ε g (c.1.numEnds v))
      (substitute I.1.1.1 ((c.kind v).1.getD k [])) [(k, true)] q)
    fun k hk => exists_conjTest (by
      have hmget : (c.markedVertex χ m v).mirror ((c.markedVertex χ m v).mirrors.getD k 0) =
          listedVal (c.1.toGraphCode.vertex v) ((c.kind v).1.getD k []) := by
        rw [List.getD_eq_getElem _ _ (by simpa [PieceCode.markedVertex] using hk)]
        simp [PieceCode.markedVertex]
      have hc := h.mirror k (hmirlen ▸ hk)
      rw [hmget, he, ← eval_horizontalLetter_mirror ((hmirlen ▸ hk).trans_le
        (by cases ε <;> simp)), ← he₂, ← he₂] at hc
      have h' := e₂.symm.toMonoidHom.map_isConj hc
      simpa using h')
  have hfib := h.fibre
  obtain ⟨f, hf⟩ : ∃ f, (c.kind v).2.1 = some f := by
    rcases hk : (c.kind v).2.1 with - | f
    · exfalso
      have h1 : (c.markedVertex χ m v).fibre = 1 := by simp [PieceCode.markedVertex, hk]
      rw [h1, map_one] at hfib
      exact absurd (congrArg SemidirectProduct.left hfib) (by simp [horizontalFibre, ← r_zero])
    · exact ⟨f, rfl⟩
  have hfv : (c.markedVertex χ m v).fibre = listedVal (c.1.toGraphCode.vertex v) f.1 := by
    simp [PieceCode.markedVertex, hf]
  obtain ⟨df, hdf⟩ := exists_isTrivialWord (P := horizontalPresentation ε g (c.1.numEnds v))
    (w := substitute I.1.1.1 f.1 ++ FreeGroup.invRev [(0, true), (1, true)]) (by
      rw [listedVal_append, listedVal_invRev, mul_inv_eq_one]
      refine e₂.injective ?_
      rw [he₂, he₂, ← he, eval_horizontalLetter_fibre, ← hfv, hfib])
  obtain ⟨dc, hdc⟩ := exists_list_certificates ([] : Derivation) (n := c.1.numEnds v)
    (p := fun i d => isTrivialWord (c.1.toGraphCode.vertex v)
      (FreeGroup.zpowWord (c.1.endWords ((v : ℕ), i)).2.1 (c.fibreCoord ((v : ℕ), i)).1 ++
        FreeGroup.zpowWord ((c.1.endWords ((v : ℕ), i)).2.2.1 ++
          (c.1.endWords ((v : ℕ), i)).2.2.2) (c.fibreCoord ((v : ℕ), i)).2 ++
        FreeGroup.invRev f.1) d)
    fun i hi => exists_isTrivialWord (by
      obtain ⟨μ, -, hμ, -⟩ := h.mark ⟨i, hi⟩
      rw [List.getD_eq_getElem _ _ (by simpa [PieceCode.markedVertex] using hi)] at hμ
      simp only [PieceCode.markedVertex, List.getElem_map, List.getElem_range] at hμ
      rw [show c.1.endNumber ((v : ℕ), i) - c.1.endNumber ((v : ℕ), 0) = i by
        simp [MarkedCode.endNumber]] at hμ
      have hmk := (hm ((v : ℕ), i) hi).1
      rw [hμ] at hmk
      obtain ⟨-, w0, w1, w2⟩ := hmk
      have hcoord := hkind.1 f hf i hi
      rw [hμ, coordVal] at hcoord
      simp only [listedVal_append, listedVal_invRev, listedVal_zpowWord, mul_inv_eq_one]
      rw [← w0, ← w1, ← w2, ← hcoord, ← map_mul, ← map_zpow, ← map_zpow, ← map_mul]
      refine congrArg μ (Prod.ext ?_ ?_)
      · simp [annulusGen, ← ofAdd_zsmul]
      · simp only [Prod.snd_mul, Prod.pow_snd, annulusGen, one_zpow, one_mul, sr_mul_sr,
          sub_zero]
        exact r_one_zpow _)
  refine ⟨(((ε, g), I), (qs, qm), (df, dc)), ?_⟩
  simp only [List.all_eq_true, List.mem_range] at hqs hdc
  simp only [horizontalTest, modelPresentation, modelImages, Bool.and_eq_true,
    Bool.not_eq_true', List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨hs, horizontalShapeTest_iff.2 h.large⟩, hI⟩, ?_⟩,
    fun i hi => ⟨hqs i hi, ?_⟩⟩, ?_⟩, ?_⟩
  · simp only [horizontalParityTest, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro k _
    refine parityVal_injective ?_
    rw [← hχ, ← GraphCode.incl_listedVal, ← parity_eval_horizontalLetter,
      show I.1.1.1.getD k [] = substitute I.1.1.1 [(k, true)] by simp [substitute], ← he]
    exact h.parity _
  · simp only [horizontalCoordTest, hf, Option.getD_some]
    exact hdc i hi
  · simp only [horizontalMirrorTest, hmirlen, decide_true, Bool.true_and]
    rw [← hmirlen]
    exact hqm
  · simp only [hf, Option.getD_some]
    exact hdf

/-- **A vertex of a modelled code over a horizontal model with all ends glued passes.** -/
theorem IsModelledCode.exists_horizontalTest {O : Type} [Group O] {X : Type} [MulAction O X]
    {T : SimpleGraph X} {χO : O →* Multiplicative (ZMod 2)} {M : ∀ x, VertexModel T χO x}
    {small klein : Set X} {Ψ : listedGroup c.1.toGraphCode.presentation ≃* O}
    {pos : Fin c.1.toGraphCode.numVertices → X} (hC : IsModelledCode M small klein c χ m Ψ pos)
    (hs : pos v ∉ small) {ε : Bool} {g n : ℕ} {es ms : List ℕ}
    {e : listedGroup (M (pos v)).presentation ≃* HorizontalGroup ε g n}
    (h : IsHorizontalVertex (M (pos v)).vertex ε g n es ms e)
    (hglued : es ⊆ (M (pos v)).glued) : ∃ κ, horizontalTest c v κ = true := by
  obtain ⟨ψ, σ, τ, -, -, hr, hgl, -⟩ := hC.exists_renumbering v
  refine Refuter.exists_horizontalTest hC.isCodeParity hC.hasMarks (hC.hasKindData v) ?_
    (fun k hk => (hgl k hk).2 (hglued ?_)) (h.of_isRenumbering hr)
  · rw [← Bool.not_eq_true, hC.isSmall_iff]
    exact hs
  · rw [← h.ends, ← hr.ends_eq]
    exact List.mem_map_of_mem hk

end LowDimensionalTopology.Refuter

end
