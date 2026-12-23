/-
The data of witnesses of a code of a piece.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Witness.Data
import Canon.Lemmas.LowDimensionalTopology.Presentation.IsoTest
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeChoices

/-!
# Data of witnesses of codes

The data of a code of a piece are its presentation with those of the vertices, the letters of the
generators of a vertex, the numbered words of the ends and mirrors, the parities of the letters,
and the glued pairs in both directions with the letters of their edges.  They present the marked
graph of the code.

## Main definitions and results

* `LowDimensionalTopology.PieceCode.witnessData`, `LowDimensionalTopology.PieceCode.exists_isPresented`.
* `LowDimensionalTopology.PieceCode.primrec_witnessData`.
-/

open NormalSurfaces.Conjugacy (GenWord)
open LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter

namespace LowDimensionalTopology.PieceCode

variable (c : PieceCode)

/-- The data of a vertex in the whole. -/
def vertexWords (v : ℕ) : VertexData :=
  ((List.range (c.1.toGraphCode.vertex v).1).map fun k =>
      c.1.toGraphCode.vertexWord v [(k, true)],
    (List.range (c.1.numEnds v)).map fun i => (c.1.endNumber (v, i), c.1.endWords (v, i)),
    (List.range (c.kind v).1.length).map fun i =>
      (c.mirrorOffset v + i, (c.kind v).1.getD i []),
    (List.range (c.1.toGraphCode.vertex v).1).map fun k =>
      wordParity c.1.toGraphCode.presentation.1 c.2.1 (c.1.toGraphCode.vertexWord v [(k, true)]))

/-- The glue of a glued pair in a direction, with the letter of its edge. -/
def glueWord (k : ℕ) (s : Bool) : Glue × GenWord :=
  let d := c.1.2.getD k (((0, 0), (0, 0)), (0, 0), (0, 0))
  (bif s then ((c.1.endNumber d.1.1, c.1.endNumber d.1.2), d.2)
    else ((c.1.endNumber d.1.2, c.1.endNumber d.1.1), constantsInv d.2),
    [(c.1.toGraphCode.edgeLetter k, s)])

/-- **The data of witnesses of a code.** -/
def witnessData : GraphData :=
  ((c.1.toGraphCode.presentation, c.1.toGraphCode.1),
    (List.range c.1.1.length).map c.vertexWords,
    (List.range (2 * c.1.toGraphCode.numEdges)).map fun i =>
      c.glueWord (i / 2) (decide (i % 2 = 0)))

variable {c}

/-- The letters of a vertex give its inclusion. -/
theorem listedVal_substitute_vertexWords (v : Fin c.1.toGraphCode.numVertices) (w : GenWord) :
    listedVal c.1.toGraphCode.presentation (substitute (c.vertexWords v).1 w) =
      c.1.toGraphCode.incl v (listedVal _ w) := by
  rw [listedVal_substitute]
  refine DFunLike.congr_fun (FreeGroup.ext_hom _
    ((c.1.toGraphCode.incl v).comp (PresentedGroup.mk _)) fun k => ?_) (FreeGroup.mk w)
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  change _ = c.1.toGraphCode.incl v (listedVal _ [(k, true)])
  rcases lt_or_ge k (c.1.toGraphCode.vertex v).1 with hk | hk
  · rw [GraphCode.incl_listedVal]
    simp [vertexWords, hk]
  · rw [listedVal_of_le hk, map_one, List.getD_eq_default _ _ (by simpa [vertexWords] using hk)]
    rfl

variable {K : Type} [Group K] {D : Type}
  {Γ : GraphGroup K (Fin c.1.toGraphCode.numVertices) D}
  {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
  (M : c.1.toGraphCode.Marking Γ) (hV : ∀ v, M.vertexEquiv v = v)
  (hwf : c.1.isWellFormed = true) (hm : c.1.HasMarks m)

/-- **The data present the marked graph of the code.** -/
theorem exists_isPresented
    (hχ : ∀ w, χ (listedVal _ w) =
      parityVal (wordParity c.1.toGraphCode.presentation.1 c.2.1 w))
    (Φ : listedGroup c.1.toGraphCode.presentation ≃* Γ.Group)
    (hΦ : ∀ v x, Φ (c.1.toGraphCode.incl v x) = Γ.vert (M.vertexEquiv v) (M.grpEquiv v x))
    (hΦe : ∀ j : Fin c.1.toGraphCode.numEdges,
      Φ (c.1.toGraphCode.edgeVal j) = Γ.dart (M.dartEquiv (j, true))) :
    ∃ dartAt, GraphData.IsPresented c.witnessData (markedGraph M hV hwf hm χ) Φ dartAt := by
  have hN : c.1.toGraphCode.numVertices = c.1.1.length := by
    simp [GraphCode.numVertices, MarkedCode.toGraphCode]
  have hdata : ∀ v : Fin c.1.toGraphCode.numVertices,
      c.witnessData.vertexData v = c.vertexWords v := fun v => by
    have : (v : ℕ) < c.1.1.length := hN ▸ v.2
    simp [GraphData.vertexData, witnessData, this]
  have hlen : c.witnessData.glues.length = 2 * c.1.toGraphCode.numEdges := by
    simp [GraphData.glues, witnessData]
  let place : Fin c.witnessData.glues.length → Fin c.1.toGraphCode.numEdges × Bool := fun i =>
    (⟨i / 2, by have := i.2; omega⟩, decide ((i : ℕ) % 2 = 0))
  have hplace : Function.Bijective place := by
    refine ⟨fun i j hij => Fin.ext ?_, fun p => ?_⟩
    · simp only [place, Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at hij
      omega
    · obtain ⟨⟨k, hk⟩, s⟩ := p
      cases s
      · exact ⟨⟨2 * k + 1, by omega⟩, Prod.ext (Fin.ext (by simp [place]; omega))
          (by simp [place, Nat.add_mod])⟩
      · exact ⟨⟨2 * k, by omega⟩, Prod.ext (Fin.ext (by simp [place])) (by simp [place])⟩
  refine ⟨(Equiv.ofBijective place hplace).trans M.dartEquiv, ?_⟩
  have hglue : ∀ i : Fin c.witnessData.glues.length,
      c.witnessData.glueAt i = c.glueWord (place i).1 (place i).2 := fun i => by
    have hi : (i : ℕ) < 2 * c.1.toGraphCode.numEdges := hlen ▸ i.2
    simp [GraphData.glueAt, GraphData.glues, witnessData, hi, place]
  refine ⟨fun v w => ?_, fun i => ?_, fun i => ?_, fun v => ?_, fun v => ?_, fun v p hp => ?_,
    fun v => ?_, fun v p hp => ?_, fun v k hk => ?_⟩
  · rw [GraphData.inclWords, hdata]
    exact (congrArg Φ (listedVal_substitute_vertexWords v w)).trans
      (apply_incl M hV Φ hΦ v (listedVal _ w))
  · rw [hglue]
    show Φ (listedVal _ [(c.1.toGraphCode.edgeLetter (place i).1, (place i).2)]) =
      Γ.dart (M.dartEquiv (place i))
    rcases place i with ⟨k, s⟩
    cases s
    · show Φ (listedVal c.1.toGraphCode.presentation [(c.1.toGraphCode.edgeLetter k, false)]) = _
      rw [listedVal_neg, map_inv]
      change (Φ (c.1.toGraphCode.edgeVal k))⁻¹ = _
      rw [hΦe]
      rw [show M.dartEquiv (k, false) = Γ.rev (M.dartEquiv (k, true)) by simp [M.rev_dartEquiv],
        Γ.dart_rev]
    · exact hΦe k
  · rw [hglue]
    show _ = MarkedGraph.glueOf _ (M.dartEquiv (place i))
    rcases place i with ⟨k, s⟩
    cases s <;> simp [MarkedGraph.glueOf, markedGraph, graphEnd, M.rev_dartEquiv, dartGlue,
      glueWord, GraphSystems.entries, const]
  · rw [GraphData.ends, hdata]
    show (c.markedVertex χ m v).ends = _
    simp [vertexWords, markedVertex, Function.comp_def]
  · rw [GraphData.ends, hdata]
    simp only [vertexWords, List.map_map]
    exact List.nodup_range.map fun a b hab => by
      simpa [MarkedCode.endNumber, Function.comp_def] using hab
  · rw [GraphData.ends, hdata] at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    show MarkedCode.IsMarkOf _ _ ((c.markedVertex χ m v).mark (c.1.endNumber ((v : ℕ), i)))
    rw [mark_endNumber]
    exact (hm ((v : ℕ), i) (List.mem_range.1 hi)).1
  · rw [GraphData.mirrors, hdata]
    show (c.markedVertex χ m v).mirrors = _
    simp [vertexWords, markedVertex, Function.comp_def]
  · rw [GraphData.mirrors, hdata] at hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    show (c.markedVertex χ m v).mirror (c.mirrorOffset v + i) = _
    simp [markedVertex]
    rfl
  · rw [GraphData.bits, hdata]
    show χ (c.1.toGraphCode.incl v (listedVal _ [(k, true)])) = _
    rw [GraphCode.incl_listedVal, hχ]
    have hk' : k < (c.1.toGraphCode.vertex v).1 := hk
    simp [vertexWords, hk']

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 4096

/-- The glue of a glued pair in a direction is primitive recursive. -/
theorem primrec_glueWord : Primrec fun q : PieceCode × ℕ × Bool => q.1.glueWord q.2.1 q.2.2 := by
  have hc : Primrec fun q : PieceCode × ℕ × Bool => q.1.1 := fst.comp fst
  have hk : Primrec fun q : PieceCode × ℕ × Bool => q.2.1 := fst.comp snd
  have hs : Primrec fun q : PieceCode × ℕ × Bool => q.2.2 := snd.comp snd
  have hd : Primrec fun q : PieceCode × ℕ × Bool =>
      q.1.1.2.getD q.2.1 (((0, 0), (0, 0)), (0, 0), (0, 0)) :=
    (list_getD _).comp (snd.comp hc) hk
  have he := MarkedCode.primrec_endNumber.comp hc (fst.comp (fst.comp hd))
  have he' := MarkedCode.primrec_endNumber.comp hc (snd.comp (fst.comp hd))
  have hg : Primrec fun q : PieceCode × ℕ × Bool => q.1.1.toGraphCode :=
    MarkedCode.primrec_toGraphCode.comp hc
  have hL : Primrec fun q : PieceCode × ℕ × Bool => q.1.1.toGraphCode.edgeLetter q.2.1 :=
    (nat_add.comp (GraphCode.primrec_offset.comp hg (GraphCode.primrec_numVertices.comp hg))
      hk :)
  exact ((Primrec.cond hs ((he.pair he').pair (snd.comp hd))
    ((he'.pair he).pair (MarkedCode.primrec_constantsInv.comp (snd.comp hd)))).pair
    (list_cons.comp (hL.pair hs) (const []))).of_eq fun _ => rfl

/-- The numbers of mirrors below the vertices are primitive recursive. -/
theorem primrec_mirrorOffset : Primrec₂ mirrorOffset := by
  have h : Primrec fun p : PieceCode × ℕ =>
      (List.range p.2).foldl (fun s u => s + (p.1.kind u).1.length) 0 :=
    list_foldl (list_range.comp snd) (const 0) (nat_add.comp (fst.comp snd)
      (list_length.comp (fst.comp (primrec_kind.comp (fst.comp fst) (snd.comp snd))))).to₂
  refine (h.of_eq (g := fun p => mirrorOffset p.1 p.2) fun p => ?_).to₂
  induction p.2 with
  | zero => rfl
  | succ v ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [mirrorOffset, List.range_succ]

/-- The data of a vertex are primitive recursive. -/
theorem primrec_vertexWords : Primrec₂ vertexWords := by
  have hc : Primrec fun p : PieceCode × ℕ => p.1.1 := fst.comp fst
  have hv : Primrec fun p : PieceCode × ℕ => p.2 := snd
  have hg : Primrec fun p : PieceCode × ℕ => p.1.1.toGraphCode :=
    MarkedCode.primrec_toGraphCode.comp hc
  have hn : Primrec fun p : PieceCode × ℕ => List.range (p.1.1.toGraphCode.vertex p.2).1 :=
    list_range.comp (fst.comp (GraphCode.primrec_vertex.comp hg hv))
  have hk : Primrec fun p : PieceCode × ℕ => p.1.kind p.2 := primrec_kind.comp fst hv
  have hz : Primrec fun q : (PieceCode × ℕ) × ℕ => q.1 := fst
  have hi : Primrec fun q : (PieceCode × ℕ) × ℕ => q.2 := snd
  have hword : Primrec fun q : (PieceCode × ℕ) × ℕ =>
      q.1.1.1.toGraphCode.vertexWord q.1.2 [(q.2, true)] :=
    GraphCode.primrec_vertexWord.comp ((hg.comp hz).pair ((hv.comp hz).pair
      (list_cons.comp (hi.pair (const true)) (const []))))
  have hends : Primrec fun q : (PieceCode × ℕ) × ℕ =>
      (q.1.1.1.endNumber (q.1.2, q.2), q.1.1.1.endWords (q.1.2, q.2)) :=
    (MarkedCode.primrec_endNumber.comp (hc.comp hz) ((hv.comp hz).pair hi)).pair
      (MarkedCode.primrec_endWords.comp (hc.comp hz) ((hv.comp hz).pair hi))
  have hmirs : Primrec fun q : (PieceCode × ℕ) × ℕ =>
      (q.1.1.mirrorOffset q.1.2 + q.2, (q.1.1.kind q.1.2).1.getD q.2 []) :=
    (nat_add.comp (primrec_mirrorOffset.comp (fst.comp hz) (hv.comp hz)) hi).pair
      ((list_getD []).comp (fst.comp (hk.comp hz)) hi)
  have hpar : Primrec fun q : (PieceCode × ℕ) × ℕ =>
      wordParity q.1.1.1.toGraphCode.presentation.1 q.1.1.2.1
        (q.1.1.1.toGraphCode.vertexWord q.1.2 [(q.2, true)]) :=
    (primrec_wordParity.comp ((fst.comp (GraphCode.primrec_presentation.comp (hg.comp hz))).pair
      ((fst.comp (snd.comp (fst.comp hz))).pair hword)) :)
  exact ((list_map hn hword.to₂).pair
    ((list_map (list_range.comp (MarkedCode.primrec_numEnds.comp hc hv)) hends.to₂).pair
      ((list_map (list_range.comp (list_length.comp (fst.comp hk))) hmirs.to₂).pair
        (list_map hn hpar.to₂)))).to₂

/-- **The data of witnesses are primitive recursive.** -/
theorem primrec_witnessData : Primrec witnessData := by
  have hg : Primrec fun c : PieceCode => c.1.toGraphCode :=
    MarkedCode.primrec_toGraphCode.comp fst
  have hE : Primrec fun c : PieceCode => c.1.toGraphCode.numEdges :=
    list_length.comp (snd.comp hg)
  have hglue : Primrec fun q : PieceCode × ℕ => q.1.glueWord (q.2 / 2) (decide (q.2 % 2 = 0)) :=
    (primrec_glueWord.comp (fst.pair ((nat_div.comp snd (const 2)).pair
      (Primrec.eq.decide.comp (nat_mod.comp snd (const 2)) (const 0)))) :)
  exact ((GraphCode.primrec_presentation.comp hg).pair (fst.comp hg)).pair
    ((list_map (list_range.comp (list_length.comp (fst.comp fst))) primrec_vertexWords).pair
      (list_map (list_range.comp (nat_mul.comp (const 2) hE)) hglue.to₂))

end Computability

end LowDimensionalTopology.PieceCode
