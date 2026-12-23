import Canon.Lemmas.FareySet.FlipCover
import Canon.Lemmas.FareySet.Holonomy
import Canon.Lemmas.FareySet.LiftRigid
import Canon.Lemmas.FareySet.Marking
import Canon.Lemmas.QuantumTrace.Bridge.FaceReparam
import Canon.Lemmas.QuantumTrace.Bridge.Transport
import Canon.Lemmas.QuantumTrace.Components.FaceChain
import Canon.Lemmas.QuantumTrace.Isotopy.SameLift

/-!
# Following a chain of diagonal exchanges of the Farey set by straight exchanges

Two ideal triangulations of a connected surface `S`, both lifted to one universal cover
`p : X → S` with its Farey set `C`, are joined on the Farey set by a chain of diagonal
exchanges, up to a re-indexing of the edges
(`FareySet.IdealTriangulation.exists_reflTransGen_isFlip_label`).  This file follows such a
chain on the surface, inside a class `P` of ideal triangulations of `S` (the smooth ones, in
the application), by steps of a special kind: a re-parametrisation of the faces
(`Surface.IdealTriangulation.IsFaceReparam`), a straight diagonal exchange, and at the end an
isotopy that carries the faces onto the faces
(`FareySet.exists_homeomorph_faceMap_of_label_eq_map`).  The two triangulations are thus
joined by a sequence of straight diagonal exchanges and face-wise isotopies
(`Surface.IdealTriangulation.IsFaceMoveChain`), which is what the comparison of the quantum
traces along the sequence uses.

One property of the class is used, as a hypothesis: every triangulation in `P` has a
re-parametrisation in `P` all of whose straight diagonal exchanges are in `P`.

## Main statements

* `Surface.IdealTriangulation.IsFaceReparam.isFaceMoveChain`: a re-parametrisation is a
  face-wise isotopy step.
* `FareySet.IdealTriangulation.IsFlip.exists_isFaceMoveChain`: a diagonal exchange of the Farey
  set is followed on the surface by a re-parametrisation and a straight diagonal exchange.
* `FareySet.IdealTriangulation.exists_isFaceMoveChain_of_reflTransGen`: a chain of diagonal
  exchanges is followed on the surface.
* `FareySet.IdealTriangulation.isFaceMoveChain_of_hasFaceLifts`: two ideal triangulations in
  the class `P` that are lifted to one universal cover are joined by a sequence of straight
  diagonal exchanges and face-wise isotopies in the class.
-/

open Filter Topology Surface

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- **A re-parametrisation is a face-wise isotopy step.**  An ideal triangulation in a class
and a re-parametrisation of it in the class are joined by a sequence of one step: the isotopy
is constant, every face is carried onto itself and nothing is re-indexed. -/
theorem IsFaceReparam.isFaceMoveChain [DecidableEq F] {P : IdealTriangulation S F E → Prop}
    {T T' : IdealTriangulation S F E} (h : T.IsFaceReparam T') (hT : P T) (hT' : P T') :
    IsFaceMoveChain P T T' :=
  IsFaceMoveChain.reindex T T' (Equiv.refl E) (Equiv.refl F) (fun _ => 0) hT hT'
    (IsFaceIsotopic.of_faceMap_comp h.1 h.2)

end IdealTriangulation

end Surface

namespace FareySet

open IdealTriangulation

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {C : Type*} [CircularOrder C]
  {G : Type*} [Group G] [MulAction G C] [MulAction G X] {p : X → S} {cusp : C → Filter X}
  {ι : Type*} {n : ℕ}

namespace IdealTriangulation

variable [SimplyConnectedSpace X] {P : Surface.IdealTriangulation S (Fin n) ι → Prop}

/-- **A diagonal exchange of the Farey set, followed on the surface by a straight exchange.**
Let `P` be a class of ideal triangulations of the surface `S` in which every triangulation has
a re-parametrisation all of whose straight diagonal exchanges are in the class.  Let the lifted
triangulation `U'` differ from `U` by a diagonal exchange, and let `μ` in `P` be an ideal
triangulation of `S` of which `U` is the lift, with the map `π` of corners and lifts of its
faces.  Then `U'` is in the same way the lift of an ideal triangulation `μ'` in `P`, which is
joined to `μ` by a re-parametrisation and a straight diagonal exchange in `P`. -/
theorem IsFlip.exists_isFaceMoveChain {U U' : IdealTriangulation G p cusp ι} {i : ι}
    (hflip : U.IsFlip U' i)
    (hstep : ∀ μ : Surface.IdealTriangulation S (Fin n) ι, P μ →
      ∃ μ₁ : Surface.IdealTriangulation S (Fin n) ι, P μ₁ ∧ μ.IsFaceReparam μ₁ ∧
        ∀ (f₁ f₂ : Fin n) (k₁ k₂ : Fin 3) (hf : f₁ ≠ f₂)
          (hd : μ₁.side f₁ k₁ = μ₁.side f₂ k₂), P (μ₁.diagonalExchange hf hd))
    {μ : Surface.IdealTriangulation S (Fin n) ι} (hμ : P μ) {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G U.label μ.side π) (hL : HasFaceLifts p cusp U.label μ π) :
    ∃ (μ' : Surface.IdealTriangulation S (Fin n) ι) (π' : C × C × C → Fin n × Fin 3),
      P μ' ∧ IsCornerMap G U'.label μ'.side π' ∧ HasFaceLifts p cusp U'.label μ' π' ∧
        Surface.IdealTriangulation.IsFaceMoveChain P μ μ' := by
  have := U.isFareyAction
  obtain ⟨μ₁, hP₁, hrep, hex⟩ := hstep μ hμ
  have hπ₁ := hπ.of_isFaceReparam hrep
  have hL₁ := HasFaceLifts.of_isFaceReparam hL hrep
  obtain ⟨a, b, c, d, h, hlab⟩ := hflip.exists_isFlippableSquare
  obtain ⟨hf, hd, -, hout, c1, c2, c3, c4⟩ :=
    h.corner_map_flipLabel μ₁ π hπ₁.label_eq hπ₁.rotate hπ₁.surj hπ₁.eq_iff
  have hP' := hex _ _ _ _ hf hd
  refine ⟨μ₁.diagonalExchange hf hd, flipCorner G π a b c d, hP', ?_, ?_, ?_⟩
  · rw [hlab]
    exact ⟨c1, c2, c3, c4⟩
  · rw [hlab]
    exact h.lift_flipLabel μ₁ π hπ₁.eq_iff hf hd hout hL₁
  · exact Surface.IdealTriangulation.IsFaceMoveChain.trans μ μ₁ _
      (hrep.isFaceMoveChain hμ hP₁)
      (Surface.IdealTriangulation.IsFaceMoveChain.exchange μ₁ _ _ _ _ hf hd hP₁ hP')

/-- **A chain of diagonal exchanges of the Farey set, followed on the surface by straight
exchanges.**  Let `P` be a class of ideal triangulations of the surface `S` in which every
triangulation has a re-parametrisation all of whose straight diagonal exchanges are in the
class.  Let the lifted triangulations `U` and `U'` be joined by a chain of diagonal exchanges,
and let `μ` in `P` be an ideal triangulation of `S` of which `U` is the lift, with the map `π`
of corners and lifts of its faces.  Then `U'` is in the same way the lift of an ideal
triangulation `μ'` in `P`, which is joined to `μ` by a sequence of re-parametrisations and
straight diagonal exchanges in `P`. -/
theorem exists_isFaceMoveChain_of_reflTransGen {U U' : IdealTriangulation G p cusp ι}
    (hchain : Relation.ReflTransGen
      (fun V V' : IdealTriangulation G p cusp ι => ∃ i, V.IsFlip V' i) U U')
    (hstep : ∀ μ : Surface.IdealTriangulation S (Fin n) ι, P μ →
      ∃ μ₁ : Surface.IdealTriangulation S (Fin n) ι, P μ₁ ∧ μ.IsFaceReparam μ₁ ∧
        ∀ (f₁ f₂ : Fin n) (k₁ k₂ : Fin 3) (hf : f₁ ≠ f₂)
          (hd : μ₁.side f₁ k₁ = μ₁.side f₂ k₂), P (μ₁.diagonalExchange hf hd))
    {μ : Surface.IdealTriangulation S (Fin n) ι} (hμ : P μ) {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G U.label μ.side π) (hL : HasFaceLifts p cusp U.label μ π) :
    ∃ (μ' : Surface.IdealTriangulation S (Fin n) ι) (π' : C × C × C → Fin n × Fin 3),
      P μ' ∧ IsCornerMap G U'.label μ'.side π' ∧ HasFaceLifts p cusp U'.label μ' π' ∧
        Surface.IdealTriangulation.IsFaceMoveChain P μ μ' := by
  induction hchain with
  | refl =>
    exact ⟨μ, π, hμ, hπ, hL, Surface.IdealTriangulation.IsFaceMoveChain.of_sameFace hμ hμ
      fun f => Surface.IdealTriangulation.SameFace.refl μ f⟩
  | tail _ hlast ih =>
    obtain ⟨μ', π', hP', hπ', hL', hc⟩ := ih
    obtain ⟨i, hi⟩ := hlast
    obtain ⟨μ'', π'', hP'', hπ'', hL'', hc'⟩ := hi.exists_isFaceMoveChain hstep hP' hπ' hL'
    exact ⟨μ'', π'', hP'', hπ'', hL'',
      Surface.IdealTriangulation.IsFaceMoveChain.trans μ μ' μ'' hc hc'⟩

/-- **Two lifted triangulations in a class are joined by a sequence of straight exchanges and
face-wise isotopies in the class.**  Let `T` be an ideal triangulation on the Farey set of the
surface `S`, in the universal cover `p`, and let `P` be a class of ideal triangulations of `S`
in which every triangulation has a re-parametrisation all of whose straight diagonal exchanges
are in the class.  Let `lam` in `P` be a triangulation of which `T` is the lift, and let `lam'`
in `P` be a triangulation of which a labelling `label₁` of the pairs of cusps with the laws of
a lifted triangulation is the lift, both with maps of corners and lifts of the faces.  Then
`lam` and `lam'` are joined by a sequence of straight diagonal exchanges and of face-wise
isotopies and re-indexings of triangulations in `P`. -/
theorem isFaceMoveChain_of_hasFaceLifts [T2Space S] (T : IdealTriangulation G p cusp ι)
    (hstep : ∀ μ : Surface.IdealTriangulation S (Fin n) ι, P μ →
      ∃ μ₁ : Surface.IdealTriangulation S (Fin n) ι, P μ₁ ∧ μ.IsFaceReparam μ₁ ∧
        ∀ (f₁ f₂ : Fin n) (k₁ k₂ : Fin 3) (hf : f₁ ≠ f₂)
          (hd : μ₁.side f₁ k₁ = μ₁.side f₂ k₂), P (μ₁.diagonalExchange hf hd))
    {lam lam' : Surface.IdealTriangulation S (Fin n) ι} (hlam : P lam) (hlam' : P lam')
    {π : C × C × C → Fin n × Fin 3} (hπ : IsCornerMap G T.label lam.side π)
    (hL : HasFaceLifts p cusp T.label lam π) {label₁ : Sym2 C → Option ι}
    {π₁ : C × C × C → Fin n × Fin 3} (hT₁ : IsLabelling G label₁)
    (hπ₁ : IsCornerMap G label₁ lam'.side π₁) (hL₁ : HasFaceLifts p cusp label₁ lam' π₁) :
    Surface.IdealTriangulation.IsFaceMoveChain P lam lam' := by
  have := T.isFareyAction
  have := T.finite_index
  -- the second labelling is an ideal triangulation on the Farey set
  have hex : ∀ i : ι, ∃ s : Sym2 C, label₁ s = some i := by
    intro i
    obtain ⟨f, k, hfk⟩ := lam'.side_surjective i
    obtain ⟨v, x, y, hc, hq⟩ := hπ₁.surj (f, k)
    exact ⟨s(v, x), by rw [hπ₁.label_eq v x y hc, hq, hfk]⟩
  obtain ⟨T₁, hT₁l⟩ := T.exists_label_eq_of_laws label₁ hT₁.label_smul hT₁.exists_smul_eq hex
    hT₁.label_eq_none_of_isDiag hT₁.not_crosses hT₁.finite_crosses hT₁.exists_crosses
  -- the chain of diagonal exchanges, followed on the surface
  obtain ⟨α, U, hchain, hl⟩ := exists_reflTransGen_isFlip_label T T₁
  obtain ⟨μ, πμ, hPμ, hπμ, hLμ, hmove⟩ :=
    exists_isFaceMoveChain_of_reflTransGen hchain hstep hlam hπ hL
  have hUl : ∀ s, U.label s = (label₁ s).map α.symm := fun s => by
    rw [hl s, ← hT₁l]
    rfl
  have hl₁ : ∀ s, label₁ s = (U.label s).map α := fun s => by
    rw [hUl s, Option.map_map]
    simp
  -- the last triangulation of the chain is isotopic to the second one, face by face
  obtain ⟨φ, r, k, -, hside, hk, hedge, hface⟩ :=
    exists_homeomorph_faceMap_of_label_eq_map U.isQuotientCoveringMap U.disjoint_cusp
      U.map_smul_cusp (fun l h1 h2 h3 => U.exists_le_cusp l h1 h3 h2) U.isLabelling hπμ hπ₁
      hLμ hL₁ α hl₁
  exact Surface.IdealTriangulation.IsFaceMoveChain.trans lam μ lam' hmove
    (Surface.IdealTriangulation.IsFaceMoveChain.reindex μ lam' α φ r hPμ hlam'
      ⟨hside, k, hk, hedge, hface⟩)

end IdealTriangulation

end FareySet
