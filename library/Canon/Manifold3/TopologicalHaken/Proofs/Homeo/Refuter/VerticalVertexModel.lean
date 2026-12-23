/-
Models of the vertices whose stabilisers are vertical groups.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Circles
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.CodeOfShape
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.CodePresentation
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Moves
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexModel
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VerticalModel

/-!
# Models of vertical vertices

Let the stabiliser of a vertex be the group of a vertical code, so that the edges at the vertex
are stabilised by conjugates of the tori at the circles without reflections and of the pairs along
the chains, one orbit for each.  A presentation of the code then gives a model of the vertex, with
these ends glued and the tori at the mirrors free.

## Main results

* `LowDimensionalTopology.Refuter.exists_vertexModel_vertical`, from a code.
* `LowDimensionalTopology.Refuter.exists_vertexModel_of_shape`, from a shape.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.SeifertBordered
open LowDimensionalTopology.Splitting MulAction DihedralGroup

noncomputable section

namespace LowDimensionalTopology.Fibred.VerticalCode

variable {c : VerticalCode}

/-- The end at a number has one position. -/
theorem position_eq_of_endNum_eq (hc : c.IsValid) {j j' : Fin c.numCircles} {i i' : ℕ}
    (hi : i < (circleEnds (c.circle j)).length) (hi' : i' < (circleEnds (c.circle j')).length)
    (h : c.endNum j i = c.endNum j' i') : j = j' ∧ i = i' := by
  have hnd := List.nodup_flatMap.1 hc.nodup
  have hmem : ∀ (k : Fin c.numCircles) {l : ℕ}, l < (circleEnds (c.circle k)).length →
      c.endNum k l ∈ circleEnds (c.circle k) := fun k l hl => by
    rw [endNum, List.getD_eq_getElem _ _ hl]
    exact List.getElem_mem hl
  have hcirc : ∀ k : Fin c.numCircles, c.circle k = c.2.2[(k : ℕ)]'k.isLt := fun k =>
    List.getD_eq_getElem _ _ k.isLt
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · have h1 := List.pairwise_iff_getElem.1 hnd.2 j j' j.isLt j'.isLt hlt
    rw [Function.onFun, ← hcirc, ← hcirc] at h1
    exact absurd (h ▸ hmem j' hi') fun hm => h1 (hmem j hi) hm
  · rw [endNum, endNum, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h
    exact ⟨rfl, (hnd.1 _ (circle_mem j)).getElem_inj_iff.1 h⟩
  · have h1 := List.pairwise_iff_getElem.1 hnd.2 j' j j'.isLt j.isLt hlt
    rw [Function.onFun, ← hcirc, ← hcirc] at h1
    exact absurd (h ▸ hmem j' hi') fun hm => h1 hm (hmem j hi)

/-- A mirror has one circle. -/
theorem circle_eq_of_circleMirror_eq (hc : c.IsValid) {j j' : Fin c.numCircles} {k : ℕ}
    (h : circleMirror (c.circle j) = some k) (h' : circleMirror (c.circle j') = some k) :
    j = j' := by
  have hnd := List.pairwise_filterMap.1 hc.nodup_mirrors
  have hcirc : ∀ k : Fin c.numCircles, c.circle k = c.2.2[(k : ℕ)]'k.isLt := fun k =>
    List.getD_eq_getElem _ _ k.isLt
  rw [hcirc] at h h'
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · exact absurd rfl (List.pairwise_iff_getElem.1 hnd j j' j.isLt j'.isLt hlt k h k h')
  · rfl
  · exact absurd rfl (List.pairwise_iff_getElem.1 hnd j' j j'.isLt j.isLt hlt k h' k h)

/-- The end of a circle without a chain or of a pair is within its circle. -/
theorem position_lt (hc : c.IsValid) (j : Fin c.numCircles) :
    (¬ Chained c.full c.len j → 0 < (circleEnds (c.circle j)).length) ∧
      ∀ i : Fin (c.len j), c.full j = false → (i : ℕ) < (circleEnds (c.circle j)).length :=
  ⟨fun hj => by rw [(length_circleEnds hc j).2 hj]; exact one_pos,
    fun i hf => by rw [(length_circleEnds hc j).1 ⟨hf, i.pos⟩]; exact i.isLt⟩

/-- A circle without a chain is no position of a pair. -/
theorem torus_ne_pair (hc : c.IsValid) {j j' : Fin c.numCircles}
    (hj : ¬ Chained c.full c.len j) (hf : c.full j' = false) (i : Fin (c.len j')) :
    c.endNum j 0 ≠ c.endNum j' i := fun h => by
  obtain ⟨rfl, -⟩ := position_eq_of_endNum_eq hc ((position_lt hc j).1 hj)
    ((position_lt hc j').2 i hf) h
  exact hj ⟨hf, i.pos⟩

end LowDimensionalTopology.Fibred.VerticalCode

namespace LowDimensionalTopology.Refuter

variable {O : Type} [Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)} {x : X}

/-- A conjugate that inverts an element carries the inverse back to it. -/
theorem conj_inv_eq {G : Type} [Group G] {w a : G} (h : w * a * w⁻¹ = a⁻¹) :
    w * a⁻¹ * w⁻¹ = a := by
  rw [← conj_inv, h, inv_inv]

/-- A conjugate of a marked end. -/
theorem range_map_conj {G : Type} [Group G] (w : G) (m : MarkedEnd G) (a : G) :
    a ∈ (m.map (MulAut.conj w).toMonoidHom).range ↔ w⁻¹ * a * w ∈ m.range := by
  rw [MarkedEnd.range_map, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

/-- **A vertex with the group of a vertical code has a model.** -/
theorem exists_vertexModel_vertical {c : VerticalCode} (hc : c.IsValid) {P : Presentation}
    (π : listedGroup P ≃* c.Group) (e : c.Group ≃* stabilizer O x)
    (hχ : ∀ a, χ (e a : O) = MirrorGroup.parity _ a) (edge : ℕ → X)
    (hadj : ∀ k ∈ c.allEnds, (∀ j, c.full j = true → k ≠ c.endNum j 0) → T.Adj x (edge k))
    (htorus : ∀ j, c.len j = 0 → ∃ w, ∀ a, (e a : O) • edge (c.endNum j 0) = edge (c.endNum j 0) ↔
      w⁻¹ * a * w ∈ (verticalTorusEnd j : TorusEnd →* c.Group).range)
    (hpair : ∀ j (i : Fin (c.len j)), c.full j = false → ∃ w, ∀ a,
      (e a : O) • edge (c.endNum j i) = edge (c.endNum j i) ↔
        w⁻¹ * a * w ∈ (verticalAnnulusEnd i.pos (i : ℕ) : AnnulusEnd →* c.Group).range)
    (hinj : ∀ k ∈ c.allEnds, ∀ k' ∈ c.allEnds, (∀ j, c.full j = true → k ≠ c.endNum j 0) →
      (∀ j, c.full j = true → k' ≠ c.endNum j 0) →
      ∀ a, (e a : O) • edge k = edge k' → k = k')
    (hcover : ∀ y, T.Adj x y → ∃ k ∈ c.allEnds, (∀ j, c.full j = true → k ≠ c.endNum j 0) ∧
      ∃ a, (e a : O) • edge k = y) :
    ∃ (M : VertexModel T χ x) (ψ : c.Group ≃* listedGroup M.presentation),
      M.presentation = P ∧ IsVerticalModel c M.vertex ψ ∧ (∀ a, M.equiv (ψ a) = e a) ∧
      M.vertex.fibre = ψ (vIncl fibre) ∧ M.vertex.mirrors.Nodup ∧ M.edge = edge ∧
      (∀ k, k ∈ M.glued ↔ k ∈ c.allEnds ∧ ∀ j, c.full j = true → k ≠ c.endNum j 0) ∧
      ∀ small : Prop, ¬small → IsStandardVertex { M.vertex with ends := M.glued } small := by
  classical
  -- the marks, conjugated to the groups of the edges
  have key : ∀ k, ∃ μ : MarkedEnd c.Group, k ∈ c.allEnds →
      μ.Injective ∧ (∃ p, coordVal μ p = vIncl fibre) ∧
      ((∀ j, c.full j = true → k ≠ c.endNum j 0) →
        ∀ a, a ∈ μ.range ↔ (e a : O) • edge k = edge k) ∧
      ((∃ j, ¬ Chained c.full c.len j ∧ k = c.endNum j 0 ∧
          ∃ w, μ = .inl ((MulAut.conj w).toMonoidHom.comp (verticalTorusEnd j))) ∨
        ∃ j, ∃ i : Fin (c.len j), c.full j = false ∧ k = c.endNum j i ∧ ∃ w,
          μ = .inr ((MulAut.conj w).toMonoidHom.comp (verticalAnnulusEnd i.pos (i : ℕ)))) := by
    intro k
    by_cases hk : k ∈ c.allEnds
    swap
    · exact ⟨.inl 1, fun h => absurd h hk⟩
    rcases VerticalCode.mem_allEnds hc hk with ⟨j, hj, rfl⟩ | ⟨j, i, hf, rfl⟩
    · obtain ⟨w, hw⟩ : ∃ w, (∀ l, c.full l = true → c.endNum j 0 ≠ c.endNum l 0) →
          ∀ a, w⁻¹ * a * w ∈ (verticalTorusEnd j : TorusEnd →* c.Group).range ↔
            (e a : O) • edge (c.endNum j 0) = edge (c.endNum j 0) := by
        by_cases h0 : c.len j = 0
        · exact (htorus j h0).imp fun w hw _ a => (hw a).symm
        · refine ⟨1, fun h => absurd rfl (h j ?_)⟩
          by_contra hf
          exact hj ⟨by simpa using hf, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, w * coordVal (.inl (verticalTorusEnd j)) q * w⁻¹ = vIncl fibre := by
        rcases conj_vIncl_fibre_eq w with h | h
        · exact ⟨(0, 1), by simpa [coordVal, verticalTorusEnd, periphHom] using h⟩
        · exact ⟨(0, -1), by simpa [coordVal, verticalTorusEnd, periphHom] using conj_inv_eq h⟩
      refine ⟨.inl ((MulAut.conj w).toMonoidHom.comp (verticalTorusEnd j)), fun _ => ⟨?_,
        ⟨q, hq⟩, fun h a => ?_, Or.inl ⟨j, hj, rfl, w, rfl⟩⟩⟩
      · exact (MulAut.conj w).injective.comp (injective_verticalTorusEnd
          fun p q hpq => hc.shape.periph_fibre_indep hj hpq)
      · exact (range_map_conj w (.inl (verticalTorusEnd j)) a).trans (hw h a)
    · obtain ⟨w, hw⟩ := hpair j i hf
      obtain ⟨q, hq⟩ : ∃ q,
          w * coordVal (.inr (verticalAnnulusEnd i.pos (i : ℕ))) q * w⁻¹ = vIncl fibre := by
        rcases conj_vIncl_fibre_eq w with h | h
        · refine ⟨(1, 0), ?_⟩
          change w * verticalAnnulusEnd i.pos (i : ℕ) (Multiplicative.ofAdd (1 : ℤ), 1) * w⁻¹ = _
          simpa [verticalAnnulusEnd_central] using h
        · refine ⟨(-1, 0), ?_⟩
          change w * verticalAnnulusEnd i.pos (i : ℕ) (Multiplicative.ofAdd (-1 : ℤ), 1) * w⁻¹ = _
          simpa [verticalAnnulusEnd_central] using conj_inv_eq h
      refine ⟨.inr ((MulAut.conj w).toMonoidHom.comp (verticalAnnulusEnd i.pos (i : ℕ))),
        fun _ => ⟨?_, ⟨q, hq⟩, fun h a => ?_, Or.inr ⟨j, i, hf, rfl, w, rfl⟩⟩⟩
      · exact (MulAut.conj w).injective.comp (injective_verticalAnnulusEnd i.pos _
          hc.shape.ne_zero hf (hc.shape.periph_period ⟨hf, i.pos⟩))
      · exact (range_map_conj w (.inr (verticalAnnulusEnd i.pos (i : ℕ))) a).trans (hw a).symm
  choose μ hinjμ hcoord hrange hdesc using key
  let mir : ℕ → c.Group := fun k =>
    if h : ∃ j : Fin c.numCircles, ∃ _ : Fin (c.len j), circleMirror (c.circle j) = some k then
      vMirror ⟨h.choose, h.choose_spec.choose⟩
    else 1
  let Y : MarkedVertex (listedGroup P) :=
    { parity := (MirrorGroup.parity _).comp π.toMonoidHom
      mark := fun k => (μ k).map π.symm.toMonoidHom
      ends := c.allEnds
      mirror := fun k => π.symm (mir k)
      mirrors := c.allMirrors
      fibre := π.symm (vIncl fibre) }
  have hmodel : IsVerticalModel c Y π.symm := by
    refine ⟨hc, fun a => by simp [Y], fun k => Iff.rfl, fun k => Iff.rfl, fun j hj => ?_,
      fun j i hf => ?_, fun j k hk i => ?_⟩
    · rcases hdesc _ (VerticalCode.endNum_zero_mem hc hj) with
        ⟨j', hj', he, w, hm⟩ | ⟨j', i', hf', he, -⟩
      · obtain ⟨rfl, -⟩ := VerticalCode.position_eq_of_endNum_eq hc
          ((VerticalCode.position_lt hc j).1 hj) ((VerticalCode.position_lt hc j').1 hj') he
        refine ⟨_, congrArg (MarkedEnd.map π.symm.toMonoidHom) hm, π.symm w, fun y => ?_⟩
        simp
      · exact absurd he (VerticalCode.torus_ne_pair hc hj hf' i')
    · rcases hdesc _ (VerticalCode.endNum_pair_mem hc hf i) with
        ⟨j', hj', he, -⟩ | ⟨j', i', hf', he, w, hm⟩
      · exact absurd he.symm (VerticalCode.torus_ne_pair hc hj' hf i)
      · obtain ⟨rfl, hii⟩ := VerticalCode.position_eq_of_endNum_eq hc
          ((VerticalCode.position_lt hc j).2 i hf) ((VerticalCode.position_lt hc j').2 i' hf') he
        obtain rfl := Fin.ext hii
        refine ⟨_, congrArg (MarkedEnd.map π.symm.toMonoidHom) hm, π.symm w, fun y => ?_⟩
        simp
    · have h : ∃ j : Fin c.numCircles, ∃ _ : Fin (c.len j), circleMirror (c.circle j) = some k :=
        ⟨j, i, hk⟩
      have hj := VerticalCode.circle_eq_of_circleMirror_eq hc hk h.choose_spec.choose_spec
      have h1 : c.len j ≤ 1 := (hc.shape.full_len j (by simp [VerticalCode.full, hk])).le
      have : (⟨h.choose, h.choose_spec.choose⟩ : Σ j, Fin (c.len j)) = ⟨j, i⟩ := by
        have key : ∀ (l : Fin c.numCircles) (i' : Fin (c.len l)), j = l →
            (⟨l, i'⟩ : Σ j, Fin (c.len j)) = ⟨j, i⟩ := by
          rintro l i' rfl
          rw [show i' = i from Fin.ext (by have := i.isLt; have := i'.isLt; omega)]
        exact key _ _ hj
      simp only [Y, mir, dif_pos h, this]
      exact IsConj.refl _
  refine ⟨{
    presentation := P
    equiv := π.trans e
    vertex := Y
    glued := c.allEnds.filter fun k => decide (∀ j, c.full j = true → k ≠ c.endNum j 0)
    edge := edge
    glued_subset := fun k hk => (List.mem_filter.1 hk).1
    nodup := hc.nodup
    parity_eq := fun a => by simp [Y, hχ]
    injective := fun k hk => ?_
    adj := fun k hk => ?_
    range_iff := fun k hk a => ?_
    orbit_inj := fun k hk k' hk' a ha => ?_
    orbit_cover := fun y hy => ?_
    fibre_coord := fun _ k hk => ?_ }, π.symm, rfl, hmodel, fun a => by simp, rfl,
    hc.nodup_mirrors, rfl,
    fun k => by simp, fun small hsmall => ?_⟩
  · have h1 := hinjμ k hk
    change MarkedEnd.Injective ((μ k).map π.symm.toMonoidHom)
    revert h1
    rcases μ k with m | m <;> exact fun h1 => π.symm.injective.comp h1
  · obtain ⟨hk, hfull⟩ := List.mem_filter.1 hk
    exact hadj k hk (of_decide_eq_true hfull)
  · obtain ⟨hk, hfull⟩ := List.mem_filter.1 hk
    change a ∈ ((μ k).map π.symm.toMonoidHom).range ↔ _
    rw [MarkedEnd.range_map, Subgroup.mem_map_equiv, MulEquiv.symm_symm]
    exact hrange k hk (of_decide_eq_true hfull) (π a)
  · obtain ⟨hk, hfull⟩ := List.mem_filter.1 hk
    obtain ⟨hk', hfull'⟩ := List.mem_filter.1 hk'
    exact hinj k hk k' hk' (of_decide_eq_true hfull) (of_decide_eq_true hfull') (π a) ha
  · obtain ⟨k, hk, hfull, a, ha⟩ := hcover y hy
    exact ⟨k, List.mem_filter.2 ⟨hk, decide_eq_true hfull⟩, π.symm a, by simpa using ha⟩
  · obtain ⟨p, hp⟩ := hcoord k hk
    refine ⟨p, ?_⟩
    change coordVal ((μ k).map π.symm.toMonoidHom) p = π.symm (vIncl fibre)
    rw [← hp]
    rcases μ k with m | m <;> rfl
  · have h := isStandardVertex_verticalModel hmodel hsmall (Or.inl rfl)
      (glued := c.allEnds.filter fun k => decide (∀ j, c.full j = true → k ≠ c.endNum j 0))
      fun j hj hmem => ?_
    swap
    · refine of_decide_eq_true (List.mem_filter.1 hmem).2 ⟨j, lt_of_not_ge fun hge => ?_⟩ hj rfl
      rw [VerticalCode.circle, List.getD_eq_default _ _ hge] at hj
      simp [circleMirror] at hj
    convert h using 2
    refine List.filter_congr fun k hk => ?_
    simp [hk]

/-- **A vertex with the group of a vertical shape has a model**, presented by a code. -/
theorem exists_vertexModel_of_shape {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    {full : Fin n → Bool} {len : Fin n → ℕ} (hs : IsVerticalShape ε g α β full len)
    (e : VerticalGroup ε g α β full len ≃* stabilizer O x)
    (hχ : ∀ a, χ (e a : O) = MirrorGroup.parity _ a)
    (torusEdge : Fin n → X) (pairEdge : (Σ j, Fin (len j)) → X)
    (htorus : ∀ j, len j = 0 → T.Adj x (torusEdge j) ∧ ∃ w, ∀ a,
      (e a : O) • torusEdge j = torusEdge j ↔ w⁻¹ * a * w ∈
        (verticalTorusEnd j : TorusEnd →* VerticalGroup ε g α β full len).range)
    (hpair : ∀ p : Σ j, Fin (len j), full p.1 = false → T.Adj x (pairEdge p) ∧ ∃ w, ∀ a,
      (e a : O) • pairEdge p = pairEdge p ↔ w⁻¹ * a * w ∈ (verticalAnnulusEnd p.2.pos
        (p.2 : ℕ) : AnnulusEnd →* VerticalGroup ε g α β full len).range)
    (hinjT : ∀ j j', len j = 0 → len j' = 0 →
      ∀ a, (e a : O) • torusEdge j = torusEdge j' → j = j')
    (hinjP : ∀ p p' : Σ j, Fin (len j), full p.1 = false → full p'.1 = false →
      ∀ a, (e a : O) • pairEdge p = pairEdge p' → p = p')
    (hne : ∀ j (p : Σ j, Fin (len j)), len j = 0 → full p.1 = false →
      ∀ a, (e a : O) • torusEdge j ≠ pairEdge p)
    (hcover : ∀ y, T.Adj x y → (∃ j, len j = 0 ∧ ∃ a, (e a : O) • torusEdge j = y) ∨
      ∃ p : Σ j, Fin (len j), full p.1 = false ∧ ∃ a, (e a : O) • pairEdge p = y) :
    ∃ (c : VerticalCode) (M : VertexModel T χ x) (ψ : c.Group ≃* listedGroup M.presentation),
      M.presentation = c.presentation ∧ IsVerticalModel c M.vertex ψ ∧
        M.vertex.fibre = ψ (vIncl fibre) ∧ M.fibreVal = (e (vIncl fibre) : O) ∧
        M.vertex.mirrors.Nodup ∧
        (∀ k, k ∈ M.glued ↔ k ∈ c.allEnds ∧ ∀ j, c.full j = true → k ≠ c.endNum j 0) ∧
        ∀ small : Prop, ¬small → IsStandardVertex { M.vertex with ends := M.glued } small := by
  classical
  obtain ⟨c, hc, h1, hr, hn, hα, hβ, hf, hl⟩ := hs.exists_code
  subst hr hn
  obtain rfl : α = c.orders := hα.symm
  obtain rfl : β = c.invariants := hβ.symm
  obtain rfl : full = c.full := hf.symm
  obtain rfl : len = c.len := hl.symm
  obtain ⟨rfl, rfl⟩ : c.1.1 = ε ∧ c.1.2 = g := ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  obtain ⟨π, -⟩ := c.exists_presentation_iso
  let edge : ℕ → X := fun k =>
    if h : ∃ j : Fin c.numCircles, c.len j = 0 ∧ k = c.endNum j 0 then torusEdge h.choose
    else if h : ∃ p : Σ j, Fin (c.len j), c.full p.1 = false ∧ k = c.endNum p.1 p.2 then
      pairEdge h.choose
    else x
  have hnc : ∀ {j}, c.len j = 0 → ¬ Chained c.full c.len j := fun h0 hC => absurd hC.2 (by omega)
  have hT : ∀ j : Fin c.numCircles, c.len j = 0 → edge (c.endNum j 0) = torusEdge j := by
    intro j h0
    have h : ∃ l : Fin c.numCircles, c.len l = 0 ∧ c.endNum j 0 = c.endNum l 0 := ⟨j, h0, rfl⟩
    refine (dif_pos h).trans (congrArg torusEdge ?_)
    exact (VerticalCode.position_eq_of_endNum_eq hc ((VerticalCode.position_lt hc _).1 (hnc h0))
      ((VerticalCode.position_lt hc _).1 (hnc h.choose_spec.1)) h.choose_spec.2).1.symm
  have hP : ∀ p : Σ j, Fin (c.len j), c.full p.1 = false →
      edge (c.endNum p.1 p.2) = pairEdge p := by
    intro p hp
    have h : ∃ q : Σ j, Fin (c.len j), c.full q.1 = false ∧
        c.endNum p.1 p.2 = c.endNum q.1 q.2 := ⟨p, hp, rfl⟩
    refine (dif_neg fun ⟨j, h0, he⟩ => VerticalCode.torus_ne_pair hc (hnc h0) hp p.2 he.symm).trans
      ((dif_pos h).trans (congrArg pairEdge ?_))
    obtain ⟨hq, he⟩ := h.choose_spec
    generalize h.choose = q at hq he ⊢
    obtain ⟨j, i⟩ := p
    obtain ⟨j', i'⟩ := q
    obtain ⟨rfl, hii⟩ := VerticalCode.position_eq_of_endNum_eq hc
      ((VerticalCode.position_lt hc j).2 i hp) ((VerticalCode.position_lt hc j').2 i' hq) he
    rw [Fin.ext hii]
  have hcases : ∀ k ∈ c.allEnds, (∀ j, c.full j = true → k ≠ c.endNum j 0) →
      (∃ j : Fin c.numCircles, c.len j = 0 ∧ k = c.endNum j 0 ∧ edge k = torusEdge j) ∨
        ∃ p : Σ j, Fin (c.len j), c.full p.1 = false ∧ k = c.endNum p.1 p.2 ∧
          edge k = pairEdge p := by
    intro k hk hfull
    rcases VerticalCode.mem_allEnds hc hk with ⟨j, hj, rfl⟩ | ⟨j, i, hji, rfl⟩
    · have h0 : c.len j = 0 := by
        by_contra h0
        rcases Bool.eq_false_or_eq_true (c.full j) with h | h
        · exact hfull j h rfl
        · exact hj ⟨h, by omega⟩
      exact Or.inl ⟨j, h0, rfl, hT j h0⟩
    · exact Or.inr ⟨⟨j, i⟩, hji, rfl, hP ⟨j, i⟩ hji⟩
  refine (exists_vertexModel_vertical hc π.symm e hχ edge (fun k hk hfull => ?_) (fun j h0 => ?_)
    (fun j i hji => ?_) (fun k hk k' hk' hfull hfull' a ha => ?_) fun y hy => ?_).elim
    fun M ⟨ψ, hP', hmodel, hψ, hfib, hnd, _, hglued, hstd⟩ =>
      ⟨c, M, ψ, hP', hmodel, hfib, by rw [VertexModel.fibreVal, hfib, hψ], hnd, hglued, hstd⟩
  · rcases hcases k hk hfull with ⟨j, h0, -, he⟩ | ⟨p, hp, -, he⟩ <;> rw [he]
    exacts [(htorus j h0).1, (hpair p hp).1]
  · rw [hT j h0]
    exact (htorus j h0).2
  · rw [hP ⟨j, i⟩ hji]
    exact (hpair ⟨j, i⟩ hji).2
  · rcases hcases k hk hfull with ⟨j, h0, rfl, he⟩ | ⟨p, hp, rfl, he⟩ <;>
      rcases hcases k' hk' hfull' with ⟨j', h0', rfl, he'⟩ | ⟨p', hp', rfl, he'⟩ <;>
      rw [he, he'] at ha
    · rw [hinjT j j' h0 h0' a ha]
    · exact absurd ha (hne j p' h0 hp' a)
    · refine absurd (smul_left_cancel (e a : O) (?_ : (e a : O) • (e a⁻¹ : O) • torusEdge j' =
        (e a : O) • pairEdge p)) (hne j' p h0' hp a⁻¹)
      rw [smul_smul, ← Subgroup.coe_mul, ← map_mul, mul_inv_cancel, map_one, Subgroup.coe_one,
        one_smul, ha]
    · rw [hinjP p p' hp hp' a ha]
  · rcases hcover y hy with ⟨j, h0, a, ha⟩ | ⟨p, hp, a, ha⟩
    · refine ⟨_, VerticalCode.endNum_zero_mem hc (hnc h0), fun l hl he => ?_,
        a, by rwa [hT j h0]⟩
      obtain ⟨rfl, -⟩ := VerticalCode.position_eq_of_endNum_eq hc
        ((VerticalCode.position_lt hc _).1 (hnc h0))
        ((VerticalCode.position_lt hc _).1 (not_chained_of_full hl)) he
      have := hc.shape.full_len j hl
      omega
    · exact ⟨_, VerticalCode.endNum_pair_mem hc hp p.2, fun l hl he =>
        VerticalCode.torus_ne_pair hc (not_chained_of_full hl) hp p.2 he.symm, a, by rwa [hP p hp]⟩

end LowDimensionalTopology.Refuter
