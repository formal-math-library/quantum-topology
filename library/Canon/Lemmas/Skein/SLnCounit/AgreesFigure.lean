/-
Resolved drawings of drawings that agree outside a set agree there.
-/
import Canon.Lemmas.Skein.SLnCounit.ResolvedPoints

/-!
# Agreement of resolved drawings

Two drawings with choices that agree outside a closed set, in both directions, have the same end
pieces there: legs at matched vertices come in the same order of angles.  So at small sizes the
resolved diagrams have the same oriented framed points outside the set up to the level `1/2`, the
same coupons outside, and, when no end point lies in the set, the same figures outside.

## Main results

* `Skein.SLnCounit.Drawing.AgreesOutside.endPiece_eq`: matched ends have the same pieces.
* `Skein.SLnCounit.Drawing.AgreesOutside.topBoundary_eq`: end points outside have the same slots.
* `Skein.SLnCounit.Drawing.AgreesOutside.eventually_figure_subset`: agreement at small sizes.
* `Skein.SLnCounit.Drawing.AgreesOutside.eventually_figure_outside_eq`: the figures outside.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ} [NeZero n] {N N' : Net n}

/-- Different vertices of a drawing of a web have different points. -/
theorem Drawing.IsGood.vertexPos_injective {D : Drawing N} (hD : D.IsGood) :
    Function.Injective (vertexPos D) := by
  intro c c' he
  obtain ⟨⟨⟨j, b⟩, hx⟩, hkx⟩ : ∃ x, N.legEquiv c 0 = x := ⟨_, rfl⟩
  obtain ⟨⟨⟨j', b'⟩, hy⟩, hky⟩ : ∃ y, N.legEquiv c' 0 = y := ⟨_, rfl⟩
  have he' : D.edge j (endTime b) = D.edge j' (endTime b') := by
    rw [vertexPos, vertexPos, hkx, hky] at he
    exact he
  have hb : ∀ {a a' : Bool}, endTime a = endTime a' → a = a' := by
    intro a a'
    cases a <;> cases a' <;> simp [endTime]
  rcases hD.embedded.edge_injective j j' _ (endTime_mem_unit b) _ (endTime_mem_unit b') he' with
    ⟨rfl, h2⟩ | ⟨e, e', u, h1, h2, hu, hu'⟩
  · obtain rfl := hb h2
    exact Sum.inr.inj (hx.symm.trans hy)
  · obtain rfl := hb h1
    obtain rfl := hb h2
    exact (Sum.inr.inj (hx.symm.trans hu)).trans (Sum.inr.inj (hu'.symm.trans hy))

/-- Below the level `6/10` a continuation does not depend on its slot. -/
theorem collarPoint_slot_eq {η : ℝ} {p w : ℝ × ℝ × ℝ} (q q' : ℝ) {u : ℝ}
    (h : 1 / 2 + u * w.2.2 ≤ 6 / 10) : collarPoint η p w q u = collarPoint η p w q' u := by
  simp only [collarPoint,
    smoothStep_of_le (show (6 / 10 : ℝ) < 7 / 10 by norm_num) h, zero_mul, add_zero]

variable {B : Set (ℝ × ℝ × ℝ)} {D : Drawing N} {C : Choice N} {D' : Drawing N'} {C' : Choice N'}

omit [NeZero n] in
/-- Legs with the same angles have the same slopes. -/
theorem slope_eq_of_angle (hC : C.IsAdapted D) (hC' : C'.IsAdapted D') {c : Fin N.vertices}
    {w : Fin N'.vertices}
    (hall : ∀ x, N.attach x = .inr c → ∃ y, N'.attach y = .inr w ∧ C'.angle y = C.angle x)
    {x : Fin N.edges × Bool} (hx : N.attach x = .inr c) {y : Fin N'.edges × Bool}
    (hy : N'.attach y = .inr w) (he : C'.angle y = C.angle x) :
    C'.slope w y hy = C.slope c x hx := by
  choose φ hφw hφa using fun k => hall _ (C.legOrder c k).2
  let ψ : Fin n → Fin n := fun k => (C'.legOrder w).symm ⟨φ k, hφw k⟩
  have hψ : StrictMono ψ := fun a b hab => by
    have hlt : C.angle (C.legOrder c a).1 < C.angle (C.legOrder c b).1 :=
      (C.monotone_angle_legOrder c hab.le).lt_of_ne
        (hC.window _ _ c (C.legOrder c a).2 (C.legOrder c b).2 fun e =>
          hab.ne ((C.legOrder c).injective (Subtype.ext e))).1
    refine (C'.monotone_angle_legOrder w).reflect_lt ?_
    simp only [ψ, Equiv.apply_symm_apply]
    rwa [hφa, hφa]
  have hid : ψ = id := (hψ.range_inj strictMono_id).1 <| by
    rw [range_id, (Finite.injective_iff_surjective.1 hψ.injective).range_eq]
  have hyk : y = φ ((C.legOrder c).symm ⟨x, hx⟩) := by
    by_contra hne
    refine (hC'.window _ _ w hy (hφw _) hne).1 ?_
    rw [he, hφa, Equiv.apply_symm_apply]
  subst hyk
  exact congrArg (spiderSlope n) (congrFun hid _)

namespace Drawing.AgreesOutside

variable (h : D.AgreesOutside B C D' C')
include h

omit [NeZero n] in
/-- A matched end at a vertex is at a vertex, and conversely. -/
theorem exists_end' {x : Fin N.edges × Bool} (hn : D.reading.pos x ∉ B) :
    ∃ y, y.2 = x.2 ∧ D'.reading.pos y = D.reading.pos x ∧ D'.away y = D.away x ∧
      D'.reading.frame y = D.reading.frame x ∧
      ((∃ i, N.attach x = .inl i) ↔ ∃ i', N'.attach y = .inl i') ∧
      ∀ c, N.attach x = .inr c → ∃ w, N'.attach y = .inr w ∧ C'.up w = C.up c ∧
        C'.angle y = C.angle x := by
  obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := h.exists_end x hn
  refine ⟨y, h1, h2, h3, h4, ⟨fun ⟨i, hi⟩ => h5 i hi, fun ⟨i', hi'⟩ => ?_⟩, h6⟩
  cases hx : N.attach x with
  | inl i => exact ⟨i, rfl⟩
  | inr c =>
    obtain ⟨w, hw, -⟩ := h6 c hx
    rw [hi'] at hw
    cases hw

/-- A vertex outside has a vertex with the same kind, frame and angles. -/
theorem exists_vertex (hD : D.IsGood) (hD' : D'.IsGood) {c : Fin N.vertices}
    (hn : vertexPos D c ∉ B) :
    ∃ w, N'.kind w = N.kind c ∧ vertexPos D' w = vertexPos D c ∧
      vertexFrame D' w = vertexFrame D c ∧ C'.up w = C.up c ∧
      ∀ x, N.attach x = .inr c → ∃ y, N'.attach y = .inr w ∧ C'.angle y = C.angle x := by
  have hx : N.attach (N.legEquiv c 0).1 = .inr c := (N.legEquiv c 0).2
  obtain ⟨y, hside, hp, -, hf, -, h6⟩ := h.exists_end' (x := (N.legEquiv c 0).1) hn
  obtain ⟨w, hw, hup, -⟩ := h6 c hx
  obtain ⟨e1, e2⟩ := pos_eq_vertexPos hD'.placed hw
  refine ⟨w, ?_, e1.symm.trans hp, e2.symm.trans hf, hup, fun x hx' => ?_⟩
  · rw [← N'.side_eq y w hw, hside, N.side_eq _ c hx]
  · have hn' : D.reading.pos x ∉ B := by rwa [(pos_eq_vertexPos hD.placed hx').1]
    obtain ⟨y', -, hp', -, -, -, h6'⟩ := h.exists_end' hn'
    obtain ⟨w', hw', -, ha⟩ := h6' c hx'
    obtain rfl : w' = w := hD'.vertexPos_injective <| by
      rw [← (pos_eq_vertexPos hD'.placed hw').1, hp', (pos_eq_vertexPos hD.placed hx').1]
      exact hp.symm.trans e1
    exact ⟨y', hw', ha⟩

/-- The squares of the coupons outside agree. -/
theorem resolvedPlaque_eq (hD : D.IsGood) (hD' : D'.IsGood) {c : Fin N.vertices}
    (hn : vertexPos D c ∉ B) :
    ∃ w, N'.kind w = N.kind c ∧ vertexPos D' w = vertexPos D c ∧
      ∀ η, resolvedPlaque D' C' η w = resolvedPlaque D C η c := by
  obtain ⟨w, h1, h2, h3, h4, -⟩ := h.exists_vertex hD hD' hn
  exact ⟨w, h1, h2, fun η => funext fun q => by rw [resolvedPlaque, resolvedPlaque, h2, h3, h4]⟩

/-- **Matched ends have the same pieces**, continuations below the level `6/10` or with the same
slot. -/
theorem endPiece_eq (hD : D.IsGood) (hD' : D'.IsGood) (hC : C.IsAdapted D)
    (hC' : C'.IsAdapted D') {x : Fin N.edges × Bool} (hn : D.reading.pos x ∉ B) :
    ∃ y, y.2 = x.2 ∧ D'.reading.pos y = D.reading.pos x ∧ D'.away y = D.away x ∧
      startTime D' y = startTime D x ∧
      (∀ u, endPieceFraming D' y u = endPieceFraming D x u) ∧
      ∀ η u, (∀ i i', N.attach x = .inl i → N'.attach y = .inl i' →
          1 / 2 + u * (D.away x).2.2 ≤ 6 / 10 ∨ slot N'.ends i' = slot N.ends i) →
        endPiece D' C' η y u = endPiece D C η x u := by
  obtain ⟨y, hside, hp, ha, hf, hiff, hvert⟩ := h.exists_end' hn
  refine ⟨y, hside, hp, ha, ?_, fun u => ?_, fun η u hu => ?_⟩ <;>
    cases hx : N.attach x with
    | inl i => ?_
    | inr c => ?_
  · obtain ⟨i', hi'⟩ := hiff.1 ⟨i, hx⟩
    simp only [startTime, hx, hi', ha]
  · obtain ⟨w, hw, -⟩ := hvert c hx
    simp only [startTime, hx, hw]
  · obtain ⟨i', hi'⟩ := hiff.1 ⟨i, hx⟩
    rw [endPieceFraming_of_inl D' hi', endPieceFraming_of_inl D hx, hf, ha]
  · obtain ⟨w, hw, -⟩ := hvert c hx
    rw [endPieceFraming_of_inr D' hw, endPieceFraming_of_inr D hx, hf]
  · obtain ⟨i', hi'⟩ := hiff.1 ⟨i, hx⟩
    rw [endPiece_of_inl D' C' η hi', endPiece_of_inl D C η hx, hp, ha]
    rcases hu i i' hx hi' with hlev | hslot
    · exact collarPoint_slot_eq _ _ hlev
    · rw [hslot]
  · have hn' : vertexPos D c ∉ B := by rwa [← (pos_eq_vertexPos hD.placed hx).1]
    obtain ⟨w, hw, hup, hang⟩ := hvert c hx
    obtain ⟨w', -, hpw, -, -, hall⟩ := h.exists_vertex hD hD' hn'
    obtain rfl : w = w' := hD'.vertexPos_injective <| by
      rw [hpw, ← (pos_eq_vertexPos hD.placed hx).1, ← hp, (pos_eq_vertexPos hD'.placed hw).1]
    have e1 : legSpeed D' C' w y = legSpeed D C c x := by simp only [legSpeed, hup, hf, ha]
    have e2 : legLift D' C' w y = legLift D C c x := by simp only [legLift, hup, hf, ha]
    rw [endPiece_of_inr D' C' η hw, endPiece_of_inr D C η hx, hp, hf, hup,
      slope_eq_of_angle hC hC' hall hx hw hang, hang, e1, e2]

omit [NeZero n] in
/-- A free end outside has a free end at the same point. -/
theorem exists_freeEnd {i : Fin N.ends} (hn : D.reading.pos (N.freeEnd i) ∉ B) :
    ∃ i', (N'.freeEnd i').2 = (N.freeEnd i).2 ∧
      D'.reading.pos (N'.freeEnd i') = D.reading.pos (N.freeEnd i) := by
  obtain ⟨y, hside, hp, -, -, hiff, -⟩ := h.exists_end' hn
  obtain ⟨i', hi'⟩ := hiff.1 ⟨i, (N.attach_eq_inl _ i).2 rfl⟩
  rw [← (N'.attach_eq_inl y i').1 hi'] at hside hp
  exact ⟨i', hside, hp⟩

omit [NeZero n] in
/-- When all end points lie outside, matched ones have the same slots. -/
theorem slot_eq (hD : D.IsGood) (hD' : D'.IsGood) (h' : D'.AgreesOutside B C' D C)
    (hfree : ∀ i, D.reading.pos (N.freeEnd i) ∉ B)
    (hfree' : ∀ i, D'.reading.pos (N'.freeEnd i) ∉ B) :
    ∀ i, ∃ i', (N'.freeEnd i').2 = (N.freeEnd i).2 ∧
      D'.reading.pos (N'.freeEnd i') = D.reading.pos (N.freeEnd i) ∧
      slot N'.ends i' = slot N.ends i := by
  choose φ hφs hφp using fun i => h.exists_freeEnd (hfree i)
  choose ψ _ hψp using fun i => h'.exists_freeEnd (hfree' i)
  have hφ : StrictMono φ := fun a b hab => hD'.embedded.end_order.lt_iff_lt.1 <| by
    simp only [hφp]
    exact hD.embedded.end_order hab
  have hψ : StrictMono ψ := fun a b hab => hD.embedded.end_order.lt_iff_lt.1 <| by
    simp only [hψp]
    exact hD'.embedded.end_order hab
  have hcard : N.ends = N'.ends := le_antisymm
    (by simpa using Fintype.card_le_of_injective φ hφ.injective)
    (by simpa using Fintype.card_le_of_injective ψ hψ.injective)
  have hcast : φ = Fin.cast hcard := (hφ.range_inj (Fin.cast_strictMono hcard)).1 <| by
    rw [(hφ.injective.bijective_of_nat_card_le (by simp [hcard])).surjective.range_eq,
      (finCongr hcard).surjective.range_eq.symm]
    rfl
  intro i
  refine ⟨φ i, hφs i, hφp i, ?_⟩
  rw [hcast]
  simp [slot, hcard]

omit [NeZero n] in
/-- **When all end points lie outside, the end points on the top are the same.** -/
theorem topBoundary_eq (hD : D.IsGood) (hD' : D'.IsGood) (h' : D'.AgreesOutside B C' D C)
    (hfree : ∀ i, D.reading.pos (N.freeEnd i) ∉ B)
    (hfree' : ∀ i, D'.reading.pos (N'.freeEnd i) ∉ B) {R : Type u} [CommRing R] (v : Rˣ) :
    topBoundary v N = topBoundary v N' := by
  have key : ∀ (A A' : Boundary (VectorCat R n v)), A.pts = A'.pts → A = A' := by
    rintro ⟨p, _, _, _, _⟩ ⟨q, _, _, _, _⟩ (rfl : p = q)
    rfl
  refine key _ _ (Set.ext fun a => ⟨?_, ?_⟩)
  · rintro ⟨i, rfl⟩
    obtain ⟨i', hs, -, hslot⟩ := h.slot_eq hD hD' h' hfree hfree' i
    exact ⟨i', by simp [hs, hslot]⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨i', hs, -, hslot⟩ := h'.slot_eq hD' hD h hfree' hfree i
    exact ⟨i', by simp [hs, hslot]⟩

/-- **Resolved drawings agree outside at small sizes**: up to the level `1/2`, and everywhere
when no end point is inside; the squares of the coupons are inside or outside with their
vertices. -/
theorem eventually_figure_subset (hB : IsClosed B) (hD : D.IsGood) (hD' : D'.IsGood)
    (hC : C.IsAdapted D) (hC' : C'.IsAdapted D') (h' : D'.AgreesOutside B C' D C)
    (hfr : ∀ x, D.reading.pos x ∉ frontier B) (hfr' : ∀ y, D'.reading.pos y ∉ frontier B) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ z ∈ resolvedPoints D C η, z.1 ∉ B → (z.1.2.2 ≤ 1 / 2 ∨
          (∀ i, D.reading.pos (N.freeEnd i) ∉ B) ∧ ∀ i, D'.reading.pos (N'.freeEnd i) ∉ B) →
        z ∈ resolvedPoints D' C' η) ∧
      ∀ c, ∀ q ∈ unitSquare, (vertexPos D c ∈ B → resolvedPlaque D C η c q ∈ interior B) ∧
        (vertexPos D c ∉ B → resolvedPlaque D C η c q ∉ B) := by
  classical
  have hnhds : ∀ {p : ℝ × ℝ × ℝ}, p ∉ frontier B →
      (if p ∈ B then interior B else Bᶜ) ∈ 𝓝 p := by
    intro p hp
    split_ifs with hx
    · exact isOpen_interior.mem_nhds (by_contra fun h0 => hp ⟨subset_closure hx, h0⟩)
    · exact hB.isOpen_compl.mem_nhds hx
  have hnear := eventually_pieces_mem (C := C) (fun x => hnhds (hfr x))
    (fun c => hnhds (hfr (N.legEquiv c 0).1))
  have hnear' := eventually_pieces_mem (D := D') (C := C') (fun y => hnhds (hfr' y))
    (fun c => hnhds (hfr' (N'.legEquiv c 0).1))
  obtain ⟨δ, r, hfit⟩ : ∃ δ r, ∀ᶠ e in 𝓝[>] (0 : ℝ), Fits D C e δ r := by
    obtain ⟨δ, r, hv⟩ := drawingVal_eq (R := ℤ) 1 hD hC
    exact ⟨δ, r, hv.mono fun e he => he.1⟩
  obtain ⟨δ', r', hfit'⟩ : ∃ δ r, ∀ᶠ e in 𝓝[>] (0 : ℝ), Fits D' C' e δ r := by
    obtain ⟨δ, r, hv⟩ := drawingVal_eq (R := ℤ) 1 hD' hC'
    exact ⟨δ, r, hv.mono fun e he => he.1⟩
  filter_upwards [hfit, hfit', hnear, hnear'] with η hf hf' hn hn'
  obtain ⟨hpiece, hsquare⟩ := hn δ r hf
  obtain ⟨hpiece', -⟩ := hn' δ' r' hf'
  refine ⟨fun z hz hout hlev => (hf'.mem_resolvedPoints_iff z).2 ?_, fun c q hq => ?_⟩
  swap
  · have := hsquare c q hq
    constructor <;> intro hc <;> simpa [hc] using this
  have hη := hf.pos
  -- points of the drawing that are not in the ends
  have key : z ∈ D.reading.framedPoints →
      (∀ x : Fin N.edges × Bool, ∀ u ∈ Ico 0 (2 * η), z.1 ≠ D.edge x.1 (intoTime x.2 u)) →
      (∃ i, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = D'.loop i s ∧
        SameFrame (deriv (D'.loop i) s) (D'.loopFraming i s) z.2.1 z.2.2) ∨
      (∃ j, ∃ s ∈ Icc (2 * η) (1 - 2 * η), z.1 = D'.edge j s ∧
        SameFrame (deriv (D'.edge j) s) (D'.edgeFraming j s) z.2.1 z.2.2) := by
    intro hzD hfar
    rcases h.framedPoints_subset z hzD hout with hz' | hz'
    · exact Or.inl (mem_iUnion.1 hz')
    obtain ⟨j, s, hs, hp, hsf⟩ := mem_iUnion.1 hz'
    by_cases hmid : s ∈ Icc (2 * η) (1 - 2 * η)
    · exact Or.inr ⟨j, s, hmid, hp, hsf⟩
    exfalso
    obtain ⟨b, hb⟩ : ∃ b, intoTime b s < 2 * η := by
      rcases lt_or_ge s (2 * η) with h0 | h0
      · exact ⟨false, by rwa [intoTime_false]⟩
      · exact ⟨true, by rw [intoTime_true]; linarith [not_le.1 fun h1 => hmid ⟨h0, h1⟩]⟩
    have hu : 0 ≤ intoTime b s := by
      cases b <;> simp [intoTime, endTime, outward] <;> linarith [hs.1, hs.2]
    have hq := (hpiece' (j, b) _ ⟨hu, hb.le⟩).2
    rw [intoTime_intoTime] at hq
    change D'.edge j s ∈ _ at hq
    rw [← show z.1 = D'.edge j s from hp] at hq
    by_cases hx : D'.reading.pos (j, b) ∈ B
    · simp only [hx, if_true] at hq
      exact hout (interior_subset hq)
    obtain ⟨x, -, hxp, hxa, -⟩ := h'.exists_end' hx
    refine hfar x _ ⟨hu, hb⟩ ((show z.1 = D'.edge j s from hp).trans ?_)
    have hm := hf.margin
    have hm' := hf'.margin
    have line : ∀ {M : Net n} {E : Drawing M} {F : Choice M} {ε r₀}, Fits E F η ε r₀ →
        ∀ x : Fin M.edges × Bool, ∀ u ∈ Icc 0 (2 * η),
          E.edge x.1 (intoTime x.2 u) = E.reading.pos x + u • E.away x := by
      intro M E F ε r₀ hE x u hu
      have habs : |intoTime x.2 u - endTime x.2| ≤ ε := by
        have := hE.margin
        cases x.2 <;> simp [intoTime, endTime, outward, abs_of_nonneg hu.1] <;> linarith [hu.2]
      rw [(hE.straight x _ habs).1, Drawing.away, smul_smul]
      congr 2
      simp only [intoTime]
      ring
    rw [line hf x _ ⟨hu, hb.le⟩, hxp, hxa, ← line hf' (j, b) _ ⟨hu, hb.le⟩]
    simp
  have hη1 : 2 * η ≤ 1 / 3 := hf.margin.trans hf.margin_le
  rcases (hf.mem_resolvedPoints_iff z).1 hz with ⟨i, s, hs, hp, hsf⟩ | ⟨j, s, hs, hp, hsf⟩ |
    ⟨x, u, hu, hp, hsf⟩
  · refine (key (Or.inl (mem_iUnion.2 ⟨i, s, hs, hp, hsf⟩)) fun x u hu e => ?_).imp_right .inl
    exact hf.good.embedded.loop_edge i x.1 s hs _
      (by cases x.2 <;> simp [intoTime, endTime, outward] <;> constructor <;>
        linarith [hu.1, hu.2]) (hp.symm.trans e)
  · have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine (key (Or.inr (mem_iUnion.2 ⟨j, s, hs01, hp, hsf⟩)) fun x u hu e => ?_).imp_right .inl
    rcases hf.good.embedded.edge_injective j x.1 s hs01 _
        (by cases x.2 <;> simp [intoTime, endTime, outward] <;> constructor <;>
          linarith [hu.1, hu.2]) (hp.symm.trans e) with ⟨-, hse⟩ | ⟨e', -, -, he, -⟩
    · cases hb : x.2 <;> simp [hb, intoTime, endTime, outward] at hse <;>
        linarith [hs.1, hs.2, hu.2]
    · cases e' <;> simp [endTime] at he <;> linarith [hs.1, hs.2]
  · by_cases hx : D.reading.pos x ∈ B
    · exfalso
      rcases le_or_gt 0 u with hu0 | hu0
      · have hm := (hpiece x u ⟨hu0, hu.2.le⟩).1
        simp only [hx, if_true] at hm
        exact hout (hp ▸ interior_subset hm)
      · cases hxi : N.attach x with
        | inr c =>
          have h0 : startTime D x = 0 := by simp [startTime, hxi]
          linarith [hu.1]
        | inl i =>
          rcases hlev with hlev | ⟨hfree, -⟩
          · rw [hp, endPiece_of_inl D C η hxi] at hlev
            simp only [collarPoint] at hlev
            nlinarith [hf.away_neg hxi]
          · exact hfree i ((N.attach_eq_inl x i).1 hxi ▸ hx)
    obtain ⟨y, hside, hyp, hya, hst, hfrm, hpc⟩ := h.endPiece_eq hD hD' hC hC' hx
    -- near the time the two pieces are equal
    have hev : endPiece D' C' η y =ᶠ[𝓝 u] endPiece D C η x := by
      cases hxi : N.attach x with
      | inr c => exact .of_forall fun t => hpc η t fun i _ hi => by rw [hxi] at hi; cases hi
      | inl i =>
        rcases hlev with hlev | ⟨hfree, hfree'⟩
        · have hlt : 1 / 2 + u * (D.away x).2.2 < 6 / 10 := by
            rw [hp, endPiece_of_inl D C η hxi] at hlev
            simp only [collarPoint] at hlev
            linarith
          exact ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
            (eventually_lt_nhds hlt)).mono fun t ht => hpc η t fun _ _ _ _ => Or.inl ht.le
        · refine .of_forall fun t => hpc η t fun i₁ i' hi₁ hi' => Or.inr ?_
          obtain ⟨i'', -, hpos, hslot⟩ := h.slot_eq hD hD' h' hfree hfree' i₁
          rw [← hslot]
          refine congrArg _ (hD'.embedded.end_order.injective (congrArg Prod.fst ?_))
          rw [hpos, (N'.attach_eq_inl y i').1 hi', hyp, (N.attach_eq_inl x i₁).1 hi₁]
    refine Or.inr (Or.inr ⟨y, u, ⟨hst ▸ hu.1, hu.2⟩, hp.trans hev.self_of_nhds.symm, ?_⟩)
    rw [hev.deriv_eq, hfrm, hside]
    exact hsf

end Drawing.AgreesOutside

section Figure

variable {R : Type u} [CommRing R] (v : Rˣ)

/-- **When no end point is inside, the resolved diagrams have the same figure outside.** -/
theorem Drawing.AgreesOutside.eventually_figure_outside_eq (h : D.AgreesOutside B C D' C')
    (hB : IsClosed B) (hD : D.IsGood) (hD' : D'.IsGood) (hC : C.IsAdapted D)
    (hC' : C'.IsAdapted D') (h' : D'.AgreesOutside B C' D C)
    (hfr : ∀ x, D.reading.pos x ∉ frontier B) (hfr' : ∀ y, D'.reading.pos y ∉ frontier B)
    (hfree : ∀ i, D.reading.pos (N.freeEnd i) ∉ B)
    (hfree' : ∀ i, D'.reading.pos (N'.freeEnd i) ∉ B) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ (T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N))
        (T' : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N')),
        T.shape = resolvedShape v D C η → T'.shape = resolvedShape v D' C' η →
        {z ∈ T.figure.1 | z.1 ∉ B} = {z ∈ T'.figure.1 | z.1 ∉ B} ∧
        {w ∈ T.figure.2 | Disjoint (range w.1) B} = {w ∈ T'.figure.2 | Disjoint (range w.1) B} := by
  filter_upwards [h.eventually_figure_subset hB hD hD' hC hC' h' hfr hfr',
    h'.eventually_figure_subset hB hD' hD hC' hC h hfr' hfr] with η hη hη' T T' hT hT'
  rw [strandFigure_eq_resolvedPoints v hT, strandFigure_eq_resolvedPoints v hT',
    couponFigure_eq v hT, couponFigure_eq v hT']
  have hmem : ∀ {M M' : Net n} {E : Drawing M} {F : Choice M} {E' : Drawing M'} {F' : Choice M'},
      E.AgreesOutside B F E' F' → E.IsGood → E'.IsGood →
      (∀ c, ∀ q ∈ unitSquare, (vertexPos E c ∈ B → resolvedPlaque E F η c q ∈ interior B) ∧
        (vertexPos E c ∉ B → resolvedPlaque E F η c q ∉ B)) →
      ∀ c, Disjoint (range (unitSquare.domRestrict (resolvedPlaque E F η c))) B →
        ∃ w, M'.kind w = M.kind c ∧ resolvedPlaque E' F' η w = resolvedPlaque E F η c := by
    intro M M' E F E' F' hE hg hg' hs c hdis
    have hc : vertexPos E c ∉ B := fun hc => by
      have h00 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      exact disjoint_left.1 hdis ⟨⟨(0, 0), h00⟩, rfl⟩
        (interior_subset ((hs c (0, 0) h00).1 hc))
    obtain ⟨w, hk, -, hw⟩ := hE.resolvedPlaque_eq hg hg' hc
    exact ⟨w, hk, hw η⟩
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨p, hp, rfl⟩, hn⟩
    exact ⟨⟨p, hη.1 p hp hn (Or.inr ⟨hfree, hfree'⟩), rfl⟩, hn⟩
  · rintro ⟨⟨p, hp, rfl⟩, hn⟩
    exact ⟨⟨p, hη'.1 p hp hn (Or.inr ⟨hfree', hfree⟩), rfl⟩, hn⟩
  · rintro ⟨⟨c, rfl⟩, hdis⟩
    obtain ⟨c', hk, hq⟩ := hmem h hD hD' hη.2 c hdis
    exact ⟨⟨c', Prod.ext (congrArg unitSquare.domRestrict hq) (congrArg
      (fun b => Arrow.mk ((listPowIso n v (!b) n).hom ≫ vertexColour v (!b))) hk)⟩, hdis⟩
  · rintro ⟨⟨c, rfl⟩, hdis⟩
    obtain ⟨c', hk, hq⟩ := hmem h' hD' hD hη'.2 c hdis
    exact ⟨⟨c', Prod.ext (congrArg unitSquare.domRestrict hq) (congrArg
      (fun b => Arrow.mk ((listPowIso n v (!b) n).hom ≫ vertexColour v (!b))) hk)⟩, hdis⟩

end Figure

end Skein.SLnCounit

end
