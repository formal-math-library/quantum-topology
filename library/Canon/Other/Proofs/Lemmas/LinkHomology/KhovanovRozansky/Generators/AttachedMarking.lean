import Canon.Other.Proofs.Lemmas.Knot.Tangle.AttachCrossing
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.SplicedMarking

/-!
# The marking of an attached crossing

A marked code with a crossing attached at two ends is glued from the code and the crossing, with a
join at each of the two ends.

## Main results

* `Canon.LinkHomology.KhovanovRozansky.exists_gluedMarking_attachCrossing`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial VirtualTangleDiagram ArcCode Marking

variable {m : ℕ} (e : Fin 2 ↪ Fin m)

/-- The points of a code at whose ends `e` a crossing is attached, among those of the new code:
the two ends become joins. -/
def attachLeft (i : Fin m) : MvPolynomial (Fin 2) (MvPolynomial (Fin m) ℚ) :=
  if i = e 0 then X 0 else if i = e 1 then X 1 else C (X i)

/-- The points of an attached crossing among those of the new code: the outer ends stay at the ends
`e`, the inner ones become joins. -/
def attachRight : Fin (2 + 2) → MvPolynomial (Fin 2) (MvPolynomial (Fin m) ℚ) :=
  endCases (fun c => C (X (e c))) fun c => X c

variable {e}

lemma attachLeft_end (c : Fin 2) : attachLeft e (e c) = X c := by
  fin_cases c
  · exact if_pos rfl
  · exact (if_neg (e.injective.ne (by decide))).trans (if_pos rfl)

lemma attachLeft_of_ne {i : Fin m} (h : ∀ c, i ≠ e c) : attachLeft e i = C (X i) :=
  (if_neg (h 0)).trans (if_neg (h 1))

lemma attachLeft_degree (i : Fin m) : HasTotalDegree (attachLeft e i) 2 := by
  by_cases h : ∃ c, i = e c
  · obtain ⟨c, rfl⟩ := h
    exact attachLeft_end (e := e) c ▸ hasTotalDegree_X c
  · exact attachLeft_of_ne (not_exists.1 h) ▸ hasTotalDegree_C_X i

lemma attachRight_degree (j : Fin (2 + 2)) : HasTotalDegree (attachRight e j) 2 := by
  obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end j <;>
    simp only [attachRight, endCases_outerEnd, endCases_innerEnd]
  exacts [hasTotalDegree_C_X _, hasTotalDegree_X c]

/-- A crossing with all its ends at the boundary, and no marks. -/
def Marking.ofStripCrossing (r : Fin 4) (p : Bool) : Marking (stripCrossing r p) :=
  ⟨fun _ => 0, fun f => f.elim0, fun x y z hy hz => by
    rw [hy] at hz
    exact absurd hz Sum.inr_ne_inl⟩

lemma Marking.edgePoints_ofStripCrossing (r : Fin 4) (p : Bool)
    (x : DiagramEdge (stripCrossing r p)) :
    ∃ j, ((Marking.ofStripCrossing r p).edgePoints x = [C (X j)]) ∧
      (x.1 = Sum.inr j ∨ (stripCrossing r p).edge x.1 = Sum.inr j) := by
  obtain ⟨⟨c, s⟩ | j, hx⟩ := x
  · refine ⟨s - r, ?_, .inr rfl⟩
    simp only [edgePoints, Marking.ofStripCrossing, List.ofFn_zero]
    rfl
  · refine ⟨j, ?_, .inl rfl⟩
    simp only [edgePoints, Marking.ofStripCrossing, List.ofFn_zero]
    rfl

lemma Marking.slotVariable_ofStripCrossing (r : Fin 4) (p : Bool) (c : Fin 1) (j : Fin (2 + 2)) :
    (Marking.ofStripCrossing r p).slotVariable (c, stripSlot r j) = C (X j) := by
  have hedge : (stripCrossing r p).edge (.inl (c, stripSlot r j)) = .inr j :=
    congrArg Sum.inr (by simp [stripSlot])
  unfold Marking.slotVariable
  split_ifs with h
  · obtain ⟨j', hj, hj' | hj'⟩ := edgePoints_ofStripCrossing r p ⟨.inl (c, stripSlot r j), h⟩
    · exact absurd hj' Sum.inl_ne_inr
    · simp only [hedge, Sum.inr.injEq] at hj'
      subst hj'
      simp [hj]
  · obtain ⟨j', hj, hj' | hj'⟩ := edgePoints_ofStripCrossing r p
      ⟨(stripCrossing r p).edge (.inl (c, stripSlot r j)), by rw [isSource_edge]; simpa using h⟩
    · simp only [hedge, Sum.inr.injEq] at hj'
      subst hj'
      simp [hj]
    · simp only [UnorientedVirtualTangleDiagram.edge_edge] at hj'
      exact absurd hj' Sum.inl_ne_inr

/-- A marked code with a crossing attached at two ends is glued from the code and the crossing,
the two ends becoming marks. -/
theorem exists_gluedMarking_attachCrossing (D : VirtualTangleDiagram m) (e : Fin 2 ↪ Fin m)
    (r : Fin 4) (p : Bool) (h : ∀ c, D.isInward (e c) = slotLeaves p (innerSlot r c))
    (μ₁ : Marking D) (h₁ : IsEmpty μ₁.MarklessCircle) :
    ∃ (μ : Marking (D.attachCrossing e r p h))
      (G : GluedMarking (Fin 2) μ₁ (Marking.ofStripCrossing r p) μ),
      G.left = attachLeft e ∧ G.right = attachRight e := by
  classical
  let E := D.attachCrossing e r p h
  let μ₂ := Marking.ofStripCrossing r p
  let π := attachPlace D e r
  have hsrc : ∀ x, isSource E (π x) = isSource D x := by
    rintro (⟨y, s⟩ | i)
    · show ![false, Fin.snoc (α := fun _ => Bool) D.isPositive p y.castSucc, true,
        !Fin.snoc (α := fun _ => Bool) D.isPositive p y.castSucc] s = _
      rw [Fin.snoc_castSucc]
      rfl
    · by_cases hi : ∃ c, i = e c
      · obtain ⟨c, rfl⟩ := hi
        simp only [π, attachPlace_end]
        show ![false, Fin.snoc (α := fun _ => Bool) D.isPositive p (Fin.last _), true,
          !Fin.snoc (α := fun _ => Bool) D.isPositive p (Fin.last _)] (innerSlot r c) = _
        rw [Fin.snoc_last]
        exact (h c).symm
      · simp only [π, attachPlace_of_ne (not_exists.1 hi)]
        exact (if_neg (not_exists.1 hi 0)).trans (if_neg (not_exists.1 hi 1))
  have houter : ∀ c, isSource E (.inr (e c)) = !isSource E (.inl (Fin.last _, outerSlot r c)) :=
    fun c => by
      rw [← isSource_edge]
      exact congrArg (isSource E) (attachEdge_outerSlot c).symm
  let outer : Fin 2 → DiagramEdge E := fun c =>
    if hc : isSource E (.inl (Fin.last _, outerSlot r c)) = true
    then ⟨.inl (Fin.last _, outerSlot r c), hc⟩
    else ⟨.inr (e c), by rw [houter]; simpa using hc⟩
  have houter' : ∀ c, ((outer c).1 = .inl (Fin.last _, outerSlot r c) ∧
      E.edge (outer c).1 = .inr (e c)) ∨
      ((outer c).1 = .inr (e c) ∧ E.edge (outer c).1 = .inl (Fin.last _, outerSlot r c)) := by
    intro c
    simp only [outer]
    split_ifs
    exacts [.inl ⟨rfl, attachEdge_outerSlot c⟩, .inr ⟨rfl, attachEdge_end c⟩]
  have hne : ∀ x c, π x ≠ .inl (Fin.last _, outerSlot r c) ∧ π x ≠ .inr (e c) := by
    rintro (⟨y, s⟩ | i) c
    · exact ⟨fun hx => (Fin.castSucc_lt_last y).ne (congrArg Prod.fst (Sum.inl_injective hx)),
        Sum.inl_ne_inr⟩
    · by_cases hi : ∃ d, i = e d
      · obtain ⟨d, rfl⟩ := hi
        simp only [π, attachPlace_end]
        exact ⟨fun hx => (show ∀ (r : Fin 4) (d c : Fin 2), innerSlot r d ≠ outerSlot r c by decide)
          r d c (congrArg Prod.snd (Sum.inl_injective hx)), Sum.inl_ne_inr⟩
      · simp only [π, attachPlace_of_ne (not_exists.1 hi)]
        exact ⟨Sum.inr_ne_inl, fun hx => not_exists.1 hi c (Sum.inr_injective hx)⟩
  let inEdge : DiagramEdge D → DiagramEdge E := fun x => ⟨π x.1, (hsrc x.1).trans x.2⟩
  have hbij : Function.Bijective (Sum.elim inEdge outer) := by
    refine ⟨?_, fun z => ?_⟩
    · rintro (x | c) (x' | c') hx
      · exact congrArg Sum.inl (Subtype.ext (attachPlace_injective (congrArg Subtype.val hx)))
      · rcases houter' c' with ⟨hc, -⟩ | ⟨hc, -⟩
        · exact absurd ((congrArg Subtype.val hx).trans hc) (hne x.1 c').1
        · exact absurd ((congrArg Subtype.val hx).trans hc) (hne x.1 c').2
      · rcases houter' c with ⟨hc, -⟩ | ⟨hc, -⟩
        · exact absurd ((congrArg Subtype.val hx).symm.trans hc) (hne x'.1 c).1
        · exact absurd ((congrArg Subtype.val hx).symm.trans hc) (hne x'.1 c).2
      · have hc₀ : (outer c).1 = (outer c').1 := congrArg Subtype.val hx
        rcases houter' c with ⟨hc, -⟩ | ⟨hc, -⟩ <;> rcases houter' c' with ⟨hc', -⟩ | ⟨hc', -⟩ <;>
          rw [hc, hc'] at hc₀
        · exact congrArg Sum.inr ((show ∀ (r : Fin 4) (c c' : Fin 2),
            outerSlot r c = outerSlot r c' → c = c' by decide) r c c'
              (congrArg Prod.snd (Sum.inl_injective hc₀)))
        · exact absurd hc₀ Sum.inl_ne_inr
        · exact absurd hc₀ Sum.inr_ne_inl
        · exact congrArg Sum.inr (e.injective (Sum.inr_injective hc₀))
    · obtain ⟨x, hx⟩ | ⟨c, hc⟩ := exists_attachPlace (D := D) (e := e) (r := r) z.1
      · exact ⟨.inl ⟨x, by rw [← hsrc, show π x = z.1 from hx.symm]; exact z.2⟩,
          Subtype.ext hx.symm⟩
      · refine ⟨.inr c, Subtype.ext ?_⟩
        simp only [Sum.elim_inr, outer]
        have hz := z.2
        rcases hc with hc | hc
        · rw [hc] at hz
          exact (congrArg Subtype.val (dif_pos hz)).trans hc.symm
        · rw [hc] at hz
          have hz' := (houter c).symm.trans hz
          exact (congrArg Subtype.val (dif_neg fun ht => by simp [ht] at hz')).trans hc.symm
  let Eq' := Equiv.ofBijective _ hbij
  let K := Fin 2 ⊕ μ₁.InternalMark ⊕ μ₂.InternalMark
  let g₁ : μ₁.InternalMark → K := fun k => .inr (.inl k)
  have hg₁ : Function.Injective g₁ := Sum.inr_injective.comp Sum.inl_injective
  let joins : (Fin D.numCrossings × Fin 4) ⊕ Fin m → List K :=
    Sum.elim (fun _ => []) fun i =>
      if i = e 0 then [.inl 0] else if i = e 1 then [.inl 1] else []
  have hjoins : ∀ y k, k ∈ joins y ↔ ∃ c, y = .inr (e c) ∧ k = .inl c := by
    rintro (y | i) k
    · simp [joins]
    · by_cases hi : ∃ c, i = e c
      · obtain ⟨c, rfl⟩ := hi
        fin_cases c <;> simp [joins, e.injective.eq_iff]
      · rw [not_exists] at hi
        simp [joins, hi 0, hi 1, hi]
  let list : DiagramEdge D → List K := fun x =>
    joins x.1 ++ (μ₁.edgeNames x).map g₁ ++ joins (D.edge x.1)
  let P : DiagramEdge E → List K := fun z => (Eq'.symm z).elim list fun _ => []
  let Q : Fin E.numFreeCircles → List K := fun f => (μ₁.circleNames f).map g₁
  have hP : ∀ y, P (Eq' y) = y.elim list fun _ => [] := fun y => by simp [P]
  have hlist : ∀ x k, k ∈ list x ↔ (∃ c, (x.1 = .inr (e c) ∨ D.edge x.1 = .inr (e c)) ∧
      k = .inl c) ∨ ∃ a ∈ μ₁.edgeNames x, g₁ a = k := fun x k => by
    simp only [list, List.mem_append, List.mem_map, hjoins, or_and_right, exists_or]
    exact or_right_comm
  have hunique : ∀ (x x' : DiagramEdge D) (y : (Fin D.numCrossings × Fin 4) ⊕ Fin m),
      (x.1 = y ∨ D.edge x.1 = y) → (x'.1 = y ∨ D.edge x'.1 = y) → x = x' := by
    intro x x' y hx hx'
    refine Subtype.ext ?_
    have key : ∀ z z', isSource D z = true → isSource D z' = true → D.edge z ≠ z' := by
      intro z z' hz hz' he
      have := isSource_edge D z
      rw [he, hz, hz'] at this
      exact Bool.noConfusion this
    rcases hx with rfl | rfl <;> rcases hx' with hx' | hx'
    · exact hx'.symm
    · exact absurd hx' (key _ _ x'.2 x.2)
    · exact absurd hx'.symm (key _ _ x.2 x'.2)
    · exact D.edge.injective hx'.symm
  obtain ⟨μ, ε, hedgeP, hcircP, hlen⟩ :=
    Marking.exists_marking_of_lists P Q (fun z y y' hy hy' => by
      obtain ⟨x | c, rfl⟩ := Eq'.surjective z
      · rw [hP]
        rcases hxv : x.1 with v | i
        · rcases hxw : D.edge x.1 with w | i
          · simp [list, joins, hxv, μ₁.edgeNames_ne_nil x v w hxv hxw]
          · have hy'' : π (D.edge x.1) = .inl y' := (attachEdge_attachPlace x.1).symm.trans hy'
            rw [hxw] at hy''
            by_cases hi : ∃ c, i = e c
            · obtain ⟨c, rfl⟩ := hi
              have : (.inl c : K) ∈ list x := (hlist x _).2 (.inl ⟨c, .inr hxw, rfl⟩)
              exact List.ne_nil_of_mem this
            · simp only [π, attachPlace_of_ne (not_exists.1 hi)] at hy''
              exact absurd hy'' Sum.inr_ne_inl
        · by_cases hi : ∃ c, i = e c
          · obtain ⟨c, rfl⟩ := hi
            exact List.ne_nil_of_mem ((hlist x (.inl c)).2 (.inl ⟨c, .inl hxv, rfl⟩))
          · have hy'' : π x.1 = .inl y := hy
            rw [hxv] at hy''
            simp only [π, attachPlace_of_ne (not_exists.1 hi)] at hy''
            exact absurd hy'' Sum.inr_ne_inl
      · rcases houter' c with ⟨-, hc⟩ | ⟨hc, -⟩
        · exact absurd (hc.symm.trans hy') Sum.inr_ne_inl
        · exact absurd (hc.symm.trans hy) Sum.inr_ne_inl)
    (fun k => by
      rcases k with c | k | k
      · refine .inl ?_
        by_cases hs : isSource D (.inr (e c)) = true
        · exact ⟨Eq' (.inl ⟨.inr (e c), hs⟩), by
            rw [hP]; exact (hlist _ _).2 (.inl ⟨c, .inl rfl, rfl⟩)⟩
        · exact ⟨Eq' (.inl ⟨D.edge (.inr (e c)), by rw [isSource_edge]; simpa using hs⟩), by
            rw [hP]; exact (hlist _ _).2 (.inl ⟨c, .inr (D.edge_edge _), rfl⟩)⟩
      · rcases μ₁.exists_mem_names k with ⟨x, hk⟩ | ⟨f, hk⟩
        exacts [.inl ⟨Eq' (.inl x), by rw [hP]; exact (hlist _ _).2 (.inr ⟨k, hk, rfl⟩)⟩,
          .inr ⟨f, List.mem_map_of_mem hk⟩]
      · rcases k with ⟨x, i⟩ | ⟨f, i⟩
        exacts [i.elim0, f.elim0])
    (fun z => by
      obtain ⟨x | c, rfl⟩ := Eq'.surjective z
      · rw [hP]
        have hj : ∀ y, (joins y).Nodup := by
          rintro (y | i) <;> simp only [joins, Sum.elim_inl, Sum.elim_inr]
          · exact List.nodup_nil
          · split_ifs <;> simp
        refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hj _,
          (μ₁.nodup_edgeNames x).map hg₁, ?_⟩, hj _, ?_⟩
        · rintro a ha _ hb rfl
          obtain ⟨c, -, rfl⟩ := (hjoins _ _).1 ha
          obtain ⟨k, -, hk⟩ := List.mem_map.1 hb
          exact Sum.inr_ne_inl hk
        · rintro a ha _ hb rfl
          obtain ⟨c, hc, rfl⟩ := (hjoins _ _).1 hb
          rcases List.mem_append.1 ha with ha | ha
          · obtain ⟨d, hd, hdc⟩ := (hjoins _ _).1 ha
            rw [← Sum.inl_injective hdc, ← hc] at hd
            exact D.edge_ne _ hd.symm
          · obtain ⟨k, -, hk⟩ := List.mem_map.1 ha
            exact Sum.inr_ne_inl hk
      · simp [hP])
    (fun f => (μ₁.nodup_circleNames f).map hg₁)
    (fun z z' k hk hk' => by
      obtain ⟨x | c, rfl⟩ := Eq'.surjective z <;> obtain ⟨x' | c', rfl⟩ := Eq'.surjective z' <;>
        simp only [hP, Sum.elim_inl, Sum.elim_inr, List.not_mem_nil] at hk hk'
      rcases (hlist x k).1 hk with ⟨c, hc, rfl⟩ | ⟨a, ha, rfl⟩ <;>
        rcases (hlist x' _).1 hk' with ⟨c', hc', he⟩ | ⟨a', ha', he⟩
      · rw [← Sum.inl_injective he] at hc'
        rw [hunique x x' _ hc hc']
      · exact absurd he Sum.inr_ne_inl
      · exact absurd he Sum.inr_ne_inl
      · rw [μ₁.eq_of_mem_edgeNames ha (hg₁ he ▸ ha')])
    (fun f f' k hk hk' => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
      obtain ⟨a', ha', he⟩ := List.mem_map.1 hk'
      exact μ₁.eq_of_mem_circleNames ha (hg₁ he ▸ ha'))
    (fun z f k hk hk' => by
      obtain ⟨x | c, rfl⟩ := Eq'.surjective z <;>
        simp only [hP, Sum.elim_inl, Sum.elim_inr, List.not_mem_nil] at hk
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hk'
      rcases (hlist x _).1 hk with ⟨c, -, he⟩ | ⟨a, ha, he⟩
      · exact Sum.inr_ne_inl he
      · exact μ₁.notMem_circleNames ha (hg₁ he ▸ ha'))
  let F₁ := gluedPoint (attachLeft e) (ε ∘ Sum.inl) (ε ∘ g₁)
  let F₂ := gluedPoint (attachRight e) (ε ∘ Sum.inl)
    (ε ∘ fun k => .inr (.inr k) : μ₂.InternalMark → _)
  have hend : ∀ y, (μ₁.endPoint y).map F₁ =
      (joins y).map (fun k => X (ε k)) ++ μ.endPoint (π y) := by
    rintro (y | i)
    · rfl
    · rw [map_endPoint_inr]
      by_cases hi : ∃ c, i = e c
      · obtain ⟨c, rfl⟩ := hi
        simp only [π, attachPlace_end, attachLeft_end, rename_X]
        fin_cases c <;> simp [joins, Marking.endPoint, e.injective.eq_iff] <;> rfl
      · simp only [π, attachPlace_of_ne (not_exists.1 hi), attachLeft_of_ne (not_exists.1 hi)]
        rw [not_exists] at hi
        simp [joins, Marking.endPoint, hi 0, hi 1]
        rfl
  have hempty : ∀ y, joins y = [] ∨ μ.endPoint (π y) = [] := by
    rintro (y | i)
    · exact .inl rfl
    · by_cases hi : ∃ c, i = e c
      · obtain ⟨c, rfl⟩ := hi
        exact .inr (by simp only [π, attachPlace_end]; rfl)
      · exact .inl (by rw [not_exists] at hi; simp [joins, hi 0, hi 1])
  have hpts : ∀ x, μ.edgePoints (Eq' (.inl x)) = (μ₁.edgePoints x).map F₁ := fun x => by
    rw [hedgeP, hP, map_edgePoints, hend, hend]
    show μ.endPoint (π x.1) ++ _ ++ μ.endPoint (E.edge (π x.1)) = _
    rw [show E.edge (π x.1) = π (D.edge x.1) from attachEdge_attachPlace x.1]
    rcases hempty x.1 with h₀ | h₀ <;> rcases hempty (D.edge x.1) with h₀' | h₀' <;>
      simp [list, h₀, h₀', List.map_map, Function.comp_def]
  have hptsOuter : ∀ c, μ.edgePoints (Eq' (.inr c)) = [C (X (e c))] := fun c => by
    rw [hedgeP, hP]
    show μ.endPoint (outer c).1 ++ _ ++ μ.endPoint (E.edge (outer c).1) = _
    rcases houter' c with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;> rw [hc'] <;> rw [hc] <;>
      simp [Marking.endPoint]
  have hcirc : ∀ f, μ.circlePoints f = (μ₁.circlePoints f).map F₁ := fun f => by
    rw [hcircP]
    erw [map_circlePoints]
    simp [Q, List.map_map, Function.comp_def]
  have hslot : ∀ x (y : Fin E.numCrossings × Fin 4),
      π x = .inl y → ∀ v, (∀ (hs : isSource D x = true),
        ((μ₁.edgePoints ⟨x, hs⟩).map F₁).head? = some v) →
      (∀ (hs : isSource D (D.edge x) = true),
        ((μ₁.edgePoints ⟨D.edge x, hs⟩).map F₁).getLast? = some v) →
      μ.slotVariable y = v := by
    intro x y hxy v hv hv'
    have hs : isSource E (.inl y) = isSource D x := hxy ▸ hsrc x
    unfold Marking.slotVariable
    split_ifs with hd
    · have he : (⟨.inl y, hd⟩ : DiagramEdge E) = Eq' (.inl ⟨x, hs ▸ hd⟩) := Subtype.ext hxy.symm
      refine Option.some_injective _ ((List.head?_eq_some_head _).symm.trans ?_)
      rw [he, hpts]
      exact hv _
    · have hd' : isSource D (D.edge x) = true := by rw [isSource_edge, ← hs]; simpa using hd
      have he : (⟨E.edge (.inl y), by rw [isSource_edge]; simpa using hd⟩ : DiagramEdge E) =
          Eq' (.inl ⟨D.edge x, hd'⟩) :=
        Subtype.ext ((congrArg E.edge hxy.symm).trans (attachEdge_attachPlace x))
      refine Option.some_injective _ ((List.getLast?_eq_some_getLast _).symm.trans ?_)
      rw [he, hpts]
      exact hv' _
  have hold : ∀ c k, μ.slotVariable (Fin.castSucc c, k) = F₁ (μ₁.slotVariable (c, k)) := fun c k =>
    hslot (.inl (c, k)) _ rfl _
      (fun hs => by
        unfold Marking.slotVariable
        rw [dif_pos hs]
        simp [List.head?_eq_some_head (μ₁.edgePoints_ne_nil _)])
      fun hs => by
        unfold Marking.slotVariable
        rw [dif_neg (by rw [isSource_edge] at hs; simpa using hs)]
        simp [List.getLast?_eq_some_getLast (μ₁.edgePoints_ne_nil _)]
  have hinner : ∀ c, μ.slotVariable (Fin.last _, innerSlot r c) = X (ε (.inl c)) := fun c =>
    hslot (.inr (e c)) _ (attachPlace_end c) _
      (fun hs => by
        rw [μ₁.edgePoints_eq_names]
        simp [F₁, Marking.endPoint, attachLeft_end, gluedPoint, Gluing.subst])
      fun hs => by
        rw [μ₁.edgePoints_eq_names]
        simp [F₁, Marking.endPoint, attachLeft_end, gluedPoint, Gluing.subst,
          UnorientedVirtualTangleDiagram.edge_edge]
  have houtSlot : ∀ c, μ.slotVariable (Fin.last _, outerSlot r c) = C (X (e c)) := fun c => by
    unfold Marking.slotVariable
    split_ifs with hd
    · have he : (⟨.inl (Fin.last _, outerSlot r c), hd⟩ : DiagramEdge E) = Eq' (.inr c) :=
        Subtype.ext (by show _ = (outer c).1; simp only [outer]; rw [dif_pos hd])
      simp only [he, hptsOuter, List.head_cons]
    · have he : (⟨E.edge (.inl (Fin.last _, outerSlot r c)), by
          rw [isSource_edge]; simpa using hd⟩ : DiagramEdge E) = Eq' (.inr c) :=
        Subtype.ext (by
          show _ = (outer c).1
          simp only [outer]
          rw [dif_neg hd]
          exact attachEdge_outerSlot c)
      simp only [he, hptsOuter, List.getLast_singleton]
  refine ⟨μ,
    { left := attachLeft e
      right := attachRight e
      left_degree := attachLeft_degree
      right_degree := attachRight_degree
      numCrossings_eq := rfl
      isPositive_eq := fun c => by
        show Fin.snoc (α := fun _ => Bool) D.isPositive p c = _
        induction c using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          exact (Fin.append_right D.isPositive (fun _ : Fin 1 => p) (0 : Fin 1)).symm
        | cast c =>
          rw [Fin.snoc_castSucc]
          exact (Fin.append_left D.isPositive (fun _ : Fin 1 => p) c).symm
      mark := ε
      markless := ⟨fun ⟨f, hf⟩ => by
        rw [hlen] at hf
        exact μ₁.circleNames_ne_nil h₁ f (by simpa [Q] using hf)⟩
      markless_left := h₁
      markless_right := ⟨fun ⟨f, _⟩ => f.elim0⟩
      corner_left := fun c k => by
        show μ.slotVariable (c.castSucc, (if Fin.snoc (α := fun _ => Bool) D.isPositive p
          c.castSucc = true then ![2, 1, 0, 3] else ![3, 2, 1, 0]) k) = F₁ _
        rw [Fin.snoc_castSucc, hold]
        rfl
      corner_right := fun c k => by
        obtain rfl : c = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        show μ.slotVariable (Fin.last _, (if Fin.snoc (α := fun _ => Bool) D.isPositive p
          (Fin.last _) = true then ![2, 1, 0, 3] else ![3, 2, 1, 0]) k) =
            F₂ (μ₂.slotVariable (⟨0, Nat.one_pos⟩,
              (if p = true then ![2, 1, 0, 3] else ![3, 2, 1, 0]) k))
        rw [Fin.snoc_last]
        generalize (if p = true then (![2, 1, 0, 3] : Fin 4 → Fin 4) else ![3, 2, 1, 0]) k = s
        obtain ⟨j, rfl⟩ : ∃ j, stripSlot r j = s := ⟨s - r, by simp [stripSlot]⟩
        refine Eq.trans ?_ (congrArg F₂ (Marking.slotVariable_ofStripCrossing r p _ j)).symm
        obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := exists_end j
        · rw [houtSlot]
          simp [F₂, attachRight, GluedMarking.gluedPoint_C, Gluing.subst, endCases_outerEnd]
        · rw [hinner]
          simp [F₂, attachRight, GluedMarking.gluedPoint_C, Gluing.subst, endCases_innerEnd]
      arcs_perm := ?_ }, rfl, rfl⟩
  show ((μ₁.arcs.map (Prod.map F₁ F₁)) ++ μ₂.arcs.map (Prod.map F₂ F₂)).Perm μ.arcs
  have h₂ : μ₂.arcs = [] := by
    rw [Marking.arcs, List.append_eq_nil_iff]
    refine ⟨List.flatMap_eq_nil_iff.2 fun x _ => ?_, List.flatMap_eq_nil_iff.2 fun f _ => f.elim0⟩
    obtain ⟨j, hj, -⟩ := Marking.edgePoints_ofStripCrossing r p x
    simp [Marking.edgeArcs, μ₂, hj]
  have hedges : ((Marking.edgeList D).map (Eq' ∘ Sum.inl) ++
      (List.finRange 2).map (Eq' ∘ Sum.inr)).Perm (Marking.edgeList E) := by
    refine (List.perm_ext_iff_of_nodup ?_ Marking.nodup_edgeList).2 fun y => ?_
    · refine List.nodup_append.2 ⟨Marking.nodup_edgeList.map (Eq'.injective.comp Sum.inl_injective),
        (List.nodup_finRange _).map (Eq'.injective.comp Sum.inr_injective), ?_⟩
      simp only [List.mem_map, Function.comp_apply]
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hxy
      exact Sum.inl_ne_inr (Eq'.injective hxy)
    · obtain ⟨y | y, rfl⟩ := Eq'.surjective y <;> simp [Marking.mem_edgeList, Eq'.injective.eq_iff]
  rw [h₂, List.map_nil, List.append_nil]
  refine List.Perm.trans ?_ ((hedges.flatMap_right _).append_right _)
  simp only [Marking.arcs, List.map_append, List.map_flatMap, List.flatMap_append, List.flatMap_map,
    Function.comp_apply, Marking.edgeArcs, Marking.circleArcs, hpts, hptsOuter,
    ← List.map_tail, List.zip_map, List.tail_cons, List.zip_nil_left]
  rw [List.flatMap_eq_nil_iff.2 (fun _ _ => rfl), List.append_nil]
  refine List.Perm.append_left _ (List.Perm.of_eq (List.flatMap_congr fun f _ => ?_))
  show _ = ((μ.circlePoints f).rotate 1).zip (μ.circlePoints f)
  rw [hcirc f, ← List.map_rotate, List.zip_map]

end Canon.LinkHomology.KhovanovRozansky

end
