import Canon.Other.Proofs.Lemmas.Knot.Tangle.KinkCodes
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Splice
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluedRows
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkingOfLists

/-!
# Markings of codes put side by side and of joined ends

Two marked codes side by side, their ends renumbered, are glued without joins. A code with its
last two ends joined is glued from the code and one strand, with a join at each end of the strand:
the marks before the join, the two joins and the marks after it follow each other along one edge,
or round one circle when the strand closes up.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial VirtualTangleDiagram

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D)

/-- The names of the marks of an edge, in order. -/
def edgeNames (x : DiagramEdge D) : List μ.InternalMark := List.ofFn fun k => Sum.inl ⟨x, k⟩

/-- The names of the marks of a free circle, in order. -/
def circleNames (f : Fin D.numFreeCircles) : List μ.InternalMark :=
  List.ofFn fun k => Sum.inr ⟨f, k⟩

/-- The points of an edge are its marks, in order, between the end points at the boundary. -/
lemma edgePoints_eq_names (x : DiagramEdge D) :
    μ.edgePoints x = μ.endPoint x.1 ++ (μ.edgeNames x).map X ++ μ.endPoint (D.edge x.1) := by
  rw [edgePoints, edgeNames, List.map_ofFn]
  rfl

/-- The points of a free circle are its marks in order. -/
lemma circlePoints_eq_names (f : Fin D.numFreeCircles) :
    μ.circlePoints f = (μ.circleNames f).map X := by
  rw [circlePoints, circleNames, List.map_ofFn]
  rfl

/-- An edge between two crossings carries a mark. -/
lemma edgeNames_ne_nil (x : DiagramEdge D) (y z : Fin D.numCrossings × Fin 4)
    (hy : x.1 = Sum.inl y) (hz : D.edge x.1 = Sum.inl z) : μ.edgeNames x ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [edgeNames, List.length_ofFn, List.length_nil] at this
  exact (μ.edgeMarks_pos x y z hy hz).ne' this

/-- Without markless circles every free circle carries a mark. -/
lemma circleNames_ne_nil (h : IsEmpty μ.MarklessCircle) (f : Fin D.numFreeCircles) :
    μ.circleNames f ≠ [] := by
  intro h0
  have := congrArg List.length h0
  simp only [circleNames, List.length_ofFn, List.length_nil] at this
  exact h.false ⟨f, this⟩

/-- The marks named on an edge are those of that edge. -/
lemma mem_edgeNames {x : DiagramEdge D} {k : μ.InternalMark} :
    k ∈ μ.edgeNames x ↔ ∃ i, k = Sum.inl ⟨x, i⟩ := by
  simp [edgeNames, List.mem_ofFn, eq_comm]

/-- The marks named on a free circle are those of that circle. -/
lemma mem_circleNames {f : Fin D.numFreeCircles} {k : μ.InternalMark} :
    k ∈ μ.circleNames f ↔ ∃ i, k = Sum.inr ⟨f, i⟩ := by
  simp [circleNames, List.mem_ofFn, eq_comm]

/-- No mark is named twice on one edge. -/
lemma nodup_edgeNames (x : DiagramEdge D) : (μ.edgeNames x).Nodup :=
  List.nodup_ofFn.2 fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective h)).2

/-- No mark is named twice on one free circle. -/
lemma nodup_circleNames (f : Fin D.numFreeCircles) : (μ.circleNames f).Nodup :=
  List.nodup_ofFn.2 fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr_injective h)).2

/-- A mark lies on one edge only. -/
lemma eq_of_mem_edgeNames {x x' : DiagramEdge D} {k : μ.InternalMark} (h : k ∈ μ.edgeNames x)
    (h' : k ∈ μ.edgeNames x') : x = x' := by
  obtain ⟨i, rfl⟩ := μ.mem_edgeNames.1 h
  obtain ⟨i', h'⟩ := μ.mem_edgeNames.1 h'
  exact congrArg Sigma.fst (Sum.inl_injective h')

/-- A mark lies on one free circle only. -/
lemma eq_of_mem_circleNames {f f' : Fin D.numFreeCircles} {k : μ.InternalMark}
    (h : k ∈ μ.circleNames f) (h' : k ∈ μ.circleNames f') : f = f' := by
  obtain ⟨i, rfl⟩ := μ.mem_circleNames.1 h
  obtain ⟨i', h'⟩ := μ.mem_circleNames.1 h'
  exact congrArg Sigma.fst (Sum.inr_injective h')

/-- A mark on an edge lies on no free circle. -/
lemma notMem_circleNames {x : DiagramEdge D} {f : Fin D.numFreeCircles} {k : μ.InternalMark}
    (h : k ∈ μ.edgeNames x) : k ∉ μ.circleNames f := by
  obtain ⟨i, rfl⟩ := μ.mem_edgeNames.1 h
  simp [mem_circleNames]

/-- Every mark lies on an edge or on a free circle. -/
lemma exists_mem_names (k : μ.InternalMark) :
    (∃ x, k ∈ μ.edgeNames x) ∨ ∃ f, k ∈ μ.circleNames f := by
  rcases k with ⟨x, i⟩ | ⟨f, i⟩
  exacts [.inl ⟨x, μ.mem_edgeNames.2 ⟨i, rfl⟩⟩, .inr ⟨f, μ.mem_circleNames.2 ⟨i, rfl⟩⟩]

end Marking

section Points

variable {b' b : ℕ} {D : VirtualTangleDiagram b'} {μ : Marking D} {ι κ : Type}
  (f : Fin b' → MvPolynomial ι (MvPolynomial (Fin b) ℚ)) (j : ι → κ) (g : μ.InternalMark → κ)

/-- A mark goes to the variable that gluing gives it. -/
lemma gluedPoint_X (k : μ.InternalMark) : gluedPoint f j g (X k) = X (g k) :=
  eval₂Hom_X' _ _ _

/-- The point of a boundary end goes to its image among the glued points. -/
lemma map_endPoint_inr (i : Fin b') :
    (μ.endPoint (Sum.inr i)).map (gluedPoint f j g) = [rename j (f i)] := by
  simp [Marking.endPoint, GluedMarking.gluedPoint_C, Gluing.subst]

/-- The marks named along an edge, with the images of its ends, as points of a glued diagram. -/
lemma map_edgePoints (x : DiagramEdge D) :
    (μ.edgePoints x).map (gluedPoint f j g) = (μ.endPoint x.1).map (gluedPoint f j g) ++
      (μ.edgeNames x).map (fun k => X (g k)) ++
        (μ.endPoint (D.edge x.1)).map (gluedPoint f j g) := by
  simp [μ.edgePoints_eq_names, List.map_map, Function.comp_def, gluedPoint_X]

/-- The points of a free circle go to the glued variables of its marks. -/
lemma map_circlePoints (c : Fin D.numFreeCircles) :
    (μ.circlePoints c).map (gluedPoint f j g) = (μ.circleNames c).map fun k => X (g k) := by
  simp [μ.circlePoints_eq_names, List.map_map, Function.comp_def, gluedPoint_X]

end Points

section Juxtapose

variable {b₁ b₂ b : ℕ}

/-- Two marked codes side by side with their ends renumbered are glued without joins. -/
theorem exists_gluedMarking_juxtapose (O : VirtualTangleDiagram b₁) (L : VirtualTangleDiagram b₂)
    (e : Fin (b₁ + b₂) ≃ Fin b) (μ₁ : Marking O) (μ₂ : Marking L)
    (h₁ : IsEmpty μ₁.MarklessCircle) (h₂ : IsEmpty μ₂.MarklessCircle) :
    ∃ (μ : Marking (renumberEnds e (juxtapose O L))) (G : GluedMarking Empty μ₁ μ₂ μ),
      G.left = (fun i => C (X (e (Fin.castAdd b₂ i)))) ∧
        G.right = fun i => C (X (e (Fin.natAdd b₁ i))) := by
  let D := renumberEnds e (juxtapose O L)
  let Φ : ((Fin O.numCrossings × Fin 4) ⊕ Fin b₁) ⊕ ((Fin L.numCrossings × Fin 4) ⊕ Fin b₂) ≃
      (Fin D.numCrossings × Fin 4) ⊕ Fin b :=
    (juxtaposePlace _ _ b₁ b₂).trans ((Equiv.refl _).sumCongr e)
  have hedge : ∀ x, D.edge (Φ x) = Φ (Sum.map O.edge L.edge x) := fun x => by
    show Φ (Sum.map O.edge L.edge (Φ.symm (Φ x))) = _
    rw [Equiv.symm_apply_apply]
  have hsrc : ∀ x, isSource D (Φ x) = Sum.elim (isSource O) (isSource L) x := by
    rintro ((⟨c, k⟩ | i) | (⟨c, k⟩ | i))
    · show ![false, Fin.append O.isPositive L.isPositive (Fin.castAdd _ c), true,
        !Fin.append O.isPositive L.isPositive (Fin.castAdd _ c)] k = _
      rw [Fin.append_left]
      rfl
    · show Fin.append O.isInward L.isInward (e.symm (e (Fin.castAdd _ i))) = _
      rw [Equiv.symm_apply_apply, Fin.append_left]
      rfl
    · show ![false, Fin.append O.isPositive L.isPositive (Fin.natAdd _ c), true,
        !Fin.append O.isPositive L.isPositive (Fin.natAdd _ c)] k = _
      rw [Fin.append_right]
      rfl
    · show Fin.append O.isInward L.isInward (e.symm (e (Fin.natAdd _ i))) = _
      rw [Equiv.symm_apply_apply, Fin.append_right]
      rfl
  let E : DiagramEdge O ⊕ DiagramEdge L ≃ DiagramEdge D :=
    (Equiv.subtypeSum (p := fun x => Sum.elim (isSource O) (isSource L) x = true)).symm.trans
      (Φ.subtypeEquiv fun x => by rw [hsrc])
  let Cf : Fin O.numFreeCircles ⊕ Fin L.numFreeCircles ≃ Fin D.numFreeCircles := finSumFinEquiv
  let K := Empty ⊕ μ₁.InternalMark ⊕ μ₂.InternalMark
  let g₁ : μ₁.InternalMark → K := fun k => .inr (.inl k)
  let g₂ : μ₂.InternalMark → K := fun k => .inr (.inr k)
  have hg₁ : Function.Injective g₁ := Sum.inr_injective.comp Sum.inl_injective
  have hg₂ : Function.Injective g₂ := Sum.inr_injective.comp Sum.inr_injective
  let P : DiagramEdge D → List K := fun x =>
    (E.symm x).elim (fun y => (μ₁.edgeNames y).map g₁) fun y => (μ₂.edgeNames y).map g₂
  let Q : Fin D.numFreeCircles → List K := fun f =>
    (Cf.symm f).elim (fun y => (μ₁.circleNames y).map g₁) fun y => (μ₂.circleNames y).map g₂
  have hP : ∀ y, P (E y) = y.elim (fun y => (μ₁.edgeNames y).map g₁)
      fun y => (μ₂.edgeNames y).map g₂ := fun y => by simp [P]
  have hQ : ∀ y, Q (Cf y) = y.elim (fun y => (μ₁.circleNames y).map g₁)
      fun y => (μ₂.circleNames y).map g₂ := fun y => by simp [Q]
  obtain ⟨μ, ε, hedgeP, hcircP, hlen⟩ := Marking.exists_marking_of_lists P Q (fun x y z hy hz => by
      obtain ⟨x, rfl⟩ := E.surjective x
      have hz' : Φ (Sum.map O.edge L.edge (Φ.symm (E x).1)) = Sum.inl z := by
        rw [← hedge, Equiv.apply_symm_apply, hz]
      rcases x with x | x
      · have hx : Φ.symm (E (.inl x)).1 = .inl x.1 := Φ.symm_apply_eq.2 rfl
        rw [hx] at hz'
        rcases hxv : x.1 with y' | i
        · rcases hxw : O.edge x.1 with z' | i
          · simpa [hP] using μ₁.edgeNames_ne_nil x y' z' hxv hxw
          · rw [Sum.map_inl, hxw] at hz'
            exact absurd hz' Sum.inr_ne_inl
        · have hy' : Φ (.inl x.1) = .inl y := hy
          rw [hxv] at hy'
          exact absurd hy' Sum.inr_ne_inl
      · have hx : Φ.symm (E (.inr x)).1 = .inr x.1 := Φ.symm_apply_eq.2 rfl
        rw [hx] at hz'
        rcases hxv : x.1 with y' | i
        · rcases hxw : L.edge x.1 with z' | i
          · simpa [hP] using μ₂.edgeNames_ne_nil x y' z' hxv hxw
          · rw [Sum.map_inr, hxw] at hz'
            exact absurd hz' Sum.inr_ne_inl
        · have hy' : Φ (.inr x.1) = .inl y := hy
          rw [hxv] at hy'
          exact absurd hy' Sum.inr_ne_inl)
    (fun k => by
      rcases k with k | k | k
      · exact k.elim
      · rcases μ₁.exists_mem_names k with ⟨x, h⟩ | ⟨f, h⟩
        exacts [.inl ⟨E (.inl x), by rw [hP]; exact List.mem_map_of_mem h⟩,
          .inr ⟨Cf (.inl f), by rw [hQ]; exact List.mem_map_of_mem h⟩]
      · rcases μ₂.exists_mem_names k with ⟨x, h⟩ | ⟨f, h⟩
        exacts [.inl ⟨E (.inr x), by rw [hP]; exact List.mem_map_of_mem h⟩,
          .inr ⟨Cf (.inr f), by rw [hQ]; exact List.mem_map_of_mem h⟩])
    (fun x => by
      obtain ⟨x | x, rfl⟩ := E.surjective x <;> rw [hP]
      exacts [(μ₁.nodup_edgeNames x).map hg₁, (μ₂.nodup_edgeNames x).map hg₂])
    (fun f => by
      obtain ⟨f | f, rfl⟩ := Cf.surjective f <;> rw [hQ]
      exacts [(μ₁.nodup_circleNames f).map hg₁, (μ₂.nodup_circleNames f).map hg₂])
    (fun x x' k h h' => by
      obtain ⟨x | x, rfl⟩ := E.surjective x <;> obtain ⟨x' | x', rfl⟩ := E.surjective x' <;>
        simp only [hP, Sum.elim_inl, Sum.elim_inr, List.mem_map] at h h' <;>
        obtain ⟨a, ha, rfl⟩ := h <;> obtain ⟨a', ha', he⟩ := h'
      · rw [μ₁.eq_of_mem_edgeNames ha (hg₁ he ▸ ha')]
      · exact absurd (Sum.inr_injective he) Sum.inr_ne_inl
      · exact absurd (Sum.inr_injective he) Sum.inl_ne_inr
      · rw [μ₂.eq_of_mem_edgeNames ha (hg₂ he ▸ ha')])
    (fun x x' k h h' => by
      obtain ⟨x | x, rfl⟩ := Cf.surjective x <;> obtain ⟨x' | x', rfl⟩ := Cf.surjective x' <;>
        simp only [hQ, Sum.elim_inl, Sum.elim_inr, List.mem_map] at h h' <;>
        obtain ⟨a, ha, rfl⟩ := h <;> obtain ⟨a', ha', he⟩ := h'
      · rw [μ₁.eq_of_mem_circleNames ha (hg₁ he ▸ ha')]
      · exact absurd (Sum.inr_injective he) Sum.inr_ne_inl
      · exact absurd (Sum.inr_injective he) Sum.inl_ne_inr
      · rw [μ₂.eq_of_mem_circleNames ha (hg₂ he ▸ ha')])
    (fun x f k h h' => by
      obtain ⟨x | x, rfl⟩ := E.surjective x <;> obtain ⟨f | f, rfl⟩ := Cf.surjective f <;>
        simp only [hP, hQ, Sum.elim_inl, Sum.elim_inr, List.mem_map] at h h' <;>
        obtain ⟨a, ha, rfl⟩ := h <;> obtain ⟨a', ha', he⟩ := h'
      · exact μ₁.notMem_circleNames ha (hg₁ he ▸ ha')
      · exact absurd (Sum.inr_injective he) Sum.inr_ne_inl
      · exact absurd (Sum.inr_injective he) Sum.inl_ne_inr
      · exact μ₂.notMem_circleNames ha (hg₂ he ▸ ha'))
  let f₁ : Fin b₁ → MvPolynomial Empty (MvPolynomial (Fin b) ℚ) :=
    fun i => C (X (e (Fin.castAdd b₂ i)))
  let f₂ : Fin b₂ → MvPolynomial Empty (MvPolynomial (Fin b) ℚ) :=
    fun i => C (X (e (Fin.natAdd b₁ i)))
  let F₁ := gluedPoint f₁ (ε ∘ Sum.inl) (ε ∘ g₁)
  let F₂ := gluedPoint f₂ (ε ∘ Sum.inl) (ε ∘ g₂)
  have hend₁ : ∀ y, (μ₁.endPoint y).map F₁ = μ.endPoint (Φ (.inl y)) := by
    rintro (y | i)
    · rfl
    · rw [map_endPoint_inr]
      show [rename _ (f₁ i)] = [C (X (e (Fin.castAdd b₂ i)))]
      simp [f₁]
  have hend₂ : ∀ y, (μ₂.endPoint y).map F₂ = μ.endPoint (Φ (.inr y)) := by
    rintro (y | i)
    · rfl
    · rw [map_endPoint_inr]
      show [rename _ (f₂ i)] = [C (X (e (Fin.natAdd b₁ i)))]
      simp [f₂]
  have hpts₁ : ∀ x, μ.edgePoints (E (.inl x)) = (μ₁.edgePoints x).map F₁ := fun x => by
    have hE : (E (.inl x)).1 = Φ (.inl x.1) := rfl
    rw [hedgeP, hE, hedge, map_edgePoints, hend₁, hend₁, hP]
    simp [List.map_map, Function.comp_def]
  have hpts₂ : ∀ x, μ.edgePoints (E (.inr x)) = (μ₂.edgePoints x).map F₂ := fun x => by
    have hE : (E (.inr x)).1 = Φ (.inr x.1) := rfl
    rw [hedgeP, hE, hedge, map_edgePoints, hend₂, hend₂, hP]
    simp [List.map_map, Function.comp_def]
  have hcir₁ : ∀ f, μ.circlePoints (Cf (.inl f)) = (μ₁.circlePoints f).map F₁ := fun f => by
    rw [hcircP, map_circlePoints, hQ]
    simp [List.map_map, Function.comp_def]
  have hcir₂ : ∀ f, μ.circlePoints (Cf (.inr f)) = (μ₂.circlePoints f).map F₂ := fun f => by
    rw [hcircP, map_circlePoints, hQ]
    simp [List.map_map, Function.comp_def]
  have hslot₁ : ∀ c k, μ.slotVariable (Fin.castAdd _ c, k) = F₁ (μ₁.slotVariable (c, k)) := by
    intro c k
    have hs : isSource D (.inl (Fin.castAdd _ c, k)) = isSource O (.inl (c, k)) :=
      hsrc (.inl (.inl (c, k)))
    by_cases h : isSource O (.inl (c, k)) = true
    · rw [Marking.slotVariable, Marking.slotVariable, dif_pos (hs.trans h), dif_pos h]
      simp only [show (⟨.inl (Fin.castAdd _ c, k), hs.trans h⟩ : DiagramEdge D) =
        E (.inl ⟨.inl (c, k), h⟩) from rfl, hpts₁, List.head_map]
    · rw [Marking.slotVariable, Marking.slotVariable, dif_neg (by rwa [hs]), dif_neg h]
      simp only [show (⟨D.edge (.inl (Fin.castAdd _ c, k)),
          by rw [isSource_edge, hs]; simpa using h⟩ : DiagramEdge D) =
        E (.inl ⟨O.edge (.inl (c, k)), by rw [isSource_edge]; simpa using h⟩) from
          Subtype.ext (hedge (.inl (.inl (c, k)))), hpts₁, List.getLast_map]
  have hslot₂ : ∀ c k, μ.slotVariable (Fin.natAdd _ c, k) = F₂ (μ₂.slotVariable (c, k)) := by
    intro c k
    have hs : isSource D (.inl (Fin.natAdd _ c, k)) = isSource L (.inl (c, k)) :=
      hsrc (.inr (.inl (c, k)))
    by_cases h : isSource L (.inl (c, k)) = true
    · rw [Marking.slotVariable, Marking.slotVariable, dif_pos (hs.trans h), dif_pos h]
      simp only [show (⟨.inl (Fin.natAdd _ c, k), hs.trans h⟩ : DiagramEdge D) =
        E (.inr ⟨.inl (c, k), h⟩) from rfl, hpts₂, List.head_map]
    · rw [Marking.slotVariable, Marking.slotVariable, dif_neg (by rwa [hs]), dif_neg h]
      simp only [show (⟨D.edge (.inl (Fin.natAdd _ c, k)),
          by rw [isSource_edge, hs]; simpa using h⟩ : DiagramEdge D) =
        E (.inr ⟨L.edge (.inl (c, k)), by rw [isSource_edge]; simpa using h⟩) from
          Subtype.ext (hedge (.inr (.inl (c, k)))), hpts₂, List.getLast_map]
  refine ⟨μ,
    { left := f₁
      right := f₂
      left_degree := fun i => hasTotalDegree_C_X _
      right_degree := fun i => hasTotalDegree_C_X _
      numCrossings_eq := rfl
      isPositive_eq := fun c => rfl
      mark := ε
      markless := ⟨fun ⟨f, hf⟩ => by
        obtain ⟨f, rfl⟩ := Cf.surjective f
        rw [hlen, hQ] at hf
        rcases f with f | f <;> simp at hf
        exacts [μ₁.circleNames_ne_nil h₁ f hf, μ₂.circleNames_ne_nil h₂ f hf]⟩
      markless_left := h₁
      markless_right := h₂
      corner_left := fun c k => by
        have hp : D.isPositive (Fin.castAdd _ c) = O.isPositive c := Fin.append_left _ _ c
        show μ.slotVariable (Fin.castAdd _ c, (if D.isPositive (Fin.castAdd _ c) = true then
          ![2, 1, 0, 3] else ![3, 2, 1, 0]) k) = F₁ _
        rw [hp, hslot₁]
        rfl
      corner_right := fun c k => by
        have hp : D.isPositive (Fin.natAdd _ c) = L.isPositive c := Fin.append_right _ _ c
        show μ.slotVariable (Fin.natAdd _ c, (if D.isPositive (Fin.natAdd _ c) = true then
          ![2, 1, 0, 3] else ![3, 2, 1, 0]) k) = F₂ _
        rw [hp, hslot₂]
        rfl
      arcs_perm := ?_ }, rfl, rfl⟩
  have hedges : (((Marking.edgeList O).map (E ∘ Sum.inl)) ++
      (Marking.edgeList L).map (E ∘ Sum.inr)).Perm (Marking.edgeList D) := by
    refine (List.perm_ext_iff_of_nodup ?_ Marking.nodup_edgeList).2 fun y => ?_
    · refine List.nodup_append.2 ⟨Marking.nodup_edgeList.map (E.injective.comp Sum.inl_injective),
        Marking.nodup_edgeList.map (E.injective.comp Sum.inr_injective), ?_⟩
      simp only [List.mem_map, Function.comp_apply]
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
      exact Sum.inl_ne_inr (E.injective h)
    · obtain ⟨y | y, rfl⟩ := E.surjective y <;>
        simp [Marking.mem_edgeList, E.injective.eq_iff]
  have hcircles : (((List.finRange O.numFreeCircles).map (Cf ∘ Sum.inl)) ++
      (List.finRange L.numFreeCircles).map (Cf ∘ Sum.inr)).Perm
        (List.finRange D.numFreeCircles) := by
    refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun y => ?_
    · refine List.nodup_append.2 ⟨(List.nodup_finRange _).map (Cf.injective.comp Sum.inl_injective),
        (List.nodup_finRange _).map (Cf.injective.comp Sum.inr_injective), ?_⟩
      simp only [List.mem_map, Function.comp_apply]
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
      exact Sum.inl_ne_inr (Cf.injective h)
    · obtain ⟨y | y, rfl⟩ := Cf.surjective y <;> simp [Cf.injective.eq_iff]
  show ((μ₁.arcs.map (Prod.map F₁ F₁)) ++ μ₂.arcs.map (Prod.map F₂ F₂)).Perm μ.arcs
  refine List.Perm.trans ?_ ((hedges.flatMap_right _).append (hcircles.flatMap_right _))
  simp only [Marking.arcs, List.map_append, List.map_flatMap, List.flatMap_append, List.flatMap_map,
    Function.comp_apply, Marking.edgeArcs, Marking.circleArcs, hpts₁, hpts₂, hcir₁, hcir₂,
    ← List.map_rotate, ← List.map_tail, List.zip_map]
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc _ _ _).append_left _

end Juxtapose

section Join

variable {b : ℕ}

/-- The marking of one strand without marks between its ends. -/
def Marking.ofStrand (v : Bool) : Marking (oneStrand v) :=
  ⟨fun _ => 0, fun f => f.elim0, fun _ y => y.1.elim0⟩

/-- A list that is mapped by functions adding nothing, apart from one member. -/
lemma flatMap_perm_cons {α β : Type*} {l : List α} (h : l.Nodup) {x₀ : α} (hx₀ : x₀ ∈ l)
    (g : α → List β) (hg : ∀ x, x ≠ x₀ → g x = []) : (l.flatMap g).Perm (g x₀) := by
  classical
  refine ((List.perm_cons_erase hx₀).flatMap_right g).trans (List.Perm.of_eq ?_)
  rw [List.flatMap_cons, List.flatMap_eq_nil_iff.2 fun x hx => hg x (h.mem_erase_iff.1 hx).1,
    List.append_nil]

/-- A marked code with its last two ends joined is glued from the code and one strand, the two
ends of the strand becoming two marks. -/
theorem exists_gluedMarking_joinEnds (E : VirtualTangleDiagram (b + 2))
    (hE : E.isInward (Fin.natAdd b 0) ≠ E.isInward (Fin.natAdd b 1)) (μ₁ : Marking E)
    (h₁ : IsEmpty μ₁.MarklessCircle) :
    ∃ (μ : Marking (joinEnds E hE)) (G : GluedMarking (Fin 2) μ₁
        (Marking.ofStrand (!E.isInward (Fin.natAdd b 0))) μ),
      G.left = Fin.append (fun i => C (X i)) (fun j => X j) ∧ G.right = fun j => X j := by
  classical
  let D := joinEnds E hE
  let v := !E.isInward (Fin.natAdd b 0)
  let μ₂ := Marking.ofStrand v
  let j₀ : Fin 2 := if v then 0 else 1
  have hj₀ : E.isInward (Fin.natAdd b j₀) = false := by
    cases h : E.isInward (Fin.natAdd b 0) <;> simp [j₀, v, h]
    cases h' : E.isInward (Fin.natAdd b 1) <;>
      first | exact absurd (h.trans h'.symm) hE | simp_all
  have hj₁ : E.isInward (Fin.natAdd b (1 - j₀)) = true := by
    cases h : E.isInward (Fin.natAdd b 0) <;> simp [j₀, v, h]
    cases h' : E.isInward (Fin.natAdd b 1) <;>
      first | exact absurd (h.trans h'.symm) hE | simp_all
  let outEnd : (Fin E.numCrossings × Fin 4) ⊕ Fin (b + 2) := Sum.inr (Fin.natAdd b j₀)
  let inEnd : DiagramEdge E := ⟨Sum.inr (Fin.natAdd b (1 - j₀)), hj₁⟩
  have hends : ∀ j : Fin 2, j = j₀ ∨ j = 1 - j₀ := fun j => by
    revert j; generalize j₀ = i; revert i; decide
  have hloop : E.edge (Sum.inr (Fin.natAdd b 0)) = Sum.inr (Fin.natAdd b 1) ↔
      E.edge outEnd = inEnd.1 := by
    have : j₀ = 0 ∨ j₀ = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j₀
    rcases this with h | h <;> simp only [outEnd, inEnd, h]
    · rfl
    · exact ⟨fun e => by rw [← e, E.edge_edge]; rfl,
        fun e => by rw [show (Sum.inr (Fin.natAdd b 0) : (Fin E.numCrossings × Fin 4) ⊕ _) =
          E.edge (Sum.inr (Fin.natAdd b 1)) from e.symm, E.edge_edge]⟩
  let ψ : DiagramEdge D → DiagramEdge E := fun x =>
    ⟨E.unjoinPlace x.1, by rcases x with ⟨y | i, h⟩ <;> exact h⟩
  have hψ : Function.Injective ψ := fun x x' h =>
    Subtype.ext (unjoinPlace_injective (congrArg Subtype.val h))
  have hψne : ∀ x, ψ x ≠ inEnd := fun x h =>
    unjoinPlace_ne x.1 (1 - j₀) (congrArg Subtype.val h)
  have hψsurj : ∀ y, y ≠ inEnd → ∃ x, ψ x = y := fun y hy => by
    obtain ⟨x, hx⟩ := exists_unjoinPlace (E := E) (y := y.1) fun j hj => by
      rcases hends j with e | e <;> rw [e] at hj
      · have := y.2
        rw [hj] at this
        exact Bool.false_ne_true (hj₀.symm.trans this)
      · exact hy (Subtype.ext hj)
    have hs : isSource D x = true := by
      have := y.2
      rw [← hx] at this
      rcases x with z | i <;> exact this
    exact ⟨⟨x, hs⟩, Subtype.ext hx⟩
  have hnot : ∀ y : DiagramEdge E, E.edge y.1 ≠ inEnd.1 := fun y h => by
    have := isSource_edge E y.1
    rw [h, y.2] at this
    exact Bool.noConfusion (inEnd.2.symm.trans this)
  have hnext : ∀ x : DiagramEdge D, E.unjoinPlace (D.edge x.1) =
      if E.edge (ψ x).1 = outEnd then E.edge inEnd.1 else E.edge (ψ x).1 := fun x => by
    refine (unjoinPlace_joinPartner x.1).trans ?_
    split_ifs with h
    · have h' : E.edge (E.unjoinPlace x.1) = Sum.inr (Fin.natAdd b j₀) := h
      have : j₀ = 0 ∨ j₀ = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j₀
      rcases this with e | e <;> simp [jumpEnds, h', inEnd, e]
    · refine jumpEnds_of_ne fun j hj => ?_
      rcases hends j with e | e <;> rw [e] at hj
      exacts [h hj, hnot (ψ x) hj]
  let K := Fin 2 ⊕ μ₁.InternalMark ⊕ μ₂.InternalMark
  let g₁ : μ₁.InternalMark → K := fun k => .inr (.inl k)
  have hg₁ : Function.Injective g₁ := Sum.inr_injective.comp Sum.inl_injective
  let P : DiagramEdge D → List K := fun x => (μ₁.edgeNames (ψ x)).map g₁ ++
    if E.edge (ψ x).1 = outEnd then [.inl j₀, .inl (1 - j₀)] ++ (μ₁.edgeNames inEnd).map g₁ else []
  have hnum : D.numFreeCircles = E.numFreeCircles +
      if E.edge outEnd = inEnd.1 then 1 else 0 := by
    by_cases h : E.edge outEnd = inEnd.1
    · rw [if_pos h]; exact congrArg (E.numFreeCircles + ·) (if_pos (hloop.2 h))
    · rw [if_neg h]; exact congrArg (E.numFreeCircles + ·) (if_neg fun e => h (hloop.1 e))
  let Q : Fin D.numFreeCircles → List K := fun f =>
    if h : (f : ℕ) < E.numFreeCircles then (μ₁.circleNames ⟨f, h⟩).map g₁
    else [.inl (1 - j₀)] ++ (μ₁.edgeNames inEnd).map g₁ ++ [.inl j₀]
  let old : Fin E.numFreeCircles → Fin D.numFreeCircles := fun f => ⟨f, by omega⟩
  have hQold : ∀ f, Q (old f) = (μ₁.circleNames f).map g₁ := fun f => dif_pos f.2
  have hsplitQ : ∀ f, (∃ f', f = old f') ∨ (E.edge outEnd = inEnd.1 ∧
      (f : ℕ) = E.numFreeCircles ∧
      Q f = [.inl (1 - j₀)] ++ (μ₁.edgeNames inEnd).map g₁ ++ [.inl j₀]) := fun f => by
    by_cases h : (f : ℕ) < E.numFreeCircles
    · exact .inl ⟨⟨f, h⟩, rfl⟩
    · have hf := f.2
      by_cases hl : E.edge outEnd = inEnd.1
      · rw [if_pos hl] at hnum
        exact .inr ⟨hl, by omega, dif_neg h⟩
      · rw [if_neg hl] at hnum
        omega
  have hmemP : ∀ x k, k ∈ P x → (∃ c ∈ μ₁.edgeNames (ψ x), g₁ c = k) ∨
      (E.edge (ψ x).1 = outEnd ∧ ((∃ j, k = .inl j) ∨ ∃ c ∈ μ₁.edgeNames inEnd, g₁ c = k)) := by
    intro x k hk
    simp only [P] at hk
    split_ifs at hk with h
    · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with hk | (hk | hk) | hk
      exacts [.inl hk, .inr ⟨h, .inl ⟨_, hk⟩⟩, .inr ⟨h, .inl ⟨_, hk⟩⟩, .inr ⟨h, .inr hk⟩]
    · exact .inl (by simpa using hk)
  have hunique : ∀ x x' : DiagramEdge D, E.edge (ψ x).1 = outEnd → E.edge (ψ x').1 = outEnd →
      x = x' := fun x x' h h' => hψ (Subtype.ext (E.edge.injective (h.trans h'.symm)))
  have hnoloop : ∀ x, E.edge (ψ x).1 = outEnd → E.edge outEnd ≠ inEnd.1 := fun x h e =>
    hψne x (Subtype.ext (by rw [← e, ← h, E.edge_edge]))
  obtain ⟨μ, ε, hedgeP, hcircP, hlen⟩ := Marking.exists_marking_of_lists P Q (fun x y z hy hz => by
      by_cases h : E.edge (ψ x).1 = outEnd
      · simp [P, h]
      · have hz' : E.edge (ψ x).1 = Sum.inl z := by
          have e := hnext x
          rw [if_neg h, hz] at e
          exact e.symm
        have hy' : (ψ x).1 = Sum.inl y := by
          show E.unjoinPlace x.1 = _
          rw [hy]
          rfl
        simpa [P, h] using μ₁.edgeNames_ne_nil (ψ x) y z hy' hz')
    (fun k => by
      have hin : ∀ k, k ∈ [(.inl j₀ : K), .inl (1 - j₀)] ++ (μ₁.edgeNames inEnd).map g₁ →
          (∃ x, k ∈ P x) ∨ ∃ f, k ∈ Q f := fun k hk => by
        by_cases hl : E.edge outEnd = inEnd.1
        · rw [if_pos hl] at hnum
          refine .inr ⟨⟨E.numFreeCircles, by omega⟩, ?_⟩
          simp only [Q, dif_neg (lt_irrefl _), List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hk ⊢
          tauto
        · obtain ⟨x, hx⟩ := hψsurj ⟨E.edge outEnd, by
            rw [isSource_edge]; simp [outEnd, isSource, hj₀]⟩ fun e => hl (congrArg Subtype.val e)
          have h : E.edge (ψ x).1 = outEnd := by rw [hx]; exact E.edge_edge _
          exact .inl ⟨x, by simp only [P, if_pos h]; exact List.mem_append_right _ hk⟩
      rcases k with j | k | k
      · rcases hends j with rfl | rfl <;> exact hin _ (by simp)
      · rcases μ₁.exists_mem_names k with ⟨y, hy⟩ | ⟨f, hf⟩
        · by_cases he : y = inEnd
          · subst he
            exact hin _ (List.mem_append_right _ (List.mem_map_of_mem hy))
          · obtain ⟨x, rfl⟩ := hψsurj y he
            exact .inl ⟨x, List.mem_append_left _ (List.mem_map_of_mem hy)⟩
        · exact .inr ⟨old f, hQold f ▸ List.mem_map_of_mem hf⟩
      · rcases k with ⟨_, i⟩ | ⟨f, _⟩
        exacts [i.elim0, f.elim0])
    (fun x => by
      refine List.nodup_append.2 ⟨(μ₁.nodup_edgeNames _).map hg₁, ?_, ?_⟩
      · split_ifs
        · refine List.nodup_append.2 ⟨?_, (μ₁.nodup_edgeNames _).map hg₁, ?_⟩
          · have : j₀ ≠ 1 - j₀ := by generalize j₀ = i; revert i; decide
            exact List.nodup_cons.2 ⟨fun h => this (Sum.inl_injective (List.mem_singleton.1 h)),
              List.nodup_singleton _⟩
          · simp only [List.mem_map]
            rintro k hk _ ⟨c, -, rfl⟩ rfl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with hk | hk <;> exact Sum.inr_ne_inl hk
        · exact List.nodup_nil
      · simp only [List.mem_map]
        rintro _ ⟨c, hc, rfl⟩ k hk rfl
        split_ifs at hk with h
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hk
          rcases hk with (hk | hk) | ⟨c', hc', hk⟩
          exacts [Sum.inr_ne_inl hk, Sum.inr_ne_inl hk,
            hψne x (μ₁.eq_of_mem_edgeNames hc (hg₁ hk ▸ hc'))]
        · exact List.not_mem_nil hk)
    (fun f => by
      rcases hsplitQ f with ⟨f', rfl⟩ | ⟨-, -, hf⟩
      · rw [hQold]; exact (μ₁.nodup_circleNames _).map hg₁
      · rw [hf]
        refine List.nodup_append.2 ⟨List.nodup_cons.2 ⟨?_, (μ₁.nodup_edgeNames _).map hg₁⟩,
          List.nodup_singleton _, ?_⟩
        · intro hm
          obtain ⟨c, -, h⟩ := List.mem_map.1 hm
          exact Sum.inr_ne_inl h
        · intro k hk l hl h
          rw [List.mem_singleton] at hl
          subst hl
          rcases List.mem_cons.1 hk with rfl | hk
          · exact absurd (Sum.inl_injective h) (by generalize j₀ = i; revert i; decide)
          obtain ⟨c, -, rfl⟩ := List.mem_map.1 hk
          exact Sum.inr_ne_inl h)
    (fun x x' k h h' => by
      rcases hmemP x k h with ⟨c, hc, rfl⟩ | ⟨hx, hk⟩ <;>
        rcases hmemP x' _ h' with ⟨c', hc', he⟩ | ⟨hx', hk'⟩
      · exact hψ (μ₁.eq_of_mem_edgeNames hc (hg₁ he ▸ hc'))
      · rcases hk' with ⟨j, hj⟩ | ⟨c', hc', he⟩
        exacts [absurd hj Sum.inr_ne_inl,
          absurd (μ₁.eq_of_mem_edgeNames hc (hg₁ he ▸ hc')) (hψne x)]
      · subst he
        rcases hk with ⟨j, hj⟩ | ⟨c, hc, he⟩
        exacts [absurd hj Sum.inr_ne_inl,
          absurd (μ₁.eq_of_mem_edgeNames hc' (hg₁ he ▸ hc)) (hψne x')]
      · exact hunique x x' hx hx')
    (fun f f' k h h' => by
      rcases hsplitQ f with ⟨g, rfl⟩ | ⟨-, hf, hq⟩ <;>
        rcases hsplitQ f' with ⟨g', rfl⟩ | ⟨-, hf', hq'⟩
      · simp only [hQold, List.mem_map] at h h'
        obtain ⟨c, hc, rfl⟩ := h
        obtain ⟨c', hc', he⟩ := h'
        rw [μ₁.eq_of_mem_circleNames hc (hg₁ he ▸ hc')]
      · simp only [hQold, hq', List.mem_map, List.mem_append, List.mem_singleton] at h h'
        obtain ⟨c, hc, rfl⟩ := h
        rcases h' with (h' | ⟨c', hc', he⟩) | h'
        exacts [absurd h' Sum.inr_ne_inl, absurd hc (μ₁.notMem_circleNames (hg₁ he ▸ hc')),
          absurd h' Sum.inr_ne_inl]
      · simp only [hQold, hq, List.mem_map, List.mem_append, List.mem_singleton] at h h'
        obtain ⟨c', hc', rfl⟩ := h'
        rcases h with (h | ⟨c, hc, he⟩) | h
        exacts [absurd h Sum.inr_ne_inl, absurd hc' (μ₁.notMem_circleNames (hg₁ he ▸ hc)),
          absurd h Sum.inr_ne_inl]
      · exact Fin.ext (hf.trans hf'.symm))
    (fun x f k h h' => by
      rcases hsplitQ f with ⟨g, rfl⟩ | ⟨hl, -, hq⟩
      · simp only [hQold, List.mem_map] at h'
        obtain ⟨c', hc', rfl⟩ := h'
        rcases hmemP x _ h with ⟨c, hc, he⟩ | ⟨-, ⟨j, hj⟩ | ⟨c, hc, he⟩⟩
        exacts [μ₁.notMem_circleNames hc (hg₁ he ▸ hc'), Sum.inr_ne_inl hj,
          μ₁.notMem_circleNames hc (hg₁ he ▸ hc')]
      · rcases hmemP x k h with ⟨c, hc, rfl⟩ | ⟨hx, -⟩
        · simp only [hq, List.mem_map, List.mem_append, List.mem_singleton] at h'
          rcases h' with (h' | ⟨c', hc', he⟩) | h'
          exacts [Sum.inr_ne_inl h', hψne x (μ₁.eq_of_mem_edgeNames hc (hg₁ he ▸ hc')),
            Sum.inr_ne_inl h']
        · exact hnoloop x hx hl)
  let f₁ : Fin (b + 2) → MvPolynomial (Fin 2) (MvPolynomial (Fin b) ℚ) :=
    Fin.append (fun i => C (X i)) fun j => X j
  let f₂ : Fin 2 → MvPolynomial (Fin 2) (MvPolynomial (Fin b) ℚ) := fun j => X j
  let J : Fin 2 → μ.Ring := fun j => X (ε (.inl j))
  let F₁ := gluedPoint f₁ (ε ∘ Sum.inl) (ε ∘ g₁)
  let F₂ := gluedPoint f₂ (ε ∘ Sum.inl) (ε ∘ Sum.inr ∘ Sum.inr : μ₂.InternalMark → _)
  have hend : ∀ z, (μ₁.endPoint (E.unjoinPlace z)).map F₁ = μ.endPoint z := by
    rintro (y | i)
    · rfl
    · show (μ₁.endPoint (Sum.inr (Fin.castAdd 2 i))).map F₁ = [C (X i)]
      rw [map_endPoint_inr]
      simp [f₁]
  have hout : (μ₁.endPoint outEnd).map F₁ = [J j₀] := by
    rw [map_endPoint_inr]; simp [f₁, J]
  have hin : (μ₁.endPoint inEnd.1).map F₁ = [J (1 - j₀)] := by
    rw [map_endPoint_inr]; simp [f₁, J]
  have hpts : ∀ x, μ.edgePoints x = (μ₁.edgePoints (ψ x)).map F₁ ++
      if E.edge (ψ x).1 = outEnd then (μ₁.edgePoints inEnd).map F₁ else [] := fun x => by
    rw [hedgeP, map_edgePoints, map_edgePoints, ← hend x.1, ← hend (D.edge x.1), hnext]
    simp only [P]
    split_ifs with h
    · rw [h, hout, hin]
      simp [List.map_map, Function.comp_def, J, g₁]
      rfl
    · simp [List.map_map, Function.comp_def, ψ]
      rfl
  have hcirc : ∀ f, μ.circlePoints (old f) = (μ₁.circlePoints f).map F₁ := fun f => by
    rw [hcircP, map_circlePoints, hQold]
    simp [List.map_map, Function.comp_def]
  have hne : ∀ y, (μ₁.edgePoints y).map F₁ ≠ [] := fun y => by
    simpa using μ₁.edgePoints_ne_nil y
  have hhead : ((μ₁.edgePoints inEnd).map F₁).head (hne _) = J (1 - j₀) := by
    have h : (μ₁.edgePoints inEnd).map F₁ = J (1 - j₀) ::
        ((μ₁.edgeNames inEnd).map (fun k => X (ε (g₁ k))) ++
          (μ₁.endPoint (E.edge inEnd.1)).map F₁) := by
      rw [map_edgePoints, hin]
      rfl
    simp only [h, List.head_cons]
  have hlast : ∀ y : DiagramEdge E, E.edge y.1 = outEnd →
      ((μ₁.edgePoints y).map F₁).getLast (hne _) = J j₀ := fun y h => by
    have h' : (μ₁.edgePoints y).map F₁ = ((μ₁.endPoint y.1).map F₁ ++
        (μ₁.edgeNames y).map (fun k => X (ε (g₁ k)))) ++ [J j₀] := by
      rw [map_edgePoints, h, hout]
      rfl
    simp only [h', List.getLast_append_singleton]
  have hstrand : (μ₂.arcs.map (Prod.map F₂ F₂)).Perm [(J (1 - j₀), J j₀)] := by
    have hsrc : isSource (oneStrand v) (Sum.inr j₀) = true := by
      show ![v, !v] j₀ = true
      cases hv : v <;> simp [j₀, hv]
    have hall : (Marking.edgeList (oneStrand v)).Perm [⟨Sum.inr j₀, hsrc⟩] := by
      refine (List.perm_ext_iff_of_nodup Marking.nodup_edgeList (List.nodup_singleton _)).2
        fun y => ?_
      simp only [Marking.mem_edgeList, List.mem_singleton, true_iff]
      obtain ⟨⟨c, -⟩ | j, hy⟩ := y
      · exact c.elim0
      · have h' : ![v, !v] j = true := hy
        refine Subtype.ext (congrArg Sum.inr ?_)
        cases hv : v <;> simp only [j₀, hv] at h' ⊢ <;> revert h' <;> fin_cases j <;> simp
    have hedge : (oneStrand v).edge (Sum.inr j₀) = Sum.inr (1 - j₀) := by
      show Sum.inr (![1, 0] j₀) = _
      exact congrArg Sum.inr ((by decide : ∀ i : Fin 2, ![1, 0] i = 1 - i) j₀)
    have harcs : μ₂.arcs = (Marking.edgeList (oneStrand v)).flatMap μ₂.edgeArcs :=
      List.append_nil _
    rw [harcs]
    refine ((hall.flatMap_right _).map _).trans (List.Perm.of_eq ?_)
    have hp : μ₂.edgePoints ⟨Sum.inr j₀, hsrc⟩ = [C (X j₀), C (X (1 - j₀))] := by
      rw [μ₂.edgePoints_eq_names]
      show μ₂.endPoint (Sum.inr j₀) ++ _ ++ μ₂.endPoint ((oneStrand v).edge (Sum.inr j₀)) = _
      rw [hedge]
      rfl
    simp [Marking.edgeArcs, hp, F₂, f₂, J, GluedMarking.gluedPoint_C, Gluing.subst]
  have hedgesE : (Marking.edgeList E).Perm (inEnd :: (Marking.edgeList D).map ψ) := by
    refine (List.perm_ext_iff_of_nodup Marking.nodup_edgeList (List.nodup_cons.2
      ⟨fun h => ?_, Marking.nodup_edgeList.map hψ⟩)).2 fun y => ?_
    · obtain ⟨x, -, hx⟩ := List.mem_map.1 h
      exact hψne x hx
    · simp only [Marking.mem_edgeList, List.mem_cons, List.mem_map, true_and, true_iff]
      by_cases hy : y = inEnd
      exacts [.inl hy, .inr (hψsurj y hy)]
  let arc : DiagramEdge E → List (μ.Ring × μ.Ring) := fun y =>
    (μ₁.edgeArcs y).map (Prod.map F₁ F₁)
  have harc : ∀ y, ((μ₁.edgePoints y).map F₁).tail.zip ((μ₁.edgePoints y).map F₁) = arc y :=
    fun y => Marking.zip_tail_map _ _
  let extra : DiagramEdge D → List (μ.Ring × μ.Ring) := fun x =>
    if E.edge (ψ x).1 = outEnd then (J (1 - j₀), J j₀) :: arc inEnd else []
  have harcsD : ∀ x, μ.edgeArcs x = arc (ψ x) ++ extra x := fun x => by
    simp only [Marking.edgeArcs, hpts, extra]
    split_ifs with h
    · rw [Marking.zip_tail_append _ _ (hne _) (hne _), harc, harc, hhead, hlast _ h]
    · simp [harc]
  let circ : Fin E.numFreeCircles → List (μ.Ring × μ.Ring) := fun f =>
    (μ₁.circleArcs f).map (Prod.map F₁ F₁)
  have hcircD : ∀ f, μ.circleArcs (old f) = circ f := fun f => by
    simp [Marking.circleArcs, hcirc, circ, ← List.map_rotate, List.zip_map]
  have hμ₁ : (μ₁.arcs.map (Prod.map F₁ F₁)).Perm
      ((arc inEnd ++ (Marking.edgeList D).flatMap (arc ∘ ψ)) ++
        (List.finRange E.numFreeCircles).flatMap fun f => circ f) := by
    rw [Marking.arcs, List.map_append, List.map_flatMap, List.map_flatMap]
    refine List.Perm.append ((hedgesE.flatMap_right arc).trans (List.Perm.of_eq ?_))
      (List.Perm.refl _)
    rw [List.flatMap_cons, List.flatMap_map]
    rfl
  have hperm : ((μ₁.arcs.map (Prod.map F₁ F₁)) ++ μ₂.arcs.map (Prod.map F₂ F₂)).Perm μ.arcs := by
    refine (hμ₁.append hstrand).trans (List.Perm.trans ?_ ((((List.flatMap_append_perm _ _ _).trans
      (List.Perm.of_eq (congrArg (List.flatMap · (Marking.edgeList D))
        (funext harcsD).symm))).append (List.Perm.refl _))))
    by_cases hl : E.edge outEnd = inEnd.1
    · have hno : (Marking.edgeList D).flatMap extra = [] :=
        List.flatMap_eq_nil_iff.2 fun x _ => if_neg fun h => hnoloop x h hl
      rw [if_pos hl] at hnum
      let new : Fin D.numFreeCircles := ⟨E.numFreeCircles, by omega⟩
      have hc : (List.finRange D.numFreeCircles).Perm
          ((List.finRange E.numFreeCircles).map old ++ [new]) := by
        refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (List.nodup_append.2
          ⟨(List.nodup_finRange _).map fun i j h => Fin.ext (Fin.mk.inj_iff.1 h :),
            List.nodup_singleton _, ?_⟩)).2 fun f => ?_
        · simp only [List.mem_map, List.mem_singleton]
          rintro _ ⟨i, -, rfl⟩ _ rfl h
          exact i.2.ne (congrArg Fin.val h)
        · simp only [List.mem_finRange, List.mem_append, List.mem_map, List.mem_singleton,
            true_and, true_iff]
          rcases hsplitQ f with ⟨g, rfl⟩ | ⟨-, hf, -⟩
          exacts [.inl ⟨g, rfl⟩, .inr (Fin.ext hf)]
      have hnewpts : μ.circlePoints new = (μ₁.edgePoints inEnd).map F₁ := by
        have hlast' : E.edge inEnd.1 = outEnd := by rw [← hl, E.edge_edge]
        rw [hcircP, map_edgePoints, hin, hlast', hout]
        simp [Q, new, List.map_map, Function.comp_def, J, g₁]
      have hnew : μ.circleArcs new = arc inEnd ++ [(J (1 - j₀), J j₀)] := by
        have hlast' : E.edge inEnd.1 = outEnd := by rw [← hl, E.edge_edge]
        rw [Marking.circleArcs, hnewpts, Marking.zip_rotate_eq _ (hne _), harc, hhead,
          hlast _ hlast']
      rw [hno, List.append_nil]
      refine List.Perm.trans ?_ ((hc.flatMap_right _).symm.append_left _)
      simp only [List.flatMap_append, List.flatMap_map, List.flatMap_singleton, hcircD, hnew]
      rw [List.perm_iff_count]
      intro q
      simp only [List.count_append, Function.comp_def]
      omega
    · rw [if_neg hl] at hnum
      obtain ⟨x₀, hx₀⟩ := hψsurj ⟨E.edge outEnd, by
        rw [isSource_edge]; simp [outEnd, isSource, hj₀]⟩ fun e => hl (congrArg Subtype.val e)
      have h₀ : E.edge (ψ x₀).1 = outEnd := by rw [hx₀]; exact E.edge_edge _
      have hextra : ((Marking.edgeList D).flatMap extra).Perm
          ((J (1 - j₀), J j₀) :: arc inEnd) := by
        have := flatMap_perm_cons Marking.nodup_edgeList (Marking.mem_edgeList x₀) extra
          fun x hx => if_neg fun h => hx (hunique x x₀ h h₀)
        rwa [show extra x₀ = _ from if_pos h₀] at this
      have hc : (List.finRange D.numFreeCircles).Perm
          ((List.finRange E.numFreeCircles).map old) := by
        refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _)
          ((List.nodup_finRange _).map fun i j h => Fin.ext (Fin.mk.inj_iff.1 h :))).2 fun f => ?_
        simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
        exact ⟨⟨f, by omega⟩, rfl⟩
      refine List.Perm.trans ?_ (((hextra.symm.append_left _).append (hc.flatMap_right _).symm))
      simp only [List.flatMap_map, hcircD]
      rw [List.perm_iff_count]
      intro q
      simp only [List.count_append, List.count_cons, List.count_nil, Function.comp_def]
      omega
  refine ⟨μ,
    { left := f₁
      right := f₂
      left_degree := fun i => by
        induction i using Fin.addCases with
        | left i => simpa [f₁] using hasTotalDegree_C_X i
        | right j => simpa [f₁] using hasTotalDegree_X j
      right_degree := fun j => hasTotalDegree_X j
      numCrossings_eq := rfl
      isPositive_eq := fun c => (congrArg (E.isPositive) (Fin.ext rfl)).trans
        (Fin.append_left (E.isPositive) (oneStrand v).isPositive c).symm
      mark := ε
      markless := ⟨fun ⟨f, hf⟩ => by
        rw [hlen] at hf
        rcases hsplitQ f with ⟨g, rfl⟩ | ⟨-, -, hq⟩
        · rw [hQold] at hf
          exact μ₁.circleNames_ne_nil h₁ g (by simpa using hf)
        · rw [hq] at hf
          simp at hf⟩
      markless_left := h₁
      markless_right := ⟨fun ⟨f, _⟩ => f.elim0⟩
      corner_left := fun c k => ?_
      corner_right := fun c => c.elim0
      arcs_perm := hperm }, rfl, rfl⟩
  show μ.slotVariable (c, (if E.isPositive c = true then ![2, 1, 0, 3] else ![3, 2, 1, 0]) k) =
    F₁ (μ₁.slotVariable (c, _))
  generalize ((if E.isPositive c = true then ![2, 1, 0, 3] else ![3, 2, 1, 0]) : Fin 4 → Fin 4) k =
    r
  by_cases h : isSource E (.inl (c, r)) = true
  · rw [Marking.slotVariable, Marking.slotVariable,
      dif_pos (show isSource D (.inl (c, r)) = true from h), dif_pos h]
    simp only [hpts]
    rw [List.head_append_of_ne_nil (hne _)]
    exact List.head_map _
  · let y : DiagramEdge E := ⟨E.edge (.inl (c, r)), by rw [isSource_edge]; simpa using h⟩
    rw [Marking.slotVariable, Marking.slotVariable,
      dif_neg (show ¬isSource D (.inl (c, r)) = true from h), dif_neg h]
    let x : DiagramEdge D := ⟨D.edge (.inl (c, r)),
      (isSource_edge D _).trans (show (!isSource E (.inl (c, r))) = true by simpa using h)⟩
    have hx : (if E.edge (ψ x).1 = outEnd then E.edge inEnd.1 else E.edge (ψ x).1) =
        Sum.inl (c, r) :=
      (hnext x).symm.trans (congrArg E.unjoinPlace (D.edge_edge (.inl (c, r))))
    simp only [hpts]
    split_ifs with h'
    · rw [if_pos h'] at hx
      have hy : inEnd = y := Subtype.ext (by show inEnd.1 = E.edge _; rw [← hx, E.edge_edge])
      rw [List.getLast_append_of_ne_nil _ (hne _), List.getLast_map]
      simp only [hy, y]
    · rw [if_neg h'] at hx
      have hy : ψ x = y := Subtype.ext (by show (ψ x).1 = E.edge _; rw [← hx, E.edge_edge])
      have key : ∀ z w : DiagramEdge E, z = w → ∀ hz, ((μ₁.edgePoints z).map F₁ ++ []).getLast hz =
          F₁ ((μ₁.edgePoints w).getLast (μ₁.edgePoints_ne_nil w)) := by
        rintro z _ rfl hz
        simp only [List.append_nil, List.getLast_map]
      exact key _ _ hy _

end Join

end Canon.LinkHomology.KhovanovRozansky
