import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Moves
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.InnerEdgeTangle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.TriangleData
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Degree

/-!
# The inside of a third move

The inside of a replacement made by a third move in either configuration is a triangle and the
slid triangle, each with one mark on each side. For each shape the complexes of the two are
isomorphic, and the move keeps the parity of the Seifert circles.

## Main results

* `IsShiftedComplex.triangleAt_slidTriangle`;
* `exists_innerTangle_three`, `exists_innerTangle_mirrorThree`;
* `resolutionParity_three`, `resolutionParity_mirrorThree`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial Sum VirtualTangleDiagram

/-- The two sides of a second move have complexes that differ by the shift of their crossings. -/
theorem IsShiftedComplex.of_isReidemeisterTwo {n b : ℕ} (hn : 0 < n)
    {E E' : VirtualTangleDiagram b} (h : E.IsReidemeisterTwo E') : IsShiftedComplex n E E' := by
  obtain ⟨O, p, q, s, t, hs, h₁, h₂, hE, hE'⟩ := h.exists_splice
  refine (IsShiftedComplex.of_isIso n hE).trans
    ((isShiftedComplex_splice n O h₁ h₂ ?_).trans (IsShiftedComplex.of_isIso n hE').symm)
  exact (em _).elim (IsShiftedComplex.bigonAt_of_parallel n hs)
    (IsShiftedComplex.bigonAt_of_antiparallel hn hs)

/-- A triangle of any shape and the slid one have complexes that differ by the shift of their
crossings. -/
theorem IsShiftedComplex.triangleAt_slidTriangle {n : ℕ} (hn : 0 < n) (p q w : Bool)
    (s t u : Fin 4) (h : IsTriangleShape p q w s t u) :
    IsShiftedComplex n (triangleAt p q w s t u h) (slidTriangle p q w s t u h) :=
  relatesSlide_all (IsShiftedComplex n)
    (fun _ => ⟨fun E => .of_isIso n (isIso_refl E), IsShiftedComplex.symm, IsShiftedComplex.trans⟩)
    (fun h => .of_isIso n h) (fun O => isShiftedComplex_splice n O)
    (fun h => .of_isReidemeisterTwo hn h) (isShiftedComplex_triangle n) p q w s t u h

variable {D D' : LinkDiagram} {a d c : Fin D.numCrossings} {s t u : Fin 4}

/-- The signs and corners of a triangle of a diagram are a shape. -/
lemma isTriangleShape_of_isTriangle (h : D.IsTriangle a d c s t u) :
    IsTriangleShape (D.isPositive a) (D.isPositive d) (D.isPositive c) s t u := by
  obtain ⟨-, -, -, h₁, h₂, h₃, hs, ht⟩ := h
  have e₁ := D.isOutgoing_edge (a, s)
  have e₂ := D.isOutgoing_edge (d, t + 1)
  have e₃ := D.isOutgoing_edge (c, u + 1)
  rw [h₁] at e₁
  rw [h₂] at e₂
  rw [h₃] at e₃
  exact ⟨hs, ht, e₁, e₂, e₃⟩

/-- Relabelling the slots of a code carries its edges. -/
lemma edge_relabelSlots {m : ℕ} (K : VirtualTangleDiagram m)
    (σ : Equiv.Perm (Fin K.numCrossings × Fin 4)) (hσ : ∀ x, K.leaves (inl (σ x)) =
        K.leaves (inl x))
    (x : Fin K.numCrossings × Fin 4) :
    (K.relabelSlots σ hσ).edge (inl (σ x)) = Sum.map σ id (K.edge (inl x)) := by
  show (σ.sumCongr (Equiv.refl _)) (K.edge ((σ.sumCongr (Equiv.refl _)).symm
    ((σ.sumCongr (Equiv.refl _)) (inl x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The inside of a replacement that is prescribed by the slide of a triangle. -/
theorem exists_innerTangle_of_isTriangle (htri : D.IsTriangle a d c s t u)
    (hs : IsTriangleShape (D.isPositive a) (D.isPositive d) (D.isPositive c) s t u)
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hsign : ∀ x, D'.isPositive (e x) = D.isPositive x)
    (hedge : ∀ x, Prod.map e id (D.triangleSlide a d c s t u (D.edge x)) =
      D'.edge (Prod.map e id (D.triangleSlide a d c s t u x)))
    (L : DiagramMatching D D') {old : Fin D.numCrossings → Fin D'.numCrossings}
    {point : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop}
    {sides : List (Fin D.numCrossings × Fin 4)}
    (hold : ∀ c', (∃ x, x ∉ ({a, d, c} : Finset _) ∧ old x = c') ↔
      ∀ x ∈ ({a, d, c} : Finset _), e x ≠ c')
    (hsides : ∀ y, IsSideEnd sides y ↔ IsSideEnd [(a, s), (d, t + 1), (c, u + 1)] y)
    (hL : L.IsPrescribed {a, d, c} old point (sides.map inl)
      ((sides.map fun x => Prod.map e id (D.triangleSlide a d c s t u x)).map inl) 0 0)
    (hfollow : ∀ x m m' l, m' ∈ L.marks m → L.marking.slotVariable x = X m →
      L.marking'.slotVariable (Prod.map e id (D.triangleSlide a d c s t u x)) = X l → m' = l) :
    Nonempty (InnerTangle L (Marking.onInnerEdges (triangleAt _ _ _ s t u hs))
      (Marking.onInnerEdges (slidTriangle _ _ _ s t u hs))) := by
  obtain ⟨had, hdc, hca, h₁, h₂, h₃, -, -⟩ := htri
  let ψ : Fin 3 ↪ Fin D.numCrossings := ⟨![a, d, c], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [had, had.symm, hdc, hdc.symm, hca, hca.symm]⟩
  let Ψ : Fin 3 × Fin 4 → Fin D.numCrossings × Fin 4 := fun x => (ψ x.1, x.2)
  let τ : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4 :=
    fun x => Prod.map e id (D.triangleSlide a d c s t u x)
  let σ := slideSlots (N := 3) 0 1 2 s t u
  have hτ : ∀ x, τ (Ψ x) = (e (ψ (σ x).1), (σ x).2) := fun x => by
    have h : D.triangleSlide a d c s t u (Ψ x) = Ψ (σ x) :=
      D.toUnorientedDiagram.triangleSlide_slideSlots ψ.injective 0 1 2 s t u x
    show Prod.map e id (D.triangleSlide a d c s t u (Ψ x)) = Prod.map e id (Ψ (σ x))
    rw [h]
  let T := triangleAt (D.isPositive a) (D.isPositive d) (D.isPositive c) s t u hs
  let T' := slidTriangle (D.isPositive a) (D.isPositive d) (D.isPositive c) s t u hs
  let six : List (Fin 3 × Fin 4) := [(0, s), (1, t + 1), (2, u + 1)]
  have hT : ∀ (x : Fin 3 × Fin 4) (z : (Fin 3 × Fin 4) ⊕ Fin 6),
      (triangleAt _ _ _ s t u hs).edge (inl x) = z ↔ triangleSlots s t u x = z :=
    fun x z => Iff.rfl
  have hlook : ∀ (s t u : Fin 4) (x y : Fin 3 × Fin 4), triangleSlots s t u x = inl y →
      (x, y) ∈ [(((0 : Fin 3), s), ((1 : Fin 3), t)), ((0, s + 3), (2, u + 1)),
        ((1, t), (0, s)), ((1, t + 1), (2, u)), ((2, u), (1, t + 1)),
        ((2, u + 1), (0, s + 3))] := by decide +kernel
  have hedgeT : ∀ x y, (triangleAt _ _ _ s t u hs).edge (inl x) = inl y →
      D.edge (Ψ x) = Ψ y := by
    intro x y hxy
    have hm := hlook s t u x y hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h₁
    · exact (congrArg D.edge h₃.symm).trans (D.edge_edge _)
    · exact (congrArg D.edge h₁.symm).trans (D.edge_edge _)
    · exact h₂
    · exact (congrArg D.edge h₂.symm).trans (D.edge_edge _)
    · exact h₃
  have hsix : ∀ x ∈ six, ∃ y, (triangleAt _ _ _ s t u hs).edge (inl x) = inl y := by
    intro x hx
    have key : ∀ (s t u : Fin 4), ∀ x ∈ [((0 : Fin 3), s), (1, t + 1), (2, u + 1)],
        ∃ y, triangleSlots s t u x = inl y := by decide +kernel
    exact key s t u x hx
  have hmap : [(a, s), (d, t + 1), (c, u + 1)] = six.map Ψ := rfl
  have hinner : ∀ w, IsSideEnd sides w →
      ∃ x, ((triangleAt _ _ _ s t u hs).edge (inl x)).isLeft ∧ Ψ x = w := by
    intro w hw
    have hw' := (hsides w).1 hw
    rw [hmap] at hw'
    rcases hw' with h | h <;> obtain ⟨x, hx, e'⟩ := List.mem_map.1 h <;>
      obtain ⟨y, hy⟩ := hsix x hx
    · exact ⟨x, by rw [hy]; rfl, e'⟩
    · refine ⟨y, ?_, ?_⟩
      · exact (congrArg Sum.isLeft ((congrArg T.edge hy.symm).trans (T.edge_edge _))).trans rfl
      · exact (hedgeT x y hy).symm.trans ((congrArg D.edge e').trans (D.edge_edge w))
  have hin : ∀ x, ((triangleAt _ _ _ s t u hs).edge (inl x)).isLeft → IsSideEnd sides (Ψ x) := by
    intro x hx
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 hx
    rw [hsides, hmap]
    have key : ∀ (s t u : Fin 4) (x y : Fin 3 × Fin 4), triangleSlots s t u x = inl y →
        x ∈ [((0 : Fin 3), s), (1, t + 1), (2, u + 1)] ∨
          y ∈ [((0 : Fin 3), s), (1, t + 1), (2, u + 1)] := by decide +kernel
    rcases key s t u x y hy with h | h
    exacts [.inl (List.mem_map_of_mem h), .inr ((hedgeT x y hy).symm ▸ List.mem_map_of_mem h)]
  have hslid : ∀ x, (slidTriangle _ _ _ s t u hs).edge (inl (σ x)) =
      Sum.map σ id ((triangleAt _ _ _ s t u hs).edge (inl x)) :=
    fun x => edge_relabelSlots T σ (leaves_slideSlots _ _ _ s t u hs) x
  have hrange : ∀ x, x ∈ ({a, d, c} : Finset _) ↔ x ∈ Set.range ψ := fun x => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
  refine exists_innerTangle_of_sides L (hfree := rfl) (hends := ?_) (hfree' := rfl)
    (hends' := ?_) (ψ := ψ) (ψ' := ψ.trans e.toEmbedding) (hpos := ?_) (hpos' := ?_)
    (hedge := hedgeT) (hedge' := ?_) (hL := hL) (hS := hrange) (hS' := fun c' => ?_)
    (hmem := fun z hz => hinner z (.inl hz)) (hside := hin) (hmem' := ?_) (hside' := ?_)
    (hfollow := ?_)
  · intro j; rfl
  · intro j; rfl
  · intro i
    change Fin 3 at i
    fin_cases i <;> rfl
  · intro i
    change Fin 3 at i
    refine (hsign _).trans ?_
    fin_cases i <;> rfl
  · intro x' y' h
    obtain ⟨x, rfl⟩ := σ.surjective x'
    obtain ⟨y, rfl⟩ := σ.surjective y'
    have hxy : (triangleAt _ _ _ s t u hs).edge (inl x) = inl y :=
      Sum.map_injective.2 ⟨σ.injective, Function.injective_id⟩ ((hslid x).symm.trans h)
    show D'.edge (e (ψ (σ x).1), (σ x).2) = (e (ψ (σ y).1), (σ y).2)
    rw [← hτ, ← hτ]
    exact (hedge (Ψ x)).symm.trans (congrArg τ (hedgeT x y hxy))
  · rw [hold, Set.mem_range]
    exact ⟨fun h ⟨i, hi⟩ => h _ ((hrange _).2 ⟨i, rfl⟩) hi, fun h x hx he => by
      obtain ⟨i, rfl⟩ := (hrange x).1 hx
      exact h ⟨i, he⟩⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    obtain ⟨x, hx, rfl⟩ := hinner w (.inl hw)
    exact ⟨σ x, (congrArg Sum.isLeft (hslid x)).trans ((Sum.isLeft_map _ _ _).trans hx),
      (hτ x).symm⟩
  · intro x' hx'
    obtain ⟨x, rfl⟩ := σ.surjective x'
    replace hx' := (Sum.isLeft_map _ _ _).symm.trans ((congrArg Sum.isLeft
        (hslid x)).symm.trans hx')
    show (e (ψ (σ x).1), (σ x).2) ∈ _ ∨ D'.edge (e (ψ (σ x).1), (σ x).2) ∈ _
    rw [← hτ]
    rcases hin x hx' with h | h
    · exact .inl (List.mem_map_of_mem h)
    · refine .inr ?_
      rw [← hedge (Ψ x)]
      exact List.mem_map_of_mem h
  · intro j x x' hx hx' m m' l hm hv hl
    have hxx : x' = σ x := by
      have h : T'.edge (inl (σ x)) = inr j := (hslid x).trans
        (congrArg (Sum.map σ id) ((congrArg T.edge hx.symm).trans (T.edge_edge _)))
      exact Sum.inl_injective (hx'.symm.trans ((congrArg T'.edge h.symm).trans (T'.edge_edge _)))
    subst hxx
    refine hfollow (Ψ x) m m' l hm hv ?_
    exact (congrArg L.marking'.slotVariable (hτ x)).trans hl

/-- The crossings renamed by a third move. -/
lemma exists_not_mem_samePlace (M : ReidemeisterThreeData D D') (c' : Fin D'.numCrossings) :
    (∃ x, x ∉ ({M.crossingA, M.crossingB, M.crossingC} : Finset _) ∧ M.samePlace x = c') ↔
      ∀ x ∈ ({M.crossingA, M.crossingB, M.crossingC} : Finset _),
        (Equiv.swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq) x ≠ c' := by
  obtain ⟨x, rfl⟩ := (finCongr M.numCrossings_eq).surjective c'
  simp only [ReidemeisterThreeData.samePlace, Equiv.trans_apply, ne_eq,
    finCongr_apply, Fin.cast_inj]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨y, ⟨ha, hb, hc⟩, rfl⟩ z hz h
    rcases hz with rfl | rfl | rfl
    · exact hb (by simpa using h.symm)
    · exact ha (by simpa using h.symm)
    · by_cases hca : M.crossingC = M.crossingA
      · exact hb (by simpa [hca] using h.symm)
      · by_cases hcb : M.crossingC = M.crossingB
        · exact ha (by simpa [hcb] using h.symm)
        · exact hc (by rw [← h, Equiv.swap_apply_of_ne_of_ne hca hcb])
  · intro h
    refine ⟨x, ⟨fun ha => ?_, fun hb => ?_, fun hc => ?_⟩, rfl⟩
    · exact h _ (.inr (.inl rfl)) (by simp [ha])
    · exact h _ (.inl rfl) (by simp [hb])
    · by_cases hca : M.crossingC = M.crossingA
      · exact h _ (.inr (.inl rfl)) (by simp [hc, hca])
      · by_cases hcb : M.crossingC = M.crossingB
        · exact h _ (.inl rfl) (by simp [hc, hcb])
        · exact h _ (.inr (.inr rfl)) (by rw [Equiv.swap_apply_of_ne_of_ne hca hcb, hc])

/-- The inside of a third move in the first configuration is a triangle and the slid one. -/
theorem exists_innerTangle_three (M : ReidemeisterThreeData D D') (L : DiagramMatching D D')
    (hL : L.IsMove (.three M)) :
    ∃ (p q w : Bool) (s t u : Fin 4) (hs : IsTriangleShape p q w s t u),
      Nonempty (InnerTangle L (Marking.onInnerEdges (triangleAt p q w s t u hs))
        (Marking.onInnerEdges (slidTriangle p q w s t u hs))) := by
  obtain ⟨a, d, c, s, t, u, htri, hset, hsides, hslide⟩ := exists_triangle_three M
  obtain ⟨hP, hfollow⟩ := hL
  have hnew : (ReidemeisterMove.three M).newSides =
      (ReidemeisterMove.three M).oldSides.map fun x =>
        Prod.map ((Equiv.swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq)) id
          (D.triangleSlide a d c s t u x) :=
    List.map_congr_left fun x _ => hslide x
  rw [← hset, hnew] at hP
  refine ⟨_, _, _, s, t, u, isTriangleShape_of_isTriangle htri,
    exists_innerTangle_of_isTriangle htri _ _ M.isPositive_eq (fun x => ?_) L
      (fun c' => hset ▸ exists_not_mem_samePlace M c') hsides hP (fun x => ?_)⟩
  · rw [← hslide, ← hslide]
    exact M.edge_eq x
  · exact fun m m' l hm hv hl => hfollow x m m' l hm hv
      ((congrArg L.marking'.slotVariable (hslide x)).trans hl)

/-- The slid diagram of a second configuration read in the diagram itself. -/
lemma edge_slide_mirror (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hslide : ∀ x, D'.rotateSlots (fun c => if D'.isPositive c then 3 else 1)
        (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u x) =
      Prod.map ((Equiv.swap (M.crossingA : Fin D.numCrossings) M.crossingB).trans
          (finCongr M.numCrossings_eq)) id
        (D.triangleSlide a d c s t u
          (D.rotateSlots (fun c => if D.isPositive c then 3 else 1) x)))
    (x : Fin D.numCrossings × Fin 4) :
    Prod.map ((Equiv.swap (M.crossingA : Fin D.numCrossings) M.crossingB).trans
        (finCongr M.numCrossings_eq)) id (D.triangleSlide a d c s t u (D.edge x)) =
      D'.edge (Prod.map ((Equiv.swap (M.crossingA : Fin D.numCrossings) M.crossingB).trans
        (finCongr M.numCrossings_eq)) id (D.triangleSlide a d c s t u x)) := by
  obtain ⟨y, rfl⟩ := (D.rotateSlots fun c => if D.isPositive c then 3 else 1).surjective x
  refine Eq.trans ?_ (congrArg D'.edge (hslide y))
  let ρ' : Fin D'.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4 :=
    D'.rotateSlots fun c => if D'.isPositive c then 3 else 1
  refine Eq.trans ?_ ((congrArg ρ' (M.edge_eq y)).trans (ρ'.apply_symm_apply _))
  refine Eq.trans ?_ (hslide _).symm
  exact congrArg (fun z => Prod.map _ id (D.triangleSlide a d c s t u z))
    (Equiv.apply_symm_apply _ _).symm

/-- The inside of a third move in the second configuration is a triangle and the slid one. -/
theorem exists_innerTangle_mirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror)
    (L : DiagramMatching D D') (hL : L.IsMove (.mirrorThree M)) :
    ∃ (p q w : Bool) (s t u : Fin 4) (hs : IsTriangleShape p q w s t u),
      Nonempty (InnerTangle L (Marking.onInnerEdges (triangleAt p q w s t u hs))
        (Marking.onInnerEdges (slidTriangle p q w s t u hs))) := by
  obtain ⟨a, d, c, s, t, u, htri, hset, hsides, hslide⟩ := exists_triangle_mirrorThree M
  obtain ⟨hP, hfollow⟩ := hL
  let e : Fin D.numCrossings ≃ Fin D'.numCrossings :=
    (Equiv.swap (M.crossingA : Fin D.numCrossings) M.crossingB).trans (finCongr M.numCrossings_eq)
  let ρ : Fin D.numCrossings × Fin 4 ≃ Fin D.numCrossings × Fin 4 :=
    D.rotateSlots fun c => if D.isPositive c then 3 else 1
  have hnew : (ReidemeisterMove.mirrorThree M).newSides =
      (ReidemeisterMove.mirrorThree M).oldSides.map fun x =>
        Prod.map e id (D.triangleSlide a d c s t u x) := by
    simp only [ReidemeisterMove.newSides, ReidemeisterMove.oldSides, List.map_cons, List.map_nil]
    exact congrArg₂ _ (hslide _) (congrArg₂ _ (hslide _) (congrArg₂ _ (hslide _) rfl))
  rw [hnew] at hP
  replace hP := (congrArg (fun S : Finset (Fin D.numCrossings) => L.IsPrescribed S M.samePlace
    (fun i z => z = inr (Fin.cast M.numFreeCircles_eq i))
    ((ReidemeisterMove.mirrorThree M).oldSides.map inl)
    (((ReidemeisterMove.mirrorThree M).oldSides.map fun x =>
      Prod.map e id (D.triangleSlide a d c s t u x)).map inl) 0 0) hset).mpr hP
  refine ⟨_, _, _, s, t, u, isTriangleShape_of_isTriangle htri,
    exists_innerTangle_of_isTriangle htri _ e (fun x => Bool.not_inj (M.isPositive_eq x))
      (fun x => edge_slide_mirror M hslide x) L
      (fun c' => hset ▸ exists_not_mem_samePlace (D := D.mirror) (D' := D'.mirror) M c') hsides hP
      (fun x => ?_)⟩
  · intro m m' l hm hv hl
    obtain ⟨y, rfl⟩ := ρ.surjective x
    exact hfollow y m m' l hm hv (by rw [hslide y]; exact hl)

/-- A third move keeps the parity of the Seifert circles. -/
theorem resolutionParity_of_isReidemeisterThree (h : D.IsReidemeisterThree D') :
    resolutionParity D' = resolutionParity D := by
  obtain ⟨hfree, a, d, c, s, t, u, e, htri, -, hedge⟩ := h
  have h₁ : D'.numComponents = D.numComponents :=
    UnorientedDiagram.IsReidemeisterThree.numComponents_eq ⟨hfree, a, d, c, s, t, u, e, htri, hedge⟩
  have h₂ : D'.numCrossings = D.numCrossings := by simpa using (Fintype.card_congr e).symm
  have h₃ := D.even_numSeifertCircles_add
  have h₄ := D'.even_numSeifertCircles_add
  rw [h₁, h₂] at h₄
  unfold resolutionParity
  rw [Nat.even_iff] at h₃ h₄
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by omega)

/-- A third move in the first configuration is a third move of diagrams. -/
theorem resolutionParity_three (M : ReidemeisterThreeData D D') :
    resolutionParity D' = resolutionParity D := by
  obtain ⟨a, d, c, s, t, u, htri, -, -, hslide⟩ := exists_triangle_three M
  exact resolutionParity_of_isReidemeisterThree ⟨M.numFreeCircles_eq.symm, a, d, c, s, t, u, _,
    htri, M.isPositive_eq, fun x => by rw [← hslide, ← hslide]; exact M.edge_eq x⟩

/-- A third move in the second configuration keeps the parity of the Seifert circles. -/
theorem resolutionParity_mirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror) :
    resolutionParity D' = resolutionParity D := by
  obtain ⟨a, d, c, s, t, u, htri, -, -, hslide⟩ := exists_triangle_mirrorThree M
  exact resolutionParity_of_isReidemeisterThree ⟨M.numFreeCircles_eq.symm, a, d, c, s, t, u,
    (Equiv.swap (M.crossingA : Fin D.numCrossings) M.crossingB).trans (finCongr M.numCrossings_eq),
    htri, fun x => Bool.not_inj (M.isPositive_eq x), edge_slide_mirror M hslide⟩

end Canon.LinkHomology.KhovanovRozansky

end
