import Canon.BarNatan.OrientedTangle
import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.LabelledDiagram

/-!
# Reidemeister moves of oriented tangle diagrams on codes

An official Reidemeister move `BarNatan.OrientedTangleDiagram.RMove` exchanges two pictures in a
small disc that is a hole of an oriented planar arc diagram. On the codes of the diagrams it is one
of the moves `Canon.VirtualTangleDiagram.ReidemeisterStep` of the proofs.

## Main results

* `Published3.Links.OrientedTangle.isReidemeisterOne_kink`, `isReidemeisterTwo_bigon`,
  `isReidemeisterThree_triangle`: the moves of the small pictures.
* `Published3.Links.OrientedTangle.reidemeisterStep_orientedFill`: moves in the holes of diagrams.
* `Published3.Links.OrientedTangle.reidemeisterStep_of_rMove`: official moves are moves of codes.
-/

namespace Published3.Links.OrientedTangle

open BarNatan BarNatan.ArcDiagram Canon Function
open OrientedTangleDiagram (RMove kink strand bigon parallel triangle triangle')

section Walks

variable {α : Type*} [Fintype α] [DecidableEq α] {f g : α → α}

omit [Fintype α] [DecidableEq α] in
/-- A place met on a walk lies in the class of the start. -/
theorem generatedSetoid_of_walk {x y : α} {n : ℕ}
    (h : (g ∘ f)^[n] x = y ∨ f ((g ∘ f)^[n] x) = y) : generatedSetoid f g x y := by
  have key : ∀ n, generatedSetoid f g x ((g ∘ f)^[n] x) := fun n => by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      rw [iterate_succ_apply']
      exact .trans _ _ _ ih (.trans _ _ _ (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl)))
  rcases h with rfl | rfl
  exacts [key n, .trans _ _ _ (key n) (.rel _ _ (.inl rfl))]

/-- The classes are counted by a labelling that is constant on them, when all places with one label
are met on a walk. -/
theorem numClassesUnder_eq (hf : Injective f) (hg : Injective g) {m N : ℕ} (l : α → Fin m)
    (root : Fin m → α) (h₁ : ∀ x, l (f x) = l x ∧ l (g x) = l x) (h₂ : ∀ i, l (root i) = i)
    (h₃ : ∀ x, ∃ n < N, (g ∘ f)^[n] (root (l x)) = x ∨ f ((g ∘ f)^[n] (root (l x))) = x) :
    numClassesUnder f g = m := by
  rw [numClassesUnder_eq_card_quotient hf hg]
  have hl : ∀ x y, generatedSetoid f g x y → l x = l y := fun x y h => by
    induction h with
    | rel x y h => rcases h with rfl | rfl; exacts [(h₁ x).1.symm, (h₁ x).2.symm]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hroot : ∀ x, generatedSetoid f g (root (l x)) x := fun x => by
    obtain ⟨n, -, h⟩ := h₃ x
    exact generatedSetoid_of_walk h
  have e : Quotient (generatedSetoid f g) ≃ Fin m :=
    { toFun := Quotient.lift l hl
      invFun := fun i => Quotient.mk _ (root i)
      left_inv := fun q => Quotient.inductionOn q fun x => Quotient.sound (hroot x)
      right_inv := h₂ }
  rw [Nat.card_congr e, Nat.card_fin]

end Walks

section Moves

/-- Passing straight through the crossings is injective. -/
theorem opposite_injective {b : ℕ} (D : UnorientedVirtualTangleDiagram b) :
    Injective D.opposite :=
  Involutive.injective (by
    rintro (⟨c, p⟩ | i) <;> simp [UnorientedVirtualTangleDiagram.opposite, add_assoc])

/-- So is passing straight through some of the crossings. -/
theorem passThrough_injective {b : ℕ} (D : UnorientedVirtualTangleDiagram b)
    (S : Finset (Fin D.numCrossings)) : Injective (D.passThrough S) :=
  Involutive.injective (by
    rintro (⟨c, p⟩ | i)
    · by_cases h : c ∈ S <;> simp [UnorientedVirtualTangleDiagram.passThrough,
        UnorientedVirtualTangleDiagram.opposite, h, add_assoc]
    · rfl)

/-- Untwisting a curl is a first move of codes. -/
theorem isReidemeisterOne_kink (b a : Bool) :
    (orientedCode (kink b a)).IsReidemeisterOne (orientedCode (strand a)) := by
  have hk : ∃ p, (orientedCode (kink b a)).IsKink (0 : Fin 1) p := by
    unfold UnorientedVirtualTangleDiagram.IsKink
    revert a b
    decide
  obtain ⟨p, hp⟩ := hk
  refine ⟨rfl, (0 : Fin 1), p, (Fin.elim0 : Fin 0 → Fin 1), hp, ⟨fun x => x.elim0, fun c => ?_,
    fun x => ?_, ?_⟩, fun x => Fin.elim0 x⟩
  · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact iff_of_false (fun ⟨x, _⟩ => x.elim0) fun h => h (Finset.mem_singleton_self _)
  · rw [mem_closureUnder_iff (Equiv.injective _) (passThrough_injective _ _)]
    refine generatedSetoid_of_walk (n := 2) ?_
    clear hp
    revert a b x
    decide +kernel
  · clear hp
    revert a b
    decide +kernel

/-- The strand on which a place of a bigon lies. -/
def bigonStrand (a c : Bool) :
    (Fin (orientedCode (bigon a c)).numCrossings × Fin 4) ⊕ Fin 4 → Fin 2 :=
  Sum.elim (fun y => ![1, 0, 1, 0] y.2) ![0, 1, 1, 0]

/-- Separating two strands is a second move of codes. -/
theorem isReidemeisterTwo_bigon (a c : Bool) :
    (orientedCode (bigon a c)).IsReidemeisterTwo (orientedCode (parallel a c)) := by
  refine ⟨rfl, (0 : Fin 2), (1 : Fin 2), 3 - entryDart (bigon a c) (0 : Fin 2),
    0 - entryDart (bigon a c) (1 : Fin 2), (Fin.elim0 : Fin 0 → Fin 2),
    ⟨zero_ne_one (α := Fin 2), ?_⟩, ⟨fun x => x.elim0, fun d => ?_, fun x => ?_, ?_⟩,
    fun x => Fin.elim0 x⟩
  · revert a c
    decide +kernel
  · refine iff_of_false (fun ⟨x, _⟩ => x.elim0) fun h => h ?_
    clear h
    revert d
    show ∀ d : Fin 2, d ∈ ({0, 1} : Finset (Fin 2))
    decide
  · rw [mem_closureUnder_iff (Equiv.injective _) (passThrough_injective _ _)]
    refine generatedSetoid_of_walk (n := 2) ?_
    revert a c x
    decide +kernel
  · have h₁ : (orientedCode (parallel a c)).numComponents = 2 := by
      revert a c
      decide +kernel
    have h₂ : (orientedCode (bigon a c)).numComponents = 2 := by
      refine congrArg (· + 0) (numClassesUnder_eq (Equiv.injective _) (opposite_injective _)
        (N := 4) (bigonStrand a c) (fun i => Sum.inr (![0, 1] i)) (fun x => ?_) (fun i => ?_)
        fun x => ?_)
      · clear h₁
        revert a c x
        decide +kernel
      · clear h₁
        revert a c i
        decide +kernel
      · clear h₁
        revert a c x
        decide +kernel
    exact h₁.trans h₂.symm

theorem isInward_orientedCode {s : List Bool} (T : OrientedTangleDiagram s) :
    (orientedCode T).isInward = s.get :=
  rfl

/-- A triangle has no circles without crossings. -/
theorem numFreeCircles_triangle (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    (orientedCode (triangle h a b c)).numFreeCircles = 0 :=
  rfl

theorem numFreeCircles_triangle' (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    (orientedCode (triangle' h a b c)).numFreeCircles = 0 :=
  rfl

/-- Moving a strand across the crossing of two others is a third move of codes. -/
theorem isReidemeisterThree_triangle (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    (orientedCode (triangle h a b c)).IsReidemeisterThree (orientedCode (triangle' h a b c)) := by
  have hi : h.symm 2 = 0 ∨ h.symm 2 = 1 ∨ h.symm 2 = 2 := by
    generalize h.symm 2 = i
    revert i
    decide
  refine ⟨(numFreeCircles_triangle' h a b c).trans (numFreeCircles_triangle h a b c).symm,
    (isInward_orientedCode _).trans (isInward_orientedCode _).symm, ?_⟩
  rcases hi with hi | hi | hi
  · refine ⟨(1 : Fin 3), (0 : Fin 3), (2 : Fin 3), 2 - entryDart (triangle h a b c) (1 : Fin 3),
      0 - entryDart (triangle h a b c) (0 : Fin 3), 2 - entryDart (triangle h a b c) (2 : Fin 3),
      Equiv.refl (Fin 3), ⟨(by decide : (1 : Fin 3) ≠ 0), (by decide : (0 : Fin 3) ≠ 2),
        (by decide : (2 : Fin 3) ≠ 1), ?_⟩, ?_, ?_⟩ <;>
    · revert h a b c
      decide +kernel
  · refine ⟨(0 : Fin 3), (2 : Fin 3), (1 : Fin 3), 1 - entryDart (triangle h a b c) (0 : Fin 3),
      2 - entryDart (triangle h a b c) (2 : Fin 3), 1 - entryDart (triangle h a b c) (1 : Fin 3),
      Equiv.refl (Fin 3), ⟨(by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1),
        (by decide : (1 : Fin 3) ≠ 0), ?_⟩, ?_, ?_⟩ <;>
    · revert h a b c
      decide +kernel
  · refine ⟨(2 : Fin 3), (1 : Fin 3), (0 : Fin 3), 3 - entryDart (triangle h a b c) (2 : Fin 3),
      1 - entryDart (triangle h a b c) (1 : Fin 3), 0 - entryDart (triangle h a b c) (0 : Fin 3),
      Equiv.refl (Fin 3), ⟨(by decide : (2 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 0),
        (by decide : (0 : Fin 3) ≠ 2), ?_⟩, ?_, ?_⟩ <;>
    · revert h a b c
      decide +kernel

/-- The inverse of a move is a move. -/
theorem reidemeisterStep_symm {b : ℕ} {D D' : VirtualTangleDiagram b} (h : D.ReidemeisterStep D') :
    D'.ReidemeisterStep D := by
  obtain ⟨E, E', h₁, h₂, p, p', h⟩ := h
  exact ⟨E', E, h₂, h₁, p', p, by tauto⟩

/-- Isomorphic codes admit the same moves. -/
theorem reidemeisterStep_trans_isIso {b : ℕ} {D D' D'' : VirtualTangleDiagram b}
    (h : D.ReidemeisterStep D') (h' : D'.IsIso D'') : D.ReidemeisterStep D'' := by
  obtain ⟨E, E', h₁, h₂, h⟩ := h
  exact ⟨E, E', h₁, h'.symm.trans h₂, h⟩

variable {d l : ℕ} {k : Fin d → ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
  {T T' : ∀ i, VirtualTangleDiagram (k i)}

/-- A move of the diagram in one hole is a move of the whole diagram. -/
theorem reidemeisterStep_orientedFill (D : Canon.ArcCode k l) (hD : D.IsDirected s t)
    (h : ∀ i, (T i).isInward = s i) (h' : ∀ i, (T' i).isInward = s i) {i₀ : Fin d}
    (heq : ∀ j, j ≠ i₀ → T j = T' j) (hp : ∀ j, j ≠ i₀ → (T j).IsPlanar)
    (hm : (T i₀).ReidemeisterStep (T' i₀)) :
    (D.orientedFill hD T h).ReidemeisterStep (D.orientedFill hD T' h') := by
  obtain ⟨E, E', h₁, h₂, p, p', hm⟩ := hm
  have hfam : ∀ E : VirtualTangleDiagram (k i₀), E.isInward = s i₀ →
      ∀ j, (update T i₀ E j).isInward = s j := fun E hE j => by
    by_cases hj : j = i₀
    · subst hj; simpa using hE
    · simpa [hj] using h j
  have hplanar : ∀ E : VirtualTangleDiagram (k i₀), E.IsPlanar →
      ∀ j, (update T i₀ E j).IsPlanar := fun E hE j => by
    by_cases hj : j = i₀
    · subst hj; simpa using hE
    · simpa [hj] using hp j hj
  have hE : E.isInward = s i₀ := h₁.2.1.symm.trans (h i₀)
  have hE' : E'.isInward = s i₀ := h₂.2.1.symm.trans (h' i₀)
  have hother : ∀ (E E' : VirtualTangleDiagram (k i₀)) j, j ≠ i₀ →
      update T i₀ E j = update T i₀ E' j := fun E E' j hj => by simp [hj]
  refine ⟨D.orientedFill hD (update T i₀ E) (hfam E hE),
    D.orientedFill hD (update T i₀ E') (hfam E' hE'),
    D.orientedFill_isIso hD _ _ fun j => ?_, D.orientedFill_isIso hD _ _ fun j => ?_,
    D.isPlanar_orientedFill hD _ _ (hplanar E p), D.isPlanar_orientedFill hD _ _ (hplanar E' p'),
    ?_⟩
  · by_cases hj : j = i₀
    · subst hj; simpa using h₁
    · simpa [hj] using VirtualTangleDiagram.isIso_refl (T j)
  · by_cases hj : j = i₀
    · subst hj; simpa using h₂
    · simpa [hj, heq j hj] using VirtualTangleDiagram.isIso_refl (T' j)
  · have h₀ : ∀ E, update T i₀ E i₀ = E := fun E => update_self _ _ _
    have key : ∀ E E' (hE : E.isInward = s i₀) (hE' : E'.isInward = s i₀),
        (E.IsReidemeisterOne E' → (D.orientedFill hD (update T i₀ E) (hfam E hE)).IsReidemeisterOne
          (D.orientedFill hD (update T i₀ E') (hfam E' hE'))) ∧
        (E.IsReidemeisterTwo E' → (D.orientedFill hD (update T i₀ E) (hfam E hE)).IsReidemeisterTwo
          (D.orientedFill hD (update T i₀ E') (hfam E' hE'))) ∧
        (E.IsReidemeisterThree E' →
          (D.orientedFill hD (update T i₀ E) (hfam E hE)).IsReidemeisterThree
          (D.orientedFill hD (update T i₀ E') (hfam E' hE'))) := fun E E' hE hE' =>
      ⟨fun hm => D.isReidemeisterOne_orientedFill hD _ _ (hother E E') (by rwa [h₀, h₀]),
        fun hm => D.isReidemeisterTwo_orientedFill hD _ _ (hother E E') (by rwa [h₀, h₀]),
        fun hm => D.isReidemeisterThree_orientedFill hD _ _ (hother E E') (by rwa [h₀, h₀])⟩
    have k₁ := key E E' hE hE'
    have k₂ := key E' E hE' hE
    exact hm.imp k₁.1 (Or.imp k₁.2.1 (Or.imp k₁.2.2 (Or.imp k₂.1 (Or.imp k₂.2.1 k₂.2.2))))

/-- **An official Reidemeister move is a move of codes.** -/
theorem reidemeisterStep_of_rMove {s : List Bool} {T T' : OrientedTangleDiagram s}
    (h : RMove T T') : (orientedCode T).ReidemeisterStep (orientedCode T') := by
  have hplanar : ∀ {s : List Bool} (T : OrientedTangleDiagram s), (orientedCode T).IsPlanar :=
    fun T => (exists_orientedCode_eq_iff.1 ⟨T, rfl⟩).1
  have hone : ∀ {s : List Bool} (T T' : OrientedTangleDiagram s),
      (orientedCode T).IsReidemeisterOne (orientedCode T') ∨
        (orientedCode T).IsReidemeisterTwo (orientedCode T') ∨
        (orientedCode T).IsReidemeisterThree (orientedCode T') →
      (orientedCode T).ReidemeisterStep (orientedCode T') := fun T T' h =>
    ⟨_, _, VirtualTangleDiagram.isIso_refl _, VirtualTangleDiagram.isIso_refl _, hplanar T,
      hplanar T', by tauto⟩
  induction h with
  | r1 b a => exact hone _ _ (.inl (isReidemeisterOne_kink b a))
  | r2 a c => exact hone _ _ (.inr (.inl (isReidemeisterTwo_bigon a c)))
  | r3 h a b c => exact hone _ _ (.inr (.inr (isReidemeisterThree_triangle h a b c)))
  | symm _ ih => exact reidemeisterStep_symm ih
  | relabel _ h ih => exact reidemeisterStep_trans_isIso ih (isIso_orientedCode h)
  | act D T T' i J ν hJ J' ν' hJ' _ heq ih =>
    have hD := PlanarArc.toArcDiagram_code D.toPlanarArcCode
    have hdir : (PlanarArc.code D.toPlanarArcCode).IsDirected _ _ :=
      (Published3.Links.ArcCode.isDirected_iff _).2 (hD.symm ▸ D.oriented)
    rw [orientedCode_composite hdir hD.symm hJ ν, orientedCode_composite hdir hD.symm hJ' ν']
    exact reidemeisterStep_orientedFill _ hdir _ _ (fun j hj => congrArg orientedCode (heq j hj))
      (fun j _ => hplanar (T j)) ih


end Moves

end Published3.Links.OrientedTangle
