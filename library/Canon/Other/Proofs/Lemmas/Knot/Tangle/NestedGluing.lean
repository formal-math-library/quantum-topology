import Canon.Other.Proofs.Knot.Tangle.ArcDiagramAction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.GluingImage

/-!
# Filling a composite of arc diagrams

Pairings put into the holes of a composite diagram give the same paths, and in all as many
loops, as when they are first put into the inner diagrams and the results into the outer one.
-/

namespace Canon.ArcCode

open Function Sum

section LoopCount

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : Fin d → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] (D : ArcCode k l) {e : ∀ i, Equiv.Perm (A i ⊕ Fin (k i))}
  (he : ∀ i x, e i (e i x) = x)

include he in
/-- The loops are the classes that miss the remaining points. -/
theorem card_loops_eq :
    (D.loops e).card = Nat.card {c : Quotient (D.glueSetoid e) //
      ∀ a, Quotient.mk _ (remainingIncl k a) ≠ c} := by
  have hiff : ∀ x y, D.glueClass e x = D.glueClass e y ↔ D.glueSetoid e x y := fun x y => by
    refine ⟨fun h => (D.mem_glueClass_iff he).1 (h ▸ (D.mem_glueClass_iff he).2 (.refl _)),
      fun h => Finset.ext fun z => ?_⟩
    rw [D.mem_glueClass_iff he, D.mem_glueClass_iff he]
    exact ⟨.trans _ _ _ (.symm _ _ h), .trans _ _ _ h⟩
  let F : Quotient (D.glueSetoid e) → Finset (GluePlace k l A) :=
    Quotient.lift (D.glueClass e) fun x y h => (hiff x y).2 h
  rw [← Nat.card_eq_finsetCard]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun c : {c : Quotient (D.glueSetoid e) // ∀ a, Quotient.mk _ (remainingIncl k a) ≠ c} =>
      (⟨F c.1, ?_⟩ : D.loops e)) ⟨?_, ?_⟩)).symm
  · obtain ⟨c, hc⟩ := c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      fun a ha => hc a (Quotient.sound (.symm _ _ ((D.mem_glueClass_iff he).1 ha)))⟩
  · rintro ⟨c, hc⟩ ⟨c', hc'⟩ h
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c'
    exact Subtype.ext (Quotient.sound ((hiff x y).1 (congrArg Subtype.val h)))
  · rintro ⟨S, hS⟩
    obtain ⟨hS', hfree⟩ := Finset.mem_filter.1 hS
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS'
    exact ⟨⟨Quotient.mk _ x, fun a h => hfree a ((D.mem_glueClass_iff he).2
      (.symm _ _ (Quotient.exact h)))⟩, rfl⟩

end LoopCount

section Nested

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  {B : ∀ i, Fin (d' i) → Type*}

/-- The places of pieces inside diagrams that are inside a diagram. -/
abbrev NestPlace (k' : ∀ i, Fin (d' i) → ℕ) (k : Fin d → ℕ) (l : ℕ)
    (B : ∀ i, Fin (d' i) → Type*) : Type _ :=
  (Σ i, GluePlace (k' i) (k i) (B i)) ⊕ Point k l

/-- The places left when all boundaries are glued. -/
abbrev NestEnd (l : ℕ) (B : ∀ i, Fin (d' i) → Type*) : Type _ := Remaining l fun i => Σ j, B i j

/-- An end as a place. -/
def nestEndIncl (k' : ∀ i, Fin (d' i) → ℕ) (k : Fin d → ℕ) : NestEnd l B → NestPlace k' k l B :=
  Sum.elim (fun a => inl ⟨a.1, inl ⟨a.2.1, inl a.2.2⟩⟩) fun o => inr (inr o)

/-- A place after the inner gluing, as a place. -/
def outerPlace (k' : ∀ i, Fin (d' i) → ℕ) :
    GluePlace k l (fun i => Σ j, B i j) → NestPlace k' k l B :=
  Sum.map (fun z => ⟨z.1, remainingIncl (k' z.1) z.2⟩) id

/-- A place of the diagrams alone, as a place. -/
def diagramPlace : GluePlace k l (fun i => Σ j, Fin (k' i j)) → NestPlace k' k l B :=
  Sum.map (fun z => ⟨z.1, inr z.2⟩) id

/-- A place after composing the diagrams, as a place. -/
def compPlace (k' : ∀ i, Fin (d' i) → ℕ) (k : Fin d → ℕ) :
    GluePlace (compHoles k') l
      (fun p => B (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) →
      NestPlace k' k l B :=
  Sum.elim (fun z => inl ⟨(finSigmaFinEquiv.symm z.1).1, inl ⟨(finSigmaFinEquiv.symm z.1).2, z.2⟩⟩)
    fun y => diagramPlace (remainingIncl k ((compPointEquiv k' l).symm y))

/-- An end of the composite as an end. -/
def compEnd : Remaining l
    (fun p : Fin (∑ i, d' i) => B (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) →
    NestEnd l B :=
  Sum.map (fun a => ⟨(finSigmaFinEquiv.symm a.1).1, (finSigmaFinEquiv.symm a.1).2, a.2⟩) id

/-- Step across the boundary that is glued. -/
def nestSwap : NestPlace k' k l B → NestPlace k' k l B
  | inl ⟨i, inr (inr o)⟩ => inr (inl ⟨i, o⟩)
  | inl ⟨i, inl z⟩ => inl ⟨i, glueSwap (inl z)⟩
  | inl ⟨i, inr (inl y)⟩ => inl ⟨i, glueSwap (inr (inl y))⟩
  | inr (inl y) => inl ⟨y.1, inr (inr y.2)⟩
  | inr (inr o) => inr (inr o)

theorem nestSwap_involutive : Involutive (nestSwap (k' := k') (k := k) (l := l) (B := B)) := by
  rintro (⟨i, (⟨j, b | r⟩ | (⟨j, r⟩ | o))⟩ | ⟨i, o⟩ | o) <;> rfl

theorem nestSwap_nestEndIncl (a : NestEnd l B) :
    nestSwap (nestEndIncl k' k a) = nestEndIncl k' k a := by
  rcases a with ⟨i, j, b⟩ | o <;> rfl

theorem nestEndIncl_injective : Injective (nestEndIncl (l := l) (B := B) k' k) := fun a a' h => by
  let g : NestPlace k' k l B → Option (NestEnd l B) := fun z =>
    match z with
    | inl ⟨i, inl ⟨j, inl b⟩⟩ => some (inl ⟨i, j, b⟩)
    | inr (inr o) => some (inr o)
    | _ => none
  have hg : ∀ a, g (nestEndIncl k' k a) = some a := by rintro (⟨i, j, b⟩ | o) <;> rfl
  exact Option.some.inj ((hg a).symm.trans ((congrArg g h).trans (hg a')))

theorem nestEndIncl_compEnd (a : Remaining l
    fun p : Fin (∑ i, d' i) => B (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) :
    nestEndIncl k' k (compEnd a) = compPlace k' k (remainingIncl _ a) := by
  rcases a with a | o <;> rfl

theorem compEnd_bijective : Bijective (compEnd (l := l) (B := B)) := by
  let h := (Equiv.sigmaCongrLeft (β := fun q : Σ i, Fin (d' i) => B q.1 q.2)
    (finSigmaFinEquiv (m := d) (n := d')).symm).trans (Equiv.sigmaAssoc B)
  refine ⟨fun a a' e => ?_, fun a => ?_⟩
  · rcases a with a | o <;> rcases a' with a' | o' <;> simp only [compEnd, Sum.map_inl, Sum.map_inr,
      inl.injEq, inr.injEq, reduceCtorEq, id_eq] at e
    · exact congrArg inl (h.injective e)
    · exact congrArg inr e
  · rcases a with a | o
    · obtain ⟨b, rfl⟩ := h.surjective a
      exact ⟨inl b, rfl⟩
    · exact ⟨inr o, rfl⟩

variable [∀ i j, Fintype (B i j)] [∀ i j, DecidableEq (B i j)]
  (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i))
  {e : ∀ i j, Equiv.Perm (B i j ⊕ Fin (k' i j))}
  (he : ∀ i j x, e i j (e i j x) = x) (hne : ∀ i j x, e i j x ≠ x)

variable (e) in
/-- Follow a pairing of a piece or an arc of one of the diagrams. -/
def nestArc : NestPlace k' k l B → NestPlace k' k l B :=
  Sum.map (fun z => ⟨z.1, (E z.1).glueArc (e z.1) z.2⟩) D.arc

variable (e) in
/-- The relation whose classes are the paths and loops of the whole. -/
abbrev nestSetoid : Setoid (NestPlace k' k l B) :=
  generatedSetoid (D.nestArc E e) nestSwap

/-- The pairings inside the holes of the composite. -/
abbrev compPieces (e : ∀ i j, Equiv.Perm (B i j ⊕ Fin (k' i j))) : ∀ p : Fin (∑ i, d' i),
    Equiv.Perm (B (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 ⊕ Fin (compHoles k' p)) :=
  fun p => e (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

/-- The pairings left by filling the inner diagrams. -/
abbrev innerPaths : ∀ i, Equiv.Perm ((Σ j, B i j) ⊕ Fin (k i)) :=
  fun i => (E i).pathPerm (he i) (hne i)

omit [∀ i j, DecidableEq (B i j)] in
include he hne in
/-- The end of a path is unique. -/
theorem nestEnd_unique {a b c : NestEnd l B} (hb : b ≠ a) (hc : c ≠ a)
    (hab : D.nestSetoid E e (nestEndIncl k' k a) (nestEndIncl k' k b))
    (hac : D.nestSetoid E e (nestEndIncl k' k a) (nestEndIncl k' k c)) : b = c := by
  have hinv : Involutive (D.nestArc E e) := by
    rintro (⟨i, z⟩ | y)
    · exact congrArg (fun w => (inl ⟨i, w⟩ : NestPlace k' k l B)) ((E i).glueArc_involutive (he i) z)
    · exact congrArg inr (D.arc_arc y)
  have hfix : ∀ x, D.nestArc E e x ≠ x := by
    rintro (⟨i, z⟩ | y) h
    · exact (E i).glueArc_ne (hne i) z (eq_of_heq (Sigma.mk.inj (inl.inj h)).2)
    · exact D.arc_ne y (inr.inj h)
  refine nestEndIncl_injective ((Gluing.existsUnique_end hinv nestSwap_involutive
    (fun x h => absurd h (hfix x)) (x := nestEndIncl k' k a)
    (.inr (nestSwap_nestEndIncl a))).unique
    ⟨fun h => hb (nestEndIncl_injective h), .inr (nestSwap_nestEndIncl b), hab⟩
    ⟨fun h => hc (nestEndIncl_injective h), .inr (nestSwap_nestEndIncl c), hac⟩)

omit [∀ i j, Fintype (B i j)] [∀ i j, DecidableEq (B i j)] in
theorem glueSwap_step {i : Fin d} (z : GluePlace (k' i) (k i) (B i)) :
    D.nestSetoid E e (inl ⟨i, z⟩) (inl ⟨i, glueSwap z⟩) := by
  rcases z with z | (y | o)
  · exact .rel _ _ (.inr rfl)
  · exact .rel _ _ (.inr rfl)
  · exact .refl _

omit [∀ i j, Fintype (B i j)] [∀ i j, DecidableEq (B i j)] in
theorem nestSetoid_inl {i : Fin d} {z z' : GluePlace (k' i) (k i) (B i)}
    (h : (E i).glueSetoid (e i) z z') : D.nestSetoid E e (inl ⟨i, z⟩) (inl ⟨i, z'⟩) := by
  refine (Setoid.eqvGen_le (s := (D.nestSetoid E e).comap fun z => inl ⟨i, z⟩) ?_ :
    (E i).glueSetoid (e i) ≤ _) h
  rintro x y (rfl | rfl)
  · exact .rel _ _ (.inl rfl)
  · exact D.glueSwap_step E x

theorem nestSetoid_outerPlace {x y : GluePlace k l fun i => Σ j, B i j}
    (h : D.glueSetoid (innerPaths E he hne) x y) :
    D.nestSetoid E e (outerPlace k' x) (outerPlace k' y) := by
  refine (Setoid.eqvGen_le (s := (D.nestSetoid E e).comap (outerPlace k')) ?_ :
    D.glueSetoid (innerPaths E he hne) ≤ _) h
  rintro x y (rfl | rfl)
  · rcases x with ⟨i, z⟩ | y
    · exact D.nestSetoid_inl E (((E i).mem_glueClass_iff (he i)).1
        ((E i).pathJoins_pathPartner (he i) (hne i) z).2)
    · exact .rel _ _ (.inl rfl)
  · rcases x with ⟨i, z | o⟩ | ⟨i, o⟩ | o
    · exact .refl _
    · exact .rel _ _ (.inr rfl)
    · exact .rel _ _ (.inr rfl)
    · exact .refl _

omit [∀ i j, Fintype (B i j)] [∀ i j, DecidableEq (B i j)] in
theorem nestSetoid_diagramPlace {x y : GluePlace k l fun i => Σ j, Fin (k' i j)}
    (h : D.glueSetoid (fun i => (E i).arc) x y) :
    D.nestSetoid E e (diagramPlace x) (diagramPlace y) := by
  refine (Setoid.eqvGen_le (s := (D.nestSetoid E e).comap diagramPlace) ?_ :
    D.glueSetoid (fun i => (E i).arc) ≤ _) h
  rintro x y (rfl | rfl)
  · rcases x with ⟨i, z⟩ | y
    · exact .rel _ _ (.inl rfl)
    · exact .rel _ _ (.inl rfl)
  · rcases x with ⟨i, z | o⟩ | ⟨i, o⟩ | o
    · exact .refl _
    · exact .rel _ _ (.inr rfl)
    · exact .rel _ _ (.inr rfl)
    · exact .refl _

omit [∀ i j, Fintype (B i j)] [∀ i j, DecidableEq (B i j)] in
theorem nestSetoid_compPlace {x y}
    (h : (D.comp E).glueSetoid (compPieces e) x y) :
    D.nestSetoid E e (compPlace k' k x) (compPlace k' k y) := by
  refine (Setoid.eqvGen_le (s := (D.nestSetoid E e).comap (compPlace k' k)) ?_ :
    (D.comp E).glueSetoid (compPieces e) ≤ _) h
  rintro x y (rfl | rfl)
  · rcases x with ⟨p, z⟩ | y
    · exact .rel _ _ (.inl rfl)
    · obtain ⟨w, rfl⟩ := (compPointEquiv k' l).surjective y
      show D.nestSetoid E e (diagramPlace (remainingIncl k ((compPointEquiv k' l).symm _)))
        (diagramPlace (remainingIncl k ((compPointEquiv k' l).symm (D.compArc E _))))
      rw [D.compArc_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact D.nestSetoid_diagramPlace E ((D.mem_glueClass_iff fun i => (E i).arc_arc).1
        (D.pathJoins_pathPartner (fun i => (E i).arc_arc) (fun i => (E i).arc_ne) w).2)
  · rcases x with ⟨p, b | r⟩ | ⟨p, r⟩ | o
    · exact .refl _
    · exact .rel _ _ (.inr rfl)
    · exact .rel _ _ (.inr rfl)
    · exact .refl _

/-- The composite, filled, joins the same ends as the outer diagram filled with inner fillings. -/
theorem pathPartner_comp (a) :
    compEnd ((D.comp E).pathPartner (e := compPieces e) (fun _ => he _ _) (fun _ => hne _ _) a) =
      D.pathPartner (e := innerPaths E he hne)
        (fun i => (E i).pathPartner_pathPartner (he i) (hne i))
        (fun i => (E i).pathPartner_ne (he i) (hne i)) (compEnd (B := B) a) := by
  let he' : ∀ i x, innerPaths E he hne i (innerPaths E he hne i x) = x :=
    fun i => (E i).pathPartner_pathPartner (he i) (hne i)
  let hne' : ∀ i x, innerPaths E he hne i x ≠ x := fun i => (E i).pathPartner_ne (he i) (hne i)
  obtain ⟨h₁, h₁'⟩ := (D.comp E).pathJoins_pathPartner (e := compPieces e) (fun _ => he _ _)
    (fun _ => hne _ _) a
  obtain ⟨h₂, h₂'⟩ := D.pathJoins_pathPartner he' hne' (compEnd (B := B) a)
  refine D.nestEnd_unique E he hne (a := compEnd a) (fun h => h₁ (compEnd_bijective.1 h).symm)
    h₂.symm ?_ ?_
  · rw [nestEndIncl_compEnd, nestEndIncl_compEnd]
    exact D.nestSetoid_compPlace E (((D.comp E).mem_glueClass_iff fun _ => he _ _).1 h₁')
  · have : ∀ b : NestEnd l B, nestEndIncl k' k b = outerPlace k' (remainingIncl k b) := by
      rintro (⟨i, j, b⟩ | o) <;> rfl
    rw [this, this]
    exact D.nestSetoid_outerPlace E he hne ((D.mem_glueClass_iff he').1 h₂')

omit [∀ i j, Fintype (B i j)] [∀ i j, DecidableEq (B i j)] in
theorem outerPlace_injective : Injective (outerPlace (k := k) (l := l) (B := B) k') :=
  Sum.map_injective.2 ⟨fun z z' h => by
    obtain ⟨i, z⟩ := z
    obtain ⟨i', z'⟩ := z'
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    exact congrArg (Sigma.mk i) (remainingIncl_injective (eq_of_heq h)), injective_id⟩

omit [∀ i j, Fintype (B i j)] [∀ i j, DecidableEq (B i j)] in
theorem diagramPlace_injective : Injective (diagramPlace (k' := k') (k := k) (l := l) (B := B)) :=
  Sum.map_injective.2 ⟨fun z z' h => by
    obtain ⟨i, z⟩ := z
    obtain ⟨i', z'⟩ := z'
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    exact congrArg (Sigma.mk i) (inr.inj (eq_of_heq h)), injective_id⟩

omit [∀ i j, Fintype (B i j)] [∀ i j, DecidableEq (B i j)] in
theorem compPlace_injective : Injective (compPlace (B := B) (l := l) k' k) := by
  have hinl : Injective fun z : Σ p : Fin (∑ i, d' i),
      B (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 ⊕ Fin (compHoles k' p) =>
      ((Equiv.sigmaCongrLeft (β := fun q : Σ i, Fin (d' i) => B q.1 q.2 ⊕ Fin (k' q.1 q.2))
        finSigmaFinEquiv.symm).trans (Equiv.sigmaAssoc fun i j => B i j ⊕ Fin (k' i j))) z :=
    Equiv.injective _
  rintro (z | y) (z' | y') h
  · have h := inl.inj h
    refine congrArg inl (hinl ?_)
    obtain ⟨p, w⟩ := z
    obtain ⟨p', w'⟩ := z'
    simp only [Sigma.mk.injEq] at h
    have : ∀ (i i' : Fin d) (a : Σ j, B i j ⊕ Fin (k' i j)) (a' : Σ j, B i' j ⊕ Fin (k' i' j)),
        i = i' → (inl a : GluePlace (k' i) (k i) (B i)) ≍ (inl a' : GluePlace (k' i') (k i') (B i')) →
          (⟨i, a⟩ : Σ i, Σ j, B i j ⊕ Fin (k' i j)) = ⟨i', a'⟩ := by
      rintro i i' a a' rfl h
      rw [inl.inj (eq_of_heq h)]
    exact this _ _ _ _ h.1 h.2
  · rcases hy : (compPointEquiv k' l).symm y' with a | o <;>
      simp [compPlace, diagramPlace, remainingIncl, hy] at h
    obtain ⟨h₁, h₂⟩ := h
    have : ∀ (i i' : Fin d) (a : Σ j, B i j ⊕ Fin (k' i j)) (a' : Point (k' i') (k i')),
        i = i' → ¬(inl a : GluePlace (k' i) (k i) (B i)) ≍
          (inr a' : GluePlace (k' i') (k i') (B i')) := by
      rintro i i' a a' rfl h
      cases eq_of_heq h
    exact absurd h₂ (this _ _ _ _ h₁)
  · rcases hy : (compPointEquiv k' l).symm y with a | o <;>
      simp [compPlace, diagramPlace, remainingIncl, hy] at h
    obtain ⟨h₁, h₂⟩ := h
    have : ∀ (i i' : Fin d) (a : Σ j, B i j ⊕ Fin (k' i j)) (a' : Point (k' i') (k i')),
        i = i' → ¬(inl a : GluePlace (k' i) (k i) (B i)) ≍
          (inr a' : GluePlace (k' i') (k i') (B i')) := by
      rintro i i' a a' rfl h
      cases eq_of_heq h
    exact absurd h₂.symm (this _ _ _ _ h₁.symm)
  · exact congrArg inr ((compPointEquiv k' l).symm.injective
      (remainingIncl_injective (diagramPlace_injective h)))

include he hne in
/-- Composing loses no loop. -/
theorem card_loops_comp :
    (D.loops fun i => (E i).arc).card + ((D.comp E).loops (compPieces e)).card =
      ∑ i, ((E i).loops (e i)).card + (D.loops (innerPaths E he hne)).card := by
  classical
  let he' : ∀ i x, innerPaths E he hne i (innerPaths E he hne i x) = x :=
    fun i => (E i).pathPartner_pathPartner (he i) (hne i)
  rw [D.card_loops_eq fun i => (E i).arc_arc, (D.comp E).card_loops_eq fun _ => he _ _,
    D.card_loops_eq he', Finset.sum_congr rfl fun i _ => (E i).card_loops_eq (he i)]
  -- first the loops of the diagrams, then those of the pieces
  have hA := Gluing.card_contract_image (compPlace_injective (k := k) (l := l) (B := B))
    (remainingIncl _) (T := D.nestSetoid E e) (s := (D.comp E).glueSetoid (compPieces e))
    (a := Gluing.imageSetoid diagramPlace (D.glueSetoid fun i => (E i).arc))
    (Setoid.eqvGen_le fun x y ⟨w, w', h, hx, hy⟩ => hx ▸ hy ▸ D.nestSetoid_diagramPlace E h)
    (fun _ _ h => D.nestSetoid_compPlace E h) (Setoid.eqvGen_le ?_) ?_
  rotate_left
  · have ha : Gluing.imageSetoid diagramPlace (D.glueSetoid fun i => (E i).arc) ≤
        Gluing.imageSetoid diagramPlace (D.glueSetoid fun i => (E i).arc) ⊔
          Gluing.imageSetoid (compPlace k' k) ((D.comp E).glueSetoid (compPieces e)) := le_sup_left
    have hs : Gluing.imageSetoid (compPlace k' k) ((D.comp E).glueSetoid (compPieces e)) ≤
        Gluing.imageSetoid diagramPlace (D.glueSetoid fun i => (E i).arc) ⊔
          Gluing.imageSetoid (compPlace k' k) ((D.comp E).glueSetoid (compPieces e)) := le_sup_right
    have hd : ∀ x y, (D.glueArc (fun i => (E i).arc) x = y ∨ glueSwap x = y) →
        (Gluing.imageSetoid (diagramPlace (B := B)) (D.glueSetoid fun i => (E i).arc))
          (diagramPlace x) (diagramPlace y) := fun x y h =>
      Gluing.imageSetoid_of_rel diagramPlace (s := D.glueSetoid fun i => (E i).arc) (.rel _ _ h)
    have hhole : ∀ i (j : Fin (d' i)), ∃ p, (⟨i, j⟩ : Σ i, Fin (d' i)) = finSigmaFinEquiv.symm p :=
      fun i j => ⟨_, (finSigmaFinEquiv.symm_apply_apply _).symm⟩
    rintro x y (rfl | rfl)
    · rcases x with ⟨i, ⟨j, z⟩ | w⟩ | v
      · obtain ⟨p, hp⟩ := hhole i j
        have key : ∀ (q : Σ i, Fin (d' i)), q = finSigmaFinEquiv.symm p →
            ∀ z, Gluing.imageSetoid (compPlace k' k) ((D.comp E).glueSetoid (compPieces e))
              (inl ⟨q.1, inl ⟨q.2, z⟩⟩) (inl ⟨q.1, inl ⟨q.2, e q.1 q.2 z⟩⟩) := by
          rintro _ rfl z
          exact Gluing.imageSetoid_of_rel (compPlace k' k) (s := (D.comp E).glueSetoid (compPieces e))
            (.rel (inl ⟨p, z⟩) (inl ⟨p, compPieces e p z⟩) (.inl rfl))
        exact hs (key _ hp z)
      · exact ha (hd (inl ⟨i, w⟩) _ (.inl rfl))
      · exact ha (hd (inr v) _ (.inl rfl))
    · rcases x with ⟨i, (⟨j, b | r⟩ | (⟨j, r⟩ | o))⟩ | ⟨i, o⟩ | o
      · exact Setoid.refl' _ _
      · obtain ⟨p, hp⟩ := hhole i j
        have key : ∀ (q : Σ i, Fin (d' i)), q = finSigmaFinEquiv.symm p →
            ∀ r, Gluing.imageSetoid (compPlace k' k) ((D.comp E).glueSetoid (compPieces e))
              (inl ⟨q.1, inl ⟨q.2, inr r⟩⟩) (inl ⟨q.1, inr (inl ⟨q.2, r⟩)⟩) := by
          rintro _ rfl r
          exact Gluing.imageSetoid_of_rel (compPlace k' k) (s := (D.comp E).glueSetoid (compPieces e))
            (.rel (inl ⟨p, inr r⟩) (inr (inl ⟨p, r⟩)) (.inr rfl))
        exact hs (key _ hp r)
      · obtain ⟨p, hp⟩ := hhole i j
        have key : ∀ (q : Σ i, Fin (d' i)), q = finSigmaFinEquiv.symm p →
            ∀ r, Gluing.imageSetoid (compPlace k' k) ((D.comp E).glueSetoid (compPieces e))
              (inl ⟨q.1, inr (inl ⟨q.2, r⟩)⟩) (inl ⟨q.1, inl ⟨q.2, inr r⟩⟩) := by
          rintro _ rfl r
          exact Gluing.imageSetoid_of_rel (compPlace k' k) (s := (D.comp E).glueSetoid (compPieces e))
            (.rel (inr (inl ⟨p, r⟩)) (inl ⟨p, inr r⟩) (.inr rfl))
        exact hs (key _ hp r)
      · exact ha (hd (inl ⟨i, inr o⟩) _ (.inr rfl))
      · exact ha (hd (inr (inl ⟨i, o⟩)) _ (.inr rfl))
      · exact Setoid.refl' _ _
  · intro w w' h
    rcases Gluing.imageSetoid_cases diagramPlace_injective h with h | ⟨x, y, hxy, hx, hy⟩
    · rw [compPlace_injective h]
    have hrim : ∀ (w) (x : GluePlace k l fun i => Σ j, Fin (k' i j)),
        diagramPlace x = compPlace (B := B) k' k w →
          ∃ a, w = inr (compPointEquiv k' l a) ∧ x = remainingIncl k a := by
      rintro (⟨p, z⟩ | v) x hx
      · rcases x with ⟨i, z'⟩ | z' <;> simp [diagramPlace, compPlace] at hx
        obtain ⟨rfl, hx⟩ := hx
        cases eq_of_heq hx
      · obtain ⟨a, rfl⟩ := (compPointEquiv k' l).surjective v
        refine ⟨a, rfl, diagramPlace_injective (hx.trans ?_)⟩
        show diagramPlace (remainingIncl k ((compPointEquiv k' l).symm _)) = _
        rw [Equiv.symm_apply_apply]
    obtain ⟨a, rfl, rfl⟩ := hrim w x hx
    obtain ⟨b, rfl, rfl⟩ := hrim w' y hy
    by_cases hab : a = b
    · rw [hab]
    refine .rel _ _ (.inl (congrArg inr ((D.compArc_apply E a).trans (congrArg _ ?_))))
    exact (D.pathPartner_eq_iff (fun i => (E i).arc_arc) (fun i => (E i).arc_ne)).2
      ⟨hab, (D.mem_glueClass_iff fun i => (E i).arc_arc).2 hxy⟩
  have hB := Gluing.card_contract_image (outerPlace_injective (k' := k') (k := k) (l := l) (B := B))
    (remainingIncl k) (T := D.nestSetoid E e) (s := D.glueSetoid (innerPaths E he hne))
    (a := Gluing.imageSetoid inl (Gluing.sigmaSetoid fun i => (E i).glueSetoid (e i)))
    (Setoid.eqvGen_le fun x y ⟨⟨i, w⟩, ⟨i', w'⟩, h, hx, hy⟩ => by
      obtain rfl : i = i' := Gluing.eq_fst_of_sigmaSetoid h
      exact hx ▸ hy ▸ D.nestSetoid_inl E (Gluing.sigmaSetoid_mk.1 h))
    (fun _ _ h => D.nestSetoid_outerPlace E he hne h) (Setoid.eqvGen_le ?_) ?_
  rotate_left
  · have ha : Gluing.imageSetoid (inl : _ → NestPlace k' k l B)
        (Gluing.sigmaSetoid fun i => (E i).glueSetoid (e i)) ≤
        Gluing.imageSetoid inl (Gluing.sigmaSetoid fun i => (E i).glueSetoid (e i)) ⊔
          Gluing.imageSetoid (outerPlace k') (D.glueSetoid (innerPaths E he hne)) := le_sup_left
    have hs : Gluing.imageSetoid (outerPlace (B := B) k') (D.glueSetoid (innerPaths E he hne)) ≤
        Gluing.imageSetoid inl (Gluing.sigmaSetoid fun i => (E i).glueSetoid (e i)) ⊔
          Gluing.imageSetoid (outerPlace k') (D.glueSetoid (innerPaths E he hne)) := le_sup_right
    have ho : ∀ x y, (D.glueArc (innerPaths E he hne) x = y ∨ glueSwap x = y) →
        (Gluing.imageSetoid (outerPlace k') (D.glueSetoid (innerPaths E he hne)))
          (outerPlace k' x) (outerPlace k' y) := fun x y h =>
      Gluing.imageSetoid_of_rel (outerPlace k') (s := D.glueSetoid (innerPaths E he hne))
        (.rel _ _ h)
    have hin : ∀ i {z z'}, (E i).glueSetoid (e i) z z' →
        (Gluing.imageSetoid (inl : _ → NestPlace k' k l B)
          (Gluing.sigmaSetoid fun i => (E i).glueSetoid (e i))) (inl ⟨i, z⟩) (inl ⟨i, z'⟩) :=
      fun i _ _ h => Gluing.imageSetoid_of_rel inl (Gluing.sigmaSetoid_mk.2 h)
    rintro x y (rfl | rfl)
    · rcases x with ⟨i, z⟩ | v
      · exact ha (hin i (.rel _ _ (.inl rfl)))
      · exact hs (ho (inr v) _ (.inl rfl))
    · rcases x with ⟨i, (z | (y | o))⟩ | ⟨i, o⟩ | o
      · exact ha (hin i (.rel _ _ (.inr rfl)))
      · exact ha (hin i (.rel _ _ (.inr rfl)))
      · exact hs (ho (inl ⟨i, inr o⟩) _ (.inr rfl))
      · exact hs (ho (inr (inl ⟨i, o⟩)) _ (.inr rfl))
      · exact Setoid.refl' _ _
  · intro w w' h
    rcases Gluing.imageSetoid_cases inl_injective h with h | ⟨⟨i, x⟩, ⟨i', y⟩, hxy, hx, hy⟩
    · rw [outerPlace_injective h]
    obtain rfl : i = i' := Gluing.eq_fst_of_sigmaSetoid hxy
    rcases w with ⟨u, a⟩ | v <;> simp [outerPlace] at hx
    rcases w' with ⟨u', b⟩ | v <;> simp [outerPlace] at hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    by_cases hab : a = b
    · rw [hab]
    refine .rel _ _ (.inl (congrArg (fun z => (inl ⟨i, z⟩ : GluePlace k l fun i => Σ j, B i j)) ?_))
    exact ((E i).pathPartner_eq_iff (he i) (hne i)).2
      ⟨hab, ((E i).mem_glueClass_iff (he i)).2 (Gluing.sigmaSetoid_mk.1 hxy)⟩
  have hends : Nat.card {c : Quotient (D.nestSetoid E e) //
      ∀ u, Quotient.mk _ (compPlace k' k (remainingIncl _ u)) ≠ c} =
      Nat.card {c : Quotient (D.nestSetoid E e) //
        ∀ u, Quotient.mk _ (outerPlace (B := B) k' (remainingIncl k u)) ≠ c} := by
    have : ∀ b : NestEnd l B, nestEndIncl k' k b = outerPlace k' (remainingIncl k b) := by
      rintro (⟨i, j, b⟩ | o) <;> rfl
    refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ⟨fun h u => ?_, fun h u => ?_⟩)
    · obtain ⟨a, rfl⟩ := compEnd_bijective.2 u
      rw [← this, nestEndIncl_compEnd]
      exact h a
    · rw [← nestEndIncl_compEnd, this]
      exact h _
  rw [hends, hB] at hA
  rw [Gluing.card_imageSetoid inl_injective _ (j := fun r : Σ i, Remaining (k i) (B i) =>
      (⟨r.1, remainingIncl (k' r.1) r.2⟩ : Σ i, GluePlace (k' i) (k i) (B i))) ?_ ?_ ?_,
    Gluing.card_imageSetoid diagramPlace_injective _ (j := remainingIncl k) ?_ ?_ ?_,
    Gluing.card_sigmaSetoid (fun i => (E i).glueSetoid (e i))
      (fun i => remainingIncl (k' i))] at hA
  · exact (add_comm _ _).trans (hA.symm.trans (add_comm _ _))
  · rintro (⟨i, ⟨j, z⟩ | w⟩ | v) hv
    · obtain ⟨p, hp⟩ : ∃ p, (⟨i, j⟩ : Σ i, Fin (d' i)) = finSigmaFinEquiv.symm p :=
        ⟨_, (finSigmaFinEquiv.symm_apply_apply _).symm⟩
      have key : ∀ (q : Σ i, Fin (d' i)), q = finSigmaFinEquiv.symm p → ∀ z,
          inl ⟨q.1, inl ⟨q.2, z⟩⟩ ∈ Set.range (compPlace (B := B) (l := l) k' k) := by
        rintro _ rfl z
        exact ⟨inl ⟨p, z⟩, rfl⟩
      exact key _ hp z
    · exact absurd ⟨inl ⟨i, w⟩, rfl⟩ hv
    · exact absurd ⟨inr v, rfl⟩ hv
  · exact fun a => ⟨inr (compPointEquiv k' l a),
      congrArg (fun b => diagramPlace (remainingIncl k b)) (Equiv.symm_apply_apply _ _)⟩
  · rintro x (⟨p, z⟩ | v) hw
    · rcases x with ⟨i, z'⟩ | z' <;> simp [diagramPlace, compPlace] at hw
      obtain ⟨rfl, hw⟩ := hw
      cases eq_of_heq hw
    · exact ⟨_, diagramPlace_injective hw⟩
  · rintro (⟨i, z⟩ | v) hv
    · exact absurd ⟨⟨i, z⟩, rfl⟩ hv
    · exact ⟨inr v, rfl⟩
  · rintro ⟨i, a⟩
    exact ⟨inl ⟨i, a⟩, rfl⟩
  · rintro ⟨i, z⟩ (⟨i', a⟩ | v) hw <;> simp [outerPlace] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨⟨i', a⟩, rfl⟩

end Nested

end Canon.ArcCode
