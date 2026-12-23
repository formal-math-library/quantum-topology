import Canon.Other.Proofs.Lemmas.FiniteType.Colour.Evaluation
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype

/-!
# Diagrammatic operators on powers of a strut

The disjoint union of `k` struts between the colours `x` and `y`. An operator on `y` whose
diagram has `l` legs turns it into `k (k - 1) ⋯ (k - l + 1)` copies of that diagram, in the colour
`x`, beside `k - l` struts.

## Main definitions

* `Canon.FiniteType.JacobiDiagram.struts`: the diagram of `k` struts.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram

set_option synthInstance.maxSize 512

variable {R : Type*} [CommRing R] {C C₁ : Type*} (x y : C)

namespace JacobiDiagram

/-- The ends of `k` struts: the legs coloured `x` come first. -/
def strutsEnd (k : ℕ) : Fin k ⊕ Fin k →
    End 0 (fun _ : (Skeleton.strands 0).Component ↦ 0) (k + k) :=
  fun j ↦ legEnd (finSumFinEquiv j)

/-- Every end of a diagram of struts is the leg of one strut, at one of its two ends. -/
theorem strutsEnd_bijective (k : ℕ) : Function.Bijective (strutsEnd k) := by
  refine ⟨fun a b h ↦ finSumFinEquiv.injective (Sum.inr_injective (Sum.inr_injective h)), ?_⟩
  rintro (⟨w, i⟩ | ⟨c, p⟩ | j)
  · exact w.elim0
  · exact p.elim0
  · exact ⟨finSumFinEquiv.symm j, congrArg legEnd (finSumFinEquiv.apply_symm_apply j)⟩

/-- The open diagram of `k` struts, each with one end of colour `x` and one of colour `y`. -/
def struts (k : ℕ) : JacobiDiagram (Skeleton.strands 0) C :=
  ofBijection (Fin.append (fun _ : Fin k ↦ x) fun _ : Fin k ↦ y) Sum.swap
    (fun a ↦ Sum.swap_swap a) (fun a ↦ by rcases a with a | a <;> exact (nomatch ·))
    (strutsEnd k) (strutsEnd_bijective k)

/-- Struts have no closed component, having no vertices. -/
theorem hasNoClosedComponent_struts (k : ℕ) : (struts x y k).HasNoClosedComponent :=
  fun w ↦ w.elim0

variable {x y} {k : ℕ}

/-- In the struts, the two ends of each strut are joined. -/
theorem mate_struts (a : Fin k ⊕ Fin k) :
    (struts x y k).mate (strutsEnd k a) = strutsEnd k a.swap :=
  mate_ofBijection ..

/-- The first `k` legs of `k` struts have the colour `x`. -/
theorem colour_struts_castAdd (i : Fin k) :
    (struts x y k).colour (i.castAdd k : Fin (k + k)) = x :=
  Fin.append_left (fun _ : Fin k ↦ x) (fun _ : Fin k ↦ y) i

/-- The last `k` legs of `k` struts have the colour `y`. -/
theorem colour_struts_natAdd (i : Fin k) :
    (struts x y k).colour (i.natAdd k : Fin (k + k)) = y :=
  Fin.append_right (fun _ : Fin k ↦ x) (fun _ : Fin k ↦ y) i

/-- The legs of colour `y` of the struts. -/
def strutsTarget {W : JacobiDiagram (Skeleton.circles 0) C₁} (σ : Fin W.numLegs ↪ Fin k) :
    Fin W.numLegs ↪ Fin (struts x y k).numLegs :=
  σ.trans ⟨Fin.natAdd k, Fin.natAdd_injective _ _⟩

/-- Legs of colour `y` are chosen by choosing struts. -/
def strutsTargetsEquiv [DecidableEq C] (hxy : x ≠ y) (W : JacobiDiagram (Skeleton.circles 0) C₁) :
    (Fin W.numLegs ↪ Fin k) ≃ LegTargets W (struts x y k) y :=
  Equiv.ofBijective (fun σ ↦ ⟨strutsTarget σ, fun j ↦ colour_struts_natAdd (σ j)⟩)
    ⟨fun σ σ' h ↦ Function.Embedding.ext fun j ↦ Fin.natAdd_injective _ _
      (congrArg (fun v : LegTargets W (struts x y k) y ↦ v.1 j) h), fun v ↦ by
      have h : ∀ j, ∃ i : Fin k, Fin.natAdd k i = v.1 j := by
        intro j
        obtain ⟨i, hi⟩ | ⟨i, hi⟩ : (∃ i : Fin k, v.1 j = i.castAdd k) ∨
            ∃ i : Fin k, v.1 j = i.natAdd k := by
          generalize v.1 j = b
          change Fin (k + k) at b
          induction b using Fin.addCases with
          | left i => exact Or.inl ⟨i, rfl⟩
          | right i => exact Or.inr ⟨i, rfl⟩
        · exact absurd ((colour_struts_castAdd i).symm.trans
            ((congrArg (struts x y k).colour hi).symm.trans (v.2 j))) hxy
        · exact ⟨i, hi.symm⟩
      choose i hi using h
      exact ⟨⟨i, fun a b e ↦ v.1.injective
        ((hi a).symm.trans ((congrArg (Fin.natAdd k) e).trans (hi b)))⟩,
        Subtype.ext (Function.Embedding.ext hi)⟩⟩

variable {W : JacobiDiagram (Skeleton.circles 0) C₁} (σ : Fin W.numLegs ↪ Fin k)

/-- The `j`-th leg of `W` is glued to the end of colour `y` of its chosen strut. -/
theorem gluing_strutsTarget_inl (j : Fin W.numLegs) :
    gluing W (struts x y k) (strutsTarget σ) (.inl (legEnd j)) =
      .inr (strutsEnd k (.inr (σ j))) := rfl

/-- The ends of colour `x` of the struts are not glued. -/
theorem gluing_strutsTarget_left (i : Fin k) :
    gluing W (struts x y k) (strutsTarget σ) (.inr (strutsEnd k (.inl i))) =
      .inr (strutsEnd k (.inl i)) := by
  refine dif_neg ?_
  rintro ⟨j, hj⟩
  have h : k + (σ j : ℕ) = i := congrArg Fin.val hj
  omega

/-- The end of colour `y` of a strut that was not chosen is not glued. -/
theorem gluing_strutsTarget_right {i : Fin k} (hi : i ∉ Set.range σ) :
    gluing W (struts x y k) (strutsTarget σ) (.inr (strutsEnd k (.inr i))) =
      .inr (strutsEnd k (.inr i)) := by
  refine dif_neg ?_
  rintro ⟨j, hj⟩
  exact hi ⟨j, Fin.natAdd_injective _ _ hj⟩

/-- The struts that are not glued. -/
def restEquiv : Fin (k - W.numLegs) ≃ {i // i ∉ Set.range σ} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun i ↦ i ∉ Set.range σ) =
      (Finset.univ.map σ)ᶜ from Finset.ext fun i ↦ by simp, Finset.card_compl, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin])).symm

/-- An end of `W` as an unglued point: a leg as the other end of its strut. -/
def slideEnd : W.Ends → W.Ends ⊕ (struts x y k).Ends
  | .inr (.inr j) => .inr (strutsEnd k (.inl (σ j)))
  | a => .inl a

/-- An end of `W`, slid along its strut, is not glued. -/
theorem gluing_slideEnd (a : W.Ends) :
    gluing W (struts x y k) (strutsTarget σ) (slideEnd σ a) = slideEnd σ a := by
  rcases a with ⟨w, i⟩ | ⟨c, p⟩ | j
  · rfl
  · rfl
  · exact gluing_strutsTarget_left σ (σ j)

/-- A slid end is connected to the original one through the gluing. -/
theorem glueConn_slideEnd (a : W.Ends) :
    GlueConn (arcs W (struts x y k)) (gluing W (struts x y k) (strutsTarget σ)) (slideEnd σ a)
      (.inl a) := by
  rcases a with ⟨w, i⟩ | ⟨c, p⟩ | j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.refl
  · refine (GlueConn.step (y := Sum.inr (strutsEnd k (.inr (σ j)))) (Or.inl ?_)).trans
      (GlueConn.step (Or.inr ?_))
    · exact (congrArg Sum.inr (mate_struts (Sum.inl (σ j)))).symm
    · exact ((congrArg (gluing W (struts x y k) (strutsTarget σ))
        (gluing_strutsTarget_inl σ j).symm).trans (gluing_involutive _ _ _ _)).symm

/-- An unglued point for each end of the slid diagram beside the remaining struts. -/
def slidEnd : W.Ends ⊕ (Fin (k - W.numLegs) ⊕ Fin (k - W.numLegs)) →
    W.Ends ⊕ (struts x y k).Ends :=
  Sum.elim (slideEnd σ)
    fun b ↦ .inr (strutsEnd k (b.map (fun i ↦ (restEquiv σ i).1) fun i ↦ (restEquiv σ i).1))

/-- The unglued points of the slid diagram beside the remaining struts are distinct. -/
theorem slidEnd_injective : Function.Injective (slidEnd (x := x) (y := y) σ) := by
  have he : ∀ {p q : Fin k ⊕ Fin k}, (Sum.inr (strutsEnd k p) : W.Ends ⊕ (struts x y k).Ends) =
      .inr (strutsEnd k q) → p = q := fun h ↦ (strutsEnd_bijective k).1 (Sum.inr_injective h)
  have hl : ∀ {p q : Fin k},
      (Sum.inr (strutsEnd k (.inl p)) : W.Ends ⊕ (struts x y k).Ends) =
        .inr (strutsEnd k (.inl q)) → p = q := fun h ↦ Sum.inl_injective (he h)
  rintro ((v | ⟨c, p⟩ | j) | (i | i)) ((v' | ⟨c', p'⟩ | j') | (i' | i')) h
  all_goals first
    | exact c.elim (fun z ↦ z.elim0) fun z ↦ z.elim0
    | exact c'.elim (fun z ↦ z.elim0) fun z ↦ z.elim0
    | skip
  · exact congrArg Sum.inl (Sum.inl_injective h)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg (fun j ↦ Sum.inl (Sum.inr (Sum.inr j))) (σ.injective (hl h))
  · exact absurd ⟨j, hl h⟩ (restEquiv σ i').2
  · exact absurd (he h) Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact absurd ⟨j', (hl h).symm⟩ (restEquiv σ i).2
  · exact congrArg (fun i ↦ Sum.inr (Sum.inl i)) ((restEquiv σ).injective (Subtype.ext (hl h)))
  · exact absurd (he h) Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact absurd (he h) Sum.inr_ne_inl
  · exact absurd (he h) Sum.inr_ne_inl
  · exact congrArg (fun i ↦ Sum.inr (Sum.inr i))
      ((restEquiv σ).injective (Subtype.ext (Sum.inr_injective (he h))))

/-- The points of the slid diagram beside the remaining struts are not glued. -/
theorem gluing_slidEnd (b : W.Ends ⊕ (Fin (k - W.numLegs) ⊕ Fin (k - W.numLegs))) :
    gluing W (struts x y k) (strutsTarget σ) (slidEnd σ b) = slidEnd σ b := by
  rcases b with a | i | i
  · exact gluing_slideEnd σ a
  · exact gluing_strutsTarget_left σ _
  · exact gluing_strutsTarget_right σ (restEquiv σ i).2

/-- Every unglued point is an end of the slid diagram or of one of the remaining struts. -/
theorem exists_slidEnd (z : W.Ends ⊕ (struts x y k).Ends)
    (hz : gluing W (struts x y k) (strutsTarget σ) z = z) : ∃ b, slidEnd σ b = z := by
  rcases z with (v | ⟨c, p⟩ | j) | e
  · exact ⟨.inl (.inl v), rfl⟩
  · exact c.elim (fun z ↦ z.elim0) fun z ↦ z.elim0
  · rw [gluing_strutsTarget_inl] at hz
    exact nomatch hz
  · obtain ⟨i | i, rfl⟩ := (strutsEnd_bijective k).2 e
    · by_cases hi : i ∈ Set.range σ
      · obtain ⟨j, rfl⟩ := hi
        exact ⟨.inl (.inr (.inr j)), rfl⟩
      · exact ⟨.inr (.inl ((restEquiv σ).symm ⟨i, hi⟩)), by simp [slidEnd]⟩
    · by_cases hi : i ∈ Set.range σ
      · obtain ⟨j, rfl⟩ := hi
        rw [show gluing W (struts x y k) (strutsTarget σ) (.inr (strutsEnd k (.inr (σ j)))) =
          .inl (legEnd j) from gluing_legEnd_apply (strutsTarget σ) j] at hz
        exact nomatch hz
      · exact ⟨.inr (.inr ((restEquiv σ).symm ⟨i, hi⟩)), by simp [slidEnd]⟩

/-- `W` with all its legs coloured `x`, beside the struts that are left. -/
def slidDiagram (x y : C) (W : JacobiDiagram (Skeleton.circles 0) C₁) (k : ℕ) :
    JacobiDiagram (Skeleton.strands 0) C :=
  (W.recolour fun _ ↦ x : JacobiDiagram (Skeleton.strands 0) C).stack
    (struts x y (k - W.numLegs))

/-- The ends of the slid diagram beside the remaining struts. -/
def slidEquiv (x y : C) (W : JacobiDiagram (Skeleton.circles 0) C₁) (k : ℕ) :
    W.Ends ⊕ (Fin (k - W.numLegs) ⊕ Fin (k - W.numLegs)) ≃ (slidDiagram x y W k).Ends :=
  (Equiv.sumCongr (Equiv.refl W.Ends)
    (Equiv.ofBijective _ (strutsEnd_bijective (k - W.numLegs)))).trans
    (stackEquiv (W.recolour fun _ ↦ x) (struts x y (k - W.numLegs)))

/-- The mate in the slid diagram is the mate in `W` or the other end of the remaining strut. -/
theorem mate_slidEquiv (b : W.Ends ⊕ (Fin (k - W.numLegs) ⊕ Fin (k - W.numLegs))) :
    (slidDiagram x y W k).mate (slidEquiv x y W k b) =
      slidEquiv x y W k (b.map W.mate Sum.swap) := by
  refine (JacobiDiagram.mate_stack _ _ _).trans (congrArg (stackEnd _ _) ?_)
  rcases b with a | b
  · rfl
  · exact congrArg Sum.inr (mate_struts b)

/-- The slid diagram beside the remaining struts presents the gluing. -/
theorem presents_slid :
    Presents (arcs_involutive W (struts x y k))
      (gluing_involutive W (struts x y k) (strutsTarget σ)) (pairVertex W (struts x y k))
      (pairBoundary W (struts x y k)) (slidDiagram x y W k)
      (slidEnd σ ∘ (slidEquiv x y W k).symm) where
  injective := (slidEnd_injective σ).comp (Equiv.injective _)
  unglued a := gluing_slidEnd σ _
  exists_end z hz := by
    obtain ⟨b, rfl⟩ := exists_slidEnd σ z hz
    exact ⟨slidEquiv x y W k b, by simp⟩
  mate a := by
    obtain ⟨b, rfl⟩ := (slidEquiv x y W k).surjective a
    simp only [Function.comp_apply, mate_slidEquiv, Equiv.symm_apply_apply]
    refine (congrArg Subtype.val (glueEnd_eq_of_glueConn (arcs_involutive W (struts x y k))
      (gluing_involutive W (struts x y k) (strutsTarget σ)) (a := ⟨_, gluing_slidEnd σ b⟩)
      (b := ⟨_, gluing_slidEnd σ (b.map W.mate Sum.swap)⟩) ?_ ?_)).symm
    · intro e
      have h := slidEnd_injective σ (congrArg Subtype.val e :)
      rcases b with a | i | i
      · exact W.mate_ne a (Sum.inl_injective h)
      · exact nomatch Sum.inr_injective h
      · exact nomatch Sum.inr_injective h
    · rcases b with a | b
      · exact (glueConn_slideEnd σ a).trans ((GlueConn.step (Or.inl rfl)).trans
          (GlueConn.symm (arcs_involutive _ _) (gluing_involutive _ _ _)
            (glueConn_slideEnd σ (W.mate a))))
      · refine GlueConn.step (Or.inl ?_)
        refine Eq.trans ?_ (congrArg Sum.inr (mate_struts _)).symm
        rcases b with i | i <;> rfl
  vertex a b := by
    obtain ⟨p, rfl⟩ := (slidEquiv x y W k).surjective a
    obtain ⟨q, rfl⟩ := (slidEquiv x y W k).surjective b
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    refine Iff.trans ?_ (sameVertex_stackEnd _ _).symm
    constructor
    · intro h
      generalize hp : slidEnd σ p = u at h
      generalize hq : slidEnd σ q = v at h
      cases h with
      | inl h =>
        obtain ⟨w, i, j, rfl, rfl⟩ := h
        obtain rfl := slidEnd_injective σ (hp.trans
          (rfl : _ = slidEnd (x := x) (y := y) σ (.inl (vertexEnd w i))))
        obtain rfl := slidEnd_injective σ (hq.trans
          (rfl : _ = slidEnd (x := x) (y := y) σ (.inl (vertexEnd w j))))
        exact .inl ⟨w, i, j, rfl, rfl⟩
      | inr h =>
        obtain ⟨w, i, j, -, -⟩ := h
        exact w.elim0
    · intro h
      rcases p with p | p <;> rcases q with q | q <;> rcases h with ⟨w, i, j, hp, hq⟩ | ⟨w, _⟩
      · obtain rfl := hp
        obtain rfl := hq
        exact .inl ⟨w, i, j, rfl, rfl⟩
      all_goals exact w.elim0
  vertex_unglued u v h := by
    cases h with
    | inl h => obtain ⟨w, i, j, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | inr h => obtain ⟨w, i, j, -, -⟩ := h; exact w.elim0
  boundary a := by
    obtain ⟨p, rfl⟩ := (slidEquiv x y W k).surjective a
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    refine Iff.trans ?_ (isBoundary_stackEnd _).symm
    rcases p with (v | ⟨c, q⟩ | j) | b
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl

/-- Gluing the legs of a diagram without closed components onto struts is a gluing with legs. -/
theorem isGluingWithLegs_strutsTarget (hW : W.HasNoClosedComponent) :
    IsGluingWithLegs W (struts x y k) (strutsTarget σ) := by
  have hslid : (slidDiagram x y W k).HasNoClosedComponent :=
    HasNoClosedComponent.stack (D := W.recolour fun _ ↦ x) hW (hasNoClosedComponent_struts x y _)
  refine (isGluingWithLegs_iff _).2 ((presents_slid σ).glueReachesBoundary_iff.2 ⟨hslid, ?_⟩)
  have hW' : ∀ a : W.Ends, ∃ z, gluing W (struts x y k) (strutsTarget σ) z = z ∧
      GlueConn (arcs W (struts x y k)) (gluing W (struts x y k) (strutsTarget σ)) (.inl a) z :=
    fun a ↦ ⟨_, gluing_slideEnd σ a, GlueConn.symm (arcs_involutive _ _)
      (gluing_involutive _ _ _) (glueConn_slideEnd σ a)⟩
  rintro (a | e)
  · exact hW' a
  · obtain ⟨i | i, rfl⟩ := (strutsEnd_bijective k).2 e
    · exact ⟨_, gluing_strutsTarget_left σ i, Relation.ReflTransGen.refl⟩
    · exact ⟨_, gluing_strutsTarget_left σ i,
        GlueConn.step (Or.inl (congrArg Sum.inr (mate_struts (Sum.inr i))).symm)⟩

/-- Gluing `W` onto chosen struts gives `W` in the colour `x` beside the other struts. -/
theorem nonempty_iso_slid :
    Nonempty ((glueLegs W (struts x y k) (strutsTarget σ) :
      JacobiDiagram (Skeleton.circles 0) C).Iso
      (slidDiagram x y W k)) := by
  refine (presents_glueLegs (strutsTarget σ)).nonempty_iso (presents_slid σ) (Equiv.refl _) ?_
    (Sum.elim (fun _ ↦ none) (struts x y k).endColour) (fun _ ↦ rfl) ?_
  · intro w i
    change Fin (W.numVertices + 0) at w
    induction w using Fin.addCases with
    | left w =>
      refine Eq.trans ?_ (freeEnd_vertexEnd_castAdd (strutsTarget σ) w i).symm
      exact congrArg (slidEnd σ) ((slidEquiv x y W k).symm_apply_apply (.inl (vertexEnd w i)))
    | right w => exact w.elim0
  · intro j
    change Fin (W.numLegs + ((k - W.numLegs) + (k - W.numLegs))) at j
    induction j using Fin.addCases with
    | left j =>
      refine (congrArg (fun z ↦ Sum.elim (fun _ ↦ none) (struts x y k).endColour (slidEnd σ z))
        ((slidEquiv x y W k).symm_apply_apply (.inl (legEnd j)))).trans (congrArg some ?_)
      exact (colour_struts_castAdd (σ j)).trans
        (Fin.append_left (fun _ : Fin W.numLegs ↦ x) (struts x y _).colour j).symm
    | right j =>
      obtain ⟨b, rfl⟩ := (finSumFinEquiv (m := k - W.numLegs) (n := k - W.numLegs)).surjective j
      refine (congrArg (fun z ↦ Sum.elim (fun _ ↦ none) (struts x y k).endColour (slidEnd σ z))
        ((slidEquiv x y W k).symm_apply_apply (.inr b))).trans (congrArg some ?_)
      refine Eq.trans ?_ (Fin.append_right (fun _ : Fin W.numLegs ↦ x) (struts x y _).colour
        (finSumFinEquiv b)).symm
      rcases b with i | i
      · exact (colour_struts_castAdd _).trans (colour_struts_castAdd i).symm
      · exact (colour_struts_natAdd _).trans (colour_struts_natAdd i).symm

end JacobiDiagram

variable {x y} [DecidableEq C]

/-- An operator applied to the legs `y` of `k` struts from `x` to `y`. -/
theorem diagrammaticOperator_struts (hxy : x ≠ y) {W : JacobiDiagram (Skeleton.circles 0) C₁}
    (hW : W.HasNoClosedComponent) (k : ℕ) :
    (diagrammaticOperator R W y
        (JacobiModule.mk (struts x y k) (hasNoClosedComponent_struts x y k)) :
        StarredSpace R (Skeleton.strands 0) C) =
      (k.descFactorial W.numLegs : R) •
        ((JacobiModule.mk (W.recolour fun _ ↦ x) hW : StarredSpace R (Skeleton.strands 0) C) *
          JacobiModule.mk (struts x y (k - W.numLegs)) (hasNoClosedComponent_struts x y _)) := by
  refine (diagrammaticOperator_mk (R := R) (W := W) (y := y) (struts x y k)
    (hasNoClosedComponent_struts x y k)).trans ?_
  rw [gluingSum, ← (strutsTargetsEquiv hxy W).sum_comp]
  have hterm : ∀ σ : Fin W.numLegs ↪ Fin k,
      (gluingTerm R W (struts x y k) (strutsTargetsEquiv hxy W σ).1 :
        StarredSpace R (Skeleton.strands 0) C) =
      (JacobiModule.mk (W.recolour fun _ ↦ x) hW : StarredSpace R (Skeleton.strands 0) C) *
        JacobiModule.mk (struts x y (k - W.numLegs)) (hasNoClosedComponent_struts x y _) := by
    intro σ
    obtain ⟨e⟩ := nonempty_iso_slid (x := x) (y := y) σ
    refine (gluingTerm_of (isGluingWithLegs_strutsTarget σ hW)).trans ?_
    exact (JacobiModule.mk_eq_of_iso _ _ e).trans (JacobiSpace.mk_mul_mk _ _).symm
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

end Canon.FiniteType
