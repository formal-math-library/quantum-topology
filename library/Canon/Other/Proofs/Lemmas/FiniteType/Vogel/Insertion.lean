import Canon.Other.Proofs.FiniteType.Vogel.Lambda
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Slide
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.VertexFunction

/-!
# Insertion of antisymmetric elements does not depend on the vertex

For an element of Vogel's `Λ` the insertion at a vertex of a connected diagram without skeleton
does not depend on the vertex, and it respects isomorphisms, AS and IHX in that diagram. Two has to
be invertible.
-/

namespace Canon.FiniteType

open JacobiDiagram

variable {R : Type} [CommRing R] {C L : Type}

/-- The map of modules of diagrams given by an implication of stable predicates. -/
noncomputable def weaken {P Q : JacobiDiagram (Skeleton.circles 0) C → Prop}
    (hP : IsStablePredicate P) (h : ∀ D, P D → Q D) : JacobiModule R P →ₗ[R] JacobiModule R Q :=
  JacobiModule.lift (fun D ↦ JacobiModule.mk D.1 (h _ D.2)) <|
    linearCombination_relation_eq_zero hP _
      (fun D D' e ↦ JacobiModule.mk_eq_of_iso _ _ e)
      (by
        rintro ⟨D, hD⟩ ⟨_, hD'⟩ w rfl
        rw [JacobiModule.mk, JacobiModule.mk, ← map_add]
        refine JacobiModule.ofCombination_eq_zero ?_
        simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        exact Or.inl (Or.inl (Or.inr ⟨D, w, rfl⟩)))
      (by
        rintro ⟨D, hD⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ u i w j huw he rfl rfl
        rw [JacobiModule.mk, JacobiModule.mk, JacobiModule.mk, ← map_add, ← map_add]
        refine JacobiModule.ofCombination_eq_zero ?_
        simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        exact Or.inl (Or.inr ⟨D, u, i, w, j, huw, he, rfl⟩))

@[simp]
lemma weaken_mk {P Q : JacobiDiagram (Skeleton.circles 0) C → Prop} (hP : IsStablePredicate P)
    (h : ∀ D, P D → Q D) (D : JacobiDiagram (Skeleton.circles 0) C) (hD : P D) :
    weaken (R := R) hP h (JacobiModule.mk D hD) = JacobiModule.mk D (h D hD) :=
  JacobiModule.lift_mk _ _ _ _

/-- A module of diagrams with a stable predicate sits in the larger one. -/
lemma weaken_injective {P Q : JacobiDiagram (Skeleton.circles 0) C → Prop}
    (hP : IsStablePredicate P) (hQ : IsStablePredicate Q) (h : ∀ D, P D → Q D) :
    Function.Injective (weaken (R := R) hP h) := by
  classical
  let f : {D // Q D} → JacobiModule R P :=
    fun D ↦ if hD : P D.1 then JacobiModule.mk D.1 hD else 0
  have hf : ∀ r : {D // Q D} →₀ R, r.mapDomain Subtype.val ∈ jacobiRelations R →
      Finsupp.linearCombination R f r = 0 := by
    refine linearCombination_relation_eq_zero hQ f ?_ ?_ ?_
    · intro D D' e
      by_cases hD : P D.1
      · simp [f, hD, (hP.1 _ _ ⟨e⟩).1 hD, JacobiModule.mk_eq_of_iso hD ((hP.1 _ _ ⟨e⟩).1 hD) e]
      · simp [f, hD, mt (hP.1 _ _ ⟨e⟩).2 hD]
    · rintro ⟨D, hD'⟩ ⟨_, -⟩ w rfl
      by_cases hD : P D
      · simp only [f, hD, (hP.2.1 D w).2 hD, dite_true]
        rw [JacobiModule.mk, JacobiModule.mk, ← map_add]
        refine JacobiModule.ofCombination_eq_zero ?_
        simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        exact Or.inl (Or.inl (Or.inr ⟨D, w, rfl⟩))
      · simp [f, hD, mt (hP.2.1 D w).1 hD]
    · rintro ⟨D, hD'⟩ ⟨_, -⟩ ⟨_, -⟩ u i w j huw he rfl rfl
      obtain ⟨h₁, h₂⟩ := hP.2.2 D u i w j huw he
      by_cases hD : P D
      · simp only [f, hD, h₁.2 hD, h₂.2 hD, dite_true]
        rw [JacobiModule.mk, JacobiModule.mk, JacobiModule.mk, ← map_add, ← map_add]
        refine JacobiModule.ofCombination_eq_zero ?_
        simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        exact Or.inl (Or.inr ⟨D, u, i, w, j, huw, he, rfl⟩)
      · simp [f, hD, mt h₁.1 hD, mt h₂.1 hD]
  have key : ∀ x, JacobiModule.lift f hf (weaken (R := R) hP h x) = x := fun x ↦ by
    refine LinearMap.congr_fun (f := JacobiModule.lift f hf ∘ₗ weaken hP h) (g := LinearMap.id)
      (JacobiModule.linearMap_ext fun D hD ↦ ?_) x
    simp [f, hD]
  exact Function.LeftInverse.injective key

namespace JacobiDiagram

/-- The predicate of connected diagrams with legs in bijection with the colours. -/
abbrev IsConnectedLegged (D : JacobiDiagram (Skeleton.circles 0) C) : Prop :=
  D.IsConnected ∧ Function.Bijective D.colour

variable {D : JacobiDiagram (Skeleton.circles 0) C} {P : JacobiDiagram (Skeleton.circles 0) (Fin 3)}

/-- Inserting a connected diagram into a connected one gives a connected one. -/
theorem IsConnected.insert {X : Skeleton} {D : JacobiDiagram X C} (hD : D.IsConnected)
    (v : Fin D.numVertices) (hP : P.IsThreePointDiagram) : (D.insert v P hP).IsConnected := by
  set I := D.insert v P hP
  have inner : ∀ p q, I.Reach (D.insertEnd v P (.inr p)) (D.insertEnd v P (.inr q)) := by
    let g : P.Ends → I.Ends := fun a ↦ match a with
      | .inl q => D.insertEnd v P (.inr q)
      | .inr (.inl x) => x.1.elim Fin.elim0 Fin.elim0
      | .inr (.inr j) => D.insertEnd v P (.inr ((P.mate (legEnd j)).getLeft (hP.mate_legEnd j)))
    have hg : ∀ a b, P.Reach a b → I.Reach (g a) (g b) := by
      intro a b h
      induction h with
      | refl => exact .refl
      | @tail b c _ hbc ih =>
        refine ih.trans ?_
        rcases hbc with rfl | ⟨w, i, j, rfl, rfl⟩
        · rcases b with q | x | j
          · rcases hm : P.mate (.inl q) with q' | x | j
            · refine .single (Or.inl ?_)
              refine (D.mate_insert v hP (.inr q)).trans ?_
              simp [g, insertMate, hm]
              rfl
            · exact x.1.elim Fin.elim0 Fin.elim0
            · have : P.mate (legEnd j) = .inl q := by rw [legEnd, ← hm, mate_mate]
              simp only [g, this, Sum.getLeft_inl]
              exact .refl
          · exact x.1.elim Fin.elim0 Fin.elim0
          · obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 (hP.mate_legEnd j)
            simp only [g, hq, Sum.getLeft_inl]
            exact .refl
        · exact .single (Or.inr ⟨Fin.natAdd _ w, i, j, rfl, rfl⟩)
    exact fun p q ↦ hg (.inl p) (.inl q) (hP.1.2 _ _)
  let φ : D.Ends → I.Ends := fun a ↦ D.insertEnd v P (D.replaceEnd v hP a)
  have hφ : ∀ a b, D.Reach a b → I.Reach (φ a) (φ b) := by
    intro a b h
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      rcases hbc with rfl | ⟨w, i, j, rfl, rfl⟩
      · refine .single (Or.inl ?_)
        refine (D.mate_insert v hP _).trans ?_
        simp [φ, insertMate_replaceEnd]
        rfl
      · by_cases hw : w = v
        · simp only [φ, replaceEnd, vertexEnd, hw, dite_true]
          exact inner _ _
        · refine .single (Or.inr ⟨Fin.castAdd _ (D.keptVertex v w hw), i, j, ?_, ?_⟩) <;>
            simp [φ, replaceEnd, hw, insertEnd] <;> rfl
  have hroot : ∀ a, I.Reach (φ (vertexEnd v 0)) a := by
    intro a
    obtain ⟨b | q, rfl⟩ := (D.insertEnd_bijective v P).2 a
    · have := hφ (vertexEnd v 0) b (hD.2 _ _)
      simp only [φ, replaceEnd_coe] at this
      exact this
    · simp only [φ, replaceEnd, vertexEnd, dite_true]
      exact inner _ _
  exact ⟨⟨φ (vertexEnd v 0)⟩, fun a b ↦ (hroot a).symm.trans (hroot b)⟩

theorem IsConnectedLegged.insert (hD : D.IsConnectedLegged) (v : Fin D.numVertices)
    (hP : P.IsThreePointDiagram) : (D.insert v P hP).IsConnectedLegged :=
  ⟨hD.1.insert v hP, hD.2⟩

end JacobiDiagram

open LeggedGraph

variable (R) in
/-- A three-point combination as a combination of legged graphs. -/
noncomputable def threePointLegged : ThreePointSpace R →ₗ[R] LeggedSpace R (Fin 3) :=
  weaken isStablePredicate_isThreePointDiagram fun _ h ↦ h.2

lemma legsInternal_ofDiagram {P : JacobiDiagram (Skeleton.circles 0) (Fin 3)}
    (hP : P.IsThreePointDiagram) : LegsInternal (ofDiagram P hP.2) := by
  intro j
  obtain ⟨k, rfl⟩ := hP.2.2 j
  obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 (hP.mate_legEnd k)
  rw [← portEquiv_legEnd P hP.2 k, ofDiagram_mate, hq]
  rfl

lemma threePointLegged_mem (u : ThreePointSpace R) :
    threePointLegged R u ∈ internalSpan R (Fin 3) := by
  have : LinearMap.range (threePointLegged R) ≤ internalSpan R (Fin 3) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ : ∃ r, JacobiModule.ofCombination r = x := Submodule.Quotient.mk_surjective _ x
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add r s hr hs => simpa using add_mem hr hs
    | single P c =>
      have : Finsupp.single P c = c • Finsupp.single P 1 := by simp
      rw [this, map_smul, map_smul]
      refine Submodule.smul_mem _ c ?_
      rw [← JacobiModule.mk, show threePointLegged R (JacobiModule.mk P.1 P.2) =
        JacobiModule.mk P.1 P.2.2 from weaken_mk _ _ _ _]
      exact Submodule.subset_span ⟨_, ofDiagram P.1 P.2.2, legsInternal_ofDiagram P.2,
        cls_ofDiagram P.1 P.2.2⟩
  exact this ⟨u, rfl⟩

lemma ofDiagram_mapColour (P : JacobiDiagram (Skeleton.circles 0) (Fin 3))
    (hP : Function.Bijective P.colour) (σ : Equiv.Perm (Fin 3)) :
    ofDiagram (P.mapColour σ) (σ.bijective.comp hP) = (ofDiagram P hP).mapLegs σ := by
  have key : ∀ a, portEquiv (P.mapColour σ) (σ.bijective.comp hP) a =
      (Equiv.refl _).sumCongr σ (portEquiv P hP a) := by
    rintro (q | ⟨x, p⟩ | j)
    · rfl
    · exact x.elim Fin.elim0 Fin.elim0
    · rfl
  refine eq_of_mate fun p ↦ ?_
  obtain ⟨q, rfl⟩ := ((Equiv.refl (Fin P.numVertices × Fin 3)).sumCongr σ).surjective p
  obtain ⟨a, rfl⟩ := (portEquiv P hP).surjective q
  refine Eq.trans ?_ (map_mate ((Equiv.refl _).sumCongr σ) (ofDiagram P hP) _).symm
  refine (congrArg _ (key a).symm).trans ((ofDiagram_mate _ _ _).trans ?_)
  rw [ofDiagram_mate]
  exact key (P.mate a)

lemma threePointLegged_antisymmetric {u : ThreePointSpace R} (hu : u ∈ vogelSubmodule R) :
    IsAntisymmetric (threePointLegged R u) := by
  intro σ
  have h : mapLegsCls R σ ∘ₗ threePointLegged R = threePointLegged R ∘ₗ permutePoints R σ := by
    refine JacobiModule.linearMap_ext fun P hP ↦ ?_
    have h₁ : permutePoints R σ (JacobiModule.mk P hP) =
        JacobiModule.mk (P.mapColour σ) (hP.mapColour σ) := JacobiModule.lift_mk _ _ _ _
    have h₂ : ∀ (Q : JacobiDiagram (Skeleton.circles 0) (Fin 3)) (hQ : Q.IsThreePointDiagram),
        threePointLegged R (JacobiModule.mk Q hQ) = JacobiModule.mk Q hQ.2 :=
      fun Q hQ ↦ weaken_mk _ _ _ _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁, h₂, h₂, ← cls_ofDiagram P hP.2,
      mapLegsCls_cls, ← ofDiagram_mapColour]
    exact cls_ofDiagram _ _
  rw [← LinearMap.comp_apply, h, LinearMap.comp_apply, hu σ, map_smul]

section Translation

variable [Fintype L] (D : JacobiDiagram (Skeleton.circles 0) L) (hD : Function.Bijective D.colour)
  (v : Fin D.numVertices)

/-- The insertion of diagrams is the gluing of their pairings. -/
lemma cls_glue_eq_mk_insert (P : JacobiDiagram (Skeleton.circles 0) (Fin 3))
    (hP : P.IsThreePointDiagram) :
    cls R (glue (cutVertex (ofDiagram D hD) v) (ofDiagram P hP.2) (legsInternal_ofDiagram hP)) =
      JacobiModule.mk (D.insert v P hP) hD := by
  let I := D.insert v P hP
  have hσ : Function.Bijective (Sum.elim (fun x ↦ Fin.castAdd _ (D.keptVertex v x.1 x.2))
      (fun q ↦ Fin.natAdd _ q) :
        {x : Fin D.numVertices // x ≠ v} ⊕ Fin P.numVertices →
          Fin (D.numVertices - 1 + P.numVertices)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · rintro (⟨x, hx⟩ | q) (⟨y, hy⟩ | q') h <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd,
          keptVertex] at h
      · have := Fin.val_ne_of_ne hx; have := Fin.val_ne_of_ne hy
        congr 2
        ext
        split_ifs at h <;> omega
      · have := q'.2; have := x.2; have := v.2; have := Fin.val_ne_of_ne hx
        split_ifs at h <;> omega
      · have := q.2; have := y.2; have := v.2; have := Fin.val_ne_of_ne hy
        split_ifs at h <;> omega
      · congr 1
        ext
        omega
    · simp [Fintype.card_subtype_compl]
  set σ := Equiv.ofBijective _ hσ
  set φ : LeggedPort ({x : Fin D.numVertices // x ≠ v} ⊕ Fin P.numVertices) L ≃
      LeggedPort (Fin I.numVertices) L :=
    (σ.prodCongr (Equiv.refl (Fin 3))).sumCongr (Equiv.refl L)
  rw [← cls_ofDiagram (R := R) I hD]
  refine Eq.trans ?_ (congrArg (cls R) (eq_of_glue (cutVertex (ofDiagram D hD) v)
    (ofDiagram P hP.2) (legsInternal_ofDiagram hP) (ofDiagram I hD) φ ?_ ?_))
  · exact (cls_mapVertices _ σ).symm
  · have houter : ∀ a : D.Ends, φ (gluedOuter (ofDiagram P hP.2) (legsInternal_ofDiagram hP)
        (cutPorts v (portEquiv D hD a))) =
          portEquiv I hD (D.insertEnd v P (D.replaceEnd v hP a)) := by
      rintro (⟨x, i⟩ | ⟨x, p⟩ | j)
      · by_cases hx : x = v
        · subst hx
          have hq : (ofDiagram P hP.2).mate (.inr i) = .inl (P.threePointEnd hP i) := by
            have h := ofDiagram_mate P hP.2 (.inl (P.threePointEnd hP i))
            rw [mate_threePointEnd, portEquiv_legEnd, Fintype.rightInverse_bijInv hP.2 i,
              portEquiv_vertexEnd] at h
            rw [← h, (ofDiagram P hP.2).mate_mate]
          rw [portEquiv_vertexEnd, show cutPorts x
            (.inl (x, i) : LeggedPort (Fin D.numVertices) L) =
            .inr (.inl i) by simp [cutPorts], gluedOuter_leg _ _ hq]
          simp [φ, σ, replaceEnd, insertEnd, I]
          rfl
        · simp [φ, σ, cutPorts, gluedOuter, hx, replaceEnd, insertEnd]
          rfl
      · exact x.elim Fin.elim0 Fin.elim0
      · rfl
    intro y
    obtain ⟨p, rfl⟩ := (cutPorts v).surjective y
    obtain ⟨a, rfl⟩ := (portEquiv D hD).surjective p
    rw [show (cutVertex (ofDiagram D hD) v).mate (cutPorts v (portEquiv D hD a)) =
        cutPorts v ((ofDiagram D hD).mate (portEquiv D hD a)) from map_mate _ _ _,
      ofDiagram_mate, houter, houter]
    refine (ofDiagram_mate I hD _).trans (congrArg _ ?_)
    exact (D.mate_insert v hP _).trans (congrArg _ (insertMate_replaceEnd D v hP a))
  · intro q q' h
    have hq : P.mate (.inl q) = .inl q' := by
      apply (portEquiv P hP.2).injective
      rw [← ofDiagram_mate, portEquiv_vertexEnd, h, portEquiv_vertexEnd]
    refine (ofDiagram_mate I hD (D.insertEnd v P (.inr q))).trans
      (congrArg (portEquiv I hD) (?_ : _ = D.insertEnd v P (.inr q')))
    refine (D.mate_insert v hP _).trans (congrArg _ ?_)
    simp [insertMate, hq]

lemma weaken_insertion (hD' : D.IsConnectedLegged) (u : ThreePointSpace R) :
    weaken (R := R) isStablePredicate_connected_bijective (fun _ h ↦ h.2)
        (insertion (Q := IsConnectedLegged) D v (fun _ hP ↦ hD'.insert v hP) u) =
      insertCls R (ofDiagram D hD) v (threePointLegged R u) := by
  refine LinearMap.congr_fun
    (f := weaken (R := R) isStablePredicate_connected_bijective (fun _ h ↦ h.2) ∘ₗ
      insertion (Q := IsConnectedLegged) D v fun _ hP ↦ hD'.insert v hP)
    (g := insertCls R (ofDiagram D hD) v ∘ₗ threePointLegged R)
    (JacobiModule.linearMap_ext fun P hP ↦ ?_) u
  simp only [LinearMap.comp_apply, insertion_mk, weaken_mk, threePointLegged]
  rw [← cls_ofDiagram P hP.2, insertCls, glueCls_cls,
    glueValue_of_internal _ _ (legsInternal_ofDiagram hP), cls_glue_eq_mk_insert]

end Translation

section Independence

variable [Fintype L] [Invertible (2 : R)] {u : LeggedSpace R (Fin 3)}
  (hu : u ∈ internalSpan R (Fin 3)) (ha : IsAntisymmetric u)

include hu ha

omit hu [Invertible (2 : R)] in
lemma insertCls_atVertex_self {V : Type} [Fintype V] [DecidableEq V] (G : LeggedGraph V L) (v : V)
    (π : Equiv.Perm (Fin 3)) :
    insertCls R (G.rewire (atVertex v π)) v u =
      ((Equiv.Perm.sign π : ℤ) : R) • insertCls R G v u := by
  have hcut : cutVertex (G.rewire (atVertex v π)) v =
      (cutVertex G v).map ((Equiv.refl _).sumCongr (π.sumCongr (Equiv.refl L))) := by
    rw [cutVertex, cutVertex, LeggedGraph.rewire, map_map, map_map]
    congr 1
    refine Equiv.ext fun p ↦ ?_
    rcases p with ⟨y, i⟩ | l
    · by_cases hy : y = v <;> simp [cutPorts, atVertex, hy]
    · rfl
  have h : insertCls R (G.rewire (atVertex v π)) v ∘ₗ mapLegsCls R π = insertCls R G v := by
    refine hom_ext fun n P ↦ ?_
    rw [LinearMap.comp_apply, mapLegsCls_cls, insertCls, insertCls, glueCls_cls, glueCls_cls, hcut]
    by_cases hP : LegsInternal P
    · rw [glueValue_of_internal _ (P.mapLegs π) (hP.map (Equiv.refl _) π),
        glueValue_of_internal _ _ hP]
      refine (congrArg (cls R) (glue_map (cutVertex G v) P hP (Equiv.refl _) (Equiv.refl _) π
        (Equiv.refl L))).trans ?_
      congr 1
      refine Eq.trans ?_ (map_refl (glue (cutVertex G v) P hP))
      congr 1
      refine Equiv.ext fun p ↦ ?_
      rcases p with ⟨y | y, i⟩ | l <;> rfl
    · rw [glueValue_of_not_internal _ _ hP, glueValue_of_not_internal _ (P.mapLegs π)
        (mt (legsInternal_map_iff P (Equiv.refl _) π).1 hP)]
  have h' := LinearMap.congr_fun h u
  rw [LinearMap.comp_apply, ha π, map_smul] at h'
  rw [← h', smul_smul, ← Int.cast_mul, ← Units.val_mul]
  have : Equiv.Perm.sign π * Equiv.Perm.sign π = 1 := Int.units_mul_self _
  rw [this]
  simp

omit [Invertible (2 : R)] in
lemma insertCls_ihx {V : Type} [Fintype V] [DecidableEq V] (G : LeggedGraph V L) (v w : V)
    (hne : v ≠ w) (he : G.mate (.inl (v, 2)) = .inl (w, 0)) :
    insertCls R G v u + insertCls R (G.rewire (ihxPerm v w)) v u +
      insertCls R ((G.rewire (ihxPerm v w)).rewire (ihxPerm v w)) v u = 0 := by
  have hc2 : ihxPerm v w (v, 2) = (v, 2) := by
    simp [ihxPerm, Equiv.swap_apply_of_ne_of_ne, hne]
  have hc0 : ihxPerm v w (w, 0) = (w, 0) := by
    simp [ihxPerm, Equiv.swap_apply_of_ne_of_ne, hne.symm]
  set γ := extendPerm (finRotate 3)
  have hcj : ∀ j, ihxPerm v w (edgeEnd v w j) = edgeEnd v w (γ j) := by
    intro j
    have : γ 0 = 1 ∧ γ 1 = 2 ∧ γ 2 = 0 ∧ γ 3 = 3 := by decide
    fin_cases j <;>
      simp [ihxPerm, edgeEnd, this, Equiv.swap_apply_def, hne, hne.symm]
  set g := (Equiv.refl ({x : V // x ≠ v ∧ x ≠ w} × Fin 3)).sumCongr (γ.sumCongr (Equiv.refl L))
  have hport : ∀ x, restPort v w (g x) =
      (ihxPerm v w).sumCongr (Equiv.refl L) (restPort v w x) := by
    rintro (⟨⟨x, hx⟩, i⟩ | j | l)
    · simp [g, restPort, ihxPerm, Equiv.swap_apply_of_ne_of_ne, hx.1, hx.2]
    · simp [g, restPort, hcj]
    · rfl
  have step : ∀ G : LeggedGraph V L, G.mate (.inl (v, 2)) = .inl (w, 0) →
      (G.rewire (ihxPerm v w)).mate (.inl (v, 2)) = .inl (w, 0) ∧
        ∀ T : LeggedGraph {x : V // x ≠ v ∧ x ≠ w} (Fin 4 ⊕ L),
          (∀ x, restPort v w (T.mate x) = G.mate (restPort v w x)) →
            ∀ x, restPort v w ((T.map g).mate x) =
              (G.rewire (ihxPerm v w)).mate (restPort v w x) := by
    intro G he
    refine ⟨?_, fun T hT x ↦ ?_⟩
    · have := map_mate ((ihxPerm v w).sumCongr (Equiv.refl L)) G (.inl (v, 2))
      rw [he] at this
      simpa [LeggedGraph.rewire, hc2, hc0] using this
    · obtain ⟨x, rfl⟩ := g.surjective x
      rw [map_mate, hport, hT, hport, LeggedGraph.rewire, map_mate]
  obtain ⟨T, hT⟩ := exists_rest hne G he
  obtain ⟨he₁, ht₁⟩ := step G he
  obtain ⟨he₂, ht₂⟩ := step _ he₁
  rw [insertCls_eq_glueCls hne G he T hT u hu,
    insertCls_eq_glueCls hne _ he₁ _ (ht₁ T hT) u hu,
    insertCls_eq_glueCls hne _ he₂ _ (ht₂ _ (ht₁ T hT)) u hu]
  have hpull : ∀ (T : LeggedGraph {x : V // x ≠ v ∧ x ≠ w} (Fin 4 ⊕ L)) x,
      glueCls R (T.map g) (mapLegsCls R γ x) = glueCls R T x := by
    intro T x
    refine LinearMap.congr_fun (f := glueCls R (T.map g) ∘ₗ mapLegsCls R γ) (g := glueCls R T)
      (hom_ext fun n P ↦ ?_) x
    rw [LinearMap.comp_apply, mapLegsCls_cls, glueCls_cls, glueCls_cls]
    by_cases hP : LegsInternal P
    · rw [glueValue_of_internal _ (P.mapLegs γ) (hP.map (Equiv.refl _) γ),
        glueValue_of_internal _ _ hP]
      refine (congrArg (cls R) (glue_map T P hP (Equiv.refl _) (Equiv.refl _) γ
        (Equiv.refl L))).trans ?_
      congr 1
      refine Eq.trans ?_ (map_refl (glue T P hP))
      congr 1
      refine Equiv.ext fun p ↦ ?_
      rcases p with ⟨y | y, i⟩ | l <;> rfl
    · rw [glueValue_of_not_internal _ _ hP, glueValue_of_not_internal _ (P.mapLegs γ)
        (mt (legsInternal_map_iff P (Equiv.refl _) γ).1 hP)]
  set B := bracket R u
  have e₁ : glueCls R (T.map g) B = glueCls R T (mapLegsCls R (γ * γ) B) := by
    have h3 : (γ * γ).trans γ = Equiv.refl _ := by decide
    rw [← hpull T (mapLegsCls R (γ * γ) B), mapLegsCls_trans, h3, mapLegsCls_refl]
  have e₂ : glueCls R ((T.map g).map g) B = glueCls R T (mapLegsCls R γ B) := by
    have h3 : γ.trans (γ.trans γ) = Equiv.refl _ := by decide
    rw [← hpull T (mapLegsCls R γ B), ← hpull (T.map g), mapLegsCls_trans, mapLegsCls_trans, h3,
      mapLegsCls_refl]
  have hγγ : γ * γ = extendPerm (finRotate 3 * finRotate 3) := by decide
  rw [e₁, e₂, ← map_add, ← map_add, hγγ,
    show B + mapLegsCls R (extendPerm (finRotate 3 * finRotate 3)) B + mapLegsCls R γ B =
      B + mapLegsCls R γ B + mapLegsCls R (extendPerm (finRotate 3 * finRotate 3)) B by abel,
    bracket_cyclic u ha, map_zero]

/-- Insertion of `u` is a vertex function. -/
lemma isVertexFunction_insertCls :
    IsVertexFunction R fun n (G : LeggedGraph (Fin n) L) v ↦ insertCls R G v u where
  rotate σ r G v := cutVertex_rewire σ r G v u ha
  atVertex G v π := insertCls_atVertex_self ha G v π
  adjacent G _ _ hne he := insertCls_adjacent hne G he u hu ha
  ihx G v w hne he := insertCls_ihx hu ha G v w hne he

lemma insertCls_connected (D : JacobiDiagram (Skeleton.circles 0) L)
    (hD : D.IsConnectedLegged) (v w : Fin D.numVertices) :
    insertCls R (ofDiagram D hD.2) v u = insertCls R (ofDiagram D hD.2) w u :=
  (isVertexFunction_insertCls hu ha).eq_of_connected D hD.1 hD.2 v w

end Independence

section Descent

variable [Fintype L] [Invertible (2 : R)] {u : ThreePointSpace R}

lemma insertion_eq_insertion (hu : u ∈ vogelSubmodule R)
    (D : JacobiDiagram (Skeleton.circles 0) L) (hD : D.IsConnectedLegged)
    (v w : Fin D.numVertices) :
    insertion (Q := IsConnectedLegged) D v (fun _ hP ↦ hD.insert v hP) u =
      insertion (Q := IsConnectedLegged) D w (fun _ hP ↦ hD.insert w hP) u := by
  refine weaken_injective isStablePredicate_connected_bijective isStablePredicate_bijective
    (fun _ h ↦ h.2) ?_
  rw [weaken_insertion D hD.2 v hD, weaken_insertion D hD.2 w hD,
    insertCls_connected (threePointLegged_mem u) (threePointLegged_antisymmetric hu) D hD v w]

/-- Insertion of an element of `Λ` at a chosen vertex of each connected diagram respects the
relations between connected diagrams. -/
theorem linearCombination_insertion_eq_zero (hu : u ∈ vogelSubmodule R)
    (v : ∀ D : {D : JacobiDiagram (Skeleton.circles 0) L // D.IsConnectedLegged},
      Fin D.1.numVertices)
    (r : {D : JacobiDiagram (Skeleton.circles 0) L // D.IsConnectedLegged} →₀ R)
    (hr : r.mapDomain Subtype.val ∈ jacobiRelations R) :
    Finsupp.linearCombination R
      (fun D ↦ insertion (Q := IsConnectedLegged) D.1 (v D) (fun _ hP ↦ D.2.insert (v D) hP) u)
      r = 0 := by
  refine weaken_injective (R := R) (C := L) isStablePredicate_connected_bijective
    isStablePredicate_bijective (fun _ h ↦ h.2) ?_
  rw [Finsupp.apply_linearCombination, map_zero]
  have h : (weaken (R := R) isStablePredicate_connected_bijective fun _ h ↦ h.2) ∘
      (fun D : {D : JacobiDiagram (Skeleton.circles 0) L // D.IsConnectedLegged} ↦
        insertion (Q := IsConnectedLegged) D.1 (v D) (fun _ hP ↦ D.2.insert (v D) hP) u) =
      fun D ↦ insertCls R (ofDiagram D.1 D.2.2) (v D) (threePointLegged R u) :=
    funext fun D ↦ weaken_insertion D.1 D.2.2 (v D) D.2 u
  rw [h]
  exact (isVertexFunction_insertCls (threePointLegged_mem u)
    (threePointLegged_antisymmetric hu)).linearCombination_eq_zero v r hr

end Descent

end Canon.FiniteType
