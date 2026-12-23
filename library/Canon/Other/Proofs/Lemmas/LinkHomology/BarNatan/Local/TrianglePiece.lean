import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.BigonPiece
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TrianglePoints
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.PlaceSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.TriangleRows

/-!
# The piece of a third move

A piece whose three crossings bound a triangle and the slid piece have homotopy equivalent
brackets. The equivalence and its inverse exchange rows into the two pieces that are indexed by
the states of the complex onto which both retract: renamings at the states without a circle, and
from the middle state also the saddle beside a disc on the small circle.

## Main definitions

* `Canon.VirtualTangleDiagram.IsSaddleDiscs`: a saddle beside discs, whatever the renamings.

## Main results

* `Canon.VirtualTangleDiagram.exists_trianglePiece_equiv`.
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

open CategoryTheory BarNatan UnorientedVirtualTangleDiagram Sum
open UnorientedVirtualTangleDiagram.Triangle (IsOut corners isOut_exit opened_corners)

variable {n : ℕ} {P Q : VirtualTangleDiagram n} {R : Type} [CommRing R]

/-- The saddle along the edge from `Bₛ` to `B₂` beside a disc on each circle of the target, for
any renamings of the circles of source and target. -/
def IsSaddleDiscs (hQ : Q.IsPlanar) (Bₛ B₂ : Finset (Fin Q.numCrossings)) {S : Smoothing n}
    {A : Finset (Fin Q.numCrossings)}
    (u : (⟨S⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hQ A⟩) : Prop :=
  ∀ (θ : S.Circle ≃ (stateSmoothing hQ Bₛ).Circle)
    (g : (stateSmoothing hQ B₂).Circle → (stateSmoothing hQ A).Circle),
    ∃ (f : Cobordism S (stateSmoothing hQ A)) (hf : f.IsUndotted),
      f.components = (sweepComponents hQ Bₛ B₂).map (ComponentData.map
          (atomMap (S := S) (T := stateSmoothing hQ A) θ.symm g id)) +
        (Finset.univ : Finset (stateSmoothing hQ A).Circle).val.map
          (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
      u = UndottedCob.ofCobordism f hf

/-- Without circles there is one renaming. -/
theorem relabelIso_hom_eq_of_isEmpty {S T : Smoothing n} [IsEmpty S.Circle]
    (θ θ' : S.Circle ≃ T.Circle) (hm hm' : T.matching = S.matching) :
    (UndottedCob.relabelIso (k := R) θ hm).hom = (UndottedCob.relabelIso θ' hm').hom := by
  obtain rfl : θ = θ' := Equiv.ext fun x => isEmptyElim x
  rfl

/-- A renaming, an edge and the birth of a circle are a saddle beside discs. -/
theorem isSaddleDiscs_relabel_comp_cup (hQ : Q.IsPlanar)
    {Bₛ B₂ A : Finset (Fin Q.numCrossings)} (h : Bₛ ⋖ B₂) {S : Smoothing n} [IsEmpty S.Circle]
    [IsEmpty (stateSmoothing hQ B₂).Circle] (θ₀ : S.Circle ≃ (stateSmoothing hQ Bₛ).Circle)
    (hm₀ : (stateSmoothing hQ Bₛ).matching = S.matching)
    (ψ : (stateSmoothing hQ A).Circle ≃ (stateSmoothing hQ B₂).Circle ⊕ Unit)
    (hψ : ((stateSmoothing hQ B₂).addCircles Unit).matching = (stateSmoothing hQ A).matching)
    {Bₛ' B₂' : Finset (Fin Q.numCrossings)} (hs : Bₛ' = Bₛ) (h₂ : B₂' = B₂) :
    IsSaddleDiscs hQ Bₛ' B₂' ((UndottedCob.relabelIso (k := R) θ₀ hm₀).hom ≫
      UndottedCob.ofCobordism (stateSaddle hQ h) (isUndotted_stateSaddle hQ h) ≫
      UndottedCob.cup R _ ≫ (UndottedCob.relabelIso (k := R)
        (T := (stateSmoothing hQ B₂).addCircles Unit) ψ hψ).inv) := by
  subst hs h₂
  intro θ g
  have h₁ := (UndottedCob.isUndotted_relabel θ₀ hm₀).comp (isUndotted_stateSaddle hQ h)
  have hc := h₁.comp (Cobordism.isUndotted_cupOn (stateSmoothing hQ B₂') Unit)
  refine ⟨(((Cobordism.relabel θ₀ hm₀).comp (stateSaddle hQ h)).comp
      (Cobordism.cupOn _ Unit)).comp
        (Cobordism.relabel (S := (stateSmoothing hQ B₂').addCircles Unit) ψ.symm hψ.symm),
    hc.comp (UndottedCob.isUndotted_relabel _ _), ?_, ?_⟩
  · rw [Cobordism.relabel_comp_cupOn_relabel_components]
    congr 1
    · refine Multiset.map_congr rfl fun p _ => ?_
      congr 1
      funext x
      rcases x with x | x | x
      · exact isEmptyElim (θ.symm x)
      · exact isEmptyElim x
      · rfl
    · rw [show (Finset.univ : Finset (stateSmoothing hQ A).Circle) =
          (Finset.univ : Finset Unit).map (Function.Embedding.inr.trans ψ.symm.toEmbedding) from
          (Finset.eq_univ_of_forall fun X => ?_).symm, Finset.map_val, Multiset.map_map]
      · exact Multiset.map_congr rfl fun u _ => rfl
      · obtain ⟨z, rfl⟩ := ψ.symm.surjective X
        rcases z with z | u
        · exact isEmptyElim z
        · exact Finset.mem_map.2 ⟨u, Finset.mem_univ _, rfl⟩
  · have gen : ∀ {V W X Y Z : UndottedCob R n} (a : V ⟶ W) (b : W ⟶ X) (c : X ⟶ Y) (d : Y ⟶ Z),
        a ≫ b ≫ c ≫ d = ((a ≫ b) ≫ c) ≫ d := fun a b c d => by simp only [Category.assoc]
    refine (gen _ _ _ _).trans ?_
    exact (congrArg (· ≫ _) ((congrArg (· ≫ _)
      (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel θ₀ hm₀)
        (isUndotted_stateSaddle hQ h))).trans
      (UndottedCob.ofCobordism_comp _ _ h₁ (Cobordism.isUndotted_cupOn _ _)))).trans
      (UndottedCob.ofCobordism_comp _ _ hc (UndottedCob.isUndotted_relabel _ _))

/-- A matrix that keeps the degree carries a row to a row, degree by degree. -/
theorem sum_layer_row {hP : P.IsPlanar} {hQ : Q.IsPlanar} {X : UndottedCob R n}
    {F : allStates R hP ⟶ allStates R hQ}
    (hF : Mat_.SupportedIn P.stateDegree Q.stateDegree 0 F)
    {u : ∀ A, X ⟶ (⟨stateSmoothing hP A⟩ : UndottedCob R n)}
    {u' : ∀ A, X ⟶ (⟨stateSmoothing hQ A⟩ : UndottedCob R n)}
    (h : ∀ A', ∑ A, u A ≫ F A A' = u' A') {r : ℤ} (b : Q.Layer r) :
    ∑ a : P.Layer r, u a.1 ≫ F a.1 b.1 = u' b.1 := by
  refine Eq.trans ((Finset.sum_subtype (Finset.univ.filter fun A => P.stateDegree A = r)
    (fun _ => Finset.mem_filter_univ _) fun A => u A ≫ F A b.1).symm.trans
      (Finset.sum_subset (Finset.subset_univ _) fun A _ hA => ?_)) (h b.1)
  rw [hF A b.1 fun e => hA (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    ((e.trans (add_zero _)).symm.trans b.2)⟩)]
  exact Limits.comp_zero

variable {O : Type} [Fintype O] [LinearOrder O] [IsEmpty O] {o : O ↪ Fin P.numCrossings}
  {o' : O ↪ Fin Q.numCrossings} {ε : Bool} {v : Fin 3 ↪ Fin P.numCrossings}
  {base : Fin 3 → Fin 4} {v' : Fin 3 ↪ Fin Q.numCrossings} {base' : Fin 3 → Fin 4}
  {F : P.Place ≃ Q.Place} {ρ : Fin P.numCrossings ≃ Fin Q.numCrossings}

omit [Fintype O] [LinearOrder O] [IsEmpty O] in
/-- With no crossing outside, a state of all crossings is its local state. -/
theorem joinState_empty (L : Finset (Fin P.numCrossings)) :
    P.joinState o L (∅ : Finset O) = L := by
  simp [UnorientedVirtualTangleDiagram.joinState]

section Matching

omit [IsEmpty O]

variable (hm : IsTriangleMove (D := P.toUnorientedVirtualTangleDiagram)
    (D' := Q.toUnorientedVirtualTangleDiagram) ε o o' v base v' base' F ρ)
  (hP : P.IsPlanar) (hQ : Q.IsPlanar)

include hm

/-- A state of the layer matches the ends as that with the first two corners exchanged. -/
theorem layer_matching_eq (q : Bool × Bool) :
    (stateSmoothing hQ (triangleState v' base' true q.swap)).matching =
      (stateSmoothing hP (triangleState v base true q)).matching := by
  simpa only [joinState_empty] using
    (hm.layerEquiv q).localMatch.matching_eq hP hQ (∅ : Finset O)

/-- The middle states match the ends alike. -/
theorem middle_matching_eq :
    (stateSmoothing hQ (triangleState v' base' false (true, false))).matching =
      (stateSmoothing hP (triangleState v base false (true, false))).matching := by
  simpa only [joinState_empty] using hm.middleEquiv.localMatch.matching_eq hP hQ (∅ : Finset O)

omit hQ in
/-- The state with the small circle matches the ends as the one that opens it. -/
theorem small_matching_eq :
    (stateSmoothing hP (triangleState v base false (false, true))).matching =
      (stateSmoothing hP (triangleState v base false (true, true))).matching := by
  have key := ((hm.isCuts.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).matching_eq hP hP
    (∅ : Finset O))
  simpa only [joinState_empty] using key.symm

end Matching

/-- A triangle and the slid one give pieces with homotopy equivalent brackets. The equivalence
carries the rows of the one inclusion to those of the other, and its inverse carries them back:
at a state of the layer the renamings, with the sign of the renumbering; at the middle state the
renamings and the saddles beside a disc on the small circle. -/
theorem exists_trianglePiece_equiv
    (hm : IsTriangleMove (D := P.toUnorientedVirtualTangleDiagram)
      (D' := Q.toUnorientedVirtualTangleDiagram) ε o o' v base v' base' F ρ)
    (hP : P.IsPlanar) (hQ : Q.IsPlanar) (hn : Q.numNegative = P.numNegative)
    (h2 : (base 2 : ℕ) % 2 = 0) (hfree : P.numFreeCircles = 0)
    (hrim : ∀ x, IsOut x → ∃ i, P.edge (cornerPlace ε v base x) = inr i)
    (hrim' : ∀ x, IsOut x → ∃ i, Q.edge (cornerPlace ε v' base' x) = inr i) :
    ∃ E : HomotopyEquiv (P.bracket R hP) (Q.bracket R hQ),
      IsHomogeneousMap 0 E.hom ∧ IsHomogeneousMap 0 E.inv ∧
      (∀ q S, S = triangleState v base true q →
        ∃ (ℓ : ∀ A, (⟨stateSmoothing hP S⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hP A⟩)
          (ℓ' : ∀ A, (⟨stateSmoothing hP S⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hQ A⟩),
          (∀ r (b : Q.Layer r), ∑ a : P.Layer r, ℓ a.1 ≫ (E.hom.f r a b :
            (⟨stateSmoothing hP a.1⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hQ b.1⟩) = ℓ' b.1) ∧
          (∀ r (a : P.Layer r), ∑ b : Q.Layer r, ℓ' b.1 ≫ (E.inv.f r b a :
            (⟨stateSmoothing hQ b.1⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hP a.1⟩) = ℓ a.1) ∧
          (∀ A, (A = S → ∀ θ hθ, ℓ A = (UndottedCob.relabelIso θ hθ).hom) ∧
            (A ≠ S → ℓ A = 0)) ∧
          ∀ A, (A = triangleState v' base' true q.swap → ∀ θ hθ, ℓ' A =
              ((-1) ^ invertedPairs ρ (triangleState v base true q) : R) •
                (UndottedCob.relabelIso θ hθ).hom) ∧
            (A ≠ triangleState v' base' true q.swap → ℓ' A = 0)) ∧
      ∀ S, S = triangleState v base false (true, false) →
        ∃ (ℓ : ∀ A, (⟨stateSmoothing hP S⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hP A⟩)
          (ℓ' : ∀ A, (⟨stateSmoothing hP S⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hQ A⟩),
          (∀ r (b : Q.Layer r), ∑ a : P.Layer r, ℓ a.1 ≫ (E.hom.f r a b :
            (⟨stateSmoothing hP a.1⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hQ b.1⟩) = ℓ' b.1) ∧
          (∀ r (a : P.Layer r), ∑ b : Q.Layer r, ℓ' b.1 ≫ (E.inv.f r b a :
            (⟨stateSmoothing hQ b.1⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hP a.1⟩) = ℓ a.1) ∧
          (∀ A, (A = S → ∀ θ hθ, ℓ A = (UndottedCob.relabelIso θ hθ).hom) ∧
            (A = triangleState v base false (false, true) →
              IsSaddleDiscs hP S (triangleState v base false (true, true)) (ℓ A)) ∧
            (A ≠ S → A ≠ triangleState v base false (false, true) → ℓ A = 0)) ∧
          ∀ A, (A = triangleState v' base' false (true, false) →
              ∀ θ hθ, ℓ' A = (UndottedCob.relabelIso θ hθ).hom) ∧
            (A = triangleState v' base' false (false, true) →
              IsSaddleDiscs hQ (triangleState v' base' false (true, false))
                (triangleState v' base' false (true, true)) (ℓ' A)) ∧
            (A ≠ triangleState v' base' false (true, false) →
              A ≠ triangleState v' base' false (false, true) → ℓ' A = 0) := by
  classical
  have h2' := hm.third.trans h2
  have hv := hm.slide.frame
  have hfree' : Q.numFreeCircles = 0 := hm.slide.numFreeCircles_eq.symm.trans hfree
  have hsign : ∀ L, blockSign o L (∅ : Finset O) = 0 := fun L => by simp [blockSign]
  have hsign' : ∀ L, blockSign o' L (∅ : Finset O) = 0 := fun L => by simp [blockSign]
  have hempty : ∀ i q, (∃ l, corners i q l = true) →
      IsEmpty (stateSmoothing hP
        (P.joinState o (triangleState v base i q) (∅ : Finset O))).Circle ∧
      IsEmpty (stateSmoothing hQ
        (Q.joinState o' (triangleState v' base' i q) (∅ : Finset O))).Circle := fun i q h => by
    rw [joinState_empty, joinState_empty]
    exact ⟨hv.isEmpty_circle hrim hfree hP (readsState_triangleState i q) (isOut_exit _ h),
      hm.slide.frame'.isEmpty_circle hrim' hfree' hQ (readsState_triangleState i q)
        (isOut_exit _ h)⟩
  obtain ⟨Z, dZ, deg, T, T', hdeg, ⟨hT, hT'⟩, X, Y, ⟨hX, hX'⟩, ⟨hY, hY'⟩, -⟩ :=
    exists_common_retraction_even (k := R) hm hP hQ hn h2
  obtain ⟨E, hE, hE', hentry, hentry'⟩ :=
    exists_homotopyEquiv_of_common_retraction hP hQ T T' hdeg.1 hdeg.2 hT hT'
  have hrow : ∀ {U : Mat_ (UndottedCob R n)} (W : U ⟶ Z) (B : U.ι),
      (∀ r (b : Q.Layer r), ∑ a : P.Layer r, (W ≫ T.g) B a.1 ≫ (E.hom.f r a b :
          (⟨stateSmoothing hP a.1⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hQ b.1⟩) =
        (W ≫ T'.g) B b.1) ∧
      ∀ r (a : P.Layer r), ∑ b : Q.Layer r, (W ≫ T'.g) B b.1 ≫ (E.inv.f r b a :
          (⟨stateSmoothing hQ b.1⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hP a.1⟩) =
        (W ≫ T.g) B a.1 := by
    intro U W B
    refine ⟨fun r b => ?_, fun r a => ?_⟩
    · refine (Finset.sum_congr rfl fun a _ => congrArg (_ ≫ ·) (hentry r a b)).trans
        (sum_layer_row (hdeg.1.1.comp hdeg.2.2 (add_zero 0)) (fun A' => ?_) b)
      refine (Mat_.comp_apply (W ≫ T.g) (T.f ≫ T'.g) B A').symm.trans ?_
      rw [Category.assoc, reassoc_of% T.g_f]
    · refine (Finset.sum_congr rfl fun b _ => congrArg (_ ≫ ·) (hentry' r b a)).trans
        (sum_layer_row (hdeg.2.1.comp hdeg.1.2 (add_zero 0)) (fun A' => ?_) a)
      refine (Mat_.comp_apply (W ≫ T'.g) (T'.f ≫ T.g) B A').symm.trans ?_
      rw [Category.assoc, reassoc_of% T'.g_f]
  have hbij := hm.bijective_triangleState (Equiv.refl Bool)
  have hbij' := hm.symm.bijective_triangleState (Equiv.refl Bool)
  refine ⟨E, hE, hE', fun q S hS => ?_, fun S hS => ?_⟩
  · obtain rfl : S = P.joinState o (triangleState v base true q) (∅ : Finset O) :=
      hS.trans (joinState_empty _).symm
    let Λ := layerStates o R hP (triangleState v base true)
    have := (hempty true q ⟨2, rfl⟩).1
    obtain ⟨hl, hl'⟩ := hrow (Λ.ι q ≫ X) (∅ : Finset O)
    refine ⟨_, _, hl, hl', fun A => ?_, fun A => ?_⟩
    · have hu : (Λ.ι q ≫ X) ≫ T.g = Mat_.diagonal (fun B : Finset O =>
          𝟙 (⟨stateSmoothing hP (P.joinState o (triangleState v base true q) B)⟩ :
            UndottedCob R n)) ≫ Λ.ι q ≫
          (layeredSplitting (L := fun j => triangleState v base j) R hP hbij).ι true := by
        rw [Category.assoc, hX]
        exact ((congrArg (· ≫ _) (Mat_.diagonal_id _)).trans (Category.id_comp _)).symm
      refine ⟨?_, fun hA => ?_⟩
      · rintro rfl θ hθ
        refine ((congrFun (congrFun hu _) _).trans (diagonal_comp_layer_ι
          (L := fun j => triangleState v base j) (q := q) hbij _ _ (hsign _))).trans ?_
        refine Eq.trans ?_ (relabelIso_hom_eq_of_isEmpty (Equiv.refl _) θ rfl hθ)
        exact (Subtype.ext (congrArg (localClass _) (Cobordism.relabel_refl _))).symm
      · exact (congrFun (congrFun hu _) _).trans (diagonal_comp_layer_ι_of_ne
          (L := fun j => triangleState v base j) (q := q) hbij _ _ (Ne.symm hA))
    · have hu : (Λ.ι q ≫ X) ≫ T'.g = (hm.layerIso hP hQ R q).hom ≫
          (layerStates o' R hQ (triangleState v' base' true)).ι q.swap ≫
          (layeredSplitting (L := fun j => triangleState v' base' j) R hQ hbij').ι true := by
        refine (Category.assoc _ _ _).trans ((congrArg (Λ.ι q ≫ ·) hX').trans ?_)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (Limits.Bicone.ι_comp_isoOfEquiv_hom _ _ _ _ q)).trans (Category.assoc _ _ _))
      rw [IsTriangleMove.layerIso, LocalMatch.signedIso_hom] at hu
      refine ⟨fun hA => ?_, fun hA => ?_⟩
      · obtain rfl : A = Q.joinState o' (triangleState v' base' true q.swap) (∅ : Finset O) :=
          hA.trans (joinState_empty _).symm
        intro θ hθ
        refine ((congrFun (congrFun hu _) _).trans (diagonal_comp_layer_ι
          (L := fun j => triangleState v' base' j) (q := q.swap) hbij' _ _ (hsign' _))).trans ?_
        exact congrArg (_ • ·) (relabelIso_hom_eq_of_isEmpty _ θ _ hθ)
      · exact (congrFun (congrFun hu _) _).trans (diagonal_comp_layer_ι_of_ne
          (L := fun j => triangleState v' base' j) (q := q.swap) hbij' _ _
          fun e => hA (e.symm.trans (joinState_empty _)))
  · obtain rfl : S = P.joinState o (triangleState v base false (true, false)) (∅ : Finset O) :=
      hS.trans (joinState_empty _).symm
    have := (hempty false (true, false) ⟨0, rfl⟩).1
    have hne : ∀ {T : VirtualTangleDiagram n} {e : O ↪ Fin T.numCrossings}
        {w : Fin 3 ↪ Fin T.numCrossings} {β : Fin 3 → Fin 4}, (β 0 : ℕ) % 2 = 0 →
        T.joinState e (triangleState w β false (true, false)) (∅ : Finset O) ≠
          T.joinState e (triangleState w β false (false, true)) (∅ : Finset O) := by
      intro T ι w β hb e
      rw [joinState_empty, joinState_empty] at e
      have h₀ : w 0 ∈ triangleState w β false (true, false) :=
        mem_triangleState.2 (by simp [corners, hb])
      rw [e, mem_triangleState] at h₀
      simp [corners, hb] at h₀
    obtain ⟨hl, hl'⟩ := hrow Y (∅ : Finset O)
    refine ⟨_, _, hl, hl', fun A => ?_, fun A => ?_⟩
    · have hu := (congrFun (congrFun (hY.trans (hm.squareInclusion_comp_eq hP h2
        ((layeredSplitting (L := fun j => triangleState v base j) R hP hbij).ι false)))
        (∅ : Finset O)) A).trans (Mat_.add_apply _ _ _ _)
      refine ⟨?_, fun hA => ?_, fun hA hA' => ?_⟩
      · rintro rfl θ hθ
        refine hu.trans ((congrArg₂ (· + ·) (diagonal_comp_layer_ι
          (L := fun j => triangleState v base j) (q := (true, false)) hbij _ _ (hsign _))
          (diagonal_comp_layer_ι_of_ne (L := fun j => triangleState v base j)
            (q := (false, true)) hbij _ _ (hne hm.first.1).symm)).trans
          ((add_zero _).trans ?_))
        refine Eq.trans ?_ (relabelIso_hom_eq_of_isEmpty (Equiv.refl _) θ rfl hθ)
        exact (Subtype.ext (congrArg (localClass _) (Cobordism.relabel_refl _))).symm
      · obtain rfl : A = P.joinState o (triangleState v base false (false, true)) (∅ : Finset O) :=
          hA.trans (joinState_empty _).symm
        rw [hu.trans ((congrArg₂ (· + ·) (diagonal_comp_layer_ι_of_ne
            (L := fun j => triangleState v base j) (q := (true, false)) hbij _ _ (hne hm.first.1))
          (diagonal_comp_layer_ι (L := fun j => triangleState v base j) (q := (false, true))
            hbij _ _ (hsign _))).trans (zero_add _))]
        have := (hempty false (true, true) ⟨0, rfl⟩).1
        have key := isSaddleDiscs_relabel_comp_cup (R := R) hP
          (joinState_covBy_of_local (hm.not_mem _ _) (hm.covBys_even h2).2.1.1 (∅ : Finset O))
          (Equiv.refl _) rfl
          ((hm.isCuts.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).circleEquiv hP hP ∅)
          ((hm.isCuts.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).matching_eq hP hP ∅)
          rfl (joinState_empty _).symm
        rwa [show (UndottedCob.relabelIso (k := R) (Equiv.refl _) rfl).hom = 𝟙 _ from
          Subtype.ext (congrArg (localClass _) (Cobordism.relabel_refl _)),
          Category.id_comp] at key
      · exact hu.trans ((congrArg₂ (· + ·) (diagonal_comp_layer_ι_of_ne
            (L := fun j => triangleState v base j) (q := (true, false)) hbij _ _ (Ne.symm hA))
          (diagonal_comp_layer_ι_of_ne (L := fun j => triangleState v base j) (q := (false, true))
            hbij _ _ fun e => hA' (e.symm.trans (joinState_empty _)))).trans (add_zero _))
    · have hY₁ := hY'
      rw [IsTriangleMove.middleIso, LocalMatch.signedIso_hom,
          hm.symm.squareInclusion_comp_eq hQ h2',
        Preadditive.comp_add, ← Category.assoc, ← Category.assoc (Mat_.diagonal _),
        Mat_.diagonal_comp_diagonal, Mat_.diagonal_comp_diagonal] at hY₁
      simp only [if_pos h2, pow_zero, one_smul, Category.comp_id] at hY₁
      have hu := (congrFun (congrFun hY₁ (∅ : Finset O)) A).trans (Mat_.add_apply _ _ _ _)
      refine ⟨fun hA => ?_, fun hA => ?_, fun hA hA' => ?_⟩
      · obtain rfl : A = Q.joinState o' (triangleState v' base' false (true, false))
          (∅ : Finset O) := hA.trans (joinState_empty _).symm
        intro θ hθ
        refine hu.trans ((congrArg₂ (· + ·) (diagonal_comp_layer_ι
          (L := fun j => triangleState v' base' j) (q := (true, false)) hbij' _ _ (hsign' _))
          (diagonal_comp_layer_ι_of_ne (L := fun j => triangleState v' base' j)
            (q := (false, true)) hbij' _ _ (hne hm.first.2).symm)).trans ((add_zero _).trans ?_))
        exact relabelIso_hom_eq_of_isEmpty _ θ _ hθ
      · obtain rfl : A = Q.joinState o' (triangleState v' base' false (false, true))
          (∅ : Finset O) := hA.trans (joinState_empty _).symm
        rw [hu.trans ((congrArg₂ (· + ·) (diagonal_comp_layer_ι_of_ne
            (L := fun j => triangleState v' base' j) (q := (true, false)) hbij' _ _
            (hne hm.first.2))
          (diagonal_comp_layer_ι (L := fun j => triangleState v' base' j) (q := (false, true))
            hbij' _ _ (hsign' _))).trans (zero_add _))]
        have := (hempty false (true, true) ⟨0, rfl⟩).2
        exact isSaddleDiscs_relabel_comp_cup (R := R) hQ
          (joinState_covBy_of_local (hm.symm.not_mem _ _) (hm.symm.covBys_even h2').2.1.1
            (∅ : Finset O)) _ _ _ _ (joinState_empty _).symm (joinState_empty _).symm
      · exact hu.trans ((congrArg₂ (· + ·) (diagonal_comp_layer_ι_of_ne
            (L := fun j => triangleState v' base' j) (q := (true, false)) hbij' _ _
            fun e => hA (e.symm.trans (joinState_empty _)))
          (diagonal_comp_layer_ι_of_ne (L := fun j => triangleState v' base' j)
            (q := (false, true)) hbij' _ _
            fun e => hA' (e.symm.trans (joinState_empty _)))).trans (add_zero _))

end Canon.VirtualTangleDiagram

end
