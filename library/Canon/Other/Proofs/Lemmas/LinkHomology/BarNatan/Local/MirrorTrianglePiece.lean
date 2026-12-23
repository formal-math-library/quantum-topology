import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TrianglePiece

/-!
# The piece of a third move in the second configuration

If the third corner of the triangle of a piece is closed by the `1`-smoothing, the piece and the
slid one have homotopy equivalent brackets, and the equivalence and its inverse exchange columns
out of the two pieces: renamings at the states of the layer and at the middle one, and into the
middle state also the death of the small circle followed by the saddle. The signs are those of the
orders of the crossings.

## Main definitions

* `Canon.VirtualTangleDiagram.IsSaddleCaps`: a saddle beside caps, whatever the renamings.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.IsTriangleMove.comp_squareProjection_eq`;
* `Canon.VirtualTangleDiagram.exists_mirrorTrianglePiece_equiv`.
-/

noncomputable section

namespace CategoryTheory.Mat_

open Limits

/-- The columns of a map into a formal direct sum, restricted to one summand. -/
theorem comp_sigmaBicone_π_apply {C : Type*} [Category C] [Preadditive C] {κ : Type} [Fintype κ]
    [DecidableEq κ] (F : κ → Mat_ C) {M : Mat_ C} (G : M ⟶ (sigmaBicone F).pt) (a : κ)
    (i : M.ι) (j : (F a).ι) : (G ≫ (sigmaBicone F).π a) i j = G i ⟨a, j⟩ := by
  refine (comp_apply_of_unique_right G ((sigmaBicone F).π a) ⟨a, j⟩ fun z hz =>
    dif_neg (Ne.symm hz)).trans ?_
  refine (congrArg (G i ⟨a, j⟩ ≫ ·) (dif_pos rfl)).trans ?_
  exact (congrArg (G i ⟨a, j⟩ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)

end CategoryTheory.Mat_

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan CategoryTheory

section Columns

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {κ : Type} [Fintype κ] [DecidableEq κ] {k : Type*} [CommRing k]
  {hD : D.IsPlanar} {L : Bool → κ → Finset (Fin D.numCrossings)}
  (h : Function.Bijective fun x : (_ : Bool) × (_ : κ) × Finset O =>
    D.joinState o (L x.1 x.2.1) x.2.2) {j : Bool} {q : κ} {X : Finset O → UndottedCob k b}
  (φ : ∀ B, (⟨stateSmoothing hD (D.joinState o (L j q) B)⟩ : UndottedCob k b) ⟶ X B)
  (B : Finset O)

/-- The entry of a map out of one block of one layer at the state of that block. -/
theorem layer_π_comp_diagonal (hB : blockSign o (L j q) B = 0) :
    ((layeredSplitting k hD h).π j ≫ (layerStates o k hD (L j)).π q ≫ Mat_.diagonal φ)
      (D.joinState o (L j q) B) B = φ B := by
  rw [← Category.assoc]
  refine (Mat_.comp_diagonal φ _ _ _).trans ?_
  refine (congrArg (· ≫ φ B) ?_).trans (Category.id_comp (φ B))
  refine (Mat_.comp_sigmaBicone_π_apply _ ((layeredSplitting k hD h).π j) q _ B).trans ?_
  refine (dif_pos rfl).trans ?_
  simp only [negOnePowIso, hB, pow_zero]
  exact (congrArg (fun f => eqToHom _ ≫ f) (one_smul k _)).trans (Category.comp_id _)

/-- A map out of one block has no other entries. -/
theorem layer_π_comp_diagonal_of_ne {S : Finset (Fin D.numCrossings)}
    (hS : D.joinState o (L j q) B ≠ S) :
    ((layeredSplitting k hD h).π j ≫ (layerStates o k hD (L j)).π q ≫ Mat_.diagonal φ) S B = 0 := by
  rw [← Category.assoc]
  refine (Mat_.comp_diagonal φ _ _ _).trans ?_
  refine (congrArg (· ≫ φ B) ?_).trans Limits.zero_comp
  refine (Mat_.comp_sigmaBicone_π_apply _ ((layeredSplitting k hD h).π j) q _ B).trans ?_
  exact dif_neg hS

end Columns

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {σ : Finset (Fin D.numCrossings)} {σ' : Finset (Fin D'.numCrossings)} {k : Type*} [CommRing k] in
/-- The inverse of matched blocks with a sign. -/
theorem LocalMatch.signedIso_inv (M : LocalMatch D D' o o' σ σ' Empty) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (m : ℕ) :
    (M.signedIso hD hD' k m).inv =
      Mat_.diagonal fun B => ((-1) ^ m : k) • (M.iso₀ (k := k) hD hD' B).inv := by
  show Mat_.diagonal (fun B => (negOnePowIso _ m ≪≫ M.iso₀ hD hD' B).inv) = _
  simp

namespace IsTriangleMove

open Triangle

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4} {F : D.Place ≃ D'.Place}
  {ρ : Fin D.numCrossings ≃ Fin D'.numCrossings} {ε : Bool} {k : Type*} [CommRing k]
  (hm : IsTriangleMove ε o o' v base v' base' F ρ)

/-- The exponent of the sign of the death of the small circle followed by the saddle. -/
def capSaddleExponent (v : Fin 3 ↪ Fin D.numCrossings) : ℕ :=
  (({v 2} : Finset _).filter fun l => l < v 1).card +
    (({v 2} : Finset _).filter fun l => l < v 0).card + 1

include hm

/-- The projection to the middle state: itself, and the death of the small circle followed by the
saddle, with the sign of the orders of the corners. -/
theorem comp_squareProjection_eq (hD : D.IsPlanar) (h2 : (base 2 : ℕ) % 2 = 1)
    {N : Mat_ (UndottedCob k b)}
    (π : N ⟶ (layerStates o k hD (triangleState v base false)).pt) :
    π ≫ hm.squareProjection hD k =
      π ≫ (layerStates o k hD (triangleState v base false)).π (true, false) ≫
          Mat_.diagonal (fun B => 𝟙 (⟨stateSmoothing hD
            (D.joinState o (triangleState v base false (true, false)) B)⟩ : UndottedCob k b)) +
        π ≫ (layerStates o k hD (triangleState v base false)).π (false, true) ≫
          Mat_.diagonal fun B => ((-1) ^ capSaddleExponent v : k) •
            (((hm.isCuts.2.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).iso hD hD B).hom ≫
              UndottedCob.cap k _ ≫
                localSaddle k hD (hm.not_mem _ _) (hm.covBys_odd h2).2.1.1 B) := by
  obtain ⟨-, ⟨c, d⟩, -, -, -, eC⟩ := hm.covBys_odd h2
  rw [squareProjection, Preadditive.comp_sub,
    blockEntry_covBy hD (hm.not_mem _ _) (hm.not_mem _ _) c d, LocalMatch.capBlock,
    Mat_.diagonal_comp_diagonal, sub_eq_add_neg]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [show Mat_.diagonal (fun B => 𝟙 (⟨stateSmoothing hD
        (D.joinState o (triangleState v base false (true, false)) B)⟩ : UndottedCob k b)) = 𝟙 _
      from Mat_.diagonal_id _, Category.comp_id]
  · rw [← Preadditive.comp_neg, ← Preadditive.comp_neg]
    refine congrArg (fun G => π ≫ _ ≫ G) (neg_eq_iff_add_eq_zero.2 ((Mat_.diagonal_add _ _).trans
      ((congrArg Mat_.diagonal (funext fun B => ?_)).trans Mat_.diagonal_zero)))
    simp only [eC, Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add, Category.assoc]
    rw [← add_smul, show ((-1) ^ (B.card + (({v 2} : Finset _).filter fun l => l < v 0).card +
        (B.card + (({v 2} : Finset _).filter fun l => l < v 1).card)) : k) +
        (-1) ^ capSaddleExponent v = 0 from ?_, zero_smul]
    rw [show B.card + (({v 2} : Finset _).filter fun l => l < v 0).card +
        (B.card + (({v 2} : Finset _).filter fun l => l < v 1).card) =
      (B.card + B.card) + ((({v 2} : Finset _).filter fun l => l < v 1).card +
        (({v 2} : Finset _).filter fun l => l < v 0).card) by omega, pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, capSaddleExponent]
    simp only [pow_add, pow_one]
    ring

end IsTriangleMove

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.VirtualTangleDiagram

open CategoryTheory BarNatan UnorientedVirtualTangleDiagram Sum
open UnorientedVirtualTangleDiagram.Triangle (IsOut corners isOut_exit)
open IsTriangleMove (capSaddleExponent)

variable {n : ℕ} {P Q : VirtualTangleDiagram n} {R : Type} [CommRing R]

/-- The upside-down form of a saddle beside discs: caps on the circles of the source, and the
saddle along the edge from `B₂` up to `Bₛ`, for any renamings of the circles. -/
def IsSaddleCaps (hQ : Q.IsPlanar) (Bₛ B₂ : Finset (Fin Q.numCrossings)) {S : Smoothing n}
    {A : Finset (Fin Q.numCrossings)}
    (u : (⟨stateSmoothing hQ A⟩ : UndottedCob R n) ⟶ ⟨S⟩) : Prop :=
  ∀ (θ : S.Circle ≃ (stateSmoothing hQ Bₛ).Circle)
    (g : (stateSmoothing hQ B₂).Circle → (stateSmoothing hQ A).Circle),
    ∃ (f : Cobordism S (stateSmoothing hQ A)) (hf : f.flip.IsUndotted),
      f.components = ((sweepComponents hQ B₂ Bₛ).map (ComponentData.map flipAtom)).map
          (ComponentData.map (atomMap (S := S) (T := stateSmoothing hQ A) θ.symm g id)) +
        (Finset.univ : Finset (stateSmoothing hQ A).Circle).val.map
          (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
      u = UndottedCob.ofCobordism f.flip hf

/-- The death of a circle, an edge and a renaming back are a saddle beside caps. -/
theorem isSaddleCaps_cap_comp (hQ : Q.IsPlanar)
    {Bₛ B₂ A : Finset (Fin Q.numCrossings)} (h : B₂ ⋖ Bₛ) {S : Smoothing n} [IsEmpty S.Circle]
    [IsEmpty (stateSmoothing hQ B₂).Circle] (θ₀ : S.Circle ≃ (stateSmoothing hQ Bₛ).Circle)
    (hm₀ : (stateSmoothing hQ Bₛ).matching = S.matching)
    (ψ : (stateSmoothing hQ A).Circle ≃ (stateSmoothing hQ B₂).Circle ⊕ Unit)
    (hψ : ((stateSmoothing hQ B₂).addCircles Unit).matching = (stateSmoothing hQ A).matching)
    {Bₛ' B₂' : Finset (Fin Q.numCrossings)} (hs : Bₛ' = Bₛ) (h₂ : B₂' = B₂) :
    IsSaddleCaps hQ Bₛ' B₂' ((UndottedCob.relabelIso (k := R)
        (T := (stateSmoothing hQ B₂).addCircles Unit) ψ hψ).hom ≫ UndottedCob.cap R _ ≫
      UndottedCob.ofCobordism (stateSaddle hQ h) (isUndotted_stateSaddle hQ h) ≫
        (UndottedCob.relabelIso (k := R) θ₀ hm₀).inv) := by
  subst hs h₂
  intro θ g
  let f : Cobordism S (stateSmoothing hQ A) :=
    (((Cobordism.relabel θ₀ hm₀).comp (stateSaddle hQ h).flip).comp
      (Cobordism.cupOn _ Unit)).comp
        (Cobordism.relabel (S := (stateSmoothing hQ B₂').addCircles Unit) ψ.symm hψ.symm)
  have hflip : f.flip = (((Cobordism.relabel (T := (stateSmoothing hQ B₂').addCircles Unit)
      ψ hψ).comp (Cobordism.capOff _ Unit)).comp (stateSaddle hQ h)).comp
        (Cobordism.relabel θ₀.symm hm₀.symm) := by
    simp only [f, Cobordism.flip_comp, Cobordism.flip_relabel, Cobordism.flip_flip,
      Cobordism.assoc, Equiv.symm_symm]
  have h₁ := (UndottedCob.isUndotted_relabel (T := (stateSmoothing hQ B₂').addCircles Unit)
    ψ hψ).comp (Cobordism.isUndotted_capOff (stateSmoothing hQ B₂') Unit)
  have hc := h₁.comp (isUndotted_stateSaddle hQ h)
  have hu := hc.comp (UndottedCob.isUndotted_relabel θ₀.symm hm₀.symm)
  refine ⟨f, hflip ▸ hu, ?_, ?_⟩
  · refine (Cobordism.relabel_comp_cupOn_relabel_components _ _ _ _ _).trans ?_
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
    refine ((congrArg (· ≫ _) ((congrArg (· ≫ _)
      (UndottedCob.ofCobordism_comp _ _
        (UndottedCob.isUndotted_relabel (T := (stateSmoothing hQ B₂').addCircles Unit) ψ hψ)
        (Cobordism.isUndotted_capOff _ _))).trans
      (UndottedCob.ofCobordism_comp _ _ h₁ (isUndotted_stateSaddle hQ h)))).trans
      (UndottedCob.ofCobordism_comp _ _ hc (UndottedCob.isUndotted_relabel _ _))).trans ?_
    exact Subtype.ext (congrArg (localClass _) hflip.symm)

/-- A matrix that keeps the degree carries a column to a column, degree by degree. -/
theorem sum_layer_col {hP : P.IsPlanar} {hQ : Q.IsPlanar} {X : UndottedCob R n}
    {F : allStates R hP ⟶ allStates R hQ}
    (hF : Mat_.SupportedIn P.stateDegree Q.stateDegree 0 F)
    {u : ∀ A, (⟨stateSmoothing hQ A⟩ : UndottedCob R n) ⟶ X}
    {u' : ∀ A, (⟨stateSmoothing hP A⟩ : UndottedCob R n) ⟶ X}
    (h : ∀ A, ∑ A', F A A' ≫ u A' = u' A) {r : ℤ} (a : P.Layer r) :
    ∑ b : Q.Layer r, F a.1 b.1 ≫ u b.1 = u' a.1 := by
  refine Eq.trans ((Finset.sum_subtype (Finset.univ.filter fun A => Q.stateDegree A = r)
    (fun _ => Finset.mem_filter_univ _) fun A => F a.1 A ≫ u A).symm.trans
      (Finset.sum_subset (Finset.subset_univ _) fun A _ hA => ?_)) (h a.1)
  rw [hF a.1 A fun e => hA (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    e.trans ((add_zero _).trans a.2)⟩)]
  exact Limits.zero_comp

variable {O : Type} [Fintype O] [LinearOrder O] [IsEmpty O] {o : O ↪ Fin P.numCrossings}
  {o' : O ↪ Fin Q.numCrossings} {ε : Bool} {v : Fin 3 ↪ Fin P.numCrossings}
  {base : Fin 3 → Fin 4} {v' : Fin 3 ↪ Fin Q.numCrossings} {base' : Fin 3 → Fin 4}
  {F : P.Place ≃ Q.Place} {ρ : Fin P.numCrossings ≃ Fin Q.numCrossings}

omit [IsEmpty O] in
/-- The state with the small circle matches the ends as the one that opens it at the second
corner. -/
theorem small_matching_eq_second
    (hm : IsTriangleMove (D := P.toUnorientedVirtualTangleDiagram)
      (D' := Q.toUnorientedVirtualTangleDiagram) ε o o' v base v' base' F ρ) (hP : P.IsPlanar) :
    (stateSmoothing hP (triangleState v base false (false, true))).matching =
      (stateSmoothing hP (triangleState v base false (false, false))).matching := by
  have key := ((hm.isCuts.2.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).matching_eq hP hP
    (∅ : Finset O))
  simpa only [joinState_empty] using key.symm

/-- A triangle whose third corner is closed by the `1`-smoothing and the slid one give pieces with
homotopy equivalent brackets. The equivalence carries the columns of the one projection back to
those of the other, and so does its inverse: at a state of the layer the renamings, with the sign
of the renumbering; at the middle state the renamings and the death of the small circle followed
by the saddle, with the signs of the orders of the corners. -/
theorem exists_mirrorTrianglePiece_equiv
    (hm : IsTriangleMove (D := P.toUnorientedVirtualTangleDiagram)
      (D' := Q.toUnorientedVirtualTangleDiagram) ε o o' v base v' base' F ρ)
    (hP : P.IsPlanar) (hQ : Q.IsPlanar) (hn : Q.numNegative = P.numNegative)
    (h2 : (base 2 : ℕ) % 2 = 1) (hfree : P.numFreeCircles = 0)
    (hrim : ∀ x, IsOut x → ∃ i, P.edge (cornerPlace ε v base x) = inr i)
    (hrim' : ∀ x, IsOut x → ∃ i, Q.edge (cornerPlace ε v' base' x) = inr i) :
    ∃ E : HomotopyEquiv (P.bracket R hP) (Q.bracket R hQ),
      IsHomogeneousMap 0 E.hom ∧ IsHomogeneousMap 0 E.inv ∧
      (∀ q S, S = triangleState v base true q →
        ∃ (ℓ : ∀ A, (⟨stateSmoothing hP A⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hP S⟩)
          (ℓ' : ∀ A, (⟨stateSmoothing hQ A⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hP S⟩),
          (∀ r (a : P.Layer r), ∑ b : Q.Layer r, (E.hom.f r a b :
            (⟨stateSmoothing hP a.1⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hQ b.1⟩) ≫ ℓ' b.1 =
              ℓ a.1) ∧
          (∀ r (b : Q.Layer r), ∑ a : P.Layer r, (E.inv.f r b a :
            (⟨stateSmoothing hQ b.1⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hP a.1⟩) ≫ ℓ a.1 =
              ℓ' b.1) ∧
          (∀ A, (A = S → ∀ θ hθ, ℓ A = (UndottedCob.relabelIso θ hθ).inv) ∧
            (A ≠ S → ℓ A = 0)) ∧
          ∀ A, (A = triangleState v' base' true q.swap → ∀ θ hθ, ℓ' A =
              ((-1) ^ invertedPairs ρ (triangleState v base true q) : R) •
                (UndottedCob.relabelIso θ hθ).inv) ∧
            (A ≠ triangleState v' base' true q.swap → ℓ' A = 0)) ∧
      ∀ S, S = triangleState v base false (true, false) →
        ∃ (ℓ : ∀ A, (⟨stateSmoothing hP A⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hP S⟩)
          (ℓ' : ∀ A, (⟨stateSmoothing hQ A⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hP S⟩),
          (∀ r (a : P.Layer r), ∑ b : Q.Layer r, (E.hom.f r a b :
            (⟨stateSmoothing hP a.1⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hQ b.1⟩) ≫ ℓ' b.1 =
              ℓ a.1) ∧
          (∀ r (b : Q.Layer r), ∑ a : P.Layer r, (E.inv.f r b a :
            (⟨stateSmoothing hQ b.1⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hP a.1⟩) ≫ ℓ a.1 =
              ℓ' b.1) ∧
          (∀ A, (A = S → ∀ θ hθ, ℓ A = (UndottedCob.relabelIso θ hθ).inv) ∧
            (A = triangleState v base false (false, true) →
              ∃ u, IsSaddleCaps hP S (triangleState v base false (false, false)) u ∧
                ℓ A = ((-1) ^ capSaddleExponent v : R) • u) ∧
            (A ≠ S → A ≠ triangleState v base false (false, true) → ℓ A = 0)) ∧
          ∀ A, (A = triangleState v' base' false (true, false) →
              ∀ θ hθ, ℓ' A =
                ((-1) ^ ((({v 0} : Finset _).filter fun l => l < v 2).card +
                  (({v' 2} : Finset _).filter fun l => l < v' 0).card) : R) •
                    (UndottedCob.relabelIso θ hθ).inv) ∧
            (A = triangleState v' base' false (false, true) →
              ∃ u, IsSaddleCaps hQ (triangleState v' base' false (true, false))
                  (triangleState v' base' false (false, false)) u ∧
                ℓ' A = ((-1) ^ (capSaddleExponent v' +
                  ((({v 0} : Finset _).filter fun l => l < v 2).card +
                    (({v' 2} : Finset _).filter fun l => l < v' 0).card)) : R) • u) ∧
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
    exists_common_retraction_odd (k := R) hm hP hQ hn h2
  obtain ⟨E, hE, hE', hentry, hentry'⟩ :=
    exists_homotopyEquiv_of_common_retraction hP hQ T T' hdeg.1 hdeg.2 hT hT'
  have hcol : ∀ {U : Mat_ (UndottedCob R n)} (W : Z ⟶ U) (B : U.ι),
      (∀ r (a : P.Layer r), ∑ b : Q.Layer r, (E.hom.f r a b :
          (⟨stateSmoothing hP a.1⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hQ b.1⟩) ≫
        (T'.f ≫ W) b.1 B = (T.f ≫ W) a.1 B) ∧
      ∀ r (b : Q.Layer r), ∑ a : P.Layer r, (E.inv.f r b a :
          (⟨stateSmoothing hQ b.1⟩ : UndottedCob R n) ⟶ ⟨stateSmoothing hP a.1⟩) ≫
        (T.f ≫ W) a.1 B = (T'.f ≫ W) b.1 B := by
    intro U W B
    refine ⟨fun r a => ?_, fun r b => ?_⟩
    · refine (Finset.sum_congr rfl fun b _ => congrArg (· ≫ (T'.f ≫ W) b.1 B) (hentry r a b)).trans
        (sum_layer_col (u := fun A => (T'.f ≫ W) A B) (u' := fun A => (T.f ≫ W) A B)
          (hdeg.1.1.comp hdeg.2.2 (add_zero 0)) (fun A => ?_) a)
      refine (Mat_.comp_apply (T.f ≫ T'.g) (T'.f ≫ W) A B).symm.trans ?_
      rw [Category.assoc, reassoc_of% T'.g_f]
    · refine (Finset.sum_congr rfl fun a _ => congrArg (· ≫ (T.f ≫ W) a.1 B) (hentry' r b a)).trans
        (sum_layer_col (u := fun A => (T.f ≫ W) A B) (u' := fun A => (T'.f ≫ W) A B)
          (hdeg.2.1.comp hdeg.1.2 (add_zero 0)) (fun A => ?_) b)
      refine (Mat_.comp_apply (T'.f ≫ T.g) (T.f ≫ W) A B).symm.trans ?_
      rw [Category.assoc, reassoc_of% T.g_f]
  have hbij := hm.bijective_triangleState (Equiv.swap false true)
  have hbij' := hm.symm.bijective_triangleState (Equiv.swap false true)
  let L : Bool → Bool × Bool → Finset (Fin P.numCrossings) := fun j =>
    triangleState v base (Equiv.swap false true j)
  let L' : Bool → Bool × Bool → Finset (Fin Q.numCrossings) := fun j =>
    triangleState v' base' (Equiv.swap false true j)
  have hid : ∀ (S : Finset (Fin P.numCrossings)) [IsEmpty (stateSmoothing hP S).Circle]
      (θ : (stateSmoothing hP S).Circle ≃ (stateSmoothing hP S).Circle)
      (hθ : (stateSmoothing hP S).matching = (stateSmoothing hP S).matching),
      𝟙 (⟨stateSmoothing hP S⟩ : UndottedCob R n) = (UndottedCob.relabelIso θ hθ).inv := by
    intro S _ θ hθ
    refine Eq.trans ?_ (relabelIso_hom_eq_of_isEmpty (Equiv.refl _) θ.symm rfl hθ.symm)
    exact (Subtype.ext (congrArg (localClass _) (Cobordism.relabel_refl _))).symm
  refine ⟨E, hE, hE', fun q S hS => ?_, fun S hS => ?_⟩
  · obtain rfl : S = P.joinState o (triangleState v base true q) (∅ : Finset O) :=
      hS.trans (joinState_empty _).symm
    let Λ := layerStates o R hP (triangleState v base true)
    let Λ' := layerStates o' R hQ (triangleState v' base' true)
    have := (hempty true q ⟨2, rfl⟩).1
    obtain ⟨hl, hl'⟩ := hcol (X ≫ Λ.π q) (∅ : Finset O)
    refine ⟨fun A => (T.f ≫ X ≫ Λ.π q) A (∅ : Finset O),
      fun A => (T'.f ≫ X ≫ Λ.π q) A (∅ : Finset O), hl, hl', fun A => ?_, fun A => ?_⟩
    · have hu : T.f ≫ X ≫ Λ.π q =
          (layeredSplitting (L := L) R hP hbij).π false ≫ Λ.π q ≫
            Mat_.diagonal (fun B : Finset O =>
              𝟙 (⟨stateSmoothing hP (P.joinState o (triangleState v base true q) B)⟩ :
                UndottedCob R n)) := by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Λ.π q) hX).trans ?_)
        exact congrArg ((layeredSplitting (L := L) R hP hbij).π false ≫ ·)
          ((congrArg (Λ.π q ≫ ·) (Mat_.diagonal_id _)).trans (Category.comp_id _)).symm
      refine ⟨?_, fun hA => ?_⟩
      · rintro rfl θ hθ
        exact ((congrFun (congrFun hu _) _).trans (layer_π_comp_diagonal
          (L := L) (j := false) (q := q) hbij _ _ (hsign _))).trans (hid _ θ hθ)
      · exact (congrFun (congrFun hu _) _).trans (layer_π_comp_diagonal_of_ne
          (L := L) (j := false) (q := q) hbij _ _ (Ne.symm hA))
    · have hu : T'.f ≫ X ≫ Λ.π q =
          (layeredSplitting (L := L') R hQ hbij').π false ≫ Λ'.π q.swap ≫
            (hm.layerIso hP hQ R q).inv := by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Λ.π q) hX').trans ?_)
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2 ?_))
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine Eq.trans ?_ (congrArg (fun G => G ≫ (hm.layerIso hP hQ R q).inv)
          (Limits.Bicone.isoOfEquiv_hom_comp_π _ _ _ _ q)).symm
        exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (hm.layerIso hP hQ R q).hom_inv_id).trans (Category.comp_id _))).symm
      rw [IsTriangleMove.layerIso, LocalMatch.signedIso_inv] at hu
      refine ⟨fun hA => ?_, fun hA => ?_⟩
      · obtain rfl : A = Q.joinState o' (triangleState v' base' true q.swap) (∅ : Finset O) :=
          hA.trans (joinState_empty _).symm
        intro θ hθ
        have := (hempty true q.swap ⟨2, rfl⟩).2
        refine ((congrFun (congrFun hu _) _).trans (layer_π_comp_diagonal
          (L := L') (j := false) (q := q.swap) hbij' _ _ (hsign' _))).trans ?_
        exact congrArg (_ • ·) (relabelIso_hom_eq_of_isEmpty _ θ.symm _ hθ.symm)
      · exact (congrFun (congrFun hu _) _).trans (layer_π_comp_diagonal_of_ne
          (L := L') (j := false) (q := q.swap) hbij' _ _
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
    let add₂ {W V : UndottedCob R n} (a b : W ⟶ V) : W ⟶ V := a + b
    obtain ⟨hl, hl'⟩ := hcol Y (∅ : Finset O)
    refine ⟨fun A => (T.f ≫ Y) A (∅ : Finset O), fun A => (T'.f ≫ Y) A (∅ : Finset O),
      hl, hl', fun A => ?_, fun A => ?_⟩
    · have hu := (congrFun (congrFun (hY.trans (hm.comp_squareProjection_eq hP h2
        ((layeredSplitting (L := L) R hP hbij).π true))) A)
        (∅ : Finset O)).trans (Mat_.add_apply _ _ _ _)
      refine ⟨?_, fun hA => ?_, fun hA hA' => ?_⟩
      · rintro rfl θ hθ
        refine hu.trans ((congrArg₂ add₂ (layer_π_comp_diagonal
          (L := L) (j := true) (q := (true, false)) hbij _ _ (hsign _))
          (layer_π_comp_diagonal_of_ne (L := L) (j := true)
            (q := (false, true)) hbij _ _ (hne hm.first.1).symm)).trans
          ((add_zero _).trans (hid _ θ hθ)))
      · obtain rfl : A = P.joinState o (triangleState v base false (false, true)) (∅ : Finset O) :=
          hA.trans (joinState_empty _).symm
        refine ⟨_, ?_, hu.trans ((congrArg₂ add₂ (layer_π_comp_diagonal_of_ne
            (L := L) (j := true) (q := (true, false)) hbij _ _ (hne hm.first.1))
          (layer_π_comp_diagonal (L := L) (j := true) (q := (false, true))
            hbij _ _ (hsign _))).trans (zero_add _))⟩
        have := (hempty false (false, false) ⟨1, rfl⟩).1
        have key := isSaddleCaps_cap_comp (R := R) hP
          (joinState_covBy_of_local (hm.not_mem _ _) (hm.covBys_odd h2).2.1.1 (∅ : Finset O))
          (Equiv.refl _) rfl
          ((hm.isCuts.2.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).circleEquiv hP hP ∅)
          ((hm.isCuts.2.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).matching_eq hP hP ∅)
          rfl (joinState_empty _).symm
        refine Eq.mp (congrArg (IsSaddleCaps hP _ _) ?_) key
        exact congrArg (_ ≫ _ ≫ ·)
          ((congrArg (_ ≫ ·) (hid _ (Equiv.refl _) rfl).symm).trans (Category.comp_id _))
      · exact hu.trans ((congrArg₂ add₂ (layer_π_comp_diagonal_of_ne
            (L := L) (j := true) (q := (true, false)) hbij _ _ (Ne.symm hA))
          (layer_π_comp_diagonal_of_ne (L := L) (j := true) (q := (false, true))
            hbij _ _ fun e => hA' (e.symm.trans (joinState_empty _)))).trans (add_zero _))
    · have hY₁ := hY'.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (hm.middleIso hP hQ R).inv) (hm.symm.comp_squareProjection_eq hQ h2'
          ((layeredSplitting (L := L') R hQ hbij').π true))))
      rw [IsTriangleMove.middleIso, LocalMatch.signedIso_inv, Preadditive.add_comp] at hY₁
      simp only [h2, one_ne_zero, if_false] at hY₁
      have gen : ∀ {M W : Mat_ (UndottedCob R n)} {X₁ X₂ X₃ : Finset O → UndottedCob R n}
          (p : M ⟶ W) (q : W ⟶ ⟨Finset O, X₁⟩) (φ : ∀ B, X₁ B ⟶ X₂ B) (ψ : ∀ B, X₂ B ⟶ X₃ B),
          (p ≫ q ≫ Mat_.diagonal φ) ≫ Mat_.diagonal ψ = p ≫ q ≫ Mat_.diagonal fun B => φ B ≫ ψ B :=
        fun p q φ ψ => by simp only [Category.assoc, Mat_.diagonal_comp_diagonal]
      have hu := (congrFun (congrFun (hY₁.trans
        (congrArg₂ (fun a b => a + b) (gen _ _ _ _) (gen _ _ _ _))) A) (∅ : Finset O)).trans
          (Mat_.add_apply _ _ _ _)
      have gen₂ : ∀ {U V W X Y : UndottedCob R n} (i j : ℕ) (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ X)
          (d : X ⟶ Y), (((-1) ^ i : R) • (a ≫ b ≫ c)) ≫ (((-1) ^ j : R) • d) =
            ((-1) ^ (i + j) : R) • (a ≫ b ≫ c ≫ d) := fun i j a b c d => by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add, Category.assoc,
          Category.assoc]
      refine ⟨fun hA => ?_, fun hA => ?_, fun hA hA' => ?_⟩
      · obtain rfl : A = Q.joinState o' (triangleState v' base' false (true, false))
          (∅ : Finset O) := hA.trans (joinState_empty _).symm
        intro θ hθ
        have := (hempty false (true, false) ⟨0, rfl⟩).2
        refine hu.trans ((congrArg₂ add₂ (layer_π_comp_diagonal
          (L := L') (j := true) (q := (true, false)) hbij' _ _ (hsign' _))
          (layer_π_comp_diagonal_of_ne (L := L') (j := true)
            (q := (false, true)) hbij' _ _ (hne hm.first.2).symm)).trans ((add_zero _).trans ?_))
        exact (Category.id_comp _).trans
          (congrArg (_ • ·) (relabelIso_hom_eq_of_isEmpty _ θ.symm _ hθ.symm))
      · obtain rfl : A = Q.joinState o' (triangleState v' base' false (false, true))
          (∅ : Finset O) := hA.trans (joinState_empty _).symm
        refine ⟨_, ?_, hu.trans ((congrArg₂ add₂ (layer_π_comp_diagonal_of_ne
            (L := L') (j := true) (q := (true, false)) hbij' _ _ (hne hm.first.2))
          (layer_π_comp_diagonal (L := L') (j := true) (q := (false, true))
            hbij' _ _ (hsign' _))).trans ((zero_add _).trans (gen₂ _ _ _ _ _ _)))⟩
        have := (hempty false (false, false) ⟨1, rfl⟩).2
        exact isSaddleCaps_cap_comp (R := R) hQ
          (joinState_covBy_of_local (hm.symm.not_mem _ _) (hm.symm.covBys_odd h2').2.1.1
            (∅ : Finset O)) _ _ _ _ (joinState_empty _).symm (joinState_empty _).symm
      · exact hu.trans ((congrArg₂ add₂ (layer_π_comp_diagonal_of_ne
            (L := L') (j := true) (q := (true, false)) hbij' _ _
            fun e => hA (e.symm.trans (joinState_empty _)))
          (layer_π_comp_diagonal_of_ne (L := L') (j := true)
            (q := (false, true)) hbij' _ _
            fun e => hA' (e.symm.trans (joinState_empty _)))).trans (add_zero _))

end Canon.VirtualTangleDiagram

end
