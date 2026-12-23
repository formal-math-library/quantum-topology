/-
The loops around the vertices of a cell decomposition and the orientation of the edges.
-/
import Canon.Lemmas.StringNet.CouponSanity
import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.NegConvRotation
import Canon.Lemmas.StringNet.SpaceReorient

/-!
# Loops around the vertices for another orientation of the edges

The string-net space of a cell decomposition is written with an orientation of the edges, and
`StringNet.reorient` identifies the spaces for two orientations. This file shows that the
identification is compatible with everything that is done with loops around the vertices: the
graph with loops, joined or not to the strands that they cross, for the one orientation is
carried to the graph with the same loops for the other. Hence the operators `B_p` commute with
the identification, and the relations that define the string-net space of the closed surface
for the one orientation are carried onto those for the other, so that the space of the closed
surface does not depend on the orientation either.

## Main results

* `StringNet.loopColourReverse`: the colour of a strand between two loops, for the two
  orientations.
* `StringNet.loopConv_comp_reverseLegIso`: the square that compares the legs of the graph with
  loops for the two orientations.
* `StringNet.reorient_couponMk`: the graph with loops joined to its strands, for another
  orientation.
* `StringNet.reorient_loops`, `StringNet.reorient_plaquette`: the operators that add loops, and
  the operators `B_p`, commute with the change of orientation.
* `StringNet.map_reorient_crossRelations`: the relations that let a strand cross a vertex are
  carried onto the same relations for the other orientation.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section NegConv

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The identification `StringNet.negConv` of a strand of colour `Zᘁ` between loops with the
dual of the strand of colour `Z` between the same loops, as an isomorphism. -/
noncomputable def negConvIso (T Z H : C) :
    ((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H ≅ ((((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ : C) :=
  α_ (Tᘁ : C) (Zᘁ : C) H ≪≫
    whiskerLeftIso (Tᘁ : C) (whiskerLeftIso (Zᘁ : C) (PivotalCategoryB.pivotalIso H) ≪≫
      (rightDualTensorIso (Hᘁ : C) Z).symm) ≪≫
    (rightDualTensorIso ((Hᘁ : C) ⊗ Z) T).symm

/-- The isomorphism `StringNet.negConvIso` is the identification `StringNet.negConv`. -/
theorem negConvIso_hom (T Z H : C) : (negConvIso T Z H).hom = negConv T Z H := by
  rw [negConv_eq]
  rfl

/-- **The identification `StringNet.negConv` and the pivotal structure**: on a strand of colour
`Z` between loops, the pivotal isomorphism of `Z` followed by the identification for `Zᘁ` is the
pivotal isomorphism of the whole strand followed by the dual of the identification for `Z`. -/
theorem whiskerLeft_pivotalIso_whiskerRight_comp_negConv (H Z T : C) :
    ((Hᘁ : C) ◁ (PivotalCategoryB.pivotalIso Z).hom) ▷ T ≫ negConv H (Zᘁ : C) T =
      (PivotalCategoryB.pivotalIso (((Hᘁ : C) ⊗ Z) ⊗ T)).hom ≫ (negConv T Z H)ᘁ := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := ((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H)
  have hR : ((PivotalCategoryB.pivotalIso (((Hᘁ : C) ⊗ Z) ⊗ T)).hom ≫ (negConv T Z H)ᘁ) ▷
        (((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H) ≫ ε_ (((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H) _ =
      nestPairing (pivotalEvaluation T) (pivotalEvaluation Z) (ε_ H (Hᘁ : C)) := by
    rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
      ← whisker_exchange_assoc, ← negConv_whiskerLeft_comp_pivotalEvaluation]
    rfl
  rw [hR, comp_whiskerRight, Category.assoc, negConv_whiskerRight_comp_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ ((((Hᘁ : C) ◁ (PivotalCategoryB.pivotalIso Z).hom) ▷ ((T ⊗ (Tᘁ : C)) ⊗
            ((Zᘁ : C) ⊗ H)) ≫ ((Hᘁ : C) ⊗ ((Zᘁ : C)ᘁ : C)) ◁ (pivotalEvaluation T ▷
              ((Zᘁ : C) ⊗ H)))) ⊗≫
          (Hᘁ : C) ◁ ε_ (Zᘁ : C) ((Zᘁ : C)ᘁ : C) ▷ H ⊗≫ ε_ H (Hᘁ : C) := by
      dsimp only [negPairing]; monoidal
    _ = 𝟙 _ ⊗≫ ((Hᘁ : C) ⊗ Z) ◁ (pivotalEvaluation T ▷ ((Zᘁ : C) ⊗ H)) ⊗≫
          (Hᘁ : C) ◁ ((PivotalCategoryB.pivotalIso Z).hom ▷ (Zᘁ : C) ≫
            ε_ (Zᘁ : C) ((Zᘁ : C)ᘁ : C)) ▷ H ⊗≫ ε_ H (Hᘁ : C) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      dsimp only [nestPairing, pivotalEvaluation]; monoidal

/-- The square of `StringNet.loopConv` and the change of orientation at a dart that is positive
for both orientations, in terms of transports. -/
private theorem reverse_cast_tt {H Z T B B' B'' E : C} (hbt : (true == true) = true)
    (p : ((Hᘁ : C) ⊗ Z) ⊗ T = B) (r : B = B') (s : B' = B'')
    (s' : ((Hᘁ : C) ⊗ Z) ⊗ T = E) (p' : E = B'') :
    eqToHom p ≫ (reverseLeg true true true hbt B).hom ≫ signedHom true (eqToIso r) ≫ eqToHom s =
      ((Hᘁ : C) ◁ (reverseLeg true true true hbt Z).hom) ▷ T ≫ eqToHom s' ≫ eqToHom p' := by
  subst p r s s'
  dsimp only [reverseLeg, signedHom, signed, cond_true, cond_false, Iso.refl_hom, eqToIso.hom]
  simp

/-- The square of `StringNet.loopConv` and the change of orientation at a dart that is negative
for both orientations, in terms of transports. -/
private theorem reverse_cast_ff {P Z Z' S L L' W : C} (hbt : (false == false) = true)
    (hZ : Z' = Z) (hL : L = ((Sᘁ : C) ⊗ Z) ⊗ P) (r : L = L')
    (q : ((((Sᘁ : C) ⊗ Z) ⊗ P)ᘁ : C) = (Lᘁ : C)) (s : (L'ᘁ : C) = W)
    (s' : ((Pᘁ : C) ⊗ (Zᘁ : C)) ⊗ S = ((Pᘁ : C) ⊗ (Z'ᘁ : C)) ⊗ S)
    (q' : ((((Sᘁ : C) ⊗ Z') ⊗ P)ᘁ : C) = W) :
    (negConv P Z S ≫ eqToHom q) ≫ (reverseLeg false false true hbt L).hom ≫
        signedHom false (eqToIso r) ≫ eqToHom s =
      ((Pᘁ : C) ◁ (reverseLeg false false true hbt Z).hom) ▷ S ≫ eqToHom s' ≫
        negConv P Z' S ≫ eqToHom q' := by
  subst hZ hL r
  dsimp only [reverseLeg, signedHom, signed, cond_true, cond_false, Iso.refl_hom, eqToIso.inv]
  simp

/-- The square of `StringNet.loopConv` and the change of orientation at a dart that is positive
for the first orientation and negative for the second, in terms of transports. -/
private theorem reverse_cast_tf {P P₁ S S₁ Z Z' R W : C} (hbt : (true == false) = false)
    (hP : P₁ = P) (hS : S₁ = S) (hZ : Z' = (Zᘁ : C))
    (p : ((Pᘁ : C) ⊗ Z) ⊗ S = ((P₁ᘁ : C) ⊗ Z) ⊗ S₁)
    (r : ((S₁ᘁ : C) ⊗ (Zᘁ : C)) ⊗ P₁ = R) (s : (Rᘁ : C) = W)
    (s' : ((Pᘁ : C) ⊗ ((Zᘁ : C)ᘁ : C)) ⊗ S = ((Pᘁ : C) ⊗ (Z'ᘁ : C)) ⊗ S)
    (q' : ((((Sᘁ : C) ⊗ Z') ⊗ P)ᘁ : C) = W) :
    eqToHom p ≫ (reverseLeg true false false hbt (((P₁ᘁ : C) ⊗ Z) ⊗ S₁)).hom ≫
        signedHom false ((negConvIso S₁ Z P₁).symm ≪≫ eqToIso r) ≫ eqToHom s =
      ((Pᘁ : C) ◁ (reverseLeg true false false hbt Z).hom) ▷ S ≫ eqToHom s' ≫
        negConv P Z' S ≫ eqToHom q' := by
  subst hP hS hZ r
  dsimp only [reverseLeg, signedHom, signed, cond_true, cond_false, Iso.refl_hom, eqToIso.inv,
    Iso.trans_inv, Iso.symm_inv]
  simp only [eqToHom_refl, Category.id_comp, negConvIso_hom]
  rw [← Category.assoc, ← Category.assoc, whiskerLeft_pivotalIso_whiskerRight_comp_negConv]

/-- The square of `StringNet.loopConv` and the change of orientation at a dart that is negative
for the first orientation and positive for the second, in terms of transports. -/
private theorem reverse_cast_ft {P P₁ S S₁ Z R W E : C} (hbt : (false == true) = false)
    (hP : P₁ = S) (hS : S₁ = P)
    (q : ((((Sᘁ : C) ⊗ Z) ⊗ P)ᘁ : C) = ((((P₁ᘁ : C) ⊗ Z) ⊗ S₁)ᘁ : C))
    (r : ((S₁ᘁ : C) ⊗ (Zᘁ : C)) ⊗ P₁ = R) (s : R = W)
    (s' : ((Pᘁ : C) ⊗ (Zᘁ : C)) ⊗ S = E) (p' : E = W) :
    (negConv P Z S ≫ eqToHom q) ≫ (reverseLeg false true false hbt (((P₁ᘁ : C) ⊗ Z) ⊗ S₁)).hom ≫
        signedHom true ((negConvIso S₁ Z P₁).symm ≪≫ eqToIso r) ≫ eqToHom s =
      ((Pᘁ : C) ◁ (reverseLeg false true false hbt Z).hom) ▷ S ≫ eqToHom s' ≫ eqToHom p' := by
  subst hP hS r s s'
  dsimp only [reverseLeg, signedHom, signed, cond_true, cond_false, Iso.refl_hom, eqToIso.hom,
    Iso.trans_hom, Iso.symm_hom]
  simp [← negConvIso_hom]

end NegConv

section Reverse

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o o' : Orientation M)

/-- The positive dart of an edge is an end of that edge. -/
private theorem edge_posDart_aux (e : E) : M.edge (posDart M o e) = e := by
  have hc := Classical.choose_spec (M.edge_surjective e)
  unfold posDart
  split_ifs
  · exact hc
  · rw [M.edge_flip_eq, hc]

/-- Two orientations that agree on an edge have the same positive dart of that edge. -/
theorem posDart_of_agree {e : E} (h : agree M o o' e = true) :
    posDart M o' e = posDart M o e := by
  have h2 := posDart_edge_of_pos M o' h
  rwa [edge_posDart_aux] at h2

/-- Two orientations that differ on an edge have the two darts of that edge as its positive
darts. -/
theorem posDart_of_agree_eq_false {e : E} (h : agree M o o' e = false) :
    posDart M o' e = M.flip (posDart M o e) := by
  have h2 := posDart_edge_of_neg M o' h
  rwa [edge_posDart_aux] at h2

variable {M}

/-- The colour of the strand across the edge `e` between the loops, re-read for another
orientation of the edges, for a given value `t` of the flag that says whether the two
orientations agree on `e`: a transport when they agree, the inverse of `StringNet.negConv`
when they differ. -/
noncomputable def loopColourReverseAux (a : V → C) (X : E → C) (e : E) :
    ∀ t : Bool, agree M o o' e = t →
      (cond t (loopColour o a X e) ((loopColour o a X e)ᘁ : C) ≅
        ((a (M.vert (posDart M o' e)))ᘁ ⊗ cond t (X e) ((X e)ᘁ : C)) ⊗
          a (M.vert ((M.rot⁻¹ * M.flip) (posDart M o' e))))
  | true, h => eqToIso (by
      show loopColour o a X e = _
      rw [posDart_of_agree M o o' h]; rfl)
  | false, h =>
      (negConvIso (a (M.vert ((M.rot⁻¹ * M.flip) (posDart M o e)))) (X e)
        (a (M.vert (posDart M o e)))).symm ≪≫
      eqToIso (by
        rw [posDart_of_agree_eq_false M o o' h, vert_next_flip, vert_flip_eq_vert_next]; rfl)

/-- **The colour of a strand between two loops, for two orientations of the edges**: adding
the loops and then reading the graph for the other orientation gives, on every edge, a colour
isomorphic to the one obtained by reading the graph for the other orientation and then adding
the loops. Where the orientations agree the two colours are equal; where they differ, the dual
of the strand between the loops is the strand of the dual colour between the loops, which
appear in the other order, by `StringNet.negConv`. -/
noncomputable def loopColourReverse (a : V → C) (X : E → C) (e : E) :
    reverseColour M o o' (loopColour o a X) e ≅ loopColour o' a (reverseColour M o o' X) e :=
  loopColourReverseAux o o' a X e (agree M o o' e) rfl

/-- The identification `loopConvAux` at a positive dart is a transport. -/
private theorem exists_loopConvAux_true (a : V → C) (X : E → C) {d : D} (h : o.1 d = true) :
    ∃ p, loopConvAux o a X d true h = eqToHom p :=
  ⟨by rw [loopColour, posDart_edge_of_pos M o h]; rfl, rfl⟩

/-- The identification `loopConvAux` at a negative dart is `negConv`. -/
private theorem exists_loopConvAux_false (a : V → C) (X : E → C) {d : D} (h : o.1 d = false) :
    ∃ q, loopConvAux o a X d false h =
      negConv (a (M.vert d)) (X (M.edge d)) (a (M.vert ((M.rot⁻¹ * M.flip) d))) ≫ eqToHom q :=
  ⟨by rw [loopColour, posDart_edge_of_neg M o h, vert_next_flip, vert_flip_eq_vert_next]; rfl,
    rfl⟩

/-- The isomorphism `StringNet.loopColourReverseAux` on an edge on which the orientations agree
is a transport. -/
private theorem exists_loopColourReverseAux_true (a : V → C) (X : E → C) {e : E}
    (ht : agree M o o' e = true) :
    ∃ p, loopColourReverseAux o o' a X e true ht = eqToIso p :=
  ⟨by show loopColour o a X e = _; rw [posDart_of_agree M o o' ht]; rfl, rfl⟩

/-- The isomorphism `StringNet.loopColourReverseAux` on an edge on which the orientations
differ is the inverse of `StringNet.negConv`. -/
private theorem exists_loopColourReverseAux_false (a : V → C) (X : E → C) {e : E}
    (ht : agree M o o' e = false) :
    ∃ r, loopColourReverseAux o o' a X e false ht =
      (negConvIso (a (M.vert ((M.rot⁻¹ * M.flip) (posDart M o e)))) (X e)
        (a (M.vert (posDart M o e)))).symm ≪≫ eqToIso r :=
  ⟨by rw [posDart_of_agree_eq_false M o o' ht, vert_next_flip, vert_flip_eq_vert_next]; rfl,
    rfl⟩

/-- The square that compares the legs of the graph with loops for two orientations of the
edges, for given signs `b`, `b'` of the dart for the two orientations and a given value `t` of
the flag that says whether they agree. -/
theorem loopConvAux_comp_reverseLeg (a : V → C) (X : E → C) (d : D) :
    ∀ (b b' t : Bool) (h : o.1 d = b) (h' : o'.1 d = b') (hbt : (b == b') = t)
      (ht : agree M o o' (M.edge d) = t),
      loopConvAux o a X d b h ≫ (reverseLeg b b' t hbt (loopColour o a X (M.edge d))).hom ≫
          signedHom b' (loopColourReverseAux o o' a X (M.edge d) t ht) ≫
          eqToHom (by subst ht; rfl) =
        ((a (M.vert d))ᘁ ◁ (reverseLeg b b' t hbt (X (M.edge d))).hom) ▷
            a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫
          eqToHom (by subst ht; rfl) ≫ loopConvAux o' a (reverseColour M o o' X) d b' h'
  | true, true, true, h, h', hbt, ht => by
    obtain ⟨p, hp⟩ := exists_loopConvAux_true o a X h
    obtain ⟨p', hp'⟩ := exists_loopConvAux_true o' a (reverseColour M o o' X) h'
    obtain ⟨r, hr⟩ := exists_loopColourReverseAux_true o o' a X ht
    rw [hp, hp', hr]
    exact reverse_cast_tt hbt _ _ _ _ _
  | false, false, true, h, h', hbt, ht => by
    obtain ⟨p, hp⟩ := exists_loopConvAux_false o a X h
    obtain ⟨p', hp'⟩ := exists_loopConvAux_false o' a (reverseColour M o o' X) h'
    obtain ⟨r, hr⟩ := exists_loopColourReverseAux_true o o' a X ht
    rw [hp, hp', hr]
    have hZ : reverseColour M o o' X (M.edge d) = X (M.edge d) := by
      rw [reverseColour, ht]; rfl
    have hL : loopColour o a X (M.edge d) =
        ((a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ ⊗ X (M.edge d)) ⊗ a (M.vert d) := by
      rw [loopColour, posDart_edge_of_neg M o h, vert_next_flip, vert_flip_eq_vert_next]
    exact reverse_cast_ff hbt hZ hL _ _ _ _ _
  | true, false, false, h, h', hbt, ht => by
    obtain ⟨p, hp⟩ := exists_loopConvAux_true o a X h
    obtain ⟨p', hp'⟩ := exists_loopConvAux_false o' a (reverseColour M o o' X) h'
    obtain ⟨r, hr⟩ := exists_loopColourReverseAux_false o o' a X ht
    rw [hp, hp', hr]
    have hZ : reverseColour M o o' X (M.edge d) = ((X (M.edge d))ᘁ : C) := by
      rw [reverseColour, ht]; rfl
    have hd := posDart_edge_of_pos M o h
    exact reverse_cast_tf hbt (congrArg (fun x => a (M.vert x)) hd)
      (congrArg (fun x => a (M.vert ((M.rot⁻¹ * M.flip) x))) hd) hZ _ _ _ _ _
  | false, true, false, h, h', hbt, ht => by
    obtain ⟨p, hp⟩ := exists_loopConvAux_false o a X h
    obtain ⟨p', hp'⟩ := exists_loopConvAux_true o' a (reverseColour M o o' X) h'
    obtain ⟨r, hr⟩ := exists_loopColourReverseAux_false o o' a X ht
    rw [hp, hp', hr]
    have hd := posDart_edge_of_neg M o h
    have hP : a (M.vert (posDart M o (M.edge d))) = a (M.vert ((M.rot⁻¹ * M.flip) d)) := by
      rw [hd, vert_flip_eq_vert_next]
    have hS : a (M.vert ((M.rot⁻¹ * M.flip) (posDart M o (M.edge d)))) = a (M.vert d) := by
      rw [hd, vert_next_flip]
    exact reverse_cast_ft hbt hP hS _ _ _ _ _
  | true, true, false, _, _, hbt, _ => absurd hbt (by decide)
  | false, false, false, _, _, hbt, _ => absurd hbt (by decide)
  | true, false, true, _, _, hbt, _ => absurd hbt (by decide)
  | false, true, true, _, _, hbt, _ => absurd hbt (by decide)

/-- **The legs of the graph with loops, for two orientations of the edges**: identifying the
leg across a dart, dressed by the loops around its two ends, with the leg of the graph with
loops and then re-reading it for the other orientation is re-reading the leg between the loops
and then identifying it with the leg of the graph with loops for the other orientation. -/
theorem loopConv_comp_reverseLegIso (a : V → C) (X : E → C) (d : D) :
    loopConv o a X d ≫ (reverseLegIso M o o' (loopColour o a X) d).hom ≫
        signedHom (o'.1 d) (loopColourReverse o o' a X (M.edge d)) =
      ((a (M.vert d))ᘁ ◁ (reverseLegIso M o o' X d).hom) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫
        loopConv o' a (reverseColour M o o' X) d := by
  have h := loopConvAux_comp_reverseLeg o o' a X d (o.1 d) (o'.1 d) (agree M o o' (M.edge d))
    rfl rfl (beq_eq_agree M o o' d) rfl
  erw [eqToHom_refl, Category.comp_id, eqToHom_refl, Category.id_comp] at h
  exact h

end Reverse

section Space

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o o' : Orientation M)
  (base : F → D)

/-- **A graph with loops joined to its strands, read for another orientation of the edges**, is
the graph read for the other orientation with the same loops, joined to its strands by the same
endomorphisms, re-read. -/
theorem reorient_couponMk (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f)
    (Θ : ∀ d : D, ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d))) :
    reorient k M o o' base (couponMk k o base a κ X ψ Θ) =
      couponMk k o' base a κ (reverseColour M o o' X)
        (fun f => ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f)))
        (fun d => ((a (M.vert d))ᘁ ◁ (reverseLegIso M o o' X d).inv) ▷
            a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫ Θ d ≫
          ((a (M.vert d))ᘁ ◁ (reverseLegIso M o o' X d).hom) ▷
            a (M.vert ((M.rot⁻¹ * M.flip) d))) := by
  dsimp only [couponMk]
  rw [reorient_mk, mk_comp_signedHom (k := k) o' base (loopColourReverse o o' a X)]
  congr 1
  funext f
  have hD : cornerDress o' base a κ (reverseColour M o o' X) f
        (ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f))) =
      cornerDress o base a κ X f (ψ f) ≫
        listMap (fun d => ((a (M.vert d))ᘁ ◁ (reverseLegIso M o o' X d).hom) ▷
          a (M.vert ((M.rot⁻¹ * M.flip) d))) (walk M (base f)) :=
    dressWord_natural_leg (A := leg M o X) (B := leg M o' (reverseColour M o o' X))
      (P := fun d => (a (M.vert d))ᘁ) (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d)))
      (⇑(M.rot⁻¹ * M.flip)) κ (fun d => (reverseLegIso M o o' X d).hom) _ (base f) _ _ (ψ f)
  rw [hD]
  simp only [Category.assoc, ← listMap_comp]
  congr 2
  funext d
  rw [loopConv_comp_reverseLegIso, ← comp_whiskerRight_assoc, ← whiskerLeft_comp,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The endomorphism of one leg with the loop next to it, re-read for another orientation of
the edges. -/
theorem reverseLegIso_conj_couponAt (a : V → C) (X : E → C) (d₀ : D)
    (φ : (a (M.vert d₀))ᘁ ⊗ leg M o X d₀ ⟶ (a (M.vert d₀))ᘁ ⊗ leg M o X d₀) (d : D) :
    ((a (M.vert d))ᘁ ◁ (reverseLegIso M o o' X d).inv) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫
        couponAt o a X d₀ φ d ≫
        ((a (M.vert d))ᘁ ◁ (reverseLegIso M o o' X d).hom) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) =
      couponAt o' a (reverseColour M o o' X) d₀
        ((a (M.vert d₀))ᘁ ◁ (reverseLegIso M o o' X d₀).inv ≫ φ ≫
          (a (M.vert d₀))ᘁ ◁ (reverseLegIso M o o' X d₀).hom) d := by
  by_cases h : d = d₀
  · subst h
    rw [couponAt_self, couponAt_self, comp_whiskerRight, comp_whiskerRight]
  · rw [couponAt_of_ne o a X h, couponAt_of_ne o' a _ h, Category.id_comp, ← comp_whiskerRight,
      ← whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The endomorphism of one leg, re-read for another orientation of the edges. -/
theorem legAt_comp_reverseLegIso (X : E → C) (d₀ : D) (χ : leg M o X d₀ ⟶ leg M o X d₀) (d : D) :
    legAt o X d₀ χ d ≫ (reverseLegIso M o o' X d).hom =
      (reverseLegIso M o o' X d).hom ≫ legAt o' (reverseColour M o o' X) d₀
        ((reverseLegIso M o o' X d₀).inv ≫ χ ≫ (reverseLegIso M o o' X d₀).hom) d := by
  by_cases h : d = d₀
  · subst h
    rw [legAt_self, legAt_self, Iso.hom_inv_id_assoc]
  · rw [legAt_of_ne o X h, legAt_of_ne o' _ h, Category.id_comp, Category.comp_id]

/-- The isomorphism between the string-net spaces for two orientations of the edges maps a
relation that lets a strand cross a vertex to such a relation. -/
theorem reorient_mem_crossRelations {x : space k C M o base}
    (hx : x ∈ crossRelations k C M o base) :
    reorient k M o o' base x ∈ crossRelations k C M o' base := by
  have hle : crossRelations k C M o base ≤
      (crossRelations k C M o' base).comap (reorient k M o o' base).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨X, ψ⟩, d₀, n, c, A, φ, hd₀, hsum, rfl⟩
    change reorient k M o o' base _ ∈ crossRelations k C M o' base
    simp only [map_sum, map_smul, reorient_couponMk]
    refine Submodule.subset_span ⟨⟨reverseColour M o o' X,
      fun f => ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f))⟩, d₀, n,
      c, A, fun i => (loopAt (M.vert d₀) (A i) (M.vert d₀))ᘁ ◁ (reverseLegIso M o o' X d₀).inv ≫
        φ i ≫ (loopAt (M.vert d₀) (A i) (M.vert d₀))ᘁ ◁ (reverseLegIso M o o' X d₀).hom,
      hd₀, ?_, Finset.sum_congr rfl fun i _ => ?_⟩
    · calc
        ∑ i, c i • traceLeft _ _ (_ ≫ φ i ≫ _) =
            (reverseLegIso M o o' X d₀).inv ≫ (∑ i, c i • traceLeft _ _ (φ i)) ≫
              (reverseLegIso M o o' X d₀).hom := by
          simp only [traceLeft_whiskerLeft_comp, Preadditive.sum_comp, Preadditive.comp_sum,
            Linear.smul_comp, Linear.comp_smul]
        _ = 0 := by rw [hsum, Limits.zero_comp, Limits.comp_zero]
    · congr 2
      funext d
      exact reverseLegIso_conj_couponAt o o' (loopAt (M.vert d₀) (A i)) X d₀ (φ i) d
  exact hle hx

/-- **The relations that let a strand cross a vertex do not depend on the orientation of the
edges**: the isomorphism between the string-net spaces for two orientations carries the
relations for the one onto the relations for the other. -/
theorem map_reorient_crossRelations :
    (crossRelations k C M o base).map (reorient k M o o' base).toLinearMap =
      crossRelations k C M o' base := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact reorient_mem_crossRelations o o' base hx
  · refine ⟨reorient k M o' o base x, reorient_mem_crossRelations o' o base hx, ?_⟩
    exact (reorient k M o o' base).apply_symm_apply x

/-- The operator that adds loops with given corner morphisms commutes with the change of
orientation of the edges. -/
theorem reorient_cornerLoops (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ) (x : space k C M o base) :
    reorient k M o o' base (cornerLoops k M o base a κ x) =
      cornerLoops k M o' base a κ (reorient k M o o' base x) := by
  have h : (reorient k M o o' base).toLinearMap ∘ₗ cornerLoops k M o base a κ =
      cornerLoops k M o' base a κ ∘ₗ (reorient k M o o' base).toLinearMap := by
    refine hom_ext fun X ψ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← couponMk_id, LinearEquiv.coe_coe,
      reorient_couponMk, reorient_mk, ← couponMk_id]
    congr 1
    funext d
    rw [Category.id_comp, ← comp_whiskerRight, ← whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, id_whiskerRight]
  exact LinearMap.congr_fun h x

/-- **Adding loops around the vertices commutes with the change of orientation of the
edges.** -/
theorem reorient_loops (a : V → C) (x : space k C M o base) :
    reorient k M o o' base (loops k M o base a x) =
      loops k M o' base a (reorient k M o o' base x) :=
  reorient_cornerLoops o o' base a _ x

/-- **The operator `B_p` of a vertex commutes with the change of orientation of the edges.** -/
theorem reorient_plaquette (p : V) (x : space k C M o base) :
    reorient k M o o' base (plaquette k M o base p x) =
      plaquette k M o' base p (reorient k M o o' base x) := by
  have h : ∀ a : V → C, (reorient k M o o' base).conj (loops k M o base a) =
      loops k M o' base a := fun a => by
    refine LinearMap.ext fun y => ?_
    rw [LinearEquiv.conj_apply_apply, reorient_loops, LinearEquiv.apply_symm_apply]
  have hp : (reorient k (C := C) M o o' base).conj (plaquette k M o base p) =
      plaquette k M o' base p := by
    dsimp only [plaquette]
    rw [map_smul, AddEquivClass.map_finsum]
    simp only [map_smul, h]
  rw [← hp, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

/-- A product of operators `B_p` commutes with the change of orientation of the edges. -/
theorem reorient_list_prod_plaquette (L : List V) (x : space k C M o base) :
    reorient k M o o' base ((L.map (plaquette k M o base)).prod x) =
      (L.map (plaquette k M o' base)).prod (reorient k M o o' base x) := by
  induction L generalizing x with
  | nil => rfl
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
      Module.End.mul_apply, reorient_plaquette, ih]

end Space

end StringNet
