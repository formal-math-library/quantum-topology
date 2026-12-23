import Canon.StringNet.Plaquette
import Canon.Lemmas.StringNet.ThreadCorner

/-!
# Morphisms on the loops slide through the edges

The loop that `StringNet.cornerLoops` adds around a vertex crosses every edge at the vertex,
and between two crossings it runs through a corner of a face, where it carries a morphism.
A morphism between two colours of the loop, placed on the loop where it crosses an edge, may
be absorbed in the corner morphism on either side of the edge: this is the slide relation of
the string-net space for the strand across that edge. The main result is
`StringNet.cornerLoops_slide`.

The pivotal evaluation and coevaluation are dinatural, and the identification
`StringNet.negConv` is natural in the colours of the two loops.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The inverse pivotal isomorphism is natural. -/
theorem rightAdjointMate_rightAdjointMate_comp_pivotalIso_inv {X Y : C} (r : Y ⟶ X) :
    (rᘁ)ᘁ ≫ (PivotalCategoryB.pivotalIso X).inv = (PivotalCategoryB.pivotalIso Y).inv ≫ r := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← PivotalCategoryB.pivotalIso_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The coevaluation `𝟙 ⟶ Xᘁ ⊗ X` of a pivotal category is dinatural in `X`. -/
theorem pivotalCoevaluation_dinatural {X Y : C} (r : Y ⟶ X) :
    pivotalCoevaluation X ≫ rᘁ ▷ X = pivotalCoevaluation Y ≫ (Yᘁ : C) ◁ r := by
  dsimp only [pivotalCoevaluation]
  rw [Category.assoc, Category.assoc, whisker_exchange, ← whiskerLeft_comp,
    ← rightAdjointMate_rightAdjointMate_comp_pivotalIso_inv, whiskerLeft_comp,
    ← Category.assoc, ← Category.assoc, coevaluation_comp_rightAdjointMate]

/-- The evaluation `X ⊗ Xᘁ ⟶ 𝟙` of a pivotal category is dinatural in `X`. -/
theorem pivotalEvaluation_dinatural {X Y : C} (r : Y ⟶ X) :
    r ▷ (Xᘁ : C) ≫ pivotalEvaluation X = Y ◁ rᘁ ≫ pivotalEvaluation Y := by
  dsimp only [pivotalEvaluation]
  rw [← comp_whiskerRight_assoc, PivotalCategoryB.pivotalIso_naturality, comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, whisker_exchange_assoc]

/-- The pairing `negPairing` is dinatural in the colour of the loop at the start of the
strand. -/
theorem negPairing_dinatural_left (Z H : C) {T T' : C} (τ : T ⟶ T') :
    ((τᘁ ▷ (Zᘁ : C)) ▷ H) ▷ (((Hᘁ : C) ⊗ Z) ⊗ T) ≫ negPairing T Z H =
      (((T'ᘁ : C) ⊗ (Zᘁ : C)) ⊗ H) ◁ (((Hᘁ : C) ⊗ Z) ◁ τ) ≫ negPairing T' Z H := by
  have hM : ∀ T₀ : C, negPairing T₀ Z H = 𝟙 _ ⊗≫ (T₀ᘁ : C) ◁
      ((𝟙 _ ⊗≫ (Zᘁ : C) ◁ pivotalEvaluation H ▷ Z ⊗≫ ε_ Z (Zᘁ : C) :
        ((Zᘁ : C) ⊗ H) ⊗ ((Hᘁ : C) ⊗ Z) ⟶ 𝟙_ C) ▷ T₀) ⊗≫ ε_ T₀ (T₀ᘁ : C) := fun T₀ => by
    dsimp only [negPairing]; monoidal
  generalize (𝟙 _ ⊗≫ (Zᘁ : C) ◁ pivotalEvaluation H ▷ Z ⊗≫ ε_ Z (Zᘁ : C) :
        ((Zᘁ : C) ⊗ H) ⊗ ((Hᘁ : C) ⊗ Z) ⟶ 𝟙_ C) = m at hM
  rw [hM T, hM T']
  calc
    _ = 𝟙 _ ⊗≫ (τᘁ ▷ ((((Zᘁ : C) ⊗ H) ⊗ ((Hᘁ : C) ⊗ Z)) ⊗ T) ≫ (Tᘁ : C) ◁ (m ▷ T)) ⊗≫
          ε_ T (Tᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (T'ᘁ : C) ◁ (m ▷ T) ⊗≫ (τᘁ ▷ T ≫ ε_ T (Tᘁ : C)) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T'ᘁ : C) ◁ (m ▷ T ≫ 𝟙_ C ◁ τ) ⊗≫ ε_ T' (T'ᘁ : C) := by
      rw [rightAdjointMate_comp_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (T'ᘁ : C) ◁ ((((Zᘁ : C) ⊗ H) ⊗ ((Hᘁ : C) ⊗ Z)) ◁ τ ≫ m ▷ T') ⊗≫
          ε_ T' (T'ᘁ : C) := by
      rw [← whisker_exchange]
    _ = _ := by monoidal

/-- The pairing `negPairing` is dinatural in the colour of the loop at the end of the strand. -/
theorem negPairing_dinatural_right (T Z : C) {H H' : C} (χ : H' ⟶ H) :
    (((Tᘁ : C) ⊗ (Zᘁ : C)) ◁ χ) ▷ (((Hᘁ : C) ⊗ Z) ⊗ T) ≫ negPairing T Z H =
      (((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H') ◁ ((χᘁ ▷ Z) ▷ T) ≫ negPairing T Z H' := by
  calc
    _ = 𝟙 _ ⊗≫ ((Tᘁ : C) ⊗ (Zᘁ : C)) ◁ ((χ ▷ (Hᘁ : C) ≫ pivotalEvaluation H) ▷ (Z ⊗ T)) ⊗≫
          (Tᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by
      dsimp only [negPairing]; monoidal
    _ = 𝟙 _ ⊗≫ ((Tᘁ : C) ⊗ (Zᘁ : C)) ◁ ((H' ◁ χᘁ ≫ pivotalEvaluation H') ▷ (Z ⊗ T)) ⊗≫
          (Tᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by
      rw [pivotalEvaluation_dinatural]
    _ = _ := by
      dsimp only [negPairing]; monoidal

/-- The identification `negConv` is natural in the colours of the loops at the two ends of
the strand. -/
@[reassoc]
theorem negConv_natural_loops (Z : C) {T T' H H' : C} (τ : T ⟶ T') (χ : H' ⟶ H) :
    ((τᘁ ▷ (Zᘁ : C)) ⊗ₘ χ) ≫ negConv T Z H =
      negConv T' Z H' ≫ ((χᘁ ▷ Z) ⊗ₘ τ)ᘁ := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := ((Hᘁ : C) ⊗ Z) ⊗ T)
  rw [comp_whiskerRight, Category.assoc, negConv_whiskerRight_comp_evaluation,
    comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, negConv_whiskerRight_comp_evaluation,
    tensorHom_def, comp_whiskerRight, Category.assoc, negPairing_dinatural_right,
    ← whisker_exchange_assoc, negPairing_dinatural_left, tensorHom_def, whiskerLeft_comp,
    Category.assoc]

end Pivotal

section Mix

variable {C : Type u} [Category.{v} C]

/-- A morphism `A ⟶ B` as a morphism from `A` to one of `A` and `B`: the identity when `A` is
selected. -/
def mixIn₁ : ∀ (β : Bool) {A B : C} (_ : A ⟶ B), A ⟶ cond β A B
  | true, A, _, _ => 𝟙 A
  | false, _, _, h => h

/-- A morphism `B ⟶ A` as a morphism from `B` to one of `A` and `B`: the identity when `B` is
selected. -/
def mixIn₂ : ∀ (β : Bool) {A B : C} (_ : B ⟶ A), B ⟶ cond β A B
  | true, _, _, h => h
  | false, _, B, _ => 𝟙 B

/-- A morphism `B ⟶ A` as a morphism from one of `A` and `B` to `A`: the identity when `A` is
selected. -/
def mixOut₁ : ∀ (β : Bool) {A B : C} (_ : B ⟶ A), cond β A B ⟶ A
  | true, A, _, _ => 𝟙 A
  | false, _, _, h => h

/-- A morphism `A ⟶ B` as a morphism from one of `A` and `B` to `B`: the identity when `B` is
selected. -/
def mixOut₂ : ∀ (β : Bool) {A B : C} (_ : A ⟶ B), cond β A B ⟶ B
  | true, _, _, h => h
  | false, _, B, _ => 𝟙 B

end Mix

section Cast

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V : Type t}

/-- A morphism of the colours of a strand with loops, made of morphisms between the colours of
the loops at its two ends, commutes with a change of the names of the vertices and darts. -/
theorem strand_cast_natural {a b : V → C} (φ : ∀ v, D → (b v ⟶ a v)) (ψ : ∀ v, D → (a v ⟶ b v))
    (Z : C) {v v' w w' : V} {x x' y y' : D} (hv : v = v') (hw : w = w') (hx : x = x')
    (hy : y = y') (h₁ : ((a v)ᘁ ⊗ Z) ⊗ a w = ((a v')ᘁ ⊗ Z) ⊗ a w')
    (h₂ : ((b v)ᘁ ⊗ Z) ⊗ b w = ((b v')ᘁ ⊗ Z) ⊗ b w') :
    eqToHom h₁ ≫ (((φ v' x')ᘁ ▷ Z) ⊗ₘ ψ w' y') = (((φ v x)ᘁ ▷ Z) ⊗ₘ ψ w y) ≫ eqToHom h₂ := by
  subst hv hw hx hy
  simp

/-- The dual of a morphism of the colours of a strand with loops, made of morphisms between
the colours of the loops at its two ends, commutes with a change of the names of the vertices
and darts. -/
theorem strand_dual_cast_natural {a b : V → C} (φ : ∀ v, D → (b v ⟶ a v))
    (ψ : ∀ v, D → (a v ⟶ b v)) (Z : C) {v v' w w' : V} {x x' y y' : D} (hv : v = v')
    (hw : w = w') (hx : x = x') (hy : y = y')
    (h₁ : ((((b v)ᘁ ⊗ Z) ⊗ b w)ᘁ : C) = ((((b v')ᘁ ⊗ Z) ⊗ b w')ᘁ : C))
    (h₂ : ((((a v)ᘁ ⊗ Z) ⊗ a w)ᘁ : C) = ((((a v')ᘁ ⊗ Z) ⊗ a w')ᘁ : C)) :
    eqToHom h₁ ≫ (((φ v' x')ᘁ ▷ Z) ⊗ₘ ψ w' y')ᘁ =
      (((φ v x)ᘁ ▷ Z) ⊗ₘ ψ w y)ᘁ ≫ eqToHom h₂ := by
  subst hv hw hx hy
  simp

/-- The evaluation that closes a thread up is dinatural, also across a change of the name of
the dart at which the thread ends. -/
theorem closing_cast_dinatural {X Y : D → C} (r : ∀ d, Y d ⟶ X d) {j i : D} (hj : j = i)
    (h₁ : ((X j)ᘁ : C) ⊗ X i = (X i)ᘁ ⊗ X i) (h₂ : ((Y j)ᘁ : C) ⊗ Y i = (Y i)ᘁ ⊗ Y i) :
    ((X j)ᘁ : C) ◁ r i ≫ eqToHom h₁ ≫ ε_ (X i) ((X i)ᘁ : C) =
      (r j)ᘁ ▷ Y i ≫ eqToHom h₂ ≫ ε_ (Y i) ((Y i)ᘁ : C) := by
  subst hj
  simp [rightAdjointMate_comp_evaluation]

end Cast

section Conv

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The morphism between the colours of the strands with loops that morphisms between the
colours of the loops induce: the dual of `hp` on the loop at the start of the positive dart and
`hn` on the loop at its end. -/
noncomputable def slideMap {a b : V → C} (hp : ∀ v, D → (b v ⟶ a v)) (hn : ∀ v, D → (a v ⟶ b v))
    (Z : E → C) (e : E) : loopColour o a Z e ⟶ loopColour o b Z e :=
  ((hp (M.vert (posDart M o e)) (posDart M o e))ᘁ ▷ Z e) ⊗ₘ
    hn (M.vert ((M.rot⁻¹ * M.flip) (posDart M o e))) (M.flip (posDart M o e))

/-- The identification of a dressed leg with a leg of the graph with loops, for the legs that
occur when morphisms between the colours of the loops slide through the edges: the loops have
the colours `a` next to a positive dart and the colours `b` next to a negative dart. -/
noncomputable def slideConv (a b : V → C) (Z : E → C) (d : D) :
    ∀ β : Bool, o.1 d = β →
      (((cond β (a (M.vert d)) (b (M.vert d)))ᘁ ⊗ signed β (Z (M.edge d))) ⊗
          cond β (a (M.vert ((M.rot⁻¹ * M.flip) d))) (b (M.vert ((M.rot⁻¹ * M.flip) d))) ⟶
        mixed β (loopColour o a Z (M.edge d)) (loopColour o b Z (M.edge d)))
  | true, h => loopConvAux o a Z d true h
  | false, h => loopConvAux o b Z d false h

/-- The identification of the dressed legs is compatible with the morphisms towards the colours
`a` of the loops. -/
theorem slideConv_toSource {a b : V → C} (hp : ∀ v, D → (b v ⟶ a v))
    (hn : ∀ v, D → (a v ⟶ b v)) (Z : E → C) (d : D) :
    ∀ (β : Bool) (h : o.1 d = β),
      slideConv o a b Z d β h ≫ toSource β (slideMap o hp hn Z (M.edge d)) =
        (((mixIn₁ β (hn (M.vert d) d))ᘁ ▷ signed β (Z (M.edge d))) ⊗ₘ
            mixOut₁ β (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫
          loopConvAux o a Z d β h
  | true, h => by
    change loopConvAux o a Z d true h ≫ 𝟙 (loopColour o a Z (M.edge d)) =
      (((𝟙 (a (M.vert d)))ᘁ ▷ Z (M.edge d)) ⊗ₘ 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))) ≫
        loopConvAux o a Z d true h
    rw [rightAdjointMate_id, id_whiskerRight, id_tensorHom_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | false, h => by
    change (negConv (b (M.vert d)) (Z (M.edge d)) (b (M.vert ((M.rot⁻¹ * M.flip) d))) ≫
        eqToHom _) ≫ (slideMap o hp hn Z (M.edge d))ᘁ =
      (((hn (M.vert d) d)ᘁ ▷ (Z (M.edge d))ᘁ) ⊗ₘ
          hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ≫
        negConv (a (M.vert d)) (Z (M.edge d)) (a (M.vert ((M.rot⁻¹ * M.flip) d))) ≫ eqToHom _
    rw [negConv_natural_loops_assoc, Category.assoc]
    congr 1
    have hx : M.flip d = posDart M o (M.edge d) := (posDart_edge_of_neg M o h).symm
    have hv : M.vert ((M.rot⁻¹ * M.flip) d) = M.vert (posDart M o (M.edge d)) := by
      rw [← hx, vert_flip_eq_vert_next]
    have hw : M.vert d = M.vert ((M.rot⁻¹ * M.flip) (posDart M o (M.edge d))) := by
      rw [← hx, vert_next_flip]
    have hy : d = M.flip (posDart M o (M.edge d)) := by
      rw [← hx, M.flip_flip]
    exact strand_dual_cast_natural hp hn (Z (M.edge d)) hv hw hx hy _ _

/-- The identification of the dressed legs is compatible with the morphisms towards the colours
`b` of the loops. -/
theorem slideConv_toTarget {a b : V → C} (hp : ∀ v, D → (b v ⟶ a v))
    (hn : ∀ v, D → (a v ⟶ b v)) (Z : E → C) (d : D) :
    ∀ (β : Bool) (h : o.1 d = β),
      slideConv o a b Z d β h ≫ toTarget β (slideMap o hp hn Z (M.edge d)) =
        (((mixIn₂ β (hp (M.vert d) d))ᘁ ▷ signed β (Z (M.edge d))) ⊗ₘ
            mixOut₂ β (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫
          loopConvAux o b Z d β h
  | true, h => by
    have hx : d = posDart M o (M.edge d) := (posDart_edge_of_pos M o h).symm
    have hv : M.vert d = M.vert (posDart M o (M.edge d)) := by rw [← hx]
    have hw : M.vert ((M.rot⁻¹ * M.flip) d) =
        M.vert ((M.rot⁻¹ * M.flip) (posDart M o (M.edge d))) := by rw [← hx]
    have hy : M.flip d = M.flip (posDart M o (M.edge d)) := by rw [← hx]
    have h₁ : ((a (M.vert d))ᘁ ⊗ Z (M.edge d)) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) =
        ((a (M.vert (posDart M o (M.edge d))))ᘁ ⊗ Z (M.edge d)) ⊗
          a (M.vert ((M.rot⁻¹ * M.flip) (posDart M o (M.edge d)))) := by
      rw [← hv, ← hw]
    have h₂ : ((b (M.vert d))ᘁ ⊗ Z (M.edge d)) ⊗ b (M.vert ((M.rot⁻¹ * M.flip) d)) =
        ((b (M.vert (posDart M o (M.edge d))))ᘁ ⊗ Z (M.edge d)) ⊗
          b (M.vert ((M.rot⁻¹ * M.flip) (posDart M o (M.edge d)))) := by
      rw [← hv, ← hw]
    exact strand_cast_natural hp hn (Z (M.edge d)) hv hw hx hy h₁ h₂
  | false, h => by
    change loopConvAux o b Z d false h ≫ 𝟙 ((loopColour o b Z (M.edge d))ᘁ) =
      (((𝟙 (b (M.vert d)))ᘁ ▷ (Z (M.edge d))ᘁ) ⊗ₘ 𝟙 (b (M.vert ((M.rot⁻¹ * M.flip) d)))) ≫
        loopConvAux o b Z d false h
    rw [rightAdjointMate_id, id_whiskerRight, id_tensorHom_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end Conv

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The vertex in a face of the graph with loops whose colours are `a` next to the positive
darts and `b` next to the negative darts, with the morphism `κ d` in the corner after the
side `d`. -/
noncomputable def slideVertex (a b : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶
      cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (b (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗
        (cond (o.1 ((M.rot⁻¹ * M.flip) d)) (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          (b (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ)
    (Z : E → C) (f : F) (ψ : 𝟙_ C ⟶ boundaryWord M o base Z f) :
    𝟙_ C ⟶ listObj
      (fun d => mixed (o.1 d) (loopColour o a Z (M.edge d)) (loopColour o b Z (M.edge d)))
      (walk M (base f)) :=
  dressWord (A := leg M o Z)
      (P := fun d => (cond (o.1 d) (a (M.vert d)) (b (M.vert d)))ᘁ)
      (S := fun d => cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d)))
        (b (M.vert ((M.rot⁻¹ * M.flip) d)))) (⇑(M.rot⁻¹ * M.flip)) κ
      (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)
      (pivotalCoevaluation (cond (o.1 (base f)) (a (M.vert (base f))) (b (M.vert (base f)))))
      (eqToHom (congrArg (fun x => (cond (o.1 x) (a (M.vert x)) (b (M.vert x)))ᘁ ⊗
            cond (o.1 (base f)) (a (M.vert (base f))) (b (M.vert (base f))))
          (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f))) ≫
        ε_ (cond (o.1 (base f)) (a (M.vert (base f))) (b (M.vert (base f)))) _) ψ ≫
    listMap (fun d => slideConv o a b Z d (o.1 d) rfl) (walk M (base f))

/-- The vertex with loops of mixed colours, followed by the morphisms towards the colours `a`,
is the vertex of the graph with loops coloured `a`. -/
theorem slideVertex_toSource {a b : V → C} (hp : ∀ v, D → (b v ⟶ a v))
    (hn : ∀ v, D → (a v ⟶ b v))
    (κ : ∀ d : D, 𝟙_ C ⟶
      cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (b (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗
        (cond (o.1 ((M.rot⁻¹ * M.flip) d)) (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          (b (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ)
    (Z : E → C) (f : F) (ψ : 𝟙_ C ⟶ boundaryWord M o base Z f) :
    slideVertex o base a b κ Z f ψ ≫
        listMap (fun d => toSource (o.1 d) (slideMap o hp hn Z (M.edge d))) (walk M (base f)) =
      cornerVertex o base a (fun d => κ d ≫
        (mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ⊗ₘ
          (mixIn₁ (o.1 ((M.rot⁻¹ * M.flip) d))
            (hn (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)))ᘁ)) Z f ψ := by
  have hn0 : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) ≠ 0 :=
    (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _)).ne'
  dsimp only [slideVertex, cornerVertex, cornerDress]
  rw [Category.assoc, ← listMap_comp]
  have hleg : (fun d => slideConv o a b Z d (o.1 d) rfl ≫
      toSource (o.1 d) (slideMap o hp hn Z (M.edge d))) =
      fun d => (((mixIn₁ (o.1 d) (hn (M.vert d) d))ᘁ ▷ leg M o Z d) ⊗ₘ
          mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫
        loopConv o a Z d :=
    funext fun d => slideConv_toSource o hp hn Z d (o.1 d) rfl
  rw [hleg, listMap_comp, ← Category.assoc]
  congr 1
  exact dressWord_natural_strand_closing (A := leg M o Z) (⇑(M.rot⁻¹ * M.flip)) κ
    (fun d => (mixIn₁ (o.1 d) (hn (M.vert d) d))ᘁ)
    (fun d => mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) hn0 (base f)
    (mixIn₁ (o.1 (base f)) (hn (M.vert (base f)) (base f))) _ _ _ _
    (pivotalCoevaluation_dinatural _)
    (closing_cast_dinatural (X := fun d => cond (o.1 d) (a (M.vert d)) (b (M.vert d)))
      (Y := fun d => a (M.vert d)) (fun d => mixIn₁ (o.1 d) (hn (M.vert d) d))
      Function.iterate_minimalPeriod _ _) ψ

/-- The vertex with loops of mixed colours, followed by the morphisms towards the colours `b`,
is the vertex of the graph with loops coloured `b`. -/
theorem slideVertex_toTarget {a b : V → C} (hp : ∀ v, D → (b v ⟶ a v))
    (hn : ∀ v, D → (a v ⟶ b v))
    (κ : ∀ d : D, 𝟙_ C ⟶
      cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (b (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗
        (cond (o.1 ((M.rot⁻¹ * M.flip) d)) (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          (b (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ)
    (Z : E → C) (f : F) (ψ : 𝟙_ C ⟶ boundaryWord M o base Z f) :
    slideVertex o base a b κ Z f ψ ≫
        listMap (fun d => toTarget (o.1 d) (slideMap o hp hn Z (M.edge d))) (walk M (base f)) =
      cornerVertex o base b (fun d => κ d ≫
        (mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ⊗ₘ
          (mixIn₂ (o.1 ((M.rot⁻¹ * M.flip) d))
            (hp (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)))ᘁ)) Z f ψ := by
  have hn0 : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) ≠ 0 :=
    (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _)).ne'
  dsimp only [slideVertex, cornerVertex, cornerDress]
  rw [Category.assoc, ← listMap_comp]
  have hleg : (fun d => slideConv o a b Z d (o.1 d) rfl ≫
      toTarget (o.1 d) (slideMap o hp hn Z (M.edge d))) =
      fun d => (((mixIn₂ (o.1 d) (hp (M.vert d) d))ᘁ ▷ leg M o Z d) ⊗ₘ
          mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ≫
        loopConv o b Z d :=
    funext fun d => slideConv_toTarget o hp hn Z d (o.1 d) rfl
  rw [hleg, listMap_comp, ← Category.assoc]
  congr 1
  exact dressWord_natural_strand_closing (A := leg M o Z) (⇑(M.rot⁻¹ * M.flip)) κ
    (fun d => (mixIn₂ (o.1 d) (hp (M.vert d) d))ᘁ)
    (fun d => mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) hn0 (base f)
    (mixIn₂ (o.1 (base f)) (hp (M.vert (base f)) (base f))) _ _ _ _
    (pivotalCoevaluation_dinatural _)
    (closing_cast_dinatural (X := fun d => cond (o.1 d) (a (M.vert d)) (b (M.vert d)))
      (Y := fun d => b (M.vert d)) (fun d => mixIn₂ (o.1 d) (hp (M.vert d) d))
      Function.iterate_minimalPeriod _ _) ψ


end Vertex

section Space

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The value of the operator that adds loops with given corner morphisms on the class of a
coloured graph. -/
theorem cornerLoops_mk (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (Z : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base Z f) :
    cornerLoops k M o base a κ (mk k M o base Z ψ) =
      mk k M o base (loopColour o a Z) fun f => cornerVertex o base a κ Z f (ψ f) :=
  lift_mk ..

/-- Morphisms between the colours of the loops slide through the edges. Let the loops around
the vertices have the colours `a` where they meet a positive dart and `b` where they meet a
negative dart, with a morphism `κ d` in every corner. Composing the corner morphisms with
`hp : b v ⟶ a v` at their ends on negative darts (and with the dual of `hn : a v ⟶ b v` on the
dual strands) gives loops coloured `a`; composing them with `hn` at their ends on positive
darts (and with the dual of `hp`) gives loops coloured `b`; the two operators on the string-net
space are equal. The morphisms may depend on the dart at which the loop crosses an edge. -/
theorem cornerLoops_slide {a b : V → C} (hp : ∀ v, D → (b v ⟶ a v))
    (hn : ∀ v, D → (a v ⟶ b v))
    (κ : ∀ d : D, 𝟙_ C ⟶
      cond (o.1 d) (a (M.vert ((M.rot⁻¹ * M.flip) d))) (b (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗
        (cond (o.1 ((M.rot⁻¹ * M.flip) d)) (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          (b (M.vert ((M.rot⁻¹ * M.flip) d))))ᘁ) :
    cornerLoops k M o base a (fun d => κ d ≫
        (mixOut₁ (o.1 d) (hp (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ⊗ₘ
          (mixIn₁ (o.1 ((M.rot⁻¹ * M.flip) d))
            (hn (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)))ᘁ)) =
      cornerLoops k M o base b (fun d => κ d ≫
        (mixOut₂ (o.1 d) (hn (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ⊗ₘ
          (mixIn₂ (o.1 ((M.rot⁻¹ * M.flip) d))
            (hp (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)))ᘁ)) := by
  refine hom_ext fun Z ψ => ?_
  rw [cornerLoops_mk, cornerLoops_mk]
  simp only [← slideVertex_toSource o base hp hn κ, ← slideVertex_toTarget o base hp hn κ]
  exact mk_slide (slideMap o hp hn Z) (fun f => slideVertex o base a b κ Z f (ψ f))

end Space

end StringNet
