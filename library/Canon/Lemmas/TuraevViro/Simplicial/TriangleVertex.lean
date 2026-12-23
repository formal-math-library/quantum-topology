/-
The vertices in the triangles of a triangulated 3-manifold, read from their last corner.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipTriangle
import Canon.Lemmas.StringNet.FaceLetters
import Canon.Lemmas.StringNet.RebaseTrans
import Canon.Lemmas.TuraevViro.Extended.Composition.StateBasis

/-!
# Vertices of triangles read from the last corner

A triangle whose edges are directed from the larger to the smaller vertex and coloured by `A`, `B`
and `D` is read from its last corner as `A`, `D`, `Bᘁ` or, from the other side, as `B`, `Dᘁ`, `Aᘁ`.
The vertices of the two kinds are morphisms `B ⟶ A ⊗ D` and `A ⊗ D ⟶ B`, and the pairing of the two
sides of the triangle is the trace of their composite.

## Main definitions

* `TuraevViro.turnMerging`: a morphism `A ⊗ D ⟶ B` as a vertex, read from the last corner.

## Main results

* `TuraevViro.turnEquiv_turnMerging`, `TuraevViro.heq_turnWalk_turnMerging`: the same vertex, read
  from the first corner.
* `TuraevViro.faceDuality_turnMerging`, `TuraevViro.faceDuality_turnOutgoing`: the pairing of the
  two sides of a triangle.
-/

universe w v u t

noncomputable section

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet PivotalCategoryB StateSum

section Turn

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- A morphism `A ⊗ D ⟶ B` with the strands `A` and `D` turned to the end. -/
def turnMerging (A B D : C) : (A ⊗ D ⟶ B) →ₗ[k] (𝟙_ C ⟶ B ⊗ (Dᘁ : C) ⊗ (Aᘁ : C) ⊗ 𝟙_ C) where
  toFun h := turnOutgoing k B A (Dᘁ : C) (tensorRightHomEquiv A D (Dᘁ : C) B h)
  map_add' f g := by simp [tensorRightHomEquiv]
  map_smul' a f := by simp [tensorRightHomEquiv]

variable [PivotalCategoryB C]

/-- The vertex read from the first corner: the strands `A` and `D` come first. -/
theorem turnEquiv_turnMerging (A B D : C) (h : A ⊗ D ⟶ B) :
    turnEquiv B _ (turnMerging k A B D h) ≫ (α_ _ _ _).hom ≫
      (Dᘁ : C) ◁ ((ρ_ (Aᘁ : C)).hom ▷ B ≫ (Aᘁ : C) ◁ (ρ_ B).inv) = turnIncoming k A B D h := by
  let n : 𝟙_ C ⟶ (A ⊗ D) ⊗ (Dᘁ : C) ⊗ (Aᘁ : C) ⊗ 𝟙_ C := η_ A (Aᘁ : C) ≫
    ((ρ_ A).inv ≫ A ◁ η_ D (Dᘁ : C) ≫ (α_ A D (Dᘁ : C)).inv) ▷ (Aᘁ : C) ≫
      (α_ (A ⊗ D) (Dᘁ : C) (Aᘁ : C)).hom ≫ (A ⊗ D) ◁ (Dᘁ : C) ◁ (ρ_ (Aᘁ : C)).inv
  let G : (Aᘁ : C) ⟶ D ⊗ (Dᘁ : C) ⊗ (Aᘁ : C) ⊗ 𝟙_ C := (λ_ _).inv ≫ η_ D (Dᘁ : C) ▷ (Aᘁ : C) ≫
    (α_ _ _ _).hom ≫ D ◁ (Dᘁ : C) ◁ (ρ_ (Aᘁ : C)).inv
  have h1 : turnMerging k A B D h = n ≫ (h ⊗ₘ 𝟙 _) := by
    simp only [turnMerging, turnOutgoing, LinearMap.coe_mk, AddHom.coe_mk, tensorRightHomEquiv,
      Equiv.coe_fn_mk, tensorHom_id, n]
    monoidal
  have h2 : n ≫ (α_ A D _).hom = η_ A (Aᘁ : C) ≫ A ◁ G := by
    dsimp only [n, G]
    monoidal
  have h3 : (pivotalCoevaluation A ≫ G ▷ A) ≫ (α_ _ _ _).hom = η_ D (Dᘁ : C) ≫ D ◁ ((ρ_ _).inv ≫
      (Dᘁ : C) ◁ pivotalCoevaluation A ≫ (α_ _ _ _).inv ≫
        ((Dᘁ : C) ◁ (ρ_ (Aᘁ : C)).inv) ▷ A) := by
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ pivotalCoevaluation A ≫ η_ D (Dᘁ : C) ▷ ((Aᘁ : C) ⊗ A)) ⊗≫ 𝟙 _ := by
        dsimp only [G]
        monoidal
      _ = _ := by
        rw [whisker_exchange]
        monoidal
  rw [h1, turnEquiv_comp_tensorHom, turnEquiv_tensor, h2, turnEquiv_coevaluation_comp, h3,
    turnEquiv_coevaluation_comp]
  simp only [turnIncoming, LinearMap.coe_mk, AddHom.coe_mk, id_tensorHom]
  monoidal

end Turn

section Walk

open ShortProofs.TuraevViroExtended (turnList_three turnWalk_eq_turnList_singleton)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {V₀ V E F : Type t} [Finite V₀] {M : CombinatorialMapB V₀ V E F}
  {o : Orientation M} {X : E → C} {x y : V₀} {A B D : C}

/-- The vertex in a triangle, turned from its last corner to the first one. -/
theorem heq_turnWalk_turnMerging
    (hl : (walk M x).map (fun d => (o.1 d, X (M.edge d))) = [(true, B), (false, D), (false, A)])
    (hxy : (M.rot⁻¹ * M.flip) x = y) (h : M.face x = M.face y) {g : A ⊗ D ⟶ B}
    {ψ : 𝟙_ C ⟶ listObj (leg M o X) (walk M x)} (hψ : HEq ψ (turnMerging k A B D g)) :
    HEq (turnWalk M (leg M o X) h ψ) (turnIncoming k A B D g) := by
  subst hxy
  set n := M.rot⁻¹ * M.flip
  have h3 : Function.minimalPeriod n x = 3 := by
    have := congrArg List.length hl
    rwa [List.length_map, walk, List.length_iterate] at this
  have hn : n (n (n x)) = x := by
    have := Function.isPeriodicPt_minimalPeriod n x
    rwa [h3] at this
  have hx : walk M x = [x, n x, n (n x)] := by rw [walk, h3]; rfl
  have hy : walk M (n x) = [n x, n (n x), x] := by
    rw [walk, Function.minimalPeriod_apply (n.injective.mem_periodicPts x), h3]
    exact congrArg (fun z => [n x, n (n x), z]) hn
  have hne : n x ≠ x := fun h' => by
    have := nodup_walk M x
    rw [hx, h'] at this
    simp at this
  rw [hx] at hl
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, Prod.mk.injEq] at hl
  obtain ⟨⟨ox, Xx⟩, ⟨oy, Xy⟩, oz, Xz⟩ := hl
  have lx : B = leg M o X x := by rw [leg, ox, Xx]; rfl
  have ly : (Dᘁ : C) = leg M o X (n x) := by rw [leg, oy, Xy]; rfl
  have lz : (Aᘁ : C) = leg M o X (n (n x)) := by rw [leg, oz, Xz]; rfl
  have e : (B ⊗ (Dᘁ : C) ⊗ (Aᘁ : C) ⊗ 𝟙_ C : C) = listObj (leg M o X) (walk M x) := by
    rw [hx, lx, ly, lz]
  have e' : ((Dᘁ : C) ⊗ (Aᘁ : C) ⊗ B ⊗ 𝟙_ C : C) = listObj (leg M o X) (walk M (n x)) := by
    rw [hy, lx, ly, lz]
  obtain rfl : ψ = turnMerging k A B D g ≫ eqToHom e :=
    eq_of_heq (hψ.trans (comp_eqToHom_heq _ _).symm)
  rw [turnWalk_eq_turnList_singleton M _ h rfl hne (rest := [n x, n (n x)]) hx hy,
    turnList_three _ hx hy lx ly lz e e', turnEquiv_turnMerging]
  exact comp_eqToHom_heq _ _

end Walk

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two vertices joined by nested caps along three legs. -/
private theorem nestCap_vertices {A B D A' B' D' : C} [ExactPairing A A'] (n : 𝟙_ C ⟶ B ⊗ B')
    (h : A ⟶ B ⊗ D') (g : B ⟶ A ⊗ D) (eD : D' ⊗ D ⟶ 𝟙_ C) (eB : B ⊗ B' ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫
      ((η_ A A' ≫ h ▷ A' ≫ (α_ B D' A').hom ≫ B ◁ D' ◁ (ρ_ A').inv) ⊗ₘ
        (n ≫ g ▷ B' ≫ (α_ A D B').hom ≫ A ◁ D ◁ (ρ_ B').inv)) ≫
      ((B ◁ (D' ◁ (λ_ (A' ⊗ 𝟙_ C)).inv ≫ (α_ D' (𝟙_ C) (A' ⊗ 𝟙_ C)).inv) ≫
          (α_ B (D' ⊗ 𝟙_ C) (A' ⊗ 𝟙_ C)).inv) ≫ (B ⊗ D' ⊗ 𝟙_ C) ◁ (ρ_ A').hom) ▷
          (A ⊗ D ⊗ B' ⊗ 𝟙_ C) ≫ nestCap (ε_ A A')
        (((B ◁ (λ_ (D' ⊗ 𝟙_ C)).inv ≫ (α_ B (𝟙_ C) (D' ⊗ 𝟙_ C)).inv) ≫
            (B ⊗ 𝟙_ C) ◁ (ρ_ D').hom) ▷ (D ⊗ B' ⊗ 𝟙_ C) ≫ nestCap eD
          (((λ_ (B ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ B).hom) ▷ (B' ⊗ 𝟙_ C) ≫
            nestCap eB (ρ_ (𝟙_ C)).hom)) =
    n ≫ (g ≫ h ▷ D ≫ (α_ B D' D).hom ≫ B ◁ eD ≫ (ρ_ B).hom) ▷ B' ≫ eB := by
  simp only [tensorHom_def', nestCap]
  calc
    _ = n ≫ g ▷ B' ⊗≫ (η_ A A' ▷ A ⊗≫ (h ▷ (A' ⊗ A) ≫ (B ⊗ D') ◁ ε_ A A')) ▷ (D ⊗ B') ⊗≫
          B ◁ eD ▷ B' ⊗≫ eB := by
      monoidal
    _ = n ≫ g ▷ B' ⊗≫ (η_ A A' ▷ A ⊗≫ A ◁ ε_ A A') ▷ (D ⊗ B') ⊗≫ h ▷ (D ⊗ B') ⊗≫
          B ◁ eD ▷ B' ⊗≫ eB := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

end Pairing

section Trace

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]

/-- **The pairing of a triangle** from its two sides is the trace of the composite. -/
theorem pairing_turnMerging_turnOutgoing {A B D : C} (h : A ⊗ D ⟶ B) (g : B ⟶ A ⊗ D) :
    (λ_ (𝟙_ C)).inv ≫ (turnMerging k A B D h ⊗ₘ turnOutgoing k A B D g) ≫
      wordEval (fun p : Bool × C => signed p.1 p.2) (fun p => signed (!p.1) p.2)
        (fun p => signedDuality p.1 p.2) [(true, A), (true, D), (false, B)] =
      rightTrace (g ≫ h) := by
  have hD := (tensorRightHomEquiv A D (Dᘁ : C) B).symm_apply_apply h
  refine Eq.trans ?_ ((nestCap_vertices (A := A) (A' := (Aᘁ : C)) (η_ B (Bᘁ : C))
    (tensorRightHomEquiv A D (Dᘁ : C) B h) g (ε_ D (Dᘁ : C)) (pivotalEvaluation B)).trans ?_)
  · refine congrArg (_ ≫ _ ≫ ·) ?_
    rw [wordEval_cons, wordEval_cons, wordEval_cons]
    refine congrArg₂ (fun x y => x ▷ _ ≫ nestCap _ y) (Category.id_comp _)
      (congrArg₂ (fun x y => x ▷ _ ≫ nestCap _ y) (Category.id_comp _) ?_)
    exact congrArg (fun x => x ▷ _ ≫ nestCap _ _) (Category.id_comp _)
  · refine (congrArg (fun x => η_ B (Bᘁ : C) ≫ (g ≫ x) ▷ (Bᘁ : C) ≫ pivotalEvaluation B)
      hD).trans ?_
    simp only [rightTrace, pivotalEvaluation, comp_whiskerRight, Category.assoc]

end Trace

section Face

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {V₀ V E F : Type t} [Finite V₀]
  {M : CombinatorialMapB V₀ V E F} {o : Orientation M} {X : E → C}
  {base : {b : F → V₀ // ∀ f, M.face (b f) = f}} {f : F} {A B D : C} {g : B ⟶ A ⊗ D}
  {h : A ⊗ D ⟶ B}
  {φ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f}
  {ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f}

/-- The pairing of a triangle whose inner side has the letters `A`, `D`, `Bᘁ`. -/
theorem faceDuality_turnMerging
    (hl : faceLetters M o X base.1 f = [(true, A), (true, D), (false, B)])
    (hφ : HEq φ (turnMerging k A B D h)) (hψ : HEq ψ (turnOutgoing k A B D g)) :
    faceDuality M o k X base f φ ψ = sphericalTrace k B (g ≫ h) := by
  refine smul_id_injective k (id_ne_zero_of_bijective_algebraMap
    (IsFusion.unit_end (k := k) (C := C))) ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [← faceDuality_spec, sphericalTrace_smul_id, IsSpherical.leftTrace_eq_rightTrace,
    ← pairing_turnMerging_turnOutgoing (k := k)]
  refine pairing_congr ?_ ?_ ?_ hφ hψ
  · rw [boundaryWord_eq_letters, hl]
    rfl
  · rw [boundaryWord_mirror_eq_letters, hl]
    rfl
  · refine (heq_wordDuality_letters M o X base f).trans ?_
    rw [hl]
    exact HEq.rfl

/-- The pairing of a triangle whose inner side has the letters `B`, `Dᘁ`, `Aᘁ`. -/
theorem faceDuality_turnOutgoing
    (hl : faceLetters M o X base.1 f = [(true, B), (false, D), (false, A)])
    (hφ : HEq φ (turnOutgoing k A B D g)) (hψ : HEq ψ (turnMerging k A B D h)) :
    faceDuality M o k X base f φ ψ = sphericalTrace k B (g ≫ h) := by
  have key : ∀ {W W' : C} (e : W = W') (f : 𝟙_ C ⟶ W), HEq (f ≫ eqToHom e) f := by
    rintro W W' rfl f
    simp
  have hm := faceLetters_mirror M o X base f
  have e : boundaryWord M o base.1 X f = boundaryWord M.mirror.mirror
      (mirrorOrientation M.mirror (mirrorOrientation M o))
      (mirrorBase M.mirror (mirrorBase M base)).1 X f := by
    rw [boundaryWord_mirror_eq_letters, hm, boundaryWord_eq_letters, hl]
    rfl
  rw [← faceDuality_reverse k hm (φ' := ψ ≫ eqToHom e) (key e ψ) (HEq.refl φ)]
  exact faceDuality_turnMerging k (by rw [hm, hl]; rfl) ((key e ψ).trans hψ) hφ

end Face

end TuraevViro
