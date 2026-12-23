/-
The value of a graph on the boundary of a prism.
-/
import Canon.Lemmas.StringNet.FaceLetters
import Canon.Lemmas.StringNet.Planar.Rebase
import Canon.Lemmas.StringNet.Planar.RingEvaluation
import Canon.Lemmas.StringNet.TurnBack
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Faces
import Canon.Lemmas.TuraevViro.Extended.VerticalPair

/-!
# The value of a graph on the boundary of a prism

The graph dual to the boundary of a prism has a vertex in every square.  Its value is that of the
vertex in the polygon at the top, paired with the vertex in the polygon at the bottom whose legs are
passed by a strand that goes through the squares.

## Main results

* `TuraevViro.graphEvaluation_outerPrism`: the value, with the first sides of the squares at the
  bottom.
* `TuraevViro.graphEvaluation_prism`: the value, with the first sides that a product has.
-/

universe w v u

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet PivotalCategoryB Function

namespace TuraevViro

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem exists_heq {A B : C} (h : A = B) (ψ : 𝟙_ C ⟶ A) : ∃ φ : 𝟙_ C ⟶ B, HEq φ ψ := by
  subst h
  exact ⟨ψ, .rfl⟩

private theorem exists_heq_and {A B : C} {t : 𝟙_ C ⟶ A} {p : (𝟙_ C ⟶ B) → Prop}
    (hp : ∀ χ, HEq χ t → p χ) (h : B = A) : ∃ χ, HEq χ t ∧ p χ := by
  subst h
  exact ⟨t, .rfl, hp t .rfl⟩

private theorem pass_congr {P R A B T S : C} {c c' : A ⊗ B ⟶ 𝟙_ C} {e e' : P ⊗ R ⟶ 𝟙_ C}
    {v v' : 𝟙_ C ⟶ B ⊗ (R ⊗ (T ⊗ (S ⊗ 𝟙_ C)))} (hc : c = c') (he : e = e') (hv : v = v') :
    P ◁ contractLeg c v ≫ (α_ _ _ _).inv ≫ e ▷ _ ≫ (λ_ _).hom ≫ T ◁ (ρ_ _).hom =
      P ◁ contractLeg c' v' ≫ (α_ _ _ _).inv ≫ e' ▷ _ ≫ (λ_ _).hom ≫ T ◁ (ρ_ _).hom := by
  rw [hc, he, hv]

private theorem heq_closed {P Q W W' Z Z' : C} (hW : W = W') (hZ : Z = Z') (cl : 𝟙_ C ⟶ P ⊗ Q)
    {φ : 𝟙_ C ⟶ W} {φ' : 𝟙_ C ⟶ W'} (hφ : HEq φ φ') {t : P ⊗ (W ⊗ Q) ⟶ Z} {t' : P ⊗ (W' ⊗ Q) ⟶ Z'}
    (ht : HEq t t') : HEq (cl ≫ P ◁ ((λ_ Q).inv ≫ φ ▷ Q) ≫ t)
      (cl ≫ P ◁ ((λ_ Q).inv ≫ φ' ▷ Q) ≫ t') := by
  subst hW hZ hφ ht
  rfl

variable [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

/-- In a spherical category a strand may be closed on either side. -/
theorem coevaluation_comp_pivotalEvaluation {A : C} (g : (Aᘁ : C) ⟶ (Aᘁ : C)) :
    η_ A (Aᘁ : C) ≫ A ◁ g ≫ pivotalEvaluation A =
      pivotalCoevaluation A ≫ g ▷ A ≫ ε_ A (Aᘁ : C) := by
  obtain ⟨f, rfl⟩ := rightAdjointMate_surjective g
  rw [rightAdjointMate_comp_evaluation, ← Category.assoc, coevaluation_comp_rightAdjointMate,
    Category.assoc]
  exact (Cylinder.rightTrace_eq_comp_pivotalEvaluation f).symm.trans
    ((IsSpherical.leftTrace_eq_rightTrace f).symm.trans (Cylinder.leftTrace_eq_comp_evaluation f))

end General

variable {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (o : Orientation N)
  (b : {s : F → D // ∀ f, N.face (s f) = f}) (f : F)

/-- First sides of the faces of a prism, seen from outside; those of the squares are at the
bottom. -/
def outerBase : {s : Bool ⊕ {x // N.face x = f} → PrismDart × {x // N.face x = f} //
    ∀ i, (outerPrism N f).face (s i) = i} :=
  ⟨fun
    | .inl false => (.lower, ⟨b.1 f, b.2 f⟩)
    | .inl true => (.upper, (nextSide N f).symm ⟨b.1 f, b.2 f⟩)
    | .inr x => (.bottom, x), by rintro ((_ | _) | x) <;> rfl⟩

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (X : E → C) (a : V → C) (X' : E → C)

/-- The value of the graph dual to the boundary of a prism, with the first sides of the squares at
the bottom. -/
theorem graphEvaluation_outerPrism (q : ∀ x, 𝟙_ C ⟶ squareWord N X a X' o x)
    (u : 𝟙_ C ⟶ boundaryWord N o b.1 X f)
    (φ : 𝟙_ C ⟶ boundaryWord N.mirror (mirrorOrientation N o) (mirrorBase N b).1 X' f)
    (ψ : ∀ i, 𝟙_ C ⟶ boundaryWord (outerPrism N f) (outerOrientation N o f) (outerBase N b f).1
      (prismLabel N X a X' f) i)
    (hu : HEq (ψ (.inl false)) u) (hφ : HEq (ψ (.inl true)) φ)
    (hq : ∀ x : {x // N.face x = f}, HEq (ψ (.inr x)) (q x))
    (h : (outerPrism N f).HasGenus 0) :
    graphEvaluation k (outerPrism N f) h (outerOrientation N o f) (outerBase N b f)
        (prismLabel N X a X' f) ψ =
      faceDuality N o k X' b f φ (passedVertex N X a X' o b f
        (fun x => squarePass N X a X' o x (q x)) u) := by
  let x₀ : {x // N.face x = f} := ⟨b.1 f, b.2 f⟩
  let n := minimalPeriod (nextSide N f) x₀
  let L := leg (outerPrism N f) (outerOrientation N o f) (prismLabel N X a X' f)
  have hn : 0 < n :=
    minimalPeriod_pos_of_mem_periodicPts ((nextSide N f).injective.mem_periodicPts _)
  have h₀ := walk_outerPrism_lower N f x₀
  have h₁ : ((walk (outerPrism N f) (.upper, (nextSide N f).symm x₀)).reverse.map
      (outerPrism N f).flip) = (List.iterate (nextSide N f) x₀ n).map (PrismDart.top, ·) := by
    rw [walk_outerPrism_upper, List.reverse_reverse, List.map_map]
    rfl
  obtain ⟨φ₀, hφ₀⟩ := exists_heq (B := listObj (fun x => L (.lower, x))
    (List.iterate (nextSide N f) x₀ n)) ((congrArg (listObj L) h₀).trans (listObj_map _ _ _))
      (ψ (.inl false))
  have hd : (Sum.inl false :: ((List.iterate (nextSide N f) x₀ n).map
      (Sum.inr : _ → Bool ⊕ {x // N.face x = f}) ++ [Sum.inl true])).Nodup := by
    have h := (List.nodup_map_iff (f := (Sum.inr : _ → Bool ⊕ {x // N.face x = f}))
      Sum.inr_injective).2 (CombinatorialMapB.nodup_iterate_minimalPeriod (nextSide N f) x₀)
    simp [List.nodup_append, h, n]
  have ha : ∀ i, i ∈ Sum.inl false :: ((List.iterate (nextSide N f) x₀ n).map
      (Sum.inr : _ → Bool ⊕ {x // N.face x = f}) ++ [Sum.inl true]) := by
    rintro ((_ | _) | x)
    · simp
    · simp
    · have h := (mem_walk_base_iff N b.2 f x.1).2 x.2
      rw [walk_eq_map_val N f x₀] at h
      obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
      obtain rfl := Subtype.ext hyx
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hy))
  have h1 := Contraction.graphEvaluation_ring k h (outerOrientation N o f) (outerBase N b f)
    (prismLabel N X a X' f) ψ (ι := {x // N.face x = f}) (s := nextSide N f)
    (B := (PrismDart.bottom, ·)) (R := (PrismDart.up, ·)) (T := (PrismDart.top, ·)) (W := Sum.inr)
    (walk_outerPrism_bottom N f) (x := x₀) (f₀ := .inl false) (f₁ := .inl true) hn
    iterate_minimalPeriod h₀ h₁ hd ha (E' := HasRightDual.exact (X := a (N.vert (b.1 f))))
    (Category.id_comp _).symm (pivotalCoevaluation (a (N.vert (b.1 f)))) (fun g => by
      refine Eq.trans ?_ ((coevaluation_comp_pivotalEvaluation g).trans ?_)
      · exact congrArg (_ ≫ _ ◁ g ≫ ·) ((Category.id_comp _).trans (Category.id_comp _))
      · exact congrArg (_ ≫ g ▷ _ ≫ ·) (Category.id_comp _).symm) φ₀ hφ₀
  obtain ⟨χ, hχ, h2⟩ := exists_heq_and h1 ((boundaryWord_mirror _ _ _ _ _).trans
    ((listObj_map L _ _).symm.trans ((congrArg (listObj L) h₁).trans (listObj_map _ _ _))))
  rw [h2]
  refine faceDuality_reverse k ?_ ?_ hφ
  · change (walk (outerPrism N f) (.upper, (nextSide N f).symm x₀)).map _ =
      ((walk N x₀).map _).reverse.map _
    rw [walk_outerPrism_upper, walk_eq_map_val N f x₀, ← List.map_reverse, ← List.map_reverse,
      ← List.map_reverse, List.map_map, List.map_map, List.map_map]
    rfl
  · have hw : ∀ A : D → C, listObj (fun x : {x // N.face x = f} => A x)
        (List.iterate (nextSide N f) x₀ n) = listObj A (walk N (b.1 f)) := fun A =>
      (listObj_map A _ _).symm.trans (congrArg (listObj A) (walk_eq_map_val N f x₀).symm)
    have hm : minimalPeriod (⇑(N.rot⁻¹ * N.flip)) (b.1 f) = n := by
      have h := congrArg List.length (walk_eq_map_val N f x₀)
      rwa [List.length_map, List.length_iterate, List.length_iterate] at h
    have hT : ∀ x : {x // N.face x = f}, Contraction.pass (s := nextSide N f)
        (B := (PrismDart.bottom, ·)) (R := (PrismDart.up, ·)) (T := (PrismDart.top, ·))
        (W := Sum.inr) (legPairing (outerOrientation N o f) (prismLabel N X a X' f)) ψ
          (walk_outerPrism_bottom N f) x = squarePass N X a X' o x (q x) := by
      intro x
      have h2 : ∀ {A B : C} (h : A = B) (ψ : 𝟙_ C ⟶ A) (q : 𝟙_ C ⟶ B), HEq ψ q →
          ψ ≫ eqToHom h = q := by
        rintro A _ rfl ψ q h
        rw [eqToHom_refl, Category.comp_id, eq_of_heq h]
      have h3 : ψ (.inr x) ≫ (castIso L (walk_outerPrism_bottom N f x)).hom = q x :=
        h2 (congrArg (listObj L) (walk_outerPrism_bottom N f x)) _ _ (hq x)
      have h4 : ∀ (b : Bool) (Z : C)
          (h : signed b Z ⊗ signed (!b) Z = signed (!!b) Z ⊗ signed (!b) Z),
          eqToHom h ≫ signedPairing (!b) Z = (signedDualityBack b Z).evaluation := by
        rintro (_ | _) Z h <;> exact Category.id_comp _
      have h5 : legPairing (outerOrientation N o f) (prismLabel N X a X' f) (.bottom, x) =
          (signedDualityBack (o.1 x) (X (N.edge x))).evaluation :=
        h4 (o.1 x) (X (N.edge x)) (by rw [Bool.not_not])
      have h6 : legPairing (outerOrientation N o f) (prismLabel N X a X' f) (.up, x) =
          ε_ (a (N.vert x)) ((a (N.vert x))ᘁ : C) := Category.id_comp _
      exact pass_congr h5 h6 h3
    have key : ∀ (m : ℕ) (_ : m = n) (ev' : ((a (N.vert ((⇑(nextSide N f))^[n] x₀).1))ᘁ : C) ⊗
        a (N.vert (b.1 f)) ⟶ 𝟙_ C) (ev : ((a (N.vert ((⇑(N.rot⁻¹ * N.flip))^[m] (b.1 f))))ᘁ : C) ⊗
          a (N.vert (b.1 f)) ⟶ 𝟙_ C), HEq ev' ev →
        HEq (passThread (A := fun x : {x // N.face x = f} => leg N o X x.1)
            (B := fun x : {x // N.face x = f} => leg N o X' x.1)
            (P := fun x : {x // N.face x = f} => ((a (N.vert x.1))ᘁ : C)) (nextSide N f)
            (Contraction.pass (s := nextSide N f) (B := (PrismDart.bottom, ·))
              (R := (PrismDart.up, ·)) (T := (PrismDart.top, ·)) (W := Sum.inr)
              (legPairing (outerOrientation N o f) (prismLabel N X a X' f)) ψ
                (walk_outerPrism_bottom N f)) n x₀ ev')
          (passThread (N.rot⁻¹ * N.flip) (fun x => squarePass N X a X' o x (q x)) m (b.1 f)
            ev) := by
      rintro m rfl
      exact heq_passThread (g := (Subtype.val : {x // N.face x = f} → D))
        (s := ⇑(N.rot⁻¹ * N.flip)) (fun _ => rfl) (A := leg N o X) (B := leg N o X')
        (P := fun x => ((a (N.vert x))ᘁ : C)) _ (fun x => squarePass N X a X' o x (q x))
        (fun x => heq_of_eq (hT x)) _ _ _ rfl
    refine hχ.trans (heq_closed (hw (leg N o X)) (hw (leg N o X')) _ (hφ₀.trans hu)
      (key _ hm _ _ ?_))
    have h7 : ∀ {P P' P₁ Q : C} (h : P = P') (h' : P₁ ⊗ Q = P' ⊗ Q) (_ : P = P₁)
        (e e' : P' ⊗ Q ⟶ 𝟙_ C), e = e' → HEq (eqToHom h ▷ Q ≫ e) (eqToHom h' ≫ e') := by
      rintro P _ _ Q rfl h' rfl e _ rfl
      simp
    exact h7 _ _ (congrArg (fun x => ((a (N.vert x))ᘁ : C)) ((congrArg Subtype.val
      (iterate_minimalPeriod (f := ⇑(nextSide N f)) (x := x₀))).trans
        iterate_minimalPeriod.symm)) _ _ (Category.id_comp _)

/-- **The value of the graph dual to the boundary of a prism**, with the first sides that a product
has. -/
theorem graphEvaluation_prism (q : ∀ x, 𝟙_ C ⟶ squareWord N X a X' o x)
    {Z : {x // N.face x = f} × Bool ⊕ {x // N.face x = f} → C} (hZ : Z = prismLabel N X a X' f)
    (u : 𝟙_ C ⟶ boundaryWord N o b.1 X f)
    (φ : 𝟙_ C ⟶ boundaryWord N.mirror (mirrorOrientation N o) (mirrorBase N b).1 X' f)
    (ψ : ∀ i, 𝟙_ C ⟶ boundaryWord (outerPrism N f) (outerOrientation N o f)
      (mirrorBase (prism (nextSide N f) (sameCycle_nextSide N f)) ((productFirstSides N o b).1 f)).1
        Z i)
    (hu : HEq (ψ (.inl false)) u) (hφ : HEq (ψ (.inl true)) φ)
    (hn : ∀ x : {x // N.face x = f}, o.1 x = false → HEq (ψ (.inr x)) (q x))
    (hp : ∀ x : {x // N.face x = f}, o.1 x = true →
      HEq (ψ (.inr x)) (turnList (fun c : C => c) [_] [_, _, _] rfl rfl (q x)))
    (h : (outerPrism N f).HasGenus 0) :
    graphEvaluation k (outerPrism N f) h (outerOrientation N o f)
        (mirrorBase (prism (nextSide N f) (sameCycle_nextSide N f)) ((productFirstSides N o b).1 f))
        Z ψ =
      faceDuality N o k X' b f φ (passedVertex N X a X' o b f
        (fun x => squarePass N X a X' o x (q x)) u) := by
  subst hZ
  let b' := mirrorBase (prism (nextSide N f) (sameCycle_nextSide N f))
    ((productFirstSides N o b).1 f)
  let L := leg (outerPrism N f) (outerOrientation N o f) (prismLabel N X a X' f)
  have h1 := graphEvaluation_turnWalk k h (outerOrientation N o f) (outerBase N b f) b'
    (prismLabel N X a X' f) fun i =>
      (turnWalk (outerPrism N f) L (((outerBase N b f).2 i).trans (b'.2 i).symm)).symm (ψ i)
  simp only [L, Equiv.apply_symm_apply] at h1
  refine h1.trans (graphEvaluation_outerPrism N o b f k X a X' q u φ _ ?_ ?_ (fun x => ?_) h)
  · exact (heq_turnWalk_symm _ _ (congrArg (PrismDart.lower, ·)
      ((nextSide N f).apply_symm_apply _)).symm _).trans hu
  · exact (heq_turnWalk_symm _ _ rfl _).trans hφ
  · cases hx : o.1 x
    · refine (heq_turnWalk_symm _ _ (Eq.trans (congrArg (prismRot (nextSide N f))
        (prismBase_inr_of_neg N o b hx)) ?_).symm _).trans (hn x hx)
      exact congrArg (PrismDart.bottom, ·) ((nextSide N f).symm_apply_apply x)
    · exact heq_turnWalk_symm_four L _ (walk_outerPrism_bottom N f x)
        (congrArg (prismRot (nextSide N f)) (prismBase_inr_of_pos N o b hx)) (hp x hx)

end TuraevViro
