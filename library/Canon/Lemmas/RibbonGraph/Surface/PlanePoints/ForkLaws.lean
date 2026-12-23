/-
Fusing points in the plane is associative and unital.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.RowTracks

/-!
# Forks

Two points at the planes of a pair fuse, along the rows of the unit square, to one point of the
tensor product of their colours. The two ways of fusing three points differ by the associator and
the track of any motion of the three points in a row; fusing with a point of the unit colour made
from no point is, up to the unitor, the track of such a motion.

## Main definitions

* `RibbonGraphB.SkeinCat.pairRows₂`: two rows at the planes of a pair and the row of both.
* `RibbonGraphB.SkeinCat.fork`, `unitFork`: two points and no point fuse to one.

## Main statements

* `RibbonGraphB.SkeinCat.fork_assoc`, `fork_unit_left`, `fork_unit_right`.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Rows at the planes, one by one. -/
theorem rowObj_vec (X₀ X₁ : FreeMonoidalCategory (C × Bool)) :
    (![rowObj k θ X₀, rowObj k θ X₁] : Fin 2 → SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) =
      fun i => rowObj k θ (![X₀, X₁] i) := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

/-- **Two rows at the planes of a pair and the row of both.** -/
def pairRows₂ (X₀ X₁ : FreeMonoidalCategory (C × Bool)) :
    (pairJuxtapose k θ).obj ![rowObj k θ X₀, rowObj k θ X₁] ≅ rowObj k θ (X₀.tensor X₁) :=
  eqToIso (congrArg (pairJuxtapose k θ).obj (rowObj_vec k θ X₀ X₁)) ≪≫ pairRows k θ ![X₀, X₁]

theorem pairRows₂_hom (X₀ X₁ : FreeMonoidalCategory (C × Bool)) :
    (pairRows₂ k θ X₀ X₁).hom = eqToHom (congrArg (pairJuxtapose k θ).obj (rowObj_vec k θ X₀ X₁)) ≫
      (pairRows k θ ![X₀, X₁]).hom :=
  rfl

/-- A morphism after an identification and back. -/
theorem eq_eqToHom_loop_comp {D : Type*} [Category D] {P Q R : D} (f : P ⟶ R) (hQ : P = Q)
    (hP : Q = P) : f = eqToHom hQ ≫ eqToHom hP ≫ f := by
  subst hQ
  simp

/-- A pair, one by one. -/
theorem eq_vec₂ {α : Type*} (f : Fin 2 → α) : f = ![f 0, f 1] :=
  funext fun i => match i with | 0 => rfl | 1 => rfl

theorem pairRows_eq_pairRows₂ (X : Fin 2 → FreeMonoidalCategory (C × Bool)) :
    (pairRows k θ X).hom =
      eqToHom (congrArg (pairJuxtapose k θ).obj (eq_vec₂ fun i => rowObj k θ (X i))) ≫
        (pairRows₂ k θ (X 0) (X 1)).hom := by
  obtain ⟨X₀, X₁, rfl⟩ : ∃ X₀ X₁, X = ![X₀, X₁] := ⟨X 0, X 1, eq_vec₂ X⟩
  exact eq_eqToHom_loop_comp (pairRows k θ ![X₀, X₁]).hom
    (congrArg (pairJuxtapose k θ).obj (rowObj_vec k θ X₀ X₁).symm)
    (congrArg (pairJuxtapose k θ).obj (rowObj_vec k θ X₀ X₁))

/-- A commuting square, seen along equalities of objects. -/
theorem eqToHom_conj_comp_eq {D : Type*} [Category D] {P P' Q Q' R S : D} (hP : P' = P)
    (hQ : Q' = Q) {f : P ⟶ Q} {g : Q ⟶ R} {h : P ⟶ S} {l : S ⟶ R} (e : f ≫ g = h ≫ l) :
    (eqToHom hP ≫ f ≫ eqToHom hQ.symm) ≫ eqToHom hQ ≫ g = (eqToHom hP ≫ h) ≫ l := by
  subst hP hQ
  simpa using e

theorem isRowTrack_pairRows₂ {X₀ X₁ : FreeMonoidalCategory (C × Bool)} (h₀ : IsOutgoing X₀)
    (h₁ : IsOutgoing X₁) : IsRowTrack k θ (pairRows₂ k θ X₀ X₁).hom :=
  (isRowTrack_pairRows (k := k) (θ := θ) ![X₀, X₁] fun i =>
    match i with | 0 => h₀ | 1 => h₁).eqToHom_comp
      (congrArg (pairJuxtapose k θ).obj (rowObj_vec k θ X₀ X₁))

/-- Expressions at the two planes become the expressions beside each other. -/
theorem pairHom_comp_pairRows₂ {X₀ X₁ Y₀ Y₁ : FreeMonoidalCategory (C × Bool)}
    (D₀ : RibbonDiagramB C X₀ Y₀) (D₁ : RibbonDiagramB C X₁ Y₁) :
    (pairJuxtapose k θ).map (pairHom k θ (drawn k θ D₀) (drawn k θ D₁)) ≫
        (pairRows₂ k θ Y₀ Y₁).hom =
      (pairRows₂ k θ X₀ X₁).hom ≫ drawn k θ (D₀.tensor D₁) := by
  let D : ∀ i, RibbonDiagramB C (![X₀, X₁] i) (![Y₀, Y₁] i) := fun i =>
    match i with | 0 => D₀ | 1 => D₁
  have e : pairHom k θ (drawn k θ D₀) (drawn k θ D₁) =
      eqToHom (rowObj_vec k θ X₀ X₁) ≫ (fun i => drawn k θ (D i) :
        (fun i => rowObj k θ (![X₀, X₁] i)) ⟶ fun i => rowObj k θ (![Y₀, Y₁] i)) ≫
        eqToHom (rowObj_vec k θ Y₀ Y₁).symm := by
    funext i
    simp only [Pi.comp_apply, Functor.eqToHom_proj]
    match i with
    | 0 => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | 1 => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [e, pairRows₂_hom, pairRows₂_hom]
  simp only [Functor.map_comp, eqToHom_map]
  exact eqToHom_conj_comp_eq _ _ (pairJuxtapose_map_comp_pairRows k θ D)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
theorem isOutgoing_pointRow (a : C) : IsOutgoing (pointRow a) := fun z hz => by
  obtain rfl : z = (a, true) := List.mem_singleton.1 hz
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
theorem isOutgoing_unit : IsOutgoing (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
    :=
  fun _ hz => absurd hz List.not_mem_nil

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
theorem IsOutgoing.tensor {X Y : FreeMonoidalCategory (C × Bool)} (hX : IsOutgoing X)
    (hY : IsOutgoing Y) : IsOutgoing (X.tensor Y) := fun z hz =>
  (List.mem_append.1 hz).elim (hX z) (hY z)

/-- The coupon of the identity from two points to one. -/
abbrev joinCoupon (a b : C) :
    RibbonDiagramB C ((pointRow a).tensor (pointRow b)) (pointRow (a ⊗ b)) :=
  .coupon ((pointRow a).tensor (pointRow b)) (pointRow (a ⊗ b)) (𝟙 (a ⊗ b))

variable (hθ : TensorCat.IsRibbon θ)

/-- **Two points at the planes of a pair fuse to one.** -/
def fork (a b : C) :
    (pairJuxtapose k θ).obj ![rowObj k θ (pointRow a), rowObj k θ (pointRow b)] ≅
      rowObj k θ (pointRow (a ⊗ b)) :=
  pairRows₂ k θ (pointRow a) (pointRow b) ≪≫
    couponIso k θ hθ (U := (⊤ : Opens (ℝ × ℝ))) (fun _ _ => trivial) le_top
      ((pointRow a).tensor (pointRow b))

theorem fork_hom (a b : C) :
    (fork k θ hθ a b).hom =
      (pairRows₂ k θ (pointRow a) (pointRow b)).hom ≫ drawn k θ (joinCoupon a b) :=
  rfl

/-- **No point fuses to a point of the unit colour.** -/
def unitFork : rowObj k θ (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ≅
    rowObj k θ (pointRow (𝟙_ C)) :=
  couponIso k θ hθ (U := (⊤ : Opens (ℝ × ℝ))) (fun _ _ => trivial) le_top FreeMonoidalCategory.unit

theorem unitFork_hom :
    (unitFork k θ hθ).hom = drawn k θ
      (.coupon FreeMonoidalCategory.unit (pointRow (𝟙_ C)) (𝟙 (𝟙_ C))) :=
  rfl

variable {k θ}

include hθ in
theorem isRowTrack_id (X : FreeMonoidalCategory (C × Bool)) (hX : IsOutgoing X) :
    IsRowTrack k θ (𝟙 (rowObj k θ X)) := by
  rw [← drawn_id k θ, ← drawn_congr k θ hθ (D := RibbonDiagramB.struct (𝟙 X))
    (D' := RibbonDiagramB.id X) ((FreeMonoidalCategory.project _).map_id X)]
  exact isRowTrack_drawn_struct (𝟙 X) hX

theorem pairHom_isRowTrack {P Q P' Q' : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} {f : P ⟶ P'}
    {g : Q ⟶ Q'} (hf : IsRowTrack k θ f) (hg : IsRowTrack k θ g) :
    IsRowTrack k θ ((pairJuxtapose k θ).map (pairHom k θ f g)) :=
  IsRowTrack.pairJuxtapose_map fun i => match i with | 0 => hf | 1 => hg

/-- Fusing inside the first plane and then outside. -/
theorem fork_left_comp {P : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)}
    {X : FreeMonoidalCategory (C × Bool)} {a c : C} (g : P ⟶ rowObj k θ X)
    (D : RibbonDiagramB C X (pointRow a)) :
    (pairJuxtapose k θ).map (pairHom k θ (g ≫ drawn k θ D) (𝟙 (rowObj k θ (pointRow c)))) ≫
        (fork k θ hθ a c).hom =
      ((pairJuxtapose k θ).map (pairHom k θ g (𝟙 _)) ≫ (pairRows₂ k θ X (pointRow c)).hom) ≫
        drawn k θ ((D.tensor (.id (pointRow c))).comp (joinCoupon a c)) := by
  rw [show pairHom k θ (g ≫ drawn k θ D) (𝟙 (rowObj k θ (pointRow c))) =
      pairHom k θ g (𝟙 _) ≫ pairHom k θ (drawn k θ D) (drawn k θ (.id (pointRow c))) by
    rw [pairHom_comp, drawn_id, Category.id_comp], Functor.map_comp, fork_hom, Category.assoc,
    reassoc_of% (pairHom_comp_pairRows₂ k θ D (.id (pointRow c))), drawn_comp, Category.assoc]

/-- Fusing inside the second plane and then outside. -/
theorem fork_right_comp {P : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)}
    {X : FreeMonoidalCategory (C × Bool)} {a c : C} (g : P ⟶ rowObj k θ X)
    (D : RibbonDiagramB C X (pointRow c)) :
    (pairJuxtapose k θ).map (pairHom k θ (𝟙 (rowObj k θ (pointRow a))) (g ≫ drawn k θ D)) ≫
        (fork k θ hθ a c).hom =
      ((pairJuxtapose k θ).map (pairHom k θ (𝟙 _) g) ≫ (pairRows₂ k θ (pointRow a) X).hom) ≫
        drawn k θ (((RibbonDiagramB.id (pointRow a)).tensor D).comp (joinCoupon a c)) := by
  rw [show pairHom k θ (𝟙 (rowObj k θ (pointRow a))) (g ≫ drawn k θ D) =
      pairHom k θ (𝟙 _) g ≫ pairHom k θ (drawn k θ (.id (pointRow a))) (drawn k θ D) by
    rw [pairHom_comp, drawn_id, Category.id_comp], Functor.map_comp, fork_hom, Category.assoc,
    reassoc_of% (pairHom_comp_pairRows₂ k θ (.id (pointRow a)) D), drawn_comp, Category.assoc]

/-- **Fusing three points is associative** up to the associator and a motion in a row. -/
theorem fork_assoc (a b c : C)
    {m : (pairJuxtapose k θ).obj ![(pairJuxtapose k θ).obj
        ![rowObj k θ (pointRow a), rowObj k θ (pointRow b)], rowObj k θ (pointRow c)] ⟶
      (pairJuxtapose k θ).obj ![rowObj k θ (pointRow a), (pairJuxtapose k θ).obj
        ![rowObj k θ (pointRow b), rowObj k θ (pointRow c)]]} (hm : IsRowTrack k θ m) :
    (pairJuxtapose k θ).map (pairHom k θ (fork k θ hθ a b).hom (𝟙 _)) ≫
        (fork k θ hθ (a ⊗ b) c).hom ≫ (pointCoupon k θ hθ).map (α_ a b c).hom =
      m ≫ (pairJuxtapose k θ).map (pairHom k θ (𝟙 _) (fork k θ hθ b c).hom) ≫
        (fork k θ hθ a (b ⊗ c)).hom := by
  have ha := isOutgoing_pointRow a
  have hb := isOutgoing_pointRow b
  have hc := isOutgoing_pointRow c
  have key : ((pairJuxtapose k θ).map (pairHom k θ (pairRows₂ k θ (pointRow a) (pointRow b)).hom
        (𝟙 _)) ≫ (pairRows₂ k θ ((pointRow a).tensor (pointRow b)) (pointRow c)).hom) ≫
        drawn k θ (.struct (α_ (pointRow a) (pointRow b) (pointRow c)).hom) =
      m ≫ (pairJuxtapose k θ).map (pairHom k θ (𝟙 _)
        (pairRows₂ k θ (pointRow b) (pointRow c)).hom) ≫
        (pairRows₂ k θ (pointRow a) ((pointRow b).tensor (pointRow c))).hom :=
    (((pairHom_isRowTrack (isRowTrack_pairRows₂ k θ ha hb) (isRowTrack_id hθ _ hc)).comp
      (isRowTrack_pairRows₂ k θ (ha.tensor hb) hc)).comp
      (isRowTrack_drawn_struct _ ((ha.tensor hb).tensor hc))).unique
    (hm.comp ((pairHom_isRowTrack (isRowTrack_id hθ _ ha) (isRowTrack_pairRows₂ k θ hb hc)).comp
      (isRowTrack_pairRows₂ k θ ha (hb.tensor hc))))
  show _ ≫ _ ≫ drawn k θ (.coupon (pointRow ((a ⊗ b) ⊗ c)) (pointRow (a ⊗ (b ⊗ c)))
    (α_ a b c).hom) = _
  rw [fork_hom k θ hθ a b, fork_hom k θ hθ b c, reassoc_of% (fork_left_comp hθ _ (joinCoupon a b)),
    fork_right_comp hθ _ (joinCoupon b c), ← Category.assoc m, ← key]
  simp only [Category.assoc, drawn_comp]
  refine congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _) (drawn_congr k θ hθ ?_))
  show ((𝟙 (a ⊗ b) ⊗ₘ 𝟙 c) ≫ 𝟙 ((a ⊗ b) ⊗ c)) ≫ (α_ a b c).hom =
    (α_ a b c).hom ≫ (𝟙 a ⊗ₘ 𝟙 (b ⊗ c)) ≫ 𝟙 (a ⊗ (b ⊗ c))
  simp

/-- **Fusing with no point on the left** is the left unitor and a motion in a row. -/
theorem fork_unit_left (a : C)
    {m : (pairJuxtapose k θ).obj ![rowObj k θ FreeMonoidalCategory.unit, rowObj k θ (pointRow a)] ⟶
      rowObj k θ (pointRow a)} (hm : IsRowTrack k θ m) :
    (pairJuxtapose k θ).map (pairHom k θ (unitFork k θ hθ).hom (𝟙 _)) ≫
        (fork k θ hθ (𝟙_ C) a).hom ≫ (pointCoupon k θ hθ).map (λ_ a).hom = m := by
  have ha := isOutgoing_pointRow a
  show _ ≫ _ ≫ drawn k θ (.coupon (pointRow (𝟙_ C ⊗ a)) (pointRow a) (λ_ a).hom) = _
  rw [((isRowTrack_pairRows₂ k θ isOutgoing_unit ha).comp (isRowTrack_drawn_struct
      (λ_ (pointRow a)).hom (isOutgoing_unit.tensor ha))).unique hm |>.symm, unitFork_hom, fork_hom,
    ← drawn_id k θ, Category.assoc, reassoc_of% (pairHom_comp_pairRows₂ k θ _ (RibbonDiagramB.id
        (pointRow a))),
    drawn_comp, drawn_comp]
  refine congrArg (CategoryStruct.comp _) (drawn_congr k θ hθ ?_)
  show (𝟙 (𝟙_ C) ⊗ₘ 𝟙 a) ≫ 𝟙 (𝟙_ C ⊗ a) ≫ (λ_ a).hom = (λ_ a).hom
  simp

/-- **Fusing with no point on the right** is the right unitor and a motion in a row. -/
theorem fork_unit_right (a : C)
    {m : (pairJuxtapose k θ).obj ![rowObj k θ (pointRow a), rowObj k θ FreeMonoidalCategory.unit] ⟶
      rowObj k θ (pointRow a)} (hm : IsRowTrack k θ m) :
    (pairJuxtapose k θ).map (pairHom k θ (𝟙 _) (unitFork k θ hθ).hom) ≫
        (fork k θ hθ a (𝟙_ C)).hom ≫ (pointCoupon k θ hθ).map (ρ_ a).hom = m := by
  have ha := isOutgoing_pointRow a
  show _ ≫ _ ≫ drawn k θ (.coupon (pointRow (a ⊗ 𝟙_ C)) (pointRow a) (ρ_ a).hom) = _
  rw [((isRowTrack_pairRows₂ k θ ha isOutgoing_unit).comp (isRowTrack_drawn_struct
      (ρ_ (pointRow a)).hom (ha.tensor isOutgoing_unit))).unique hm |>.symm, unitFork_hom, fork_hom,
    ← drawn_id k θ, Category.assoc, reassoc_of% (pairHom_comp_pairRows₂ k θ (RibbonDiagramB.id
        (pointRow a)) _),
    drawn_comp, drawn_comp]
  refine congrArg (CategoryStruct.comp _) (drawn_congr k θ hθ ?_)
  show (𝟙 a ⊗ₘ 𝟙 (𝟙_ C)) ≫ 𝟙 (a ⊗ 𝟙_ C) ≫ (ρ_ a).hom = (ρ_ a).hom
  simp

end SkeinCat

end RibbonGraphB

end
