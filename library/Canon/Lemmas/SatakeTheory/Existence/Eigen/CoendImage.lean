import Canon.Lemmas.SatakeTheory.Existence.Eigen.FinalGenerators
import Canon.Lemmas.SatakeTheory.Existence.Eigen.StepProduct
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique

/-!
# Convolution of final arrows to coends

Let `r` be a monoidal functor to the objects over one label, and let the values `T (r A)` of a
functor be the coends of `U ↦ G (A, U, U)` for a monoidal functor `G` of three variables, with its
products.  When the objects of the source have duals, the values `G (1, 1, U)` generate, so arrows
to the values of `T` from those of a functor `F` are final when `F` is fully faithful and has only
one arrow to the summands of the simple objects other than the unit.  The convolution of two such
arrows is such an arrow: the sources of the final arrows have the products of `r`.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Loregian, Coend calculus, arXiv:1501.02503, Definitions 1.1.4, 1.1.6 (arXiv v5).

## Main definitions and results

* `SatakeTheory.IsCoendImage r T G V κ`: the values of `T` at `r` are the coends of `G`.
* `SatakeTheory.IsCoendImage.exists_isGenerator`: the values `G (1, 1, U)` generate.
* `SatakeTheory.IsCoendImage.exists_isFinalFrom_mul`: the products of final arrows are final.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ v u

open CategoryTheory Functor Opposite MonoidalCategory InfinityCat LanglandsStatement
  FactorisationOperad
open scoped CategoryTheory.Prod
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {𝒴 : Type u₃} [Category.{v₃} 𝒴] {Q : 𝒴 ⥤ FactorisationOperad.{w}}
  {ℳ : Type u} [Category.{v} ℳ] {M : ℳ ⥤ FactorisationOperad.{w}}

namespace OneLabelFunctor

variable (F : OneLabelFunctor C P)

/-- The pairs of values of a monoidal functor. -/
abbrev stepPair (V W : C) :
    StepPair P (F.toFunctor.obj V) (F.toFunctor.obj W) (F.toFunctor.obj (V ⊗ W)) :=
  ⟨F.pair V W, F.fst V W, F.snd V W, F.mul V W, F.isStronglyCocartesian_fst V W,
    F.isStronglyCocartesian_snd V W, (F.isStronglyCocartesian_mul V W).toIsHomLift⟩

theorem isUniversal_stepPair (V W : C) : (F.stepPair V W).IsUniversal :=
  ⟨F.isStronglyCocartesian_mul V W⟩

/-- Maps induce maps of convolutions. -/
theorem induces (hP : HasTuples P) {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') :
    (F.stepPair V W).Induces (F.stepPair V' W') (F.toFunctor.map f) (F.toFunctor.map g)
      (F.toFunctor.map (f ⊗ₘ g)) := by
  obtain ⟨h, hh, h₁, h₂⟩ := exists_map_pair (F := F) hP f g
  exact ⟨h, hh, h₁, h₂, F.mul_natural f g h h₁ h₂⟩

/-- The associator compares the two convolutions of three values. -/
theorem associates (U V W : C) :
    (F.stepPair U V).Associates (F.stepPair (U ⊗ V) W) (F.stepPair V W) (F.stepPair U (V ⊗ W))
      (F.toFunctor.map (α_ U V W).hom) := by
  intro _ a b l r _ _ _ _ hab l₁ l₂ r₁ r₂
  exact F.mul_assoc a b l r hab l₁ l₂ r₁ r₂

end OneLabelFunctor

/-- A universal arrow followed by an isomorphism over one step is universal. -/
theorem isStronglyCocartesian_comp_fiber {Z : ℳ} {R : FactorisationOperad.{w}} {f : R ⟶ steps 1}
    {x y : M.Fiber (steps 1)} {m : Z ⟶ x.1} (hm : M.IsStronglyCocartesian f m) (e : x ⟶ y)
    [IsIso e] : M.IsStronglyCocartesian f (m ≫ e.1) := by
  have := e.2
  have : IsIso e.1 := (Fiber.fiberInclusion (p := M) (S := steps 1)).map_isIso e
  exact isStronglyCocartesian_comp_isIso _ _ _

/-- Maps over one step out of a sum are families of maps. -/
theorem IsSumOver.existsUnique_fiber {Λ : Type*} {x z : M.Fiber (steps 1)}
    {F : Λ → M.Fiber (steps 1)} {i : ∀ l, F l ⟶ x} (hi : IsSumOver M (steps 1) fun l => (i l).1)
    (φ : ∀ l, F l ⟶ z) : ∃! ψ : x ⟶ z, ∀ l, i l ≫ ψ = φ l := by
  obtain ⟨ψ, ⟨hψ, hiψ⟩, hu⟩ := hi (𝟙 (steps 1)) (fun _ => Option.some_ne_none _) z.2
    (fun l => (φ l).1) fun l => (φ l).2
  exact ⟨⟨ψ, hψ⟩, fun l => Subtype.ext (hiψ l), fun ψ' h' =>
    Subtype.ext (hu ψ'.1 ⟨ψ'.2, fun l => congrArg Subtype.val (h' l)⟩)⟩

/-- The values of a functor `T` at a monoidal functor `r` are the coends of a monoidal functor of
three variables, with its products. -/
structure IsCoendImage (r : OneLabelFunctor C P) (T : 𝒳 ⥤ ℳ) (G : OneLabelFunctor (C × (Cᵒᵖ × C)) M)
    {Λ : Type*} (V : Λ → C)
    (κ : ∀ A U, G.toFunctor.obj (A, (op U, U)) ⟶ T.obj (r.toFunctor.obj A)) : Prop where
  isHomLift (A U : C) : M.IsHomLift (𝟙 (steps 1)) (κ A U)
  keepsMembers {n : ℕ} (i : Fin n) (x : 𝒳) : KeepsAt P M T (singleStep i) x
  natural {A B : C} (f : A ⟶ B) (U : C) :
    G.toFunctor.map (f ×ₘ 𝟙 (op U, U)) ≫ κ B U = κ A U ≫ T.map (r.toFunctor.map f)
  isDinatural (A : C) ⦃U W : C⦄ (f : U ⟶ W) :
    G.toFunctor.map (𝟙 A ×ₘ (f.op ×ₘ 𝟙 U)) ≫ κ A U =
      G.toFunctor.map (𝟙 A ×ₘ (𝟙 (op W) ×ₘ f)) ≫ κ A W
  keepsSums (A : C) : KeepsSums M fun l => κ A (V l)
  mul (A B U W : C) (h : G.pair (A, (op U, U)) (B, (op W, W)) ⟶ T.obj (r.pair A B)) :
    M.IsHomLift (𝟙 (steps 2)) h → h ≫ T.map (r.fst A B) = G.fst _ _ ≫ κ A U →
      h ≫ T.map (r.snd A B) = G.snd _ _ ≫ κ B W →
        h ≫ T.map (r.mul A B) = G.mul _ _ ≫ κ (A ⊗ B) (U ⊗ W)

namespace IsCoendImage

variable {r : OneLabelFunctor C P} {T : 𝒳 ⥤ ℳ} {G : OneLabelFunctor (C × (Cᵒᵖ × C)) M} {Λ : Type*}
  {V : Λ → C} {κ : ∀ A U, G.toFunctor.obj (A, (op U, U)) ⟶ T.obj (r.toFunctor.obj A)}

theorem isHomLift_map (hT : T ⋙ M = P) {R S : FactorisationOperad.{w}} (f : R ⟶ S) {x y : 𝒳}
    (φ : x ⟶ y) (hφ : P.IsHomLift f φ) : M.IsHomLift f (T.map φ) := by
  subst hT
  exact isHomLift_map_of_comp T M f φ

/-- The pairs of images. -/
abbrev imagePair (h : IsCoendImage (M := M) r T G V κ) (hT : T ⋙ M = P) (A B : C) :
    StepPair M (T.obj (r.toFunctor.obj A)) (T.obj (r.toFunctor.obj B))
      (T.obj (r.toFunctor.obj (A ⊗ B))) :=
  ⟨T.obj (r.pair A B), T.map (r.fst A B), T.map (r.snd A B), T.map (r.mul A B),
    r.isStronglyCocartesian_map_fst h.keepsMembers A B,
    r.isStronglyCocartesian_map_snd h.keepsMembers A B,
    isHomLift_map hT _ _ (r.isStronglyCocartesian_mul A B).toIsHomLift⟩

/-- Maps induce maps of images. -/
theorem induces_imagePair (h : IsCoendImage (M := M) r T G V κ) (hT : T ⋙ M = P) (hP : HasTuples P)
    {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (h.imagePair hT A B).Induces (h.imagePair hT A' B') (T.map (r.toFunctor.map f))
      (T.map (r.toFunctor.map g)) (T.map (r.toFunctor.map (f ⊗ₘ g))) := by
  obtain ⟨k, hk, h₁, h₂, h₃⟩ := r.induces hP f g
  refine ⟨T.map k, isHomLift_map hT _ k hk, ?_, ?_, ?_⟩
  all_goals exact (T.map_comp _ _).symm.trans ((congrArg T.map ‹_›).trans (T.map_comp _ _))

/-- The associator compares the two products of three images. -/
theorem associates_imagePair (h : IsCoendImage (M := M) r T G V κ) (hT : T ⋙ M = P)
    (hP : HasStepTuples P) (hM : HasStepTuples M) (A B B' : C) :
    (h.imagePair hT A B).Associates (h.imagePair hT (A ⊗ B) B') (h.imagePair hT B B')
      (h.imagePair hT A (B ⊗ B')) (T.map (r.toFunctor.map (α_ A B B').hom)) := by
  intro _ a b l l' _ _ _ _ hab l₁ l₂ l₁' l₂'
  exact r.map_mul_assoc hT h.keepsMembers hP hM a b l l' hab l₁ l₂ l₁' l₂'

/-- The arrows from the values on the diagonals induce those of their products. -/
theorem induces_incl (h : IsCoendImage (M := M) r T G V κ) (hT : T ⋙ M = P) (hM : HasStepTuples M)
    (A B U W : C) : (G.stepPair (A, (op U, U)) (B, (op W, W))).Induces (h.imagePair hT A B) (κ A U)
      (κ B W) (κ (A ⊗ B) (U ⊗ W)) := by
  have := h.isHomLift
  have := r.isStronglyCocartesian_map_fst h.keepsMembers
  have := r.isStronglyCocartesian_map_snd h.keepsMembers
  have := G.isStronglyCocartesian_fst
  have := G.isStronglyCocartesian_snd
  obtain ⟨k, ⟨hk, k₁, k₂⟩, -⟩ := hM.existsUnique_pair (T.map (r.fst A B)) (T.map (r.snd A B))
    (𝟙 (steps 2)) (G.fst (A, (op U, U)) (B, (op W, W)) ≫ κ A U) (G.snd _ _ ≫ κ B W)
  exact ⟨k, hk, k₁, k₂, h.mul A B U W k hk k₁ k₂⟩

/-- Maps to a value on the diagonal, followed by its arrow. -/
theorem map_comp_incl (h : IsCoendImage (M := M) r T G V κ) {A B U U' W : C} (f : A ⟶ B)
    (g : W ⟶ U) (k : U' ⟶ W) : G.toFunctor.map (f ×ₘ (g.op ×ₘ k)) ≫ κ B W =
      G.toFunctor.map (𝟙 A ×ₘ (𝟙 (op U) ×ₘ (k ≫ g))) ≫ κ A U ≫ T.map (r.toFunctor.map f) := by
  have e₁ : (f ×ₘ (g.op ×ₘ k) : (A, (op U, U')) ⟶ (B, (op W, W))) =
      (𝟙 A ×ₘ (𝟙 (op U) ×ₘ k)) ≫ (𝟙 A ×ₘ (g.op ×ₘ 𝟙 W)) ≫ (f ×ₘ 𝟙 (op W, W)) := by simp
  have e₂ : (𝟙 A ×ₘ (𝟙 (op U) ×ₘ (k ≫ g)) : (A, (op U, U')) ⟶ (A, (op U, U))) =
      (𝟙 A ×ₘ (𝟙 (op U) ×ₘ k)) ≫ (𝟙 A ×ₘ (𝟙 (op U) ×ₘ g)) := by simp
  rw [e₁, e₂, G.toFunctor.map_comp, G.toFunctor.map_comp, G.toFunctor.map_comp, Category.assoc,
    Category.assoc, Category.assoc, h.natural, reassoc_of% h.isDinatural A g]

variable (h : IsCoendImage (M := M) r T G V κ) (hT : T ⋙ M = P) (hP : HasTuples P)
  (hM : HasTuples M) (t : StepProduct M)

/-- The functor and the monoidal functor of three variables on the objects over one step. -/
def diagonalSystem : DiagonalSystem t.toAssocProduct C :=
  have hM' := hM.hasStepTuples
  let K : C ⥤ M.Fiber (steps 1) :=
    { obj := fun A => ⟨T.obj (r.toFunctor.obj A),
        @IsHomLift.codomain_eq _ _ _ _ M _ _ _ _ (𝟙 (steps 1)) (κ A A) (h.isHomLift A A)⟩
      map := fun f => ⟨T.map (r.toFunctor.map f), isHomLift_map hT _ _ (r.isHomLift_map f)⟩
      map_id := fun A => Subtype.ext (by simp; rfl)
      map_comp := fun f g => Subtype.ext (by simp; rfl) }
  have hm := fun A B => t.exists_desc (x := K.obj A) (y := K.obj B) (z := K.obj (A ⊗ B)) hM'
    (h.imagePair hT A B)
  have hp := fun X Y => t.exists_descIso (x := G.toFiber.obj X) (y := G.toFiber.obj Y)
    (z := G.toFiber.obj (X ⊗ Y)) hM' (G.stepPair X Y)
    (G.isUniversal_stepPair X Y)
  { image := K
    mul := fun A B => (hm A B).choose
    mul_natural := fun {A A' B B'} f g => t.hom_eq hM'
      ((t.induces (K.map f) (K.map g)).trans_id (hm A' B').choose_spec)
      ((hm A B).choose_spec.id_trans (h.induces_imagePair hT hP f g))
    mul_assoc := fun A B B' => t.map_comp_assoc hM' (e := K.map (α_ A B B').hom)
      (h.associates_imagePair hT hP.hasStepTuples hM' A B B') (hm _ _).choose_spec
        (hm _ _).choose_spec (hm _ _).choose_spec (hm _ _).choose_spec
    obj := fun A U W => G.toFiber.obj (A, (op U, W))
    map := fun f g h => G.toFiber.map (f ×ₘ (g.op ×ₘ h))
    map_id := fun A U W => G.toFiber.map_id (A, (op U, W))
    map_comp := fun f f' g g' h h' => (G.toFiber.map_comp _ _).symm
    prod := fun A U W A' U' W' => (hp (A, (op U, W)) (A', (op U', W'))).choose
    prod_natural := fun f g h f' g' h' => t.hom_eq hM'
      ((t.induces (G.toFiber.map (f ×ₘ (g.op ×ₘ h)))
        (G.toFiber.map (f' ×ₘ (g'.op ×ₘ h')))).trans_id (hp _ _).choose_spec)
      ((hp _ _).choose_spec.id_trans (G.induces hM (f ×ₘ (g.op ×ₘ h)) (f' ×ₘ (g'.op ×ₘ h'))))
    prod_assoc := fun A U W A' U' W' A'' U'' W'' => t.map_comp_assoc hM'
      (e := G.toFiber.map (α_ (A, (op U, W)) (A', (op U', W')) (A'', (op U'', W''))).hom)
        (G.associates _ _ _) (hp _ _).choose_spec (hp _ _).choose_spec (hp _ _).choose_spec
          (hp _ _).choose_spec
    incl := fun A U => ⟨κ A U, h.isHomLift A U⟩
    map_incl := fun f g k => Subtype.ext (h.map_comp_incl f g k)
    incl_mul := fun A B U W => t.hom_eq hM'
      ((t.induces (⟨κ A U, h.isHomLift A U⟩ : G.toFiber.obj (A, (op U, U)) ⟶ K.obj A)
        (⟨κ B W, h.isHomLift B W⟩ : G.toFiber.obj (B, (op W, W)) ⟶ K.obj B)).trans_id
          (hm A B).choose_spec)
      ((hp _ _).choose_spec.id_trans (h.induces_incl hT hM' A B U W)) }

/-- The images and their convolutions with any object are sums over given objects. -/
theorem isDiagonalSum : (h.diagonalSystem hT hP hM t).IsDiagonalSum V where
  existsUnique A z φ := by
    have hκ := fun l => h.isHomLift A (V l)
    exact ((h.keepsSums A).isSumOver ((h.diagonalSystem hT hP hM t).image.obj A).2
      hκ).existsUnique_fiber φ
  existsUnique_obj A y z φ := by
    refine IsSumOver.existsUnique_fiber ?_ φ
    choose i hi i₁ i₂ i₃ using fun l => t.induces ((h.diagonalSystem hT hP hM t).incl A (V l)) (𝟙 y)
    have hs : IsSumOver M (steps 2) i := by
      refine h.keepsSums A (0 : Fin 2) i (t.pair _ y).fst (fun l => (t.pair _ y).fst) hi
        (firstSteps_one ▸ (t.pair _ y).isStronglyCocartesian_fst)
        (fun l => firstSteps_one ▸ (t.pair _ y).isStronglyCocartesian_fst) i₁ fun a ha => ?_
      obtain rfl : a = 1 := by omega
      refine ⟨_, (t.pair _ y).snd, lastSteps_one ▸ (t.pair _ y).isStronglyCocartesian_snd,
        fun l => ?_⟩
      have e : i l ≫ (t.pair _ y).snd = (t.pair _ y).snd := (i₂ l).trans (Category.comp_id _)
      rw [e]
      exact lastSteps_one ▸ (t.pair _ y).isStronglyCocartesian_snd
    exact hs.of_isStronglyCocartesian (fun _ => Option.some_ne_none _)
      (fun l => (t.isUniversal_pair _ y).1) (t.isUniversal_pair _ y).1 (fun l => (t.map _ (𝟙 y)).2)
      fun l => (i₃ l).symm

variable [Preadditive C] [MonoidalPreadditive C] [Preadditive (M.Fiber (steps 1))]
  (hG : ∀ A, IsBiadditive (Prod.sectR A (Cᵒᵖ × C) ⋙ G.toFiber))
  (hV : ∀ W : C, ∃ (n : ℕ) (s : Fin n → Λ) (j : ∀ i, V (s i) ⟶ W) (q : ∀ i, W ⟶ V (s i)),
    ∑ i, q i ≫ j i = 𝟙 W)

attribute [local instance] StepPair.isStronglyCocartesian_fst StepPair.isStronglyCocartesian_snd

include h hT hP hM hG hV in
/-- **The values at the third variable generate** the images. -/
theorem exists_isGenerator {U U' : C} [ExactPairing U' U]
    (θ : G.toFunctor.obj (𝟙_ C, (op U', 𝟙_ C)) ≅ G.toFunctor.obj (U, (op (𝟙_ C), 𝟙_ C)))
    (hθ : M.IsHomLift (𝟙 (steps 1)) θ.hom) :
    ∃ c : G.toFunctor.obj (𝟙_ C, (op (𝟙_ C), U)) ⟶ T.obj (r.toFunctor.obj U),
      r.IsGenerator M T (κ (𝟙_ C) (𝟙_ C)) c := by
  have hM' := hM.hasStepTuples
  obtain ⟨t⟩ := hM'.nonempty_stepProduct
  let s := h.diagonalSystem hT hP hM t
  have hm : ∀ A B, (t.pair (s.image.obj A) (s.image.obj B)).Induces (h.imagePair hT A B) (𝟙 _) (𝟙 _)
      (s.mul A B).1 := fun A B => (t.exists_desc (x := s.image.obj A) (y := s.image.obj B)
        (z := s.image.obj (A ⊗ B)) hM' (h.imagePair hT A B)).choose_spec
  have hθ' : M.IsHomLift (𝟙 (steps 1)) θ.inv := inferInstance
  let θ' : s.obj (𝟙_ C) U' (𝟙_ C) ≅ s.obj U (𝟙_ C) (𝟙_ C) :=
    ⟨⟨θ.hom, hθ⟩, ⟨θ.inv, hθ'⟩, Subtype.ext θ.hom_inv_id, Subtype.ext θ.inv_hom_id⟩
  let c := DiagonalSystem.generator θ'
  obtain ⟨e, he⟩ := DiagonalSystem.exists_unit_generator θ'
  refine ⟨c.1, c.2, fun A Z k b hk hf hb hks => ?_, ?_⟩
  · have := DiagonalSystem.isIso_generator θ' (h.isDiagonalSum hT hP hM t) hG hV A
    obtain ⟨j, hj, j₁, j₂, j₃⟩ := (t.induces (𝟙 (s.image.obj A)) c).trans_id (hm A U)
    let p := t.pair (s.image.obj A) (s.obj (𝟙_ C) (𝟙_ C) U)
    have h₁ := r.isStronglyCocartesian_map_fst h.keepsMembers A U
    have h₂ := r.isStronglyCocartesian_map_snd h.keepsMembers A U
    have h₃ : M.IsHomLift (𝟙 (steps 2) ≫ firstSteps 1) (k ≫ T.map (r.fst A U)) := inferInstance
    have h₄ : M.IsHomLift (𝟙 (steps 2) ≫ lastSteps 1) b := by rw [Category.id_comp]; infer_instance
    obtain ⟨i, ⟨hi, i₁, i₂⟩, -⟩ := hM'.existsUnique_pair p.fst p.snd (𝟙 (steps 2))
      (k ≫ T.map (r.fst A U)) b (hφ := h₃) (hψ := h₄)
    have hij : i ≫ j = k := hM'.pair_ext (T.map (r.fst A U)) (T.map (r.snd A U)) (𝟙 (steps 2))
      ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (j₁.trans (Category.comp_id _))).trans i₁))
      ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) j₂).trans
        (((reassoc_of% i₂) c.1).trans hks.symm)))
    have h₅ : M.IsStronglyCocartesian (𝟙 (steps 2) ≫ firstSteps 1) (i ≫ p.fst) := by
      rwa [Category.id_comp, i₁]
    have h₆ : M.IsStronglyCocartesian (𝟙 (steps 2) ≫ lastSteps 1) (i ≫ p.snd) := by
      rwa [Category.id_comp, i₂]
    have e₁ : k ≫ T.map (r.mul A U) = i ≫ p.mul ≫ (t.map (𝟙 (s.image.obj A)) c ≫ s.mul A U).1 := by
      rw [← hij, Category.assoc]
      exact congrArg (i ≫ ·) j₃
    exact e₁ ▸ isStronglyCocartesian_comp (hM'.isStronglyCocartesian_pair p.fst p.snd _ i)
      (isStronglyCocartesian_comp_fiber (t.isUniversal_pair _ _).1 _) (Category.id_comp _).symm
  · obtain ⟨j, hj, j₁, j₂, j₃⟩ := (t.induces (s.incl (𝟙_ C) (𝟙_ C)) c).trans_id (hm (𝟙_ C) U)
    let p := t.pair (s.obj (𝟙_ C) (𝟙_ C) (𝟙_ C)) (s.obj (𝟙_ C) (𝟙_ C) U)
    refine ⟨p.pair, p.fst, p.snd, p.mul ≫ e.hom.1, j, p.isStronglyCocartesian_fst,
      p.isStronglyCocartesian_snd,
      isStronglyCocartesian_comp_fiber (t.isUniversal_pair _ _).1 e.hom, hj, j₁, j₂, ?_⟩
    exact ((reassoc_of% j₃) _).trans ((congrArg (p.mul ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg Subtype.val he))).trans (Category.assoc _ _ _).symm)

/-- **The products of final arrows are final.** -/
theorem exists_isFinalFrom_mul (hdual : ∀ U : C, ∃ U' : C, Nonempty (ExactPairing U' U))
    (hP : HasTuples P) (hQ : HasTuples Q) (hM : HasTuples M) (hT : T ⋙ M = P) {F : 𝒴 ⥤ ℳ}
    (hF : F ⋙ M = Q) (hk : ∀ ⦃X Y : FactorisationOperad.{w}⦄ (f : X ⟶ Y) a, KeepsAt Q M F f a)
    (h : IsCoendImage (M := M) r T G V κ)
    (hG : ∀ A, IsBiadditive (Prod.sectR A (Cᵒᵖ × C) ⋙ G.toFiber))
    (hV : ∀ W : C, ∃ (n : ℕ) (s : Fin n → Λ) (j : ∀ i, V (s i) ⟶ W) (q : ∀ i, W ⟶ V (s i)),
      ∑ i, q i ≫ j i = 𝟙 W)
    {l₀ : Λ} (e₀ : V l₀ ≅ 𝟙_ C) (S : OneLabelFunctor C Q)
    -- tensor products with the structure sheaf
    (hθ : ∀ (U U' : C) [ExactPairing U' U], ∃ θ : G.toFunctor.obj (𝟙_ C, (op U', 𝟙_ C)) ≅
      G.toFunctor.obj (U, (op (𝟙_ C), 𝟙_ C)), M.IsHomLift (𝟙 (steps 1)) θ.hom)
    (hχ : ∀ W, ∃ χ : F.obj (S.toFunctor.obj W) ≅ G.toFunctor.obj (𝟙_ C, (op (𝟙_ C), W)),
      M.IsHomLift (𝟙 (steps 1)) χ.hom)
    -- push-forward
    (hfull : ∀ ⦃a b : 𝒴⦄ (d : F.obj b ⟶ F.obj a), M.IsHomLift (𝟙 (steps 1)) d →
      ∃! ψ : b ⟶ a, Q.IsHomLift (𝟙 (steps 1)) ψ ∧ F.map ψ = d)
    (hinv : ∀ l, l ≠ l₀ → ∀ (W : C) (b : 𝒴)
      (d d' : F.obj b ⟶ G.toFunctor.obj (𝟙_ C, (op (V l), W))), M.IsHomLift (𝟙 (steps 1)) d →
        M.IsHomLift (𝟙 (steps 1)) d' → d = d')
    (hsum : ∀ ⦃A : Λ → ℳ⦄ ⦃K : ℳ⦄ (i : ∀ l, A l ⟶ K), IsSumOver M (steps 1) i →
      (∀ l, M.IsHomLift (𝟙 (steps 1)) (i l)) → (∀ l, l ≠ l₀ → ∀ (b : 𝒴) (d d' : F.obj b ⟶ A l),
        M.IsHomLift (𝟙 (steps 1)) d → M.IsHomLift (𝟙 (steps 1)) d' → d = d') →
      ∀ (b : 𝒴) (d : F.obj b ⟶ K), M.IsHomLift (𝟙 (steps 1)) d →
        ∃! d₀ : F.obj b ⟶ A l₀, M.IsHomLift (𝟙 (steps 1)) d₀ ∧ d₀ ≫ i l₀ = d) (A B : C) :
    ∃ (c : F.obj (S.pair A B) ⟶ T.obj (r.pair A B))
      (c' : F.obj (S.toFunctor.obj (A ⊗ B)) ⟶ T.obj (r.toFunctor.obj (A ⊗ B))),
      IsFinalFrom Q M F (steps 2) c ∧ IsFinalFrom Q M F (steps 1) c' ∧
        F.map (S.mul A B) ≫ c' = c ≫ T.map (r.mul A B) := by
  refine OneLabelFunctor.exists_isFinalFrom_mul hT h.keepsMembers hF hP hQ hM hk S
    (h.isHomLift (𝟙_ C) (𝟙_ C)) (fun U => ?_) (fun {U B c} hc => ?_) A B
  · obtain ⟨U', ⟨_⟩⟩ := hdual U
    obtain ⟨θ, hθ⟩ := hθ U U'
    obtain ⟨c, hc⟩ := h.exists_isGenerator hT hP hM hG hV θ hθ
    obtain ⟨χ, hχ⟩ := hχ U
    exact ⟨χ.hom ≫ c, hc.of_iso χ hχ⟩
  · obtain ⟨χ, hχ⟩ := hχ U
    exact hc.isFinalFrom hT h.keepsMembers hM.hasStepTuples hF e₀ (h.isHomLift _) (h.isDinatural _)
      (h.keepsSums _) χ hχ (fun _ d hd => hfull d hd) hinv hsum

end IsCoendImage

end SatakeTheory
