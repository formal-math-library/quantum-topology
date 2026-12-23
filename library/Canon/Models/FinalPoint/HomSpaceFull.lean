import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.Models.FinalPoint.IdPoint

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory MonoidalClosed

noncomputable section

namespace SSet

open SSet

/-- Evaluation at `k` commutes with postcomposition by `g`. -/
theorem evalAt_naturality {K X Y : SSet.{u}} (g : X ⟶ Y) (k : K _⦋0⦌) :
    (ihom K).map g ≫ evalAt Y k = evalAt X k ≫ g := by
  have h : (ihom K).map g ≫ lift (const k) (𝟙 _) = lift (const k) (𝟙 _) ≫ (K ◁ (ihom K).map g) :=
    CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.assoc, lift_fst, whiskerLeft_fst, comp_const])
      (by simp only [Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc,
        Category.comp_id, Category.id_comp])
  unfold evalAt
  rw [← Category.assoc, h, Category.assoc, ihom.ev_naturality, Category.assoc]

/-- The projection `Map_X(x, y) ⟶ X^{Δ¹}`. -/
abbrev homFst (X : SSet.{u}) (x y : X _⦋0⦌) : homSpace X x y ⟶ (ihom Δ[1]).obj X :=
  pullback.fst _ _

/-- The `0`-end of a simplex of `Map_X(x, y)` is `x`. -/
theorem homFst_evalAt_zero (X : SSet.{u}) (x y : X _⦋0⦌) :
    homFst X x y ≫ evalAt X (stdSimplex.obj₀Equiv.symm 0) = const x :=
  (Category.id_comp _).symm.trans ((pullback_lift_fst _ _ _ _ (𝟙 _)).trans (Category.id_comp _))

/-- The `1`-end of a simplex of `Map_X(x, y)` is `y`. -/
theorem homFst_evalAt_one (X : SSet.{u}) (x y : X _⦋0⦌) :
    homFst X x y ≫ evalAt X (stdSimplex.obj₀Equiv.symm 1) = const y :=
  (Category.id_comp _).symm.trans ((pullback_lift_snd _ _ _ _ (𝟙 _)).trans (Category.id_comp _))

/-- The constant map at a vertex, evaluated in degree `0`, is that vertex. -/
theorem _root_.FinalPoint.const_app_zero {A Y : SSet.{u}} (y : Y _⦋0⦌) (z : A _⦋0⦌) :
    (const y : A ⟶ Y).app _ z = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [simplex_zero_hom_eq_id (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0), op_id, Functor.map_id_apply]

/-- An uncurried map at a vertex `(s, z)` of `Δ¹ ⊗ A` is the evaluation at `s` of the vertex of
the curried map at `z`. -/
theorem uncurry_app_vertex {A Y : SSet.{u}} (g : A ⟶ (ihom Δ[1]).obj Y) (s : Δ[1] _⦋0⦌)
    (z : A _⦋0⦌) :
    (uncurry g).app _ ((s, z) : (Δ[1] ⊗ A : SSet.{u}) _⦋0⦌) = (evalAt Y s).app _ (g.app _ z) := by
  rw [uncurry_eq]
  change ((ihom.ev Δ[1]).app Y).app _ (s, g.app _ z) =
    ((ihom.ev Δ[1]).app Y).app _ ((const s : (ihom Δ[1]).obj Y ⟶ Δ[1]).app _ (g.app _ z),
      g.app _ z)
  rw [FinalPoint.const_app_zero]

/-- Two maps into a product agree with two given maps through a second leg `k`. -/
theorem lift_cond2 {A B C D E : SSet.{u}} (h : A ⟶ B) (k : A ⟶ E) (f₁ : B ⟶ C) (f₂ : B ⟶ D)
    (g₁ : E ⟶ C) (g₂ : E ⟶ D) (h1 : h ≫ f₁ = k ≫ g₁) (h2 : h ≫ f₂ = k ≫ g₂) :
    h ≫ lift f₁ f₂ = k ≫ lift g₁ g₂ := by
  rw [comp_lift, comp_lift, h1, h2]

variable {X : SSet.{u}} {S : X _⦋0⦌ → Prop}

/-- The underlying vertex of `X` of a vertex of a full subcomplex. -/
abbrev ιv (v : (fullSubcomplex X S : SSet.{u}) _⦋0⦌) : X _⦋0⦌ :=
  (fullSubcomplex X S).ι.app _ v

/-- A vertex `v` of a full subcomplex satisfies the predicate. -/
theorem fullSubcomplex_vertex (v : (fullSubcomplex X S : SSet.{u}) _⦋0⦌) : S (ιv v) := by
  have h := v.2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  exact h

variable (v w : (fullSubcomplex X S : SSet.{u}) _⦋0⦌)

/-- Each vertex of `Δ¹ ⊗ Map_X(v, w)` goes to `v` or `w` under the uncurried projection. -/
theorem uncurry_homFst_vertex (z : (Δ[1] ⊗ homSpace X (ιv v) (ιv w) : SSet.{u}) _⦋0⦌) :
    S ((uncurry (homFst X (ιv v) (ιv w))).app _ z) := by
  obtain ⟨s, h⟩ := z
  rw [uncurry_app_vertex]
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  have key0 : S ((homFst X (ιv v) (ιv w) ≫ evalAt X (stdSimplex.obj₀Equiv.symm 0)).app _ h) := by
    rw [homFst_evalAt_zero, FinalPoint.const_app_zero]
    exact fullSubcomplex_vertex v
  have key1 : S ((homFst X (ιv v) (ιv w) ≫ evalAt X (stdSimplex.obj₀Equiv.symm 1)).app _ h) := by
    rw [homFst_evalAt_one, FinalPoint.const_app_zero]
    exact fullSubcomplex_vertex w
  fin_cases i
  exacts [key0, key1]

/-- The uncurried map `Δ¹ ⊗ Map_X(v, w) ⟶ X` lands in the full subcomplex. -/
theorem range_uncurry_homFst_le :
    Subcomplex.range (uncurry (homFst X (ιv v) (ιv w))) ≤ fullSubcomplex X S := by
  rintro ⟨n⟩ _ ⟨z, rfl⟩ f
  change S (X.map f.op ((uncurry (homFst X (ιv v) (ιv w))).app _ z))
  rw [← NatTrans.naturality_apply]
  exact uncurry_homFst_vertex v w _

/-- The uncurried map `Δ¹ ⊗ Map_X(v, w) ⟶ P`. -/
def liftFull : Δ[1] ⊗ homSpace X (ιv v) (ιv w) ⟶ (fullSubcomplex X S : SSet.{u}) :=
  Subcomplex.lift _ (range_uncurry_homFst_le v w)

/-- `curry (liftFull v w)` followed by the inclusion is the projection of `Map_X(v, w)`. -/
theorem curry_liftFull_ι :
    curry (liftFull v w) ≫ (ihom Δ[1]).map (fullSubcomplex X S).ι = homFst X (ιv v) (ιv w) := by
  rw [← curry_natural_right, liftFull, Subcomplex.lift_ι, curry_uncurry]

/-- The `0`-end of `curry (liftFull v w)` is `v`. -/
theorem curry_liftFull_zero :
    curry (liftFull v w) ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 0) = const v := by
  rw [← cancel_mono (fullSubcomplex X S).ι, Category.assoc, ← evalAt_naturality,
    ← Category.assoc, curry_liftFull_ι, homFst_evalAt_zero, const_comp]

/-- The `1`-end of `curry (liftFull v w)` is `w`. -/
theorem curry_liftFull_one :
    curry (liftFull v w) ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 1) = const w := by
  rw [← cancel_mono (fullSubcomplex X S).ι, Category.assoc, ← evalAt_naturality,
    ← Category.assoc, curry_liftFull_ι, homFst_evalAt_one, const_comp]

/-- The `0`-end of the projection of `Map_P(v, w)`, pushed into `X`, is `v`. -/
theorem homFst_ι_zero :
    (homFst _ v w ≫ (ihom Δ[1]).map (fullSubcomplex X S).ι) ≫
      evalAt X (stdSimplex.obj₀Equiv.symm 0) = const (ιv v) := by
  rw [Category.assoc, evalAt_naturality, ← Category.assoc, homFst_evalAt_zero, const_comp]

/-- The `1`-end of the projection of `Map_P(v, w)`, pushed into `X`, is `w`. -/
theorem homFst_ι_one :
    (homFst _ v w ≫ (ihom Δ[1]).map (fullSubcomplex X S).ι) ≫
      evalAt X (stdSimplex.obj₀Equiv.symm 1) = const (ιv w) := by
  rw [Category.assoc, evalAt_naturality, ← Category.assoc, homFst_evalAt_one, const_comp]

/-- The map `Map_P(v, w) ⟶ Map_X(v, w)` induced by the inclusion. -/
def homSpaceFullHom : homSpace (fullSubcomplex X S : SSet.{u}) v w ⟶ homSpace X (ιv v) (ιv w) :=
  pullback.lift (homFst _ v w ≫ (ihom Δ[1]).map (fullSubcomplex X S).ι) (pullback.snd _ _)
    (lift_cond2 _ _ _ _ _ _ (homFst_ι_zero v w) (homFst_ι_one v w))

/-- The inverse map `Map_X(v, w) ⟶ Map_P(v, w)`: curry `liftFull`. -/
def homSpaceFullInv : homSpace X (ιv v) (ιv w) ⟶ homSpace (fullSubcomplex X S : SSet.{u}) v w :=
  pullback.lift (curry (liftFull v w)) (pullback.snd _ _)
    (lift_cond2 _ _ _ _ _ _ (curry_liftFull_zero v w) (curry_liftFull_one v w))

/-- The projection of `homSpaceFullHom`. -/
theorem homSpaceFullHom_fst : homSpaceFullHom v w ≫ homFst X (ιv v) (ιv w) =
    homFst _ v w ≫ (ihom Δ[1]).map (fullSubcomplex X S).ι :=
  pullback.lift_fst _ _ _

/-- The projection of `homSpaceFullInv`. -/
theorem homSpaceFullInv_fst : homSpaceFullInv v w ≫ homFst _ v w = curry (liftFull v w) :=
  pullback.lift_fst _ _ _

/-- `homSpaceFullHom` after `homSpaceFullInv`, projected. -/
theorem homSpaceFullInv_hom_fst :
    (homSpaceFullInv v w ≫ homSpaceFullHom v w) ≫ homFst X (ιv v) (ιv w) =
      homFst X (ιv v) (ιv w) := by
  rw [Category.assoc, homSpaceFullHom_fst, ← Category.assoc, homSpaceFullInv_fst,
    curry_liftFull_ι]

/-- `homSpaceFullInv` after `homSpaceFullHom`, projected and pushed into `X^{Δ¹}`. -/
theorem homSpaceFullHom_inv_fst :
    ((homSpaceFullHom v w ≫ homSpaceFullInv v w) ≫ homFst _ v w) ≫
      (ihom Δ[1]).map (fullSubcomplex X S).ι =
        homFst _ v w ≫ (ihom Δ[1]).map (fullSubcomplex X S).ι := by
  rw [Category.assoc, Category.assoc, ← Category.assoc (homSpaceFullInv v w),
    homSpaceFullInv_fst, curry_liftFull_ι, homSpaceFullHom_fst]

/-- A2's core (data): `Map_P(v, w) ≅ Map_X(v, w)` for a full subcomplex `P`. -/
def homSpaceFullIso : homSpace (fullSubcomplex X S : SSet.{u}) v w ≅ homSpace X (ιv v) (ιv w) where
  hom := homSpaceFullHom v w
  inv := homSpaceFullInv v w
  hom_inv_id := pullback.hom_ext
    (((cancel_mono ((ihom Δ[1]).map (fullSubcomplex X S).ι)).1
      (homSpaceFullHom_inv_fst v w)).trans (Category.id_comp _).symm)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  inv_hom_id := pullback.hom_ext
    ((homSpaceFullInv_hom_fst v w).trans (Category.id_comp _).symm)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
end SSet
