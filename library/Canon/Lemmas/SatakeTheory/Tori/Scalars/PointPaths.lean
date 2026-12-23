import Canon.Lemmas.InfinityCat.StrictSquarePoints
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.OperationTransports

/-!
# Points carried along transformations of operations

Points of the spaces over the operations of a family are carried along a transformation of
operations, where the base stays constant.  This is determined up to homotopy, it composes, and
where points lift backwards it is injective up to homotopy.

See more: Lurie, *Higher topos theory*, Section 2.1.

## Main definitions and results

* `SatakeTheory.PointsCarried`: points are carried along a transformation of operations.
* `SatakeTheory.PointsJoined`: homotopic points over the same operations.
* `SatakeTheory.PointsCarried.comp`, `SatakeTheory.PointsCarried.cancel`: composites.
* `SatakeTheory.PointsCarried.joined_start`: points with one end are homotopic.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {B W : SSet.{u}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {J : Type u} [Category.{0} J]
  {F G H : J ⥤ Operation π} {C : SSet.{u}} (j : C ⟶ nerve J) (b : C ⟶ B)

/-- The operations along a transformation, with constant points of the base. -/
def carryingBase (τ : F ⟶ G) : C ⊗ Δ[1] ⟶ nerve (Operation π) ⊗ B :=
  lift (j ▷ Δ[1] ≫ nerveHomotopy τ) (fst _ _ ≫ b)

lemma ι₀_carryingBase (τ : F ⟶ G) : ι₀ ≫ carryingBase j b τ = lift (j ≫ nerveMap F) b := by
  rw [carryingBase, comp_lift, ι₀_comp_assoc, ι₀_nerveHomotopy, ι₀_fst_assoc]

lemma ι₁_carryingBase (τ : F ⟶ G) : ι₁ ≫ carryingBase j b τ = lift (j ≫ nerveMap G) b := by
  rw [carryingBase, comp_lift, ι₁_comp_assoc, ι₁_nerveHomotopy, ι₁_fst_assoc]

/-- **Points are carried along a transformation of operations** to others. -/
def PointsCarried (τ : F ⟶ G) (x y : C ⟶ W) : Prop :=
  TransportsTo (lift ω β) (carryingBase j b τ) x y

variable (F) in
/-- Points over the same operations are homotopic over these. -/
def PointsJoined (x y : C ⟶ W) : Prop :=
  VerticallyHomotopic (lift ω β) (lift (j ≫ nerveMap F) b) x y

variable {ω β j b} {τ : F ⟶ G} {σ : G ⟶ H} {x x' y y' z : C ⟶ W}

/-- A path over the transformation carries its start to its end. -/
theorem PointsCarried.of_path (l : C ⊗ Δ[1] ⟶ W) (hω : l ≫ ω = j ▷ Δ[1] ≫ nerveHomotopy τ)
    (hβ : l ≫ β = fst _ _ ≫ b) : PointsCarried ω β j b τ (ι₀ ≫ l) (ι₁ ≫ l) :=
  .of_lift l (by rw [comp_lift, hω, hβ, carryingBase])

/-- Nothing moves along an identity. -/
theorem PointsCarried.refl (hω : x ≫ ω = j ≫ nerveMap F) (hβ : x ≫ β = b) :
    PointsCarried ω β j b (𝟙 F) x x := by
  have := PointsCarried.of_path (ω := ω) (β := β) (j := j) (b := b) (τ := 𝟙 F) (fst _ _ ≫ x)
    (by rw [Category.assoc, hω, nerveHomotopy_id, whiskerRight_fst_assoc])
    (by rw [Category.assoc, hβ])
  rwa [ι₀_fst_assoc, ι₁_fst_assoc] at this

variable (hW : leftFibrations (lift ω β))

include hW

/-- There is such a path. -/
theorem PointsCarried.exists_path (h : PointsCarried ω β j b τ x y) :
    ∃ l : C ⊗ Δ[1] ⟶ W, ι₀ ≫ l = x ∧ ι₁ ≫ l = y ∧ l ≫ ω = j ▷ Δ[1] ≫ nerveHomotopy τ ∧
      l ≫ β = fst _ _ ≫ b := by
  obtain ⟨l, h₀, h₁, h⟩ := h.exists_lift hW
  exact ⟨l, h₀, h₁, by simpa [carryingBase] using h =≫ fst _ _,
    by simpa [carryingBase] using h =≫ snd _ _⟩

/-- The operations of the end. -/
theorem PointsCarried.end_operation (h : PointsCarried ω β j b τ x y) :
    y ≫ ω = j ≫ nerveMap G := by
  obtain ⟨l, -, rfl, hl, -⟩ := h.exists_path hW
  rw [Category.assoc, hl, ι₁_comp_assoc, ι₁_nerveHomotopy]

/-- **Points are carried** along the composite of transformations. -/
theorem PointsCarried.comp (h : PointsCarried ω β j b τ x y) (h' : PointsCarried ω β j b σ y z) :
    PointsCarried ω β j b (τ ≫ σ) x z := by
  have e : ∀ {F' G' : J ⥤ Operation π} {α : F' ⟶ G'} (i : Fin 3),
      (nerve J ◁ stdSimplex.δ i) ≫ nervePrism τ σ = nerveHomotopy α →
        (C ◁ stdSimplex.δ i) ≫ lift (j ▷ Δ[2] ≫ nervePrism τ σ) (fst _ _ ≫ b) =
          carryingBase j b α := fun i h => by
    rw [comp_lift, whisker_exchange_assoc, h, whiskerLeft_fst_assoc, carryingBase]
  have := TransportsTo.comp hW (lift (j ▷ Δ[2] ≫ nervePrism τ σ) (fst _ _ ≫ b))
    (z := x) (z₁ := y) (z₂ := z) (by rw [e 2 (δ_two_nervePrism τ σ)]; exact h)
    (by rw [e 0 (δ_zero_nervePrism τ σ)]; exact h')
  rwa [e 1 (δ_one_nervePrism τ σ)] at this

/-- What is carried along the composite is carried from the first end along the second. -/
theorem PointsCarried.cancel (h : PointsCarried ω β j b τ x y)
    (h' : PointsCarried ω β j b (τ ≫ σ) x z) : PointsCarried ω β j b σ y z := by
  have e : ∀ {F' G' : J ⥤ Operation π} {α : F' ⟶ G'} (i : Fin 3),
      (nerve J ◁ stdSimplex.δ i) ≫ nervePrism τ σ = nerveHomotopy α →
        (C ◁ stdSimplex.δ i) ≫ lift (j ▷ Δ[2] ≫ nervePrism τ σ) (fst _ _ ≫ b) =
          carryingBase j b α := fun i h => by
    rw [comp_lift, whisker_exchange_assoc, h, whiskerLeft_fst_assoc, carryingBase]
  have := TransportsTo.cancel hW (lift (j ▷ Δ[2] ≫ nervePrism τ σ) (fst _ _ ≫ b))
    (z := x) (z₁ := y) (z₂ := z) (by rw [e 2 (δ_two_nervePrism τ σ)]; exact h)
    (by rw [e 1 (δ_one_nervePrism τ σ)]; exact h')
  rwa [e 0 (δ_zero_nervePrism τ σ)] at this

/-- Points have ends along a transformation. -/
theorem exists_pointsCarried (τ : F ⟶ G) (hω : x ≫ ω = j ≫ nerveMap F) (hβ : x ≫ β = b) :
    ∃ y, PointsCarried ω β j b τ x y := by
  obtain ⟨l, h₀, hl⟩ := hW.exists_lift_from_zero (carryingBase j b τ) x (by
    rw [comp_lift, hω, hβ, ι₀_carryingBase])
  exact ⟨_, h₀ ▸ TransportsTo.of_lift l hl⟩

/-- The ends are determined up to homotopy. -/
theorem PointsCarried.unique (h : PointsCarried ω β j b τ x y)
    (h' : PointsCarried ω β j b τ x y') : PointsJoined ω β G j b y y' := by
  have := TransportsTo.unique hW h h'
  rwa [ι₁_carryingBase] at this

theorem PointsCarried.of_start (hx : PointsJoined ω β F j b x x')
    (h : PointsCarried ω β j b τ x' y) : PointsCarried ω β j b τ x y :=
  TransportsTo.of_start hW (by rwa [ι₀_carryingBase]) h

theorem PointsCarried.of_end (h : PointsCarried ω β j b τ x y)
    (hy : PointsJoined ω β G j b y y') : PointsCarried ω β j b τ x y' :=
  TransportsTo.of_end hW h (by rwa [ι₁_carryingBase])

/-- **Points with one end** along a transformation are homotopic where points lift backwards. -/
theorem PointsCarried.joined_start {P : Arrow (Operation π) → Prop}
    (hP : LiftsBackwardsAlong ω β P) (h₁ : ∀ i, P (Arrow.mk (𝟙 (F.obj i))))
    (hτ : ∀ i, P (Arrow.mk (τ.app i))) (h : PointsCarried ω β j b τ x y)
    (h' : PointsCarried ω β j b τ x' y) : PointsJoined ω β F j b x x' := by
  let θ : transformationFunctor (𝟙 F) ⟶ transformationFunctor τ :=
    Functor.uncurry.map (ComposableArrows.homMk₁ (𝟙 F) τ rfl)
  let U := pullback (nerveMap (transformationFunctor τ)) ω
  let o : U ⟶ nerve (Fin 2 × J) := pullback.fst _ _
  let A : U.Subcomplex := InfinityCat.fullSubcomplex U {c | (nerveEquiv (o.app _ c)).1 = 0}
  have hA : ∀ x : Fin 2 × J, x.1 = 0 →
      Arrow.mk (θ.app x) = Arrow.mk (𝟙 ((transformationFunctor τ).obj x)) := by
    rintro ⟨_, i⟩ rfl
    rfl
  have hθ : ∀ x, P (Arrow.mk (θ.app x)) := by
    rintro ⟨i, x⟩
    fin_cases i
    · exact h₁ x
    · exact hτ x
  obtain ⟨L, L₁, LA, Lω, Lβ⟩ := exists_backward θ o A
    (fun c hc => hA _ ((vertex_mem_fullSubcomplex_iff c).1 hc)) hP (fun c => hθ _)
    (w := pullback.snd _ _) pullback.condition.symm
  have LA' : A.ι ≫ ι₀ ≫ L = A.ι ≫ pullback.snd _ _ := by
    rw [← ι₀_comp_assoc, LA, ι₀_fst_assoc]
  -- the path from a point to one that depends only on the end
  have key : ∀ {x : C ⟶ W}, PointsCarried ω β j b τ x y → ∀ y' : C ⟶ U,
      y' ≫ o = ι₁ ≫ j ▷ Δ[1] ≫ prismMap J 1 → y' ≫ pullback.snd _ _ = y →
        PointsJoined ω β F j b x (y' ≫ ι₀ ≫ L) := by
    intro x h y' hy hy'
    obtain ⟨l, l₀, l₁, lω, lβ⟩ := h.exists_path hW
    let u : C ⊗ Δ[1] ⟶ U := pullback.lift (j ▷ Δ[1] ≫ prismMap J 1) l (by
      rw [lω, nerveHomotopy_eq_prismMap, Category.assoc])
    have hu : u ≫ o = j ▷ Δ[1] ≫ prismMap J 1 := pullback.lift_fst _ _ _
    have hu' : u ≫ pullback.snd _ _ = l := pullback.lift_snd _ _ _
    refine ⟨u ≫ ι₀ ≫ L, ?_, ?_, ?_⟩
    · let v : C ⟶ A := Subcomplex.lift (ι₀ ≫ u) (range_le_fullSubcomplex _ fun c => by
        change (nerveEquiv (((ι₀ ≫ u) ≫ o).app _ c)).1 = 0
        rw [Category.assoc, hu]
        rfl)
      have hv : v ≫ A.ι = ι₀ ≫ u := Subcomplex.lift_ι _ _
      rw [← Category.assoc, ← hv, Category.assoc, LA', reassoc_of% hv, hu', l₀]
    · rw [← Category.assoc]
      refine congrArg (· ≫ ι₀ ≫ L) (pullback.hom_ext ?_ ?_)
      · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hu).trans hy.symm)
      · rw [Category.assoc, hu', l₁, hy']
    · rw [Category.assoc, Category.assoc, comp_lift, Lω, Lβ, comp_lift, comp_lift, comp_lift,
        ι₀_fst_assoc, ι₀_comp_assoc, ι₀_nerveHomotopy, reassoc_of% hu, reassoc_of% hu', lβ]
      refine congrArg₂ lift ?_ rfl
      change j ▷ Δ[1] ≫ nerveHomotopy (𝟙 F) = _
      rw [nerveHomotopy_id, whiskerRight_fst_assoc]
  have he : (ι₁ ≫ j ▷ Δ[1] ≫ prismMap J 1) ≫ nerveMap (transformationFunctor τ) = y ≫ ω := by
    obtain ⟨l, -, rfl, lω, -⟩ := h.exists_path hW
    simp only [Category.assoc, lω, nerveHomotopy_eq_prismMap]
  exact VerticallyHomotopic.trans hW
    (key h (pullback.lift _ y he) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
    ((key h' (pullback.lift _ y he) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).symm hW)

end SatakeTheory

end
