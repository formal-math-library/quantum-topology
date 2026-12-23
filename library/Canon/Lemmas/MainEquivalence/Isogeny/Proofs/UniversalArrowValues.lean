import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RightAdjointMate

/-!
# Values of a right adjoint over a base from universal arrows

Let a functor over a base have a right adjoint over the base.  A family of arrows from its values to
the objects of a family that is universal on the fibres makes the sources the values of the right
adjoint at these objects.

## Main results

* `SatakeTheory.CoarseFunctor.equivalent_comp_rightAdjoint_of_bijective`: this statement.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.SegalFibration (mapHo homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_fibre

local instance (C : SSet.QCat.{u}) : Quasicategory C.obj := C.property

/-- An arrow from a value of the left adjoint is universal exactly if the arrow to a value of the
right adjoint that it gives is bijective on morphisms. -/
theorem bijective_comp_unit_iff {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) {V R : C} {Z : D} (τ : F.obj R ⟶ Z) :
    (Function.Bijective fun f : V ⟶ R => f ≫ adj.unit.app R ≫ G.map τ) ↔
      Function.Bijective fun f : V ⟶ R => F.map f ≫ τ := by
  have key : (fun f : V ⟶ R => f ≫ adj.unit.app R ≫ G.map τ) =
      adj.homEquiv V Z ∘ fun f : V ⟶ R => F.map f ≫ τ := by
    funext f
    simp [Adjunction.homEquiv_unit]
  rw [key, (adj.homEquiv V Z).comp_bijective]

variable {B : SSet.{u}} {M N : SSet.QCat.{u}} {m : M.obj ⟶ B} {n : N.obj ⟶ B} [InnerFibration m]
  [InnerFibration n] {F : M ⟶ N} {G : N ⟶ M} {adj : InfinityCat.Adjunction F G}

/-- **Families with a universal arrow from a functor** are the values of its right adjoint. -/
theorem equivalent_comp_rightAdjoint_of_bijective (hadj : adj.IsOver m n) {K : SSet.{u}} {t : K ⟶ B}
    {ρ : K ⟶ M.obj} (hρ : ρ ≫ m = t) {σ : K ⟶ N.obj} (hσ : σ ≫ n = t) {T : K ⊗ Δ[1] ⟶ N.obj}
    (T₀ : ι₀ ≫ T = ρ ≫ F.hom) (T₁ : ι₁ ≫ T = σ) (hT : T ≫ n = fst _ _ ≫ t)
    (h : ∀ (s : B _⦋0⦌) (x : (fibre t s : SSet.{u}) _⦋0⦌) (v : (fibre m s : SSet.{u}) _⦋0⦌) (T₀ T₁),
      Function.Bijective fun g : HomotopyCategory.mk v ⟶
          (mapHo (fibreMap ρ hρ s)).obj (HomotopyCategory.mk x) =>
        (mapHo (fibreMap F.hom hadj.1 s)).map g ≫
          (homotopyHo (f := fibreMap ρ hρ s ≫ fibreMap F.hom hadj.1 s) (g := fibreMap σ hσ s)
            (fibreTransformation T hT s) T₀ T₁).app (HomotopyCategory.mk x)) :
    AreNaturallyEquivalentOver m ρ (σ ≫ G.hom) := by
  obtain ⟨hF, hG, hη, -⟩ := id hadj
  have ha : (ρ ▷ Δ[1] ≫ adj.unit) ≫ m = fst _ _ ≫ t := by
    rw [Category.assoc, hη, whiskerRight_fst_assoc, hρ]
  have hb : (T ≫ G.hom) ≫ m = fst _ _ ≫ t := by rw [Category.assoc, hG, hT]
  obtain ⟨c, c₀, c₁, hc, -, e⟩ := exists_comp_over (f := ρ) (g := ρ ≫ F.hom ≫ G.hom)
    (h := σ ≫ G.hom) (by rw [ι₀_comp_assoc, adj.ι₀_unit, Category.comp_id])
    (by rw [ι₁_comp_assoc, adj.ι₁_unit]) (by rw [reassoc_of% T₀]) (by rw [reassoc_of% T₁]) ha hb
  refine ⟨‹_›, c, c₀, c₁, by rw [hc, hρ], fun k => ?_⟩
  let s := (ρ ≫ m).app _ k
  let x : (fibre t s : SSet.{u}) _⦋0⦌ := ⟨k, (vertex_mem_fibre_iff _ _ _).2 (by rw [← hρ])⟩
  have hι {X Y : SSet.{u}} {π : X ⟶ B} {π' : Y ⟶ B} (f : X ⟶ Y) (h : f ≫ π' = π) :
      fibreMap f h s ≫ (fibre π' s).ι = (fibre π s).ι ≫ f := Subcomplex.lift_ι _ _
  obtain ⟨A, hA, -⟩ := hadj.exists_fibreAdjunction_unit s
  have ea : fibreTransformation _ ha s = fibreMap ρ hρ s ▷ Δ[1] ≫ A.unit := by
    rw [← cancel_mono (fibre m s).ι, fibreTransformation_ι, Category.assoc, hA,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hι]
  have eb : fibreTransformation _ hb s = fibreTransformation T hT s ≫ fibreMap G.hom hG s := by
    rw [← cancel_mono (fibre m s).ι, fibreTransformation_ι, Category.assoc, hι,
      reassoc_of% fibreTransformation_ι]
  have w₀ : ι₀ ≫ fibreTransformation T hT s = fibreMap ρ hρ s ≫ fibreMap F.hom hF s := by
    rw [← cancel_mono (fibre n s).ι, Category.assoc, fibreTransformation_ι, ι₀_comp_assoc, T₀,
      Category.assoc, hι, reassoc_of% hι]
  have w₁ := ι₁_fibreTransformation hT s hσ T₁
  have u₀ := ι₀_fibreTransformation hc s hρ c₀
  have u₁ : ι₁ ≫ fibreTransformation c hc s = fibreMap σ hσ s ≫ fibreMap G.hom hG s := by
    rw [← cancel_mono (fibre m s).ι, Category.assoc, fibreTransformation_ι, ι₁_comp_assoc, c₁,
      Category.assoc, hι, reassoc_of% hι]
  have : IsIso ((homotopyHo (fibreTransformation c hc s) u₀ u₁).app (HomotopyCategory.mk x)) := by
    refine (isIso_iff_yoneda_map_bijective _).2 fun V => ?_
    obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective V
    have e' := e s (ι₀_fibreTransformation ha s hρ (by
      rw [ι₀_comp_assoc, adj.ι₀_unit, Category.comp_id])) (by
      rw [ea, ι₁_comp_assoc, A.ι₁_unit]) (by
      rw [eb, reassoc_of% w₀]; rfl) (by rw [eb, reassoc_of% w₁]) u₀ u₁
    let θ := homotopyHo (fibreTransformation T hT s) w₀ w₁
    have key := (bijective_comp_unit_iff A.homotopyCategoryAdjunction (V := HomotopyCategory.mk v)
      (R := (mapHo (fibreMap ρ hρ s)).obj (HomotopyCategory.mk x))
      (θ.app (HomotopyCategory.mk x))).2 (h s x v w₀ w₁)
    refine (iff_of_eq (congrArg Function.Bijective (funext fun f => congrArg (f ≫ ·) ?_))).2 key
    refine (congrArg (fun θ => θ.app (HomotopyCategory.mk x)) e').trans
      (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext ((congrArg (fun h =>
        SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)) ea).trans
          (HoCat.component_whiskerRight A.unit _ x)))
    · exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext (congrArg (fun h =>
        SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)) eb))
  refine ⟨SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ fibreTransformation c hc s), ?_,
    (MapEdge.isInvertibleTransformation_iff_at _ u₀ u₁ x).2 this⟩
  rw [Adjunction.component_edge_of_comp_ι (fibreTransformation_ι c hc s)]

end SatakeTheory.CoarseFunctor

end
