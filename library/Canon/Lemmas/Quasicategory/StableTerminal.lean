import Canon.AlgebraicTopology.Quasicategory.Stable

/-!
# The zero infinity-category is stable

A terminal simplicial set has terminal mapping spaces, cone spaces and cocone spaces, so each of
its objects is a zero object, each of its squares is both a pullback and a pushout, and it is
stable.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet

variable {X : SSet.{u}}

/-- Two simplices of a terminal simplicial set agree. -/
theorem simplex_eq_of_isTerminal (hX : IsTerminal X) {n : ℕ} (a b : X _⦋n⦌) : a = b :=
  yonedaEquiv.symm.injective (hX.hom_ext _ _)

/-- A pullback of terminal simplicial sets is terminal. -/
noncomputable def isTerminalPullbackOfTerminals {A B S : SSet.{u}} (f : A ⟶ S) (g : B ⟶ S)
    (hA : IsTerminal A) (hB : IsTerminal B) (hS : IsTerminal S) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun T => pullback.lift (hA.from T) (hB.from T) (hS.hom_ext _ _))
    fun _ _ => pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A product of terminal simplicial sets is terminal. -/
noncomputable def isTerminalTensorOfTerminals {A B : SSet.{u}} (hA : IsTerminal A)
    (hB : IsTerminal B) : IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun T => lift (hA.from T) (hB.from T))
    fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- The maps from any simplicial set to a terminal one form a terminal simplicial set. -/
noncomputable def isTerminalIhomOfTerminal (A : SSet.{u}) (hX : IsTerminal X) :
    IsTerminal ((ihom A).obj X) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hX.from _))
    fun _ _ => uncurry_injective (hX.hom_ext _ _)

/-- A terminal simplicial set is a stable infinity-category. -/
theorem isStableCategory_terminal (hX : IsTerminal X) : IsStableCategory X := by
  have hfib : ∀ {Y : SSet.{u}}, IsTerminal Y → trivialFibrations (toUnit Y) := fun {Y} hY => by
    have : IsIso (toUnit Y) :=
      ⟨⟨hY.from _, hY.hom_ext _ _, CartesianMonoidalCategory.toUnit_unique _ _⟩⟩
    exact MorphismProperty.rlp_of_isIso _ _
  have hhom : ∀ {Y : SSet.{u}} (a b : Y _⦋0⦌), IsTerminal Y →
      trivialFibrations (toUnit (homSpace Y a b)) := fun {Y} a b hY =>
    hfib (isTerminalPullbackOfTerminals _ _ (isTerminalIhomOfTerminal Δ[1] hY)
      stdSimplex.isTerminalObj₀ (isTerminalTensorOfTerminals hY hY))
  have hcone : ∀ {K : SSet.{u}} (p : K ⟶ X), Nonempty (IsTerminal (coneSpace p)) := fun {K} p =>
    ⟨isTerminalPullbackOfTerminals _ _
      (isTerminalIhomOfTerminal K (isTerminalIhomOfTerminal Δ[1] hX)) hX
      (isTerminalTensorOfTerminals (isTerminalIhomOfTerminal K (isTerminalIhomOfTerminal Δ[0] hX))
        (isTerminalIhomOfTerminal K (isTerminalIhomOfTerminal Δ[0] hX)))⟩
  have hcocone : ∀ {K : SSet.{u}} (p : K ⟶ X), Nonempty (IsTerminal (coconeSpace p)) :=
    fun {K} p => ⟨isTerminalPullbackOfTerminals _ _
      (isTerminalIhomOfTerminal K (isTerminalIhomOfTerminal Δ[1] hX)) hX
      (isTerminalTensorOfTerminals (isTerminalIhomOfTerminal K (isTerminalIhomOfTerminal Δ[0] hX))
        (isTerminalIhomOfTerminal K (isTerminalIhomOfTerminal Δ[0] hX)))⟩
  have hzero : ∀ z : X _⦋0⦌, IsZeroVertex X z := fun z =>
    ⟨fun w => hhom z w hX, fun w => hhom w z hX⟩
  have hpull : ∀ {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y}
      {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h), IsPullbackSquare τ₁ τ₂ := fun τ₁ τ₂ => by
    refine ⟨yonedaEquiv ((hcone _).some.from Δ[0]), simplex_eq_of_isTerminal hX _ _,
      simplex_eq_of_isTerminal hX _ _, simplex_eq_of_isTerminal hX _ _, simplex_eq_of_isTerminal hX _ _, fun w => ?_⟩
    exact hhom w _ (hcone _).some
  have hpush : ∀ {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y}
      {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h), IsPushoutSquare τ₁ τ₂ := fun τ₁ τ₂ => by
    refine ⟨yonedaEquiv ((hcocone _).some.from Δ[0]), simplex_eq_of_isTerminal hX _ _,
      simplex_eq_of_isTerminal hX _ _, simplex_eq_of_isTerminal hX _ _, simplex_eq_of_isTerminal hX _ _, fun w => ?_⟩
    exact hhom _ w (hcocone _).some
  exact
    { quasicategory := ⟨fun _ _ _ _ _ => ⟨hX.from _, hX.hom_ext _ _⟩⟩
      exists_zero := ⟨yonedaEquiv (hX.from Δ[0]), hzero _⟩
      exists_fiber := fun ⦃x _⦄ f => ⟨x, x, .id x, f, .id x, f, .idComp f, .idComp f, hzero _,
        hpull _ _⟩
      exists_cofiber := fun ⦃x'' x⦄ g'' => ⟨x'', x, .id x'', g'', .id x, g'', .idComp g'',
        .compId g'', hzero _, hpush _ _⟩
      pullback_iff_pushout := fun ⦃_ _ _ _⦄ ⦃_ _ _ _ _⦄ τ₁ τ₂ _ =>
        iff_of_true (hpull τ₁ τ₂) (hpush τ₁ τ₂) }

end SSet
