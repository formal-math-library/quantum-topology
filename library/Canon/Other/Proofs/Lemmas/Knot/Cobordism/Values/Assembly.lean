import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.NearValue
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Chain

/-!
# Movies of isotopic cobordisms have equal values

Let fine surfaces have values by small columns, let small columns absorb, let a window step keep
values, and let the steps of movies have their morphisms as stable values. Then movies of
isotopic cobordisms have equal composites: their surfaces are, after small shifts, joined by fine
surfaces changing in one window at a time.

## Main results

* `LinkCobordism.ColumnTheory.IsMovieValue.eq_of_local`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnTheory

open CategoryTheory LinkHomology

variable {C : Type*} [Category C] {Θ : ColumnTheory C} {X Y : DrawnDiagram}

/-- Drawings of one link matched by a relabelling are redrawings of one slice. -/
theorem isRedrawing_of_isMatched {L : Link} {D D' : LinkDiagram} {V : D.Drawing L}
    {V' : D'.Drawing L} {e : D.Relabelling D'} (h : V.IsMatched V' e.crossing e.circle) :
    IsRedrawing ⟨L, D, V⟩ ⟨L, D', V'⟩ e :=
  ⟨rfl, ⟨.refl _, fun _ => .id, fun _ _ => rfl⟩,
    fun c => congrArg (fun p : Fin L.numComponents × ℝ => L.shadow p.1 p.2) (h.1 c true),
    fun z => congrArg (fun i => range (L.curve i)) (h.2 z)⟩

/-- Along a chain of neighbours with values the value stays. -/
theorem hasValue_of_reflTransGen {Step : LinkCobordism X.link Y.link →
      LinkCobordism X.link Y.link → Prop}
    (hval : ∀ G : LinkCobordism X.link Y.link, G.IsFine → Θ.HasSmallValues G)
    (hstep : ∀ G G' : LinkCobordism X.link Y.link, G.IsFine → G'.IsFine → Step G G' →
      ∀ φ φ', Θ.HasValue G 0 X 1 Y φ → Θ.HasValue G' 0 X 1 Y φ' → φ = φ')
    {G G' : LinkCobordism X.link Y.link} (hG : G.IsFine)
    (h : Relation.ReflTransGen (fun A B => B.IsFine ∧ Step A B) G G')
    {φ : Θ.obj X ⟶ Θ.obj Y} (hφ : Θ.HasValue G 0 X 1 Y φ) :
    G'.IsFine ∧ Θ.HasValue G' 0 X 1 Y φ := by
  induction h with
  | refl => exact ⟨hG, hφ⟩
  | @tail A B _ hAB ih =>
    obtain ⟨hA, hAφ⟩ := ih
    obtain ⟨φ', hφ'⟩ := hval B hAB.1 1 0 one_pos 0 1 X Y zero_le_one
      (fun _ => subset_rfl) B.slice_zero B.slice_one
    have hφ'' : Θ.HasValue B 0 X 1 Y φ' := hφ'.mono fun _ _ _ _ _ => trivial
    exact ⟨hAB.1, (hstep A B hA hAB.1 hAB.2 φ φ' hAφ hφ'') ▸ hφ''⟩

variable (hΘ : Θ.IsLawful)
  {S : ∀ X Y : DrawnDiagram, MovieStep X.diagram Y.diagram → (Θ.obj X ⟶ Θ.obj Y) → Prop}
  (hsmall : ∀ ⦃X Y : DrawnDiagram⦄ (G : LinkCobordism X.link Y.link),
    G.IsFine → Θ.HasSmallValues G)
  (habsorb : ∀ ⦃X Y : DrawnDiagram⦄ (G : LinkCobordism X.link Y.link),
    G.IsFine → Θ.ColumnsAbsorb G)
  (hwindow : ∀ ⦃X Y : DrawnDiagram⦄ (G G' : LinkCobordism X.link Y.link), G.IsFine →
    G'.IsFine → LinkCobordism.WindowStep G G' →
      ∀ φ φ', Θ.HasValue G 0 X 1 Y φ → Θ.HasValue G' 0 X 1 Y φ' → φ = φ')
  (hmove : ∀ ⦃X Y : DrawnDiagram⦄ (T : LinkCobordism X.link Y.link) ⦃D D' : LinkDiagram⦄
    ⦃L L' : Link⦄ ⦃a b : ℝ⦄ (V : D.Drawing L) (V' : D'.Drawing L') (step : MovieStep D D') χ,
      a < b → Icc a b ⊆ Icc 0 1 → T.IsSliceAt a L → T.IsSliceAt b L' →
        step.IsSweptOut T a b V V' → S ⟨L, D, V⟩ ⟨L', D', V'⟩ step χ →
          Θ.IsStableValue T a ⟨L, D, V⟩ b ⟨L', D', V'⟩ χ)
  {L₀ L₁ : Link} {D₀ D₁ A₀ A₁ : LinkDiagram} {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁}
  {W₀ : A₀.Drawing L₀} {W₁ : A₁.Drawing L₁} {T : LinkCobordism L₀ L₁}
  {J : Movie T 0 W₀ 1 W₁} {ρ₀ : Θ.obj ⟨L₀, D₀, V₀⟩ ⟶ Θ.obj ⟨L₀, A₀, W₀⟩}
  {φ : Θ.obj ⟨L₀, A₀, W₀⟩ ⟶ Θ.obj ⟨L₁, A₁, W₁⟩}
  {ρ₁ : Θ.obj ⟨L₁, A₁, W₁⟩ ⟶ Θ.obj ⟨L₁, D₁, V₁⟩}

include hΘ hsmall habsorb hmove in
/-- Fine surfaces near that of a movie have as value the composite of those of its steps, changes
of the drawings at the ends intervening. -/
theorem IsMovieValue.exists_forall_hasValue (hφ : Θ.IsMovieValue T S J φ)
    (h₀ : Θ.HasValue T 0 ⟨L₀, D₀, V₀⟩ 0 ⟨L₀, A₀, W₀⟩ ρ₀)
    (h₁ : Θ.HasValue T 1 ⟨L₁, A₁, W₁⟩ 1 ⟨L₁, D₁, V₁⟩ ρ₁) :
    ∃ ε > 0, ∀ w G, IsSmallShift ε w → T.IsShifted w G → G.IsFine →
      Θ.HasValue G 0 ⟨L₀, D₀, V₀⟩ 1 ⟨L₁, D₁, V₁⟩ (ρ₀ ≫ φ ≫ ρ₁) := by
  have hstable := hφ.isStableValue
    (fun {D D' L L' a b} V V' => hmove (X := ⟨L₀, A₀, W₀⟩) (Y := ⟨L₁, A₁, W₁⟩) T V V')
    subset_rfl T.slice_zero (IsSliceAt.isGenericOver_of_drawing T.slice_zero W₀)
  obtain ⟨ε, hε, hG⟩ := hstable.exists_forall_hasValue (X := ⟨L₀, A₀, W₀⟩)
    (Y := ⟨L₁, A₁, W₁⟩) hΘ fun G hG => ⟨hsmall G hG, habsorb G hG⟩
  obtain ⟨M₀, hM₀, hρ₀⟩ := h₀.exists_isRedrawing hΘ le_rfl
  obtain ⟨M₁, hM₁, hρ₁⟩ := h₁.exists_isRedrawing hΘ le_rfl
  refine ⟨ε, hε, fun w G hw hwG hfine => ?_⟩
  have k₀ := (HasValueWithin.refl (T := G) (P := fun _ _ _ _ => True) (X := ⟨L₀, D₀, V₀⟩)
    G.slice_zero).redraw M₀ hM₀
    G.slice_zero hρ₀
  have k := (k₀.trans (hG w G hw hwG hfine)).redraw M₁ hM₁ G.slice_one hρ₁
  rwa [Category.id_comp, Category.assoc] at k

include hΘ hsmall habsorb hwindow hmove in
/-- Movies of cobordisms isotopic relative to their ends have one composite of the morphisms of
their steps, changes of the drawings at the ends intervening. -/
theorem IsMovieValue.eq_of_local (hφ : Θ.IsMovieValue T S J φ)
    (h₀ : Θ.HasValue T 0 ⟨L₀, D₀, V₀⟩ 0 ⟨L₀, A₀, W₀⟩ ρ₀)
    (h₁ : Θ.HasValue T 1 ⟨L₁, A₁, W₁⟩ 1 ⟨L₁, D₁, V₁⟩ ρ₁)
    {T' : LinkCobordism L₀ L₁} (h : T.IsIsotopicRelBoundary T') {B₀ B₁ : LinkDiagram}
    {U₀ : B₀.Drawing L₀} {U₁ : B₁.Drawing L₁} {J' : Movie T' 0 U₀ 1 U₁}
    {φ' : Θ.obj ⟨L₀, B₀, U₀⟩ ⟶ Θ.obj ⟨L₁, B₁, U₁⟩} (hφ' : Θ.IsMovieValue T' S J' φ')
    {σ₀ : Θ.obj ⟨L₀, D₀, V₀⟩ ⟶ Θ.obj ⟨L₀, B₀, U₀⟩}
    {σ₁ : Θ.obj ⟨L₁, B₁, U₁⟩ ⟶ Θ.obj ⟨L₁, D₁, V₁⟩}
    (k₀ : Θ.HasValue T' 0 ⟨L₀, D₀, V₀⟩ 0 ⟨L₀, B₀, U₀⟩ σ₀)
    (k₁ : Θ.HasValue T' 1 ⟨L₁, B₁, U₁⟩ 1 ⟨L₁, D₁, V₁⟩ σ₁) :
    ρ₀ ≫ φ ≫ ρ₁ = σ₀ ≫ φ' ≫ σ₁ := by
  obtain ⟨ε, hε, hJ⟩ := hφ.exists_forall_hasValue hΘ hsmall habsorb hmove h₀ h₁
  obtain ⟨ε', hε', hJ'⟩ := hφ'.exists_forall_hasValue hΘ hsmall habsorb hmove k₀ k₁
  obtain ⟨v, hv, hchains⟩ := exists_fine_chain (fun _ : Unit => h)
    (fun _ => IsSliceAt.isGenericOver_of_drawing T.slice_zero V₀)
    (fun _ => IsSliceAt.isGenericOver_of_drawing T.slice_one V₁) (lt_min hε hε')
  obtain ⟨G, G', hTG, hTG', hG, hG', hchain⟩ := hchains ()
  obtain ⟨-, hGG'⟩ := hasValue_of_reflTransGen (X := ⟨L₀, D₀, V₀⟩) (Y := ⟨L₁, D₁, V₁⟩)
    (Step := WindowStep) (fun G hG => hsmall G hG)
    (hwindow (X := ⟨L₀, D₀, V₀⟩) (Y := ⟨L₁, D₁, V₁⟩)) hG
    (Relation.ReflTransGen.mono (fun _ _ hAB => hAB.2) _ _ hchain)
    (hJ v G (hv.mono (min_le_left _ _)) hTG hG)
  exact hGG'.unique hΘ (hsmall (X := ⟨L₀, D₀, V₀⟩) (Y := ⟨L₁, D₁, V₁⟩) G' hG')
    (habsorb (X := ⟨L₀, D₀, V₀⟩) (Y := ⟨L₁, D₁, V₁⟩) G' hG')
    (hJ' v G' (hv.mono (min_le_right _ _)) hTG' hG')

end Canon.LinkCobordism.ColumnTheory
