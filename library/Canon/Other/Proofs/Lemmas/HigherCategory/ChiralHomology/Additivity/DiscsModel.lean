import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.AlignedDiscs

/-!
# Aligned discs model configurations

The aligned boxes model the configurations in the discs of a grid and the aligned discs inside each
are contractible. So the chains of shrinking aligned discs, each with a singular simplex of
configurations in the box of its last discs, model the configurations, as they do the chains alone.

## Main definitions

* `Canon.AlignedDiscs.boxFamily`

## Main statements

* `Canon.AlignedDiscs.isWeakEquivalence_snd`, `Canon.AlignedDiscs.isWeakEquivalence_fst`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd)

namespace Canon.AlignedDiscs

variable {n T : ℕ} {y : Fin T → EuclideanSpace ℝ (Fin n)} {R : ℝ}

/-- The singular simplices of configurations in the boxes of the discs, on the vertices of the
nerve of aligned discs ordered by shrinking. -/
abbrev boxFamily (y : Fin T → EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (nerve (AlignedDiscs y R)ᵒᵈ) _⦋0⦌ →
      (TopCat.toSSet.obj (configurationSpaceIn y R)).Subcomplex :=
  fun t ↦ singularIn (OrderDual.ofDual (t.obj 0)).box.configurations

/-- The last discs of a chain have the smallest box. -/
theorem boxFamily_pivot {k : ℕ} (t : (nerve (AlignedDiscs y R)ᵒᵈ) _⦋k⦌) : ∃ i₀, ∀ i,
    boxFamily y R ((nerve _).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i₀).op t) ≤
      boxFamily y R ((nerve _).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op t) :=
  ⟨Fin.last k, fun i ↦ singularIn.mono (AlignedBox.monotone_configurations
    (monotone_box (t.map (homOfLE (Fin.le_last i))).le))⟩

/-- The projection to the chains of aligned discs. -/
theorem isWeakEquivalence_fst :
    IsWeakEquivalence ((SSet.mappingSimplex (boxFamily y R)).ι ≫ fst _ _) :=
  SSet.mappingSimplex.isWeakEquivalence_fst_of_pivot boxFamily_pivot
    fun _ ↦ singularIn.isContractible

/-- The chains with all discs inside a box. -/
def insideChains (b : AlignedBox y R) :
    (SSet.mappingSimplex (boxFamily y R) : SSet.{0}).Subcomplex where
  obj _ := {z | ∀ i, (OrderDual.ofDual (z.1.1.obj i)).box ≤ b}
  map φ _ hz i := hz (φ.unop.toOrderHom i)

variable (hR : 0 < R) (hy : ∀ s s' i, y s i = y s' i ∨ 2 * R ≤ |y s i - y s' i|)

include hR hy in
theorem isContractible_insideChains (b : AlignedBox y R) :
    IsContractibleSSet (insideChains b : SSet.{0}) := by
  let G : (nerve (Inside b)ᵒᵈ) _⦋0⦌ → (TopCat.toSSet.obj (configurationSpaceIn y R)).Subcomplex :=
    fun t ↦ singularIn (OrderDual.ofDual (t.obj 0)).1.box.configurations
  let u : (SSet.mappingSimplex G : SSet.{0}) ⟶ (insideChains b : SSet.{0}) :=
    { app := fun L ↦ ↾fun z ↦ ⟨⟨(z.1.1 ⋙ Monotone.functor
          (f := fun d : (Inside b)ᵒᵈ ↦ (OrderDual.toDual (OrderDual.ofDual d).1 :
            (AlignedDiscs y R)ᵒᵈ)) (fun _ _ h ↦ h), z.1.2), fun i ↦ z.2 i⟩,
        fun i ↦ (OrderDual.ofDual (z.1.1.obj i)).2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso u := ⟨⟨
    { app := fun L ↦ ↾fun z ↦ ⟨(
        { obj := fun i ↦ OrderDual.toDual ⟨OrderDual.ofDual (z.1.1.1.obj i), z.2 i⟩
          map := fun g ↦ homOfLE (show _ ≤ _ from (z.1.1.1.map g).le) }, z.1.1.2),
        fun i ↦ z.1.2 i⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
  have hfst : IsWeakEquivalence ((SSet.mappingSimplex G).ι ≫ fst _ _) :=
    SSet.mappingSimplex.isWeakEquivalence_fst_of_pivot
      (fun {k} t ↦ ⟨Fin.last k, fun i ↦ singularIn.mono (AlignedBox.monotone_configurations
        (monotone_box (show _ ≤ _ from (t.map (homOfLE (Fin.le_last i))).le)))⟩)
      fun _ ↦ singularIn.isContractible
  refine .of_isWeakEquivalence u (.of_isIso u) ?_
  have := hfst.comp (isContractible_nerve_inside hy hR b)
  rwa [SSet.stdSimplex.isTerminalObj₀.hom_ext (((SSet.mappingSimplex G).ι ≫ fst _ _) ≫ _)
    (SSet.stdSimplex.isTerminalObj₀.from _)] at this

include hR hy in
/-- **Aligned discs model configurations.** -/
theorem isWeakEquivalence_snd :
    IsWeakEquivalence ((SSet.mappingSimplex (boxFamily y R)).ι ≫ snd _ _) := by
  let f := (SSet.mappingSimplex (boxFamily y R)).ι ≫ snd _ _
  let F : (nerve (AlignedBox y R)) _⦋0⦌ →
      (SSet.mappingSimplex (boxFamily y R) : SSet.{0}).Subcomplex :=
    fun t ↦ insideChains (t.obj 0)
  let G := singularIn.family (AlignedBox.configurations (y := y) (R := R))
  have hF : ∀ e : (nerve (AlignedBox y R)) _⦋1⦌,
      F ((nerve _).δ 1 e) ≤ F ((nerve _).δ 0 e) := fun e L z hz i ↦ (hz i).trans e.hom.le
  -- the discs model the boxes over them
  have h₁ : IsWeakEquivalence ((SSet.mappingSimplex F).ι ≫ snd _ _) := by
    refine SSet.mappingSimplex.isWeakEquivalence_snd F fun {m} z ↦ ?_
    let Q : ObjectProperty (AlignedBox y R) := fun b ↦ z ∈ (insideChains b).obj (op ⦋m⦌)
    let b₀ : Q.FullSubcategory := ⟨(OrderDual.ofDual (z.1.1.obj 0)).box,
      fun i ↦ monotone_box (show _ ≤ _ from (z.1.1.map (homOfLE (Fin.zero_le i))).le)⟩
    have hc : IsWeakEquivalence (terminal.from (nerve Q.FullSubcategory)) :=
      isWeakEquivalence_terminalFrom_nerve_of_subsingleton (fun _ ↦ b₀) b₀
        (fun X Y ↦ ⟨fun g h ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩)
        (fun b ↦ ⟨ObjectProperty.homMk (homOfLE (b.2 0))⟩)
        (fun _ ↦ ⟨𝟙 _⟩) fun _ ↦ ⟨𝟙 _⟩
    let u : (SSet.indexPart F z : SSet.{0}) ⟶ nerve Q.FullSubcategory :=
      { app := fun L ↦ ↾fun c ↦ Q.lift c.1 c.2
        naturality := fun _ _ _ ↦ rfl }
    have : IsIso u := ⟨⟨{ app := fun L ↦ ↾fun c ↦ ⟨c ⋙ Q.ι, fun i ↦ (c.obj i).property⟩
                          naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
    have := (IsWeakEquivalence.of_isIso u).comp hc
    rwa [terminal.comp_from] at this
  have hle : ∀ t, F t ≤ (G t).preimage f := fun t L z hz ↦
    singularIn.mono (AlignedBox.monotone_configurations (hz 0)) _ (z.2 0)
  have h₂ : IsWeakEquivalence (SSet.mappingSimplex.map hle) :=
    SSet.mappingSimplex.isWeakEquivalence_map hle hF
      (singularIn.family_mono _ AlignedBox.monotone_configurations)
      fun t ↦ isWeakEquivalence_of_isContractibleSSet _ (isContractible_insideChains hR hy _)
        singularIn.isContractible
  have h₃ := h₂.comp (AlignedBox.isWeakEquivalence_snd (y := y) (R := R))
  exact (IsWeakEquivalence.comp_iff_right h₁).1 h₃

end Canon.AlignedDiscs
