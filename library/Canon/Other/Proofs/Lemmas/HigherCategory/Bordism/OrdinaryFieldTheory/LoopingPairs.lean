import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.LoopingClass
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.PairClass

/-!
# The pairs clause of the looping comparison

The isomorphisms from loopings to the loops to which they are moved respect the comparisons of
pairs with their folds: the class of paths at `⟨2⟩` has as parts the classes of the parts, as the
path from a family to the loop of its looping is natural in finite pointed sets.

## Main results

* `Canon.Bordism.μ_map_imageSumIso_loopingIso`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

noncomputable section

namespace Canon.Bordism

-- tensor products are those of the monoidal category, rather than of its bare operations
attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct

open GammaSpace

variable {d : ℕ} {B : GammaSpace.{0} (d + 1)} (η : PBord (d + 1) ⟶ B)
  (e : ((PBord (d + 1)).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)

variable (hB : B.IsSymmetricMonoidalNFoldSegalSpace)
  {h : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace}
  {hΛ : (symmetricMonoidalLoops (k := d) (n := 1) B
    ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)).IsSymmetricMonoidalNFoldSegalSpace}

/-- The isomorphisms respect the comparisons of pairs with their folds. -/
theorem μ_map_imageSumIso_loopingIso
    (v : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌)
    (w : ((PBord (d + 1)).obj ((innerIndex d 1).obj (SegalGamma.mk 2, op lineVertex))) _⦋0⦌)
    (σ : (receivedLoops η e (SegalGamma.mk 2) lineVertex : SSet.{0}) _⦋0⦌)
    (H : ((InjectiveReplacement.obj B).obj
      ((innerIndex d 1).obj (SegalGamma.mk 2, op lineVertex))) _⦋1⦌)
    (l : IsLoopingOf v (BordismFamily.toOfDim w))
    (s : IsLoopAlong (k := d) (n := 1) (η ≫ InjectiveReplacement.unit B) e w σ H) :
    let Pf := fun a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 ↦
      (((PBordOfDim (d + 1) 1).levels.map a).app (op lineVertex)).app (op ⦋0⦌) v
    let Qf := fun a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 ↦
      (((PBord (d + 1)).levels.map a).app
        (op ((MultiSimplex.innerIncl fun _ : Fin d ↦ ⦋1⦌).obj lineVertex))).app (op ⦋0⦌) w
    let Lf := fun a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 ↦
      (((symmetricMonoidalLoops (k := d) (n := 1) B
        ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)).segalSpaces.map a).app
          (op ⦋0⦌)).app (op ⦋0⦌) σ
    let Rf := fun a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 ↦
      (((GammaSpace.levels (InjectiveReplacement.obj B)).map a).app
        (op ((MultiSimplex.innerIncl fun _ : Fin d ↦ ⦋1⦌).obj lineVertex))).app (op ⦋1⦌) H
    let K := homotopyMap (hA := h) (hB := hΛ) (receivedLoopingMap η e)
    let θ := fun a (l : IsLoopingOf (Pf a) (BordismFamily.toOfDim (Qf a)))
        (s : IsLoopAlong (k := d) (n := 1) (η ≫ InjectiveReplacement.unit B) e (Qf a) (Lf a)
          (Rf a)) ↦
      (show imagePart (hB := hΛ) (receivedLoopingMap η e) a v ⟶ imagePart (hB := hΛ) (𝟙 _) a σ
        from (loopingIso η e hB l s).hom)
    ∀ l₀ s₀ l₁ s₁ l₂ s₂,
      Functor.LaxMonoidal.μ K _ _ ≫
          K.map (imageSumIso (hB := h) (𝟙 (PBordOfDim (d + 1) 1)) v).hom ≫
          θ (SegalGamma.sumMap 2) l₂ s₂ =
        (θ (SegalGamma.proj 2 0) l₀ s₀ ⊗ₘ θ (SegalGamma.proj 2 1) l₁ s₁) ≫
          (imageSumIso (hB := hΛ) (𝟙 _) σ).hom := by
  intro Pf Qf Lf Rf K θ l₀ s₀ l₁ s₁ l₂ s₂
  have hη := hB.isInjectivelyFibrant_replacement
  have hB₀ := hB.isWeakEquivalence_from_zero_replacement
  have : ∀ m a, SSet.KanComplex (((strictLoops (k := d) (n := 1) (InjectiveReplacement.obj B)
      (replacedPoint ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e))).segalSpaces.obj
        m).obj a) := fun m a ↦ (hΛ.isSegalSpace_segalSpaces m).isKan a
  have : ∀ m a, SSet.KanComplex (((symmetricMonoidalLoops (k := d) (n := 1) B
      ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)).segalSpaces.obj m).obj a) :=
    fun m a ↦ (hΛ.isSegalSpace_segalSpaces m).isKan a
  have : ∀ m, SSet.KanComplex (unitLoops (k := d) (InjectiveReplacement.obj B)
      (replacedPoint ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)) m lineVertex :
        SSet.{0}) := fun m ↦ kanComplex_loops hη _ m _
  let c := loopingClass η e hB (m := SegalGamma.mk 2) (j := lineVertex) l s
  have key : ∀ a l' s', pairPathPart (hC := hΛ) (𝟙 _ ≫ receivedLoopingMap η e) v c a =
      θ a l' s' := fun a l' s' ↦ by
    let u : ((SegalGamma.mk 2, op lineVertex) : SegalGamma × (MultiSimplex 1)ᵒᵖ) ⟶
        (SegalGamma.mk 1, op lineVertex) := (a, 𝟙 _)
    have hu : (innerIndex d 1).map u = ((a, 𝟙 _) :
        (innerIndex d 1).obj (SegalGamma.mk 2, op lineVertex) ⟶
          (innerIndex d 1).obj (SegalGamma.mk 1, op lineVertex)) := Prod.ext rfl
      ((MultiSimplex.innerIncl fun _ : Fin d ↦ ⦋1⦌).op.map_id (op lineVertex))
    have hG := map_receivedLoopingEdge η e u l l' rfl (by rw [hu]; rfl)
    rw [hu] at hG
    exact pairPathPart_loopClass hη hB₀ (𝟙 _ ≫ receivedLoopingMap η e) v _ _ _ _ _ _ a
      hG rfl _ _ _ _ _ _
  exact (congrArg (fun q ↦ Functor.LaxMonoidal.μ K _ _ ≫
      K.map (imageSumIso (hB := h) (𝟙 _) v).hom ≫ q) (key _ l₂ s₂).symm).trans
    ((μ_map_imageSumIso_pairPathPart v (𝟙 _) (receivedLoopingMap η e) c).trans
      (congrArg₂ (fun p q ↦ (p ⊗ₘ q) ≫ _) (key _ l₀ s₀) (key _ l₁ s₁)))

end Canon.Bordism
