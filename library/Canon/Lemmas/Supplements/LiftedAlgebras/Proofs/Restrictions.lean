import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Parts

/-!
# Restrictions of lifted algebras

A lifted algebra is a composite algebra with lifts of the parts into which its cells are divided.

## Main results

* `Supplements.isCartesianSquare_restrAlg`: the parts of a shape.
* `Supplements.isCartesianSquare_gammaAlg`: the members of a tuple.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Supplements

variable {n : ℕ} {k : SegalGamma} {I : Fin n → SimplexCategory}

/-- The map of shapes over `N((Δⁿ)ᵒᵖ)` given by a map of shapes. -/
def shapeMap {I' : Fin n → SimplexCategory} (g : I' ⟶ I) :
    NDelta.over.{u} I' ⟶ NDelta.over.{u} I :=
  (NDelta.overFunctor.{u} n).map g

section Values

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}
  {Q : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ (deltaPower q n k : SSet.{u})) → Prop}

/-- Restriction along a map of shapes restricts the values. -/
theorem algFamily_comp_restrAlg (hQ : PredStable (deltaPower.proj q n k) Q)
    {I' : Fin n → SimplexCategory} (g : I' ⟶ I) {K : SSet.{u}}
    (φ : K ⟶ (predAlg (deltaPower.proj q n k) Q I : SSet.{u})) :
    algFamily (φ ≫ restrAlg hQ g) = (gammaUnder.{u}.obj (op k) ◁ shapeMap g) ▷ K ≫ algFamily φ := by
  have e : MonoidalClosed.uncurry ((φ ≫ restrAlg hQ g) ≫ (predAlg (deltaPower.proj q n k) Q I').ι) =
      shapeMap g ▷ K ≫ MonoidalClosed.uncurry (φ ≫ (predAlg (deltaPower.proj q n k) Q I).ι) := by
    rw [← MonoidalClosed.uncurry_pre_app, Category.assoc, Category.assoc]
    exact congrArg (fun F => MonoidalClosed.uncurry (φ ≫ F)) (SSet.Subcomplex.lift_ι _ _)
  rw [algFamily, e, powerValues_comp, algFamily]
  simp

variable {k' : SegalGamma}
  {Q' : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ (deltaPower q n k' : SSet.{u})) → Prop}

/-- The map of algebras given by a map of `Γ`. -/
def gammaAlg (f : k ⟶ k') (h : ∀ I (M : NDelta.over.{u} I ⟶ (deltaPower q n k : SSet.{u})),
      M ≫ deltaPower.proj q n k = NDelta.overProj.{u} I → Q I M → Q' I (M ≫ deltaPowerMap q n f))
    (I : Fin n → SimplexCategory) : (predAlg (deltaPower.proj q n k) Q I : SSet.{u}) ⟶
      (predAlg (deltaPower.proj q n k') Q' I : SSet.{u}) :=
  SSet.Subcomplex.lift _ (range_mapAlg_le (deltaPowerMap q n f) (deltaPowerMap_proj q n f) h I)

/-- A map of `Γ` restricts the values. -/
theorem algFamily_comp_gammaAlg (f : k ⟶ k')
    (h : ∀ I (M : NDelta.over.{u} I ⟶ (deltaPower q n k : SSet.{u})),
      M ≫ deltaPower.proj q n k = NDelta.overProj.{u} I → Q I M → Q' I (M ≫ deltaPowerMap q n f))
    {K : SSet.{u}} (φ : K ⟶ (predAlg (deltaPower.proj q n k) Q I : SSet.{u})) :
    algFamily (φ ≫ gammaAlg f h I) = (gammaUnder.{u}.map f.op ▷ NDelta.over.{u} I) ▷ K ≫
      algFamily φ := by
  have e : MonoidalClosed.uncurry
      ((φ ≫ gammaAlg f h I) ≫ (predAlg (deltaPower.proj q n k') Q' I).ι) =
        MonoidalClosed.uncurry (φ ≫ (predAlg (deltaPower.proj q n k) Q I).ι) ≫
          deltaPowerMap q n f := by
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc]
    exact congrArg (fun F => MonoidalClosed.uncurry (φ ≫ F)) (SSet.Subcomplex.lift_ι _ _)
  rw [algFamily, e, powerValues_comp_deltaPowerMap, algFamily]
  simp

/-- The values of a restriction. -/
theorem restrAlg_comp_pointAt (hQ : PredStable (deltaPower.proj q n k) Q)
    {I' : Fin n → SimplexCategory} (g : I' ⟶ I) :
    restrAlg hQ g ≫ pointAt (identityPlace k I') = pointAt (place (𝟙 k) g) := by
  have h : (gammaUnder.{u}.obj (op k) ◁ shapeMap g).app (op ⦋0⦌) (identityPlace k I') =
      place (𝟙 k) g := Prod.ext
    (congrArg (fun a => nerveEquiv.symm (Under.mk a)) (CategoryTheory.Functor.map_id _ k).symm)
    (ComposableArrows.ext₀ (congrArg (fun a => op (Over.mk a)) (Category.id_comp _)))
  rw [comp_pointAt, ← Category.id_comp (restrAlg hQ g), algFamily_comp_restrAlg,
    lift_whiskerRight_assoc, SSet.const_comp, h, pointAt]

/-- The values of the image under a map of `Γ`. -/
theorem gammaAlg_comp_pointAt (f : k ⟶ k')
    (h : ∀ I (M : NDelta.over.{u} I ⟶ (deltaPower q n k : SSet.{u})),
      M ≫ deltaPower.proj q n k = NDelta.overProj.{u} I → Q I M → Q' I (M ≫ deltaPowerMap q n f)) :
    gammaAlg f h I ≫ pointAt (identityPlace k' I) = pointAt (place f (𝟙 I)) := by
  have e : (gammaUnder.{u}.map f.op ▷ NDelta.over.{u} I).app (op ⦋0⦌) (identityPlace k' I) =
      place f (𝟙 I) := Prod.ext
    (ComposableArrows.ext₀ (congrArg Under.mk (Category.comp_id _)))
    (congrArg (fun a => nerveEquiv.symm (op (Over.mk a)))
      (CategoryTheory.Functor.map_id (DeltaN.lift.{u} n) I).symm)
  rw [comp_pointAt, ← Category.id_comp (gammaAlg f h I), algFamily_comp_gammaAlg,
    lift_whiskerRight_assoc, SSet.const_comp, e, pointAt]

end Values

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (h : IsMonoidalFibration q w)

/-- Restrictions to places which divide the cells of a shape give a homotopy cartesian square. -/
theorem isCartesianSquare_parts {r : ℕ} {k' : Fin r → SegalGamma} (f : ∀ i, k ⟶ k' i)
    {I' : Fin r → Fin n → SimplexCategory} (g : ∀ i, I' i ⟶ I)
    (hg : ∀ i, DeltaN.IsInert ((DeltaN.lift.{u} n).map (g i)))
    (hfg : IsInertPartition fun i => cellsMap.{u} (f i) (g i))
    {ρ : ∀ i, h.lifted k I ⟶ h.lifted (k' i) (I' i)}
    {ρ' : ∀ i, composite q k I ⟶ composite q (k' i) (I' i)}
    (hρ : ∀ i, ρ i ≫ h.forgetAlg _ _ = h.forgetAlg k I ≫ ρ' i)
    (hv : ∀ i, ρ i ≫ pointAt (identityPlace (k' i) (I' i)) = pointAt (place (f i) (g i)))
    (hv' : ∀ i, ρ' i ≫ pointAt (identityPlace (k' i) (I' i)) = pointAt (place (f i) (g i))) :
    IsCartesianSquare (Pi.lift ρ) (h.forgetAlg k I) (Limits.Pi.map fun _ => h.forgetAlg _ _)
      (Pi.lift ρ') := by
  have := h.quasicategory_base
  have := (isIsofibration_of_isCoCartesianFibration h.fibration).1
  have (i : Fin r) := h.quasicategory_lifted (k' i) (I' i)
  have (i : Fin r) := h.quasicategory_composite (k' i) (I' i)
  have hp := IsCartesianSquare.pi fun i : Fin r =>
    h.isCartesianSquare_pointAt (k' i) (I' i) (isStronglyInitial_identityPlace (k' i) (I' i))
  refine (hp.paste_iff (Pi.hom_ext _ _ fun i => ?_)).2 ?_
  · simpa using hρ i
  · have key {A : SSet.{u}} {B : Fin r → SSet.{u}} {X : SSet.{u}} {a : ∀ i, A ⟶ B i}
        {b : ∀ i, B i ⟶ X} {c : Fin r → (A ⟶ X)} (hc : ∀ i, a i ≫ b i = c i) :
        Pi.lift a ≫ Limits.Pi.map b = Pi.lift c := Pi.hom_ext _ _ fun i => by simp [hc]
    rw [key hv, key hv']
    exact isCartesianSquare_pointAt_place f g h hg hfg

/-- The identity of a shape is inert. -/
theorem isInert_lift_id (I : Fin n → SimplexCategory) :
    DeltaN.IsInert ((DeltaN.lift.{u} n).map (𝟙 I)) :=
  fun _ i => (Nat.zero_add (i : ℕ)).symm

variable (hn : 1 ≤ n)

/-- Forgetting points commutes with restriction. -/
theorem restrAlg_comp_forgetAlg {I' : Fin n → SimplexCategory} (g : I' ⟶ I) :
    restrAlg (h.predStable_isLifted hn k) g ≫ h.forgetAlg k I' = h.forgetAlg k I ≫
      restrAlg ((exists_predStable_deltaPower h.base hn h.good).1 k) g := by
  refine predAlg_hom_ext ?_
  rw [h.algFamily_comp_forgetAlg, ← Category.id_comp (restrAlg _ g), algFamily_comp_restrAlg,
    algFamily_comp_restrAlg, ← Category.id_comp (h.forgetAlg k I), h.algFamily_comp_forgetAlg,
    Category.assoc]

/-- Forgetting points commutes with the maps of `Γ`. -/
theorem gammaAlg_comp_forgetAlg {k' : SegalGamma} (f : k ⟶ k') :
    gammaAlg f (h.isLifted_comp_deltaPowerMap hn f) I ≫ h.forgetAlg k' I = h.forgetAlg k I ≫
      gammaAlg f ((exists_predStable_deltaPower h.base hn h.good).2 f) I := by
  refine predAlg_hom_ext ?_
  rw [h.algFamily_comp_forgetAlg, ← Category.id_comp (gammaAlg f _ I), algFamily_comp_gammaAlg,
    algFamily_comp_gammaAlg, ← Category.id_comp (h.forgetAlg k I), h.algFamily_comp_forgetAlg,
    Category.assoc]

/-- **A lifted algebra is a composite algebra with lifts of its parts.** -/
theorem isCartesianSquare_restrAlg {r : ℕ} {I' : Fin r → Fin n → SimplexCategory}
    (g : ∀ i, I' i ⟶ I) (hg : ∀ i, DeltaN.IsInert ((DeltaN.lift.{u} n).map (g i)))
    (hfg : IsInertPartition fun i => cellsMap.{u} (𝟙 k) (g i)) :
    IsCartesianSquare (Pi.lift fun i => restrAlg (h.predStable_isLifted hn k) (g i))
      (h.forgetAlg k I) (Limits.Pi.map fun i => h.forgetAlg k (I' i))
      (Pi.lift fun i => restrAlg ((exists_predStable_deltaPower h.base hn h.good).1 k) (g i)) :=
  isCartesianSquare_parts h (fun _ => 𝟙 k) g hg hfg (fun i => restrAlg_comp_forgetAlg h hn (g i))
    (fun i => restrAlg_comp_pointAt _ (g i)) fun i => restrAlg_comp_pointAt _ (g i)

/-- **A tuple of lifted algebras is a tuple of composite algebras with lifts of its members.** -/
theorem isCartesianSquare_gammaAlg {r : ℕ} {k' : Fin r → SegalGamma} (f : ∀ i, k ⟶ k' i)
    (hfg : IsInertPartition fun i => cellsMap.{u} (f i) (𝟙 I)) :
    IsCartesianSquare (Pi.lift fun i => gammaAlg (f i) (h.isLifted_comp_deltaPowerMap hn (f i)) I)
      (h.forgetAlg k I) (Limits.Pi.map fun i => h.forgetAlg (k' i) I)
      (Pi.lift fun i => gammaAlg (f i)
        ((exists_predStable_deltaPower h.base hn h.good).2 (f i)) I) :=
  isCartesianSquare_parts h f (fun _ => 𝟙 I) (fun _ => isInert_lift_id I) hfg
    (fun i => gammaAlg_comp_forgetAlg h hn (f i)) (fun i => gammaAlg_comp_pointAt (f i) _)
    fun i => gammaAlg_comp_pointAt (f i) _

end Supplements

end
