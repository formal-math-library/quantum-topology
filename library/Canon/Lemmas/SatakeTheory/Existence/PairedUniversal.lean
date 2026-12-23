import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Doubling
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalTuple

/-!
# Tensoring a universal arrow with a coCartesian one

For a map of categories of operators that satisfies the projection formula, let two arrows from
tuples to images of single objects be given, one of them universal among all arrows and the other
among those to such images.  Then their tensor product position by position is universal among
arrows to images.

## Main results

* `SatakeTheory.isUniversalOver_of_square`
* `SatakeTheory.isUniversalOver_tensor`
-/

universe w u u' v v'

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators Functor.LaxMonoidal
  LanglandsSpectral InfinityCat.PointwiseTensor

namespace SatakeTheory

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {Q : E' ⥤ FinPtd.{w}} {R : E' ⥤ E}

/-- In a square with two universal sides an arrow is universal over the identity if the opposite one
is universal over the map of the side. -/
theorem isUniversalOver_of_square {T t : E} {T' t' : E'} {a b c d : FinPtd.{w}} {φ : a ⟶ b}
    {μ : b ⟶ c} {μ' : a ⟶ d} {χ : d ⟶ c} {v : T ⟶ R.obj T'} {m : T ⟶ t} {m' : T' ⟶ t'}
    {θ : t ⟶ R.obj t'} (hv : IsUniversalOver P Q R φ μ v) (hm : P.IsStronglyCocartesian μ' m)
    (hm' : Q.IsStronglyCocartesian μ m') (hθ : P.IsHomLift χ θ) (e : φ ≫ μ = μ' ≫ χ)
    (sq : v ≫ R.map m' = m ≫ θ) (hR : R ⋙ P = Q) : IsUniversalOver P Q R χ (𝟙 c) θ := by
  subst hR
  intro W g hg
  rw [Category.comp_id] at hg
  obtain ⟨f₁, ⟨hf₁, e₁⟩, huniq₁⟩ := hv (m ≫ g) (e ▸ inferInstance)
  have : (R ⋙ P).IsHomLift (μ ≫ 𝟙 c) f₁ := by rwa [Category.comp_id]
  obtain ⟨f, ⟨hf, e₂⟩, huniq₂⟩ := Functor.IsStronglyCocartesian.universal_property (R ⋙ P) μ m'
    (𝟙 c) (μ ≫ 𝟙 c) rfl f₁
  have hl : ∀ f' : t' ⟶ W, (R ⋙ P).IsHomLift (𝟙 c) f' → P.IsHomLift (𝟙 c) (R.map f') :=
    fun f' _ => IsHomLift.of_fac P _ _ (IsHomLift.domain_eq (R ⋙ P) (𝟙 c) f')
      (IsHomLift.codomain_eq (R ⋙ P) (𝟙 c) f') (IsHomLift.fac (R ⋙ P) (𝟙 c) f')
  refine ⟨f, ⟨hf, ?_⟩, fun f' ⟨hf', e'⟩ => huniq₂ f' ⟨hf', huniq₁ _ ⟨?_, ?_⟩⟩⟩
  · have := hl f hf
    have h₁ : P.IsHomLift χ (θ ≫ R.map f) := by
      have : P.IsHomLift (χ ≫ 𝟙 c) (θ ≫ R.map f) := inferInstance
      rwa [Category.comp_id] at this
    refine Functor.IsStronglyCocartesian.ext P μ' m χ ?_
    rw [← Category.assoc, ← sq, Category.assoc, ← R.map_comp, e₂, e₁]
  · have : (R ⋙ P).IsHomLift (μ ≫ 𝟙 c) (m' ≫ f') := inferInstance
    rwa [Category.comp_id] at this
  · rw [R.map_comp, ← Category.assoc, sq, Category.assoc, e']

variable (hP : IsOperatorCategory P) (hQ : IsOperatorCategory Q) (R : OperatorMap Q P)

/-- An arrow to an image that is universal over the identity factors through a universal arrow to a
single object by an arrow that is universal among those of single objects. -/
theorem exists_isUniversalArrowTo {n : FinPtd.{w}} {φ : n ⟶ FinPtd.of.{w} 1} {s : E}
    {Z : Colour Q} {θ : s ⟶ R.functor.obj Z.1} (hθ : P.IsHomLift φ θ)
    (hu : IsUniversalOver P Q R.functor φ (𝟙 _) θ) :
    ∃ (X : Colour P) (u : s ⟶ X.1) (Θ : X ⟶ R.colour Z), IsUniversalArrow P u ∧ u ≫ Θ.1 = θ ∧
      (colourFunctor hQ hP R).IsUniversalArrowTo (M := X) (N := Z) Θ := by
  obtain rfl := IsHomLift.domain_eq P φ θ
  obtain ⟨X, u, hu'⟩ := hP.exists_lift s φ
  let X' : Colour P := ⟨X, IsHomLift.codomain_eq P φ u⟩
  have : P.IsHomLift (φ ≫ 𝟙 _) θ := by rwa [Category.comp_id]
  obtain ⟨Θ, ⟨hΘ, e⟩, -⟩ :=
    Functor.IsStronglyCocartesian.universal_property P φ u (𝟙 _) (φ ≫ 𝟙 _) rfl θ
  have key : ∀ {W : Colour Q} (f : Z ⟶ W), θ ≫ R.functor.map f.1 =
      u ≫ ((⟨Θ, hΘ⟩ : X' ⟶ R.colour Z) ≫ (colourFunctor hQ hP R).map f).1 := fun f => by
    rw [← e, Category.assoc]
    rfl
  have hl : ∀ {W : Colour Q} (g : X' ⟶ R.colour W), P.IsHomLift (φ ≫ 𝟙 _) (u ≫ g.1) := fun g => by
    have := g.2
    infer_instance
  refine ⟨X', u, ⟨Θ, hΘ⟩, isUniversalArrow_of_isStronglyCocartesian hu', e, fun (W : Colour Q) =>
    ⟨fun (f f' : Z ⟶ W) h => ?_, fun (g : X' ⟶ R.colour W) => ?_⟩⟩
  · obtain ⟨f₀, -, huniq⟩ := hu (θ ≫ R.functor.map f.1) (Eq.mpr (congrArg _ (key f)) (hl _))
    exact Subtype.ext ((huniq f.1 ⟨f.2, rfl⟩).trans (huniq f'.1 ⟨f'.2, (key f').trans
      ((congrArg (fun t : X' ⟶ R.colour W => u ≫ t.1) h).symm.trans (key f).symm)⟩).symm)
  · obtain ⟨f, ⟨hf, ef⟩, -⟩ := hu (u ≫ g.1) (hl g)
    refine ⟨⟨f, hf⟩, Subtype.ext ?_⟩
    have h₁ : P.IsHomLift (𝟙 (FinPtd.of.{w} 1)) g.1 := g.2
    have h₂ : P.IsHomLift (𝟙 (FinPtd.of.{w} 1)) ((⟨Θ, hΘ⟩ : X' ⟶ R.colour Z) ≫
      (colourFunctor hQ hP R).map (⟨f, hf⟩ : Z ⟶ W)).1 := Subtype.property _
    exact @Functor.IsStronglyCocartesian.ext _ _ _ _ P _ _ _ _ φ u hu' _ _ (𝟙 _) _ _ h₂ h₁
      ((key (⟨f, hf⟩ : Z ⟶ W)).symm.trans ef)

/-- The two copies of one point are the points of a pair. -/
theorem copy_app_one (j : Fin 2) :
    ((copy.{w} j).app (FinPtd.of 1) : double.obj (FinPtd.of.{w} 1) ⟶ _) = FinPtd.rho.{w} 2 j := by
  funext (i : Fin (2 * 1))
  have key : ∀ (j : Fin 2) (i : Fin (2 * 1)), (if (finProdFinEquiv.symm i).1 = j then
      some (finProdFinEquiv.symm i).2 else none) = if i = j then some (0 : Fin 1) else none := by
    decide
  exact key j i

/-- **The tensor product position by position of a universal arrow with one that is universal over
the identity** is universal over the identity, by the projection formula. -/
theorem isUniversalOver_tensor
    (hR : ∀ {X : Colours hP} {Z : Colours hQ} (u : X ⟶ (colourFunctor hQ hP R).obj Z),
      (colourFunctor hQ hP R).IsUniversalArrowTo u → ∀ W,
        (colourFunctor hQ hP R).IsUniversalArrowTo
          (u ▷ (colourFunctor hQ hP R).obj W ≫ μ (colourFunctor hQ hP R) Z W))
    {n l : FinPtd.{w}} (hl : l = FinPtd.of 1) {φ : n ⟶ l} {T s₁ s₂ t : E} {T' s₁' s₂' t' : E'}
    {a₁ : T ⟶ s₁} {a₂ : T ⟶ s₂} {m : T ⟶ t} {b₁ : T' ⟶ s₁'} {b₂ : T' ⟶ s₂'} {m' : T' ⟶ t'}
    (ha₁ : P.IsStronglyCocartesian ((copy 0).app n) a₁)
    (ha₂ : P.IsStronglyCocartesian ((copy 1).app n) a₂)
    (hm : P.IsStronglyCocartesian (fold.app n) m)
    (hb₁ : Q.IsStronglyCocartesian ((copy 0).app l) b₁)
    (hb₂ : Q.IsStronglyCocartesian ((copy 1).app l) b₂)
    (hm' : Q.IsStronglyCocartesian (fold.app l) m') {v : T ⟶ R.functor.obj T'}
    (hv : P.IsHomLift (double.map φ) v) {v₁ : s₁ ⟶ R.functor.obj s₁'}
    {v₂ : s₂ ⟶ R.functor.obj s₂'} {θ : t ⟶ R.functor.obj t'}
    (e₁ : v ≫ R.functor.map b₁ = a₁ ≫ v₁) (e₂ : v ≫ R.functor.map b₂ = a₂ ≫ v₂)
    (e₃ : v ≫ R.functor.map m' = m ≫ θ) (hv₁ : IsUniversalArrow P v₁) (hv₂ : P.IsHomLift φ v₂)
    (hu : IsUniversalOver P Q R.functor φ (𝟙 _) v₂) (hθ : P.IsHomLift φ θ) :
    IsUniversalOver P Q R.functor φ (𝟙 _) θ := by
  subst hl
  let ψ : double.{w}.obj (FinPtd.of.{w} 1) ⟶ FinPtd.of.{w} 1 := fold.{w}.app (FinPtd.of.{w} 1)
  refine isUniversalOver_of_square (φ := double.map φ) (μ := ψ) (v := v) ?_ hm hm' hθ
    (fold.naturality φ) e₃ R.over_eq
  let z₁ : Colour Q := ⟨s₁', IsHomLift.codomain_eq Q ((copy 0).app (FinPtd.of.{w} 1)) b₁⟩
  let z₂ : Colour Q := ⟨s₂', IsHomLift.codomain_eq Q ((copy 1).app (FinPtd.of.{w} 1)) b₂⟩
  obtain ⟨X, u, Θ, hX, e, hΘ⟩ := exists_isUniversalArrowTo hP hQ R (Z := z₂) hv₂ hu
  have hd : Q.obj T' = double.obj (FinPtd.of.{w} 1) :=
    IsHomLift.domain_eq Q ((copy 0).app (FinPtd.of.{w} 1)) b₁
  have hb : IsOperatorTuple Q (x := fun i : Fin 2 => (![z₁, z₂] i).1)
      (Fin.cons b₁ (Fin.cons b₂ finZeroElim)) :=
    Fin.forall_fin_two.2 ⟨copy_app_one 0 ▸ hb₁, copy_app_one 1 ▸ hb₂⟩
  refine isUniversalOver_of_components hP hQ R (z := ![z₁, z₂]) hb hd (ψ := ψ)
    (fun i => congrArg some (Subsingleton.elim (α := Fin 1) _ _)) v hv 1 ?_
    ((isUniversalArrow_of_isStronglyCocartesian ha₂).comp hX) Θ ?_ fun Z => hR Θ hΘ Z
  · refine Fin.forall_fin_two.2 ⟨fun _ => ?_, fun h => (h rfl).elim⟩
    exact e₁ ▸ (isUniversalArrow_of_isStronglyCocartesian ha₁).comp hv₁
  · exact (Category.assoc _ _ _).trans ((congrArg (a₂ ≫ ·) e).trans e₂.symm)

end SatakeTheory
