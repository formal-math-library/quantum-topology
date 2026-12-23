import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CommutatorProducts

/-!
# Commutators are natural in the sheaf

A map `κ` of the images of two colours can be joined to a sheaf `V`.  Its maps of joins, and so its
commutators, are natural in `V`.

## Main results

* `SatakeTheory.MainEquivalence.colourImage_map_whiskerLeft`: maps of sheaves with the same image.
* `SatakeTheory.MainEquivalence.SheafPair.map_whiskerRight_comp`: maps of joins are natural.
* `SatakeTheory.MainEquivalence.IsCommutator.map_comp_whiskerRight`: **commutators are natural.**
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor FactorisationOperad
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {r s n : ℕ} {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}
  {hΦ : KeepsOperations P Q Φ}
  {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V V' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}
  {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (s + 1) → Fin (n + 1)}
  {h : AreJointlySurjective φ ψ}

/-- Maps of sheaves with the same image have exterior products with the same image. -/
theorem colourImage_map_whiskerLeft (hP : HasTuples P) (hQ : HasTuples Q)
    (h : AreJointlySurjective φ ψ) (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s)))
    {a a' : A ⟶ A'} (e : (colourImage R hΦ r).map a = (colourImage R hΦ r).map a') :
    (colourImage R hΦ n).map ((sheafRelabel ψ).obj V ◁ (sheafRelabel φ).map a) =
      (colourImage R hΦ n).map ((sheafRelabel ψ).obj V ◁ (sheafRelabel φ).map a') := by
  obtain ⟨E⟩ := SheafPair.nonempty R hP A V
  obtain ⟨E'⟩ := SheafPair.nonempty R hP A' V
  exact (MemberJoin.existsUnique_isMap hQ _ _ _).unique
    (E.isMap_image hΦ hP h (Equiv.refl _) E' a) (e ▸ E.isMap_image hΦ hP h (Equiv.refl _) E' a')

/-- The maps of joins with a map `κ` are natural in the other sheaf. -/
theorem SheafPair.map_whiskerRight_comp (hP : HasTuples P) (hQ : HasTuples Q)
    {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'} {o : Equiv.Perm (Fin 2)}
    {E : SheafPair R A V} {E' : SheafPair R A' V} {f}
    (hf : (E.image hΦ h o).IsMap (E'.image hΦ h o) κ f) {E₁ : SheafPair R A V'}
    {E₁' : SheafPair R A' V'} {f₁} (hf₁ : (E₁.image hΦ h o).IsMap (E₁'.image hΦ h o) κ f₁)
    (v : V ⟶ V') : f ≫ (colourImage R hΦ n).map ((sheafRelabel ψ).map v ▷ _) =
      (colourImage R hΦ n).map ((sheafRelabel ψ).map v ▷ _) ≫ f₁ := by
  obtain ⟨u, hu, h₁, h₂, h₃⟩ := E.exists_map hP E₁ (𝟙 A) v
  obtain ⟨u', hu', h₁', h₂', h₃'⟩ := E'.exists_map hP E₁' (𝟙 A') v
  obtain ⟨τ, ⟨hτ, e₁, e₂⟩, e⟩ := hf
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h₁ h₁'
  have h₄ := hf₁.comp_arrow hQ (σ := Φ.map u) (σ' := Φ.map u') (hΦ.isHomLift hu') hτ
    (SheafTriple.map_comp_map_comp h₁ h₁' e₁.symm)
    (fun _ _ => SheafTriple.map_comp_map h₂ h₂' ?_) (hΦ.isHomLift hu)
  · refine Subtype.ext (eq_of_fac (E.image hΦ h o).isStronglyCocartesian_arrow
      (f ≫ (colourImage R hΦ n).map ((sheafRelabel ψ).map v ▷ _)).2
      ((colourImage R hΦ n).map ((sheafRelabel ψ).map v ▷ _) ≫ f₁).2 ?_)
    have h₅ := SheafTriple.map_comp_map_comp' (h₃ h o).symm (h₃' h o).symm h₄
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, tensorHom_id,
      tensorHom_id] at h₅
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
    exact (Category.assoc _ _ _).trans h₅.symm
  · refine (Φ.map_comp _ _).trans (Eq.trans ?_ (congrArg (τ ≫ ·) (Φ.map_comp _ _).symm))
    exact (congrArg (· ≫ _) (e₂ (1 : Fin 2) (show (1 : Fin 2) ≠ 0 by decide)).symm).trans
      (Category.assoc _ _ _)

variable [Preadditive (Q.Fiber (wholeObj.{u} n))]
  {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}
  {d : (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A ⟶
    (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A'}
  {d' : (sheafRelabel ψ).obj V' ⊗ (sheafRelabel φ).obj A ⟶
    (sheafRelabel ψ).obj V' ⊗ (sheafRelabel φ).obj A'}

/-- **Commutators are natural in the sheaf.** -/
theorem IsCommutator.map_comp_whiskerRight (hP : HasTuples P) (hQ : HasTuples Q)
    (hd : IsCommutator hΦ V h κ d) (hd' : IsCommutator hΦ V' h κ d') (v : V ⟶ V') :
    (colourImage R hΦ n).map (d ≫ (sheafRelabel ψ).map v ▷ _) =
      (colourImage R hΦ n).map ((sheafRelabel ψ).map v ▷ _ ≫ d') := by
  obtain ⟨E, E', f, g, hf, hg, e⟩ := hd
  obtain ⟨E₁, E₁', f₁, g₁, hf₁, hg₁, e₁⟩ := hd'
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, e, e₁, Preadditive.sub_comp,
    Preadditive.comp_sub]
  exact congrArg₂ (· - ·) (SheafPair.map_whiskerRight_comp hP hQ hf hf₁ v)
    (SheafPair.map_whiskerRight_comp hP hQ hg hg₁ v)

end SatakeTheory.MainEquivalence
