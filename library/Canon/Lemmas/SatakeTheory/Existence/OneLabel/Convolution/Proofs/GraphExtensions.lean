import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ExtendedProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ComponentProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.LoopParts

/-!
# Products of crystals on graphs from the graphs of loops

The crystals of the lifts of Satake modules to graphs vanish off the component of the graphs of
loops.  So products of their restrictions to these components are products on all graphs.

## Main results

* `SatakeTheory.nonempty_schemeProducts_of_isCompl`: sheaves that vanish off open and closed parts.
* `SatakeTheory.nonempty_graphProducts`: the crystals of lifts.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry MonoidalCategory LanglandsStatement
  LanglandsSatake
open DerivedGeometry.Prestack (schemeDeRham)
open LanglandsSpectral (sheafColours toSheafColours colourPullback exists_colourPullback_id)

namespace SatakeTheory

section Graphs

open OneLabel

attribute [local instance] additiveColours additive_colourPullback

/-- Pullback of sheaves along the identity is injective on maps. -/
theorem injective_colourPullback_id {k : Type u} [Field k] [CharZero k] {X : Prestack k}
    (A B : sheafColours X) :
    Function.Injective ((colourPullback (𝟙 X)).map : (A ⟶ B) → _) := by
  obtain ⟨e, -, -⟩ := exists_colourPullback_id (Category.comp_id (𝟙 X))
  have : (colourPullback (𝟙 X)).Faithful := Functor.Faithful.of_comp_iso e
  exact Functor.map_injective _

section Parts

variable {k : Type u} [Field k] [CharZero k]
  {T A : ℕ → ℕ → (smoothSeparatedFiniteType k).FullSubcategory} {ι : ∀ a b : ℕ, T a b ⟶ A a b}
  [∀ a b, IsOpenImmersion (ι a b).hom.left]
  {comp₀ : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → ((T b c).obj ⨯ (T a b).obj ⟶ (T a c).obj)}
  {comp : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → ((A b c).obj ⨯ (A a b).obj ⟶ (A a c).obj)}
  {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮] [Preadditive 𝒮] [Linear k 𝒮] {I : Type*}
  {s : I → 𝒮} {n : I → ℕ}
  {K : ∀ (i : I) {a b : ℕ}, a + n i ≤ b → sheafColours ((schemeDeRham k).obj (A a b).obj)}
  {z : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b), k → (K i h ⟶ K i h)}
  (hι : ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c),
    comp₀ hab hbc ≫ (ι a c).hom = prod.map (ι b c).hom (ι a b).hom ≫ comp hab hbc)
  (hK : ∀ (x : I) {a b : ℕ} (h : a + n x ≤ b),
    ∃ (B : (smoothSeparatedFiniteType k).FullSubcategory) (j : B ⟶ A a b),
      IsOpenImmersion j.hom.left ∧ IsCompl (Set.range (ι a b).hom.left) (Set.range j.hom.left) ∧
        IsZero ((colourPullback ((schemeDeRham k).map j.hom)).obj (K x h)))

include hι hK in
/-- Products of the restrictions of sheaves that vanish off open and closed parts. -/
theorem nonempty_schemeProducts_of_isCompl (G : SchemeProducts (PullbackComp.sheaves k) comp₀ s
      (K := fun i {a b} h => (colourPullback ((schemeDeRham k).map (ι a b).hom)).obj (K i h))
      fun i {_ _} h r => (colourPullback _).map (z i h r)) :
    Nonempty (SchemeProducts (PullbackComp.sheaves k) comp s z) := by
  have (a b : ℕ) : Mono (ι a b).hom := Over.mono_of_mono_left _
  refine SchemeProducts.nonempty_of_parts (κ := PullbackComp.sheaves k) (z := z)
    (ι := fun a b => (ι a b).hom) hι
    (fun A B => injective_colourPullback_id A B) (fun x y {a b c} hx hy F => ?_)
    (fun x y w {a b c e} hx hy hw F => ?_) G
  · obtain ⟨_, j₁, _, h₁, z₁⟩ := hK x hx
    obtain ⟨_, j₂, _, h₂, z₂⟩ := hK y hy
    exact bijective_colourPullback_prodMap (ι b c) j₁ (ι a b) j₂ h₁ h₂ z₁ z₂ F
  · obtain ⟨_, j₁, _, h₁, z₁⟩ := hK x hx
    obtain ⟨_, j₂, _, h₂, z₂⟩ := hK y hy
    obtain ⟨_, j₃, _, h₃, z₃⟩ := hK w hw
    exact (bijective_colourPullback_prodMap₃ (ι c e) j₁ (ι b c) j₂ (ι a b) j₃ h₁ h₂ h₃ z₁ z₂ z₃
      F).injective

end Parts

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (LanglandsTheory.CrystalPoint.schemePrestack Y.obj).deRham :
      SSet.{u + 1})} (hE : ∀ Y, IsCrystalComparison Y (E Y)) (hρ : IsSelfDual ρ)
  [MonoidalCategory (ρ.SatakeCategory P)] {I : Type*} {s : I → ρ.SatakeCategory P}

include hE in
/-- **Products of the crystals of lifts on the graphs of loops** give products on all graphs. -/
theorem nonempty_graphProducts (G : SchemeProducts (PullbackComp.sheaves k)
      (Y := fun a b => (loopSpace ρ a b).toOver) (fun hab hbc => (loopMult hρ hab hbc).map) s
      (n := fun i => satakeLevel ρ P (s i))
      (K := fun i {a b} h => (colourPullback ((schemeDeRham k).map (loopι ρ a b).map)).obj
        (satakeValue P E (s i) h))
      fun i {a b} h c => (colourPullback ((schemeDeRham k).map (loopι ρ a b).map)).map
        (satakeScalar P E (s i) h c)) :
    Nonempty (SchemeProducts (PullbackComp.sheaves k) (fun {a b c} _ _ => graphComp ρ a b c) s
      (n := fun i => satakeLevel ρ P (s i)) fun i {_ _} h => satakeScalar P E (s i) h) := by
  have hs (a b : ℕ) : smoothSeparatedFiniteType k (loopSpace ρ a b).toOver :=
    smoothSeparatedFiniteType_of_isOpenImmersion (graphSmooth ρ a b).property (loopι ρ a b).map
  let i (a b : ℕ) : (⟨_, hs a b⟩ : (smoothSeparatedFiniteType k).FullSubcategory) ⟶
    graphSmooth ρ a b := ObjectProperty.homMk (loopι ρ a b).map
  have (a b : ℕ) : IsOpenImmersion (i a b).hom.left :=
    inferInstanceAs (IsOpenImmersion (loopι ρ a b).map.left)
  exact nonempty_schemeProducts_of_isCompl (ι := i)
    (fun hab hbc => congrArg SmoothSpace.Hom.map (loopMult_loopι hρ hab hbc))
    (fun x {a b} h => by
      obtain ⟨B, j, h₁, h₂, h₃⟩ := exists_compl_loopSpace P hE hρ ((Nat.le_add_right a _).trans h)
      refine ⟨B, j, h₁, h₂, ?_⟩
      rw [satakeValue]
      exact h₃ _) G

end Graphs

end SatakeTheory

end
