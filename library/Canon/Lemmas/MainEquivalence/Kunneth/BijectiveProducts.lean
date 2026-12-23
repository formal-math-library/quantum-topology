import Canon.Lemmas.MainEquivalence.FieldPoints.HomBijective
import Canon.Lemmas.MainEquivalence.Kunneth.FunctorSums

/-!
# Bijectivity on the maps from an exterior product

Two functors that agree on exterior products carry sums of exterior products of maps to such sums.
So if these sums are all maps between exterior products, in one way, and the exterior products
generate, the second functor is bijective on the maps from an exterior product as soon as the first
is bijective on the maps from its first factor.

## Main results

* `MainEquivalence.homBijective_product`: the theorem.
-/

universe w

open CategoryTheory Limits Function Pretriangulated Triangulated.CompactThick ExteriorProduct

namespace MainEquivalence

variable {T C₀ C₁ D₀ D₁ : Type*} [Category* T] [Category* C₀] [Category* C₁] [Category* D₀]
  [Category* D₁] [Preadditive C₀] [Preadditive C₁] [Preadditive D₀] [Preadditive D₁]
  {q : T ⥤ C₀ ⥤ C₁} {p : T ⥤ D₀ ⥤ D₁} [∀ M, (q.obj M).Additive] [∀ M, (p.obj M).Additive]
  {e₀ : C₀ ⥤ D₀} {e₁ : C₁ ⥤ D₁} [e₀.Additive] [e₁.Additive]
  (κ : q ⋙ (Functor.whiskeringRight _ _ _).obj e₁ ≅ p ⋙ (Functor.whiskeringLeft _ _ _).obj e₀)

include κ

/-- A functor is bijective on the maps between exterior products, if they are sums of exterior
products of maps, also between the values, and a functor is bijective on those. -/
theorem map_bijective_product {N M : T} {ι : Type*} {f : ι → (N ⟶ M)} {A G : C₀}
    (h : Bijective (e₀.map : (A ⟶ G) → _)) (hq : Bijective (sumMap q f A G))
    (hp : Bijective (sumMap p f (e₀.obj A) (e₀.obj G))) :
    Bijective (e₁.map : ((q.obj N).obj A ⟶ (q.obj M).obj G) → _) := by
  let a : (ι →₀ (A ⟶ G)) ≃+ (ι →₀ (e₀.obj A ⟶ e₀.obj G)) :=
    Finsupp.mapRange.addEquiv (AddEquiv.ofBijective e₀.mapAddHom h)
  have h' : e₁.map ∘ sumMap q f A G = (((κ.app N).app A).symm.homCongr ((κ.app M).app G).symm) ∘
      sumMap p f (e₀.obj A) (e₀.obj G) ∘ a := funext fun x => map_sumMap (F := 𝟭 T) κ f x
  rw [← Bijective.of_comp_iff _ hq, h', Equiv.comp_bijective, Bijective.of_comp_iff _ a.bijective]
  exact hp

variable [HasZeroObject C₁] [HasZeroObject D₁] [HasShift C₀ ℤ] [HasShift C₁ ℤ] [HasShift D₁ ℤ]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [∀ n : ℤ, (shiftFunctor D₁ n).Additive]
  [Pretriangulated C₁] [Pretriangulated D₁] [HasCoproducts.{w} C₁] [HasCoproducts.{w} D₁]
  [e₁.CommShift ℤ] [e₁.IsTriangulated] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) e₁]
  [∀ M, (q.obj M).CommShift ℤ]

/-- **The maps from an exterior product**: a functor is bijective on them, if the exterior products
generate and the functor without the second factor is bijective on the maps from the first. -/
theorem homBijective_product {N : T} {A : C₀} (hA : e₀.homBijective A)
    (hq : factorsFiniteSums.{w} C₁ ((q.obj N).obj A))
    (hp : factorsFiniteSums.{w} D₁ ((p.obj N).obj (e₀.obj A))) {ℳ : ObjectProperty T}
    (hgen : ∀ Y, (products q ℳ).localizingClosure.{w} Y) {ι : T → Type*}
    (f : ∀ M, ι M → (N ⟶ M)) (hC : ∀ M, ℳ M → ∀ G, Bijective (sumMap q (f M) A G))
    (hD : ∀ M, ℳ M → ∀ G, Bijective (sumMap p (f M) (e₀.obj A) G)) :
    e₁.homBijective ((q.obj N).obj A) := fun Y => by
  have hl := Triangulated.isLocalizing_homBijectiveFrom e₁ hq
    ((factorsFiniteSums.{w} D₁).prop_of_iso ((κ.symm.app N).app A) hp)
  refine e₁.map_bijective_of_iso (Iso.refl _) ((shiftFunctorZero C₁ ℤ).app Y)
    (hgen Y _ hl (fun Z hZ n => ?_) 0)
  obtain ⟨M, G, hM, rfl⟩ := hZ
  exact e₁.map_bijective_of_iso (Iso.refl _) (((q.obj M).commShiftIso n).app G)
    (map_bijective_product κ (hA _) (hC M hM _) (hD M hM _))

end MainEquivalence
