import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.OpenImages

/-!
# The Thom isomorphism and direct images

For characters of a quotient stack and a set `I` of them, the Thom isomorphism goes from the classes
on the stack to the classes on the sum of the line bundles that vanish away from the zeros of the
coordinates in `I`. It commutes with the direct images of the classes on an open substack.

If products with the Chern classes of the characters in `I` are injective, classes on the zeros of
the coordinates are determined by their restrictions to the sum of the line bundles, where the Thom
isomorphism is the product with the Chern classes (`lineSum.thom_openImage_of_injective`). In
general, one first passes to a gerbe, where the products are injective (`lineSum.thom_openImage`).

## Main results

* `lineSum.pullZeros_openImage`: direct images of classes on the zeros of coordinates are natural.
* `lineSum.thom_openImage`: the Thom isomorphism commutes with direct images.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open MvPolynomial (X)

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S S' T T' : QuotientStack k}

section Composite

variable {U U' : QuotientStack k}

omit [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
/-- The isomorphisms for composites of maps are associative. -/
theorem Classes.map_compIso {a : Map S T} (ha : a.IsSmooth) {b : Map T U} (hb : b.IsSmooth)
    {c : Map U U'} (hc : c.IsSmooth) {x : Map S U} (hx : x.IsSmooth) (h₁ : b.comp a = x)
    {y : Map T U'} (hy : y.IsSmooth) (h₂ : c.comp b = y) {z : Map S U'} (hz : z.IsSmooth)
    (h₃ : c.comp x = z) (h₄ : y.comp a = z)
    (R : Sheaf (etaleTopology U' F) (ModuleCat.{0} ℤ_[ℓ])) :
    (inverseImage ha ℤ_[ℓ]).map ((compIso F ℓ @hb @hc @hy h₂).hom.app R) ≫
        (compIso F ℓ @ha @hy @hz h₄).hom.app R =
      (compIso F ℓ @ha @hb @hx h₁).hom.app ((inverseImage hc ℤ_[ℓ]).obj R) ≫
        (compIso F ℓ @hx @hc @hz h₃).hom.app R := by
  subst h₁ h₂ h₃
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ?_))
  rfl

omit [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
/-- Squares of maps compose. -/
theorem inverseSquareHom_comp {j : Map S' S} (hj : j.IsSmooth) {i : Map T' T} (hi : i.IsSmooth)
    {l : Map U' U} (hl : l.IsSmooth) {φ : Map S T} (hφ : φ.IsSmooth) {φ' : Map S' T'}
    (hφ' : φ'.IsSmooth) {θ : Map T U} (hθ : θ.IsSmooth) {θ' : Map T' U'} (hθ' : θ'.IsSmooth)
    (h₁ : i.comp φ' = φ.comp j) (h₂ : l.comp θ' = θ.comp i) {η : Map S U} (hη : η.IsSmooth)
    (h₃ : θ.comp φ = η) {η' : Map S' U'} (hη' : η'.IsSmooth) (h₄ : θ'.comp φ' = η')
    (h₅ : l.comp η' = η.comp j) {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    {Q : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
    {R : Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])} (f : P ⟶ (inverseImage hφ ℤ_[ℓ]).obj Q)
    (g : Q ⟶ (inverseImage hθ ℤ_[ℓ]).obj R) :
    squareMap @hj @hφ @hφ' @hi h₁ f ≫
        (inverseImage hφ' ℤ_[ℓ]).map (squareMap @hi @hθ @hθ' @hl h₂ g) ≫
          (Classes.compIso F ℓ @hφ' @hθ' @hη' h₄).hom.app ((inverseImage hl ℤ_[ℓ]).obj R) =
      squareMap @hj @hη @hη' @hl h₅ (f ≫ (inverseImage hφ ℤ_[ℓ]).map g ≫
        (Classes.compIso F ℓ @hφ @hθ @hη h₃).hom.app R) := by
  have hx : (φ.comp j).IsSmooth := Map.IsSmooth.comp hφ hj
  have hy : (θ.comp i).IsSmooth := Map.IsSmooth.comp hθ hi
  have hz : (η.comp j).IsSmooth := Map.IsSmooth.comp hη hj
  have e₁ : θ.comp (φ.comp j) = η.comp j := congrArg (·.comp j) h₃
  have e₂ : (θ.comp i).comp φ' = η.comp j := (congrArg θ.comp h₁).trans e₁
  have c₁ := Classes.map_compIso @hφ' @hi @hθ @hx h₁ @hy rfl @hz e₁ e₂ R
  have c₂ := Classes.map_compIso @hφ' @hθ' @hl @hη' h₄ @hy h₂ @hz h₅ e₂ R
  have c₃ := Classes.map_compIso @hj @hφ @hθ @hx rfl @hη h₃ @hz e₁ rfl R
  have n₁ : (inverseImage hφ' ℤ_[ℓ]).map ((inverseImage hi ℤ_[ℓ]).map g) ≫ _ = _ ≫ _ :=
    (Classes.compIso F ℓ @hφ' @hi @hx h₁).hom.naturality g
  have n₂ : (inverseImage hj ℤ_[ℓ]).map ((inverseImage hφ ℤ_[ℓ]).map g) ≫ _ = _ ≫ _ :=
    (Classes.compIso F ℓ @hj @hφ @hx rfl).hom.naturality g
  refine (cancel_mono ((Classes.compIso F ℓ @hη' @hl @hz h₅).hom.app R)).1 ?_
  simp only [squareMap, Category.assoc, Functor.map_comp, Iso.inv_hom_id_app, ← c₂]
  rw [← Functor.map_comp_assoc _ ((Classes.compIso F ℓ @hθ' @hl @hy h₂).inv.app R),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, c₁, reassoc_of% n₁,
    Iso.inv_hom_id_app_assoc, ← reassoc_of% n₂, ← c₃]
  exact congrArg (fun u ↦ _ ≫ _ ≫ _ ≫ u) (Category.comp_id _).symm

end Composite

omit [Fintype k] in
/-- The zeros of the inverse images of some functions. -/
theorem Map.isPreimage_image (φ : Map S T) (Z : Set (SemiInvariant T)) :
    φ.IsPreimage Z ((fun c ↦ c.pullback φ) '' Z) := fun A _ _ x I ↦ by
  rw [Set.forall_mem_image]
  rfl

namespace lineSum

section Image

variable {ι : Type} {χ : ι → Character S} {χ' : ι → Character S'} {j : Map S' S} (hj : j.IsSmooth)
  {h : ∀ i, (χ i).pullback j = χ' i} (hJ : (map j h).IsSmooth) (hπ : (projection χ).IsSmooth)
  (hπ' : (projection χ').IsSmooth) {Z : Set (SemiInvariant S)} (hZ : j.IsOpenAround Z)
  {Y : Set (SemiInvariant (lineSum χ))} (hYZ : (projection χ).IsPreimage Z Y)

include hZ hYZ in
omit [Fintype k] in
/-- The inverse image of an open substack in the sum of line bundles. -/
theorem isOpenAround_map : (map j h).IsOpenAround Y :=
  hZ.of_preimage (j := map j h) (φ := projection χ) hZ.bijective_onGroup
    (fun _ _ _ _ _ h ↦ Prod.ext (hZ.injective_onPoints _ congr(($h).1)) congr(($h).2))
    (fun _ _ _ x ↦
      ⟨fun ⟨y, hy⟩ ↦ ⟨y.1, congr(($hy).1)⟩, fun ⟨y, hy⟩ ↦ ⟨(y, x.2), Prod.ext hy rfl⟩⟩) hYZ

variable {r : ℕ} (τ : ZeroClass F ℓ Z r) {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {I : Finset ι} (x : Classes ((inverseImage hj ℤ_[ℓ]).obj P))

omit [IsAlgClosed F] in
include h in
/-- The direct image is linear for polynomials in Chern classes. -/
theorem openImage_eval [IsAlgClosed F] (hτ : ∀ i {b b' a a' : ℤ} (hb : b + r = b')
      (ha : a + r = a'), c.Commutes (χ i) (τ _ _ hb) (τ _ _ ha)) (p : MvPolynomial ι ℤ_[ℓ]) :
    Classes.openImage @hj hZ τ P (c.eval χ' p x) =
      c.eval χ p (Classes.openImage @hj hZ τ P x) := by
  induction p using MvPolynomial.induction_on generalizing x with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact map_smul (Classes.openImage @hj hZ τ P) r x
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, hp, hq]
    rfl
  | mul_X p i hp =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hp, c.eval_X, c.eval_X,
      Classes.openImage_mul @hj hZ τ c (hτ i) (value_onGroup j h i)]

variable [Finite ι] (d : SmoothGerbe χ) (d' : SmoothGerbe χ')
  {w : Classes ((inverseImage hJ ℤ_[ℓ]).obj (zeros @hπ P I))}
  (hw : Classes.comap (zerosHom @hπ' @hπ @hj @hJ (𝟙 ((inverseImage hj ℤ_[ℓ]).obj P)) I) w =
    thom c @hπ' I _ d' x)

include hw in
/-- The Thom isomorphism commutes with direct images if products with the Chern classes are
injective. -/
theorem thom_openImage_of_injective (hχ : ∀ i ∈ I, Function.Injective (c.mul (χ i) (P := P)))
    (hτ : ∀ i {b b' a a' : ℤ} (hb : b + r = b') (ha : a + r = a'),
      c.Commutes (χ i) (τ _ _ hb) (τ _ _ ha)) :
    thom c @hπ I P d (Classes.openImage @hj hZ τ P x) =
      Classes.openImage @hJ (isOpenAround_map hZ hYZ) (τ.pull @hπ hYZ) (zeros @hπ P I) w := by
  refine (comap_noCommonZero c @hπ rfl hχ (isOpenQuotient_toClosedPart _ _)).1 ?_
  rw [comap_thom, ← openImage_eval c @hj (h := h) hZ τ x hτ]
  have h₁ := Classes.comap_pull_openImage @hJ (isOpenAround_map (h := h) hZ hYZ) @hj hZ @hπ @hπ' rfl
    hYZ (𝟙 ((inverseImage hπ ℤ_[ℓ]).obj P)) τ (c.eval χ' (∏ i ∈ I, X i) x)
  rw [Classes.comap_id] at h₁
  refine h₁.trans (Eq.trans ?_ (Classes.comap_openImage @hJ _ _ (toZeros @hπ P I) w).symm)
  refine congrArg (Classes.openImage @hJ _ _ _) ?_
  have h₂ := congrArg (Classes.comap (toZeros @hπ' _ I)) hw
  rw [Classes.comap_comap, toZeros_zerosHom, comap_thom, ← Classes.comap_comap] at h₂
  have h₃ : squareMap @hJ @hπ @hπ' @hj rfl (𝟙 ((inverseImage hπ ℤ_[ℓ]).obj P)) ≫
      sheafHom @hπ' @hπ @hj @hJ (𝟙 ((inverseImage hj ℤ_[ℓ]).obj P)) = 𝟙 _ :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ rfl))
  rw [← h₂, Classes.comap_comap, h₃, Classes.comap_id]

end Image

section Square

variable {ι : Type} {χ : ι → Character S} {χ' : ι → Character S'} {ψ : ι → Character T}
  {ψ' : ι → Character T'} (hπ : (projection χ).IsSmooth) (hπ' : (projection χ').IsSmooth)
  (hρ : (projection ψ).IsSmooth) (hρ' : (projection ψ').IsSmooth)
  {j : Map S' S} (hj : j.IsSmooth) {h₁ : ∀ s, (χ s).pullback j = χ' s} (hJ : (map j h₁).IsSmooth)
  {i : Map T' T} (hi : i.IsSmooth) {h₂ : ∀ s, (ψ s).pullback i = ψ' s} (hK : (map i h₂).IsSmooth)
  {φ : Map S T} (hφ : φ.IsSmooth) {h₃ : ∀ s, (ψ s).pullback φ = χ s} (hΦ : (map φ h₃).IsSmooth)
  {φ' : Map S' T'} (hφ' : φ'.IsSmooth) {h₄ : ∀ s, (ψ' s).pullback φ' = χ' s}
  (hΦ' : (map φ' h₄).IsSmooth) (hc : i.comp φ' = φ.comp j)
  {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {Q : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} (f : P ⟶ (inverseImage hφ ℤ_[ℓ]).obj Q)
  (I : Finset ι)

include hc in
omit [Fintype k] in
theorem map_comp_map_eq : (map i h₂).comp (map φ' h₄) = (map φ h₃).comp (map j h₁) := by
  have h₅ (s) : (ψ s).pullback (φ.comp j) = χ' s := by
    rw [← h₁, ← h₃]
    rfl
  exact (map_comp_map (h'' := h₅) hc).trans (map_comp_map (h'' := h₅) rfl).symm

omit [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
/-- The maps between the sheaves on the zeros of some coordinates compose to a square. -/
theorem zerosHom_inverseSquareHom :
    zerosHom @hπ' @hπ @hj @hJ (𝟙 ((inverseImage hj ℤ_[ℓ]).obj P)) I ≫
        squareMap @hJ @hΦ @hΦ' @hK (map_comp_map_eq hc) (zerosHom @hπ @hρ @hφ @hΦ f I) =
      zerosHom @hπ' @hρ' @hφ' @hΦ' (squareMap @hj @hφ @hφ' @hi hc f) I ≫
        (inverseImage hΦ' ℤ_[ℓ]).map
          (zerosHom @hρ' @hρ @hi @hK (𝟙 ((inverseImage hi ℤ_[ℓ]).obj Q)) I) := by
  have hη : (φ.comp j).IsSmooth := Map.IsSmooth.comp hφ hj
  have h₅ (s) : (ψ s).pullback (φ.comp j) = χ' s := by
    rw [← h₁, ← h₃]
    rfl
  have hH : (map (φ.comp j) h₅).IsSmooth := isSmooth_map _ _ hη
  have e₁ := zerosHom_comp @hπ' @hπ @hj @hJ (𝟙 ((inverseImage hj ℤ_[ℓ]).obj P)) I @hφ @hρ @hΦ f
    @hη rfl @hH
  have e₂ := zerosHom_comp @hπ' @hρ' @hφ' @hΦ' (squareMap @hj @hφ @hφ' @hi hc f) I @hi @hρ
    @hK (𝟙 ((inverseImage hi ℤ_[ℓ]).obj Q)) @hη hc @hH
  have e₃ : 𝟙 ((inverseImage hj ℤ_[ℓ]).obj P) ≫ (inverseImage hj ℤ_[ℓ]).map f ≫
      (Classes.compIso F ℓ @hj @hφ @hη rfl).hom.app Q = squareMap @hj @hφ @hφ' @hi hc f ≫
        (inverseImage hφ' ℤ_[ℓ]).map (𝟙 ((inverseImage hi ℤ_[ℓ]).obj Q)) ≫
          (Classes.compIso F ℓ @hφ' @hi @hη hc).hom.app Q := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, squareMap,
      Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    exact congrArg _ (Category.comp_id _).symm
  rw [e₃, ← e₂] at e₁
  have hψ : ((map φ h₃).comp (map j h₁)).IsSmooth := hH
  let α := Classes.compIso F ℓ @hJ @hΦ @hψ rfl
  let β := Classes.compIso F ℓ @hΦ' @hK @hψ (map_comp_map_eq hc)
  have e₄ : zerosHom @hπ' @hπ @hj @hJ (𝟙 ((inverseImage hj ℤ_[ℓ]).obj P)) I ≫
      (inverseImage hJ ℤ_[ℓ]).map (zerosHom @hπ @hρ @hφ @hΦ f I) ≫ α.hom.app (zeros @hρ Q I) =
    zerosHom @hπ' @hρ' @hφ' @hΦ' (squareMap @hj @hφ @hφ' @hi hc f) I ≫
      (inverseImage hΦ' ℤ_[ℓ]).map
        (zerosHom @hρ' @hρ @hi @hK (𝟙 ((inverseImage hi ℤ_[ℓ]).obj Q)) I) ≫
          β.hom.app (zeros @hρ Q I) := e₁
  have e₅ := congrArg (· ≫ β.inv.app (zeros @hρ Q I)) e₄
  simp only [Category.assoc, Iso.hom_inv_id_app] at e₅
  rw [squareMap, e₅]
  exact congrArg _ (Category.comp_id _)

omit [Fintype k] in
/-- The zeros of the inverse images of functions on the sums of line bundles. -/
theorem isPreimage_map_of_isPreimage {Y : Set (SemiInvariant T)} {Z : Set (SemiInvariant S)}
    (h : φ.IsPreimage Y Z) {Y' : Set (SemiInvariant (lineSum ψ))}
    {Z' : Set (SemiInvariant (lineSum χ))} (hY : (projection ψ).IsPreimage Y Y')
    (hZ : (projection χ).IsPreimage Z Z') : (map φ h₃).IsPreimage Y' Z' :=
  fun A _ _ x I ↦ (hY A ((map φ h₃).onPoints x) I).symm.trans
    ((h A ((projection χ).onPoints x) I).trans (hZ A x I))

variable {I} [Finite ι] {Y : Set (SemiInvariant T)} (hY : i.IsOpenAround Y)
  {Z : Set (SemiInvariant S)} (hZ : j.IsOpenAround Z) (hYZ : φ.IsPreimage Y Z)
  {Y' : Set (SemiInvariant (lineSum ψ))} (hY' : (projection ψ).IsPreimage Y Y')
  {Z' : Set (SemiInvariant (lineSum χ))} (hZ' : (projection χ).IsPreimage Z Z') {r : ℕ}
  (τ : ZeroClass F ℓ Y r) (d₁ : SmoothGerbe χ) (d₂ : SmoothGerbe χ') (d₃ : SmoothGerbe ψ)
  (d₄ : SmoothGerbe ψ') (x : Classes ((inverseImage hi ℤ_[ℓ]).obj Q))
  {v : Classes ((inverseImage hK ℤ_[ℓ]).obj (zeros @hρ Q I))}
  (hv : Classes.comap (zerosHom @hρ' @hρ @hi @hK (𝟙 ((inverseImage hi ℤ_[ℓ]).obj Q)) I) v =
    thom c @hρ' I _ d₄ x)
  {w : Classes ((inverseImage hJ ℤ_[ℓ]).obj (zeros @hπ P I))}
  (hw : Classes.comap (zerosHom @hπ' @hπ @hj @hJ (𝟙 ((inverseImage hj ℤ_[ℓ]).obj P)) I) w =
    thom c @hπ' I _ d₂
      (Classes.comap (squareMap @hj @hφ @hφ' @hi hc f) (Classes.pull @hφ' _ x)))

include hv hw in
/-- The inverse image of a Thom class is a Thom class. -/
theorem comap_inverseSquareHom_zerosHom :
    Classes.comap (squareMap @hJ @hΦ @hΦ' @hK (map_comp_map_eq hc)
      (zerosHom @hπ @hρ @hφ @hΦ f I)) (Classes.pull @hΦ' _ v) = w := by
  have := isIso_zerosHom @hπ' @hπ @hj @hJ (𝟙 ((inverseImage hj ℤ_[ℓ]).obj P)) I
  refine (Classes.bijective_comap
    (zerosHom @hπ' @hπ @hj @hJ (𝟙 ((inverseImage hj ℤ_[ℓ]).obj P)) I)).1 ?_
  rw [hw, Classes.comap_comap, zerosHom_inverseSquareHom @hπ @hπ' @hρ @hρ', ← Classes.comap_comap,
    ← Classes.pull_comap, hv]
  exact pullZeros_thom_naturality c @hπ' d₂ @hρ' @hφ' @hΦ' _ d₄ x

include hΦ' hv hw in
/-- The direct images of classes on the zeros of some coordinates are natural. -/
theorem pullZeros_openImage : pullZeros @hπ @hρ @hφ @hΦ f I
    (Classes.openImage @hK (isOpenAround_map hY hY') (τ.pull @hρ hY') (zeros @hρ Q I) v) =
      Classes.openImage @hJ (isOpenAround_map hZ hZ') ((τ.pull @hφ hYZ).pull @hπ hZ')
        (zeros @hπ P I) w := by
  have h₅ := isPreimage_map_of_isPreimage (φ := φ) (h₃ := h₃) hYZ hY' hZ'
  have h₆ := Classes.comap_pull_openImage @hJ (isOpenAround_map (h := h₁) hZ hZ') @hK
    (isOpenAround_map (h := h₂) hY hY') @hΦ @hΦ' (map_comp_map_eq hc) h₅
      (zerosHom @hπ @hρ @hφ @hΦ f I) (τ.pull @hρ hY') v
  rw [comap_inverseSquareHom_zerosHom c @hπ @hπ' @hρ @hρ' @hj @hJ @hi @hK @hφ @hΦ @hφ' @hΦ' hc f d₂
    d₄ x hv hw] at h₆
  refine h₆.trans ?_
  have hψ : ((projection ψ).comp (map φ h₃)).IsSmooth := Map.IsSmooth.comp hρ hΦ
  have h₇ : (τ.pull @hρ hY').pull @hΦ h₅ = (τ.pull @hφ hYZ).pull @hπ hZ' :=
    (τ.pull_pull @hρ hY' @hΦ h₅ @hψ rfl (hY'.comp h₅)).trans
      (τ.pull_pull @hφ hYZ @hπ hZ' @hψ rfl (hY'.comp h₅)).symm
  rw [h₇]

end Square

section Gerbe

open gerbe

variable {ι : Type} [Finite ι] {χ : ι → Character S} {χ' : ι → Character S'} {j : Map S' S}
  (hj : j.IsSmooth) {h : ∀ i, (χ i).pullback j = χ' i} (hJ : (map j h).IsSmooth)
  (hπ : (projection χ).IsSmooth) (hπ' : (projection χ').IsSmooth) {Z : Set (SemiInvariant S)}
  (hZ : j.IsOpenAround Z) {Y : Set (SemiInvariant (lineSum χ))}
  (hYZ : (projection χ).IsPreimage Z Y) {r : ℕ} (τ : ZeroClass F ℓ Z r)
  {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {I : Finset ι}
  (x : Classes ((inverseImage hj ℤ_[ℓ]).obj P)) (d : SmoothGerbe χ) (d' : SmoothGerbe χ')
  {w : Classes ((inverseImage hJ ℤ_[ℓ]).obj (zeros @hπ P I))}
  (hw : Classes.comap (zerosHom @hπ' @hπ @hj @hJ (𝟙 ((inverseImage hj ℤ_[ℓ]).obj P)) I) w =
    thom c @hπ' I _ d' x) {X : Set (SemiInvariant S.gerbe)}
  (hX : (gerbe.projection S).IsPreimage Z X)
  (hτ : ∀ i {b b' a a' : ℤ} (hb : b + r = b') (ha : a + r = a'),
    c.Commutes (twist (χ i)) (τ.pull @d.proj hX _ _ hb) (τ.pull @d.proj hX _ _ ha))

include hw hτ in
/-- **The Thom isomorphism commutes with direct images.** -/
theorem thom_openImage : thom c @hπ I P d (Classes.openImage @hj hZ τ P x) =
    Classes.openImage @hJ (isOpenAround_map hZ hYZ) (τ.pull @hπ hYZ) (zeros @hπ P I) w := by
  have hγ : (gerbe.map j).IsSmooth := fun hx ↦
    (isPuncture_splitting_one S).isSmooth (hj (isSmooth_projection S' hx))
  have hΓ : (map (gerbe.map j) (twist_pullback_gerbeMap (h := h))).IsSmooth := isSmooth_map _ _ hγ
  have hG : (gerbe.map j).IsOpenAround X :=
    hZ.of_preimage (j := gerbe.map j) (φ := gerbe.projection S)
      (fun A _ _ ↦ (hZ.bijective_onGroup A).prodMap Function.bijective_id) hZ.injective_onPoints
        (fun _ _ _ _ ↦ .rfl) hX
  let dG := smoothGerbe fun i ↦ twist (χ i)
  let dG' := smoothGerbe fun i ↦ twist (χ' i)
  let Q := (inverseImage d.proj ℤ_[ℓ]).obj P
  let xG : Classes ((inverseImage hγ ℤ_[ℓ]).obj Q) :=
    Classes.comap (squareMap @hγ @d.proj @d'.proj @hj rfl (𝟙 Q)) (Classes.pull @d'.proj _ x)
  have := isIso_zerosHom @d'.proj' @d.proj' @hγ @hΓ (𝟙 ((inverseImage hγ ℤ_[ℓ]).obj Q)) I
  obtain ⟨v, hv⟩ := (Classes.bijective_comap (zerosHom @d'.proj' @d.proj' @hγ @hΓ
    (𝟙 ((inverseImage hγ ℤ_[ℓ]).obj Q)) I)).2 (thom c @d'.proj' I _ dG' xG)
  have hX' := (projection fun i ↦ twist (χ i)).isPreimage_image X
  -- the trivial gerbe
  have e₁ := thom_openImage_of_injective c @hγ @hΓ @d.proj' @d'.proj' hG hX' (τ.pull @d.proj hX) xG
    dG dG' hv (fun i _ ↦ injective_mul_twist c (χ i) @d.proj P) hτ
  have hXZ : (splitting (1 : Character S)).IsPreimage X Z := fun A _ _ x I ↦ (hX A x I).symm
  have hZZ : ((gerbe.projection S).comp (splitting (1 : Character S))).IsPreimage Z Z :=
    fun _ _ _ _ _ ↦ .rfl
  let P' := (inverseImage d.self ℤ_[ℓ]).obj P
  let f : P' ⟶ (inverseImage d.split ℤ_[ℓ]).obj Q :=
    (Classes.compIso F ℓ @d.split @d.proj @d.self rfl).inv.app P
  -- the direct images on the base
  have e₂ := Classes.comap_pull_openImage @hj hZ @hγ hG @d.split @d'.split
    (gerbeMap_comp_splitting j) hXZ f (τ.pull @d.proj hX) xG
  have e₃ := Classes.comap_pull_openImage @hj hZ @hj hZ @d.self @d'.self (self_comp j).symm hZZ
    (𝟙 P') τ x
  have hx : Classes.comap
      (squareMap @hj @d.split @d'.split @hγ (gerbeMap_comp_splitting j) f)
        (Classes.pull @d'.split _ xG) =
    Classes.comap (squareMap @hj @d.self @d'.self @hj (self_comp j).symm (𝟙 P'))
      (Classes.pull @d'.self _ x) := by
    have h₁ := inverseSquareHom_comp @hj @hγ @hj @d.split @d'.split @d.proj @d'.proj
      (gerbeMap_comp_splitting j) rfl @d.self rfl @d'.self rfl (self_comp j).symm f (𝟙 Q)
    have h₂ : f ≫ (inverseImage d.split ℤ_[ℓ]).map (𝟙 Q) ≫
        (Classes.compIso F ℓ @d.split @d.proj @d.self rfl).hom.app P = 𝟙 P' := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact Iso.inv_hom_id_app _ _
    rw [h₂] at h₁
    rw [Classes.pull_comap, Classes.comap_comap, Classes.pull_pull @d'.split @d'.proj @d'.self rfl,
      Classes.comap_comap, Category.assoc, h₁]
  have := isIso_zerosHom @hπ' @hπ @hj @hJ (𝟙 ((inverseImage hj ℤ_[ℓ]).obj P')) I
  obtain ⟨u, hu⟩ := (Classes.bijective_comap (zerosHom @hπ' @hπ @hj @hJ
    (𝟙 ((inverseImage hj ℤ_[ℓ]).obj P')) I)).2 (thom c @hπ' I _ d' (Classes.comap
      (squareMap @hj @d.split @d'.split @hγ (gerbeMap_comp_splitting j) f)
        (Classes.pull @d'.split _ xG)))
  have e₄ := pullZeros_openImage c @hπ @hπ' @d.proj' @d'.proj' @hj @hJ @hγ @hΓ @d.split @d.split'
    @d'.split @d'.split' (gerbeMap_comp_splitting j) f hG hZ hXZ hX' hYZ (τ.pull @d.proj hX) d' dG'
      xG hv hu
  have e₅ := pullZeros_openImage c @hπ @hπ' @hπ @hπ' @hj @hJ @hj @hJ @d.self @d.self'
    @d'.self @d'.self' (self_comp j).symm (𝟙 P') hZ hZ hZZ hYZ hYZ τ d' d' x hw (hx ▸ hu)
  have e₆ := pullZeros_thom_naturality c @hπ (I := I) d @d.proj' @d.split @d.split' f dG
    (Classes.openImage @hγ hG (τ.pull @d.proj hX) Q xG)
  have e₇ := pullZeros_thom_naturality c @hπ (I := I) d @hπ @d.self @d.self' (𝟙 P') d
    (Classes.openImage @hj hZ τ P x)
  have e₈ := τ.pull_pull @d.proj hX @d.split hXZ @d.self rfl hZZ
  rw [e₁, e₂, e₄, e₈] at e₆
  rw [e₃, ← hx] at e₇
  exact (bijective_pullZeros_comp_splitting @hπ d).1 (e₇.trans (e₆.symm.trans e₅.symm))

end Gerbe

end lineSum

end WebsterWilliamson.QuotientStack
