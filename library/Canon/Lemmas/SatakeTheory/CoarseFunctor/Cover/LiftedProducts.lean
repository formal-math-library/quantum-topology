import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.LiftedHom
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.PushProductPowers

/-!
# Lifts for products of pushforwards with tensor powers

Let `D` have the convolution product of the objects over a commutative monoid object.  The products
of a pushforward with tensor powers of another one are pushforwards.  So if internal homomorphisms
lift for the maps from pushforwards, they also lift for the maps from such products.  They are
natural along permutations of the factors if they are natural along the maps of the bases that
permute the projections.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.HomLift.ofIso`: lifts for isomorphic objects.
* `SatakeTheory.CoarseFunctor.HomLift.products`: lifts for products with tensor powers.
* `SatakeTheory.CoarseFunctor.HomLift.naturalAlong_products`: permutations of the factors.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidRep

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Tensor powers of isomorphic objects. -/
def tensorPowCongr {D : Type*} [Category* D] [MonoidalCategory D] {A A' : D} (e : A ≅ A') (n : ℕ) :
    tensorPow A n ≅ tensorPow A' n where
  hom := tensorPowMap e.hom n
  inv := tensorPowMap e.inv n
  hom_inv_id := by rw [← tensorPowMap_comp, e.hom_inv_id, tensorPowMap_id]
  inv_hom_id := by rw [← tensorPowMap_comp, e.inv_hom_id, tensorPowMap_id]

namespace HomLift

section Iso

variable {C : Type*} [Category* C] {D : Type*} [Category* D] [MonoidalCategory D] {J : Type*}
  {P : J → D} {N : C ⥤ D} {K K' : D} (H : HomLift P N K)

/-- Internal homomorphisms from isomorphic objects. -/
def ofIso (e : K ≅ K') : HomLift P N K' where
  left := H.left
  right := H.right
  adj := H.adj
  homEquiv j X := (H.homEquiv j X).trans (whiskerRightIso e (P j)).homFromEquiv
  homEquiv_comp j X Y f g := by
    change e.inv ▷ P j ≫ H.homEquiv j Y _ = (e.inv ▷ P j ≫ H.homEquiv j X g) ≫ N.map f
    rw [H.homEquiv_comp, Category.assoc]

variable {H} in
theorem NaturalAlong.ofIso (e : K ≅ K') {j : J} {w : P j ⟶ P j} (h : H.NaturalAlong j w) :
    (H.ofIso e).NaturalAlong j w := fun X g =>
  (congrArg (e.inv ▷ P j ≫ ·) (h X g)).trans (whisker_exchange_assoc _ _ _).symm

theorem liftsPerm_ofIso [SymmetricCategory D] {n : ℕ} (e : K ≅ tensorPow K' n)
    (h : ∀ (σ : Equiv.Perm (Fin n)) (X : C), ∃ β : H.right.obj X ⟶ H.right.obj X,
      ∀ j (g : P j ⟶ N.obj (H.right.obj X)), H.homEquiv j X (g ≫ N.map β) =
        (e.hom ≫ (permPow K' n σ).hom ≫ e.inv) ▷ P j ≫ H.homEquiv j X g) :
    (H.ofIso e).LiftsPerm := fun σ X => by
  obtain ⟨β, hβ⟩ := h σ X
  refine ⟨β, fun j g => (congrArg (e.inv ▷ P j ≫ ·) (hβ j g)).trans ?_⟩
  rw [← comp_whiskerRight_assoc, e.inv_hom_id_assoc, comp_whiskerRight_assoc]
  rfl

end Iso

attribute [local instance] Hom.monoid Hom.commMonoid

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {U T : S}
  [CartesianMonoidalCategory S] [BraidedCategory S] [MonObj U] [IsCommMonObj U] {D : Type*}
  [Category* D] {E : D ⥤ 𝒜 U} [E.IsEquivalence] [HasConvolution F U] {κ : Type*} {B : κ → S}
  {b : ∀ j, B j ⟶ U} (hB : ∀ j (a : 𝒜 (B j)), HasPush F (b j) a E) {C : Type*} [Category* C]
  {N : C ⥤ D} {K : D} {J : Type*} {B' : J → S} {b' : ∀ l, B' l ⟶ U} {a : ∀ l, 𝒜 (B' l)}
  (ha : ∀ l, HasPush F (b' l) (a l) E) {W : J → D} (eW : ∀ l, W l ≅ (ha l).push) {d : T ⟶ U}
  {c : J → 𝒜 T} (hc : ∀ l, HasPush F d (c l) E) {A : J → D} (eA : ∀ l, A l ≅ (hc l).push)
  {n : J → ℕ} {j : J → κ} {q : ∀ l, B (j l) ⟶ B' l} {p : ∀ l, Fin (n l) → (B (j l) ⟶ T)}
  (hp : ∀ l {Z : S} (f : Z ⟶ B' l) (g : Fin (n l) → (Z ⟶ T)),
    ∃! s : Z ⟶ B (j l), s ≫ q l = f ∧ ∀ i, s ≫ p l i = g i)
  (hd : ∀ l, (q l ≫ b' l) * ∏ i, p l i ≫ d = b (j l))

/-- The products with tensor powers as pushforwards. -/
def productIso (l : J) :
    letI := convolution F E
    W l ⊗ tensorPow (A l) (n l) ≅ (hB (j l) (prodPow F d (c l) (a l) (q l) (p l))).push :=
  letI := convolution F E
  (eW l ⊗ᵢ tensorPowCongr (eA l) (n l)) ≪≫
    ((hc l).prodPowIso (hp l) (hd l) (ha l) (hB _ _)).symm

/-- **Lifts for products with tensor powers**, from lifts for pushforwards. -/
def products :
    letI := convolution F E
    HomLift (fun i : Σ j, 𝒜 (B j) => (hB i.1 i.2).push) N K →
      HomLift (fun l => W l ⊗ tensorPow (A l) (n l)) N K :=
  letI := convolution F E
  fun H => H.extend (φ := fun l => ⟨j l, _⟩)
    (fun l => Retract.ofIso (productIso hB ha eW hc eA hp hd l)) fun l X g => by
      simp [Retract.ofIso]

/-- **The lifts are natural along permutations of the factors** if they are natural along the maps
of the bases that permute the projections. -/
theorem naturalAlong_products (l : J) (σ : Equiv.Perm (Fin (n l))) :
    letI := convolution F E
    letI := symmetricConvolution F E
    ∀ H : HomLift (fun i : Σ j, 𝒜 (B j) => (hB i.1 i.2).push) N K,
      (∀ (a : 𝒜 (B (j l))) (s : B (j l) ⟶ B (j l)) (w : s ≫ b (j l) = b (j l))
        (f : a ⟶ (F.map s).obj a), s ≫ q l = q l → (∀ i, s ≫ p l i = p l (σ.symm i)) →
          H.NaturalAlong ⟨j l, a⟩ ((hB (j l) a).pushMap (hB (j l) a) s w f)) →
        (products hB ha eW hc eA hp hd H).NaturalAlong l (W l ◁ (permPow (A l) (n l) σ).hom) := by
  let := convolution F E
  let := symmetricConvolution F E
  intro H hH
  obtain ⟨s, hs, hs', w, f, hf⟩ :=
    (hc l).exists_pushMap_comp_prodPowIso (hp l) (hd l) (ha l) (hB _ _) σ
  let i := (hc l).prodPowIso (hp l) (hd l) (ha l) (hB _ _)
  have h₁ : (permPow (A l) (n l) σ).hom ≫ (tensorPowCongr (eA l) (n l)).hom =
      (tensorPowCongr (eA l) (n l)).hom ≫ (permPow (hc l).push (n l) σ).hom :=
    permPow_naturality (eA l).hom (n l) σ
  have h₂ : (eW l ⊗ᵢ tensorPowCongr (eA l) (n l)).inv ≫ W l ◁ (permPow (A l) (n l) σ).hom ≫
      (eW l ⊗ᵢ tensorPowCongr (eA l) (n l)).hom =
        (ha l).push ◁ (permPow (hc l).push (n l) σ).hom := by
    rw [Iso.inv_comp_eq, tensorIso_hom, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, h₁, Category.id_comp, Category.comp_id]
  refine NaturalAlong.extend _ (Eq.mp (congrArg _ ?_) (hH _ s w f hs hs'))
  refine ((Iso.eq_comp_inv i).2 hf).trans
    ((congrArg (fun x => (i.hom ≫ x) ≫ i.inv) h₂.symm).trans ?_)
  simp [Retract.ofIso, productIso, i]

end HomLift

end SatakeTheory.CoarseFunctor

end
