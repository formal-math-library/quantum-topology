import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.PulledPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerPush


/-!
# Tensor powers of pushforwards of pullbacks

Let `D` have the convolution product of the objects over a commutative monoid object.  If an object
over `T` is a pullback, then the tensor powers of its pushforward are the pushforwards of pullbacks
to the powers of `T`, and so are the permutations of the factors.

## Main results

* `CategoryTheory.HasPush.exists_pulledPower`
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidRep CategoryTheory.GradedSystem

noncomputable section

namespace CategoryTheory.HasPush

theorem comp_map_conj {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {Φ : 𝒳 ⥤ 𝒳} {Q Z : 𝒴 ⥤ 𝒳}
    {R : 𝒴 ⥤ 𝒴} (α : Q ⋙ Φ ⟶ Z) (β : R ⋙ Q ⟶ Z) {c : 𝒳} {C C' : 𝒴} (f : c ⟶ Φ.obj c)
    (κ : c ⟶ Q.obj C) (g : C ⟶ R.obj C) (u : C ≅ C')
    (h : f ≫ Φ.map κ ≫ α.app C = κ ≫ Q.map g ≫ β.app C) :
    f ≫ Φ.map (κ ≫ Q.map u.hom) ≫ α.app C' =
      (κ ≫ Q.map u.hom) ≫ Q.map (u.inv ≫ g ≫ R.map u.hom) ≫ β.app C' := by
  have h₁ := α.naturality u.hom
  have h₂ := β.naturality u.hom
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂
  simp only [Functor.map_comp, Category.assoc]
  rw [h₁, reassoc_of% h, ← h₂, ← Functor.map_comp_assoc Q u.hom, u.hom_inv_id, Functor.map_id,
    Category.id_comp]

open SatakeTheory.CoarseFunctor TensorPullback

attribute [local instance] Hom.monoid Hom.commMonoid

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {J : Type*} [Category* J] {G : J ⥤ S} {T A U : J} {d : T ⟶ U} {c : 𝒜 (G.obj T)}
  [CartesianMonoidalCategory J] [BraidedCategory J] [MonObj U] [IsCommMonObj U] {D : Type*}
  [Category* D] {E : D ⥤ 𝒜 (G.obj U)} [E.IsEquivalence] [HasConvolution (F.along G) U]
  (h : HasPush (F.along G) d c E) {n : ℕ} {p : Fin n → (A ⟶ T)}
  (hp : ∀ {B : J} (q : Fin n → (B ⟶ T)), ∃! f : B ⟶ A, ∀ j, f ≫ p j = q j)
  {b : A ⟶ U} (hb : ∏ j, p j ≫ d = b) {Y Y₁ : S} {q : G.obj A ⟶ Y} {q₁ : G.obj T ⟶ Y₁}
  {π : Fin n → (Y ⟶ Y₁)} (hπ : ∀ j, q ≫ π j = G.map (p j) ≫ q₁) {a : 𝒜 Y₁}
  (k : c ⟶ (F.map q₁).obj a) [IsIso k] {C : 𝒜 Y}
  (u : (tensorTuple fun j => (F.map (π j)).obj a) ≅ C)

include h hp hb hπ k u in
/-- **Tensor powers of the pushforward of a pullback** are pushforwards of a pullback, and so are
the permutations of their factors. -/
theorem exists_pulledPower : ∃ (c' : 𝒜 (G.obj A)) (κ : c' ⟶ (F.map q).obj C), IsIso κ ∧
    Nonempty (c' ≅ tensorTuple fun j => ((F.along G).map (p j)).obj c) ∧
    letI := convolution (F.along G) E
    letI := symmetricConvolution (F.along G) E
    ∀ h' : HasPush (F.along G) b c' E, ∃ e : h'.push ≅ tensorPow h.push n,
      ∀ (σ : Equiv.Perm (Fin n)) {s : A ⟶ A} (_ : ∀ j, s ≫ p j = p (σ.symm j)) {r : Y ⟶ Y}
        (_ : ∀ j, r ≫ π j = π (σ.symm j)) {x : G.obj A ⟶ Y} (hx : G.map s ≫ q = x)
        (hx' : q ≫ r = x), ∃ (w : s ≫ b = b) (f : c' ⟶ ((F.along G).map s).obj c')
          (g : C ⟶ (F.map r).obj C),
          h'.pushMap h' s w f = e.hom ≫ (permPow h.push n σ).hom ≫ e.inv ∧
            f ≫ (F.map (G.map s)).map κ ≫ (F.comp hx).hom.app C =
              κ ≫ (F.map q).map g ≫ (F.comp hx').hom.app C := by
  obtain rfl := (degree_powIndex_eq_prod (F := F.along G) (d := d) (c := c) n p).trans hb
  let := convolution (F.along G) E
  let := symmetricConvolution (F.along G) E
  refine ⟨_, pulledPower d hπ k ≫ (F.map q).map u.hom, inferInstance,
    ⟨powTuple (F.along G) d c n p⟩, fun _ => ⟨h.powIso hp, fun σ s hs r hr x hx hx' => ?_⟩⟩
  obtain ⟨w, f, g, hf, hg⟩ := h.exists_pushMap_pulled hπ k hp hs hr hx hx'
  refine ⟨w, f, u.inv ≫ g ≫ (F.map r).map u.hom, ?_, ?_⟩
  · exact (Iso.eq_comp_inv _).2 hf |>.trans (Category.assoc _ _ _)
  · exact comp_map_conj (F.comp hx).hom (F.comp hx').hom f _ g u hg

end CategoryTheory.HasPush

end
