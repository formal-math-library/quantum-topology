/-
Natural transformations between functors of two variables, each in a Deligne–Kelly product,
are detected and defined on the pairs of objects `m ⊠ n`, `m' ⊠ n'`.
-/
import Canon.Lemmas.PrTensor.DeligneKellyGenerators

/-!
# Deligne–Kelly products: functors of two variables

Let `T : M ⥤ N ⥤ P` and `T' : M' ⥤ N' ⥤ P'` exhibit Deligne–Kelly products and let
`F₁`, `F₂ : P ⥤ P' ⥤ L` be functors of two variables that are cocontinuous and linear in
each variable.

* `PrTensor.IsDeligneKellyProduct.natTrans_ext₂`: two natural transformations `F₁ ⟶ F₂`
  are equal when their components at the pairs of objects `m ⊠ n`, `m' ⊠ n'` are.
* `PrTensor.IsDeligneKellyProduct.exists_natTrans_app₂`: morphisms between the values of
  `F₁` and `F₂` at these pairs, natural in `(m, n)` and in `(m', n')`, are the components of
  a natural transformation.
* `PrTensor.IsDeligneKellyProduct.exists_iso_app₂`: the same for isomorphisms.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits

universe u

variable {k : Type u} [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
variable {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [IsLocallyPresentable.{u} L]

namespace IsDeligneKellyProduct

/-- Two natural transformations between functors of two variables, each in a Deligne–Kelly
product, that are cocontinuous and linear in each variable are equal as soon as their
components at the pairs of objects `m ⊠ n`, `m' ⊠ n'` are. -/
theorem natTrans_ext₂ {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T) {T' : M' ⥤ N' ⥤ P'}
    (hT' : IsDeligneKellyProduct k T') {F₁ F₂ : P ⥤ P' ⥤ L}
    (h₁ : IsCocontinuousBilinear k F₁) (h₂ : IsCocontinuousBilinear k F₂) {α β : F₁ ⟶ F₂}
    (h : ∀ (m : M) (n : N) (m' : M') (n' : N'),
      (α.app ((T.obj m).obj n)).app ((T'.obj m').obj n') =
        (β.app ((T.obj m).obj n)).app ((T'.obj m').obj n')) : α = β := by
  have hA : ∀ (m : M) (n : N), α.app ((T.obj m).obj n) = β.app ((T.obj m).obj n) := fun m n =>
    hT'.natTrans_ext (h₁.1 _) (h₂.1 _) (h m n)
  ext x y
  have hB : ((flipFunctor P P' L).map α).app y = ((flipFunctor P P' L).map β).app y :=
    hT.natTrans_ext (h₁.2 y) (h₂.2 y) fun m n => congrArg (fun σ => NatTrans.app σ y) (hA m n)
  exact congrArg (fun σ => NatTrans.app σ x) hB

/-- Morphisms between the values of two functors of two variables, each in a Deligne–Kelly
product, that are cocontinuous and linear in each variable, at the pairs of objects `m ⊠ n`,
`m' ⊠ n'`, natural in `(m, n)` and in `(m', n')`, are the components of a natural
transformation. -/
theorem exists_natTrans_app₂ {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T)
    {T' : M' ⥤ N' ⥤ P'} (hT' : IsDeligneKellyProduct k T') {F₁ F₂ : P ⥤ P' ⥤ L}
    (h₁ : IsCocontinuousBilinear k F₁) (h₂ : IsCocontinuousBilinear k F₂)
    (θ : ∀ (m : M) (n : N) (m' : M') (n' : N'),
      (F₁.obj ((T.obj m).obj n)).obj ((T'.obj m').obj n') ⟶
        (F₂.obj ((T.obj m).obj n)).obj ((T'.obj m').obj n'))
    (hθ₁ : ∀ {m₁ m₂ : M} {n₁ n₂ : N} (f : m₁ ⟶ m₂) (g : n₁ ⟶ n₂) (m' : M') (n' : N'),
      (F₁.map ((T.map f).app n₁ ≫ (T.obj m₂).map g)).app ((T'.obj m').obj n') ≫
          θ m₂ n₂ m' n' =
        θ m₁ n₁ m' n' ≫
          (F₂.map ((T.map f).app n₁ ≫ (T.obj m₂).map g)).app ((T'.obj m').obj n'))
    (hθ₂ : ∀ (m : M) (n : N) {m₁' m₂' : M'} {n₁' n₂' : N'} (f' : m₁' ⟶ m₂') (g' : n₁' ⟶ n₂'),
      (F₁.obj ((T.obj m).obj n)).map ((T'.map f').app n₁' ≫ (T'.obj m₂').map g') ≫
          θ m n m₂' n₂' =
        θ m n m₁' n₁' ≫
          (F₂.obj ((T.obj m).obj n)).map ((T'.map f').app n₁' ≫ (T'.obj m₂').map g')) :
    ∃ α : F₁ ⟶ F₂, ∀ (m : M) (n : N) (m' : M') (n' : N'),
      (α.app ((T.obj m).obj n)).app ((T'.obj m').obj n') = θ m n m' n' := by
  have h1 : ∀ (m : M) (n : N), ∃ a : F₁.obj ((T.obj m).obj n) ⟶ F₂.obj ((T.obj m).obj n),
      ∀ (m' : M') (n' : N'), a.app ((T'.obj m').obj n') = θ m n m' n' := fun m n =>
    hT'.exists_natTrans_app (h₁.1 _) (h₂.1 _) (θ m n) (hθ₂ m n)
  choose a ha using h1
  have h1b : ∀ {m₁ m₂ : M} {n₁ n₂ : N} (f : m₁ ⟶ m₂) (g : n₁ ⟶ n₂),
      F₁.map ((T.map f).app n₁ ≫ (T.obj m₂).map g) ≫ a m₂ n₂ =
        a m₁ n₁ ≫ F₂.map ((T.map f).app n₁ ≫ (T.obj m₂).map g) := fun f g =>
    hT'.natTrans_ext (h₁.1 _) (h₂.1 _) fun m' n' => by
      rw [NatTrans.comp_app, NatTrans.comp_app, ha, ha]
      exact hθ₁ f g m' n'
  have h2 : ∀ y : P', ∃ b : F₁.flip.obj y ⟶ F₂.flip.obj y,
      ∀ (m : M) (n : N), b.app ((T.obj m).obj n) = (a m n).app y := fun y =>
    hT.exists_natTrans_app (h₁.2 y) (h₂.2 y) (fun m n => (a m n).app y)
      fun f g => congrArg (fun σ => NatTrans.app σ y) (h1b f g)
  choose b hb using h2
  have h2b : ∀ {y y' : P'} (g : y ⟶ y'),
      F₁.flip.map g ≫ b y' = b y ≫ F₂.flip.map g := fun {y y'} g =>
    hT.natTrans_ext (h₁.2 y) (h₂.2 y') fun m n => by
      rw [NatTrans.comp_app, NatTrans.comp_app, hb, hb]
      exact (a m n).naturality g
  refine ⟨{ app := fun x =>
              { app := fun y => (b y).app x
                naturality := fun y y' g => congrArg (fun σ => NatTrans.app σ x) (h2b g) }
            naturality := fun x x' f => by
              ext y
              exact (b y).naturality f }, fun m n m' n' => ?_⟩
  exact (hb ((T'.obj m').obj n') m n).trans (ha m n m' n')

/-- Isomorphisms between the values of two functors of two variables, each in a
Deligne–Kelly product, that are cocontinuous and linear in each variable, at the pairs of
objects `m ⊠ n`, `m' ⊠ n'`, natural in `(m, n)` and in `(m', n')`, are the components of a
natural isomorphism. -/
theorem exists_iso_app₂ {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T)
    {T' : M' ⥤ N' ⥤ P'} (hT' : IsDeligneKellyProduct k T') {F₁ F₂ : P ⥤ P' ⥤ L}
    (h₁ : IsCocontinuousBilinear k F₁) (h₂ : IsCocontinuousBilinear k F₂)
    (θ : ∀ (m : M) (n : N) (m' : M') (n' : N'),
      (F₁.obj ((T.obj m).obj n)).obj ((T'.obj m').obj n') ≅
        (F₂.obj ((T.obj m).obj n)).obj ((T'.obj m').obj n'))
    (hθ₁ : ∀ {m₁ m₂ : M} {n₁ n₂ : N} (f : m₁ ⟶ m₂) (g : n₁ ⟶ n₂) (m' : M') (n' : N'),
      (F₁.map ((T.map f).app n₁ ≫ (T.obj m₂).map g)).app ((T'.obj m').obj n') ≫
          (θ m₂ n₂ m' n').hom =
        (θ m₁ n₁ m' n').hom ≫
          (F₂.map ((T.map f).app n₁ ≫ (T.obj m₂).map g)).app ((T'.obj m').obj n'))
    (hθ₂ : ∀ (m : M) (n : N) {m₁' m₂' : M'} {n₁' n₂' : N'} (f' : m₁' ⟶ m₂') (g' : n₁' ⟶ n₂'),
      (F₁.obj ((T.obj m).obj n)).map ((T'.map f').app n₁' ≫ (T'.obj m₂').map g') ≫
          (θ m n m₂' n₂').hom =
        (θ m n m₁' n₁').hom ≫
          (F₂.obj ((T.obj m).obj n)).map ((T'.map f').app n₁' ≫ (T'.obj m₂').map g')) :
    ∃ φ : F₁ ≅ F₂, ∀ (m : M) (n : N) (m' : M') (n' : N'),
      (φ.hom.app ((T.obj m).obj n)).app ((T'.obj m').obj n') = (θ m n m' n').hom := by
  obtain ⟨α, hα⟩ := hT.exists_natTrans_app₂ hT' h₁ h₂ (fun m n m' n' => (θ m n m' n').hom)
    hθ₁ hθ₂
  obtain ⟨β, hβ⟩ := hT.exists_natTrans_app₂ hT' h₂ h₁ (fun m n m' n' => (θ m n m' n').inv)
    (fun f g m' n' => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₁])
    (fun m n _ _ _ _ f' g' => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₂])
  refine ⟨⟨α, β, ?_, ?_⟩, hα⟩
  · refine hT.natTrans_ext₂ hT' h₁ h₁ fun m n m' n' => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hα, hβ, Iso.hom_inv_id]
    rfl
  · refine hT.natTrans_ext₂ hT' h₂ h₂ fun m n m' n' => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hα, hβ, Iso.inv_hom_id]
    rfl

end IsDeligneKellyProduct

end PrTensor
