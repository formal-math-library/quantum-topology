/-
The two functors between the two bracketings of a triple relative Deligne tensor product
that are induced by the re-bracketing functors are inverse to each other.
-/
import Canon.Lemmas.PrTensor.BalancedComparison
import Canon.Lemmas.TensorCat.Dual.Bracketing
import Canon.Lemmas.TensorCat.RightExactLinear

/-!
# The re-bracketing functors induce inverse functors

Let `bP : M × N → P`, `bX : P × K → X`, `bQ : N × K → Q` and `bY : M × Q → Y` be relative
Deligne tensor products, so that `X` is `(M ⊠ N) ⊠ K` and `Y` is `M ⊠ (N ⊠ K)`, and let
`R : P × K → Y` and `R' : M × Q → X` be re-bracketing functors
(`TensorCat.IsRightBracketing`, `TensorCat.IsLeftBracketing`), with isomorphisms
`ψ : R (bP (m, n), x) ≅ bY (m, bQ (n, x))` and `ψ' : R' (m, bQ (n, x)) ≅ bX (bP (m, n), x)`.
Let `a : X ⥤ Y` be a right exact linear functor with a comparison
`e : a (bX (p, x)) ≅ R (p, x)` and `a' : Y ⥤ X` one with a comparison
`e' : a' (bY (m, q)) ≅ R' (m, q)`. Then `a` and `a'` are inverse to each other up to
isomorphism (`TensorCat.IsRightBracketing.nonempty_iso_comp`).

Both isomorphisms are obtained by extending twice along a universal functor. For
`a ⋙ a' ≅ 𝟭 X`: for each `x` the isomorphisms
`a' (R (bP (m, n), x)) ≅ a' (bY (m, bQ (n, x))) ≅ R' (m, bQ (n, x)) ≅ bX (bP (m, n), x)`
extend along `bP` to `κ x : a' (R (p, x)) ≅ bX (p, x)`; the family `κ` is natural in `x` and
compatible with the balancings of `R` and of `bX`, since this holds at the objects
`bP (m, n)`; and `a' (a (bX (p, x))) ≅ a' (R (p, x)) ≅ bX (p, x)` extends along `bX`. The
isomorphism `a' ⋙ a ≅ 𝟭 Y` is obtained in the same way, extending along `bQ` and then along
`bY`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensorLemmas (IsBalancedComparison)

universe u

variable {k : Type u} [Field k]
variable {B C : Type (u + 1)} [Category.{u} B] [MonoidalCategory B] [Category.{u} C]
  [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalRightAction C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q]
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]

/-- Transformations of right exact linear functors that agree at the values of a universal
balanced functor are equal. -/
private theorem IsRelativeDeligneProduct.natTrans_ext {b : BalancedFunctor k B M N P}
    (h : IsRelativeDeligneProduct k b)
    (hX : ∃ a : Abelian X, a.toPreadditive = ‹Preadditive X›) {G G' : P ⥤ X}
    (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G') {θ θ' : G ⟶ G'}
    (hθ : ∀ (m : M) (n : N),
      θ.app ((b.functor.obj m).obj n) = θ'.app ((b.functor.obj m).obj n)) : θ = θ' := by
  obtain ⟨_, rfl⟩ := hX
  have := h.isEquivalence X
  let t : (⟨G, hG⟩ : (rightExactLinear k P X).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ
  let t' : (⟨G, hG⟩ : (rightExactLinear k P X).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ'
  have e : (b.postcompFunctor X).map t = (b.postcompFunctor X).map t' := by
    apply BalancedFunctor.Hom.ext
    ext m n
    exact hθ m n
  exact congrArg (fun t => t.hom) ((b.postcompFunctor X).map_injective e)

/-- A natural balanced family of morphisms at the values of a universal balanced functor
extends to a transformation of right exact linear functors. -/
private theorem IsRelativeDeligneProduct.exists_natTrans_of_naturality
    {b : BalancedFunctor k B M N P} (h : IsRelativeDeligneProduct k b)
    (hX : ∃ a : Abelian X, a.toPreadditive = ‹Preadditive X›) {G G' : P ⥤ X}
    (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (f : ∀ (m : M) (n : N),
      G.obj ((b.functor.obj m).obj n) ⟶ G'.obj ((b.functor.obj m).obj n))
    (h1 : ∀ (m m' : M) (g : m ⟶ m') (n : N), G.map ((b.functor.map g).app n) ≫ f m' n =
      f m n ≫ G'.map ((b.functor.map g).app n))
    (h2 : ∀ (m : M) (n n' : N) (g : n ⟶ n'), G.map ((b.functor.obj m).map g) ≫ f m n' =
      f m n ≫ G'.map ((b.functor.obj m).map g))
    (h3 : ∀ (m : M) (β : B) (n : N), G.map (b.balancing m β n).hom ≫ f m (β ⊙ₗ n) =
      f (m ⊙ᵣ β) n ≫ G'.map (b.balancing m β n).hom) :
    ∃ θ : G ⟶ G', ∀ (m : M) (n : N), θ.app ((b.functor.obj m).obj n) = f m n := by
  obtain ⟨_, rfl⟩ := hX
  have := h.isEquivalence X
  let Y₁ : (rightExactLinear k P X).FullSubcategory := ⟨G, hG⟩
  let Y₂ : (rightExactLinear k P X).FullSubcategory := ⟨G', hG'⟩
  let τ₀ : b.functor ⋙ (Functor.whiskeringRight N P X).obj G ⟶
      b.functor ⋙ (Functor.whiskeringRight N P X).obj G' :=
    { app := fun m =>
        { app := fun n => f m n
          naturality := fun n n' g => h2 m n n' g }
      naturality := fun m m' g => by
        ext n
        exact h1 m m' g n }
  let τ : (b.postcompFunctor X).obj Y₁ ⟶ (b.postcompFunctor X).obj Y₂ :=
    ⟨τ₀, by
      exact fun m β n => h3 m β n⟩
  obtain ⟨σ, hσ⟩ := (b.postcompFunctor X).map_surjective τ
  refine ⟨σ.hom, fun m n => ?_⟩
  have e := congrArg (fun t => (t.1.app m).app n) hσ
  exact e

/-- A natural balanced family of isomorphisms at the values of a universal balanced functor
extends to an isomorphism of right exact linear functors. -/
private theorem IsRelativeDeligneProduct.exists_iso_of_naturality
    {b : BalancedFunctor k B M N P} (h : IsRelativeDeligneProduct k b)
    (hX : ∃ a : Abelian X, a.toPreadditive = ‹Preadditive X›) {G G' : P ⥤ X}
    (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (f : ∀ (m : M) (n : N),
      G.obj ((b.functor.obj m).obj n) ≅ G'.obj ((b.functor.obj m).obj n))
    (h1 : ∀ (m m' : M) (g : m ⟶ m') (n : N),
      G.map ((b.functor.map g).app n) ≫ (f m' n).hom =
        (f m n).hom ≫ G'.map ((b.functor.map g).app n))
    (h2 : ∀ (m : M) (n n' : N) (g : n ⟶ n'),
      G.map ((b.functor.obj m).map g) ≫ (f m n').hom =
        (f m n).hom ≫ G'.map ((b.functor.obj m).map g))
    (h3 : ∀ (m : M) (β : B) (n : N),
      G.map (b.balancing m β n).hom ≫ (f m (β ⊙ₗ n)).hom =
        (f (m ⊙ᵣ β) n).hom ≫ G'.map (b.balancing m β n).hom) :
    ∃ φ : G ≅ G', ∀ (m : M) (n : N),
      φ.hom.app ((b.functor.obj m).obj n) = (f m n).hom := by
  have inv : ∀ (p q : P) (x : p ⟶ q) (i : G.obj p ≅ G'.obj p) (j : G.obj q ≅ G'.obj q),
      G.map x ≫ j.hom = i.hom ≫ G'.map x → G'.map x ≫ j.inv = i.inv ≫ G.map x := by
    intro p q x i j hx
    rw [Iso.comp_inv_eq, Category.assoc, hx, Iso.inv_hom_id_assoc]
  obtain ⟨α, hα⟩ : ∃ α : G ⟶ G', ∀ (m : M) (n : N),
      α.app ((b.functor.obj m).obj n) = (f m n).hom :=
    h.exists_natTrans_of_naturality hX hG hG' (fun m n => (f m n).hom) h1 h2 h3
  obtain ⟨α', hα'⟩ : ∃ α' : G' ⟶ G, ∀ (m : M) (n : N),
      α'.app ((b.functor.obj m).obj n) = (f m n).inv :=
    h.exists_natTrans_of_naturality hX hG' hG (fun m n => (f m n).inv)
      (fun m m' g n => inv _ _ _ _ _ (h1 m m' g n))
      (fun m n n' g => inv _ _ _ _ _ (h2 m n n' g))
      (fun m β n => inv _ _ _ _ _ (h3 m β n))
  have e1 : α ≫ α' = 𝟙 G := h.natTrans_ext hX hG hG fun m n => by
    simp only [NatTrans.comp_app, hα, hα', NatTrans.id_app, Iso.hom_inv_id]
  have e2 : α' ≫ α = 𝟙 G' := h.natTrans_ext hX hG' hG' fun m n => by
    simp only [NatTrans.comp_app, hα, hα', NatTrans.id_app, Iso.inv_hom_id]
  exact ⟨⟨α, α', e1, e2⟩, hα⟩

variable {bP : BalancedFunctor k B M N P} [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  {bQ : BalancedFunctor k C N K Q} [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  {bY : BalancedFunctor k B M Q Y}
variable {R : BalancedFunctor k C P K Y}
  {ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
    (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}
  {R' : BalancedFunctor k B M Q X}
  {ψ' : ∀ (m : M) (n : N) (x : K), (R'.functor.obj m).obj ((bQ.functor.obj n).obj x) ≅
    (bX.functor.obj ((bP.functor.obj m).obj n)).obj x}
  {a : X ⥤ Y} {e : ∀ (p : P) (x : K), a.obj ((bX.functor.obj p).obj x) ≅ (R.functor.obj p).obj x}
  {a' : Y ⥤ X}
  {e' : ∀ (m : M) (q : Q), a'.obj ((bY.functor.obj m).obj q) ≅ (R'.functor.obj m).obj q}

/-! ### The composite `a ⋙ a'` -/

/-- For each `x` the isomorphisms
`a' (R (bP (m, n), x)) ≅ a' (bY (m, bQ (n, x))) ≅ R' (m, bQ (n, x)) ≅ bX (bP (m, n), x)`
extend to an isomorphism of functors of `p`, from `a' (R (p, x))` to `bX (p, x)`. -/
theorem IsRightBracketing.exists_iso_flip_comp (hψ : IsRightBracketing bP bQ bY R ψ)
    (hψ' : IsLeftBracketing bP bX bQ R' ψ') (hP : IsRelativeDeligneProduct k bP)
    (hX : ∃ a : Abelian X, a.toPreadditive = ‹Preadditive X›)
    (ha' : IsRightExactLinear k a') (he' : IsBalancedComparison bY R' a' e') (x : K) :
    ∃ κ : R.functor.flip.obj x ⋙ a' ≅ bX.functor.flip.obj x, ∀ (m : M) (n : N),
      κ.hom.app ((bP.functor.obj m).obj n) =
        a'.map (ψ m n x).hom ≫ (e' m ((bQ.functor.obj n).obj x)).hom ≫ (ψ' m n x).hom := by
  refine hP.exists_iso_of_naturality hX ((R.isRightExactBilinear.2 x).comp ha')
    (bX.isRightExactBilinear.2 x)
    (fun m n => a'.mapIso (ψ m n x) ≪≫ e' m ((bQ.functor.obj n).obj x) ≪≫ ψ' m n x) ?_ ?_ ?_
  · intro m m' f n
    have h1 := hψ.1 f n x
    have h2 := he'.1 f ((bQ.functor.obj n).obj x)
    have h3 := hψ'.1 f n x
    simp only [Functor.comp_map, Functor.flip_obj_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← a'.map_comp_assoc, h1, a'.map_comp_assoc, reassoc_of% h2, h3]
  · intro m n n' g
    have h1 := hψ.2.1 m g x
    have h2 := he'.2.1 m ((bQ.functor.map g).app x)
    have h3 := hψ'.2.1 m g x
    simp only [Functor.comp_map, Functor.flip_obj_map, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← a'.map_comp_assoc, h1, a'.map_comp_assoc, reassoc_of% h2, h3]
  · intro m β n
    have key : ∀ (μ : β ⊙ₗ (bQ.functor.obj n).obj x ⟶ (bQ.functor.obj (β ⊙ₗ n)).obj x)
        (δ : (bQ.functor.obj (β ⊙ₗ n)).obj x ⟶ β ⊙ₗ (bQ.functor.obj n).obj x),
        δ ≫ μ = 𝟙 _ →
        (R.functor.map (bP.balancing m β n).hom).app x ≫ (ψ m (β ⊙ₗ n) x).hom ≫
            (bY.functor.obj m).map δ =
          (ψ (m ⊙ᵣ β) n x).hom ≫ (bY.balancing m β ((bQ.functor.obj n).obj x)).hom →
        a'.map ((bY.functor.obj m).map μ) ≫ (e' m ((bQ.functor.obj (β ⊙ₗ n)).obj x)).hom =
          (e' m (β ⊙ₗ (bQ.functor.obj n).obj x)).hom ≫ (R'.functor.obj m).map μ →
        (R'.balancing m β ((bQ.functor.obj n).obj x)).hom ≫ (R'.functor.obj m).map μ ≫
            (ψ' m (β ⊙ₗ n) x).hom =
          (ψ' (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x →
        a'.map ((R.functor.map (bP.balancing m β n).hom).app x) ≫
            a'.map (ψ m (β ⊙ₗ n) x).hom ≫ (e' m ((bQ.functor.obj (β ⊙ₗ n)).obj x)).hom ≫
              (ψ' m (β ⊙ₗ n) x).hom =
          (a'.map (ψ (m ⊙ᵣ β) n x).hom ≫ (e' (m ⊙ᵣ β) ((bQ.functor.obj n).obj x)).hom ≫
            (ψ' (m ⊙ᵣ β) n x).hom) ≫ (bX.functor.map (bP.balancing m β n).hom).app x := by
      intro μ δ hδμ h1 h3 h4
      have h2 := he'.2.2 m β ((bQ.functor.obj n).obj x)
      have h1' : (R.functor.map (bP.balancing m β n).hom).app x ≫ (ψ m (β ⊙ₗ n) x).hom =
          (ψ (m ⊙ᵣ β) n x).hom ≫ (bY.balancing m β ((bQ.functor.obj n).obj x)).hom ≫
            (bY.functor.obj m).map μ := by
        rw [← reassoc_of% h1, ← (bY.functor.obj m).map_comp, hδμ, (bY.functor.obj m).map_id,
          Category.comp_id]
      rw [← a'.map_comp_assoc, h1', a'.map_comp_assoc, a'.map_comp_assoc, reassoc_of% h3,
        reassoc_of% h2, h4, Category.assoc, Category.assoc]
    exact key (μₗ (bQ.functor.flip.obj x) β n) (δₗ (bQ.functor.flip.obj x) β n)
      (Functor.LeftLinear.δₗ_comp_μₗ _ _ _) (hψ.2.2.2.1 m β n x) (he'.2.1 m _)
      (hψ'.2.2.2.1 m β n x)

/-- A family of isomorphisms `κ x : a' (R (p, x)) ≅ bX (p, x)` of functors of `p` with the
prescribed values at the objects `bP (m, n)` is natural in `x`. -/
theorem IsRightBracketing.flip_comp_naturality (hψ : IsRightBracketing bP bQ bY R ψ)
    (hψ' : IsLeftBracketing bP bX bQ R' ψ') (hP : IsRelativeDeligneProduct k bP)
    (hX : ∃ a : Abelian X, a.toPreadditive = ‹Preadditive X›)
    (ha' : IsRightExactLinear k a') (he' : IsBalancedComparison bY R' a' e')
    {κ : ∀ x : K, R.functor.flip.obj x ⋙ a' ≅ bX.functor.flip.obj x}
    (hκ : ∀ (x : K) (m : M) (n : N), (κ x).hom.app ((bP.functor.obj m).obj n) =
      a'.map (ψ m n x).hom ≫ (e' m ((bQ.functor.obj n).obj x)).hom ≫ (ψ' m n x).hom)
    {x x' : K} (h : x ⟶ x') (p : P) :
    a'.map ((R.functor.obj p).map h) ≫ (κ x').hom.app p =
      (κ x).hom.app p ≫ (bX.functor.obj p).map h := by
  have key : Functor.whiskerRight (R.functor.flip.map h) a' ≫ (κ x').hom =
      (κ x).hom ≫ bX.functor.flip.map h := by
    refine hP.natTrans_ext hX ((R.isRightExactBilinear.2 x).comp ha')
      (bX.isRightExactBilinear.2 x') fun m n => ?_
    have h1 := hψ.2.2.1 m n h
    have h2 := he'.2.1 m ((bQ.functor.obj n).map h)
    have h3 := hψ'.2.2.1 m n h
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.flip_map_app, hκ,
      Category.assoc]
    rw [← a'.map_comp_assoc, h1, a'.map_comp_assoc, reassoc_of% h2, h3]
  have h0 := congrArg (fun t => t.app p) key
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.flip_map_app] using h0

/-- A family of isomorphisms `κ x : a' (R (p, x)) ≅ bX (p, x)` of functors of `p` with the
prescribed values at the objects `bP (m, n)` takes the balancing of `R` to that of `bX`. -/
theorem IsRightBracketing.flip_comp_balancing (hψ : IsRightBracketing bP bQ bY R ψ)
    (hψ' : IsLeftBracketing bP bX bQ R' ψ') (hP : IsRelativeDeligneProduct k bP)
    (hX : ∃ a : Abelian X, a.toPreadditive = ‹Preadditive X›)
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (ha' : IsRightExactLinear k a') (he' : IsBalancedComparison bY R' a' e')
    {κ : ∀ x : K, R.functor.flip.obj x ⋙ a' ≅ bX.functor.flip.obj x}
    (hκ : ∀ (x : K) (m : M) (n : N), (κ x).hom.app ((bP.functor.obj m).obj n) =
      a'.map (ψ m n x).hom ≫ (e' m ((bQ.functor.obj n).obj x)).hom ≫ (ψ' m n x).hom)
    (p : P) (γ : C) (x : K) :
    a'.map (R.balancing p γ x).hom ≫ (κ (γ ⊙ₗ x)).hom.app p =
      (κ x).hom.app (p ⊙ᵣ γ) ≫ (bX.balancing p γ x).hom := by
  have hR : ∀ {p p' : P} (f : p ⟶ p'),
      (R.functor.map (f ⊵ᵣ γ)).app x ≫ (R.balancing p' γ x).hom =
        (R.balancing p γ x).hom ≫ (R.functor.map f).app (γ ⊙ₗ x) := by
    intro p p' f
    simpa using R.balancing_naturality f (𝟙 γ) (𝟙 x)
  have hbX : ∀ {p p' : P} (f : p ⟶ p'),
      (bX.functor.map (f ⊵ᵣ γ)).app x ≫ (bX.balancing p' γ x).hom =
        (bX.balancing p γ x).hom ≫ (bX.functor.map f).app (γ ⊙ₗ x) := by
    intro p p' f
    simpa using bX.balancing_naturality f (𝟙 γ) (𝟙 x)
  let γ₁ : (MonoidalRightAction.curriedAction C P).obj γ ⋙ R.functor.flip.obj x ⋙ a' ⟶
      bX.functor.flip.obj (γ ⊙ₗ x) :=
    { app := fun p => a'.map (R.balancing p γ x).hom ≫ (κ (γ ⊙ₗ x)).hom.app p
      naturality := fun p p' f => by
        have h1 : a'.map ((R.functor.map f).app (γ ⊙ₗ x)) ≫ (κ (γ ⊙ₗ x)).hom.app p' =
            (κ (γ ⊙ₗ x)).hom.app p ≫ (bX.functor.map f).app (γ ⊙ₗ x) :=
          (κ (γ ⊙ₗ x)).hom.naturality f
        change a'.map ((R.functor.map (f ⊵ᵣ γ)).app x) ≫ a'.map (R.balancing p' γ x).hom ≫
            (κ (γ ⊙ₗ x)).hom.app p' =
          (a'.map (R.balancing p γ x).hom ≫ (κ (γ ⊙ₗ x)).hom.app p) ≫
            (bX.functor.map f).app (γ ⊙ₗ x)
        rw [Category.assoc, ← h1, ← a'.map_comp_assoc, hR f, a'.map_comp_assoc] }
  let γ₂ : (MonoidalRightAction.curriedAction C P).obj γ ⋙ R.functor.flip.obj x ⋙ a' ⟶
      bX.functor.flip.obj (γ ⊙ₗ x) :=
    { app := fun p => (κ x).hom.app (p ⊙ᵣ γ) ≫ (bX.balancing p γ x).hom
      naturality := fun p p' f => by
        have h1 : a'.map ((R.functor.map (f ⊵ᵣ γ)).app x) ≫ (κ x).hom.app (p' ⊙ᵣ γ) =
            (κ x).hom.app (p ⊙ᵣ γ) ≫ (bX.functor.map (f ⊵ᵣ γ)).app x :=
          (κ x).hom.naturality (f ⊵ᵣ γ)
        change a'.map ((R.functor.map (f ⊵ᵣ γ)).app x) ≫ (κ x).hom.app (p' ⊙ᵣ γ) ≫
            (bX.balancing p' γ x).hom =
          ((κ x).hom.app (p ⊙ᵣ γ) ≫ (bX.balancing p γ x).hom) ≫
            (bX.functor.map f).app (γ ⊙ₗ x)
        rw [Category.assoc, ← hbX f, reassoc_of% h1] }
  have key : γ₁ = γ₂ := by
    refine hP.natTrans_ext hX ((hPr γ).comp ((R.isRightExactBilinear.2 x).comp ha'))
      (bX.isRightExactBilinear.2 (γ ⊙ₗ x)) fun m n => ?_
    have h1 := hψ.2.2.2.2 m n γ x
    have h2 := he'.2.1 m (bQ.balancing n γ x).hom
    have h3 := hψ'.2.2.2.2 m n γ x
    have h4 : a'.map ((R.functor.map (δᵣ (bP.functor.obj m) n γ)).app x) ≫
        (κ x).hom.app ((bP.functor.obj m).obj n ⊙ᵣ γ) =
        (κ x).hom.app ((bP.functor.obj m).obj (n ⊙ᵣ γ)) ≫
          (bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x :=
      (κ x).hom.naturality (δᵣ (bP.functor.obj m) n γ)
    have h5 : a'.map ((R.functor.map (μᵣ (bP.functor.obj m) n γ)).app x) ≫
        a'.map ((R.functor.map (δᵣ (bP.functor.obj m) n γ)).app x) = 𝟙 _ := by
      rw [← a'.map_comp, ← NatTrans.comp_app, ← R.functor.map_comp,
        Functor.RightLinear.μᵣ_comp_δᵣ, R.functor.map_id, NatTrans.id_app, a'.map_id]
    have h : a'.map ((R.functor.map (δᵣ (bP.functor.obj m) n γ)).app x) ≫
          a'.map (R.balancing ((bP.functor.obj m).obj n) γ x).hom ≫
            (κ (γ ⊙ₗ x)).hom.app ((bP.functor.obj m).obj n) =
        a'.map ((R.functor.map (δᵣ (bP.functor.obj m) n γ)).app x) ≫
          (κ x).hom.app ((bP.functor.obj m).obj n ⊙ᵣ γ) ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom := by
      rw [reassoc_of% h4, hκ, hκ]
      simp only [Category.assoc]
      rw [← a'.map_comp_assoc, ← a'.map_comp_assoc, Category.assoc, h1, a'.map_comp_assoc,
        reassoc_of% h2, h3]
    have h6 := congrArg (a'.map ((R.functor.map (μᵣ (bP.functor.obj m) n γ)).app x) ≫ ·) h
    have h7 : a'.map (R.balancing ((bP.functor.obj m).obj n) γ x).hom ≫
        (κ (γ ⊙ₗ x)).hom.app ((bP.functor.obj m).obj n) =
      (κ x).hom.app ((bP.functor.obj m).obj n ⊙ᵣ γ) ≫
        (bX.balancing ((bP.functor.obj m).obj n) γ x).hom := by
      simpa only [reassoc_of% h5] using h6
    exact h7
  exact congrArg (fun t => t.app p) key

/-- The composite of the functor `a : X ⥤ Y` induced by a right re-bracketing functor and
the functor `a' : Y ⥤ X` induced by a left re-bracketing functor is isomorphic to the
identity of `X`. -/
theorem IsRightBracketing.nonempty_comp_iso_id (hψ : IsRightBracketing bP bQ bY R ψ)
    (hψ' : IsLeftBracketing bP bX bQ R' ψ') (hP : IsRelativeDeligneProduct k bP)
    (hX : IsRelativeDeligneProduct k bX)
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (ha : IsRightExactLinear k a) (he : IsBalancedComparison bX R a e)
    (ha' : IsRightExactLinear k a') (he' : IsBalancedComparison bY R' a' e') :
    Nonempty (a ⋙ a' ≅ 𝟭 X) := by
  choose κ hκ using fun x : K => hψ.exists_iso_flip_comp hψ' hP hX.abelian ha' he' x
  have hnat := fun {x x' : K} (h : x ⟶ x') (p : P) =>
    hψ.flip_comp_naturality hψ' hP hX.abelian ha' he' hκ h p
  have hbal := hψ.flip_comp_balancing hψ' hP hX.abelian hPr ha' he' hκ
  refine Exists.elim (hX.exists_iso_of_naturality hX.abelian (ha.comp ha')
    isRightExactLinear_id (fun p x => a'.mapIso (e p x) ≪≫ (κ x).app p) ?_ ?_ ?_)
    fun φ _ => ⟨φ⟩
  · intro p p' f x
    have h1 := he.1 f x
    have h2 : a'.map ((R.functor.map f).app x) ≫ (κ x).hom.app p' =
        (κ x).hom.app p ≫ (bX.functor.map f).app x := (κ x).hom.naturality f
    change a'.map (a.map ((bX.functor.map f).app x)) ≫ a'.map (e p' x).hom ≫
        (κ x).hom.app p' =
      (a'.map (e p x).hom ≫ (κ x).hom.app p) ≫ (bX.functor.map f).app x
    rw [← a'.map_comp_assoc, h1, a'.map_comp_assoc, h2, Category.assoc]
  · intro p x x' g
    have h1 := he.2.1 p g
    have h2 := hnat g p
    change a'.map (a.map ((bX.functor.obj p).map g)) ≫ a'.map (e p x').hom ≫
        (κ x').hom.app p =
      (a'.map (e p x).hom ≫ (κ x).hom.app p) ≫ (bX.functor.obj p).map g
    rw [← a'.map_comp_assoc, h1, a'.map_comp_assoc, h2, Category.assoc]
  · intro p γ x
    have h1 := he.2.2 p γ x
    have h2 := hbal p γ x
    change a'.map (a.map (bX.balancing p γ x).hom) ≫ a'.map (e p (γ ⊙ₗ x)).hom ≫
        (κ (γ ⊙ₗ x)).hom.app p =
      (a'.map (e (p ⊙ᵣ γ) x).hom ≫ (κ x).hom.app (p ⊙ᵣ γ)) ≫ (bX.balancing p γ x).hom
    rw [← a'.map_comp_assoc, h1, a'.map_comp_assoc, h2, Category.assoc]

/-! ### The composite `a' ⋙ a` -/

/-- For each `m` the isomorphisms
`a (R' (m, bQ (n, x))) ≅ a (bX (bP (m, n), x)) ≅ R (bP (m, n), x) ≅ bY (m, bQ (n, x))`
extend to an isomorphism of functors of `q`, from `a (R' (m, q))` to `bY (m, q)`. -/
theorem IsRightBracketing.exists_iso_obj_comp (hψ : IsRightBracketing bP bQ bY R ψ)
    (hψ' : IsLeftBracketing bP bX bQ R' ψ') (hQ : IsRelativeDeligneProduct k bQ)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (ha : IsRightExactLinear k a) (he : IsBalancedComparison bX R a e) (m : M) :
    ∃ lam : R'.functor.obj m ⋙ a ≅ bY.functor.obj m, ∀ (n : N) (x : K),
      lam.hom.app ((bQ.functor.obj n).obj x) =
        a.map (ψ' m n x).hom ≫ (e ((bP.functor.obj m).obj n) x).hom ≫ (ψ m n x).hom := by
  refine hQ.exists_iso_of_naturality hY ((R'.isRightExactBilinear.1 m).comp ha)
    (bY.isRightExactBilinear.1 m)
    (fun n x => a.mapIso (ψ' m n x) ≪≫ e ((bP.functor.obj m).obj n) x ≪≫ ψ m n x) ?_ ?_ ?_
  · intro n n' f x
    have h1 := hψ'.2.1 m f x
    have h2 := he.1 ((bP.functor.obj m).map f) x
    have h3 := hψ.2.1 m f x
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← a.map_comp_assoc, h1, a.map_comp_assoc, reassoc_of% h2, h3]
  · intro n x x' g
    have h1 := hψ'.2.2.1 m n g
    have h2 := he.2.1 ((bP.functor.obj m).obj n) g
    have h3 := hψ.2.2.1 m n g
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← a.map_comp_assoc, h1, a.map_comp_assoc, reassoc_of% h2, h3]
  · intro n γ x
    have h1 := hψ'.2.2.2.2 m n γ x
    have h2 := he.2.2 ((bP.functor.obj m).obj n) γ x
    have h3 := he.1 (δᵣ (bP.functor.obj m) n γ) x
    have h4 := hψ.2.2.2.2 m n γ x
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← a.map_comp_assoc, h1, a.map_comp_assoc, a.map_comp_assoc, reassoc_of% h2,
      reassoc_of% h3, h4]

/-- A family of isomorphisms `lam m : a (R' (m, q)) ≅ bY (m, q)` of functors of `q` with
the prescribed values at the objects `bQ (n, x)` is natural in `m`. -/
theorem IsRightBracketing.obj_comp_naturality (hψ : IsRightBracketing bP bQ bY R ψ)
    (hψ' : IsLeftBracketing bP bX bQ R' ψ') (hQ : IsRelativeDeligneProduct k bQ)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (ha : IsRightExactLinear k a) (he : IsBalancedComparison bX R a e)
    {lam : ∀ m : M, R'.functor.obj m ⋙ a ≅ bY.functor.obj m}
    (hlam : ∀ (m : M) (n : N) (x : K), (lam m).hom.app ((bQ.functor.obj n).obj x) =
      a.map (ψ' m n x).hom ≫ (e ((bP.functor.obj m).obj n) x).hom ≫ (ψ m n x).hom)
    {m m' : M} (f : m ⟶ m') (q : Q) :
    a.map ((R'.functor.map f).app q) ≫ (lam m').hom.app q =
      (lam m).hom.app q ≫ (bY.functor.map f).app q := by
  have key : Functor.whiskerRight (R'.functor.map f) a ≫ (lam m').hom =
      (lam m).hom ≫ bY.functor.map f := by
    refine hQ.natTrans_ext hY ((R'.isRightExactBilinear.1 m).comp ha)
      (bY.isRightExactBilinear.1 m') fun n x => ?_
    have h1 := hψ'.1 f n x
    have h2 := he.1 ((bP.functor.map f).app n) x
    have h3 := hψ.1 f n x
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, hlam, Category.assoc]
    rw [← a.map_comp_assoc, h1, a.map_comp_assoc, reassoc_of% h2, h3]
  have h0 := congrArg (fun t => t.app q) key
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app] using h0

/-- A family of isomorphisms `lam m : a (R' (m, q)) ≅ bY (m, q)` of functors of `q` with
the prescribed values at the objects `bQ (n, x)` takes the balancing of `R'` to that of
`bY`. -/
theorem IsRightBracketing.obj_comp_balancing (hψ : IsRightBracketing bP bQ bY R ψ)
    (hψ' : IsLeftBracketing bP bX bQ R' ψ') (hQ : IsRelativeDeligneProduct k bQ)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hQl : ∀ β : B, IsRightExactLinear k ((MonoidalLeftAction.curriedAction B Q).obj β))
    (ha : IsRightExactLinear k a) (he : IsBalancedComparison bX R a e)
    {lam : ∀ m : M, R'.functor.obj m ⋙ a ≅ bY.functor.obj m}
    (hlam : ∀ (m : M) (n : N) (x : K), (lam m).hom.app ((bQ.functor.obj n).obj x) =
      a.map (ψ' m n x).hom ≫ (e ((bP.functor.obj m).obj n) x).hom ≫ (ψ m n x).hom)
    (m : M) (β : B) (q : Q) :
    a.map (R'.balancing m β q).hom ≫ (lam m).hom.app (β ⊙ₗ q) =
      (lam (m ⊙ᵣ β)).hom.app q ≫ (bY.balancing m β q).hom := by
  have hR' : ∀ {q q' : Q} (g : q ⟶ q'),
      (R'.functor.obj (m ⊙ᵣ β)).map g ≫ (R'.balancing m β q').hom =
        (R'.balancing m β q).hom ≫ (R'.functor.obj m).map (β ⊴ₗ g) := by
    intro q q' g
    simpa using R'.balancing_naturality (𝟙 m) (𝟙 β) g
  have hbY : ∀ {q q' : Q} (g : q ⟶ q'),
      (bY.functor.obj (m ⊙ᵣ β)).map g ≫ (bY.balancing m β q').hom =
        (bY.balancing m β q).hom ≫ (bY.functor.obj m).map (β ⊴ₗ g) := by
    intro q q' g
    simpa using bY.balancing_naturality (𝟙 m) (𝟙 β) g
  let γ₁ : R'.functor.obj (m ⊙ᵣ β) ⋙ a ⟶
      (MonoidalLeftAction.curriedAction B Q).obj β ⋙ bY.functor.obj m :=
    { app := fun q => a.map (R'.balancing m β q).hom ≫ (lam m).hom.app (β ⊙ₗ q)
      naturality := fun q q' g => by
        have h1 : a.map ((R'.functor.obj m).map (β ⊴ₗ g)) ≫ (lam m).hom.app (β ⊙ₗ q') =
            (lam m).hom.app (β ⊙ₗ q) ≫ (bY.functor.obj m).map (β ⊴ₗ g) :=
          (lam m).hom.naturality (β ⊴ₗ g)
        change a.map ((R'.functor.obj (m ⊙ᵣ β)).map g) ≫ a.map (R'.balancing m β q').hom ≫
            (lam m).hom.app (β ⊙ₗ q') =
          (a.map (R'.balancing m β q).hom ≫ (lam m).hom.app (β ⊙ₗ q)) ≫
            (bY.functor.obj m).map (β ⊴ₗ g)
        rw [Category.assoc, ← h1, ← a.map_comp_assoc, hR' g, a.map_comp_assoc] }
  let γ₂ : R'.functor.obj (m ⊙ᵣ β) ⋙ a ⟶
      (MonoidalLeftAction.curriedAction B Q).obj β ⋙ bY.functor.obj m :=
    { app := fun q => (lam (m ⊙ᵣ β)).hom.app q ≫ (bY.balancing m β q).hom
      naturality := fun q q' g => by
        have h1 : a.map ((R'.functor.obj (m ⊙ᵣ β)).map g) ≫ (lam (m ⊙ᵣ β)).hom.app q' =
            (lam (m ⊙ᵣ β)).hom.app q ≫ (bY.functor.obj (m ⊙ᵣ β)).map g :=
          (lam (m ⊙ᵣ β)).hom.naturality g
        change a.map ((R'.functor.obj (m ⊙ᵣ β)).map g) ≫ (lam (m ⊙ᵣ β)).hom.app q' ≫
            (bY.balancing m β q').hom =
          ((lam (m ⊙ᵣ β)).hom.app q ≫ (bY.balancing m β q).hom) ≫
            (bY.functor.obj m).map (β ⊴ₗ g)
        rw [Category.assoc, ← hbY g, reassoc_of% h1] }
  have key : γ₁ = γ₂ := by
    refine hQ.natTrans_ext hY ((R'.isRightExactBilinear.1 (m ⊙ᵣ β)).comp ha)
      ((hQl β).comp (bY.isRightExactBilinear.1 m)) fun n x => ?_
    have aux : ∀ (μ : β ⊙ₗ (bQ.functor.obj n).obj x ⟶ (bQ.functor.obj (β ⊙ₗ n)).obj x)
        (δ : (bQ.functor.obj (β ⊙ₗ n)).obj x ⟶ β ⊙ₗ (bQ.functor.obj n).obj x),
        μ ≫ δ = 𝟙 _ →
        (R.functor.map (bP.balancing m β n).hom).app x ≫ (ψ m (β ⊙ₗ n) x).hom ≫
            (bY.functor.obj m).map δ =
          (ψ (m ⊙ᵣ β) n x).hom ≫ (bY.balancing m β ((bQ.functor.obj n).obj x)).hom →
        (R'.balancing m β ((bQ.functor.obj n).obj x)).hom ≫ (R'.functor.obj m).map μ ≫
            (ψ' m (β ⊙ₗ n) x).hom =
          (ψ' (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x →
        a.map ((R'.functor.obj m).map μ) ≫ (lam m).hom.app ((bQ.functor.obj (β ⊙ₗ n)).obj x) =
          (lam m).hom.app (β ⊙ₗ (bQ.functor.obj n).obj x) ≫ (bY.functor.obj m).map μ →
        a.map (R'.balancing m β ((bQ.functor.obj n).obj x)).hom ≫
            (lam m).hom.app (β ⊙ₗ (bQ.functor.obj n).obj x) =
          (lam (m ⊙ᵣ β)).hom.app ((bQ.functor.obj n).obj x) ≫
            (bY.balancing m β ((bQ.functor.obj n).obj x)).hom := by
      intro μ δ hμδ h1 h2 h4
      have h3 := he.1 (bP.balancing m β n).hom x
      have h5 : (lam m).hom.app (β ⊙ₗ (bQ.functor.obj n).obj x) =
          a.map ((R'.functor.obj m).map μ) ≫
            (lam m).hom.app ((bQ.functor.obj (β ⊙ₗ n)).obj x) ≫ (bY.functor.obj m).map δ := by
        rw [reassoc_of% h4, ← (bY.functor.obj m).map_comp, hμδ, (bY.functor.obj m).map_id,
          Category.comp_id]
      rw [h5, hlam, hlam]
      simp only [Category.assoc]
      rw [← a.map_comp_assoc, ← a.map_comp_assoc, Category.assoc, h2, a.map_comp_assoc,
        reassoc_of% h3, h1]
    exact aux (μₗ (bQ.functor.flip.obj x) β n) (δₗ (bQ.functor.flip.obj x) β n)
      (Functor.LeftLinear.μₗ_comp_δₗ _ _ _) (hψ.2.2.2.1 m β n x) (hψ'.2.2.2.1 m β n x)
      ((lam m).hom.naturality (μₗ (bQ.functor.flip.obj x) β n))
  exact congrArg (fun t => t.app q) key

/-- The composite of the functor `a' : Y ⥤ X` induced by a left re-bracketing functor and
the functor `a : X ⥤ Y` induced by a right re-bracketing functor is isomorphic to the
identity of `Y`. -/
theorem IsRightBracketing.nonempty_comp_iso_id' (hψ : IsRightBracketing bP bQ bY R ψ)
    (hψ' : IsLeftBracketing bP bX bQ R' ψ') (hQ : IsRelativeDeligneProduct k bQ)
    (hY : IsRelativeDeligneProduct k bY)
    (hQl : ∀ β : B, IsRightExactLinear k ((MonoidalLeftAction.curriedAction B Q).obj β))
    (ha : IsRightExactLinear k a) (he : IsBalancedComparison bX R a e)
    (ha' : IsRightExactLinear k a') (he' : IsBalancedComparison bY R' a' e') :
    Nonempty (a' ⋙ a ≅ 𝟭 Y) := by
  choose lam hlam using fun m : M => hψ.exists_iso_obj_comp hψ' hQ hY.abelian ha he m
  have hnat := fun {m m' : M} (f : m ⟶ m') (q : Q) =>
    hψ.obj_comp_naturality hψ' hQ hY.abelian ha he hlam f q
  have hbal := hψ.obj_comp_balancing hψ' hQ hY.abelian hQl ha he hlam
  refine Exists.elim (hY.exists_iso_of_naturality hY.abelian (ha'.comp ha)
    isRightExactLinear_id (fun m q => a.mapIso (e' m q) ≪≫ (lam m).app q) ?_ ?_ ?_)
    fun φ _ => ⟨φ⟩
  · intro m m' f q
    have h1 := he'.1 f q
    have h2 := hnat f q
    change a.map (a'.map ((bY.functor.map f).app q)) ≫ a.map (e' m' q).hom ≫
        (lam m').hom.app q =
      (a.map (e' m q).hom ≫ (lam m).hom.app q) ≫ (bY.functor.map f).app q
    rw [← a.map_comp_assoc, h1, a.map_comp_assoc, h2, Category.assoc]
  · intro m q q' g
    have h1 := he'.2.1 m g
    have h2 : a.map ((R'.functor.obj m).map g) ≫ (lam m).hom.app q' =
        (lam m).hom.app q ≫ (bY.functor.obj m).map g := (lam m).hom.naturality g
    change a.map (a'.map ((bY.functor.obj m).map g)) ≫ a.map (e' m q').hom ≫
        (lam m).hom.app q' =
      (a.map (e' m q).hom ≫ (lam m).hom.app q) ≫ (bY.functor.obj m).map g
    rw [← a.map_comp_assoc, h1, a.map_comp_assoc, h2, Category.assoc]
  · intro m β q
    have h1 := he'.2.2 m β q
    have h2 := hbal m β q
    change a.map (a'.map (bY.balancing m β q).hom) ≫ a.map (e' m (β ⊙ₗ q)).hom ≫
        (lam m).hom.app (β ⊙ₗ q) =
      (a.map (e' (m ⊙ᵣ β) q).hom ≫ (lam (m ⊙ᵣ β)).hom.app q) ≫ (bY.balancing m β q).hom
    rw [← a.map_comp_assoc, h1, a.map_comp_assoc, h2, Category.assoc]

/-! ### The two functors are inverse to each other -/

/-- The functors `a : X ⥤ Y` and `a' : Y ⥤ X` between the two bracketings of a triple
relative Deligne tensor product that are induced by a right and by a left re-bracketing
functor are inverse to each other up to isomorphism. -/
theorem IsRightBracketing.nonempty_iso_comp (hψ : IsRightBracketing bP bQ bY R ψ)
    (hψ' : IsLeftBracketing bP bX bQ R' ψ')
    (hP : IsRelativeDeligneProduct k bP) (hX : IsRelativeDeligneProduct k bX)
    (hQ : IsRelativeDeligneProduct k bQ) (hY : IsRelativeDeligneProduct k bY)
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hQl : ∀ β : B, IsRightExactLinear k ((MonoidalLeftAction.curriedAction B Q).obj β))
    (ha : IsRightExactLinear k a) (he : IsBalancedComparison bX R a e)
    (ha' : IsRightExactLinear k a') (he' : IsBalancedComparison bY R' a' e') :
    Nonempty (a ⋙ a' ≅ 𝟭 X) ∧ Nonempty (a' ⋙ a ≅ 𝟭 Y) :=
  ⟨hψ.nonempty_comp_iso_id hψ' hP hX hPr ha he ha' he',
    hψ.nonempty_comp_iso_id' hψ' hQ hY hQl ha he ha' he'⟩

end TensorCat
