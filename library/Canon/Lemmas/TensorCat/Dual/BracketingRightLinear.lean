/-
The right linear structures of the re-bracketing functor of a triple relative Deligne tensor
product.
-/
import Canon.Lemmas.PrTensor.BalancedCentering
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.Dual.Bracketing
import Canon.Lemmas.TensorCat.Dual.CompositeLeftAction
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.BimoduleBalanced

/-!
# Right linear structures of the re-bracketing functor

Let `bP : M × N → P` and `bY : M × Q → Y` be balanced over `B`, let `bQ : N × K → Q` be
balanced over `C`, and let `R : P × K → Y` be a `C`-balanced functor with isomorphisms
`ψ m n x : R (bP (m, n), x) ≅ bY (m, bQ (n, x))` that exhibit it as the re-bracketing functor
`(m ⊠ n, x) ↦ m ⊠ (n ⊠ x)` (`TensorCat.IsRightBracketing`). Let a monoidal category `D` act
on `K`, `Q` and `Y` from the right, the functors `bQ (n, -)` and `bY (m, -)` being right
`D`-linear.

The right lineators of `bQ` and of `bY` prescribe, through `ψ`, what the right lineator of the
functor `R (p, -)` must be at the objects `p = bP (m, n)`:

`R (bP (m, n), x ⊙ᵣ d) ≅ bY (m, bQ (n, x ⊙ᵣ d)) ≅ bY (m, bQ (n, x) ⊙ᵣ d) ≅
  bY (m, bQ (n, x)) ⊙ᵣ d ≅ R (bP (m, n), x) ⊙ᵣ d`.

When `bP` is a relative Deligne tensor product, these isomorphisms extend to all objects `p`
of `P`, naturally in `p`, and the extensions are the lineators of right `D`-linear structures
on the functors `R (p, -)`.

## Main definitions and results

* `TensorCat.bracketingRightLineator`: the prescribed lineators at the objects `bP (m, n)`.
* `TensorCat.IsRightBracketing.exists_rightLineator`: their extension to all of `P`.
* `TensorCat.IsRightBracketing.exists_rightLinear`: the right `D`-linear structures on the
  functors `R (p, -)`; their lineators are natural in `p` and have the prescribed values at
  the objects `bP (m, n)`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalRightAction C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]
variable {bP : BalancedFunctor k B M N P} [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bQ : BalancedFunctor k C N K Q} [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y} [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
variable {R : BalancedFunctor k C P K Y}
  {ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
    (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}

variable (ψ) in
/-- The right lineator that the isomorphisms `ψ m n x : R (bP (m, n), x) ≅ bY (m, bQ (n, x))`
prescribe for the functor `R (bP (m, n), -)`: the composite
`R (bP (m, n), x ⊙ᵣ d) ≅ bY (m, bQ (n, x ⊙ᵣ d)) ≅ bY (m, bQ (n, x) ⊙ᵣ d) ≅
  bY (m, bQ (n, x)) ⊙ᵣ d ≅ R (bP (m, n), x) ⊙ᵣ d`
of `ψ` with the right lineators of `bQ (n, -)` and of `bY (m, -)`. -/
def bracketingRightLineator (m : M) (n : N) (x : K) (d : D) :
    (R.functor.obj ((bP.functor.obj m).obj n)).obj (x ⊙ᵣ d) ≅
      (R.functor.obj ((bP.functor.obj m).obj n)).obj x ⊙ᵣ d :=
  ψ m n (x ⊙ᵣ d) ≪≫
    (bY.functor.obj m).mapIso (Functor.RightLinear.μᵣIso (bQ.functor.obj n) x d).symm ≪≫
      (Functor.RightLinear.μᵣIso (bY.functor.obj m) ((bQ.functor.obj n).obj x) d).symm ≪≫
        ((MonoidalRightAction.curriedAction D Y).obj d).mapIso (ψ m n x).symm

omit [BimoduleCategory B C N] [BimoduleCategory C D K] [BimoduleCategory B D Q]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B] in
/-- The forward direction of the prescribed right lineator. -/
theorem bracketingRightLineator_hom (m : M) (n : N) (x : K) (d : D) :
    (bracketingRightLineator ψ m n x d).hom =
      (ψ m n (x ⊙ᵣ d)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
        δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d ≫ ((ψ m n x).inv ⊵ᵣ d) :=
  rfl

namespace IsRightBracketing

omit [BimoduleCategory B C N] [BimoduleCategory C D K] in
/-- The prescribed right lineators are natural in `m`. -/
theorem rightLineator_naturality_left (hψ : IsRightBracketing bP bQ bY R ψ)
    (hbY : bY.IsBimoduleBalanced A D) {m m' : M} (f : m ⟶ m') (n : N) (x : K) (d : D) :
    (R.functor.map ((bP.functor.map f).app n)).app (x ⊙ᵣ d) ≫
        (bracketingRightLineator ψ m' n x d).hom =
      (bracketingRightLineator ψ m n x d).hom ≫
        ((R.functor.map ((bP.functor.map f).app n)).app x ⊵ᵣ d) := by
  have h1 := hψ.1 f n (x ⊙ᵣ d)
  have h2 := (bY.functor.map f).naturality (δᵣ (bQ.functor.obj n) x d)
  have h3 := hbY.2.1 f ((bQ.functor.obj n).obj x) d
  have h4 : ((bY.functor.map f).app ((bQ.functor.obj n).obj x) ⊵ᵣ d) ≫
      ((ψ m' n x).inv ⊵ᵣ d) =
      ((ψ m n x).inv ⊵ᵣ d) ≫ ((R.functor.map ((bP.functor.map f).app n)).app x ⊵ᵣ d) := by
    rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, hψ.1 f n x, Iso.inv_hom_id_assoc]
  rw [bracketingRightLineator_hom, bracketingRightLineator_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, ← reassoc_of% h2, reassoc_of% h3, h4]

/-- The prescribed right lineators are natural in `n`. -/
theorem rightLineator_naturality_middle (hψ : IsRightBracketing bP bQ bY R ψ)
    (hbQ : bQ.IsBimoduleBalanced B D) (m : M) {n n' : N} (g : n ⟶ n') (x : K) (d : D) :
    (R.functor.map ((bP.functor.obj m).map g)).app (x ⊙ᵣ d) ≫
        (bracketingRightLineator ψ m n' x d).hom =
      (bracketingRightLineator ψ m n x d).hom ≫
        ((R.functor.map ((bP.functor.obj m).map g)).app x ⊵ᵣ d) := by
  have h1 := hψ.2.1 m g (x ⊙ᵣ d)
  have h2 := congrArg (bY.functor.obj m).map (hbQ.2.1 g x d)
  have h3 := δᵣ_naturality_left (bY.functor.obj m) ((bQ.functor.map g).app x) d
  have h4 : ((bY.functor.obj m).map ((bQ.functor.map g).app x) ⊵ᵣ d) ≫
      ((ψ m n' x).inv ⊵ᵣ d) =
      ((ψ m n x).inv ⊵ᵣ d) ≫ ((R.functor.map ((bP.functor.obj m).map g)).app x ⊵ᵣ d) := by
    rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, hψ.2.1 m g x, Iso.inv_hom_id_assoc]
  simp only [Functor.map_comp] at h2
  rw [bracketingRightLineator_hom, bracketingRightLineator_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

/-- The prescribed right lineators commute with the balancing of `bP`. -/
theorem rightLineator_balancing (hψ : IsRightBracketing bP bQ bY R ψ)
    (hbQ : bQ.IsBimoduleBalanced B D) (hbY : bY.IsBimoduleBalanced A D) (m : M) (β : B)
    (n : N) (x : K) (d : D) :
    (R.functor.map (bP.balancing m β n).hom).app (x ⊙ᵣ d) ≫
        (bracketingRightLineator ψ m (β ⊙ₗ n) x d).hom =
      (bracketingRightLineator ψ (m ⊙ᵣ β) n x d).hom ≫
        ((R.functor.map (bP.balancing m β n).hom).app x ⊵ᵣ d) := by
  have hδμ : ∀ y : K, (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj y) β n) ≫
      (bY.functor.obj m).map (μₗ (bQ.functor.flip.obj y) β n) =
        𝟙 ((bY.functor.obj m).obj ((bQ.functor.obj (β ⊙ₗ n)).obj y)) := fun y => by
    rw [← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ]
    exact (bY.functor.obj m).map_id _
  have hψB : ∀ y : K, (R.functor.map (bP.balancing m β n).hom).app y ≫
      (ψ m (β ⊙ₗ n) y).hom =
      (ψ (m ⊙ᵣ β) n y).hom ≫ (bY.balancing m β ((bQ.functor.obj n).obj y)).hom ≫
        (bY.functor.obj m).map (μₗ (bQ.functor.flip.obj y) β n) := fun y => by
    have h := hψ.2.2.2.1 m β n y
    rw [← reassoc_of% h, hδμ, Category.comp_id]
  have h1 := hψB (x ⊙ᵣ d)
  have h2 := congrArg (bY.functor.obj m).map (PrTensorLemmas.μₗ_δᵣ hbQ β n x d)
  have h3 := PrTensorLemmas.balancing_hom_naturality_right bY m β (δᵣ (bQ.functor.obj n) x d)
  have h4 := δᵣ_naturality_left (bY.functor.obj m) (μₗ (bQ.functor.flip.obj x) β n) d
  have h5 := hbY.2.2.2.2 m β ((bQ.functor.obj n).obj x) d
  have h6 : ((bY.balancing m β ((bQ.functor.obj n).obj x)).hom ⊵ᵣ d) ≫
      ((bY.functor.obj m).map (μₗ (bQ.functor.flip.obj x) β n) ⊵ᵣ d) ≫
        ((ψ m (β ⊙ₗ n) x).inv ⊵ᵣ d) =
      ((ψ (m ⊙ᵣ β) n x).inv ⊵ᵣ d) ≫
        ((R.functor.map (bP.balancing m β n).hom).app x ⊵ᵣ d) := by
    rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
      ← MonoidalRightAction.comp_actionHomLeft]
    congr 1
    rw [Iso.eq_inv_comp, ← reassoc_of% hψB x, Iso.hom_inv_id, Category.comp_id]
  simp only [Functor.map_comp] at h2
  dsimp only [Functor.flip_obj_obj] at h4
  rw [bracketingRightLineator_hom, bracketingRightLineator_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, ← reassoc_of% h3, reassoc_of% h4, reassoc_of% h5, h6]

/-- On a relative Deligne tensor product `bP : M × N → P`, the right lineators that the
isomorphisms `ψ` prescribe at the objects `bP (m, n)` extend to a family of isomorphisms
`R (p, x ⊙ᵣ d) ≅ R (p, x) ⊙ᵣ d` that is natural in `p`. -/
theorem exists_rightLineator (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hbQ : bQ.IsBimoduleBalanced B D) (hbY : bY.IsBimoduleBalanced A D)
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    (x : K) (d : D) :
    ∃ t : ∀ p : P, (R.functor.obj p).obj (x ⊙ᵣ d) ≅ (R.functor.obj p).obj x ⊙ᵣ d,
      (∀ {p p' : P} (g : p ⟶ p'),
        (R.functor.map g).app (x ⊙ᵣ d) ≫ (t p').hom =
          (t p).hom ≫ ((R.functor.map g).app x ⊵ᵣ d)) ∧
      ∀ (m : M) (n : N), (t ((bP.functor.obj m).obj n)).hom =
        (bracketingRightLineator ψ m n x d).hom := by
  obtain ⟨t, ht⟩ := hP.exists_iso_of_naturality hY (R.isRightExactBilinear.2 (x ⊙ᵣ d))
    ((R.isRightExactBilinear.2 x).comp (hYr d))
    (fun m n => bracketingRightLineator ψ m n x d)
    (fun f n => hψ.rightLineator_naturality_left hbY f n x d)
    (fun m _ _ g => hψ.rightLineator_naturality_middle hbQ m g x d)
    (fun m β n => hψ.rightLineator_balancing hbQ hbY m β n x d)
  exact ⟨fun p => t.app p, fun g => t.hom.naturality g, ht⟩

omit [BimoduleCategory B C N] [BimoduleCategory C D K] [BimoduleCategory B D Q] in
/-- Natural families of morphisms `R (p, x ⊙ᵣ d) ⟶ R (p, x) ⊙ᵣ d` with the prescribed values at
the objects `bP (m, n)` are natural in the acting object `d`. -/
theorem rightLineator_naturality_obj (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    (x : K) {d d' : D} (f : d ⟶ d')
    (t : ∀ p : P, (R.functor.obj p).obj (x ⊙ᵣ d) ⟶ (R.functor.obj p).obj x ⊙ᵣ d)
    (htn : ∀ {p p' : P} (g : p ⟶ p'),
      (R.functor.map g).app (x ⊙ᵣ d) ≫ t p' = t p ≫ ((R.functor.map g).app x ⊵ᵣ d))
    (ht : ∀ (m : M) (n : N), t ((bP.functor.obj m).obj n) =
      (bracketingRightLineator ψ m n x d).hom)
    (t' : ∀ p : P, (R.functor.obj p).obj (x ⊙ᵣ d') ⟶ (R.functor.obj p).obj x ⊙ᵣ d')
    (htn' : ∀ {p p' : P} (g : p ⟶ p'),
      (R.functor.map g).app (x ⊙ᵣ d') ≫ t' p' = t' p ≫ ((R.functor.map g).app x ⊵ᵣ d'))
    (ht' : ∀ (m : M) (n : N), t' ((bP.functor.obj m).obj n) =
      (bracketingRightLineator ψ m n x d').hom)
    (p : P) :
    (R.functor.obj p).map (x ⊴ᵣ f) ≫ t' p = t p ≫ ((R.functor.obj p).obj x ⊴ᵣ f) := by
  let a : R.functor.flip.obj (x ⊙ᵣ d) ⟶
      R.functor.flip.obj x ⋙ (MonoidalRightAction.curriedAction D Y).obj d' :=
    { app := fun p => (R.functor.obj p).map (x ⊴ᵣ f) ≫ t' p
      naturality := fun p p' g => by
        change (R.functor.map g).app (x ⊙ᵣ d) ≫ (R.functor.obj p').map (x ⊴ᵣ f) ≫ t' p' =
          ((R.functor.obj p).map (x ⊴ᵣ f) ≫ t' p) ≫ ((R.functor.map g).app x ⊵ᵣ d')
        rw [← NatTrans.naturality_assoc, htn' g, Category.assoc] }
  let b : R.functor.flip.obj (x ⊙ᵣ d) ⟶
      R.functor.flip.obj x ⋙ (MonoidalRightAction.curriedAction D Y).obj d' :=
    { app := fun p => t p ≫ ((R.functor.obj p).obj x ⊴ᵣ f)
      naturality := fun p p' g => by
        change (R.functor.map g).app (x ⊙ᵣ d) ≫ t p' ≫ ((R.functor.obj p').obj x ⊴ᵣ f) =
          (t p ≫ ((R.functor.obj p).obj x ⊴ᵣ f)) ≫ ((R.functor.map g).app x ⊵ᵣ d')
        rw [reassoc_of% htn g, ← MonoidalRightAction.action_exchange ((R.functor.map g).app x) f,
          Category.assoc] }
  have h : a = b := by
    refine hP.natTrans_ext hY (R.isRightExactBilinear.2 (x ⊙ᵣ d))
      ((R.isRightExactBilinear.2 x).comp (hYr d')) fun m n => ?_
    have h1 := hψ.2.2.1 m n (x ⊴ᵣ f)
    have h2 := congrArg (bY.functor.obj m).map (δᵣ_naturality_right (bQ.functor.obj n) x f)
    have h3 := δᵣ_naturality_right (bY.functor.obj m) ((bQ.functor.obj n).obj x) f
    have h4 := MonoidalRightAction.action_exchange (ψ m n x).inv f
    simp only [Functor.map_comp] at h2
    change (R.functor.obj _).map (x ⊴ᵣ f) ≫ t' _ = t _ ≫ (_ ⊴ᵣ f)
    rw [ht, ht', bracketingRightLineator_hom, bracketingRightLineator_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]
  exact congrArg (fun s => s.app p) h

omit [BimoduleCategory B C N] [BimoduleCategory C D K] [BimoduleCategory B D Q] in
/-- Natural families of morphisms `R (p, x ⊙ᵣ d) ⟶ R (p, x) ⊙ᵣ d` with the prescribed values at
the objects `bP (m, n)` are natural in `x`. -/
theorem rightLineator_naturality_snd (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    {x x' : K} (f : x ⟶ x') (d : D)
    (t : ∀ p : P, (R.functor.obj p).obj (x ⊙ᵣ d) ⟶ (R.functor.obj p).obj x ⊙ᵣ d)
    (htn : ∀ {p p' : P} (g : p ⟶ p'),
      (R.functor.map g).app (x ⊙ᵣ d) ≫ t p' = t p ≫ ((R.functor.map g).app x ⊵ᵣ d))
    (ht : ∀ (m : M) (n : N), t ((bP.functor.obj m).obj n) =
      (bracketingRightLineator ψ m n x d).hom)
    (t' : ∀ p : P, (R.functor.obj p).obj (x' ⊙ᵣ d) ⟶ (R.functor.obj p).obj x' ⊙ᵣ d)
    (htn' : ∀ {p p' : P} (g : p ⟶ p'),
      (R.functor.map g).app (x' ⊙ᵣ d) ≫ t' p' = t' p ≫ ((R.functor.map g).app x' ⊵ᵣ d))
    (ht' : ∀ (m : M) (n : N), t' ((bP.functor.obj m).obj n) =
      (bracketingRightLineator ψ m n x' d).hom)
    (p : P) :
    (R.functor.obj p).map (f ⊵ᵣ d) ≫ t' p = t p ≫ ((R.functor.obj p).map f ⊵ᵣ d) := by
  let a : R.functor.flip.obj (x ⊙ᵣ d) ⟶
      R.functor.flip.obj x' ⋙ (MonoidalRightAction.curriedAction D Y).obj d :=
    { app := fun p => (R.functor.obj p).map (f ⊵ᵣ d) ≫ t' p
      naturality := fun p p' g => by
        change (R.functor.map g).app (x ⊙ᵣ d) ≫ (R.functor.obj p').map (f ⊵ᵣ d) ≫ t' p' =
          ((R.functor.obj p).map (f ⊵ᵣ d) ≫ t' p) ≫ ((R.functor.map g).app x' ⊵ᵣ d)
        rw [← NatTrans.naturality_assoc, htn' g, Category.assoc] }
  let b : R.functor.flip.obj (x ⊙ᵣ d) ⟶
      R.functor.flip.obj x' ⋙ (MonoidalRightAction.curriedAction D Y).obj d :=
    { app := fun p => t p ≫ ((R.functor.obj p).map f ⊵ᵣ d)
      naturality := fun p p' g => by
        change (R.functor.map g).app (x ⊙ᵣ d) ≫ t p' ≫ ((R.functor.obj p').map f ⊵ᵣ d) =
          (t p ≫ ((R.functor.obj p).map f ⊵ᵣ d)) ≫ ((R.functor.map g).app x' ⊵ᵣ d)
        have n1 : ((R.functor.map g).app x ⊵ᵣ d) ≫ ((R.functor.obj p').map f ⊵ᵣ d) =
            ((R.functor.obj p).map f ⊵ᵣ d) ≫ ((R.functor.map g).app x' ⊵ᵣ d) := by
          rw [← MonoidalRightAction.comp_actionHomLeft,
            ← MonoidalRightAction.comp_actionHomLeft, NatTrans.naturality]
        rw [reassoc_of% htn g, n1, Category.assoc] }
  have h : a = b := by
    refine hP.natTrans_ext hY (R.isRightExactBilinear.2 (x ⊙ᵣ d))
      ((R.isRightExactBilinear.2 x').comp (hYr d)) fun m n => ?_
    have h1 := hψ.2.2.1 m n (f ⊵ᵣ d)
    have h2 := congrArg (bY.functor.obj m).map (δᵣ_naturality_left (bQ.functor.obj n) f d)
    have h3 := δᵣ_naturality_left (bY.functor.obj m) ((bQ.functor.obj n).map f) d
    have h4 : ((bY.functor.obj m).map ((bQ.functor.obj n).map f) ⊵ᵣ d) ≫
        ((ψ m n x').inv ⊵ᵣ d) =
        ((ψ m n x).inv ⊵ᵣ d) ≫
          ((R.functor.obj ((bP.functor.obj m).obj n)).map f ⊵ᵣ d) := by
      rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft]
      congr 1
      rw [Iso.comp_inv_eq, Category.assoc, hψ.2.2.1 m n f, Iso.inv_hom_id_assoc]
    simp only [Functor.map_comp] at h2
    change (R.functor.obj _).map (f ⊵ᵣ d) ≫ t' _ = t _ ≫ ((R.functor.obj _).map f ⊵ᵣ d)
    rw [ht, ht', bracketingRightLineator_hom, bracketingRightLineator_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]
  exact congrArg (fun s => s.app p) h

omit [BimoduleCategory B C N] [BimoduleCategory C D K] [BimoduleCategory B D Q] in
/-- Natural families of morphisms `R (p, x ⊙ᵣ d) ⟶ R (p, x) ⊙ᵣ d` with the prescribed values at
the objects `bP (m, n)` satisfy the associativity law of a right lineator. -/
theorem rightLineator_associativity (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    (x : K) (d d' : D)
    (t₁ : ∀ p : P, (R.functor.obj p).obj (x ⊙ᵣ d) ⟶ (R.functor.obj p).obj x ⊙ᵣ d)
    (htn₁ : ∀ {p p' : P} (g : p ⟶ p'),
      (R.functor.map g).app (x ⊙ᵣ d) ≫ t₁ p' = t₁ p ≫ ((R.functor.map g).app x ⊵ᵣ d))
    (ht₁ : ∀ (m : M) (n : N), t₁ ((bP.functor.obj m).obj n) =
      (bracketingRightLineator ψ m n x d).hom)
    (t₂ : ∀ p : P, (R.functor.obj p).obj ((x ⊙ᵣ d) ⊙ᵣ d') ⟶
      (R.functor.obj p).obj (x ⊙ᵣ d) ⊙ᵣ d')
    (htn₂ : ∀ {p p' : P} (g : p ⟶ p'),
      (R.functor.map g).app ((x ⊙ᵣ d) ⊙ᵣ d') ≫ t₂ p' =
        t₂ p ≫ ((R.functor.map g).app (x ⊙ᵣ d) ⊵ᵣ d'))
    (ht₂ : ∀ (m : M) (n : N), t₂ ((bP.functor.obj m).obj n) =
      (bracketingRightLineator ψ m n (x ⊙ᵣ d) d').hom)
    (t₁₂ : ∀ p : P, (R.functor.obj p).obj (x ⊙ᵣ (d ⊗ d')) ⟶
      (R.functor.obj p).obj x ⊙ᵣ (d ⊗ d'))
    (htn₁₂ : ∀ {p p' : P} (g : p ⟶ p'),
      (R.functor.map g).app (x ⊙ᵣ (d ⊗ d')) ≫ t₁₂ p' =
        t₁₂ p ≫ ((R.functor.map g).app x ⊵ᵣ (d ⊗ d')))
    (ht₁₂ : ∀ (m : M) (n : N), t₁₂ ((bP.functor.obj m).obj n) =
      (bracketingRightLineator ψ m n x (d ⊗ d')).hom)
    (p : P) :
    t₁₂ p ≫ (αᵣ ((R.functor.obj p).obj x) d d').hom =
      (R.functor.obj p).map (αᵣ x d d').hom ≫ t₂ p ≫ (t₁ p ⊵ᵣ d') := by
  let a : R.functor.flip.obj (x ⊙ᵣ (d ⊗ d')) ⟶
      R.functor.flip.obj x ⋙ (MonoidalRightAction.curriedAction D Y).obj d ⋙
        (MonoidalRightAction.curriedAction D Y).obj d' :=
    { app := fun p => t₁₂ p ≫ (αᵣ ((R.functor.obj p).obj x) d d').hom
      naturality := fun p p' g => by
        change (R.functor.map g).app (x ⊙ᵣ (d ⊗ d')) ≫ t₁₂ p' ≫
            (αᵣ ((R.functor.obj p').obj x) d d').hom =
          (t₁₂ p ≫ (αᵣ ((R.functor.obj p).obj x) d d').hom) ≫
            (((R.functor.map g).app x ⊵ᵣ d) ⊵ᵣ d')
        rw [reassoc_of% htn₁₂ g]
        simp }
  let b : R.functor.flip.obj (x ⊙ᵣ (d ⊗ d')) ⟶
      R.functor.flip.obj x ⋙ (MonoidalRightAction.curriedAction D Y).obj d ⋙
        (MonoidalRightAction.curriedAction D Y).obj d' :=
    { app := fun p => (R.functor.obj p).map (αᵣ x d d').hom ≫ t₂ p ≫ (t₁ p ⊵ᵣ d')
      naturality := fun p p' g => by
        change (R.functor.map g).app (x ⊙ᵣ (d ⊗ d')) ≫
            (R.functor.obj p').map (αᵣ x d d').hom ≫ t₂ p' ≫ (t₁ p' ⊵ᵣ d') =
          ((R.functor.obj p).map (αᵣ x d d').hom ≫ t₂ p ≫ (t₁ p ⊵ᵣ d')) ≫
            (((R.functor.map g).app x ⊵ᵣ d) ⊵ᵣ d')
        have n3 : ((R.functor.map g).app (x ⊙ᵣ d) ⊵ᵣ d') ≫ (t₁ p' ⊵ᵣ d') =
            (t₁ p ⊵ᵣ d') ≫ (((R.functor.map g).app x ⊵ᵣ d) ⊵ᵣ d') := by
          rw [← MonoidalRightAction.comp_actionHomLeft,
            ← MonoidalRightAction.comp_actionHomLeft, htn₁ g]
        rw [← NatTrans.naturality_assoc, reassoc_of% htn₂ g, n3]
        simp only [Category.assoc] }
  have h : a = b := by
    refine hP.natTrans_ext hY (R.isRightExactBilinear.2 (x ⊙ᵣ (d ⊗ d')))
      ((R.isRightExactBilinear.2 x).comp ((hYr d).comp (hYr d'))) fun m n => ?_
    have h1 := hψ.2.2.1 m n (αᵣ x d d').hom
    have h2 : ((ψ m n (x ⊙ᵣ d)).inv ⊵ᵣ d') ≫ ((ψ m n (x ⊙ᵣ d)).hom ⊵ᵣ d') = 𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft]
    have h3 := δᵣ_naturality_left (bY.functor.obj m) (δᵣ (bQ.functor.obj n) x d) d'
    have h4 := congrArg (bY.functor.obj m).map (δᵣ_associativity (bQ.functor.obj n) x d d')
    have h5 := δᵣ_associativity (bY.functor.obj m) ((bQ.functor.obj n).obj x) d d'
    have h6 : ((ψ m n x).inv ⊵ᵣ (d ⊗ d')) ≫
        (αᵣ ((R.functor.obj ((bP.functor.obj m).obj n)).obj x) d d').hom =
        (αᵣ ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x)) d d').hom ≫
          (((ψ m n x).inv ⊵ᵣ d) ⊵ᵣ d') := by
      simp
    simp only [Functor.map_comp] at h4
    change t₁₂ _ ≫ (αᵣ _ d d').hom =
      (R.functor.obj _).map (αᵣ x d d').hom ≫ t₂ _ ≫ (t₁ _ ⊵ᵣ d')
    rw [ht₁₂, ht₂, ht₁, bracketingRightLineator_hom, bracketingRightLineator_hom,
      bracketingRightLineator_hom]
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [h6, reassoc_of% h5, reassoc_of% h4, reassoc_of% h1, reassoc_of% h2, ← reassoc_of% h3]
  exact congrArg (fun s => s.app p) h

omit [BimoduleCategory B C N] [BimoduleCategory C D K] [BimoduleCategory B D Q] in
/-- A natural family of morphisms `R (p, x ⊙ᵣ 𝟙) ⟶ R (p, x) ⊙ᵣ 𝟙` with the prescribed values at
the objects `bP (m, n)` satisfies the unit law of a right lineator. -/
theorem rightLineator_unitality (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›) (x : K)
    (t : ∀ p : P, (R.functor.obj p).obj (x ⊙ᵣ 𝟙_ D) ⟶ (R.functor.obj p).obj x ⊙ᵣ 𝟙_ D)
    (htn : ∀ {p p' : P} (g : p ⟶ p'),
      (R.functor.map g).app (x ⊙ᵣ 𝟙_ D) ≫ t p' = t p ≫ ((R.functor.map g).app x ⊵ᵣ 𝟙_ D))
    (ht : ∀ (m : M) (n : N), t ((bP.functor.obj m).obj n) =
      (bracketingRightLineator ψ m n x (𝟙_ D)).hom)
    (p : P) :
    t p ≫ (ρᵣ ((R.functor.obj p).obj x)).hom = (R.functor.obj p).map (ρᵣ x).hom := by
  let a : R.functor.flip.obj (x ⊙ᵣ 𝟙_ D) ⟶ R.functor.flip.obj x :=
    { app := fun p => t p ≫ (ρᵣ ((R.functor.obj p).obj x)).hom
      naturality := fun p p' g => by
        change (R.functor.map g).app (x ⊙ᵣ 𝟙_ D) ≫ t p' ≫
            (ρᵣ ((R.functor.obj p').obj x)).hom =
          (t p ≫ (ρᵣ ((R.functor.obj p).obj x)).hom) ≫ (R.functor.map g).app x
        rw [reassoc_of% htn g]
        simp }
  have h : a = R.functor.flip.map (ρᵣ x).hom := by
    refine hP.natTrans_ext hY (R.isRightExactBilinear.2 (x ⊙ᵣ 𝟙_ D))
      (R.isRightExactBilinear.2 x) fun m n => ?_
    have h1 := hψ.2.2.1 m n (ρᵣ[D] x).hom
    have h2 := congrArg (bY.functor.obj m).map (δᵣ_unitality_hom (C := D) (bQ.functor.obj n) x)
    have h3 := δᵣ_unitality_hom (C := D) (bY.functor.obj m) ((bQ.functor.obj n).obj x)
    have h4 : ((ψ m n x).inv ⊵ᵣ 𝟙_ D) ≫
        (ρᵣ ((R.functor.obj ((bP.functor.obj m).obj n)).obj x)).hom =
        (ρᵣ ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x))).hom ≫ (ψ m n x).inv := by
      simp
    simp only [Functor.map_comp] at h2
    change t _ ≫ (ρᵣ _).hom = (R.functor.obj _).map (ρᵣ x).hom
    rw [ht, bracketingRightLineator_hom]
    simp only [Category.assoc]
    rw [h4, reassoc_of% h3, reassoc_of% h2, ← reassoc_of% h1, Iso.hom_inv_id, Category.comp_id]
  exact congrArg (fun s => s.app p) h

/-- **Right linear structures of the re-bracketing functor.**  Let `bP : M × N → P` be a
relative Deligne tensor product over `B`, and let the isomorphisms
`ψ m n x : R (bP (m, n), x) ≅ bY (m, bQ (n, x))` exhibit the `C`-balanced functor
`R : P × K → Y` as the re-bracketing functor, where `bQ : N × K → Q` and `bY : M × Q → Y` are
balanced functors of bimodule categories and the right action of `D` on the abelian category
`Y` is right exact linear. Then the functors `R (p, -) : K ⥤ Y` carry right `D`-linear
structures whose lineators are natural in `p` and, at the objects `p = bP (m, n)`, are the
lineators of `bQ (n, -)` and of `bY (m, -)` conjugated by `ψ`. -/
theorem exists_rightLinear (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hbQ : bQ.IsBimoduleBalanced B D) (hbY : bY.IsBimoduleBalanced A D)
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d)) :
    ∃ (_ : ∀ p : P, Functor.RightLinear (R.functor.obj p) D),
      (∀ {p p' : P} (f : p ⟶ p') (x : K) (d : D),
        (R.functor.map f).app (x ⊙ᵣ d) ≫ δᵣ (R.functor.obj p') x d =
          δᵣ (R.functor.obj p) x d ≫ (R.functor.map f).app x ⊵ᵣ d) ∧
      ∀ (m : M) (n : N) (x : K) (d : D),
        δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) x d ≫ (ψ m n x).hom ⊵ᵣ d =
          (ψ m n (x ⊙ᵣ d)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
            δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d := by
  choose t htn ht using fun (x : K) (d : D) =>
    hψ.exists_rightLineator hP hY hbQ hbY hYr x d
  -- the laws of the lineators
  have hr : ∀ (p : P) (x : K) (d d' : D) (f : d ⟶ d'),
      (R.functor.obj p).map (x ⊴ᵣ f) ≫ (t x d' p).hom =
        (t x d p).hom ≫ ((R.functor.obj p).obj x ⊴ᵣ f) := fun p x d d' f =>
    hψ.rightLineator_naturality_obj hP hY hYr x f (fun p => (t x d p).hom)
      (htn x d) (ht x d) (fun p => (t x d' p).hom) (htn x d') (ht x d') p
  have hl : ∀ (p : P) (x x' : K) (f : x ⟶ x') (d : D),
      (R.functor.obj p).map (f ⊵ᵣ d) ≫ (t x' d p).hom =
        (t x d p).hom ≫ ((R.functor.obj p).map f ⊵ᵣ d) := fun p x x' f d =>
    hψ.rightLineator_naturality_snd hP hY hYr f d (fun p => (t x d p).hom)
      (htn x d) (ht x d) (fun p => (t x' d p).hom) (htn x' d) (ht x' d) p
  have ha : ∀ (p : P) (x : K) (d d' : D),
      (t x (d ⊗ d') p).hom ≫ (αᵣ ((R.functor.obj p).obj x) d d').hom =
        (R.functor.obj p).map (αᵣ x d d').hom ≫ (t (x ⊙ᵣ d) d' p).hom ≫
          ((t x d p).hom ⊵ᵣ d') := fun p x d d' =>
    hψ.rightLineator_associativity hP hY hYr x d d' (fun p => (t x d p).hom)
      (htn x d) (ht x d) (fun p => (t (x ⊙ᵣ d) d' p).hom) (htn (x ⊙ᵣ d) d')
      (ht (x ⊙ᵣ d) d') (fun p => (t x (d ⊗ d') p).hom) (htn x (d ⊗ d')) (ht x (d ⊗ d')) p
  have hu : ∀ (p : P) (x : K),
      (t x (𝟙_ D) p).hom ≫ (ρᵣ[D] ((R.functor.obj p).obj x)).hom =
        (R.functor.obj p).map (ρᵣ[D] x).hom := fun p x =>
    hψ.rightLineator_unitality hP hY x (fun p => (t x (𝟙_ D) p).hom)
      (htn x (𝟙_ D)) (ht x (𝟙_ D)) p
  have hu' : ∀ (p : P) (x : K),
      (R.functor.obj p).map (ρᵣ[D] x).inv ≫ (t x (𝟙_ D) p).hom =
        (ρᵣ[D] ((R.functor.obj p).obj x)).inv := fun p x => by
    rw [← cancel_mono (ρᵣ[D] ((R.functor.obj p).obj x)).hom, Category.assoc, hu,
      ← Functor.map_comp, Iso.inv_hom_id, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  -- the laws of the inverse lineators
  have hr_inv : ∀ (p : P) (x : K) (d d' : D) (f : d ⟶ d'),
      ((R.functor.obj p).obj x ⊴ᵣ f) ≫ (t x d' p).inv =
        (t x d p).inv ≫ (R.functor.obj p).map (x ⊴ᵣ f) := fun p x d d' f => by
    rw [Iso.comp_inv_eq, Category.assoc, hr, Iso.inv_hom_id_assoc]
  have hl_inv : ∀ (p : P) (x x' : K) (f : x ⟶ x') (d : D),
      ((R.functor.obj p).map f ⊵ᵣ d) ≫ (t x' d p).inv =
        (t x d p).inv ≫ (R.functor.obj p).map (f ⊵ᵣ d) := fun p x x' f d => by
    rw [Iso.comp_inv_eq, Category.assoc, hl, Iso.inv_hom_id_assoc]
  have ha_inv : ∀ (p : P) (x : K) (d d' : D),
      (t x (d ⊗ d') p).inv ≫ (R.functor.obj p).map (αᵣ x d d').hom =
        (αᵣ ((R.functor.obj p).obj x) d d').hom ≫ ((t x d p).inv ⊵ᵣ d') ≫
          (t (x ⊙ᵣ d) d' p).inv := fun p x d d' => by
    have e : ((t x d p).hom ⊵ᵣ d') ≫ ((t x d p).inv ⊵ᵣ d') = 𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
        MonoidalRightAction.id_actionHomLeft]
    rw [Iso.inv_comp_eq, reassoc_of% ha p x d d', reassoc_of% e, Iso.hom_inv_id,
      Category.comp_id]
  have hu_inv : ∀ (p : P) (x : K),
      (t x (𝟙_ D) p).inv ≫ (R.functor.obj p).map (ρᵣ[D] x).hom =
        (ρᵣ[D] ((R.functor.obj p).obj x)).hom := fun p x => by
    rw [← hu, Iso.inv_hom_id_assoc]
  let l : ∀ p : P, Functor.LaxRightLinear (R.functor.obj p) D := fun p => by
    refine ⟨fun x d => (t x d p).inv, ?_, ?_, ?_, ?_⟩
    all_goals intros
    all_goals first
      | exact hr_inv p ..
      | exact hl_inv p ..
      | exact ha_inv p ..
      | exact hu_inv p ..
      | exact (hu_inv p ..).symm
  let o : ∀ p : P, Functor.OplaxRightLinear (R.functor.obj p) D := fun p => by
    refine ⟨fun x d => (t x d p).hom, ?_, ?_, ?_, ?_⟩
    all_goals intros
    all_goals first
      | exact hr p ..
      | exact hl p ..
      | exact ha p ..
      | exact hu' p ..
      | exact (hu' p ..).symm
      | exact hu p ..
      | exact (hu p ..).symm
  let s : ∀ p : P, Functor.RightLinear (R.functor.obj p) D := fun p =>
    ⟨fun x d => (t x d p).inv_hom_id, fun x d => (t x d p).hom_inv_id⟩
  refine ⟨s, fun f x d => htn x d f, fun m n x d => ?_⟩
  change (t x d ((bP.functor.obj m).obj n)).hom ≫ ((ψ m n x).hom ⊵ᵣ d) = _
  rw [ht, bracketingRightLineator_hom]
  simp only [Category.assoc]
  rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
    MonoidalRightAction.id_actionHomLeft, Category.comp_id]

end IsRightBracketing

end TensorCat
