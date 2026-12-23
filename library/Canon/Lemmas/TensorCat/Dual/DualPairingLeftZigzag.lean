/-
The zigzag composite on the left adjoint of a dual pairing of finite bimodule categories.
-/
import Canon.Lemmas.TensorCat.Dual.AdjointComparison
import Canon.Lemmas.TensorCat.Dual.AssociatorColax
import Canon.Lemmas.TensorCat.Dual.AssociatorComp
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence
import Canon.Lemmas.TensorCat.Dual.BalancedAdjunction
import Canon.Lemmas.TensorCat.Dual.CompositeExistence
import Canon.Lemmas.TensorCat.Dual.DualPairing
import Canon.Lemmas.TensorCat.Dual.ZigzagIso
import Canon.Lemmas.TensorCat.InducedFunctorExistence

/-!
# The first zigzag identity of a dual pairing

Let `D` be a dual pairing between finite bimodule categories `M`, from `A` to `B`, and `N`,
from `B` to `A` (`TensorCat.FinBimodCat.DualPairing`), with composites `GF = N ⊠ M` and
`FG = M ⊠ N`. The pairings of `D` induce 2-morphisms `ε : FG ⟶ A`, with
`ε (m ⊠ n) ≅ hom (m, n)`, and `π : GF ⟶ B`, with `π (n ⊠ m) ≅ cohom (n, m)`. If `π` has a
right adjoint `η : B ⟶ GF`, then the zigzag composite

`N ≃ B ⊠ N ⟶ GF ⊠ N ≃ N ⊠ FG ⟶ N ⊠ A ≃ N`

of `η` and `ε` is isomorphic to the identity of `N`: this is the first of the two zigzag
identities of an adjunction `N ⊣ M` with unit `η` and counit `ε`.

The proof compares the second half `Q` of the zigzag with the 2-morphism `q₁` induced by `π`:
the comparison `coassoc` of the pairing is a 3-morphism `Q ⟶ q₁`, and by
`TensorCat.FinBimodCat.Composite.nonempty_comp_iso_id_of_leftUnit` it suffices to show that
for every object `g` of `N` and every `b` the composite `Q (η b ⊠ g) ⟶ π (η b) ⊙ₗ g ⟶ b ⊙ₗ g`
is invertible. For fixed `g` the functor `z ↦ Q (z ⊠ g)` is right adjoint to `n ↦ n ⊠ rep g`
(`TensorCat.IsRelativeDeligneProduct.exists_adjunction_flip_obj`), the functor `b ↦ b ⊙ₗ g`
is right adjoint to `n ↦ π (n ⊠ rep g) ≅ cohom (n, rep g)`, and the two units correspond, so
the claim is `CategoryTheory.Adjunction.isIso_app_comp_map_counit`.

* `TensorCat.FinBimodCat.DualPairing.exists_left_zigzag`: the statement above.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensorLemmas (IsBalancedComparison)

universe u

namespace FinBimodCat

variable {k : Type u} [Field k] {A B : FinTensorCat.{u, u, u + 1} k}
  {M : FinBimodCat k A B} {N : FinBimodCat k B A}

/-- The first zigzag identity of a dual pairing. Let `D` be a dual pairing between `M` and
`N`, let `ε : FG ⟶ A` be a 2-morphism out of the composite `FG = M ⊠ N` with isomorphisms
`eε m n : ε (m ⊠ n) ≅ hom (m, n)` and `π : GF ⟶ B` one out of the composite `GF = N ⊠ M` with
isomorphisms `eπ n m : π (n ⊠ m) ≅ cohom (n, m)`, both natural and compatible with the
balancings and with the lineators, and let `η : B ⟶ GF` be right adjoint to `π`. Then there
are composites `X = GF ⊠ N` and `Y = N ⊠ FG`, a 2-morphism `h₁ : N ⟶ X` induced by `η` and
the identity of `N`, an associator `a : X ⟶ Y` and a 2-morphism `h₂ : Y ⟶ N` induced by the
identity of `N` and `ε`, such that `h₁ ≫ a ≫ h₂` is isomorphic to the identity of `N`. -/
theorem DualPairing.exists_left_zigzag (D : DualPairing M N) {GF : FinBimodCat k B B}
    (cGF : Composite N M GF) {FG : FinBimodCat k A A} (cFG : Composite M N FG)
    {ε : FG ⟶ regular A}
    {eε : ∀ (m : M.carrier) (n : N.carrier),
      ε.toFunctor.obj ((cFG.functor.functor.obj m).obj n) ≅ (D.hom.functor.obj m).obj n}
    (hε : IsBalancedComparison cFG.functor D.hom ε.toFunctor eε)
    (hεl : ∀ (a : A.carrier) (m : M.carrier) (n : N.carrier),
      ε.toFunctor.map (δₗ (cFG.functor.functor.flip.obj n) a m) ≫
          δₗ ε.toFunctor a ((cFG.functor.functor.obj m).obj n) ≫ (a ⊴ₗ (eε m n).hom) =
        (eε (a ⊙ₗ m) n).hom ≫ δₗ (D.hom.functor.flip.obj n) a m)
    (hεr : ∀ (m : M.carrier) (n : N.carrier) (a : A.carrier),
      ε.toFunctor.map (δᵣ (cFG.functor.functor.obj m) n a) ≫
          δᵣ ε.toFunctor ((cFG.functor.functor.obj m).obj n) a ≫ ((eε m n).hom ⊵ᵣ a) =
        (eε m (n ⊙ᵣ a)).hom ≫ δᵣ (D.hom.functor.obj m) n a)
    {π : GF ⟶ regular B}
    {eπ : ∀ (n : N.carrier) (m : M.carrier),
      π.toFunctor.obj ((cGF.functor.functor.obj n).obj m) ≅ (D.cohom.functor.obj n).obj m}
    (hπ : IsBalancedComparison cGF.functor D.cohom π.toFunctor eπ)
    (hπl : ∀ (b : B.carrier) (n : N.carrier) (m : M.carrier),
      π.toFunctor.map (δₗ (cGF.functor.functor.flip.obj m) b n) ≫
          δₗ π.toFunctor b ((cGF.functor.functor.obj n).obj m) ≫ (b ⊴ₗ (eπ n m).hom) =
        (eπ (b ⊙ₗ n) m).hom ≫ δₗ (D.cohom.functor.flip.obj m) b n)
    (hπr : ∀ (n : N.carrier) (m : M.carrier) (b : B.carrier),
      π.toFunctor.map (δᵣ (cGF.functor.functor.obj n) m b) ≫
          δᵣ π.toFunctor ((cGF.functor.functor.obj n).obj m) b ≫ ((eπ n m).hom ⊵ᵣ b) =
        (eπ n (m ⊙ᵣ b)).hom ≫ δᵣ (D.cohom.functor.obj n) m b)
    {η : regular B ⟶ GF} (adj : Bicategory.Adjunction π η) :
    ∃ (X Y : FinBimodCat k B A) (cX : Composite GF N X) (cY : Composite N FG Y)
      (h₁ : N ⟶ X) (a : X ⟶ Y) (h₂ : Y ⟶ N),
      (Composite.leftUnit N).IsInduced cX η (𝟙 N) h₁ ∧
        Composite.IsAssociator cGF cX cFG cY a ∧
          cY.IsInduced (Composite.rightUnit N) (𝟙 N) ε h₂ ∧ Nonempty (h₁ ≫ a ≫ h₂ ≅ 𝟙 N) := by
  obtain ⟨X, ⟨cX⟩⟩ := FinBimodCat.exists_composite GF N
  obtain ⟨Y, ⟨cY⟩⟩ := FinBimodCat.exists_composite N FG
  obtain ⟨h₁, e₁, he₁⟩ := (Composite.leftUnit N).isRelativeDeligneProduct.exists_isInducedFunctor
    X.isFiniteAbelian.abelian (Composite.leftUnit N).isBimoduleBalanced cX.isBimoduleBalanced
    (fun a => N.leftAction_bilinear.1 a) (fun x => N.rightAction_bilinear.1 x)
    (fun a => X.leftAction_bilinear.1 a) (fun x => X.rightAction_bilinear.1 x) η (𝟙 N)
  obtain ⟨a, a', ha, -, -⟩ := Composite.exists_isAssociator cGF cX cFG cY
  obtain ⟨h₂, e₂, he₂⟩ := cY.isRelativeDeligneProduct.exists_isInducedFunctor
    N.isFiniteAbelian.abelian cY.isBimoduleBalanced (Composite.rightUnit N).isBimoduleBalanced
    (fun a => Y.leftAction_bilinear.1 a) (fun x => Y.rightAction_bilinear.1 x)
    (fun a => N.leftAction_bilinear.1 a) (fun x => N.rightAction_bilinear.1 x) (𝟙 N) ε
  obtain ⟨q₁, eq₁, heq₁⟩ := cX.isRelativeDeligneProduct.exists_isInducedFunctor
    N.isFiniteAbelian.abelian cX.isBimoduleBalanced (Composite.leftUnit N).isBimoduleBalanced
    (fun a => X.leftAction_bilinear.1 a) (fun x => X.rightAction_bilinear.1 x)
    (fun a => N.leftAction_bilinear.1 a) (fun x => N.rightAction_bilinear.1 x) π (𝟙 N)
  obtain ⟨ea, hea⟩ := IsAssociator.exists_isAssociatorIso ha
  obtain ⟨ζ, hζ⟩ : ∃ ζ, IsAssociatorIso cGF.functor cX.functor D.hom
      (Composite.rightUnit N).functor (a.comp h₂) ζ :=
    ⟨_, IsAssociatorIso.comp hea (Composite.rightUnit N).isBimoduleBalanced hε hεl hεr he₂⟩
  obtain ⟨τ, hτ⟩ := IsAssociatorIso.exists_hom_of_isColaxAssociator hζ
    cGF.isRelativeDeligneProduct cX.isRelativeDeligneProduct N.isFiniteAbelian.abelian
    (fun γ => GF.rightAction_bilinear.1 γ) (fun α => X.leftAction_bilinear.1 α)
    (fun d => X.rightAction_bilinear.1 d) (fun α => N.leftAction_bilinear.1 α)
    (fun d => N.rightAction_bilinear.1 d) hπ hπl hπr heq₁ D.isColaxAssociator_coassoc
    (hX₂ := (Composite.leftUnit N).isBimoduleBalanced)
  refine ⟨X, Y, cX, cY, h₁, a, h₂, ⟨e₁, he₁⟩, ha, ⟨e₂, he₂⟩,
    Composite.nonempty_comp_iso_id_of_leftUnit cX adj he₁ heq₁ (Q := a ≫ h₂) τ ?_⟩
  intro b g
  have hΨ : IsRightExactLinear k (cX.functor.functor.flip.obj g ⋙ (a ≫ h₂).toFunctor) :=
    (cX.functor.isRightExactBilinear.2 g).comp (a ≫ h₂).isRightExactLinear
  let H : M.carrier ⥤ A.carrier := D.hom.functor.flip.obj g
  let iH : Functor.LeftLinear H A.carrier := D.homLeftLinear g
  have hζn : ∀ {n n' : N.carrier} {y y' : M.carrier} (f : n ⟶ n') (v : y ⟶ y'),
      (cX.functor.functor.flip.obj g ⋙ (a ≫ h₂).toFunctor).map
          ((cGF.functor.functor.map f).app y ≫ (cGF.functor.functor.obj n').map v) ≫
        (ζ n' y' g).hom = (ζ n y g).hom ≫ (f ⊵ᵣ H.obj y) ≫ (n' ⊴ᵣ H.map v) := by
    intro n n' y y' f v
    have h := hζ.1 f v (𝟙 g)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  have hζb : ∀ (n : N.carrier) (α : A.carrier) (y : M.carrier),
      (cX.functor.functor.flip.obj g ⋙ (a ≫ h₂).toFunctor).map
          (cGF.functor.balancing n α y).hom ≫ (ζ n (α ⊙ₗ y) g).hom ≫ (n ⊴ᵣ δₗ H α y) =
        (ζ (n ⊙ᵣ α) y g).hom ≫ (αᵣ n α (H.obj y)).inv := by
    intro n α y
    exact hζ.2.1 n α y g
  obtain ⟨adjA, hadjA⟩ := cGF.isRelativeDeligneProduct.exists_adjunction_flip_obj
    GF.isFiniteAbelian.abelian N.isFiniteAbelian.abelian hΨ (H := H)
    (x₀ := D.rep g) (D.homAdj g) (fun a y => D.homAdj_counit g a y)
    (fun n y => ζ n y g) hζn hζb
  let adjπ : π.toFunctor ⊣ η.toFunctor :=
    { unit := adj.unit.1
      counit := adj.counit.1
      left_triangle_components := fun z => adjunction_left_triangle_app adj z
      right_triangle_components := fun b => adjunction_right_triangle_app adj b }
  let isoP : D.cohom.functor.flip.obj (D.rep g) ≅
      cGF.functor.functor.flip.obj (D.rep g) ⋙ π.toFunctor :=
    NatIso.ofComponents (fun n => (eπ n (D.rep g)).symm) (by
      intro n n' f
      have h := hπ.1 f (D.rep g)
      change (D.cohom.functor.map f).app (D.rep g) ≫ (eπ n' (D.rep g)).inv =
        (eπ n (D.rep g)).inv ≫ π.toFunctor.map ((cGF.functor.functor.map f).app (D.rep g))
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact h.symm)
  let adjP := (D.cohomAdj g).ofNatIsoLeft isoP
  let σ : cX.functor.functor.flip.obj g ⋙ (a ≫ h₂).toFunctor ⟶
      π.toFunctor ⋙ (Composite.leftUnit N).functor.functor.flip.obj g :=
    { app := fun z => τ.1.app ((cX.functor.functor.obj z).obj g) ≫ (eq₁ z g).hom
      naturality := by
        intro z z' f
        have h1 := τ.1.naturality ((cX.functor.functor.map f).app g)
        have h2 := heq₁.1 f (𝟙 g)
        simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h2
        change (BimoduleFunctor.comp a h₂).toFunctor.map ((cX.functor.functor.map f).app g) ≫
            τ.1.app ((cX.functor.functor.obj z').obj g) ≫ (eq₁ z' g).hom =
          (τ.1.app ((cX.functor.functor.obj z).obj g) ≫ (eq₁ z g).hom) ≫
            ((Composite.leftUnit N).functor.functor.map (π.toFunctor.map f)).app g
        rw [reassoc_of% h1, h2]
        exact (Category.assoc _ _ _).symm }
  have hσ : ∀ n : N.carrier,
      adjA.unit.app n ≫ σ.app ((cGF.functor.functor.flip.obj (D.rep g)).obj n) =
        adjP.unit.app n := by
    intro n
    rw [hadjA]
    have h3 := hτ n (D.rep g) g
    have h4 := D.cohomAdj_unit g n
    change (_ ≫ _ ≫ (ζ n (D.rep g) g).inv) ≫ τ.1.app _ ≫ (eq₁ _ g).hom =
      (D.cohomAdj g).unit.app n ≫
        ((Composite.leftUnit N).functor.functor.flip.obj g).map ((eπ n (D.rep g)).inv)
    rw [h3, h4]
    have aux : ∀ {x₁ x₂ x₃ x₄ x₅ x₆ x₇ : N.carrier} (r : x₁ ⟶ x₂) (c : x₂ ⟶ x₃) (ζ : x₄ ≅ x₃)
        (co : x₃ ⟶ x₅) (L : x₅ ⟶ x₆) (e : x₇ ≅ x₆),
        (r ≫ c ≫ ζ.inv) ≫ (ζ.hom ≫ co ≫ L ≫ e.inv) ≫ e.hom = (r ≫ c ≫ co) ≫ L := by
      intros
      simp
    exact aux _ _ _ _ _ _
  have key := Adjunction.isIso_app_comp_map_counit adjπ adjA adjP σ hσ b
  have e : τ.1.app ((cX.functor.functor.obj (η.toFunctor.obj b)).obj g) ≫
        (eq₁ (η.toFunctor.obj b) g).hom ≫
          ((Composite.leftUnit N).functor.functor.map (adj.counit.1.app b)).app g =
      σ.app (η.toFunctor.obj b) ≫
        ((Composite.leftUnit N).functor.functor.flip.obj g).map (adjπ.counit.app b) :=
    (Category.assoc _ _ _).symm
  exact (congrArg IsIso e).mpr key

end FinBimodCat

end TensorCat
