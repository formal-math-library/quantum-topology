/-
The zigzag composite on the right adjoint of a dual pairing of finite bimodule categories.
-/
import Canon.Lemmas.TensorCat.Dual.AdjointComparison
import Canon.Lemmas.TensorCat.Dual.AdjunctionSwap
import Canon.Lemmas.TensorCat.Dual.AssociatorComp
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence
import Canon.Lemmas.TensorCat.Dual.AssociatorLax
import Canon.Lemmas.TensorCat.Dual.BalancedAdjunctionRight
import Canon.Lemmas.TensorCat.Dual.CompositeExistence
import Canon.Lemmas.TensorCat.Dual.DualPairing
import Canon.Lemmas.TensorCat.Dual.InducedComparisonHom
import Canon.Lemmas.TensorCat.Dual.ZigzagIso
import Canon.Lemmas.TensorCat.InducedFunctorExistence

/-!
# The second zigzag identity of a dual pairing

Let `D` be a dual pairing between finite bimodule categories `M`, from `A` to `B`, and `N`,
from `B` to `A` (`TensorCat.FinBimodCat.DualPairing`), with composites `GF = N ⊠ M` and
`FG = M ⊠ N`, and let `ε : FG ⟶ A`, with `ε (m ⊠ n) ≅ hom (m, n)`, and `π : GF ⟶ B`, with
`π (n ⊠ m) ≅ cohom (n, m)`, be the 2-morphisms induced by the pairings of `D`. If `π` has a
right adjoint `η : B ⟶ GF`, then the zigzag composite

`M ≃ M ⊠ B ⟶ M ⊠ GF ≃ FG ⊠ M ⟶ A ⊠ M ≃ M`

of `η` and `ε` is isomorphic to the identity of `M`: this is the second of the two zigzag
identities of an adjunction `N ⊣ M` with unit `η` and counit `ε`.

The proof is the mirror image of that of the first zigzag identity
(`TensorCat.FinBimodCat.DualPairing.exists_left_zigzag`), with one more step, since here
the associativity equivalence `a : FG ⊠ M ⟶ M ⊠ GF` is used backwards. The comparison `assoc`
of the pairing is a 3-morphism `h₂ ⟶ a ≫ q₁` from the 2-morphism `h₂` induced by `ε` to the
associator followed by the 2-morphism `q₁` induced by `π`; composing with an inverse `a'` of
`a`, chosen together with unit and counit isomorphisms that satisfy a triangle identity,
gives a 3-morphism `a' ≫ h₂ ⟶ q₁`. By
`TensorCat.FinBimodCat.Composite.nonempty_comp_iso_id_of_rightUnit` it suffices to show that
for every object `m` of `M` and every `b` the composite
`(a' ≫ h₂) (m ⊠ η b) ⟶ m ⊙ᵣ π (η b) ⟶ m ⊙ᵣ b` is invertible. For fixed `m` the functor
`z ↦ (a' ≫ h₂) (m ⊠ z)` is right adjoint to `m' ↦ corep m ⊠ m'`
(`TensorCat.IsRelativeDeligneProduct.exists_adjunction_obj`), the functor `b ↦ m ⊙ᵣ b` is
right adjoint to `m' ↦ π (corep m ⊠ m') ≅ cohom (corep m, m')`, and the two units
correspond, so the claim is `CategoryTheory.Adjunction.isIso_app_comp_map_counit`.

* `TensorCat.FinBimodCat.DualPairing.exists_right_zigzag`: the statement above.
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

/-- The second zigzag identity of a dual pairing. Let `D` be a dual pairing between `M` and
`N`, let `ε : FG ⟶ A` be a 2-morphism out of the composite `FG = M ⊠ N` with isomorphisms
`eε m n : ε (m ⊠ n) ≅ hom (m, n)` and `π : GF ⟶ B` one out of the composite `GF = N ⊠ M` with
isomorphisms `eπ n m : π (n ⊠ m) ≅ cohom (n, m)`, both natural and compatible with the
balancings and with the lineators, and let `η : B ⟶ GF` be right adjoint to `π`. Then there
are composites `X = M ⊠ GF` and `Y = FG ⊠ M`, a 2-morphism `h₁ : M ⟶ X` induced by the
identity of `M` and `η`, an associator `a : Y ⟶ X` with an inverse `a' : X ⟶ Y` up to
isomorphism and a 2-morphism `h₂ : Y ⟶ M` induced by `ε` and the identity of `M`, such that
`h₁ ≫ a' ≫ h₂` is isomorphic to the identity of `M`. -/
theorem DualPairing.exists_right_zigzag (D : DualPairing M N) {GF : FinBimodCat k B B}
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
    ∃ (X Y : FinBimodCat k A B) (cX : Composite M GF X) (cY : Composite FG M Y)
      (h₁ : M ⟶ X) (a : Y ⟶ X) (a' : X ⟶ Y) (h₂ : Y ⟶ M),
      (Composite.rightUnit M).IsInduced cX (𝟙 M) η h₁ ∧
        Composite.IsAssociator cFG cY cGF cX a ∧
          Nonempty (a' ≫ a ≅ 𝟙 X) ∧ Nonempty (a ≫ a' ≅ 𝟙 Y) ∧
            cY.IsInduced (Composite.leftUnit M) ε (𝟙 M) h₂ ∧
              Nonempty (h₁ ≫ a' ≫ h₂ ≅ 𝟙 M) := by
  obtain ⟨X, ⟨cX⟩⟩ := FinBimodCat.exists_composite M GF
  obtain ⟨Y, ⟨cY⟩⟩ := FinBimodCat.exists_composite FG M
  obtain ⟨h₁, e₁, he₁⟩ :=
    (Composite.rightUnit M).isRelativeDeligneProduct.exists_isInducedFunctor
      X.isFiniteAbelian.abelian (Composite.rightUnit M).isBimoduleBalanced
      cX.isBimoduleBalanced
      (fun a => M.leftAction_bilinear.1 a) (fun x => M.rightAction_bilinear.1 x)
      (fun a => X.leftAction_bilinear.1 a) (fun x => X.rightAction_bilinear.1 x) (𝟙 M) η
  obtain ⟨a, a', ha, ⟨ι'⟩, ⟨ι⟩⟩ := Composite.exists_isAssociator cFG cY cGF cX
  obtain ⟨h₂, e₂, he₂⟩ := cY.isRelativeDeligneProduct.exists_isInducedFunctor
    M.isFiniteAbelian.abelian cY.isBimoduleBalanced (Composite.leftUnit M).isBimoduleBalanced
    (fun a => Y.leftAction_bilinear.1 a) (fun x => Y.rightAction_bilinear.1 x)
    (fun a => M.leftAction_bilinear.1 a) (fun x => M.rightAction_bilinear.1 x) ε (𝟙 M)
  obtain ⟨q₁, eq₁, heq₁⟩ := cX.isRelativeDeligneProduct.exists_isInducedFunctor
    M.isFiniteAbelian.abelian cX.isBimoduleBalanced (Composite.rightUnit M).isBimoduleBalanced
    (fun a => X.leftAction_bilinear.1 a) (fun x => X.rightAction_bilinear.1 x)
    (fun a => M.leftAction_bilinear.1 a) (fun x => M.rightAction_bilinear.1 x) (𝟙 M) π
  obtain ⟨ea, hea⟩ := IsAssociator.exists_isAssociatorIso ha
  obtain ⟨ψ, hψdef, hψ⟩ : ∃ ψ, (∀ m n y, ψ m n y =
        q₁.toFunctor.mapIso (ea m n y) ≪≫ eq₁ m ((cGF.functor.functor.obj n).obj y) ≪≫
          ((Composite.rightUnit M).functor.functor.obj m).mapIso (eπ n y)) ∧
      IsAssociatorIso cFG.functor cY.functor D.cohom (Composite.rightUnit M).functor
        (a.comp q₁) ψ :=
    ⟨_, fun _ _ _ => rfl,
      IsAssociatorIso.comp hea (Composite.rightUnit M).isBimoduleBalanced hπ hπl hπr heq₁⟩
  obtain ⟨τ'', hτ''⟩ := IsAssociatorIso.exists_hom_of_isLaxAssociator hψ
    cFG.isRelativeDeligneProduct cY.isRelativeDeligneProduct M.isFiniteAbelian.abelian
    (fun γ => FG.rightAction_bilinear.1 γ) (fun α => Y.leftAction_bilinear.1 α)
    (fun d => Y.rightAction_bilinear.1 d) (fun α => M.leftAction_bilinear.1 α)
    (fun d => M.rightAction_bilinear.1 d) hε hεl hεr he₂ D.isLaxAssociator_assoc
    (hX₂ := (Composite.leftUnit M).isBimoduleBalanced)
  let adjE : Bicategory.Adjunction a a' := Bicategory.adjunctionOfIso ι'.symm ι
  let κ : a' ≫ a ≅ 𝟙 X := Bicategory.adjointifyCounit ι'.symm ι
  let q₁' : X ⟶ M := q₁
  let h₂' : Y ⟶ M := h₂
  let τ₀ : h₂' ⟶ a ≫ q₁' := τ''
  let τ' : a' ≫ h₂' ⟶ q₁' :=
    Bicategory.whiskerLeft a' τ₀ ≫ (Bicategory.associator a' a q₁').inv ≫
      Bicategory.whiskerRight κ.hom q₁' ≫ (Bicategory.leftUnitor q₁').hom
  have hτ' : ∀ x : X.carrier, τ'.1.app x =
      τ''.1.app (a'.toFunctor.obj x) ≫ q₁.toFunctor.map (κ.hom.1.app x) := by
    intro x
    simp only [comp₂_val_app, whiskerLeft_val_app, associator_inv_val_app, whiskerRight_val_app,
      leftUnitor_hom_val_app, BimoduleFunctor.comp_obj, τ']
    erw [Category.id_comp, Category.comp_id]
    rfl
  refine ⟨X, Y, cX, cY, h₁, a, a', h₂, ⟨e₁, he₁⟩, ha, ⟨ι⟩, ⟨ι'⟩, ⟨e₂, he₂⟩,
    Composite.nonempty_comp_iso_id_of_rightUnit cX adj he₁ heq₁ (Q := a' ≫ h₂) τ' ?_⟩
  intro m b
  -- the inverse equivalence on objects, in clean form
  let ιh : ∀ y : Y.carrier, a'.toFunctor.obj (a.toFunctor.obj y) ⟶ y := fun y => ι'.hom.1.app y
  let ιi : ∀ y : Y.carrier, y ⟶ a'.toFunctor.obj (a.toFunctor.obj y) := fun y => ι'.inv.1.app y
  have hι1 : ∀ y : Y.carrier, ιh y ≫ ιi y = 𝟙 _ := fun y =>
    congrArg (fun t => t.1.app y) ι'.hom_inv_id
  have hι2 : ∀ y : Y.carrier, ιi y ≫ ιh y = 𝟙 _ := fun y =>
    congrArg (fun t => t.1.app y) ι'.inv_hom_id
  have hιn : ∀ {y y' : Y.carrier} (V : y ⟶ y'),
      a'.toFunctor.map (a.toFunctor.map V) ≫ ιh y' = ιh y ≫ V := fun V =>
    ι'.hom.1.naturality V
  let κh : ∀ x : X.carrier, a.toFunctor.obj (a'.toFunctor.obj x) ⟶ x := fun x => κ.hom.1.app x
  have hκn : ∀ {x x' : X.carrier} (U : x ⟶ x'),
      a.toFunctor.map (a'.toFunctor.map U) ≫ κh x' = κh x ≫ U := fun U =>
    κ.hom.1.naturality U
  have hκt : ∀ y : Y.carrier, a.toFunctor.map (ιi y) ≫ κh (a.toFunctor.obj y) = 𝟙 _ := fun y =>
    adjunction_left_triangle_app adjE y
  let w : ∀ (n : N.carrier) (y : M.carrier),
      a'.toFunctor.obj ((cX.functor.functor.obj m).obj ((cGF.functor.functor.obj n).obj y)) ≅
        (cY.functor.functor.obj ((cFG.functor.functor.obj m).obj n)).obj y :=
    fun n y => a'.toFunctor.mapIso (ea m n y).symm ≪≫ ⟨ιh _, ιi _, hι1 _, hι2 _⟩
  have hw : ∀ {n n' : N.carrier} {y y' : M.carrier}
      (U : (cGF.functor.functor.obj n).obj y ⟶ (cGF.functor.functor.obj n').obj y')
      (V : (cY.functor.functor.obj ((cFG.functor.functor.obj m).obj n)).obj y ⟶
        (cY.functor.functor.obj ((cFG.functor.functor.obj m).obj n')).obj y'),
      a.toFunctor.map V ≫ (ea m n' y').hom =
          (ea m n y).hom ≫ (cX.functor.functor.obj m).map U →
        a'.toFunctor.map ((cX.functor.functor.obj m).map U) ≫ (w n' y').hom =
          (w n y).hom ≫ V := by
    intro n n' y y' U V h
    have h1 : (cX.functor.functor.obj m).map U ≫ (ea m n' y').inv =
        (ea m n y).inv ≫ a.toFunctor.map V := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact h.symm
    simp only [w, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [← Functor.map_comp_assoc, h1, Functor.map_comp_assoc, hιn]
  have hwκ : ∀ (n : N.carrier) (y : M.carrier),
      a.toFunctor.map (w n y).inv ≫ κh _ = (ea m n y).hom := by
    intro n y
    simp only [w, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Functor.map_comp,
      Category.assoc]
    rw [hκn, reassoc_of% hκt, ]
  let H : N.carrier ⥤ A.carrier := D.hom.functor.obj m
  let iH : Functor.RightLinear H A.carrier := D.homRightLinear m
  let ξ : ∀ (n : N.carrier) (y : M.carrier),
      h₂.toFunctor.obj ((cY.functor.functor.obj ((cFG.functor.functor.obj m).obj n)).obj y) ≅
        H.obj n ⊙ₗ y :=
    fun n y => e₂ ((cFG.functor.functor.obj m).obj n) y ≪≫
      ((Composite.leftUnit M).functor.functor.flip.obj y).mapIso (eε m n)
  have hξ1 : ∀ {n n' : N.carrier} {y y' : M.carrier} (f : n ⟶ n') (v : y ⟶ y'),
      h₂.toFunctor.map ((cY.functor.functor.map ((cFG.functor.functor.obj m).map f)).app y ≫
          (cY.functor.functor.obj ((cFG.functor.functor.obj m).obj n')).map v) ≫
        (ξ n' y').hom = (ξ n y).hom ≫ (H.map f ⊵ₗ y) ≫ (H.obj n' ⊴ₗ v) :=
    fun f v => (IsInducedFunctorIso.map_comp_comparison_hom hε he₂ m f v).trans
      (Category.assoc _ _ _).symm
  have hξ2 : ∀ (n : N.carrier) (α : A.carrier) (y : M.carrier),
      h₂.toFunctor.map ((cY.functor.functor.map (δᵣ (cFG.functor.functor.obj m) n α)).app y ≫
          (cY.functor.balancing ((cFG.functor.functor.obj m).obj n) α y).hom) ≫
        (ξ n (α ⊙ₗ y)).hom = (ξ (n ⊙ᵣ α) y).hom ≫ (δᵣ H n α ⊵ₗ y) ≫ (αₗ (H.obj n) α y).hom :=
    fun n α y => (IsInducedFunctorIso.map_balancing_comp_comparison_hom hεr he₂ m n α y).trans
      (Category.assoc _ _ _).symm
  have aux : ∀ {c₁ c₂ c₃ c₄ : Y.carrier} {d₁ d₂ : M.carrier} (p : c₁ ⟶ c₂) (q : c₂ ⟶ c₄)
      (r : c₁ ⟶ c₃) (s : c₃ ⟶ c₄) (_ : p ≫ q = r ≫ s) (x : h₂.toFunctor.obj c₄ ⟶ d₁)
      (y : h₂.toFunctor.obj c₃ ⟶ d₂) (z : d₂ ⟶ d₁) (_ : h₂.toFunctor.map s ≫ x = y ≫ z),
      h₂.toFunctor.map p ≫ h₂.toFunctor.map q ≫ x = (h₂.toFunctor.map r ≫ y) ≫ z := by
    intro c₁ c₂ c₃ c₄ d₁ d₂ p q r s hpq x y z h
    rw [← Functor.map_comp_assoc, hpq, Functor.map_comp_assoc, h, Category.assoc]
  let ζ : ∀ (n : N.carrier) (y : M.carrier),
      (cX.functor.functor.obj m ⋙ (a' ≫ h₂').toFunctor).obj
          ((cGF.functor.functor.obj n).obj y) ≅ H.obj n ⊙ₗ y :=
    fun n y => h₂.toFunctor.mapIso (w n y) ≪≫ ξ n y
  have hζn : ∀ {n n' : N.carrier} {y y' : M.carrier} (f : n ⟶ n') (v : y ⟶ y'),
      (cX.functor.functor.obj m ⋙ (a' ≫ h₂').toFunctor).map
          ((cGF.functor.functor.map f).app y ≫ (cGF.functor.functor.obj n').map v) ≫
        (ζ n' y').hom = (ζ n y).hom ≫ (H.map f ⊵ₗ y) ≫ (H.obj n' ⊴ₗ v) := by
    intro n n' y y' f v
    have h1 := hea.1 (𝟙 m) f v
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h1
    exact aux _ _ _ _ (hw _ _ h1) _ _ _ (hξ1 f v)
  have hζb : ∀ (n : N.carrier) (α : A.carrier) (y : M.carrier),
      (cX.functor.functor.obj m ⋙ (a' ≫ h₂').toFunctor).map
          (cGF.functor.balancing n α y).hom ≫ (ζ n (α ⊙ₗ y)).hom =
        (ζ (n ⊙ᵣ α) y).hom ≫ (δᵣ H n α ⊵ₗ y) ≫ (αₗ (H.obj n) α y).hom := by
    intro n α y
    exact aux _ _ _ _ (hw _ _ (hea.2.2.1 m n α y)) _ _ _ (hξ2 n α y)
  have hΨ : IsRightExactLinear k (cX.functor.functor.obj m ⋙ (a' ≫ h₂').toFunctor) :=
    (cX.functor.isRightExactBilinear.1 m).comp (a' ≫ h₂').isRightExactLinear
  obtain ⟨adjA, hadjA⟩ := cGF.isRelativeDeligneProduct.exists_adjunction_obj
    GF.isFiniteAbelian.abelian M.isFiniteAbelian.abelian hΨ (H := H) (n₀ := D.corep m)
    (D.homAdj' m) (fun n a => D.homAdj'_counit m n a) ζ hζn hζb
  let adjπ : π.toFunctor ⊣ η.toFunctor :=
    { unit := adj.unit.1
      counit := adj.counit.1
      left_triangle_components := fun z => adjunction_left_triangle_app adj z
      right_triangle_components := fun b => adjunction_right_triangle_app adj b }
  let isoP : D.cohom.functor.obj (D.corep m) ≅
      cGF.functor.functor.obj (D.corep m) ⋙ π.toFunctor :=
    NatIso.ofComponents (fun y => (eπ (D.corep m) y).symm) (by
      intro y y' f
      have h := hπ.2.1 (D.corep m) f
      change (D.cohom.functor.obj (D.corep m)).map f ≫ (eπ (D.corep m) y').inv =
        (eπ (D.corep m) y).inv ≫
          π.toFunctor.map ((cGF.functor.functor.obj (D.corep m)).map f)
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact h.symm)
  let adjP := (D.cohomAdj' m).ofNatIsoLeft isoP
  let σ : cX.functor.functor.obj m ⋙ (a' ≫ h₂').toFunctor ⟶
      π.toFunctor ⋙ (Composite.rightUnit M).functor.functor.obj m :=
    { app := fun z => τ'.1.app ((cX.functor.functor.obj m).obj z) ≫ (eq₁ m z).hom
      naturality := by
        intro z z' f
        have h1 := τ'.1.naturality ((cX.functor.functor.obj m).map f)
        have h2 := heq₁.1 (𝟙 m) f
        simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h2
        change (a' ≫ h₂').toFunctor.map ((cX.functor.functor.obj m).map f) ≫
            τ'.1.app ((cX.functor.functor.obj m).obj z') ≫ (eq₁ m z').hom =
          (τ'.1.app ((cX.functor.functor.obj m).obj z) ≫ (eq₁ m z).hom) ≫
            ((Composite.rightUnit M).functor.functor.obj m).map (π.toFunctor.map f)
        rw [reassoc_of% h1, h2]
        exact (Category.assoc _ _ _).symm }
  have hkey : ∀ (n : N.carrier) (y : M.carrier),
      (ζ n y).inv ≫ τ'.1.app ((cX.functor.functor.obj m).obj ((cGF.functor.functor.obj n).obj y)) ≫
          (eq₁ m ((cGF.functor.functor.obj n).obj y)).hom =
        D.assoc m n y ≫ ((Composite.rightUnit M).functor.functor.obj m).map (eπ n y).inv := by
    intro n y
    have t1 : τ'.1.app ((cX.functor.functor.obj m).obj ((cGF.functor.functor.obj n).obj y)) =
        τ''.1.app (a'.toFunctor.obj _) ≫ q₁.toFunctor.map (κh _) := hτ' _
    have t2 : h₂.toFunctor.map (w n y).inv ≫ τ''.1.app (a'.toFunctor.obj
          ((cX.functor.functor.obj m).obj ((cGF.functor.functor.obj n).obj y))) =
        τ''.1.app _ ≫ q₁.toFunctor.map (a.toFunctor.map (w n y).inv) :=
      τ''.1.naturality (w n y).inv
    have t3 : τ''.1.app ((cY.functor.functor.obj ((cFG.functor.functor.obj m).obj n)).obj y) =
        (ξ n y).hom ≫ D.assoc m n y ≫ (ψ m n y).inv :=
      (hτ'' m n y).trans (Category.assoc _ _ _).symm
    have aux4 : ∀ {d₁ d₂ d₃ d₄ : M.carrier} (i₁ : d₁ ≅ d₂) (i₂ : d₂ ≅ d₃) (i₃ : d₃ ≅ d₄),
        (i₁ ≪≫ i₂ ≪≫ i₃).inv ≫ i₁.hom ≫ i₂.hom = i₃.inv := by
      intros
      simp
    have t4 : (ψ m n y).inv ≫ q₁.toFunctor.map (ea m n y).hom ≫
          (eq₁ m ((cGF.functor.functor.obj n).obj y)).hom =
        ((Composite.rightUnit M).functor.functor.obj m).map (eπ n y).inv := by
      rw [hψdef]
      exact aux4 (q₁.toFunctor.mapIso (ea m n y)) (eq₁ m _)
        (((Composite.rightUnit M).functor.functor.obj m).mapIso (eπ n y))
    have t5 : q₁.toFunctor.map (a.toFunctor.map (w n y).inv) ≫ q₁.toFunctor.map (κh _) =
        q₁.toFunctor.map (ea m n y).hom := by
      rw [← Functor.map_comp, hwκ]
    have aux5 : ∀ {d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ : M.carrier} (ξi : d₀ ⟶ d₁) (ξh : d₁ ⟶ d₀)
        (_ : ξi ≫ ξh = 𝟙 d₀) (hwi : d₁ ⟶ d₂) (t : d₂ ⟶ d₃) (qκ : d₃ ⟶ d₄) (e : d₄ ⟶ d₅)
        (t' : d₁ ⟶ d₆) (qw : d₆ ⟶ d₃) (_ : hwi ≫ t = t' ≫ qw) (qe : d₆ ⟶ d₄)
        (_ : qw ≫ qκ = qe) (as : d₀ ⟶ d₇) (ψi : d₇ ⟶ d₆) (_ : t' = ξh ≫ as ≫ ψi)
        (r : d₇ ⟶ d₅) (_ : ψi ≫ qe ≫ e = r),
        (ξi ≫ hwi) ≫ (t ≫ qκ) ≫ e = as ≫ r := by
      intro d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ ξi ξh h1 hwi t qκ e t' qw h2 qe h3 as ψi h4 r h5
      subst h3 h4 h5
      simp only [Category.assoc]
      rw [reassoc_of% h2, reassoc_of% h1]
    rw [t1]
    exact aux5 (ξ n y).inv (ξ n y).hom (ξ n y).inv_hom_id _ _ _ _ _ _ t2 _ t5 _ _ t3 _ t4
  have hσ : ∀ y : M.carrier,
      adjA.unit.app y ≫ σ.app ((cGF.functor.functor.obj (D.corep m)).obj y) =
        adjP.unit.app y := by
    intro y
    rw [hadjA]
    have h3 := hkey (D.corep m) y
    have h4 := D.cohomAdj'_unit m y
    have aux6 : ∀ {d₀ d₁ d₂ d₃ d₄ d₅ : M.carrier} (l : d₀ ⟶ d₁) (c : d₁ ⟶ d₂) (ζi : d₂ ⟶ d₃)
        (s : d₃ ⟶ d₄) (as : d₂ ⟶ d₅) (r : d₅ ⟶ d₄) (_ : ζi ≫ s = as ≫ r),
        (l ≫ c ≫ ζi) ≫ s = (l ≫ c ≫ as) ≫ r := by
      intro d₀ d₁ d₂ d₃ d₄ d₅ l c ζi s as r h
      simp only [Category.assoc, h]
    change _ = (D.cohomAdj' m).unit.app y ≫
      ((Composite.rightUnit M).functor.functor.obj m).map (eπ (D.corep m) y).inv
    rw [h4]
    exact aux6 _ _ _ _ _ _ h3
  have key := Adjunction.isIso_app_comp_map_counit adjπ adjA adjP σ hσ b
  have e : τ'.1.app ((cX.functor.functor.obj m).obj (η.toFunctor.obj b)) ≫
        (eq₁ m (η.toFunctor.obj b)).hom ≫
          ((Composite.rightUnit M).functor.functor.obj m).map (adj.counit.1.app b) =
      σ.app (η.toFunctor.obj b) ≫
        ((Composite.rightUnit M).functor.functor.obj m).map (adjπ.counit.app b) :=
    (Category.assoc _ _ _).symm
  exact (congrArg IsIso e).mpr key

end FinBimodCat

end TensorCat
