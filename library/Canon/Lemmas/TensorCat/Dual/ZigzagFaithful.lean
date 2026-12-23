/-
The second zigzag of a duality makes the dual act faithfully on the coevaluation.
-/
import Canon.Lemmas.TensorCat.CentralUnitEnd
import Canon.Lemmas.TensorCat.Dual.ExternalProductNaturality
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective

/-!
# The dual acts faithfully on the coevaluation

Let `D` be a dual of the finite tensor category `C`, with evaluation `ev` and coevaluation
`coev`, and let `Z` be the composite of `I = coev ⊠ D` and `J = D ⊠ ev` of the second zigzag,
which is equivalent to the identity bimodule category of `D`. If a morphism `h` of `D` is sent
to zero by `n ↦ n ⊙ᵣ (h ⊠ 𝟙)` for every object `n` of `coev`, then the right action of `h` on
`Z` is zero at the objects `(n ⊠ d) ⊠ (1 ⊠ p)`, hence everywhere, and so `h = 0`
(`TensorCat.FinTensorCat.eq_zero_of_forall_coevaluation_action_eq_zero`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxRightLinear Functor.OplaxRightLinear

universe w

variable {k : Type w} [Field k]

/-- A morphism that is carried to zero by isomorphisms of its source and target is zero. -/
private theorem eq_zero_of_iso {A : Type*} [Category A] [HasZeroMorphisms A] {X X' Y Y' : A}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (i : X ≅ X') (j : Y ≅ Y') (h : f ≫ j.hom = i.hom ≫ g)
    (hg : g = 0) : f = 0 := by
  rw [← cancel_mono j.hom, h, hg, comp_zero, zero_comp]

/-- Two commutative squares side by side. -/
theorem comm_square_comp {A : Type*} [Category A] {X X' Y Y' V V' : A} {f : X ⟶ X'}
    {g : Y ⟶ Y'} {h : V ⟶ V'} {i : X ⟶ Y} {i' : X' ⟶ Y'} {j : Y ⟶ V} {j' : Y' ⟶ V'}
    (h₁ : f ≫ i' = i ≫ g) (h₂ : g ≫ j' = j ≫ h) : f ≫ i' ≫ j' = (i ≫ j) ≫ h := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

namespace FinTensorCat

open FinBimodCat

/-- **The dual acts faithfully on the coevaluation.** In the second zigzag of a duality of `C`
with `D`, a morphism `h` of `D` with `n ⊙ᵣ (h ⊠ 𝟙) = 0` for every object `n` of the
coevaluation is zero. -/
theorem eq_zero_of_forall_coevaluation_action_eq_zero {C D E E' W : FinTensorCat.{w, w, w + 1} k}
    {P : Product C D E} {P' : Product D C E'} {T : Product D E W} {T' : Product E' D W}
    (hT : Product.IsAssociative P' P T T') {U : Product D (vect k) D} (hU : U.IsRightUnit)
    {U' : Product (vect k) D D} {ev : FinBimodCat k E (vect k)}
    {coev : FinBimodCat k (vect k) E'} {I : FinBimodCat k D W} {J : FinBimodCat k W D}
    {Z : FinBimodCat k D D} (eI : ExternalProduct coev (regular D) U' T' I)
    (eJ : ExternalProduct (regular D) ev T U J) (cZ : Composite I J Z)
    (Φ : Bicategory.Equivalence Z (regular D)) {d d' : D.carrier} (h : d ⟶ d')
    (hh : ∀ n : coev.carrier, n ⊴ᵣ P'.functor.map (Prod.mkHom h (𝟙 (𝟙_ C.carrier))) = 0) :
    h = 0 := by
  obtain ⟨φ, hφ, -, -⟩ := hT
  obtain ⟨ψ, hψ, -, -⟩ := hU
  obtain ⟨_, hZ⟩ := Z.isFiniteAbelian.abelian
  have hv : ∀ z : Z.carrier, z ⊴ᵣ h = 0 := by
    let A := MonoidalRightAction.curriedAction D.carrier Z.carrier
    have hA : ∀ x, IsRightExactLinear k (A.obj x) := Z.rightAction_bilinear.1
    -- at `i ⊠ (1 ⊠ p)`, first for pure `i`
    have h₁ : ∀ (i : I.carrier) (p : ev.carrier),
        (cZ.functor.functor.obj i).obj ((eJ.functor.obj (𝟙_ D.carrier)).obj p) ⊴ᵣ h = 0 := by
      intro i p
      let j : J.carrier := (eJ.functor.obj (𝟙_ D.carrier)).obj p
      let F := cZ.functor.functor.flip.obj j
      have hF : IsRightExactLinear k F := cZ.functor.isRightExactBilinear.2 j
      have := (hF.comp (hA d')).1
      have key : ∀ (n : coev.carrier) (d'' : D.carrier),
          F.obj ((eI.functor.obj n).obj d'') ⊴ᵣ h = 0 := by
        intro n d''
        let i₀ : I.carrier := (eI.functor.obj n).obj d''
        let G := cZ.functor.functor.obj i₀
        -- `(1 ⊠ p) ⊙ᵣ c ≅ (c ⊠ 1) ⊙ₗ (1 ⊠ p)`, the right action being that of `U (c, k)`
        let ρ₁ : ∀ c : D.carrier, j ⊙ᵣ c ≅ T.functor.obj (c, 𝟙_ E.carrier) ⊙ₗ j := fun c =>
          ((MonoidalRightAction.curriedAction D.carrier J.carrier).mapIso (ψ c).symm).app j ≪≫
            (eJ.rightIso (𝟙_ D.carrier) p c (𝟙_ (vect k).carrier)).symm ≪≫
              (eJ.functor.mapIso (show ((𝟙_ D.carrier ⊗ c : D.carrier) ≅
                  (c ⊗ 𝟙_ D.carrier : D.carrier))
                  from λ_ c ≪≫ (ρ_ c).symm)).app (p ⊙ᵣ 𝟙_ (vect k).carrier) ≪≫
                (eJ.functor.obj (c ⊗ 𝟙_ D.carrier : D.carrier)).mapIso
                  ((ρᵣ p) ≪≫ (λₗ p).symm) ≪≫
                  eJ.leftIso c (𝟙_ E.carrier) (𝟙_ D.carrier) p
        have hρ₁ : j ⊴ᵣ h ≫ (ρ₁ d').hom =
            (ρ₁ d).hom ≫ (T.functor.map (Prod.mkHom h (𝟙 (𝟙_ E.carrier))) ⊵ₗ j) := by
          let t₀ : 𝟙_ (vect k).carrier ⟶ 𝟙_ (vect k).carrier := 𝟙 _
          let w₀ : ∀ c : D.carrier, (𝟙_ D.carrier ⊗ c : D.carrier) ⟶ c ⊗ 𝟙_ D.carrier :=
            fun c => (λ_ c).hom ≫ (ρ_ c).inv
          let u₀ : p ⊙ᵣ 𝟙_ (vect k).carrier ⟶ 𝟙_ E.carrier ⊙ₗ p := (ρᵣ p).hom ≫ (λₗ p).inv
          have e₁ : j ⊴ᵣ h ≫ j ⊴ᵣ (ψ d').inv =
              j ⊴ᵣ (ψ d).inv ≫ j ⊴ᵣ U.functor.map (Prod.mkHom h t₀) := by
            rw [← MonoidalRightAction.actionHomRight_comp,
              ← MonoidalRightAction.actionHomRight_comp]
            exact congrArg (fun t => j ⊴ᵣ t)
              (by rw [Iso.comp_inv_eq, Category.assoc, hψ h, Iso.inv_hom_id_assoc])
          let a₁ : (𝟙_ D.carrier ⊗ d : D.carrier) ⟶ 𝟙_ D.carrier ⊗ d' := 𝟙_ D.carrier ◁ h
          let b₁ : (d ⊗ 𝟙_ D.carrier : D.carrier) ⟶ d' ⊗ 𝟙_ D.carrier := h ▷ 𝟙_ D.carrier
          have e₂ : j ⊴ᵣ U.functor.map (Prod.mkHom h t₀) ≫
              (eJ.rightIso (𝟙_ D.carrier) p d' (𝟙_ (vect k).carrier)).inv =
              (eJ.rightIso (𝟙_ D.carrier) p d (𝟙_ (vect k).carrier)).inv ≫
                (eJ.functor.map a₁).app _ := by
            exact eJ.rightIso_inv_naturality_fst (𝟙_ D.carrier) p h _
          have e₃ : (eJ.functor.map a₁).app (p ⊙ᵣ 𝟙_ (vect k).carrier) ≫
                (eJ.functor.map (w₀ d')).app _ =
              (eJ.functor.map (w₀ d)).app _ ≫ (eJ.functor.map b₁).app _ := by
            have key : a₁ ≫ w₀ d' = w₀ d ≫ b₁ := by
              change 𝟙_ D.carrier ◁ h ≫ (λ_ d').hom ≫ (ρ_ d').inv =
                ((λ_ d).hom ≫ (ρ_ d).inv) ≫ h ▷ 𝟙_ D.carrier
              simp
            exact NatTrans.congr_app (((Functor.map_comp _ _ _).symm.trans
              (congrArg eJ.functor.map key)).trans (Functor.map_comp _ _ _)) _
          have e₄ := (eJ.functor.map b₁).naturality u₀
          have e₅ : (eJ.functor.map b₁).app _ ≫
                (eJ.leftIso d' (𝟙_ E.carrier) (𝟙_ D.carrier) p).hom =
              (eJ.leftIso d (𝟙_ E.carrier) (𝟙_ D.carrier) p).hom ≫
                (T.functor.map (Prod.mkHom h (𝟙 (𝟙_ E.carrier))) ⊵ₗ j) := by
            exact eJ.leftIso_hom_naturality_fst h _ (𝟙_ D.carrier) p
          exact comm_square_comp e₁
            (comm_square_comp e₂ (comm_square_comp e₃ (comm_square_comp e₄.symm e₅)))
        -- `i₀ ⊙ᵣ (c ⊠ 1) ≅ (n ⊙ᵣ (c ⊠ 1)) ⊠ d''`
        let ρ₂ : ∀ c : D.carrier, i₀ ⊙ᵣ T.functor.obj (c, 𝟙_ E.carrier) ≅
            (eI.functor.obj (n ⊙ᵣ P'.functor.obj (c, 𝟙_ C.carrier))).obj
              (d'' ⊙ᵣ 𝟙_ D.carrier) := fun c =>
          ((MonoidalRightAction.curriedAction W.carrier I.carrier).mapIso
            (((Functor.curry.obj T.functor).obj c).mapIso
              ((Functor.Monoidal.εIso P.functor) : 𝟙_ E.carrier ≅ _) ≪≫
              φ c (𝟙_ C.carrier) (𝟙_ D.carrier))).app i₀ ≪≫
            (eI.rightIso n d'' (P'.functor.obj (c, 𝟙_ C.carrier)) (𝟙_ D.carrier)).symm
        have hρ₂ : i₀ ⊴ᵣ T.functor.map (Prod.mkHom h (𝟙 (𝟙_ E.carrier))) ≫ (ρ₂ d').hom =
            (ρ₂ d).hom ≫ (eI.functor.map
              (n ⊴ᵣ P'.functor.map (Prod.mkHom h (𝟙 (𝟙_ C.carrier))))).app _ := by
          let η₀ : 𝟙_ E.carrier ≅ P.functor.obj (𝟙_ C.carrier, 𝟙_ D.carrier) :=
            Functor.Monoidal.εIso P.functor
          let f₁ := Prod.mkHom h (𝟙 (𝟙_ E.carrier))
          let g₁ := Prod.mkHom (P'.functor.map (Prod.mkHom h (𝟙 (𝟙_ C.carrier))))
            (𝟙 (𝟙_ D.carrier))
          let α₁ : ∀ c : D.carrier, T.functor.obj (c, 𝟙_ E.carrier) ⟶
              T'.functor.obj (P'.functor.obj (c, 𝟙_ C.carrier), 𝟙_ D.carrier) :=
            fun c => T.functor.map (Prod.mkHom (𝟙 c) η₀.hom) ≫ (φ c _ _).hom
          have e₁ : T.functor.map f₁ ≫ α₁ d' = α₁ d ≫ T'.functor.map g₁ := by
            have h1 := hφ h (𝟙 (𝟙_ C.carrier)) (𝟙 (𝟙_ D.carrier))
            simp only [f₁, g₁, α₁, Category.assoc]
            rw [← h1, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
            refine congrArg (fun t => T.functor.map t ≫ (φ d' _ _).hom) (Prod.ext ?_ ?_)
            · simp
            · simp
              erw [CategoryTheory.Functor.map_id, Category.comp_id]
          have e₂ : i₀ ⊴ᵣ T'.functor.map g₁ ≫
                (eI.rightIso n d'' (P'.functor.obj (d', 𝟙_ C.carrier)) (𝟙_ D.carrier)).inv =
              (eI.rightIso n d'' (P'.functor.obj (d, 𝟙_ C.carrier)) (𝟙_ D.carrier)).inv ≫
                (eI.functor.map
                  (n ⊴ᵣ P'.functor.map (Prod.mkHom h (𝟙 (𝟙_ C.carrier))))).app _ := by
            exact eI.rightIso_inv_naturality_fst n d'' _ _
          have e₃ : i₀ ⊴ᵣ T.functor.map f₁ ≫ i₀ ⊴ᵣ α₁ d' = i₀ ⊴ᵣ α₁ d ≫ i₀ ⊴ᵣ T'.functor.map g₁ :=
            (MonoidalRightAction.actionHomRight_comp i₀ _ _).symm.trans
              ((congrArg (fun t => i₀ ⊴ᵣ t) e₁).trans
                (MonoidalRightAction.actionHomRight_comp i₀ _ _))
          exact comm_square_comp e₃ e₂
        have hz₂ : i₀ ⊴ᵣ T.functor.map (Prod.mkHom h (𝟙 (𝟙_ E.carrier))) = 0 :=
          eq_zero_of_iso (ρ₂ d) (ρ₂ d') hρ₂ (by
            rw [hh n]
            have := (eI.isDeligneTensorProduct.isRightExactBilinear.2 (d'' ⊙ᵣ 𝟙_ D.carrier)).1
            exact (eI.functor.flip.obj _).map_zero _ _)
        have hz₁ : G.map (T.functor.map (Prod.mkHom h (𝟙 (𝟙_ E.carrier))) ⊵ₗ j) = 0 := by
          have hb := cZ.functor.balancing_naturality (𝟙 i₀)
            (T.functor.map (Prod.mkHom h (𝟙 (𝟙_ E.carrier)))) (𝟙 j)
          simp only [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
            CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at hb
          have := (cZ.functor.isRightExactBilinear.2 j).1
          have h0 : (cZ.functor.functor.map
              (i₀ ⊴ᵣ T.functor.map (Prod.mkHom h (𝟙 (𝟙_ E.carrier))))).app j = 0 := by
            rw [hz₂]; exact F.map_zero _ _
          rw [h0, zero_comp] at hb
          exact (cancel_epi _).1 (hb.symm.trans comp_zero.symm)
        have hz : G.map (j ⊴ᵣ h) = 0 := by
          have := (cZ.functor.isRightExactBilinear.1 i₀).1
          refine eq_zero_of_iso (G.mapIso (ρ₁ d)) (G.mapIso (ρ₁ d')) ?_ hz₁
          rw [Functor.mapIso_hom, Functor.mapIso_hom, ← G.map_comp, hρ₁, G.map_comp]
        refine eq_zero_of_iso (Functor.RightLinear.μᵣIso G j d) (Functor.RightLinear.μᵣIso G j d')
          (μᵣ_naturality_right G j h) hz
      let α : F ⋙ A.obj d ⟶ F ⋙ A.obj d' := Functor.whiskerLeft F (A.map h)
      have hα : α = 0 := eI.isDeligneTensorProduct.natTrans_ext Z.isFiniteAbelian.abelian
        (hF.comp (hA d)) (hF.comp (hA d')) key
      exact congrArg (fun t => t.app i) hα
    -- at `i ⊠ (d'' ⊠ p)`, by the balancing
    have h₂ : ∀ (i : I.carrier) (d'' : D.carrier) (p : ev.carrier),
        (cZ.functor.functor.obj i).obj ((eJ.functor.obj d'').obj p) ⊴ᵣ h = 0 := by
      intro i d'' p
      let t := T.functor.obj (d'', 𝟙_ E.carrier)
      let j : J.carrier := (eJ.functor.obj (𝟙_ D.carrier)).obj p
      let ι : (eJ.functor.obj d'').obj p ≅ t ⊙ₗ j :=
        (eJ.functor.obj d'').mapIso (λₗ p).symm ≪≫
          (eJ.functor.mapIso (ρ_ d'').symm).app (𝟙_ E.carrier ⊙ₗ p) ≪≫
            eJ.leftIso d'' (𝟙_ E.carrier) (𝟙_ D.carrier) p
      let κ := (cZ.functor.functor.obj i).mapIso ι ≪≫ (cZ.functor.balancing i t j).symm
      exact eq_zero_of_iso ((A.obj d).mapIso κ) ((A.obj d').mapIso κ)
        ((A.map h).naturality κ.hom).symm (h₁ (i ⊙ᵣ t) p)
    have h₃ : ∀ (i : I.carrier) (j : J.carrier),
        (cZ.functor.functor.obj i).obj j ⊴ᵣ h = 0 := by
      intro i j
      let F := cZ.functor.functor.obj i
      have hF : IsRightExactLinear k F := cZ.functor.isRightExactBilinear.1 i
      have := (hF.comp (hA d')).1
      have hα : (Functor.whiskerLeft F (A.map h) : F ⋙ A.obj d ⟶ F ⋙ A.obj d') = 0 :=
        eJ.isDeligneTensorProduct.natTrans_ext Z.isFiniteAbelian.abelian
          (hF.comp (hA d)) (hF.comp (hA d')) (h₂ i)
      exact congrArg (fun t => t.app j) hα
    have := (hA d').1
    have hα : A.map h = 0 := cZ.isRelativeDeligneProduct.natTrans_ext Z.isFiniteAbelian.abelian
      (hA d) (hA d') h₃
    exact fun z => congrArg (fun t => t.app z) hα
  -- transport to the regular bimodule category
  have _ := Φ.hom.rightLinear
  have hΦ : Φ.hom.toFunctor.IsEquivalence := isEquivalence_of_equivalence Φ
  have := Φ.hom.isRightExactLinear.1
  let z := Φ.hom.toFunctor.objPreimage (𝟙_ D.carrier)
  let x : D.carrier := Φ.hom.toFunctor.obj z
  let e : x ≅ 𝟙_ D.carrier := Φ.hom.toFunctor.objObjPreimageIso _
  have h₄ : x ◁ h = 0 :=
    eq_zero_of_iso (Functor.RightLinear.μᵣIso Φ.hom.toFunctor z d)
      (Functor.RightLinear.μᵣIso Φ.hom.toFunctor z d')
      (μᵣ_naturality_right Φ.hom.toFunctor z h) (by rw [hv z, Functor.map_zero]; rfl)
  have h₅ : 𝟙_ D.carrier ◁ h = 0 := by
    rw [← cancel_epi (e.hom ▷ d), ← whisker_exchange, h₄, zero_comp, comp_zero]
  rw [← cancel_epi (λ_ d).hom, ← leftUnitor_naturality, h₅, zero_comp, comp_zero]

end FinTensorCat

end TensorCat
