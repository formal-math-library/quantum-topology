import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSet.BoundaryColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DiscreteFibration

/-!
# Edges relative to their ends

A discrete fibration of discretely fibrant simplicial spaces is trivial relative to the ends on
edges as soon as the square of edges and pairs of objects is a homotopy pullback.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

universe u

namespace Canon.SimplicialSpace

variable {X Y : SimplicialSpace.{u}}

/-- The ends of edges of a simplicial space. -/
abbrev edgeEnds (X : SimplicialSpace.{u}) : X.obj (op ⦋1⦌) ⟶ X.obj (op ⦋0⦌) ⊗ X.obj (op ⦋0⦌) :=
  lift (X.map (SimplexCategory.δ 0).op) (X.map (SimplexCategory.δ 1).op)

/-- The two points of the boundary of an interval, evaluated. -/
noncomputable def boundaryEval (X : SimplicialSpace.{u}) :
    mapSpace (discreteSpace ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u})) X ⟶
      X.obj (op ⦋0⦌) ⊗ X.obj (op ⦋0⦌) :=
  lift (mapSpace.precomp (discreteSpaceMap (SSet.boundary.ι 0)) X ≫ (evalStd ⦋0⦌ X).hom)
    (mapSpace.precomp (discreteSpaceMap (SSet.boundary.ι 1)) X ≫ (evalStd ⦋0⦌ X).hom)

/-- The boundary of an interval is two points. -/
theorem isIso_boundaryEval (X : SimplicialSpace.{u}) : IsIso (boundaryEval X) := by
  let A := SSet.stdSimplex.face.{u} ({(0 : Fin 2)}ᶜ : Finset (Fin 2))
  let B := SSet.stdSimplex.face.{u} ({(1 : Fin 2)}ᶜ : Finset (Fin 2))
  have bic : SSet.Subcomplex.BicartSq (⊥ : (Δ[1] : SSet.{u}).Subcomplex) A B ∂Δ[1] :=
    { sup_eq := by
        rw [SSet.boundary_eq_iSup]
        refine le_antisymm (sup_le (le_iSup_of_le (0 : Fin 2) le_rfl)
          (le_iSup_of_le (1 : Fin 2) le_rfl)) (iSup_le fun j ↦ ?_)
        fin_cases j
        · exact le_sup_left
        · exact le_sup_right
      inf_eq := by
        rw [SSet.stdSimplex.face_inter_face, ← SSet.stdSimplex.face_empty]
        congr }
  have sq : IsPushout (SSet.Subcomplex.isInitialBot.to (Δ[0] : SSet.{u}))
      (SSet.Subcomplex.isInitialBot.to (Δ[0] : SSet.{u}))
      (SSet.boundary.ι (0 : Fin 2)) (SSet.boundary.ι (1 : Fin 2)) :=
    bic.isPushout.of_iso (Iso.refl _) (SSet.stdSimplex.faceSingletonComplIso (0 : Fin 2)).symm
      (SSet.stdSimplex.faceSingletonComplIso (1 : Fin 2)).symm (Iso.refl _)
      (SSet.Subcomplex.isInitialBot.hom_ext _ _) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
      (by rw [Iso.refl_hom, Category.comp_id]; exact (SSet.boundary.faceSingletonComplIso_inv_ι _).symm)
      (by rw [Iso.refl_hom, Category.comp_id]; exact (SSet.boundary.faceSingletonComplIso_inv_ι _).symm)
  have pb := mapSpace.isPullback_precomp (isPushout_discreteSpaceMap sq) X
  let E := (evalStd ⦋0⦌ X)
  refine ⟨pb.lift (fst _ _ ≫ E.inv) (snd _ _ ≫ E.inv) ?_, ?_, ?_⟩
  · exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
        fun z ↦ by rcases z with ⟨⟨x, hx⟩, _⟩; exact hx.elim)
  · refine pb.hom_ext ?_ ?_ <;> simp [boundaryEval, E]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [boundaryEval, E]

/-- Restriction to the boundary of an interval is taking the ends. -/
theorem precomp_boundary_eval (X : SimplicialSpace.{u}) :
    mapSpace.precomp (discreteSpaceMap (∂Δ[1] : SSet.Subcomplex Δ[1]).ι) X ≫ boundaryEval X =
      (evalStd ⦋1⦌ X).hom ≫ edgeEnds X := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp only [boundaryEval, edgeEnds, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd] <;>
    rw [← evalStd_naturality, ← Category.assoc, ← mapSpace.precomp_comp,
      ← Functor.whiskerRight_comp, SSet.boundary.ι_ι] <;> rfl

/-- Any two simplices of maps out of the empty simplicial space agree. -/
theorem mapSpace_bot_ext {K : SSet.{u}} {l : SimplexCategoryᵒᵖ}
    (s t : (mapSpace (discreteSpace ((⊥ : K.Subcomplex) : SSet.{u})) X).obj l) : s = t :=
  NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
    fun z ↦ by rcases z with ⟨⟨x, hx⟩, _⟩; exact hx.elim)

/-- A discrete fibration gives Kan fibrations of spaces of maps out of discrete simplicial
spaces. -/
theorem IsDiscreteFibration.fibration_discretePostcomp {F : X ⟶ Y} (hF : IsDiscreteFibration F)
    (L : SSet.{u}) : Fibration (discretePostcomp F L) := by
  let c := (⊥ : L.Subcomplex).ι
  have := hF c inferInstance
  have : IsIso (discretePostcomp F ((⊥ : L.Subcomplex) : SSet.{u})) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
      ⟨fun _ _ _ ↦ mapSpace_bot_ext _ _, fun t ↦ ⟨?_, mapSpace_bot_ext _ _⟩⟩
    exact { app := fun a ↦
              { app := fun m ↦ ↾fun z ↦ (show False by rcases z with ⟨⟨x, hx⟩, _⟩; exact hx).elim
                naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
                  rcases z with ⟨⟨x, hx⟩, _⟩; exact hx.elim }
            naturality := fun _ _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
              rcases z with ⟨⟨x, hx⟩, _⟩; exact hx.elim }
  rw [show discretePostcomp F L = relativeRestriction F c ≫ pullback.fst _ _ from
    (pullback.lift_fst _ _ _).symm]
  infer_instance

/-- A discrete fibration for which edges and pairs of objects form a homotopy pullback square is
trivial relative to the ends on edges. -/
theorem rlp_relativeRestriction_of_isHomotopyPullback {F : X ⟶ Y} (hF : IsDiscreteFibration F)
    (hX : X.IsDiscretelyFibrant) (hY : Y.IsDiscretelyFibrant)
    [SSet.KanComplex (Y.obj (op ⦋0⦌) ⊗ Y.obj (op ⦋0⦌))]
    {w : edgeEnds X ≫ (F.app (op ⦋0⦌) ⊗ₘ F.app (op ⦋0⦌)) = F.app (op ⦋1⦌) ≫ edgeEnds Y}
    (h : IsHomotopyPullback (f := F.app (op ⦋0⦌) ⊗ₘ F.app (op ⦋0⦌)) (g := edgeEnds Y)
      (edgeEnds X) (F.app (op ⦋1⦌)) w) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (relativeRestriction F (∂Δ[1] : SSet.Subcomplex Δ[1]).ι) := by
  let c := (∂Δ[1] : SSet.Subcomplex.{u} Δ[1]).ι
  have := hF c inferInstance
  have := kanComplex_relativeTarget (F := F) hX hY c
  refine IsWeakEquivalence.rlp_of_fibration ?_
  have := hY c inferInstance
  have := hX.kanComplex_mapSpace (Δ[1] : SSet.{u})
  have := hY.kanComplex_mapSpace (Δ[1] : SSet.{u})
  have := hX.kanComplex_mapSpace ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u})
  have := hY.kanComplex_mapSpace ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u})
  have hk : ∀ (S : SimplicialSpace.{u}), S.IsDiscretelyFibrant → ∀ a, SSet.KanComplex (S.obj a) :=
    fun S hS a ↦ by
      have := hS.kanComplex_mapSpace (SSet.stdSimplex.{u}.obj a.unop)
      exact isFibrant_of_fibration (evalStd a.unop S).inv
  have := hk X hX
  have := hk Y hY
  have := kanComplex_tensor (X := X.obj (op ⦋0⦌)) (Y := X.obj (op ⦋0⦌))
  have := isIso_boundaryEval X
  have := isIso_boundaryEval Y
  have hsq : IsHomotopyPullback
      (f := discretePostcomp F _) (g := mapSpace.precomp (discreteSpaceMap c) Y)
      (mapSpace.precomp (discreteSpaceMap c) X) (discretePostcomp F (Δ[1] : SSet.{u}))
      (discretePostcomp_precomp F c).symm := by
    have e₀ : ∀ a, discretePostcomp F (SSet.stdSimplex.{u}.obj a) ≫ (evalStd a Y).hom =
        (evalStd a X).hom ≫ F.app (op a) := fun a ↦ SSet.hom_ext fun _ ↦ rfl
    refine (isHomotopyPullback_iff_of_isWeakEquivalence (d := (evalStd ⦋1⦌ X).hom)
      (a := boundaryEval X) (b := (evalStd ⦋1⦌ Y).hom) (c := boundaryEval Y)
      (precomp_boundary_eval X) (e₀ ⦋1⦌) ?_ (precomp_boundary_eval Y)
      (IsWeakEquivalence.of_isIso _) (IsWeakEquivalence.of_isIso _) (IsWeakEquivalence.of_isIso _)
      (IsWeakEquivalence.of_isIso _)).2 h
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [boundaryEval, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_snd_assoc] <;>
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (discretePostcomp_precomp F _))).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (e₀ _)))
  have pb := (IsPullback.of_hasPullback (mapSpace.precomp (discreteSpaceMap c) Y)
    (discretePostcomp F _)).flip
  have := hF.fibration_discretePostcomp ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u})
  refine (IsWeakEquivalence.comp_iff_left (isWeakEquivalence_pullback_lift _ _ pb)).1 ?_
  have e : relativeRestriction F c ≫ homotopyFiberProduct.lift (pullback.snd _ _)
      (pullback.fst _ _) pb.w = homotopyFiberProduct.lift
        (mapSpace.precomp (discreteSpaceMap c) X) (discretePostcomp F _)
        (discretePostcomp_precomp F c).symm := by
    have h₁ : relativeRestriction F c ≫ pullback.fst _ _ = discretePostcomp F _ :=
      pullback.lift_fst _ _ _
    have h₂ : relativeRestriction F c ≫ pullback.snd _ _ =
      mapSpace.precomp (discreteSpaceMap c) X := pullback.lift_snd _ _ _
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      HomotopyFiberProductSimplex.ext ?_ ?_ ?_
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ l) x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ l) x
    · exact congrArg (fun y ↦ fst _ _ ≫ SSet.yonedaEquiv.symm y)
        (congrArg ((discretePostcomp F _).app l)
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ l) x))
  rw [e]
  exact hsq

end Canon.SimplicialSpace

namespace Canon

/-- A discrete fibration gives Kan fibrations to the fibre products over the faces. -/
theorem SimplicialSpace.IsDiscreteFibration.fibration_lift_map
    {X Y : SimplicialSpace.{u}} {F : X ⟶ Y}
    (hF : SimplicialSpace.IsDiscreteFibration F) {a b : SimplexCategory} (f : a ⟶ b) [Mono f] :
    Fibration (pullback.lift (F.app (op b)) (X.map f.op) (F.naturality f.op).symm :
      X.obj (op b) ⟶ pullback (Y.map f.op) (F.app (op a))) := by
  have := hF _ (mono_stdSimplexMap f)
  have : Mono (SSet.stdSimplex.{u}.map f) := mono_stdSimplexMap f
  let i : pullback (mapSpace.precomp (discreteSpaceMap (SSet.stdSimplex.{u}.map f)) Y)
      (SimplicialSpace.discretePostcomp F (SSet.stdSimplex.{u}.obj a)) ⟶
        pullback (Y.map f.op) (F.app (op a)) :=
    pullback.map _ _ _ _ (SimplicialSpace.evalStd b Y).hom (SimplicialSpace.evalStd a X).hom
      (SimplicialSpace.evalStd a Y).hom (SimplicialSpace.evalStd_naturality f Y)
      (SSet.hom_ext fun _ ↦ rfl)
  have : IsIso i := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have e : (SimplicialSpace.evalStd b X).hom ≫ pullback.lift (F.app (op b)) (X.map f.op)
      (F.naturality f.op).symm =
      SimplicialSpace.relativeRestriction F (SSet.stdSimplex.{u}.map f) ≫ i := by
    refine pullback.hom_ext ?_ ?_ <;>
      simp only [i, pullback.map, SimplicialSpace.relativeRestriction, Category.assoc,
        pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    · exact SSet.hom_ext fun _ ↦ rfl
    · exact (SimplicialSpace.evalStd_naturality f X).symm
  rw [← Iso.inv_hom_id_assoc (SimplicialSpace.evalStd b X) (pullback.lift _ _ _), e]
  infer_instance

end Canon
