/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean
  Copyright (c) 2023 Johan Commelin. Authors: Johan Commelin, Joël Riou
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.SpecialHorn
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The levels of a classification are Kan complexes

For a quasicategory with fillers of horns of index `0` with invertible first edge and a Kan
complex of objects inside its core, a horn of pinned maps extends with prescribed values at every
vertex. So the pinned maps form a Kan complex, and evaluation at a vertex, or at two different
vertices, is a Kan fibration. More generally horns of pinned maps lift against an inner fibration
of such quasicategories lifting those horns, which thus gives a Kan fibration of classifications
as soon as it gives one of the objects.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

variable {S P : SSet.{u}} (T : S.Subcomplex)

/-- Evaluation of pinned maps at a vertex, with values in the objects. -/
noncomputable def evalPinned (p : P _⦋0⦌) : (pinnedMaps T P : SSet.{u}) ⟶ (T : SSet.{u}) :=
  SSet.Subcomplex.lift ((pinnedMaps T P).ι ≫ evalVertex p S) (by
    rintro m _ ⟨x, rfl⟩
    exact (mem_pinnedMaps_iff T P _).1 x.2 p)

@[reassoc (attr := simp)]
theorem evalPinned_ι (p : P _⦋0⦌) :
    evalPinned T p ≫ T.ι = (pinnedMaps T P).ι ≫ evalVertex p S :=
  rfl

/-- The vertex of a constant simplex of the vertex part. -/
theorem theVertex_mk {l : SimplexCategoryᵒᵖ} (p : P _⦋0⦌)
    (h : P.map (SimplexCategory.const l.unop ⦋0⦌ 0).op p ∈ (vertexPart P).obj l) :
    theVertex ⟨_, h⟩ = p := by
  refine (P.map_comp_apply _ _ p).symm.trans ?_
  rw [← op_comp, Subsingleton.elim (SimplexCategory.const ⦋0⦌ l.unop 0 ≫
    SimplexCategory.const l.unop ⦋0⦌ 0) (𝟙 _)]
  exact P.map_id_apply _ p

variable {T} [SSet.Quasicategory S] (hS : S.HasEquivalenceHornFillers) (hT : T ≤ S.core)

include hT

/-- A horn of pinned maps lifts, over any map below, with any prescribed lifts at the vertices. -/
theorem exists_pinned_lift {S' : SSet.{u}} [SSet.Quasicategory S']
    (hS' : S'.HasEquivalenceHornFillers) {F : S ⟶ S'} [SSet.InnerFibration F]
    (hF : SSet.HasEquivalenceHornLifts F) {n : ℕ} {i : Fin (n + 2)}
    (u : (Λ[n + 1, i] : SSet.{u}) ⟶ (pinnedMaps T P : SSet.{u}))
    (τ : P _⦋0⦌ → ((Δ[n + 1] : SSet.{u}) ⟶ (T : SSet.{u})))
    (hτ : ∀ p, (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ τ p = u ≫ evalPinned T p)
    (v : P ⊗ (Δ[n + 1] : SSet.{u}) ⟶ S')
    (hv : uncurry (u ≫ (pinnedMaps T P).ι) ≫ F =
      P ◁ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ v)
    (hτv : ∀ p, τ p ≫ T.ι ≫ F = lift (SSet.const p) (𝟙 _) ≫ v) :
    ∃ L : (Δ[n + 1] : SSet.{u}) ⟶ (pinnedMaps T P : SSet.{u}),
      (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ L = u ∧
        (∀ p, L ≫ evalPinned T p = τ p) ∧ uncurry (L ≫ (pinnedMaps T P).ι) ≫ F = v := by
  let Λ : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, i]
  have po := SSet.Subcomplex.unionProd.isPushout (vertexPart P) Λ
  have w : (vertexPart P).ι ▷ _ ≫ uncurry (u ≫ (pinnedMaps T P).ι) =
      _ ◁ Λ.ι ≫ vertexDesc (fun p ↦ τ p ≫ T.ι) := by
    refine SSet.hom_ext fun l ↦ ?_
    ext ⟨x, y⟩
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (hτ (theVertex x) =≫ T.ι) l) y
    refine Eq.trans ?_ e.symm
    rw [Category.assoc, evalPinned_ι, ← Category.assoc, comp_evalVertex]
    exact congrArg (fun z ↦ (uncurry (u ≫ (pinnedMaps T P).ι)).app l (z, y)) (map_theVertex x).symm
  let g := po.desc (uncurry (u ≫ (pinnedMaps T P).ι)) (vertexDesc fun p ↦ τ p ≫ T.ι) w
  have hg : ∀ {l : SimplexCategoryᵒᵖ} (x : (vertexPart P : SSet).obj l)
      (y : (Δ[n + 1] : SSet.{u}).obj l) (h : (x.1, y) ∈ ((vertexPart P).unionProd Λ).obj l),
      g.app l ⟨(x.1, y), h⟩ = ((τ (theVertex x)).app l y).1 := fun {l} x y h ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (po.inr_desc _ _ w) l)
      ((x, y) : ((vertexPart P : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u})).obj l)
  have hσ : ∀ b : P _⦋0⦌, P.σ 0 b = P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b := fun b ↦
    congrArg (fun f ↦ P.map f b) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have hgi : SSet.IsVerticallyInvertible g := fun b e h ↦ by
    have hb : P.σ 0 b ∈ (vertexPart P).obj _ := ⟨b, (hσ b).symm⟩
    have := hT _ ((τ (theVertex ⟨_, hb⟩)).app _ e).2 (𝟙 _)
    rw [op_id, S.map_id_apply] at this
    rw [hg ⟨_, hb⟩]
    exact this
  have hgF : g ≫ F = ((vertexPart P).unionProd Λ).ι ≫ v := by
    refine po.hom_ext ?_ ?_
    · rw [po.inl_desc_assoc, hv, SSet.Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [po.inr_desc_assoc, SSet.Subcomplex.unionProd.ι₂_ι_assoc]
      refine SSet.hom_ext fun l ↦ ?_
      ext ⟨x, y⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hτv (theVertex x)) l) y).trans ?_
      exact congrArg (fun z ↦ v.app l (z, y)) (map_theVertex x)
  have hall : ∀ b : P _⦋0⦌, b ∈ (vertexPart P).obj _ := fun b ↦ ⟨b, by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
    exact P.map_id_apply _ b⟩
  obtain ⟨G, hG, hGv, -⟩ := SSet.exists_lift_horn hF hS' (vertexPart P) i
    (fun z hz ↦ (hz (Or.inr ⟨hall _, trivial⟩)).elim) g hgi v (fun b e ↦ by
      have hm : (P.σ 0 b, e) ∈ ((vertexPart P).unionProd Λ).obj _ :=
        Or.inr ⟨(vertexPart P).map _ (hall b), trivial⟩
      exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hgF _) ⟨_, hm⟩)
        (SSet.isEquivalenceEdge_mk'_app (hgi b e hm) F)) hgF
  have ev : ∀ p, lift (SSet.const p) (𝟙 _) ≫ G = τ p ≫ T.ι := fun p ↦ by
    refine SSet.hom_ext fun l ↦ ?_
    ext y
    have hp : P.map (SimplexCategory.const l.unop ⦋0⦌ 0).op p ∈ (vertexPart P).obj l := ⟨p, rfl⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG l) ⟨(_, y),
        Or.inr ⟨hp, trivial⟩⟩).trans
      ((hg ⟨_, hp⟩ y _).trans ?_)
    rw [theVertex_mk]
    rfl
  refine ⟨SSet.Subcomplex.lift (curry G) ((range_le_pinnedMaps_iff T _).2 fun p ↦ ?_), ?_,
    fun p ↦ ?_, ?_⟩
  · rw [uncurry_curry, ev]
    rintro m _ ⟨y, rfl⟩
    exact ((τ p).app m y).2
  · rw [← cancel_mono (pinnedMaps T P).ι, Category.assoc, SSet.Subcomplex.lift_ι]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← SSet.Subcomplex.unionProd.ι₁_ι_assoc, hG,
      po.inl_desc]
  · rw [← cancel_mono T.ι, Category.assoc, evalPinned_ι, SSet.Subcomplex.lift_ι_assoc,
      comp_evalVertex, uncurry_curry, ev]
  · rw [SSet.Subcomplex.lift_ι, uncurry_curry, hGv]

include hS

/-- A horn of pinned maps extends with any prescribed extensions at the vertices. -/
theorem exists_pinned_extension {n : ℕ} {i : Fin (n + 2)}
    (u : (Λ[n + 1, i] : SSet.{u}) ⟶ (pinnedMaps T P : SSet.{u}))
    (τ : P _⦋0⦌ → ((Δ[n + 1] : SSet.{u}) ⟶ (T : SSet.{u})))
    (hτ : ∀ p, (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ τ p = u ≫ evalPinned T p) :
    ∃ L : (Δ[n + 1] : SSet.{u}) ⟶ (pinnedMaps T P : SSet.{u}),
      (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ L = u ∧
        ∀ p, L ≫ evalPinned T p = τ p := by
  have : SSet.Quasicategory (⊤_ SSet.{u}) :=
    ⟨fun _ _ _ _ _ ↦ ⟨terminal.from _, terminal.hom_ext _ _⟩⟩
  obtain ⟨L, hL, hLe, -⟩ := exists_pinned_lift hT (S' := ⊤_ SSet.{u})
    (fun _ _ _ ↦ ⟨terminal.from _, terminal.hom_ext _ _⟩) hS.lifts_from u τ hτ (terminal.from _)
    (terminal.hom_ext _ _) fun _ ↦ terminal.hom_ext _ _
  exact ⟨L, hL, hLe⟩

variable [SSet.KanComplex (T : SSet.{u})]

/-- Pinned maps form a Kan complex. -/
theorem kanComplex_pinnedMaps (P : SSet.{u}) : SSet.KanComplex (pinnedMaps T P : SSet.{u}) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  choose τ hτ using fun p ↦ SSet.KanComplex.hornFilling (hf.desc ≫ evalPinned T (P := P) p)
  obtain ⟨L, hL, -⟩ := exists_pinned_extension hS hT hf.desc τ fun p ↦ (hτ p).symm
  exact ⟨L, fun j hj ↦ by rw [← SSet.horn.ι_ι_assoc i j hj, hL, hf.ι_desc]⟩

/-- Evaluation of pinned maps at a vertex is a Kan fibration. -/
theorem fibration_evalPinned (p : P _⦋0⦌) : Fibration (evalPinned T p) := by
  classical
  rw [fibration_iff]
  intro _ _ f hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {u v} sq ↦ ?_⟩
  choose τ hτ using fun q ↦ SSet.KanComplex.hornFilling (u ≫ evalPinned T (P := P) q)
  obtain ⟨L, hL, hLe⟩ := exists_pinned_extension hS hT u (Function.update τ p v) fun q ↦ by
    rcases eq_or_ne q p with rfl | h
    · rw [Function.update_self]
      exact sq.w.symm
    · rw [Function.update_of_ne h]
      exact (hτ q).symm
  exact CommSq.HasLift.mk' ⟨L, hL, (hLe p).trans (Function.update_self ..)⟩

/-- Evaluation of pinned maps at two different vertices is a Kan fibration. -/
theorem fibration_evalPinned_pair {p q : P _⦋0⦌} (hpq : p ≠ q) :
    Fibration (lift (evalPinned T p) (evalPinned T q)) := by
  classical
  rw [fibration_iff]
  intro _ _ f hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {u v} sq ↦ ?_⟩
  have hp := sq.w =≫ fst _ _
  have hq := sq.w =≫ snd _ _
  simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd] at hp hq
  choose τ hτ using fun r ↦ SSet.KanComplex.hornFilling (u ≫ evalPinned T (P := P) r)
  obtain ⟨L, hL, hLe⟩ := exists_pinned_extension hS hT u
    (Function.update (Function.update τ q (v ≫ snd _ _)) p (v ≫ fst _ _)) fun r ↦ by
      rcases eq_or_ne r p with rfl | h
      · rw [Function.update_self]
        exact hp.symm
      · rw [Function.update_of_ne h]
        rcases eq_or_ne r q with rfl | h'
        · rw [Function.update_self]
          exact hq.symm
        · rw [Function.update_of_ne h']
          exact (hτ r).symm
  refine CommSq.HasLift.mk' ⟨L, hL, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hLe, Function.update_self]
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hLe, Function.update_of_ne hpq.symm,
      Function.update_self]

omit hS hT

omit [SSet.KanComplex (T : SSet.{u})] in
/-- An inner fibration of quasicategories lifting horns of index `0` with invertible first edge,
which restricts to a Kan fibration of objects inside the core, gives Kan fibrations of
classifications. -/
theorem fibration_pinnedDiagramMap_app {S' : SSet.{u}} [SSet.Quasicategory S']
    (hS' : S'.HasEquivalenceHornFillers) {T' : S'.Subcomplex} {F : S ⟶ S'}
    [SSet.InnerFibration F] (hF : SSet.HasEquivalenceHornLifts F) (hT : T ≤ S.core)
    (h : T ≤ T'.preimage F) (hf : Fibration (SSet.Subcomplex.lift (T.ι ≫ F)
      (by rintro m _ ⟨x, rfl⟩; exact h m x.2) : (T : SSet.{u}) ⟶ (T' : SSet.{u})))
    (b : SimplexCategoryᵒᵖ) : Fibration ((pinnedDiagramMap F h).app b) := by
  rw [fibration_iff]
  intro _ _ f hf'
  simp only [J, MorphismProperty.iSup_iff] at hf'
  obtain ⟨n, ⟨i⟩⟩ := hf'
  let t : (T : SSet.{u}) ⟶ (T' : SSet.{u}) :=
    SSet.Subcomplex.lift (T.ι ≫ F) (by rintro m _ ⟨x, rfl⟩; exact h m x.2)
  have : Fibration t := hf
  have key : ∀ (P : SSet.{u}) (u : (Λ[n + 1, i] : SSet.{u}) ⟶ (pinnedMaps T P : SSet.{u}))
      (v : (Δ[n + 1] : SSet.{u}) ⟶ (pinnedMaps T' P : SSet.{u})),
      (u ≫ (pinnedMaps T P).ι) ≫ (ihom P).map F =
        (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ v ≫ (pinnedMaps T' P).ι →
      ∃ L : (Δ[n + 1] : SSet.{u}) ⟶ (pinnedMaps T P : SSet.{u}),
        (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ L = u ∧
          (L ≫ (pinnedMaps T P).ι) ≫ (ihom P).map F = v ≫ (pinnedMaps T' P).ι := by
    intro P u v w
    have sqs : ∀ p : P _⦋0⦌, CommSq (u ≫ evalPinned T p)
        (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι t (v ≫ evalPinned T' p) := fun p ↦ ⟨by
      have e := w =≫ evalVertex p S'
      rw [← cancel_mono T'.ι]
      simp only [Category.assoc, ihom_map_evalVertex, evalPinned_ι, t] at e ⊢
      exact e⟩
    obtain ⟨L, hL, -, hLv⟩ := exists_pinned_lift hT hS' hF u (fun p ↦ (sqs p).lift)
      (fun p ↦ (sqs p).fac_left) (uncurry (v ≫ (pinnedMaps T' P).ι))
      (by rw [← uncurry_natural_right, ← uncurry_natural_left, w]) fun p ↦ by
        have e := (sqs p).fac_right =≫ T'.ι
        rw [← comp_evalVertex]
        simp only [Category.assoc, t, evalPinned_ι] at e ⊢
        exact e
    exact ⟨L, hL, uncurry_injective (by rw [uncurry_natural_right, hLv])⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  obtain ⟨L, hL, hLv⟩ := key _ u v ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans
    ((sq.w =≫ (pinnedMaps T' _).ι).trans (Category.assoc _ _ _))))
  exact CommSq.HasLift.mk' ⟨L, hL, (cancel_mono (pinnedMaps T' _).ι).1
    ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans hLv))⟩

/-- The vertices of a discretely fibrant Segal space have fillers of horns of index `0` with
invertible first edge. -/
theorem SimplicialSpace.IsDiscretelyFibrant.hasEquivalenceHornFillers_levelVertices
    {X : SimplicialSpace.{u}} (hF : X.IsDiscretelyFibrant) (hX : X.IsSegalSpace) :
    SSet.HasEquivalenceHornFillers X.levelVertices := fun n σ h ↦ by
  refine exists_filler_horn_zero hF hX σ (SSet.yonedaEquiv.symm (SSet.hornFirstEdge n)) ?_ ?_
  · rw [SSet.yonedaEquiv_symm_comp]
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    rw [SSet.yonedaEquiv_map]
    apply SSet.stdSimplex.objEquiv.injective
    ext k
    fin_cases k <;> rfl
  · rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    exact h

end Canon
