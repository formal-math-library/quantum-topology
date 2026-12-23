import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.FirstTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MorphismIso
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionComplete

/-!
# Invertibility of 2-morphisms inside a space of morphisms

In an injectively fibrant `n`-fold Segal space two 2-morphisms which agree in the space of all
1-morphisms, with free ends, lie in one component of the edges of their space of morphisms, since
the space of objects is constant in the second index. In particular one is invertible when the
other is.

## Main results

* `Canon.MultiSimplicialSpace.π₀_mk_edge_eq_of_homι`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (lift)
open SSet.modelCategoryQuillen

namespace Canon.MultiSimplicialSpace

/-- In an injectively fibrant diagram restriction along a monomorphism of indices with a
retraction is a Kan fibration. -/
theorem fibration_map_of_retraction {m : ℕ} {Z : MultiSimplicialSpace.{0} m}
    (hZ : IsInjectivelyFibrant Z) {j j' : MultiSimplex m} (i : j ⟶ j') (r : j' ⟶ j)
    (hir : i ≫ r = 𝟙 j) : Fibration (Z.map i.op) := by
  have : Mono (mapSpace.corepMap i.op) := by
    have : ∀ l, Mono ((mapSpace.corepMap i.op).app l) := fun l ↦ by
      have : ∀ s, Mono (((mapSpace.corepMap i.op).app l).app s) := fun s ↦
        (mono_iff_injective _).2 fun (u v : op j ⟶ l) h ↦ by
          have h' : r.op ≫ i.op ≫ u = r.op ≫ i.op ≫ v := congrArg (r.op ≫ ·) h
          rwa [← Category.assoc, ← op_comp, hir, op_id, Category.id_comp, ← Category.assoc,
            ← op_comp, hir, op_id, Category.id_comp] at h'
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have := (SSet.modelCategoryQuillen.fibration_iff _).1
    (mapSpace.fibration_precomp (mapSpace.corepMap i.op) hZ)
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    ((J.rlp.arrow_mk_iso_iff (Arrow.isoMk (mapSpace.evalCorep _ Z) (mapSpace.evalCorep _ Z)
      (mapSpace.precomp_corepMap i.op Z).symm)).1 this)

/-- The levels in the first direction of an injectively fibrant space are injectively fibrant. -/
theorem isInjectivelyFibrant_slice_obj {m : ℕ} {Z : MultiSimplicialSpace.{0} (m + 1)}
    (hZ : IsInjectivelyFibrant Z) (a : SimplexCategory) :
    IsInjectivelyFibrant (Z.slice.obj (op a)) := fun A B i hi hw u ↦ by
  have := mono_firstTensorMap i (𝟙 (SSet.stdSimplex.{0}.obj a))
  obtain ⟨ψ, hψ⟩ := hZ (firstTensorMap i (𝟙 (SSet.stdSimplex.{0}.obj a))) this
    (fun _ ↦ (hw _).tensorHom (IsWeakEquivalence.of_isIso _)) (spreadHom u)
  exact ⟨readHom ψ, by rw [← readHom_firstTensorMap_left, hψ, readHom_spreadHom]⟩

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 2)} {x y : X.Object}

/-- Two 2-morphisms in one component among the morphisms with free ends lie in one component of
the edges of their space of morphisms. -/
theorem π₀_mk_edge_eq_of_homι (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    {f h : (Hom x y).Object} {a b : (Hom f h).Object}
    (H : SSet.π₀.mk (Object.map (mapHom (homι x y) f h) a) =
      SSet.π₀.mk (Object.map (mapHom (homι x y) f h) b)) :
    SSet.π₀.mk (X := ((Hom x y).slice.obj (op ⦋1⦌)).obj (op (MultiSimplex.zero n))) a.1 =
      SSet.π₀.mk b.1 := by
  let Y := X.slice.obj (op ⦋1⦌)
  let k : MultiSimplex (n + 1) := (MultiSimplex.cons n).obj (⦋1⦌, MultiSimplex.zero n)
  let k₀ : MultiSimplex (n + 1) := (MultiSimplex.cons n).obj (⦋0⦌, MultiSimplex.zero n)
  let K : MultiSimplex (n + 2) := (MultiSimplex.cons (n + 1)).obj (⦋0⦌, k)
  let K₀ : MultiSimplex (n + 2) := (MultiSimplex.cons (n + 1)).obj (⦋0⦌, k₀)
  let e₀ : k₀ ⟶ k := (MultiSimplex.cons n).map
    (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _))
  let r₀ : k ⟶ k₀ := (MultiSimplex.cons n).map
    (Prod.mkHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _))
  let incl : K₀ ⟶ K := (MultiSimplex.cons (n + 1)).map (Prod.mkHom (𝟙 _) e₀)
  let v := X.map incl.op
  have hv : IsWeakEquivalence v := by
    refine (IsWeakEquivalence.comp_iff_right (f := X.map (MultiSimplex.toZero K).op)
      (isWeakEquivalence_map_toZero hN rfl)).1 ?_
    rw [← X.map_comp, ← op_comp, show incl ≫ MultiSimplex.toZero K = MultiSimplex.toZero K₀ from
      funext fun l ↦ Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _]
    exact isWeakEquivalence_map_toZero hN rfl
  have : SSet.KanComplex (X.obj (op K₀)) := IsInjectivelyFibrant.kanComplex_obj hX _
  have : Fibration v := fibration_map_of_retraction hX incl
    ((MultiSimplex.cons (n + 1)).map (Prod.mkHom (𝟙 _) r₀)) (by
      funext l
      cases l using Fin.cases with
      | zero => exact Category.comp_id (𝟙 (⦋0⦌ : SimplexCategory))
      | succ l =>
        cases l using Fin.cases with
        | zero => exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
        | succ l => exact Category.comp_id (𝟙 (⦋0⦌ : SimplexCategory)))
  have hY : IsInjectivelyFibrant Y → SSet.KanComplex ((Hom (X := Y) (f.map (homι x y))
      (h.map (homι x y))).obj (op (MultiSimplex.zero n))) := fun hY ↦
    (isInjectivelyFibrant_hom _ _ hY).kanComplex_obj _
  have := hY (isInjectivelyFibrant_slice_obj hX _)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq H
  let ē : SSet.Edge (X := (Y.slice.obj (op ⦋1⦌)).obj (op (MultiSimplex.zero n))) a.1.1 b.1.1 :=
    e.map ((homι (f.map (homι x y)) (h.map (homι x y))).app (op (MultiSimplex.zero n)))
  let p := lift (X.sourceMap.app (op k)) (X.targetMap.app (op k))
  let z : ((X.slice.obj (op ⦋0⦌)).obj (op k) ⊗ (X.slice.obj (op ⦋0⦌)).obj (op k)) _⦋0⦌ :=
    (objectSimplex x k, objectSimplex y k)
  have ends : ∀ c : (Hom f h).Object, p.app _ c.1.1 = z := fun c ↦ by
    have key : ∀ (w : X.Object) (t : ((X.slice.obj (op ⦋0⦌)).obj (op k)) _⦋0⦌),
        t ∈ (SSet.Subcomplex.ofSimplex (objectSimplex w k)).obj _ → t = objectSimplex w k :=
      fun w t ht ↦ by
        obtain ⟨θ, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 ht
        rw [Subsingleton.elim θ (𝟙 _), op_id, CategoryTheory.Functor.map_id]
        rfl
    exact Prod.ext (key x _ c.1.2.1) (key y _ c.1.2.2)
  -- the two ends of the path, seen in the objects, are null
  have null : ∀ (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) (w : X.Object),
      ((X.slice.map θ.op).app (op k₀)).app _ (((homι x y).app (op k₀)).app _
        (objectSimplex f (MultiSimplex.zero n))) = objectSimplex w k₀ →
      v.app _ (((X.slice.map θ.op).app (op k)).app _ ē.edge) =
        ((X.slice.obj (op ⦋0⦌)).obj (op k₀)).σ 0 (objectSimplex w k₀) := by
    intro θ w hw
    have hsrc : ((Y.slice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app
        (op (MultiSimplex.zero n))).app _ ē.edge =
        ((Y.slice.obj (op ⦋0⦌)).obj (op (MultiSimplex.zero n))).σ 0
          (objectSimplex (f.map (homι x y)) (MultiSimplex.zero n)) := by
      obtain ⟨η, hη⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.edge.2.1
      refine (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
        ((Y.slice.map θ.op).app (op (MultiSimplex.zero n))).app _ ē.edge)
          (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) by decide)).trans
            (hη.symm.trans ?_)
      rw [Subsingleton.elim η (SimplexCategory.σ 0)]
      rfl
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((X.slice.map θ.op).naturality e₀.op) _) ē.edge).symm.trans ?_
    refine (congrArg (((X.slice.map θ.op).app (op k₀)).app _) hsrc).trans ?_
    refine (NatTrans.naturality_apply ((X.slice.map θ.op).app (op k₀)) _ _).trans ?_
    refine congrArg (((X.slice.obj (op ⦋0⦌)).obj (op k₀)).σ 0) (Eq.trans ?_ hw)
    exact congrArg (((X.slice.map θ.op).app (op k₀)).app _) (map_degenerate (homι x y) f k₀).symm
  have hf : ∀ (i : Fin 2), ((X.slice.map (SimplexCategory.δ i).op).app (op k₀)).app _
      (((homι x y).app (op k₀)).app _ (objectSimplex f (MultiSimplex.zero n))) =
        objectSimplex (![y, x] i) k₀ := fun i ↦ by
    have key : ∀ (w : X.Object) (t : ((X.slice.obj (op ⦋0⦌)).obj (op k₀)) _⦋0⦌),
        t ∈ (SSet.Subcomplex.ofSimplex (objectSimplex w k₀)).obj _ → t = objectSimplex w k₀ :=
      fun w t ht ↦ by
        obtain ⟨η, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 ht
        rw [Subsingleton.elim η (𝟙 _), op_id, CategoryTheory.Functor.map_id]
        rfl
    fin_cases i
    · exact key y _ (objectSimplex f (MultiSimplex.zero n)).2.2
    · exact key x _ (objectSimplex f (MultiSimplex.zero n)).2.1
  have hvz : ∀ w : X.Object, v.app _ (objectSimplex w k) = objectSimplex w k₀ := fun w ↦
    map_degenerate_self w incl
  have rlp := hv.rlp_of_fibration
  have comp : ∀ (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) (w : X.Object)
      (q₀ : ((X.slice.map θ.op).app (op k)).app _ a.1.1 = objectSimplex w k)
      (q₁ : ((X.slice.map θ.op).app (op k)).app _ b.1.1 = objectSimplex w k),
      v.app _ (((X.slice.map θ.op).app (op k)).app _ ē.edge) =
        ((X.slice.obj (op ⦋0⦌)).obj (op k₀)).σ 0 (objectSimplex w k₀) →
      Nonempty (SSet.Edge.CompStruct ((ē.map ((X.slice.map θ.op).app (op k))).ofEq q₀ q₁)
        (SSet.Edge.id (objectSimplex w k)) (SSet.Edge.id (objectSimplex w k))) := by
    intro θ w q₀ q₁ hq
    refine SSet.exists_compStruct_of_rlp rlp
      ((SSet.Edge.CompStruct.idCompId (v.app _ (objectSimplex w k))).ofEq ?_ ?_ ?_)
    · refine Eq.trans ?_ hq.symm
      rw [SSet.Edge.id_edge, hvz]
      rfl
    · exact (SSet.Edge.ext_iff.mp (SSet.Edge.map_id _ v)).symm
    · exact (SSet.Edge.ext_iff.mp (SSet.Edge.map_id _ v)).symm
  have hδ : ∀ i : Fin 2, ∀ c : (Hom f h).Object,
      ((X.slice.map (SimplexCategory.δ i).op).app (op k)).app _ c.1.1 =
        objectSimplex (![y, x] i) k := fun i c ↦ by
    fin_cases i
    · exact congrArg Prod.snd (ends c)
    · exact congrArg Prod.fst (ends c)
  obtain ⟨s₀⟩ := comp (SimplexCategory.δ (1 : Fin 2)) x (hδ 1 a) (hδ 1 b) (null _ x (hf 1))
  obtain ⟨s₁⟩ := comp (SimplexCategory.δ (0 : Fin 2)) y (hδ 0 a) (hδ 0 b) (null _ y (hf 0))
  have := fibration_source_target hX k
  obtain ⟨e', he'⟩ := exists_edge_over_degenerate p ē (ends a) (ends b)
    (SSet.Edge.CompStruct.mk (s₀.simplex, s₁.simplex)
      (Prod.ext s₀.d₂ s₁.d₂) (Prod.ext s₀.d₀ s₁.d₀) (Prod.ext s₀.d₁ s₁.d₁))
  have mem : ∀ (w : X.Object) (t : ((X.slice.obj (op ⦋0⦌)).obj (op k)) _⦋1⦌),
      t = ((X.slice.obj (op ⦋0⦌)).obj (op k)).σ 0 (objectSimplex w k) →
        t ∈ (SSet.Subcomplex.ofSimplex (objectSimplex w k)).obj _ := fun w t ht ↦
    (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, ht.symm⟩
  exact SSet.π₀.sound (SSet.Edge.mk (X := (Hom x y).obj (op k))
    ⟨e'.edge, mem x _ (congrArg Prod.fst he'), mem y _ (congrArg Prod.snd he')⟩
    (Subtype.ext e'.src_eq) (Subtype.ext e'.tgt_eq))

end Canon.MultiSimplicialSpace
