import Canon.ChainFactorization.DeligneCentre
import Canon.Lemmas.ChainFactorization.DeligneCentreProjection
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.JoinFamiliesMonoidal
import Canon.Lemmas.ChainFactorization.CubeAlgebras
import Canon.Lemmas.ChainFactorization.SelfCentre

/-!
# Centres of algebras over the little cubes in a join-semilattice

In a join-semilattice the centre of the algebra of `b` over the little `d`-cubes is the algebra
of `b` over the little `(d + 1)`-cubes, functorially: an ∞-groupoid of algebras is discrete.

## Main definitions and results

* `ChainFactorization.weightedMap_eq_gridProduct`: on products, the action of `b` on itself is
  the algebra of `b` over the little `(d + 1)`-cubes.
* `ChainFactorization.eq_of_mem_core`: the ∞-groupoid of algebras is discrete.
* `ChainFactorization.centreMap`: the map between the ∞-groupoids.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

variable {L : Type u} [SemilatticeSup L] [OrderBot L] {d : ℕ}

/-- The product of a grid with a family of unions of cubes has the family's cubes in each
interval. -/
theorem gridProduct_app_cubesVertex (g : CubeGrid.{u} 1) {m : ℕ} (k : Fin m → ℕ) :
    (gridProduct.{u} d).app (op ⦋0⦌)
        ((ComposableArrows.mk₀ g : (nerve (CubeGrid.{u} 1)) _⦋0⦌), cubesVertex k) =
      cubesVertex fun z : Fin (DeltaN.numCells g.shape * m) => k (finProdFinEquiv.symm z).2 :=
  Subtype.ext (FrOp.family_injective rfl)

/-- On products of grids and families, the action of an algebra on itself is the algebra of its
value at one cube over the little cubes of one dimension more. -/
theorem weightedMap_eq_gridProduct
    (B : (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) _⦋0⦌)
    {b : L} (hb : oneCubeValue B = b) :
    (gridModules ▷ (cubeFamilies.{u} d : SSet.{u})) ≫ weightedMap B isSelection_univ =
      gridProduct d ≫ cubeAlgebraMap (d + 1) b := by
  have hproj : ((gridModules ▷ (cubeFamilies.{u} d : SSet.{u})) ≫ weightedMap B isSelection_univ) ≫
      JoinFam.proj L = (gridProduct d ≫ cubeAlgebraMap (d + 1) b) ≫ JoinFam.proj L := by
    rw [Category.assoc, weightedMap_comp_proj, gridModules_whiskerRight_smashProj,
      Category.assoc, (isSymMonFunctor_cubeAlgebraMap b).1, gridProduct_comp_proj]
  refine JoinFam.hom_ext hproj ?_
  rintro ⟨x, s⟩
  obtain ⟨g, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨m, k, rfl⟩ := exists_eq_cubesVertex s
  have hm : (baseSet (cubeFamilies.proj.{u} d) (cubesVertex k)).card = m :=
    congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card) (FrOp.proj_app_vertex _)
  let z : Fin (DeltaN.numCells g.shape * m) → ℕ := fun z => k (finProdFinEquiv.symm z).2
  have hgm : gridModules.app (op ⦋0⦌) (ComposableArrows.mk₀ g : (nerve (CubeGrid.{u} 1)) _⦋0⦌) =
      (ComposableArrows.mk₀ (gridModulesFunctor.obj g) : (nerve ModuleFamily.{u}) _⦋0⦌) :=
    ComposableArrows.ext₀ rfl
  have hl : JoinFam.vertexFam ((((gridModules ▷ (cubeFamilies.{u} d : SSet.{u})) ≫
      weightedMap B isSelection_univ)).app _
        ((ComposableArrows.mk₀ g : (nerve (CubeGrid.{u} 1)) _⦋0⦌), cubesVertex k)) =
      JoinFam.vertexFam ((actionMap (selfAction B)).app _
        ((ComposableArrows.mk₀ (gridModulesFunctor.obj g) : (nerve ModuleFamily.{u}) _⦋0⦌),
          cubesVertex k)) := by
    rw [show actionMap (selfAction B) = weightedMap B isSelection_univ from
      (homVertexEquiv _ _).symm_apply_apply _, ← hgm]
    rfl
  have hr : JoinFam.vertexFam ((gridProduct d ≫ cubeAlgebraMap (d + 1) b).app _
      ((ComposableArrows.mk₀ g : (nerve (CubeGrid.{u} 1)) _⦋0⦌), cubesVertex k)) =
      JoinFam.vertexFam ((algebraFunctor (cubeAlgebra (d + 1) b)).app _ (cubesVertex z)) := by
    rw [algebraFunctor_cubeAlgebra, ← gridProduct_app_cubesVertex g k]
    rfl
  have hcr : (JoinFam.vertexFam ((gridProduct d ≫ cubeAlgebraMap (d + 1) b).app _
      ((ComposableArrows.mk₀ g : (nerve (CubeGrid.{u} 1)) _⦋0⦌), cubesVertex k))).card =
        DeltaN.numCells g.shape * m := by
    rw [hr]
    exact (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
      (congrArg (fun φ => φ.app (op ⦋0⦌) (cubesVertex z))
        (isSymMonFunctor_algebraFunctor (cubeAlgebra (d + 1) b)).1)).trans
      (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card) (FrOp.proj_app_vertex _))
  have hcl : (JoinFam.vertexFam ((((gridModules ▷ (cubeFamilies.{u} d : SSet.{u})) ≫
      weightedMap B isSelection_univ)).app _
        ((ComposableArrows.mk₀ g : (nerve (CubeGrid.{u} 1)) _⦋0⦌), cubesVertex k))).card =
        DeltaN.numCells g.shape * m :=
    (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
      (congrArg (fun φ => φ.app (op ⦋0⦌)
        ((ComposableArrows.mk₀ g : (nerve (CubeGrid.{u} 1)) _⦋0⦌), cubesVertex k)) hproj)).trans hcr
  refine ComposableArrows.ext₀ (JoinFam.ext_memOr hcl hcr ⊥ fun j => ?_)
  change JoinFam.memOr (JoinFam.vertexFam _) ⊥ j = JoinFam.memOr (JoinFam.vertexFam _) ⊥ j
  rw [hl, hr]
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective j
  refine Eq.trans ?_ ((cubeValue_eq (cubeAlgebra (d + 1) b) z _).trans (if_congr
    (by rw [show z (finProdFinEquiv (i, a)) = k a from
      congrArg k (congrArg Prod.snd (Equiv.symm_apply_apply _ (i, a)))]) rfl rfl)).symm
  rw [oneCubeValue_cubeAlgebra, ← hb]
  refine Eq.trans ?_ (cubeValue_eq B k a)
  have gen : ∀ (n : ℕ) (hn : (baseSet (cubeFamilies.proj.{u} d) (cubesVertex k)).card = n)
      (a : Fin n), JoinFam.memOr (JoinFam.vertexFam ((actionMap (selfAction B)).app _
        ((ComposableArrows.mk₀ (gridModulesFunctor.obj g) : (nerve ModuleFamily.{u}) _⦋0⦌),
          cubesVertex k))) ⊥ (finProdFinEquiv (i, a)) = algebraValue B (cubesVertex k) a := by
    rintro n rfl a
    exact (actionValue_weightedAction (cubesVertex k) isSelection_univ
      (gridModulesFunctor.obj g) i a).trans (if_pos ⟨i, Set.mem_univ _, rfl⟩)
  exact gen m hm a

/-- An edge of algebras raises the value at one cube. -/
theorem oneCubeValue_le_of_edge
    {B B' : (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) _⦋0⦌}
    (e : SSet.Edge B B') : oneCubeValue B ≤ oneCubeValue B' := by
  have h0 : (yonedaEquiv.symm e.edge).app _ (SSet.InitialVertex.V 0) = B := by
    refine Eq.trans ?_ e.src_eq
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ =>
      (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}).map θ.op e.edge)
      (by ext i; fin_cases i; rfl)
  have h1 : (yonedaEquiv.symm e.edge).app _ (SSet.InitialVertex.V 1) = B' := by
    refine Eq.trans ?_ e.tgt_eq
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ =>
      (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}).map θ.op e.edge)
      (by ext i; fin_cases i; rfl)
  have := JoinFam.le_of_edge inf_le_left (yonedaEquiv.symm e.edge)
    (cubesVertex fun _ : Fin 1 => 1) 0 ⊥
  refine le_of_eq_of_le (congrArg oneCubeValue h0).symm
    (le_of_le_of_eq (this (lt_of_lt_of_eq Nat.one_pos (Eq.symm ?_))) (congrArg oneCubeValue h1))
  exact (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
    (congrArg (fun φ => φ.app (op ⦋0⦌) (cubesVertex fun _ : Fin 1 => 1))
      (isSymMonFunctor_algebraFunctor ((yonedaEquiv.symm e.edge).app _ (SSet.InitialVertex.V 0))).1)).trans
    (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card) (FrOp.proj_app_vertex _))

/-- The ∞-groupoid of algebras is discrete: every simplex is degenerate on each of its
vertices. -/
theorem eq_of_mem_core {Δ : SimplexCategoryᵒᵖ}
    (t : (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}).obj Δ)
    (ht : t ∈ (core (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u})).obj Δ)
    (θ : ⦋0⦌ ⟶ Δ.unop) :
    t = (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}).map
      (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
        ((FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}).map θ.op t) := by
  let Q : SSet.{u} := (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u})
  have hv : ∀ i j : Fin (Δ.unop.len + 1), i ≤ j →
      Q.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op t =
        Q.map (SimplexCategory.const ⦋0⦌ Δ.unop j).op t := by
    intro i j hij
    let e : ⦋1⦌ ⟶ Δ.unop := SimplexCategory.mkOfLe i j hij
    obtain ⟨g, -, -, -⟩ := ht e
    have he := oneCubeValue_le_of_edge (SSet.Edge.mk' (Q.map e.op t))
    have hg := oneCubeValue_le_of_edge g
    have h1 : Q.δ 1 (Q.map e.op t) = Q.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op t := by
      change Q.map _ (Q.map _ t) = _
      rw [← Functor.map_comp_apply, ← op_comp]
      refine congrArg (fun φ : ⦋0⦌ ⟶ Δ.unop => Q.map φ.op t) ?_
      ext x
      fin_cases x
      rfl
    have h0 : Q.δ 0 (Q.map e.op t) = Q.map (SimplexCategory.const ⦋0⦌ Δ.unop j).op t := by
      change Q.map _ (Q.map _ t) = _
      rw [← Functor.map_comp_apply, ← op_comp]
      refine congrArg (fun φ : ⦋0⦌ ⟶ Δ.unop => Q.map φ.op t) ?_
      ext x
      fin_cases x
      rfl
    rw [← h1, ← h0]
    exact eq_of_oneCubeValue_eq (le_antisymm he hg)
  let F : (Δ[Δ.unop.len] : SSet.{u}) ⟶ Q := yonedaEquiv.symm t
  let G : (Δ[Δ.unop.len] : SSet.{u}) ⟶ Q := yonedaEquiv.symm
    (Q.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (Q.map θ.op t))
  refine yonedaEquiv.symm.injective (?_ : F = G)
  refine JoinFam.vertexSeparated inf_le_left F G fun y => ?_
  obtain ⟨ψ, rfl⟩ : ∃ ψ : ⦋0⦌ ⟶ Δ.unop, stdSimplex.objEquiv.symm ψ = y :=
    ⟨_, Equiv.symm_apply_apply _ y⟩
  change Q.map ψ.op t = Q.map ψ.op (Q.map _ (Q.map θ.op t))
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  have hc : (ψ ≫ SimplexCategory.const Δ.unop ⦋0⦌ 0) ≫ θ = θ := by
    rw [Subsingleton.elim (ψ ≫ SimplexCategory.const Δ.unop ⦋0⦌ 0) (𝟙 _), Category.id_comp]
  rw [hc, SimplexCategory.eq_const_of_zero ψ, SimplexCategory.eq_const_of_zero θ]
  rcases le_total (ψ.toOrderHom 0) (θ.toOrderHom 0) with h | h
  · exact hv _ _ h
  · exact (hv _ _ h).symm

/-- A map out of the ∞-groupoid of algebras given on the algebras. -/
def discreteMap {X : SSet.{u}}
    (f : (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) _⦋0⦌ → X _⦋0⦌) :
    (core (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) : SSet.{u}) ⟶ X where
  app Δ := ↾fun t => X.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
    (f ((FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ Δ.unop 0).op t.1))
  naturality Δ Δ' g := by
    ext t
    let Q : SSet.{u} := (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u})
    let θ : ⦋0⦌ ⟶ Δ.unop := SimplexCategory.const ⦋0⦌ Δ'.unop 0 ≫ g.unop
    have hv : Q.map θ.op t.1 = Q.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op t.1 := by
      conv_lhs => rw [eq_of_mem_core t.1 t.2 (SimplexCategory.const ⦋0⦌ Δ.unop 0)]
      rw [← Functor.map_comp_apply, ← op_comp,
        Subsingleton.elim (θ ≫ SimplexCategory.const Δ.unop ⦋0⦌ 0) (𝟙 _), op_id,
        Functor.map_id_apply]
    change X.map _ (f (Q.map _ (Q.map g t.1))) = X.map g (X.map _ (f _))
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply,
      show g ≫ (SimplexCategory.const ⦋0⦌ Δ'.unop 0).op = θ.op from rfl, hv]
    rfl

/-- On algebras the map is the given function. -/
theorem discreteMap_app_vertex {X : SSet.{u}}
    (f : (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) _⦋0⦌ → X _⦋0⦌)
    (B : (core (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) : SSet.{u}) _⦋0⦌) :
    (discreteMap f).app _ B = f B.1 := by
  change X.map _ (f ((FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}).map _ B.1)) = _
  rw [Subsingleton.elim (SimplexCategory.const (op ⦋0⦌).unop ⦋0⦌ 0) (𝟙 _), op_id,
    Functor.map_id_apply]
  exact congrArg f (Functor.map_id_apply _ _ _)

/-- Composition with a map is composition on the algebras. -/
theorem discreteMap_comp {X Y : SSet.{u}}
    (f : (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) _⦋0⦌ → X _⦋0⦌)
    (φ : X ⟶ Y) : discreteMap f ≫ φ = discreteMap fun B => φ.app _ (f B) := by
  ext Δ t
  exact NatTrans.naturality_apply φ _ _

/-- The inclusion of the ∞-groupoid of algebras is given by the algebras. -/
theorem discreteMap_val :
    discreteMap (fun B => B.1) =
      (core (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u})).ι ≫
        (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L)).ι := by
  ext Δ t
  exact (congrArg Subtype.val
    (eq_of_mem_core t.1 t.2 (SimplexCategory.const ⦋0⦌ Δ.unop 0))).symm

/-- The map that takes an algebra to the algebra of its value at one cube over the little cubes
of one dimension more. -/
def centreMap (L : Type u) [SemilatticeSup L] [OrderBot L] (d : ℕ) :
    (core (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) : SSet.{u}) ⟶
      (core (FunTensor (cubeFamilies.proj.{u} (d + 1)) (JoinFam.proj L) : SSet.{u}) : SSet.{u}) :=
  Subcomplex.lift (discreteMap fun B => cubeAlgebra (d + 1) (oneCubeValue B)) (by
    rintro Δ _ ⟨t, rfl⟩ e
    refine isInvertibleEdge_of_edge_eq (f := SSet.Edge.id
      (cubeAlgebra (d + 1) (oneCubeValue
        ((FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ Δ.unop 0).op t.1)))) ?_ (isInvertibleEdge_id _)
    change _ = (FunTensor (cubeFamilies.proj.{u} (d + 1)) (JoinFam.proj L) : SSet.{u}).map e.op
      ((FunTensor (cubeFamilies.proj.{u} (d + 1)) (JoinFam.proj L) : SSet.{u}).map _ _)
    rw [← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim (e ≫ SimplexCategory.const Δ.unop ⦋0⦌ 0) (SimplexCategory.σ 0)]
    rfl)

/-- The actions of the algebras on themselves. -/
def selfActionMap (L : Type u) [SemilatticeSup L] [OrderBot L] (d : ℕ) :
    (core (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) : SSet.{u}) ⟶
      (ihom (nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} d : SSet.{u}))).obj (nerve (JoinFam L)) :=
  discreteMap fun B => (selfAction B).1

/-- The actions of the algebras on themselves are symmetric monoidal in both variables. -/
theorem range_selfActionMap_le :
    Subcomplex.range (selfActionMap L d) ≤
      FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) (JoinFam.proj L) := by
  rintro Δ _ ⟨t, rfl⟩
  exact (FunBitensor _ _ _).map _ (selfAction _).2.1

/-- The actions of the algebras on themselves restrict to the algebras. -/
theorem selfActionMap_comp_pre :
    selfActionMap L d ≫
        (MonoidalClosed.pre (moduleInclusion (cubeFamilies.{u} d : SSet.{u}))).app _ =
      (core _).ι ≫ (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L)).ι := by
  rw [selfActionMap, discreteMap_comp, ← discreteMap_val]
  exact congrArg discreteMap (funext fun B => (vertex_mem_fibre_iff _ _ _).1 (selfAction B).2.2)

/-- Restricted to products of grids and families, the actions of the algebras on themselves
are the images of the algebras. -/
theorem selfActionMap_comp_pre_gridModules :
    selfActionMap L d ≫
        (MonoidalClosed.pre (gridModules ▷ (cubeFamilies.{u} d : SSet.{u}))).app _ =
      centreMap L d ≫ (core _).ι ≫
        (FunTensor (cubeFamilies.proj.{u} (d + 1)) (JoinFam.proj L)).ι ≫
          (MonoidalClosed.pre (gridProduct d)).app _ := by
  have h : centreMap L d ≫ (core _).ι ≫
      (FunTensor (cubeFamilies.proj.{u} (d + 1)) (JoinFam.proj L)).ι =
      discreteMap fun B => (cubeAlgebra (d + 1) (oneCubeValue B)).1 := by
    refine Eq.trans ?_ (discreteMap_comp
      (fun B => cubeAlgebra (d + 1) (oneCubeValue B)) (FunTensor _ _).ι)
    rfl
  rw [selfActionMap, discreteMap_comp, ← Category.assoc (core _).ι, ← Category.assoc, h,
    discreteMap_comp]
  refine congrArg discreteMap (funext fun B => JoinFam.symm_injective ?_)
  exact ((congrArg ((gridModules ▷ _) ≫ ·) ((homVertexEquiv _ _).symm_apply_apply _)).trans
    (weightedMap_eq_gridProduct B rfl)).trans
      (congrArg (gridProduct d ≫ ·) (algebraFunctor_cubeAlgebra _).symm)

end ChainFactorization
