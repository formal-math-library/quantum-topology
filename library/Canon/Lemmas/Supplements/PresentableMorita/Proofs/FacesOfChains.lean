/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FullyFaithfulChains
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ValueOfCells

/-!
# Chains in the fibres and their faces

Let `θ` be a map between the elements of two families of monoids in infinity-categories that keeps
coCartesian edges.  A lift of a family of diagrams to chains in the fibres is equivalent to a value
of `θ` as soon as its restrictions to the cells are: the objects of the lift are tuples, and each of
their members is the object of such a restriction.

## Main results

* `Supplements.exists_value_of_cells_along`: values of a map between families of monoids.
* `Supplements.exists_edge_chainValue`: the objects of the restrictions of a lift to chains.
* `Supplements.mk_mem_range_of_faces`: lifts whose restrictions to cells are equivalent to values.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace InfinityCat

/-- A coCartesian edge and one over an identity have a coCartesian composite over the base of the
first. -/
theorem exists_edge_comp_vertical {E S : SSet.{u}} [SSet.Quasicategory S] {q : E ⟶ S}
    (hq : SSet.InnerFibration q) {x y z : E _⦋0⦌} (e₁ : SSet.Edge x y) (e₂ : SSet.Edge y z)
    (h₁ : IsCoCartesianEdge q e₁.edge) (h₂ : IsCoCartesianEdge q e₂.edge)
    (h : q.app _ e₂.edge = S.σ 0 (q.app _ y)) :
    ∃ e : SSet.Edge x z, q.app _ e.edge = q.app _ e₁.edge ∧ IsCoCartesianEdge q e.edge := by
  have := hq
  have hy : S.δ 0 (q.app _ e₁.edge) = q.app _ y := (e₁.map q).tgt_eq
  have hz : q.app _ y = q.app _ z :=
    (SSet.δ_comp_σ_self_apply (i := 0) _).symm.trans ((congrArg (S.δ 0) h.symm).trans
      (e₂.map q).tgt_eq)
  obtain ⟨e, he, ⟨t⟩⟩ := exists_compStruct_over e₁ e₂
    (h := SSet.Edge.mk (q.app _ e₁.edge) (e₁.map q).src_eq (hy.trans hz))
    (SSet.Edge.CompStruct.mk (S.σ 1 (q.app _ e₁.edge)) (SSet.δ_comp_σ_succ_apply (i := 1) _)
      ((SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans
        ((congrArg (S.σ 0) hy).trans h.symm)) (SSet.δ_comp_σ_self_apply (i := 1) _))
  exact ⟨e, he, t.d₁ ▸ IsCoCartesianEdge.long_of_triangle hq t.simplex (t.d₂.symm ▸ h₁)
    (t.d₀.symm ▸ h₂)⟩

/-- The map from the elements of a restricted diagram keeps and reflects coCartesian edges. -/
theorem isCoCartesianEdge_elementsPull {K K' : SSet.{u}} (r : K' ⟶ K)
    (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
    (e : (catElements (SSet.uliftFunctor.map r ≫ p)) _⦋1⦌) :
    IsCoCartesianEdge (catElements.proj p) ((elementsPull CatObj.forget r p).app _ e) ↔
      IsCoCartesianEdge (catElements.proj _) e :=
  (isCoCartesianEdge_iff_isTransportEdge p).trans ((isTransportEdge_elementsPull _ _ _ _).trans
    (isCoCartesianEdge_iff_isTransportEdge _).symm)

end InfinityCat

namespace Supplements

open InfinityCat InfinityCat.Straightening

/-- In a family of monoids in infinity-categories, an object is a value of a map of elements, up to
equivalence, when its members over the cells are. -/
theorem exists_value_of_cells_along {n : ℕ} {K V : SSet.{u}} (s : NDelta.{u} n ⟶ K) {G : K ⟶ V}
    {φ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    {ψ : SSet.uliftFunctor.{u + 1, u}.obj V ⟶ CatInfty.{u}} {θ : catElements φ ⟶ catElements ψ}
    (hθ : θ ≫ catElements.proj ψ = catElements.proj φ ≫ G)
    (hc : ∀ e, IsCoCartesianEdge (catElements.proj φ) e →
      IsCoCartesianEdge (catElements.proj ψ) (θ.app _ e))
    (hφ : IsMonoidDiagram ((NDelta.uliftIso n).inv ≫ SSet.uliftFunctor.map s ≫ φ))
    (hψ : IsMonoidDiagram ((NDelta.uliftIso n).inv ≫ SSet.uliftFunctor.map (s ≫ G) ≫ ψ))
    (I : Fin n → SimplexCategory) (y : (catElements ψ) _⦋0⦌)
    (hy : (catElements.proj ψ).app _ y = (s ≫ G).app _ (NDelta.pt I))
    (h : ∀ c : DeltaN.Cell I, ∃ (x : (catElements φ) _⦋0⦌) (e : SSet.Edge y (θ.app _ x)),
      (catElements.proj φ).app _ x = s.app _ (NDelta.corolla n) ∧
        (catElements.proj ψ).app _ e.edge = (s ≫ G).app _ (NDelta.cellEdge I c).edge ∧
          IsCoCartesianEdge (catElements.proj ψ) e.edge) :
    ∃ (x : (catElements φ) _⦋0⦌) (e : SSet.Edge y (θ.app _ x)),
      (catElements.proj φ).app _ x = s.app _ (NDelta.pt I) ∧
        (catElements.proj ψ).app _ e.edge = V.σ 0 ((catElements.proj ψ).app _ y) ∧
          IsCoCartesianEdge (catElements.proj ψ) e.edge := by
  let P := elementsPull CatObj.forget s φ
  let Q := elementsPull CatObj.forget (s ≫ G) ψ
  have sq : IsPullback P (catElements.proj _) (catElements.proj φ) s := isPullback_elementsPull ..
  have sq' : IsPullback Q (catElements.proj _) (catElements.proj ψ) (s ≫ G) :=
    isPullback_elementsPull ..
  obtain ⟨θ', h₁, h₂⟩ : ∃ θ', θ' ≫ Q = P ≫ θ ∧ θ' ≫ catElements.proj _ = catElements.proj _ :=
    sq'.exists_lift _ _ ((Category.assoc _ _ _).trans ((congrArg (P ≫ ·) hθ).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) sq.w).trans (Category.assoc _ _ _)))))
  have hQ {d} (x) : Q.app d (θ'.app _ x) = θ.app _ (P.app _ x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) x
  have hp {d} (x) : (catElements.proj _).app d (θ'.app _ x) = (catElements.proj _).app d x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) x
  obtain ⟨y, rfl, hy'⟩ := exists_app_of_isPullback sq' y (NDelta.pt I) hy
  obtain ⟨x, e, he, hce⟩ := exists_value_of_cells hφ hψ h₂ (fun e he =>
    (isCoCartesianEdge_elementsPull _ _ _).1
      ((hQ e).symm ▸ hc _ ((isCoCartesianEdge_elementsPull _ _ _).2 he))) I y hy' fun c => by
    obtain ⟨x, e, hx, he, hce⟩ := h c
    obtain ⟨x, rfl, hx'⟩ := exists_app_of_isPullback sq x (NDelta.corolla n) hx
    obtain ⟨e', he', hce'⟩ := exists_app_of_isPullback sq' e.edge (NDelta.cellEdge I c).edge he
    refine ⟨x, SSet.Edge.mk e' (app_ext_of_isPullback sq' ?_ ?_) (app_ext_of_isPullback sq' ?_ ?_),
      hce', (isCoCartesianEdge_elementsPull _ _ _).1 (he' ▸ hce)⟩
    · exact (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ he').trans e.src_eq)
    · exact (SSet.δ_naturality_apply _ _ _).trans
        ((congrArg _ hce').trans ((NDelta.cellEdge I c).src_eq.trans hy'.symm))
    · exact (SSet.δ_naturality_apply _ _ _).trans
        ((congrArg _ he').trans (e.tgt_eq.trans (hQ x).symm))
    · exact (SSet.δ_naturality_apply _ _ _).trans
        ((congrArg _ hce').trans ((NDelta.cellEdge I c).tgt_eq.trans (hx'.symm.trans (hp x).symm)))
  refine ⟨_, (e.map Q).ofEq rfl (hQ x), ?_, ?_, (isCoCartesianEdge_elementsPull _ _ _).2 hce⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) x).trans (congrArg (s.app _) ?_)
    refine (hp x).symm.trans ((e.map (catElements.proj _)).tgt_eq.symm.trans ?_)
    exact (congrArg _ he).trans (SSet.δ_comp_σ_self_apply (i := 0) _)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq'.w _) e.edge).trans ?_
    exact (congrArg ((s ≫ G).app _) he).trans
      ((SSet.σ_naturality_apply (s ≫ G) 0 _).trans (congrArg (V.σ 0) hy.symm))

/-- **The objects of the restrictions of a lift to chains.**  An object of a lift is joined to that
of its restriction along `f` by a coCartesian edge over `f`. -/
theorem exists_edge_chainValue {V W X : SSet.{u}} (F : X ⊗ NDelta.{u} 2 ⟶ V) (w : W ⟶ V)
    (x : X.Elements) {K K' : Fin 3 → SimplexCategory} (f : K' ⟶ K)
    (i : (SSet.stdSimplex.{u}.obj (K' 2)) _⦋0⦌) (z : (((chainLifts F w).obj x).obj (op K)) _⦋0⦌) :
    ∃ e : SSet.Edge (chainValue F w x K ((SSet.stdSimplex.map (f 2)).app _ i) z)
        (chainValue F w x K' i ((((chainLifts F w).obj x).map f.op).app _ z)),
      w.app _ e.edge =
        (lift (SSet.const (X.map (SimplexCategory.const ⦋0⦌ x.1.unop 0).op x.2)) (𝟙 _) ≫ F).app _
          (nerve.edgeMk ((DeltaN.lift.{u} 2).map ((initFunctor 2).map f)).op).edge ∧
      IsCoCartesianEdge w e.edge := by
  let S := ((familyShapes X 2).obj (x, op ((initFunctor 2).obj K))).unop
  let g : S.left ⊗ Δ[0] ⟶ fibreChains w (K 2) := z.1
  let v : SSet.stdSimplex.{u}.obj x.1.unop _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ x.1.unop 0)
  let t : Δ[0] _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let a := (DeltaN.lift.{u} 2).map ((initFunctor 2).map f)
  let e₀ : SSet.Edge (X := NDelta.over.{u} ((initFunctor 2).obj K)) _ _ :=
    nerve.edgeMk (Over.homMk a : (Over.map a).obj (Over.mk (𝟙 _)) ⟶ Over.mk (𝟙 _)).op
  let e : SSet.Edge (X := S.left ⊗ Δ[0]) ((v, _), t) ((v, _), t) :=
    SSet.Edge.mk (((SSet.Edge.id v).edge, e₀.edge), (SSet.Edge.id t).edge)
      (Prod.ext (Prod.ext (SSet.Edge.id v).src_eq e₀.src_eq) (SSet.Edge.id t).src_eq)
      (Prod.ext (Prod.ext (SSet.Edge.id v).tgt_eq e₀.tgt_eq) (SSet.Edge.id t).tgt_eq)
  let j := (SSet.stdSimplex.map (f 2)).app _ i
  refine ⟨e.map (g ≫ (fibreChains w (K 2)).ι ≫ fst _ _ ≫ SSet.evalAt W j), ?_,
    isCoCartesianEdge_of_mem
      (mem_leftDiagrams.1 ((fibreChains.toDiagrams w (K 2)).app _ (g.app _ e.edge)).2 j)⟩
  have h : MonoidalClosed.curry (snd _ V) ≫ SSet.evalAt V j = 𝟙 V := by
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd]
  have h₁ : w.app _ ((SSet.evalAt W j).app _ (g.app _ e.edge).1.1) = (g.app _ e.edge).1.2 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.NerveCube.ihom_map_evalAt w j) _)
      _).symm.trans ((congrArg ((SSet.evalAt V j).app _) (g.app _ e.edge).2.1).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app h _) _))
  have h₂ : g ≫ (fibreChains w (K 2)).ι ≫ snd _ _ = fst _ _ ≫ S.hom ≫ F := z.2
  have h₃ : (g.app _ e.edge).1.2 = F.app _ (S.hom.app _ e.edge.1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋1⦌)) e.edge :)
  refine h₁.trans (h₃.trans (congrArg (F.app _) (Prod.ext ?_ ?_)))
  · refine (NatTrans.naturality_apply (SSet.yonedaEquiv.symm x.2) (SimplexCategory.σ 0).op v).trans
      ?_
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => X.map r.op (X.map _ x.2)) (Subsingleton.elim _ _)
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A cell of an object of `Δ²` and a vertex of a simplex give a morphism from `([1], [1], [0])`. -/
theorem exists_hom_cellEdge (K : Fin 3 → SimplexCategory)
    (c : DeltaN.Cell ((initFunctor 2).obj K)) (i : (SSet.stdSimplex.{u}.obj (K 2)) _⦋0⦌) :
    ∃ f : ![⦋1⦌, ⦋1⦌, ⦋0⦌] ⟶ K,
      (nerve.edgeMk ((DeltaN.lift.{u} 2).map ((initFunctor 2).map f)).op).edge =
        (NDelta.cellEdge _ c).edge ∧
      (SSet.stdSimplex.map (f 2)).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = i := by
  let f : ![⦋1⦌, ⦋1⦌, ⦋0⦌] ⟶ K := fun j => match j with
    | 0 => (SimplexCategory.mkOfSucc (c 0) : ⦋1⦌ ⟶ K 0)
    | 1 => (SimplexCategory.mkOfSucc (c 1) : ⦋1⦌ ⟶ K 1)
    | 2 => (SSet.stdSimplex.objEquiv i : ⦋0⦌ ⟶ K 2)
  have h {J : Fin 2 → SimplexCategory} (hJ : J = fun _ => ⦋1⦌) (g : J ⟶ (initFunctor 2).obj K)
      (hg : ∀ k, HEq (g k) (SimplexCategory.mkOfSucc (c k))) :
      (nerve.edgeMk ((DeltaN.lift.{u} 2).map g).op).edge = (NDelta.cellEdge _ c).edge := by
    subst hJ
    obtain rfl : g = fun k => SimplexCategory.mkOfSucc (c k) := funext fun k => eq_of_heq (hg k)
    rfl
  exact ⟨f, h (funext fun k => by fin_cases k <;> rfl) _ fun k => by fin_cases k <;> rfl,
    SSet.stdSimplex.objEquiv.injective ((congrArg (· ≫ SSet.stdSimplex.objEquiv i)
      (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (Category.id_comp _))⟩

variable {A : Type (u + 1)} [Category.{u} A] {V : SSet.{u + 1}} [SSet.Quasicategory V]
  {φ : SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve A ⊗ NDelta.{u + 1} 2) ⟶ CatInfty.{u + 1}}
  {ψ : SSet.uliftFunctor.{u + 2, u + 1}.obj V ⟶ CatInfty.{u + 1}}
  {G : nerve A ⊗ NDelta.{u + 1} 2 ⟶ V} {θ : catElements φ ⟶ catElements ψ}

/-- **A lift to chains is equivalent to a value of a map when its restrictions to cells are.** -/
theorem mk_mem_range_of_faces (hθ : θ ≫ catElements.proj ψ = catElements.proj φ ≫ G)
    (hc : ∀ e, IsCoCartesianEdge (catElements.proj φ) e →
      IsCoCartesianEdge (catElements.proj ψ) (θ.app _ e))
    (hφ : ∀ a : (nerve A) _⦋0⦌, IsMonoidDiagram ((NDelta.uliftIso 2).inv ≫
      SSet.uliftFunctor.map (lift (SSet.const a) (𝟙 _)) ≫ φ))
    (hψ : ∀ a : (nerve A) _⦋0⦌, IsMonoidDiagram ((NDelta.uliftIso 2).inv ≫
      SSet.uliftFunctor.map (lift (SSet.const a) (𝟙 _) ≫ G) ≫ ψ))
    {β : chainLifts (𝟙 _) (catElements.proj φ) ⟶ chainLifts G (catElements.proj ψ)}
    (hβ : ∀ x K (z : (((chainLifts G (catElements.proj ψ)).obj x).obj (op K)) _⦋0⦌),
      SSet.π₀.mk z ∈ Set.range (SSet.mapπ₀ ((β.app x).app (op K))) ↔
        ∀ i, ∃ (y : (catElements φ) _⦋0⦌)
          (e : SSet.Edge (chainValue G (catElements.proj ψ) x K i z) (θ.app _ y)),
          (catElements.proj φ).app _ y = startValue (𝟙 _) x (op K) ∧
            (catElements.proj ψ).app _ e.edge =
              V.σ 0 ((catElements.proj ψ).app _ (chainValue G (catElements.proj ψ) x K i z)) ∧
              IsCoCartesianEdge (catElements.proj ψ) e.edge)
    (x : (nerve A).Elements) (K : Fin 3 → SimplexCategory)
    (z : (((chainLifts G (catElements.proj ψ)).obj x).obj (op K)) _⦋0⦌)
    (hz : ∀ f : ![⦋1⦌, ⦋1⦌, ⦋0⦌] ⟶ K,
      SSet.π₀.mk ((((chainLifts G (catElements.proj ψ)).obj x).map f.op).app _ z) ∈
        Set.range (SSet.mapπ₀ ((β.app x).app (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])))) :
    SSet.π₀.mk z ∈ Set.range (SSet.mapπ₀ ((β.app x).app (op K))) := by
  refine (hβ x K z).2 fun i => ?_
  let s : NDelta.{u + 1} 2 ⟶ nerve A ⊗ NDelta.{u + 1} 2 :=
    lift (SSet.const ((nerve A).map (SimplexCategory.const ⦋0⦌ x.1.unop 0).op x.2)) (𝟙 _)
  refine exists_value_of_cells_along s hθ hc (hφ _) (hψ _) ((initFunctor 2).obj K) _ ?_ fun c => ?_
  · obtain ⟨e, he, -⟩ := exists_edge_chainValue G (catElements.proj ψ) x (𝟙 K) i z
    refine (e.map (catElements.proj ψ)).src_eq.symm.trans ((congrArg (V.δ 1) he).trans ?_)
    exact ((nerve.edgeMk _).map (s ≫ G)).src_eq
  · obtain ⟨f, hf, rfl⟩ := exists_hom_cellEdge K c i
    obtain ⟨y, e₂, hy, he₂, hce₂⟩ := (hβ x _ _).1 (hz f) (SSet.stdSimplex.obj₀Equiv.symm 0)
    obtain ⟨e₁, he₁, hce₁⟩ := exists_edge_chainValue G (catElements.proj ψ) x f
      (SSet.stdSimplex.obj₀Equiv.symm 0) z
    obtain ⟨e, he, hce⟩ := exists_edge_comp_vertical
      (isCoCartesianFibration_catElementsProj ψ).1 e₁ e₂ hce₁ hce₂ he₂
    exact ⟨y, e, hy.trans (congrArg (s.app _) ((nerve.edgeMk _).tgt_eq.symm.trans
      ((congrArg ((NDelta.{u + 1} 2).δ 0) hf).trans (NDelta.cellEdge _ c).tgt_eq))),
      he.trans (he₁.trans (congrArg ((s ≫ G).app _) hf)), hce⟩

end Supplements

end
