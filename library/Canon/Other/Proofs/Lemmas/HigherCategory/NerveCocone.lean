import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.Order.Bounds.Basic

/-!
# Cocones in nerves of preorders

A cocone under a diagram in the nerve of a partial order is an upper bound of its values, and it
is a colimit cocone exactly when it is the least one.
-/

namespace SSet.NerveCocone

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

variable {X : SSet.{u}}

/-- The map out of the boundary of an edge given by two vertices. -/
noncomputable def boundaryOne (a b : X _⦋0⦌) : (∂Δ[1] : SSet) ⟶ X where
  app m := ↾fun s ↦ X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op
    (if stdSimplex.asOrderHom s.1 0 = 0 then a else b)
  naturality m m' f := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    have hs : ∀ i, stdSimplex.asOrderHom s.1 i = stdSimplex.asOrderHom s.1 0 := by
      intro i
      by_contra hne
      exact s.2 fun j ↦ by
        by_cases hj : stdSimplex.asOrderHom s.1 0 = j
        · exact ⟨0, hj⟩
        · exact ⟨i, by omega⟩
    change X.map _ (if stdSimplex.asOrderHom s.1 (f.unop.toOrderHom 0) = 0 then a else b) = _
    rw [hs]
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom]
    erw [← Functor.map_comp_apply]
    rfl

/-- An initial vertex maps to every vertex. -/
theorem edge_of_isInitialVertex {a : X _⦋0⦌} (ha : IsInitialVertex_o a) (b : X _⦋0⦌) :
    Nonempty (Edge a b) := by
  obtain ⟨σ, hσ⟩ := ha 0 (boundaryOne a b)
    ((congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ ↦ X.map g.op a) (Subsingleton.elim _ (𝟙 _))).trans (by simp))
  refine ⟨Edge.mk (yonedaEquiv σ) ?_ ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, hσ]
    exact (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ ↦ X.map g.op a) (Subsingleton.elim _ (𝟙 _))).trans (by simp)
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, hσ]
    exact (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ ↦ X.map g.op b) (Subsingleton.elim _ (𝟙 _))).trans (by simp)

variable {α : Type u} [Preorder α]

/-- Two maps into the nerve of a partial order agree when they agree on vertices. -/
theorem hom_ext_order {f g : X ⟶ nerve α}
    (h : ∀ x : X _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    nerve.ext_of_isThin (funext fun i ↦ ?_))
  have := congrArg nerveEquiv (h (X.map (SimplexCategory.const ⦋0⦌ m.unop i).op s))
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at this
  exact this

/-- An edge between equal elements is an equivalence and conversely. -/
theorem isEquivalenceEdge_iff {α : Type u} [PartialOrder α] {x y : ComposableArrows α 0}
    (e : (nerve α).Edge x y) :
    IsEquivalenceEdge_o e ↔ nerveEquiv x = nerveEquiv y := by
  refine ⟨fun ⟨I⟩ ↦ (leOfHom (nerve.homEquiv e)).antisymm (leOfHom (nerve.homEquiv I.inv)),
    fun h ↦ ?_⟩
  obtain rfl : x = y := ComposableArrows.ext₀ h
  refine ⟨(Edge.InvStruct.invStructId x).ofEq (nerve.ext_of_isThin (funext fun i ↦ ?_))⟩
  fin_cases i
  · exact congrArg nerveEquiv e.src_eq.symm
  · exact congrArg nerveEquiv e.tgt_eq.symm

variable {K : SSet.{u}} (F : K ⟶ nerve α)

/-- The values of a diagram at the vertices. -/
def values : Set α := Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (F.app _ k)

/-- The values of a diagram increase along edges. -/
theorem values_le {m : SimplexCategoryᵒᵖ} (k : K.obj m) {i j : Fin (m.unop.len + 1)} (h : i ≤ j) :
    nerveEquiv (F.app _ (K.map (SimplexCategory.const ⦋0⦌ m.unop i).op k)) ≤
      nerveEquiv (F.app _ (K.map (SimplexCategory.const ⦋0⦌ m.unop j).op k)) := by
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact leOfHom ((show ComposableArrows α m.unop.len from F.app m k).map (homOfLE h))

/-- A chain of upper bounds gives a map from the cylinder. -/
noncomputable def coneHom (m : SimplexCategory) (c : Fin (m.len + 1) →o α)
    (hc : ∀ i, c i ∈ upperBounds (values F)) :
    (K ⊗ stdSimplex.obj m) ⊗ Δ[1] ⟶ nerve α where
  app l := ↾fun p ↦ Monotone.functor
    (f := fun i ↦ if stdSimplex.asOrderHom p.2 i = 0
      then nerveEquiv (F.app _ (K.map (SimplexCategory.const ⦋0⦌ l.unop i).op p.1.1))
      else c ((stdSimplex.objEquiv p.1.2).toOrderHom i))
    (fun i j h ↦ by
      dsimp only
      split_ifs with hi hj hj
      · exact values_le F _ h
      · exact hc _ ⟨_, rfl⟩
      · have := (stdSimplex.asOrderHom p.2).monotone h
        rw [hj] at this
        exact absurd (Fin.le_zero_iff.1 this) hi
      · exact c.monotone ((stdSimplex.objEquiv p.1.2).toOrderHom.monotone h))
  naturality l l' g := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ nerve.ext_of_isThin (funext fun i ↦ ?_)
    change (if _ = 0 then nerveEquiv (F.app (op ⦋0⦌) (K.map _ (K.map g p.1.1))) else _) = _
    rw [← Functor.map_comp_apply]
    rfl

/-- A chain of upper bounds is a simplex of the space of cocones. -/
noncomputable def ofChain (m : SimplexCategory) (c : Fin (m.len + 1) →o α)
    (hc : ∀ i, c i ∈ upperBounds (values F)) : CoconeSimplex F (op m) where
  apex := c.monotone.functor
  hom := coneHom F m c hc
  hom_zero := hom_ext_order fun _ ↦ ComposableArrows.ext₀ <| by
    simp [coneHom, ι₀, stdSimplex.asOrderHom]
    rfl
  hom_one := hom_ext_order fun _ ↦ ComposableArrows.ext₀ <| by
    simp [coneHom, ι₁, stdSimplex.asOrderHom]
    rfl

/-- A cocone in the nerve of a partial order is known by its cone point. -/
theorem cocone_ext {m : SimplexCategoryᵒᵖ} {s t : CoconeSimplex F m} (h : s.apex = t.apex) :
    s = t := by
  refine CoconeSimplex.ext h (hom_ext_order fun p ↦ ?_)
  obtain ⟨q, r⟩ := p
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective r
  fin_cases i
  · exact (ConcreteCategory.congr_hom (congrArg (fun u ↦ NatTrans.app u (op ⦋0⦌)) s.hom_zero)
      q).trans (ConcreteCategory.congr_hom (congrArg (fun u ↦ NatTrans.app u (op ⦋0⦌))
        t.hom_zero) q).symm
  · have e : ι₁ ≫ s.hom = ι₁ ≫ t.hom := by rw [s.hom_one, t.hom_one, h]
    exact ConcreteCategory.congr_hom (congrArg (fun u ↦ NatTrans.app u (op ⦋0⦌)) e) q

/-- A map into the space of cocones of a partial order is known by its cone points. -/
theorem comp_apex_injective {f g : X ⟶ coconeSpace_o F}
    (h : f ≫ coconeSpace_o.apex F = g ≫ coconeSpace_o.apex F) : f = g :=
  NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    cocone_ext F (ConcreteCategory.congr_hom (congrArg (fun u ↦ NatTrans.app u l) h) s))

/-- The cone point of a vertex of the space of cocones. -/
noncomputable def point (η : (coconeSpace_o F) _⦋0⦌) : α := nerveEquiv ((coconeSpace_o.apex F).app _ η)

/-- Cone points are upper bounds. -/
theorem point_mem_upperBounds (η : (coconeSpace_o F) _⦋0⦌) :
    point F η ∈ upperBounds (values F) := by
  rintro _ ⟨k, rfl⟩
  let p : K ⊗ Δ[0] ⟶ nerve α := fst _ _ ≫ F
  let q : K ⊗ Δ[0] ⟶ nerve α := snd _ _ ≫ yonedaEquiv.symm η.apex
  let H : Homotopy p q :=
    { h := η.hom, rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim, h₀ := η.hom_zero, h₁ := η.hom_one }
  refine (leOfHom (nerve.homEquiv (C := α) (H.track (k, stdSimplex.obj₀Equiv.symm 0)))).trans_eq ?_
  exact congrArg nerveEquiv (ComposableArrows.ext₀ rfl)

/-- Colimit cocones in the nerve of a partial order are least upper bounds. -/
theorem isColimitCocone_iff (η : (coconeSpace_o F) _⦋0⦌) :
    IsColimitCocone_o η ↔ IsLUB (values F) (point F η) := by
  constructor
  · refine fun h ↦ ⟨point_mem_upperBounds F η, fun b hb ↦ ?_⟩
    obtain ⟨e⟩ := edge_of_isInitialVertex h (ofChain F ⦋0⦌ (OrderHom.const _ b) fun _ ↦ hb)
    exact leOfHom (nerve.homEquiv (e.map (coconeSpace_o.apex F)))
  · rintro ⟨-, hη⟩ m φ hφ
    let w : Fin (m + 2) → α := fun i ↦ point F
      (φ.app _ ⟨stdSimplex.obj₀Equiv.symm i, by rw [boundary_obj_eq_univ 0 (m + 1)]; trivial⟩)
    have hw : Monotone w := by
      intro i j hij
      obtain rfl | hi := eq_or_ne i 0
      · exact (congrArg (point F) hφ).le.trans (hη (point_mem_upperBounds F _))
      · let e : (∂Δ[m + 1] : SSet) _⦋1⦌ := ⟨stdSimplex.edge (m + 1) i j hij,
          (mem_boundary_iff_notMem_range _).2 ⟨0, by
            rintro ⟨k, hk⟩
            change ![i, j] k = 0 at hk
            fin_cases k
            · exact hi hk
            · exact hi (le_antisymm (hij.trans hk.le) (Fin.zero_le i))⟩⟩
        let a : ComposableArrows α 1 := (φ ≫ coconeSpace_o.apex F).app _ e
        have key : ∀ k : Fin 2, a.obj k = w (stdSimplex.asOrderHom e.1 k) := fun k ↦ by
          refine congrArg nerveEquiv ((NatTrans.naturality_apply (φ ≫ coconeSpace_o.apex F)
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op e).symm.trans ?_)
          refine congrArg ((φ ≫ coconeSpace_o.apex F).app _)
            (Subtype.ext (stdSimplex.obj₀Equiv.injective ?_))
          rfl
        have := leOfHom (a.map (homOfLE (show (0 : Fin 2) ≤ 1 by simp)))
        rw [key, key] at this
        exact this
    refine ⟨(yonedaEquiv (X := coconeSpace_o F) (n := ⦋m + 1⦌)).symm
      (ofChain F ⦋m + 1⦌ ⟨w, hw⟩ fun i ↦ point_mem_upperBounds F _), ?_⟩
    let c : CoconeSimplex F (op ⦋m + 1⦌) :=
      ofChain F ⦋m + 1⦌ ⟨w, hw⟩ fun i ↦ point_mem_upperBounds F _
    have hc : (yonedaEquiv (X := coconeSpace_o F) (n := ⦋m + 1⦌)).symm c ≫ coconeSpace_o.apex F =
        (yonedaEquiv (X := nerve α) (n := ⦋m + 1⦌)).symm c.apex :=
      yonedaEquiv_symm_comp (X := coconeSpace_o F) c (coconeSpace_o.apex F)
    refine comp_apex_injective F ((Category.assoc _ _ _).trans ?_)
    rw [hc]
    refine hom_ext_order fun x ↦ ?_
    obtain ⟨x, hx⟩ := x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    exact ComposableArrows.ext₀ rfl

end SSet.NerveCocone
