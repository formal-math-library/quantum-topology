import Canon.Lemmas.InfinityCat.SectionKan.Detection
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.EndClasses
import Canon.Lemmas.LanglandsSpectral.HK.Family.LastVertexExtension

/-!
# Maps of algebras that are kept outside a class of ends

Let a homotopy of maps from the objects of `Δⁿ` over a shape be given whose values at the cells
outside a class of ends are kept.  Then it starts at an algebra, and its values at these cells are
invertible.

## Main results

* `InfinityCat.EndClass.isInvertibleEdge_of_legEdges`: the values at the cells outside the class.
* `InfinityCat.EndClass.isDeltaAlg_start`: the start is an algebra.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.KanExtension

noncomputable section

namespace InfinityCat.EndClass

variable {n : ℕ} {I : Fin n → SimplexCategory} {Z : OverShape.{u} I → Prop} {C : SSet.{u}}
  {p : C ⟶ NDelta.{u} n}

/-- The edge of an arrow with times. -/
abbrev timed {x y : OverShape.{u} I × Fin 2} (f : x ⟶ y) :
    (nerve (OverShape.{u} I) ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
  (timesSplit (OverShape.{u} I) 1).app _ (ComposableArrows.mk₁ f)

/-- The arrows to the cells, with times. -/
theorem timed_leg_mem (b : OverShape.{u} I × Fin 2) (c : DeltaN.Cell b.1.unop.left.shape) :
    timed (leg Z ⟨b⟩ c).hom ∈ legEdges Z :=
  ⟨⟨b⟩, c, rfl⟩

/-- The marked edges are the arrows to the cells. -/
theorem eq_timed_leg {e : (nerve (OverShape.{u} I) ⊗ Δ[1] : SSet.{u}) _⦋1⦌}
    (he : e ∈ legEdges Z) : ∃ (b : OverShape.{u} I × Fin 2) (c : DeltaN.Cell b.1.unop.left.shape),
      e = timed (leg Z ⟨b⟩ c).hom := by
  obtain ⟨b, c, h⟩ := he
  refine ⟨b.obj, c, Eq.trans ?_ (congrArg ((timesSplit (OverShape.{u} I) 1).app _) h)⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (timesJoin_timesSplit (Q := OverShape.{u} I) 1) (op ⦋1⦌)) e).symm

/-- The arrow under an edge with times. -/
theorem timed_fst {x y : OverShape.{u} I × Fin 2} (f : x ⟶ y) :
    (timed f).1 = ComposableArrows.mk₁ f.1 :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An inert arrow to a cell is the arrow of a cell. -/
theorem exists_cellArrow {x : OverShape.{u} I} {g : DeltaN.corolla.{u} n ⟶ DeltaN.of I}
    (f : x ⟶ op (Over.mk g)) (hf : DeltaN.IsInert f.unop.left) :
    ∃ c, (ComposableArrows.mk₁ f : (nerve (OverShape.{u} I)) _⦋1⦌) =
      ComposableArrows.mk₁ (cellArrow x c) := by
  obtain ⟨c, hc⟩ := DeltaN.IsInert.exists_cellHom_eq hf
  have hg : DeltaN.cellHom.{u} _ c ≫ x.unop.hom = g :=
    (congrArg (· ≫ x.unop.hom) hc).trans (Over.w f.unop)
  subst hg
  exact ⟨c, congrArg ComposableArrows.mk₁
    (Quiver.Hom.unop_inj (Over.OverMorphism.ext hc.symm))⟩

/-- Edges with times are given by their arrows and times. -/
theorem timed_eq {x y y' : OverShape.{u} I × Fin 2} {f : x ⟶ y} {f' : x ⟶ y'}
    (h : (ComposableArrows.mk₁ f.1 : (nerve (OverShape.{u} I)) _⦋1⦌) = ComposableArrows.mk₁ f'.1)
    (ht : y.2 = y'.2) : timed f = timed f' := by
  refine Prod.ext ((timed_fst f).trans (h.trans (timed_fst f').symm)) ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  fin_cases i
  exacts [rfl, ht]

section Homotopy

variable (hp : IsDeltaMonoidal n p) {F : nerve (OverShape.{u} I) ⊗ Δ[1] ⟶ C}
  (hF : F ≫ p = fst _ _ ≫ NDelta.overProj.{u} I)
  (hM : ∀ e ∈ legEdges Z, IsCoCartesianEdge p (F.app (op ⦋1⦌) e))

include hp hF hM

/-- A homotopy is invertible at the cells outside the class of ends. -/
theorem isInvertibleEdge_of_legEdges {g : DeltaN.corolla.{u} n ⟶ DeltaN.of I}
    (hg : ¬ Z (op (Over.mk g))) :
    C.IsInvertibleEdge (F.app (op ⦋1⦌) (timed (x := (op (Over.mk g), 0)) (y := (op (Over.mk g), 1))
      (𝟙 _, homOfLE (Fin.zero_le _)))) := by
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  let b : OverShape.{u} I × Fin 2 := (op (Over.mk g), 0)
  obtain ⟨c, hc⟩ := exists_cellArrow (𝟙 b.1) ((inert.{u} I).id_mem b)
  have hb : b.1 = cellOver b.1 c :=
    congrArg (fun x : ComposableArrows (OverShape.{u} I) 1 => x.obj 1) hc
  have ht : cellTime Z b c = 1 := if_neg fun h => hg ((congrArg Z hb).mpr h)
  have e : timed (x := b) (y := (b.1, 1)) (𝟙 _, homOfLE (Fin.zero_le _)) =
      timed (leg Z ⟨b⟩ c).hom := timed_eq hc ht.symm
  have h₀ := hM _ (timed_leg_mem b c)
  rw [← e] at h₀
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hp.isCoCartesianFibration.1 (Edge.mk' _) h₀ ?_
  have hσ : p.app _ (F.app (op ⦋1⦌) (timed (x := b) (y := (b.1, 1))
      (𝟙 _, homOfLE (Fin.zero_le _)))) = (NDelta.{u} n).σ 0
        ((NDelta.overProj.{u} I).app _ (nerveEquiv.symm b.1)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋1⦌)) _).trans ?_
    refine (congrArg ((NDelta.overProj.{u} I).app (op ⦋1⦌)) (timed_fst _)).trans ?_
    refine Eq.trans (congrArg ((NDelta.overProj.{u} I).app (op ⦋1⦌)) ?_)
      (σ_naturality_apply (NDelta.overProj.{u} I) 0 _)
    exact ComposableArrows.ext₁ rfl rfl rfl
  rw [Edge.mk'_edge, hσ]
  exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- The start of a homotopy sends the arrows to the cells to coCartesian edges. -/
theorem isCoCartesianEdge_start (x : OverShape.{u} I) (c : DeltaN.Cell x.unop.left.shape) :
    IsCoCartesianEdge p ((lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ F).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (cellArrow x c))) := by
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  let y := cellOver x c
  let a : ((x, 0) : OverShape.{u} I × Fin 2) ⟶ (y, 0) := (cellArrow x c, 𝟙 _)
  have ha : (lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ F).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (cellArrow x c)) = F.app _ (timed a) := by
    refine congrArg (F.app (op ⦋1⦌)) (Prod.ext (timed_fst a).symm ?_)
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    fin_cases i <;> rfl
  rw [ha]
  by_cases hz : Z y
  · rw [show timed a = timed (leg Z ⟨(x, 0)⟩ c).hom from timed_eq rfl (if_pos hz).symm]
    exact hM _ (timed_leg_mem _ _)
  · let b : ((y, 0) : OverShape.{u} I × Fin 2) ⟶ (y, 1) := (𝟙 _, homOfLE (Fin.zero_le _))
    let G : nerve (OverShape.{u} I × Fin 2) ⟶ C := timesSplit _ 1 ≫ F
    let t : C _⦋2⦌ := G.app _ (ComposableArrows.mk₂ a b)
    have h₀ : C.δ 0 t = F.app _ (timed b) := (δ_naturality_apply G 0 _).symm.trans
      (congrArg (G.app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq _ _))
    have h₁ : C.δ 1 t = F.app _ (timed (a ≫ b)) := (δ_naturality_apply G 1 _).symm.trans
      (congrArg (G.app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq _ _))
    have h₂ : C.δ 2 t = F.app _ (timed a) := (δ_naturality_apply G 2 _).symm.trans
      (congrArg (G.app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq _ _))
    rw [← h₂]
    refine LanglandsSpectral.isCoCartesianEdge_first hp.isCoCartesianFibration.1 t
      (h₀ ▸ isInvertibleEdge_of_legEdges hp hF hM hz) ?_
    rw [h₁, show timed (a ≫ b) = timed (leg Z ⟨(x, 0)⟩ c).hom from
      timed_eq (congrArg ComposableArrows.mk₁ (Category.comp_id _)) (if_neg hz).symm]
    exact hM _ (timed_leg_mem _ _)

/-- **The start of a homotopy is an algebra.** -/
theorem isDeltaAlg_start : IsDeltaAlg (NDelta.overProj.{u} I) p
    (lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ F) := by
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have := hp.isCoCartesianFibration.1
  have : Quasicategory C := quasicategory_of_innerFibration p
  have hS : (lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ F) ≫ p =
      NDelta.overProj.{u} I := by
    rw [Category.assoc, hF, lift_fst_assoc, Category.id_comp]
  refine ⟨hS, fun e _ he => ?_⟩
  have h := SectionKan.mem_cartesianCondition_of_cells hp.isCoCartesianFibration
    (Over.forget (DeltaN.of.{u} I)).op _ hS (fun _ _ f => DeltaN.IsInert f.unop)
    (fun f g hf hg => DeltaN.IsInert.comp hg hf) cellOver cellArrow
    (fun x c => DeltaN.isInert_cellHom _ c)
    (fun x => exists_associatedFunctors_congr (s := NDelta.pt x.unop.left.shape)
      (φ := fun c => NDelta.cellEdge x.unop.left.shape c) (ComposableArrows.ext₀ rfl)
      (fun c => ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm) (hp.segal x.unop.left.shape))
    (fun a b i f hf => by
      obtain ⟨c, hc⟩ := exists_cellArrow f hf
      rw [hc]
      exact isCoCartesianEdge_start hp hF hM a c) e he
  rwa [Equiv.symm_apply_apply] at h

end Homotopy

end InfinityCat.EndClass
