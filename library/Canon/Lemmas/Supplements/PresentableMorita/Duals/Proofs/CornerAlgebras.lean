import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.InitialSections
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnitEnds

/-!
# Trivial ends are initial

The two ends of an algebra with trivial ends are initial among the algebras of their shape.

## Main definitions and results

* `InfinityCat.IsStronglyInitial.exists_triangle`
* `Supplements.pointShape`: the shapes `([0], J)`.
* `Supplements.endShape`: the ends of the interval, as maps of shapes.
* `Supplements.IsPushed.isStronglyInitial_end`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat Checks.MoritaMapping

noncomputable section

namespace InfinityCat

/-- Two edges from initial objects to the same object differ by an invertible one. -/
theorem IsStronglyInitial.exists_triangle {X : SSet.{u}} {a b c : X _⦋0⦌}
    (ha : IsStronglyInitial a) (hb : IsStronglyInitial b) (f : Edge a c) (g : Edge b c) :
    ∃ e : Edge a b, Nonempty e.InvStruct ∧ Nonempty (Edge.CompStruct e g f) := by
  obtain ⟨e, he⟩ := IsStronglyInitial.exists_invStruct ha hb
  obtain ⟨σ, h, hσ⟩ := exists_boundary_two e g f
  exact ⟨e, he, hσ.1 (ha 1 σ h)⟩

end InfinityCat

namespace Supplements

variable {m : ℕ} {C D : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {r : D ⟶ NDelta.{u} m} {t : D ⟶ C}

/-- The shapes `([0], J)`. -/
abbrev pointShape (m : ℕ) : (Fin m → SimplexCategory) ⥤ (Fin (m + 1) → SimplexCategory) :=
  (Functor.curry.obj (consFunctor m)).obj ⦋0⦌

/-- An end of the interval. -/
abbrev endShape (m : ℕ) (v : Fin 2) : pointShape m ⟶ wideShape m :=
  (Functor.curry.obj (consFunctor m)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)

/-- The collapse of the interval. -/
abbrev collapseShape (m : ℕ) : wideShape m ⟶ pointShape m :=
  (Functor.curry.obj (consFunctor m)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)

/-- The value of a map of two variables at a pair of edges is coCartesian if its values at each of
them, with one of the variables fixed, are. -/
theorem isCoCartesianEdge_app_of_edges_swap {n : ℕ} {q : C ⟶ NDelta.{u} n} (hq : InnerFibration q)
    {S T : SSet.{u}} (G : S ⊗ T ⟶ C) (s : S _⦋1⦌) (t : T _⦋1⦌)
    (ht : IsCoCartesianEdge q (G.app _ (S.σ 0 (S.δ 1 s), t)))
    (hs : IsCoCartesianEdge q (G.app _ (s, T.σ 0 (T.δ 0 t)))) :
    IsCoCartesianEdge q (G.app _ (s, t)) := by
  let x : (S ⊗ T) _⦋2⦌ := (S.σ 0 s, T.σ 1 t)
  have h₂ : (S ⊗ T).δ 2 x = (S.σ 0 (S.δ 1 s), t) := Prod.ext
    (δ_comp_σ_of_gt_apply (S := S) (i := (1 : Fin 2)) (j := 0) (by decide) s)
    (δ_comp_σ_succ_apply (S := T) 1 t)
  have h₁ : (S ⊗ T).δ 1 x = (s, t) :=
    Prod.ext (δ_comp_σ_succ_apply (S := S) 0 s) (δ_comp_σ_self_apply (S := T) 1 t)
  have h₀ : (S ⊗ T).δ 0 x = (s, T.σ 0 (T.δ 0 t)) := Prod.ext (δ_comp_σ_self_apply (S := S) 0 s)
    (δ_comp_σ_of_le_apply (S := T) (i := (0 : Fin 2)) (j := 0) (by decide) t)
  have h := IsCoCartesianEdge.comp_triangle hq (G.app _ x)
  rw [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply, h₀, h₁, h₂] at h
  exact h ht hs

/-- A value at an edge is coCartesian if the target has no cells. -/
theorem isCoCartesianEdge_of_isEmpty {n : ℕ} {q : C ⟶ NDelta.{u} n} {I : Fin n → SimplexCategory}
    (hq : IsDeltaMonoidal n q) {M : NDelta.over.{u} I ⟶ C} (hM : M ≫ q = NDelta.overProj.{u} I)
    (e : (NDelta.over.{u} I) _⦋1⦌)
    (he : IsEmpty (DeltaN.Cell (((NDelta.over.{u} I).δ 0 e).obj 0).unop.left.shape)) :
    IsCoCartesianEdge q (M.app _ e) := by
  refine IsCoCartesianFibration.isCoCartesianEdge_of_target hq.isCoCartesianFibration _ ?_
  have h : q.app _ (C.δ 0 (M.app _ e)) =
      NDelta.pt (((NDelta.over.{u} I).δ 0 e).obj 0).unop.left.shape := by
    rw [← δ_naturality_apply]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hM _) _).trans ?_
    exact ComposableArrows.ext₀ rfl
  exact (congrArg (fun v => trivialFibrations (toUnit (fibre q v : SSet.{u}))) h).mpr
    (trivialFibrations_toUnit_fibre hq he)

/-- **Trivial ends are initial.** -/
theorem IsPushed.isStronglyInitial_end {W : interval.{u} ⊗ D ⟶ C} (hW : IsPushed p r t W)
    (hp : IsDeltaMonoidal (m + 1) p) {J : Fin m → SimplexCategory} {X : NDelta.over.{u} J ⟶ D}
    {N : NDelta.over.{u} ((wideShape m).obj J) ⟶ C}
    (hN : intervalPair.{u} J ≫ N = interval.{u} ◁ X ≫ W) (hNp : N ≫ p = NDelta.overProj.{u} _)
    (v : Fin 2) {P : ∀ I : Fin (m + 1) → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop}
    {Y : (predAlg p P ((pointShape m).obj J) : SSet.{u}) _⦋0⦌}
    (hY : (homVertexEquiv _ C).symm Y.1 = overMap.{u} ((endShape m v).app J) ≫ N) :
    IsStronglyInitial Y := by
  have := hp.isCoCartesianFibration.1
  have h₀ : IsInitial (op (Over.mk (𝟙 (DeltaN.of.{u} ((pointShape m).obj J))))) :=
    initialOpOfTerminal Over.mkIdTerminal
  have hM : (overMap.{u} ((endShape m v).app J) ≫ N) ≫ p = NDelta.overProj.{u} _ := by
    rw [Category.assoc, hNp]
    rfl
  have hpt : (NDelta.overProj.{u} ((pointShape m).obj J)).app (op ⦋0⦌)
      (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} ((pointShape m).obj J)))))) =
        NDelta.pt ((pointShape m).obj J) := ComposableArrows.ext₀ rfl
  have hE {I : Fin (m + 1) → SimplexCategory} (h : I 0 = ⦋0⦌) : IsEmpty (DeltaN.Cell I) :=
    ⟨fun c => (congrArg (fun a : SimplexCategory => Fin a.len) h ▸ c 0 : Fin 0).elim0⟩
  refine isStronglyInitial_sectionsWith (q := p) (b := NDelta.overProj.{u} _) h₀ ?_ fun j => ?_
  · exact (congrArg (fun v => trivialFibrations (toUnit (fibre p v : SSet.{u}))) hpt).mpr
      (trivialFibrations_toUnit_fibre hp (hE rfl))
  · refine (congrArg (fun φ : NDelta.over.{u} ((pointShape m).obj J) ⟶ C =>
      IsCoCartesianEdge p (φ.app _ (nerve.edgeMk (h₀.to j)).edge)) hY).mpr ?_
    obtain ⟨x, hx⟩ := ((isIso_iff_bijective
      ((NDelta.overPair.{u} ((pointShape m).obj J)).app (op ⦋1⦌))).1 inferInstance).2
        (nerve.edgeMk (h₀.to j)).edge
    rw [← hx]
    let G := NDelta.overPair.{u} ((pointShape m).obj J) ≫ overMap.{u} ((endShape m v).app J) ≫ N
    have hG : G = (overMap.{u} (DeltaN.headMap ((endShape m v).app J)) ⊗ₘ
        overMap.{u} (DeltaN.tailMap ((endShape m v).app J))) ≫ interval.{u} ◁ X ≫ W := by
      exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ N)
        (NDelta.overPair_comp_map.{u} ((endShape m v).app J))).trans (Category.assoc _ _ _))).trans
          (congrArg ((overMap.{u} (DeltaN.headMap ((endShape m v).app J)) ⊗ₘ
            overMap.{u} (DeltaN.tailMap ((endShape m v).app J))) ≫ ·) hN)
    refine isCoCartesianEdge_app_of_edges_swap hp.isCoCartesianFibration.1 G x.1 x.2 ?_ ?_
    · refine isCoCartesianEdge_of_isEmpty hp hM _ (hE ?_)
      exact congrArg (fun z : (NDelta.over.{u} ((pointShape m).obj J)) _⦋1⦌ =>
        (z.obj 0).unop.left.shape 0) hx
    · rw [hG]
      refine (congrArg (fun d => IsCoCartesianEdge p (W.app _ ((overMap.{u}
        (DeltaN.headMap ((endShape m v).app J))).app _ x.1, d))) ?_).mp (hW.coCartesian _
          ((overMap.{u} (DeltaN.tailMap ((endShape m v).app J)) ≫ X).app _
            ((NDelta.over.{u} _).δ 0 x.2)))
      exact (σ_naturality_apply (overMap.{u} (DeltaN.tailMap ((endShape m v).app J)) ≫ X) 0 _).symm

end Supplements

end
