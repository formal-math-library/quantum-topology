import Canon.Lemmas.InfinityCat.CommutativeModules.InertLift
import Canon.Lemmas.InfinityCat.CommutativeModules.Over
import Canon.Lemmas.Supplements.AlgebrasUnder.Tensors

/-!
# Algebras under an algebra are algebras among its modules

Let `A` be a commutative algebra in a symmetric monoidal infinity-category.  A map of commutative
algebras from `A` makes its target a commutative algebra among the modules over `A`, where the map
becomes the unit map of this algebra (Lurie, *Higher algebra*, Corollary 3.4.1.7).

## Main results

* `Supplements.AlgebrasUnder.exists_moduleMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.KanExtension

noncomputable section

namespace Supplements.AlgebrasUnder

open MarkedSet

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

section Insertion

variable {Φ : nerve MarkedSet.{u} ⟶ C}
  (hΦ : ∀ {a b : MarkedSet.{u}} (f : a ⟶ b), FinPtd.IsInert f.toHom →
    (∀ z z', f.toHom z = some z' → (a.IsMarked z ↔ b.IsMarked z')) →
      IsCoCartesianEdge q (Φ.app _ (nerve.edgeMk f).edge))

include hΦ

/-- Pushes to the ends of an inert map go to coCartesian edges, if every marked point of the last
set is the image of a marked point. -/
theorem isCoCartesianEdge_push (p : Pairs.{u} _⦋1⦌)
    (hp : NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2))
    (h : ∀ y', ((sets p).obj 1).IsMarked y' →
      ∃ y, (sets p).hom.toHom y = some y' ∧ ((sets p).obj 0).IsMarked y) :
    IsCoCartesianEdge q (Φ.app _ (push.app _ p)) := by
  let c : ComposableArrows MarkedSet.{u} 1 := push.app _ p
  refine (congrArg (fun e => IsCoCartesianEdge q (Φ.app _ e)) ?_).mpr
    (hΦ c.hom hp fun z z' hz => ?_)
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine ⟨IsPushed.map p (homOfLE (Fin.zero_le 1)) z z' hz, fun ⟨y', hy', hm'⟩ => ?_⟩
    obtain ⟨y, hy, hm⟩ := h y' hm'
    have e : (pushArrow p 0 y).bind c.hom.toHom = ((sets p).hom.toHom y).bind (pushArrow p 1) :=
      congrFun (pushArrow_naturality p (homOfLE (Fin.zero_le 1))) y
    rw [hy, Option.bind_some] at e
    obtain ⟨w, hw, hw'⟩ := Option.bind_eq_some_iff.1 (e.trans hy')
    obtain rfl : w = z := (hp z').unique hw' hz
    exact ⟨y, hw, hm⟩

/-- Marked sets give modules over the algebra at the points without a mark. -/
theorem exists_insertion [InnerFibration q] (hq : Φ ≫ q = nerveMap forget)
    (hA : nerveMap unmarked ≫ Φ = algebraSection q A) :
    ∃ N : nerve MarkedSet.{u} ⟶ (commutativeModulesOver q A : SSet.{u}),
      N ≫ commutativeModulesOver.proj q A = nerveMap forget ∧
      N ≫ (commutativeModulesOver q A).ι ≫ commutativeModules.forget q = Φ ∧
      nerveMap unmarked ≫ N = regularAlgebra q A ∧
      IsOperadMap (𝟙 _) (commutativeModulesOver.proj q A) (nerveMap allMarked ≫ N) := by
  have hs : IsOperadMap (𝟙 NFin.{u}) q (nerveMap unmarked ≫ Φ) :=
    hA ▸ isOperadMap_algebraSection q A
  obtain rfl : A = algebraOfOperadMap hs := Subtype.ext ((homVertexEquiv _ _).symm.injective
    (hA.symm.trans (algebraSection_algebraOfOperadMap hs).symm))
  have hinert : ∀ (x : (nerve MarkedSet.{u}) _⦋0⦌) (p : Pairs.{u} _⦋1⦌),
      p.1.1 = (nerve MarkedSet.{u}).σ 0 x →
        NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
          IsCoCartesianEdge q (Φ.app _ (push.app _ p)) := fun x p hx hp => by
    refine isCoCartesianEdge_push hΦ p hp fun y' hy' => ?_
    obtain ⟨⟨a, s⟩, hv⟩ := p
    obtain rfl : a = _ := hx
    exact ⟨y', congrArg (fun f : (x : ComposableArrows MarkedSet.{u} 0).obj 0 ⟶ x.obj 0 =>
      f.toHom y') ((x : ComposableArrows MarkedSet.{u} 0).map_id 0), hy'⟩
  let N := commutativeModules.insertion push (nerveMap unmarked) Φ
    ((congrArg (push ≫ ·) hq).trans push_forget)
    (fun _ p hp => congrArg (Φ.app _) (push_null p hp)) hinert hs
  have hN : N ≫ commutativeModulesOver.proj q _ = nerveMap forget :=
    commutativeModules.insertion_proj _ _ _ _ _ _ _
  refine ⟨N, hN, (commutativeModules.insertion_forget _ _ _ _ _ _ _).trans
    (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x =>
      congrArg (Φ.app n) (push_diagonal _ x rfl)),
    commutativeModules.section_comp_insertion _ _ _ _ _ _ _ rfl unmarked_push,
    congrArg (nerveMap allMarked ≫ ·) hN, fun e he => ⟨?_, ?_⟩⟩
  · exact (congrArg (fun φ => NFin.IsInertEdge
      (φ.app _ ((nerveMap allMarked).app _ e))) hN).mpr he.1
  · let x := (nerveMap allMarked.{u}).app _ e
    have hx := congrArg (fun φ : nerve MarkedSet.{u} ⟶ NFin.{u} => φ.app _ x) hN
    refine IsCoCartesianEdge.of_isPullback (commutativeModulesOver.isPullback_proj q _)
      (commutativeModules.isCoCartesianEdge_proj_of_inert _ (hx ▸ he.1) fun s h ⟨T, hT⟩ => ?_)
    let p : Pairs.{u} _⦋1⦌ := ⟨(x, s), hx.symm.trans h⟩
    have hv : commutativeModules.value (N.app _ x).1 s h = Φ.app _ (push.app _ p) :=
      congrArg (fun w => Φ.app _ (push.app _ w))
        (Subtype.ext (Prod.ext (SSet.yonedaEquiv.apply_symm_apply x) rfl))
    refine (congrArg (IsCoCartesianEdge q) hv).mpr (isCoCartesianEdge_push hΦ p ?_ fun y' _ => ?_)
    · exact hT ▸ (congrArg FinPtd.IsInert ((T : ComposableArrows FinPtd.{u} 0).map_id 0)).mpr
        fun j => ⟨j, rfl, fun _ h => Option.some.inj h⟩
    · obtain ⟨y, hy, -⟩ := he.1 y'
      exact ⟨y, hy, trivial⟩

end Insertion

variable {V : SSet.{u}} {q' : V ⟶ NFin.{u}} [IsSymmetricMonoidal q'] {U : V ⟶ C}
  (hU : IsOperadMap q' q U) {G : NFin.{u} ⊗ Δ[1] ⟶ V} (hG : G ≫ q' = fst _ _)
  (h₀ : IsOperadMap (𝟙 _) q' (ι₀ ≫ G)) (h₁ : IsOperadMap (𝟙 _) q' (ι₁ ≫ G))
  (hA : ι₀ ≫ G ≫ U = algebraSection q A)

include hU hG h₀ h₁ hA in
/-- **An algebra under `A` is an algebra among the modules over `A`**, with the given map as its
unit map.  The map of algebras may come from a symmetric monoidal infinity-category with a lax
symmetric monoidal functor `U`.  The unit map is the given map up to a natural equivalence that is
constant at `A`. -/
theorem exists_moduleMap [InnerFibration q] :
    ∃ H : NFin.{u} ⊗ Δ[1] ⟶ (commutativeModulesOver q A : SSet.{u}),
      H ≫ commutativeModulesOver.proj q A = fst _ _ ∧ ι₀ ≫ H = regularAlgebra q A ∧
        IsOperadMap (𝟙 _) (commutativeModulesOver.proj q A) (ι₁ ≫ H) ∧
          ∃ T : (NFin.{u} ⊗ Δ[1]) ⊗ Δ[1] ⟶ C,
            ι₀ ≫ T = H ≫ (commutativeModulesOver q A).ι ≫ commutativeModules.forget q ∧
              ι₁ ≫ T = G ≫ U ∧ IsInvertibleTransformation T ∧
                ι₀ ▷ Δ[1] ≫ T = fst _ _ ≫ algebraSection q A := by
  obtain ⟨Φ, hq, hΦA, hΦ, T, hT₀, hT₁, hT, hTA⟩ := exists_tensors hG h₀ h₁
  obtain ⟨N, hN, hNΦ, hNA, hNo⟩ := exists_insertion (Φ := Φ ≫ U) (q := q) (A := A)
    (fun {a b} f hf hm => (hU.2 _ ⟨(congrArg (fun φ : nerve MarkedSet.{u} ⟶ NFin.{u} =>
      NFin.IsInertEdge (φ.app _ (nerve.edgeMk f).edge)) hq).mpr hf, hΦ f hf hm⟩).2)
    ((congrArg (Φ ≫ ·) hU.1).trans hq) ((congrArg (· ≫ U) hΦA).trans hA)
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : InnerFibration q' := IsSymmetricMonoidal.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration q'
  have := quasicategory_of_innerFibration q
  refine ⟨marks ≫ N, congrArg (marks ≫ ·) hN, (congrArg (· ≫ N) ι₀_marks).trans hNA,
    (congrArg (fun φ : NFin.{u} ⟶ nerve MarkedSet.{u} => IsOperadMap (𝟙 _)
      (commutativeModulesOver.proj q A) (φ ≫ N)) ι₁_marks).mpr hNo, T ≫ U, ?_,
    congrArg (· ≫ U) hT₁, hT.image U, (congrArg (· ≫ U) hTA).trans (congrArg (fst _ _ ≫ ·) hA)⟩
  rw [Category.assoc, hNΦ]
  exact congrArg (· ≫ U) hT₀

end Supplements.AlgebrasUnder
