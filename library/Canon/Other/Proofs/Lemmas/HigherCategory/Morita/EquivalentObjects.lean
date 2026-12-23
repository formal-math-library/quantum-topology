import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.LevelInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.Objects
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ParameterValue
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceTrans

/-!
# Objects with equivalent algebras

In the space of composite algebras of a diagram of quasicategories an algebra equivalent to that
of an object is the algebra of an object, in the same component: an equivalence is an invertible
family over the interval, and along these composite algebras stay composite.

## Main results

* `Canon.EnAlgebra.exists_object_π₀_eq_of_isEquivalentTo`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon.EnAlgebra

open MultiSimplex

variable {n : ℕ} {J : Type} [SmallCategory J] {F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {j : J}

/-- The parameters of a path of objects as chains of multi-simplices with an interval. -/
def toPathParameters : moritaDomain (fun _ ↦ ⦋0⦌ : MultiSimplex (n + 1)) ⦋1⦌ ⟶
    nerve (MultiSimplex n)ᵒᵖ ⊗ (Δ[1] : SSet.{0}) :=
  lift (fst _ _ ≫ nerveMap (Over.forget (MultiSimplex.zero n)).op) (snd _ _ ≫ snd _ _)

/-- An algebra equivalent to that of an object is the algebra of one in the same component. -/
theorem exists_object_π₀_eq_of_isEquivalentTo (hF : ∀ j c, SSet.Quasicategory ((F.obj j).obj c))
    (x : ((moritaSpace F).obj (j, op (fun _ ↦ ⦋0⦌ : MultiSimplex (n + 1)))) _⦋0⦌)
    (A : EnAlgebra (F.obj j)) (h : (ofObject x).1.IsEquivalentTo A.1.app) :
    ∃ y, ofObject y = A ∧ SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  let v₀ : MultiSimplex (n + 1) := fun _ ↦ ⦋0⦌
  let P := nerveMap (Over.forget (MultiSimplex.zero n)).op
  let e : NerveSection (moritaProjection v₀ ⦋1⦌) (F.obj j) :=
    { app := fun {m} z ↦ H.app ((toPathParameters (n := n)).app m z)
      compat := fun {m m'} g z ↦ (H.pullback (toPathParameters (n := n))).compat g z }
  have he₀ : ∀ i, e.atVertex i 0 = x.1.atVertex i 0 := fun i ↦
    NerveSection.ext (funext fun m ↦ funext fun c ↦ by
      refine (h₀ (P.app m c)).trans (eq_of_heq (NerveSection.app_heq x.1 ?_))
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · exact congrArg (fun G ↦ (show ComposableArrows _ _ from c) ⋙ G) forget_comp_intoZero
      · exact congrArg (fun k ↦ SSet.const (SSet.stdSimplex.obj₀Equiv.symm k) |>.app m c)
          (Subsingleton.elim (α := Fin 1) 0 i))
  have he₁ : ∀ i, e.atVertex i 1 = A.1.pullback P := fun i ↦
    NerveSection.ext (funext fun m ↦ funext fun c ↦ h₁ (P.app m c))
  have hedge : ∀ z : (moritaDomain v₀ ⦋1⦌) _⦋1⦌,
      (∃ a, z.1 = (nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (e.app (m := op ⦋1⦌) z)) := by
    rintro ⟨c, a, b⟩ ⟨a₀, ha₀⟩
    obtain rfl : c = _ := ha₀
    have key : ∀ {y y' : (nerve (MultiSimplex n)ᵒᵖ ⊗ (Δ[1] : SSet.{0})) _⦋1⦌}, y = y' →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌) y')) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌) y)) := by
      rintro y _ rfl hy
      exact hy
    have hn : P.app _ ((nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a₀) =
        (nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (P.app _ a₀) :=
      NatTrans.naturality_apply P (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a₀
    rcases NerveSection.interval_edge_cases b with rfl | ⟨i, rfl⟩
    · refine key ?_ (hH (P.app _ a₀))
      exact Prod.ext hn rfl
    · refine key ?_
        (H.isEquivalenceEdge_app_degenerate ((P.app _ a₀, SSet.stdSimplex.const 1 i _) :
          (nerve (MultiSimplex n)ᵒᵖ ⊗ (Δ[1] : SSet.{0})) _⦋0⦌))
      exact Prod.ext hn rfl
  have hlevel : ∀ {j' : J} (f : j ⟶ j'),
      IsMoritaFamily ((Functor.const (Discrete PUnit.{1})).obj (F.obj j')) (j := ⟨⟨⟩⟩)
        (e.push (F.map f)) := by
    intro j' f
    let s := (e.push (F.map f)).pullback (toMoritaDomain v₀ ⦋1⦌)
    have hs : ∀ z : ((nerve (Over (MultiSimplex.zero n))ᵒᵖ ⊗ SSet.stdSimplex.obj ⦋0⦌) ⊗
        (Δ[1] : SSet.{0})) _⦋1⦌, (∃ a, z.1 = (nerve (Over (MultiSimplex.zero n))ᵒᵖ ⊗
          SSet.stdSimplex.obj ⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app z)) :=
      fun z ⟨a, ha⟩ ↦ SSet.isEquivalenceEdge_mk'_app
        (hedge ((toMoritaDomain v₀ ⦋1⦌).app _ z) ⟨a.1, congrArg Prod.fst ha⟩) _
    have hx : IsMoritaFamily F (x.1.transport (F.map f) (𝟙 v₀) (𝟙 ⦋0⦌)) :=
      x.2.transport f (𝟙 _) (𝟙 _)
    have hxe : (x.1.transport (F.map f) (𝟙 v₀) (𝟙 ⦋0⦌)) = x.1.push (F.map f) :=
      (NerveSection.transport_id (x.1.push (F.map f)) :)
    rw [hxe] at hx
    have hzero : IsStablyCompositeLevel
        (s.atParam (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
      intro i
      obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
      have hxi := ((isMoritaFamily_iff_isFamily _).1 hx.toConst).1
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) (SSet.stdSimplex.obj₀Equiv.symm i)
      show NerveSection.IsStablyComposite ((e.atVertex i 0).push (F.map f))
      rw [he₀]
      exact hxi
    have hone := isStablyCompositeLevel_invariant (hF j') s hs _
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) hzero
    refine (isMoritaFamily_iff_isFamily _).2 ⟨fun r ↦ ?_, hs⟩
    obtain ⟨r, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective r
    match r with
    | 0 => exact hzero
    | 1 => exact hone
  have hfam : IsMoritaFamily F e := by
    have hid : e.push (F.map (𝟙 j)) = e := by
      rw [F.map_id]
      rfl
    refine ⟨fun i r ↦ ?_, fun z hz _ ↦ hedge z hz, fun j' f v' g i r ↦ ?_⟩
    · have := (hlevel (𝟙 j)).1 i r
      rwa [hid] at this
    · exact (hlevel f).2.2 (𝟙 _) g i r
  let w : ((moritaSpace F).obj (j, op v₀)) _⦋1⦌ := ⟨e, hfam⟩
  refine ⟨((moritaSpace F).obj (j, op v₀)).δ 0 w, ?_, SSet.π₀.sound ?_⟩
  · refine Subtype.ext (NerveSection.ext (funext fun m ↦ funext fun c ↦ ?_))
    refine Eq.trans ?_ (h₁ c)
    show ((F.map (𝟙 j)).app _).app m (e.app _) = _
    rw [F.map_id]
    refine eq_of_heq (NerveSection.app_heq H (Prod.ext rfl ?_))
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ rfl)))
  · refine SSet.Edge.mk w ?_ rfl
    refine ofObject_injective (Subtype.ext (NerveSection.ext (funext fun m ↦ funext fun c ↦ ?_)))
    refine Eq.trans ?_ (h₀ c)
    show ((F.map (𝟙 j)).app _).app m (e.app _) = _
    rw [F.map_id]
    refine eq_of_heq (NerveSection.app_heq H (Prod.ext rfl ?_))
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ rfl)))

end Canon.EnAlgebra
