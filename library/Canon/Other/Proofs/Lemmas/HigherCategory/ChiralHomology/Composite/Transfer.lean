import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeInjective
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalencePushforward
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts

/-!
# Composites along equivalent sections

Let a section over the maps into `k` be equivalent, after pulling back along `T : D ⥤ (Over k)ᵒᵖ`,
to a section `t`. Its bar construction at `φ` is a colimit when a cylinder in `D` lying finally
over the bar cylinder of `φ` gives a colimit with the values of `t`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon

open MultiSimplex

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k : MultiSimplex n}

variable {D J : Type} [SmallCategory D] [SmallCategory J] {T : D ⥤ (Over k)ᵒᵖ}

/-- The bar construction at `φ` of a section which along `T` is equivalent to `t` is a colimit
when a cylinder in `D`, lying over the bar cylinder along a final functor and constant at its end,
gives a colimit with the values of `t` pushed forward along the end points. -/
theorem exists_isColimitCylinder_barMap_of_isEquivalentTo [Nonempty J]
    [SSet.Quasicategory (F.obj (op (one n)))]
    {s : NerveSection (nerveMap (Over.forget k).op) F}
    {t : NerveSection (nerveMap (T ⋙ (Over.forget k).op)) F}
    (he : t.IsEquivalentTo fun {m} c ↦ s.app (m := m) (c ⋙ T))
    (φ : one n ⟶ k) (q : J ⥤ (BarIndex φ)ᵒᵖ)
    (hq : ∀ b, IsWeakEquivalence (terminal.from (nerve (StructuredArrow b q))))
    (C : Fin 2 × J ⥤ D)
    (hC : C ⋙ T = (𝟭 (Fin 2)).prod q ⋙ barCylinder φ ⋙
      (wideSubcategoryInclusion (activeOver k)).op)
    (d : D) (hd : Prod.sectR (1 : Fin 2) J ⋙ C = (Functor.const J).obj d)
    (β : C ⋙ T ⋙ (Over.forget k).op ⟶ (Functor.const (Fin 2 × J)).obj (op (one n)))
    (hβ : ∀ x, β.app x = (endsMap (T.obj (C.obj x)).unop.left).op)
    (hcol : SSet.IsColimitCylinder (nerveCylinder J ≫
        (t.pullback (nerveMap C)).pushforwardNerve (G := C ⋙ T ⋙ (Over.forget k).op) β)
      ((F.map (show (T ⋙ (Over.forget k).op).obj d ⟶ op (one n) from
          (endsMap (T.obj d).unop.left).op)).app _
        (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d)))) :
    ∃ z, SSet.IsColimitCylinder (barMap s φ) z := by
  obtain ⟨H, h₀, h₁, hH⟩ := he
  let s' : NerveSection (nerveMap (T ⋙ (Over.forget k).op)) F := s.pullback (nerveMap T)
  obtain ⟨L, hL⟩ := H.exists_homotopy_intervalPush (s := t) (t := s') h₀ h₁ C β
  have hLinv := H.isEquivalenceEdge_intervalPush hH C β L hL
  let C₀ : Discrete PUnit.{1} ⥤ D := (Functor.const _).obj d
  let b : (T ⋙ (Over.forget k).op).obj d ⟶ op (one n) := (endsMap (T.obj d).unop.left).op
  let β₀ : C₀ ⋙ T ⋙ (Over.forget k).op ⟶
      (Functor.const (Discrete PUnit.{1})).obj (op (one n)) :=
    { app := fun _ ↦ b
      naturality := fun _ _ _ ↦ (congrArg (· ≫ b) ((T ⋙ (Over.forget k).op).map_id d)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm) }
  obtain ⟨L₀, hL₀⟩ := H.exists_homotopy_intervalPush (s := t) (t := s') h₀ h₁ C₀ β₀
  let pt : (SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1}))) _⦋0⦌ :=
    ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩
  let e := L₀.track pt
  let L' := L.precomp (nerveCylinder J)
  have hι : (SSet.ι₁ : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⟶ _) ≫ nerveCylinder.{u} J =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (Prod.sectR (1 : Fin 2) J)) :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have hend : SSet.ι₁ ▷ Δ[1] ≫ L'.h = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
    show SSet.ι₁ ▷ Δ[1] ≫ nerveCylinder J ▷ Δ[1] ≫ L.h = _
    rw [← comp_whiskerRight_assoc, hι, hL, NerveSection.intervalPush_map,
      H.intervalPush_const d b _ _ hd fun x ↦ ?_]
    · rw [show e.edge = L₀.h.app _ ((SSet.Edge.id pt).edge, SSet.stdSimplex.objMk₁ 1) from rfl,
        hL₀]
    · show HEq (β.app (1, x)) b
      rw [hβ]
      exact congr_arg_heq (fun d' ↦ (endsMap (T.obj d').unop.left).op)
        (congrArg (fun P : J ⥤ D ↦ P.obj x) hd)
  have hsrc : ∀ (v : NerveSection (nerveMap (T ⋙ (Over.forget k).op)) F),
      ((v.pullback (nerveMap C₀)).pushforwardNerve (G := C₀ ⋙ T ⋙ (Over.forget k).op) β₀).app
        _ pt = (F.map b).app _ (v.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d)) := fun v ↦ by
    have key : ∀ (c c' : ComposableArrows D 0) (_ : c = c')
        (a : (T ⋙ (Over.forget k).op).obj c.right ⟶ op (one n))
        (a' : (T ⋙ (Over.forget k).op).obj c'.right ⟶ op (one n)), HEq a a' →
        (F.map a).app _ (v.app (m := op ⦋0⦌) c) = (F.map a').app _ (v.app (m := op ⦋0⦌) c') := by
      rintro c _ rfl a a' h
      rw [eq_of_heq h]
    exact key ((nerveMap C₀).app _ pt.down) (ComposableArrows.mk₀ d) (ComposableArrows.ext₀ rfl)
      (β₀.app pt.down.right) b HEq.rfl
  rw [← hsrc t] at hcol
  have h' := (SSet.IsColimitCylinder.iff_of_homotopy L' (hLinv.precomp _) e
    (H.isEquivalenceEdge_intervalPush hH C₀ β₀ L₀ hL₀ pt) hend).1 hcol
  have hk' : nerveCylinder J ≫
        (s'.pullback (nerveMap C)).pushforwardNerve (G := C ⋙ T ⋙ (Over.forget k).op) β =
      SSet.uliftFunctor.{u, 0}.map (nerveMap q) ▷ Δ[1] ≫ barMap s φ := by
    rw [← cylinderMap_barCylinder, NerveSection.whiskerRight_cylinderMap,
      NerveSection.cylinderMap]
    refine congrArg (nerveCylinder J ≫ ·) ?_
    have key : ∀ (P P' : Fin 2 × J ⥤ (Over k)ᵒᵖ) (_ : P = P')
        (γ : P ⋙ (Over.forget k).op ⟶ (Functor.const (Fin 2 × J)).obj (op (one n)))
        (γ' : P' ⋙ (Over.forget k).op ⟶ (Functor.const (Fin 2 × J)).obj (op (one n))),
        (∀ x, γ.app x = (endsMap (P.obj x).unop.left).op) →
        (∀ x, γ'.app x = (endsMap (P'.obj x).unop.left).op) →
        NerveSection.pushforwardNerve (G := P ⋙ (Over.forget k).op) (s.pullback (nerveMap P)) γ =
          NerveSection.pushforwardNerve (G := P' ⋙ (Over.forget k).op)
            (s.pullback (nerveMap P')) γ' := by
      rintro P _ rfl γ γ' h h'
      rw [show γ = γ' from NatTrans.ext (funext fun x ↦ (h x).trans (h' x).symm)]
    exact key (C ⋙ T) _ hC β _ hβ fun _ ↦ rfl
  rw [hk'] at h'
  have hbar := s.ι₁_cylinderMap (barCylinder φ) (op (⟨Over.mk φ⟩ : ActiveOver k)) fun _ ↦ rfl
  rw [cylinderMap_barCylinder] at hbar
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨H', hH', -⟩ := h'.exists_homotopy
  refine ⟨_, (SSet.IsColimitCylinder.precomp_iff (hbar.trans (congrArg SSet.const ?_)) _
    fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final q hq H H').1 h'⟩
  have := H'.h₁
  rw [hH', SSet.ι₁_comp_assoc, hbar, SSet.comp_const] at this
  simpa using ConcreteCategory.congr_hom (NatTrans.congr_app this (op ⦋0⦌))
    ⟨ComposableArrows.mk₀ j⟩

end Canon
