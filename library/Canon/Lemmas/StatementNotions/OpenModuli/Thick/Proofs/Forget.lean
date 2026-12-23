/-
Surfaces with filling systems and surfaces have the same homology.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Joined
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.Comparison
import Canon.Lemmas.StatementNotions.OpenModuli.ThickRetract

/-!
# Surfaces with and without filling systems

In characteristic zero the moduli of surfaces do not change in homology when the surfaces are given
chains of filling systems.

## Main results

* `StatementNotions.OpenModuli.isQuasiFullyFaithful_flaggedSurfacesToSurfaces`
-/

open CategoryTheory Simplicial ChainFactorization Opposite

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open SurfaceFamily OrientedSimplicialSet

variable {L : Type u} {T : OrientationTheory L} (hT : T.IsSmooth) {α β : OpenBoundary L}
  {K : Type u}

include hT in
/-- An edge from the thinnest strips to long strips. -/
theorem exists_edge_isLongStrip (α : OpenBoundary L) :
    ∃ x : FlaggedFamily T α.1 α.1 1 (Fin (1 + 1)),
      ((flaggedSystem T).hom α α).simplices.δ 1 ((flaggedSystem T).cls (n := 1) x) =
        (flaggedSystem T).strip 0 (.refl _) ∧
      ((flaggedSystem T).hom α α).degree
        (((flaggedSystem T).hom α α).simplices.δ 0 ((flaggedSystem T).cls (n := 1) x)) = 0 ∧
      (x.surface.comap (Fin.succAbove 0)).IsLongStrip := by
  obtain ⟨x, hx, hx'⟩ := exists_isStrip_isLongStrip hT α (Fin (1 + 1))
  have h := ((flaggedSystem T).map_cls (α := α) (β := α) (n := 1) (SimplexCategory.δ 1) x).trans
    ((flaggedSystem T).strip_eq (α := α) (β := α) (n := 0) (e := .refl _)
      (x := (flaggedSystem T).pull (c := ⦋0⦌) (c' := ⦋1⦌) (SimplexCategory.δ 1) x) hx).symm
  refine ⟨x, h, (OrientedSimplicialSet.degree_map _ (SimplexCategory.δ 0) _).trans ?_, hx'⟩
  rw [← OrientedSimplicialSet.degree_map _ (SimplexCategory.δ 1), h]
  exact (flaggedSystem T).category.degree_strip 0 _

/-- Composites with long strips are thick. -/
theorem exists_isThick_between {x : FlaggedFamily T α.1 α.1 1 (Fin (1 + 1))}
    {y : FlaggedFamily T β.1 β.1 1 (Fin (1 + 1))}
    (hx : (x.surface.comap (Fin.succAbove 0)).IsLongStrip)
    (hy : (y.surface.comap (Fin.succAbove 0)).IsLongStrip) (hp hq) (n : ℕ)
    (σ : ((flaggedSystem T).hom α β).simplices _⦋n⦌) :
    ∃ z : FlaggedFamily T α.1 β.1 n (Fin (n + 1)), z.surface.IsThick ∧
      (flaggedSystem T).cls (α := α) (β := β) (n := n) z = ((flaggedSystem T).category.between
        (p := ((flaggedSystem T).hom α α).simplices.δ 0 ((flaggedSystem T).cls (n := 1) x))
        (q := ((flaggedSystem T).hom β β).simplices.δ 0 ((flaggedSystem T).cls (n := 1) y))
        hp hq).toFun n σ := by
  obtain ⟨a, rfl⟩ := (flaggedSystem T).cls_surjective σ
  let θ : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  obtain ⟨Y, Z, i, j, i', j', hY, hZ, hZ'⟩ := exists_isThick a.surface hx hy θ.toOrderHom
  let e : ∀ {γ : OpenBoundary L}, FlaggedFamily T γ.1 γ.1 1 (Fin (1 + 1)) →
      FlaggedFamily T γ.1 γ.1 n (Fin (n + 1)) := fun w => (flaggedSystem T).pull (c' := ⦋0⦌) θ
    ((flaggedSystem T).pull (c := ⦋0⦌) (c' := ⦋1⦌) (SimplexCategory.δ 0) w)
  obtain ⟨b, rfl, i, j, hb⟩ := (e x).exists_isComposite_surface a hY
  obtain ⟨z, rfl, i', j', hz⟩ := b.exists_isComposite_surface (e y) hZ
  have key : ∀ {γ : OpenBoundary L} (w : FlaggedFamily T γ.1 γ.1 1 (Fin (1 + 1))),
      (flaggedSystem T).cls (α := γ) (β := γ) (n := n) (e w) =
        ((flaggedSystem T).hom γ γ).simplices.map θ.op
          (((flaggedSystem T).hom γ γ).simplices.δ 0 ((flaggedSystem T).cls (n := 1) w)) :=
    fun w => ((congrArg _ ((flaggedSystem T).map_cls (n := 1) (SimplexCategory.δ 0) w)).trans
      ((flaggedSystem T).map_cls θ _)).symm
  refine ⟨z, hZ', ?_⟩
  refine ((flaggedSystem T).comp_cls ⟨i', j', hz⟩).symm.trans (congrArg₂ _ (key y) ?_)
  exact ((flaggedSystem T).comp_cls ⟨i, j, hb⟩).symm.trans (congrArg _ (key x))

include hT in
/-- **Reduction to thick surfaces.** -/
theorem isHomologyIso_of_thickFlags [CommRing K] {d : ℤ} {S : OrientedCategory L}
    (F : (flaggedSurfaces T).Hom S) (hF : ∀ n, Function.Surjective ((F.map α β).toFun n))
    {Y : OrientedSimplicialSet.{u}} {j : Y.Hom (S.hom α β)}
    (hj : ∀ n, Function.Injective (j.toFun n)) {f : (thickFlags T α β).Hom Y}
    (hf : ∀ n σ, (F.map α β).toFun n σ.1 = j.toFun n (f.toFun n σ))
    (h : IsHomologyIso (boundary K d _) (boundary K d Y) (f.mapChains K d)) :
    IsHomologyIso (boundary K d ((flaggedSurfaces T).hom α β)) (boundary K d (S.hom α β))
      ((F.map α β).mapChains K d) := by
  obtain ⟨x, hx, hx₀, hx'⟩ := exists_edge_isLongStrip hT α
  obtain ⟨y, hy, hy₀, hy'⟩ := exists_edge_isLongStrip hT β
  exact F.isHomologyIso_of_between hF (i := inclusion) (fun n => Subtype.val_injective) hj hf
    hx hy hx₀ hy₀ (fun n σ => ⟨⟨_, exists_isThick_between hx' hy' hx₀ hy₀ n σ⟩, rfl⟩) h

include hT in
/-- **Filling systems** do not change the homology of the moduli of surfaces. -/
theorem isQuasiFullyFaithful_flaggedSurfacesToSurfaces [Field K] [CharZero K] (d : ℤ) :
    IsQuasiFullyFaithful ((flaggedSurfacesToSurfaces T).chainFunctor K d) := fun α β => by
  refine isHomologyIso_of_thickFlags hT (flaggedSurfacesToSurfaces T) (fun n τ => ?_)
    (j := inclusion) (fun n => Subtype.val_injective) (f := thickForget T α.1 β.1)
    (fun n σ => rfl) (isHomologyIso_thickForget hT K d)
  obtain ⟨⟨X, a⟩, rfl⟩ := (orientedSystem T).cls_surjective τ
  obtain ⟨d, κ, hκ⟩ := X.exists_isCutSystem
  let x : FlaggedFamily T α.1.1 β.1.1 n (Fin (n + 1)) :=
    { surface := X
      orientation := a
      flag := fun _ => _
      isFilling_flag := fun _ => (isFilling_iff (Classical.arbitrary _)).2 (hκ.isFillingSystem _)
      monotone_flag := monotone_const }
  exact ⟨_, flaggedSurfacesToSurfaces_cls x⟩

end StatementNotions.OpenModuli

end
