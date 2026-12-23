import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.StrictSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Weak equivalences read on fibres

A map of Kan fibrations over one Kan complex which is a weak equivalence on every fibre is one,
and a map of Kan complexes is one if its base change along a Kan fibration meeting every
component is one.

## Main results

* `Canon.IsWeakEquivalence.of_fibres`
* `Canon.IsWeakEquivalence.of_baseChange`
-/

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.IsWeakEquivalence

variable {B E E' P X Y : SSet.{u}}

/-- A map of Kan fibrations over a Kan complex which is a weak equivalence on every fibre is a
weak equivalence. -/
theorem of_fibres [SSet.KanComplex B] {p : E ⟶ B} {p' : E' ⟶ B} [Fibration p] [Fibration p']
    {f : E ⟶ E'} (w : f ≫ p' = p)
    (h : ∀ b : B _⦋0⦌, IsWeakEquivalence (pullback.map p (SSet.const (X := Δ[0]) b) p'
      (SSet.const b) f (𝟙 _) (𝟙 _) (by simp [w]) (by simp))) :
    IsWeakEquivalence f := by
  have : SSet.KanComplex E := isFibrant_of_fibration p
  have : SSet.KanComplex E' := isFibrant_of_fibration p'
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp f
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  let r := d.p ≫ p'
  have hr : d.i ≫ r = p := by rw [← Category.assoc, d.fac, w]
  rw [← d.fac]
  refine (IsWeakEquivalence.of_anodyne d.hi).comp (IsWeakEquivalence.of_rlp ?_)
  rw [SSet.rlp_monomorphisms]
  intro A₁ A₂ i hi
  obtain ⟨m⟩ := hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  let x₀ : (Δ[0] : SSet.{u}) ⟶ Δ[m] :=
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1)))
  let e := x₀ ≫ v
  let b := SSet.yonedaEquiv (e ≫ p')
  have hb : (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) = e ≫ p' :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const b)
  let g : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
  have := kanComplex_point.{u}
  let φ := pullback.map p g r g d.i (𝟙 _) (𝟙 _) (by simp [hr]) (by simp)
  let ψ := pullback.map r g p' g d.p (𝟙 _) (𝟙 _) (by simp [r]) (by simp)
  have hφ : IsWeakEquivalence φ := pullback_map_left (.of_anodyne d.hi) hr g
  have hψ : IsWeakEquivalence ψ := by
    refine (IsWeakEquivalence.comp_iff_right hφ).1 ?_
    have e : φ ≫ ψ = pullback.map p g p' g f (𝟙 _) (𝟙 _) (by simp [w]) (by simp) := by
      apply pullback.hom_ext <;>
        simp only [φ, ψ, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, Category.comp_id, d.fac]
    exact e ▸ h b
  have sq₁ : IsPullback (pullback.fst r g) ψ d.p (pullback.fst p' g) := by
    refine IsPullback.of_bot (h₃₁ := g) (v₂₂ := p') (v₂₁ := pullback.snd p' g) ?_
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback p' g)
    rw [pullback.lift_snd, Category.comp_id]
    exact IsPullback.of_hasPullback r g
  have : Fibration ψ := (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.of_isPullback sq₁ d.hp)
  have := fibration_pullback_snd p' g
  have : SSet.KanComplex (pullback p' g) := isFibrant_of_fibration (pullback.snd p' g)
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_fibre u v sq.w (by
    let t : (Δ[0] : SSet.{u}) ⟶ pullback p' g := pullback.lift e (𝟙 _) (by
      rw [Category.id_comp]; exact hb.symm)
    have ht : t ≫ pullback.fst p' g = e := pullback.lift_fst _ _ _
    have sq₂ := ((IsPullback.of_hasPullback ψ t).paste_horiz sq₁)
    rw [ht] at sq₂
    have := MorphismProperty.of_isPullback (IsPullback.of_hasPullback ψ t)
      hψ.rlp_of_fibration
    exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (Arrow.isoMk sq₂.isoPullback (Iso.refl _) (by
        simp only [Iso.refl_hom, Category.comp_id]
        exact sq₂.isoPullback_hom_snd))).1 this)
  exact CommSq.HasLift.mk' ⟨l, hl, hl'⟩

/-- A map of Kan complexes is a weak equivalence if its base change along a Kan fibration meeting
every component of the target is one. -/
theorem of_baseChange [SSet.KanComplex X] [SSet.KanComplex Y] {f : X ⟶ Y} {p : P ⟶ Y}
    [Fibration p] (hp : ∀ y : Y _⦋0⦌, ∃ z : P _⦋0⦌, SSet.π₀.mk (p.app _ z) = SSet.π₀.mk y)
    (h : IsWeakEquivalence (pullback.snd f p)) : IsWeakEquivalence f := by
  have : SSet.KanComplex P := isFibrant_of_fibration p
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp f
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  have : Fibration (pullback.fst d.p p) := fibration_pullback_fst _ _
  let a : pullback f p ⟶ pullback d.p p :=
    pullback.map f p d.p p d.i (𝟙 _) (𝟙 _) (by simp [d.fac]) (by simp)
  have ha : IsWeakEquivalence a := by
    refine of_isPullback_anodyne d.hi (p := pullback.fst d.p p) (c := pullback.fst f p) ?_
    refine IsPullback.of_right (h₁₂ := pullback.snd d.p p) (h₂₂ := d.p) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback d.p p).flip
    rw [pullback.lift_snd, Category.comp_id, d.fac]
    exact (IsPullback.of_hasPullback f p).flip
  have : Fibration (pullback.snd d.p p) := fibration_pullback_snd _ _
  have hs : IsWeakEquivalence (pullback.snd d.p p) := by
    refine (IsWeakEquivalence.comp_iff_right ha).1 ?_
    simp only [a, pullback.map, pullback.lift_snd, Category.comp_id]
    exact h
  rw [← d.fac]
  refine (IsWeakEquivalence.of_anodyne d.hi).comp (IsWeakEquivalence.of_rlp ?_)
  rw [SSet.rlp_monomorphisms]
  intro A₁ A₂ i hi
  obtain ⟨m⟩ := hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_fibre u v sq.w (by
    let e : (Δ[0] : SSet.{u}) ⟶ _ :=
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1))) ≫ v
    obtain ⟨z, hz⟩ := hp (SSet.yonedaEquiv e)
    obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq hz
    obtain ⟨y, -, hy'⟩ := exists_lift_edge p z 1 γ.edge γ.src_eq
    let t : (Δ[0] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm (P.δ 0 y)
    have ht : t ≫ p = e := SSet.yonedaEquiv.injective <| by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (NatTrans.naturality_apply p _ y).trans ((congrArg _ hy').trans γ.tgt_eq)
    have sq₂ := (IsPullback.of_hasPullback (pullback.snd d.p p) t).paste_horiz
      (IsPullback.of_hasPullback d.p p)
    rw [ht] at sq₂
    have := MorphismProperty.of_isPullback (IsPullback.of_hasPullback (pullback.snd d.p p) t)
      hs.rlp_of_fibration
    exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (Arrow.isoMk sq₂.isoPullback (Iso.refl _) (by
        simp only [Iso.refl_hom, Category.comp_id]
        exact sq₂.isoPullback_hom_snd))).1 this)
  exact CommSq.HasLift.mk' ⟨l, hl, hl'⟩

end Canon.IsWeakEquivalence
