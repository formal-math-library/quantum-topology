import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DiscreteMapping
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Triangles over an identity edge

In a strict Segal space, the triangles with first edge a given identity map to their long edges
by a trivial fibration, as do those with last edge a given identity.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- A map onto a fibre product restricts to a map between preimages of a point, with the same
stable properties. -/
theorem of_isPullback_restrict {W : MorphismProperty SSet.{u}} [W.IsStableUnderBaseChange]
    {T A B C : SSet.{u}} {u : T ⟶ A} {v : T ⟶ B} {p : A ⟶ C} {q : B ⟶ C} (w : u ≫ p = v ≫ q)
    {a : A _⦋0⦌} {c : C _⦋0⦌} (hc : p.app _ a = c)
    (φ : ((SSet.Subcomplex.ofSimplex a).preimage u : SSet.{u}) ⟶
      ((SSet.Subcomplex.ofSimplex c).preimage q : SSet.{u}))
    (hφ : φ ≫ ((SSet.Subcomplex.ofSimplex c).preimage q).ι =
      ((SSet.Subcomplex.ofSimplex a).preimage u).ι ≫ v)
    (h : W (pullback.lift u v w)) : W φ := by
  subst hc
  have mem : ∀ {S : SSet.{u}} (s : S _⦋0⦌) {l : SimplexCategoryᵒᵖ} (σ : S.obj l),
      σ ∈ (SSet.Subcomplex.ofSimplex s).obj l ↔
        σ = S.map (SimplexCategory.const l.unop ⦋0⦌ 0).op s := by
    intro S s l σ
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
    constructor
    · rintro ⟨f, rfl⟩
      exact congrArg (fun g : l.unop ⟶ ⦋0⦌ ↦ S.map g.op s) (Subsingleton.elim _ _)
    · exact fun h ↦ ⟨SimplexCategory.const _ _ 0, h.symm⟩
  let Q := (SSet.Subcomplex.ofSimplex (p.app _ a)).preimage q
  let j : (Q : SSet.{u}) ⟶ pullback p q := pullback.lift (SSet.const a) Q.ι (by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    exact (NatTrans.naturality_apply p _ a).trans ((mem _ _).1 s.2).symm)
  refine MorphismProperty.of_isPullback (P := W) (f := j)
    (f' := ((SSet.Subcomplex.ofSimplex a).preimage u).ι) ?_ h
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · refine NatTrans.congr_app (pullback.hom_ext ?_ ?_ : _ ≫ pullback.lift u v w = φ ≫ j) l
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, SSet.comp_const]
      exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦ (mem _ _).1 s.2
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, hφ]
  · exact fun s t h ↦ Subtype.ext h.1
  · intro s t h
    have h₁ := congrArg ((pullback.fst p q).app l) h
    have h₂ := congrArg ((pullback.snd p q).app l) h
    simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, pullback.lift_fst,
      pullback.lift_snd, j] at h₁ h₂
    refine ⟨⟨s, (mem _ _).2 h₁⟩, rfl, Subtype.ext ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφ l) _).trans h₂

/-- The preimage of a point is the fibre over it. -/
theorem isPullback_preimage_ofSimplex {S T : SSet.{u}} (f : S ⟶ T) (t : T _⦋0⦌) :
    IsPullback ((SSet.Subcomplex.ofSimplex t).preimage f).ι
      (SSet.stdSimplex.isTerminalObj₀.from _) f (SSet.const t) := by
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun s t h ↦ Subtype.ext h.1, fun s u h ↦ ⟨⟨s, ?_⟩, rfl,
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    obtain ⟨j, hj⟩ := s.2
    exact hj.symm.trans (congrArg (fun j ↦ T.map j t)
      (Quiver.Hom.unop_inj (Subsingleton.elim (α := l.unop ⟶ ⦋0⦌) _ _)))
  · exact ⟨(SimplexCategory.const l.unop ⦋0⦌ 0).op, h.symm⟩

/-- The fibre of a Kan fibration over a point, as a subcomplex, is a Kan complex. -/
theorem kanComplex_preimage_ofSimplex {S T : SSet.{u}} (f : S ⟶ T) [Fibration f] (t : T _⦋0⦌) :
    SSet.KanComplex ((SSet.Subcomplex.ofSimplex t).preimage f : SSet.{u}) := by
  have := kanComplex_point
  let g := SSet.stdSimplex.isTerminalObj₀.from
    ((SSet.Subcomplex.ofSimplex t).preimage f : SSet.{u})
  have : Fibration g := (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.of_isPullback (isPullback_preimage_ofSimplex f t)
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
  exact isFibrant_of_fibration g

namespace SimplicialSpace

variable {X : SimplicialSpace.{u}}

/-- A fibration with a section of a trivial fibration as a section is trivial. -/
private theorem rlp_of_retraction {S T : SSet.{u}} [SSet.KanComplex S] {φ ψ : T ⟶ S}
    {s : S ⟶ T} (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ) (e : s ≫ φ = 𝟙 S)
    (e' : s ≫ ψ = 𝟙 S) [Fibration ψ] : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ := by
  refine IsWeakEquivalence.rlp_of_fibration ?_
  have hs : IsWeakEquivalence s := (IsWeakEquivalence.comp_iff_left (.of_rlp hφ)).1 (e ▸ .id _)
  exact (IsWeakEquivalence.comp_iff_right hs).1 (e' ▸ .id _)

/-- If `i` is the first or the last edge, a triangle whose edge `i` is an identity maps to its
long edge by a trivial fibration: the third edge does so and has the same section. -/
private theorem rlp_longEdge_aux {x : (X _⦋0⦌) _⦋0⦌} {i j : Fin 3} {e : Fin 2}
    [Fibration (X.face₁ e)] {p : X _⦋1⦌ ⟶ X _⦋0⦌} (hp : p.app _ (X.deg₀.app _ x) = x)
    (w : X.face₂ i ≫ p = X.face₂ j ≫ X.face₁ e)
    (hj : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.lift (X.face₂ i) (X.face₂ j) w))
    {p' : X _⦋1⦌ ⟶ X _⦋0⦌} (hp' : p'.app _ (X.deg₀.app _ x) = x)
    (w' : X.face₂ i ≫ p' = X.face₂ 1 ≫ X.face₁ e)
    (h₁ : J.rlp (pullback.lift (X.face₂ i) (X.face₂ 1) w'))
    (σ : X _⦋1⦌ ⟶ X _⦋2⦌) (σj : σ ≫ X.face₂ j = 𝟙 _) (σ₁ : σ ≫ X.face₂ 1 = 𝟙 _)
    (σi : σ ≫ X.face₂ i = X.face₁ e ≫ X.deg₀)
    (ψ : ((SSet.Subcomplex.ofSimplex (X.deg₀.app _ x)).preimage (X.face₂ i) : SSet.{u}) ⟶
      ((SSet.Subcomplex.ofSimplex x).preimage (X.face₁ e) : SSet.{u}))
    (hψ : ψ ≫ ((SSet.Subcomplex.ofSimplex x).preimage (X.face₁ e)).ι =
      ((SSet.Subcomplex.ofSimplex (X.deg₀.app _ x)).preimage (X.face₂ i)).ι ≫ X.face₂ 1) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ψ := by
  let T := (SSet.Subcomplex.ofSimplex (X.deg₀.app _ x)).preimage (X.face₂ i)
  let S := (SSet.Subcomplex.ofSimplex x).preimage (X.face₁ e)
  have := kanComplex_preimage_ofSimplex (X.face₁ e) x
  have : Fibration ψ :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (of_isPullback_restrict w' hp' ψ hψ h₁)
  have memj : SSet.Subcomplex.range (T.ι ≫ X.face₂ j) ≤ S := by
    rintro l _ ⟨⟨s, g, hg⟩, rfl⟩
    refine ⟨g, ?_⟩
    change (X _⦋0⦌).map g x = (X.face₂ j ≫ X.face₁ e).app l s
    rw [← w]
    exact (congrArg _ hp.symm).trans ((NatTrans.naturality_apply p g _).symm.trans
      (congrArg (p.app l) hg))
  let φ : (T : SSet.{u}) ⟶ (S : SSet.{u}) := SSet.Subcomplex.lift _ memj
  have memσ : SSet.Subcomplex.range (S.ι ≫ σ) ≤ T := by
    rintro l _ ⟨⟨f, g, hg⟩, rfl⟩
    refine ⟨g, ?_⟩
    change (X _⦋1⦌).map g _ = (σ ≫ X.face₂ i).app l f
    rw [σi]
    exact (NatTrans.naturality_apply X.deg₀ g x).symm.trans (congrArg (X.deg₀.app l) hg)
  refine rlp_of_retraction (s := SSet.Subcomplex.lift _ memσ) (φ := φ)
    (of_isPullback_restrict w hp φ rfl hj) ?_ ?_ <;>
    rw [← cancel_mono S.ι, Category.assoc, Category.id_comp]
  · change (S.ι ≫ σ) ≫ X.face₂ j = _
    rw [Category.assoc, σj, Category.comp_id]
  · rw [hψ]
    change (S.ι ≫ σ) ≫ X.face₂ 1 = _
    rw [Category.assoc, σ₁, Category.comp_id]

namespace IsStrictSegal

variable (hS : X.IsStrictSegal)

include hS

/-- The triangles with first edge an identity map to their long edges by a trivial fibration. -/
theorem rlp_longEdge_first (x : (X _⦋0⦌) _⦋0⦌)
    (ψ : ((SSet.Subcomplex.ofSimplex (X.deg₀.app _ x)).preimage (X.face₂ 2) : SSet.{u}) ⟶
      ((SSet.Subcomplex.ofSimplex x).preimage (X.face₁ 1) : SSet.{u}))
    (hψ : ψ ≫ ((SSet.Subcomplex.ofSimplex x).preimage (X.face₁ 1)).ι =
      ((SSet.Subcomplex.ofSimplex (X.deg₀.app _ x)).preimage (X.face₂ 2)).ι ≫ X.face₂ 1) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ψ :=
  haveI := hS.fibration_edge 1
  rlp_longEdge_aux (ConcreteCategory.congr_hom (NatTrans.congr_app σ_δ_zero _) x) _ hS.triangle
    (ConcreteCategory.congr_hom (NatTrans.congr_app σ_δ_one _) x) _ hS.horn₀ (X.σ (0 : Fin 2))
    (X.δ_comp_σ_self (i := (0 : Fin 2))) (X.δ_comp_σ_succ (i := (0 : Fin 2)))
    (X.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) ψ hψ

/-- The triangles with last edge an identity map to their long edges by a trivial fibration. -/
theorem rlp_longEdge_last (y : (X _⦋0⦌) _⦋0⦌)
    (ψ : ((SSet.Subcomplex.ofSimplex (X.deg₀.app _ y)).preimage (X.face₂ 0) : SSet.{u}) ⟶
      ((SSet.Subcomplex.ofSimplex y).preimage (X.face₁ 0) : SSet.{u}))
    (hψ : ψ ≫ ((SSet.Subcomplex.ofSimplex y).preimage (X.face₁ 0)).ι =
      ((SSet.Subcomplex.ofSimplex (X.deg₀.app _ y)).preimage (X.face₂ 0)).ι ≫ X.face₂ 1) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ψ := by
  have := hS.fibration_edge 0
  have swap : ∀ {W : MorphismProperty SSet.{u}} [W.RespectsIso] {u v : X _⦋2⦌ ⟶ X _⦋1⦌}
      {p q : X _⦋1⦌ ⟶ X _⦋0⦌} (w : u ≫ p = v ≫ q), W (pullback.lift u v w) →
      W (pullback.lift v u w.symm) := fun {W _ u v p q} w h ↦
    (W.arrow_mk_iso_iff (Arrow.isoMk' (pullback.lift u v w) (pullback.lift v u w.symm)
      (Iso.refl _) (pullbackSymmetry p q) (pullback.hom_ext (by
        simp [pullback.lift_fst, pullback.lift_snd])
        (by simp [pullback.lift_fst, pullback.lift_snd])))).1 h
  exact rlp_longEdge_aux (ConcreteCategory.congr_hom (NatTrans.congr_app σ_δ_one _) y) _
    (swap _ hS.triangle) (ConcreteCategory.congr_hom (NatTrans.congr_app σ_δ_zero _) y) _
    (swap _ hS.horn₂) (X.σ (1 : Fin 2)) (X.δ_comp_σ_succ (i := (1 : Fin 2)))
    (X.δ_comp_σ_self (i := (1 : Fin 2)))
    (X.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl) ψ hψ

end IsStrictSegal

end SimplicialSpace

end Canon
