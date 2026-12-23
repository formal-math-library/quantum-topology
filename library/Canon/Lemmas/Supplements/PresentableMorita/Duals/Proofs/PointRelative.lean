import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.ContractibleFibresTrivial
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointEnds
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointFibres

/-!
# Lifted algebras over their ends

Lifted algebras with given ends form a coCartesian fibration over the composite algebras, as the
ends have contractible spaces of points.

## Main results

* `Supplements.IsMonoidalFibration.trivialFibrations_forgetAlg`: algebras without cells.
* `Supplements.IsMonoidalFibration.isCoCartesianFibration_relForget`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Supplements

/-- All edges are coCartesian for a trivial fibration. -/
theorem isCoCartesianEdge_of_rlp {X S : SSet.{u}} {p : X ⟶ S}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (e : X _⦋1⦌) :
    IsCoCartesianEdge p e := fun n σ τ w _ => by
  have := hp (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι inferInstance
  have sq : CommSq σ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι p τ := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- A map whose composite with a trivial fibration is a coCartesian fibration is one if it is an
inner fibration along which all edges lift to coCartesian ones of the composite. -/
theorem isCoCartesianFibration_of_comp_rlp {X Y S : SSet.{u}} [SSet.Quasicategory Y] {p : X ⟶ Y}
    {r : Y ⟶ S} (hp : SSet.InnerFibration p) (hr : (MorphismProperty.monomorphisms SSet.{u}).rlp r)
    (h : ∀ (x : X _⦋0⦌) (f : Y _⦋1⦌), Y.δ 1 f = p.app _ x →
      ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = f ∧ IsCoCartesianEdge (p ≫ r) e) :
    IsCoCartesianFibration p ∧ ∀ e, IsCoCartesianEdge p e ↔ IsCoCartesianEdge (p ≫ r) e := by
  have key : ∀ e, IsCoCartesianEdge p e ↔ IsCoCartesianEdge (p ≫ r) e := fun e =>
    ⟨fun he => he.comp_of_app (isCoCartesianEdge_of_rlp hr _),
      fun he => .of_comp hp he (isCoCartesianEdge_of_rlp hr _)⟩
  refine ⟨⟨hp, fun x f hf => ?_⟩, key⟩
  obtain ⟨e, hx, hef, he⟩ := h x f hf
  exact ⟨e, hx, hef, (key e).2 he⟩

/-- Products of trivial fibrations are trivial fibrations. -/
theorem rlp_tensorHom {X Y X' Y' : SSet.{u}} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f)
    (hg : (MorphismProperty.monomorphisms SSet.{u}).rlp g) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (f ⊗ₘ g) := fun A B i hi => ⟨fun {a b} sq => by
  have := hf i hi
  have := hg i hi
  have s₁ : CommSq (a ≫ fst _ _) i f (b ≫ fst _ _) :=
    ⟨by rw [Category.assoc, ← tensorHom_fst f g, reassoc_of% sq.w]⟩
  have s₂ : CommSq (a ≫ snd _ _) i g (b ≫ snd _ _) :=
    ⟨by rw [Category.assoc, ← tensorHom_snd f g, reassoc_of% sq.w]⟩
  refine ⟨⟨⟨lift s₁.lift s₂.lift, ?_, ?_⟩⟩⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, s₁.fac_left]
    · rw [Category.assoc, lift_snd, s₂.fac_left]
  · rw [lift_map, s₁.fac_right, s₂.fac_right]
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)⟩

namespace IsMonoidalFibration

variable {n : ℕ} {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (h : IsMonoidalFibration q w)
  (hn : 1 ≤ n) {k : SegalGamma} {I J : Fin n → SimplexCategory}

include hn in
/-- **Algebras of a shape without cells** have contractible spaces of points. -/
theorem trivialFibrations_forgetAlg {i : Fin n} (hi : (I i).len = 0) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (h.forgetAlg k I) := by
  have hr : IsInertPartition fun j : Fin 0 => cellsMap.{u} (𝟙 k) (j.elim0 : I ⟶ I) := by
    refine ⟨fun j => j.elim0, fun j => ?_⟩
    have hc : DeltaN.numCells I = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hj : (j : ℕ) < (FinPtd.ofGamma.{u}.obj k).card * DeltaN.numCells I := j.2
    rw [hc, mul_zero] at hj
    exact absurd hj (Nat.not_lt_zero _)
  have := h.quasicategory_composite k I
  refine (h.isCoCartesianFibration_forgetAlg k I).trivialFibrations_of_contractible fun t => ?_
  refine (h.isEquivalence_fibre_parts hn (fun j : Fin 0 => (j.elim0 : I ⟶ I))
    (fun j => j.elim0) hr t).trivialFibrations_toUnit ?_
  exact fun _ _ _ _ => ⟨fun _ => ⟨⟨⟨Pi.lift fun j => j.elim0, Pi.hom_ext _ _ fun j => j.elim0,
    toUnit_unique _ _⟩⟩⟩⟩

variable (g₁ g₂ : I ⟶ J)

/-- Lifted algebras over the algebras with lifts of the two ends. -/
def relForget : h.lifted k J ⟶ pullback
    (lift (h.restrComposite hn k g₁) (h.restrComposite hn k g₂))
    (h.forgetAlg k I ⊗ₘ h.forgetAlg k I) :=
  pullback.lift (h.forgetAlg k J) (lift (h.restrLifted hn k g₁) (h.restrLifted hn k g₂)) (by
    rw [comp_lift, lift_map, restrAlg_comp_forgetAlg h hn, restrAlg_comp_forgetAlg h hn])

section Ends

variable (hg₁ : ∀ i, Mono (g₁ i)) (hg₂ : ∀ i, Mono (g₂ i)) {i i' : Fin n}
  (hne : ∀ x y, g₁ i x ≠ g₂ i y) (hi : (I i').len = 0)

include hne in
/-- Disjoint parts of a shape have no common places. -/
theorem partMap_app_ne (d : SimplexCategoryᵒᵖ)
    (x y : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I).obj d) :
    (partMap k g₁).app d x ≠ (partMap k g₂).app d y := fun e =>
  Checks.MoritaMapping.overMap_app_ne.{u} hne d x.2 y.2 (Prod.ext_iff.1 e).2

include hg₁ hg₂ hne hi

/-- **Lifted algebras over their ends**: if the ends have no cells, then lifted algebras form a
coCartesian fibration over the algebras with lifts of the ends, with the same coCartesian maps. -/
theorem isCoCartesianFibration_relForget : IsCoCartesianFibration (h.relForget hn (k := k) g₁ g₂) ∧
    ∀ e, IsCoCartesianEdge (h.relForget hn (k := k) g₁ g₂) e ↔
      IsCoCartesianEdge (h.forgetAlg k J) e := by
  have ht : (MorphismProperty.monomorphisms SSet.{u}).rlp (h.forgetAlg k I) :=
    h.trivialFibrations_forgetAlg hn hi
  have sq := IsPullback.of_hasPullback (lift (h.restrComposite hn k g₁) (h.restrComposite hn k g₂))
    (h.forgetAlg k I ⊗ₘ h.forgetAlg k I)
  have hr := MorphismProperty.of_isPullback sq.flip (rlp_tensorHom ht ht)
  have := h.quasicategory_composite k J
  have := SSet.quasicategory_of_rlp hr
  have hρ : h.relForget hn (k := k) g₁ g₂ ≫ pullback.fst _ _ = h.forgetAlg k J :=
    pullback.lift_fst _ _ _
  have hρ' : h.relForget hn (k := k) g₁ g₂ ≫ pullback.snd _ _ =
      lift (h.restrLifted hn k g₁) (h.restrLifted hn k g₂) := pullback.lift_snd _ _ _
  have hc (g : I ⟶ J) (pr : h.lifted k I ⊗ h.lifted k I ⟶ h.lifted k I)
      (pr' : composite q k I ⊗ composite q k I ⟶ composite q k I)
      (e₁ : (h.forgetAlg k I ⊗ₘ h.forgetAlg k I) ≫ pr' = pr ≫ h.forgetAlg k I)
      (e₂ : lift (h.restrComposite hn k g₁) (h.restrComposite hn k g₂) ≫ pr' =
        h.restrComposite hn k g) {B : SSet.{u}} (τ : B ⟶ pullback
          (lift (h.restrComposite hn k g₁) (h.restrComposite hn k g₂))
          (h.forgetAlg k I ⊗ₘ h.forgetAlg k I)) :
      ((τ ≫ pullback.snd _ _) ≫ pr) ≫ h.forgetAlg k I =
        (τ ≫ pullback.fst _ _) ≫ h.restrComposite hn k g := by
    rw [Category.assoc, ← e₁, Category.assoc, ← pullback.condition_assoc, e₂, Category.assoc]
  have hext {B : SSet.{u}} {l : B ⟶ h.lifted k J} {τ : B ⟶ pullback
      (lift (h.restrComposite hn k g₁) (h.restrComposite hn k g₂))
      (h.forgetAlg k I ⊗ₘ h.forgetAlg k I)} (hl : l ≫ h.forgetAlg k J = τ ≫ pullback.fst _ _)
      (hl₁ : l ≫ h.restrLifted hn k g₁ = (τ ≫ pullback.snd _ _) ≫ fst _ _)
      (hl₂ : l ≫ h.restrLifted hn k g₂ = (τ ≫ pullback.snd _ _) ≫ snd _ _) :
      l ≫ h.relForget hn (k := k) g₁ g₂ = τ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hρ, hl]
    · rw [Category.assoc, hρ', comp_lift, hl₁, hl₂]
      exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
  rw [← hρ]
  refine isCoCartesianFibration_of_comp_rlp ?_ hr fun x f hf => ?_
  · rw [SSet.innerFibration_iff]
    rintro _ _ _ @⟨m, j, h₀, hj⟩
    refine ⟨fun {σ τ} s => ?_⟩
    obtain ⟨l, hla, hlb, hl₁, hl₂⟩ := h.exists_lifted_inner hn g₁ g₂ hg₁ hg₂ h₀ hj (a := σ)
      (b := τ ≫ pullback.fst _ _) (c₁ := (τ ≫ pullback.snd _ _) ≫ fst _ _)
      (c₂ := (τ ≫ pullback.snd _ _) ≫ snd _ _) (by rw [← hρ, reassoc_of% s.w])
      (hc g₁ _ _ (tensorHom_fst _ _) (lift_fst _ _) τ)
      (hc g₂ _ _ (tensorHom_snd _ _) (lift_snd _ _) τ)
      (by rw [← lift_fst (h.restrLifted hn k g₁) (h.restrLifted hn k g₂), ← hρ']
          simp only [Category.assoc]
          rw [reassoc_of% s.w])
      (by rw [← lift_snd (h.restrLifted hn k g₁) (h.restrLifted hn k g₂), ← hρ']
          simp only [Category.assoc]
          rw [reassoc_of% s.w])
      fun d x y _ e => absurd e (partMap_app_ne g₁ g₂ hne d x y)
    exact ⟨⟨⟨l, hla, hext hlb hl₁ hl₂⟩⟩⟩
  · let τ := SSet.yonedaEquiv.symm f
    let p₁ := pullback.fst (lift (h.restrComposite hn k g₁) (h.restrComposite hn k g₂))
      (h.forgetAlg k I ⊗ₘ h.forgetAlg k I)
    let p₂ := pullback.snd (lift (h.restrComposite hn k g₁) (h.restrComposite hn k g₂))
      (h.forgetAlg k I ⊗ₘ h.forgetAlg k I)
    have hx : τ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
        (h.relForget hn (k := k) g₁ g₂).app _ x := (yonedaEquiv_symm_app_zero f).trans hf
    obtain ⟨l, hlx, hlb, hl₁, hl₂, hlc⟩ := h.exists_lifted_edge hn g₁ g₂ hg₁ hg₂ (x := x)
      (b := τ ≫ pullback.fst _ _) (c₁ := (τ ≫ pullback.snd _ _) ≫ fst _ _)
      (c₂ := (τ ≫ pullback.snd _ _) ≫ snd _ _)
      ((congrArg (fun φ : h.lifted k J ⟶ composite q k J => φ.app _ x) hρ).symm.trans
        (congrArg (p₁.app (op ⦋0⦌)) hx).symm)
      (hc g₁ _ _ (tensorHom_fst _ _) (lift_fst _ _) τ)
      (hc g₂ _ _ (tensorHom_snd _ _) (lift_snd _ _) τ)
      (congrArg Prod.fst ((congrArg (fun φ : h.lifted k J ⟶ h.lifted k I ⊗ h.lifted k I =>
        φ.app _ x) hρ').symm.trans (congrArg (p₂.app (op ⦋0⦌)) hx).symm))
      (congrArg Prod.snd ((congrArg (fun φ : h.lifted k J ⟶ h.lifted k I ⊗ h.lifted k I =>
        φ.app _ x) hρ').symm.trans (congrArg (p₂.app (op ⦋0⦌)) hx).symm))
      (fun t => isCoCartesianEdge_of_rlp ht _) (fun t => isCoCartesianEdge_of_rlp ht _)
      fun d x y _ e => absurd e (partMap_app_ne g₁ g₂ hne d x y)
    refine ⟨SSet.yonedaEquiv l, ?_, ?_, ?_⟩
    · rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply, hlx]
    · rw [← SSet.yonedaEquiv_comp, hext hlb hl₁ hl₂, Equiv.apply_symm_apply]
    · rw [hρ]
      exact hlc _

end Ends

end IsMonoidalFibration

end Supplements

end
