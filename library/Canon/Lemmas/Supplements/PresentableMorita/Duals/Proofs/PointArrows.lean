import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.RelativeHomotopy
import Canon.Lemmas.Supplements.PresentableMorita.Duals.FamilyPseudofunctor
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointRelative

/-!
# Arrows with points over their ends

A map of simplicial infinity-categories that forgets points is studied on the arrows with given ends
and on the triangles.  The arrows with points lie over the arrows with points of their ends, and the
triangles with points over the triangles with points of their short sides.

## Main definitions and results

* `Supplements.relEnds π`: arrows with points over arrows with points of the ends.
* `Supplements.HasTriangleLifts π`: points of the short sides of a triangle are points of it.
* `Supplements.isCoCartesianFibration_arrowsMap`
* `Supplements.isCoCartesianEdge_of_sides`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat
open Supplements.FamilyBicat
open SSet (ι₀ ι₁)

noncomputable section

namespace Supplements

variable {Ψ Φ : SimplicialObject SSet.{u}} (π : Ψ ⟶ Φ)

/-- Arrows with points over arrows with points of their ends. -/
def relEnds : Ψ _⦋1⦌ ⟶ pullback (segalFamilyEnds Φ) (π.app (op ⦋0⦌) ⊗ₘ π.app (op ⦋0⦌)) :=
  pullback.lift (π.app (op ⦋1⦌)) (segalFamilyEnds Ψ) (by
    rw [comp_lift, lift_map]
    exact congrArg₂ lift (π.naturality _).symm (π.naturality _).symm)

/-- An arrow without its points. -/
@[reassoc (attr := simp)]
theorem relEnds_fst : relEnds π ≫ pullback.fst _ _ = π.app (op ⦋1⦌) :=
  pullback.lift_fst _ _ _

/-- The ends of an arrow with points. -/
@[reassoc (attr := simp)]
theorem relEnds_snd : relEnds π ≫ pullback.snd _ _ = segalFamilyEnds Ψ :=
  pullback.lift_snd _ _ _

/-- The triangles with points lie over the triangles with points of their short sides by a trivial
fibration. -/
def HasTriangleLifts : Prop :=
  ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (a : A ⟶ Ψ _⦋2⦌) (t : B ⟶ Φ _⦋2⦌) (c₁ c₂ : B ⟶ Ψ _⦋1⦌),
    a ≫ π.app (op ⦋2⦌) = i ≫ t → a ≫ Ψ.δ 2 = i ≫ c₁ → a ≫ Ψ.δ 0 = i ≫ c₂ →
      c₁ ≫ π.app (op ⦋1⦌) = t ≫ Φ.δ 2 → c₂ ≫ π.app (op ⦋1⦌) = t ≫ Φ.δ 0 →
        c₁ ≫ Ψ.δ 0 = c₂ ≫ Ψ.δ 1 → ∃ l : B ⟶ Ψ _⦋2⦌, i ≫ l = a ∧ l ≫ π.app (op ⦋2⦌) = t ∧
          l ≫ Ψ.δ 2 = c₁ ∧ l ≫ Ψ.δ 0 = c₂

/-- Triangles with points move along homotopies of triangles that keep the short sides. -/
def HasTriangleHomotopies : Prop :=
  ∀ {B : SSet.{u}} (A : B.Subcomplex) (l : B ⟶ Ψ _⦋2⦌) (H : B ⊗ Δ[1] ⟶ Φ _⦋2⦌),
    ι₀ ≫ H = l ≫ π.app (op ⦋2⦌) → A.ι ▷ _ ≫ H = fst _ _ ≫ A.ι ≫ l ≫ π.app (op ⦋2⦌) →
      H ≫ Φ.δ 2 = fst _ _ ≫ l ≫ π.app (op ⦋2⦌) ≫ Φ.δ 2 →
        H ≫ Φ.δ 0 = fst _ _ ≫ l ≫ π.app (op ⦋2⦌) ≫ Φ.δ 0 →
          ∃ l' : B ⟶ Ψ _⦋2⦌, l' ≫ π.app (op ⦋2⦌) = ι₁ ≫ H ∧ A.ι ≫ l' = A.ι ≫ l ∧
            l' ≫ Ψ.δ 2 = l ≫ Ψ.δ 2 ∧ l' ≫ Ψ.δ 0 = l ≫ Ψ.δ 0

/-- The first side of a triangle ends where the second begins. -/
theorem δ_two_δ_zero (Φ : SimplicialObject SSet.{u}) :
    Φ.δ (2 : Fin 3) ≫ Φ.δ (0 : Fin 2) = Φ.δ (0 : Fin 3) ≫ Φ.δ (1 : Fin 2) :=
  (Φ.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide))

/-- The short sides of triangles. -/
abbrev spineMap (Φ : SimplicialObject SSet.{u}) :
    Φ _⦋2⦌ ⟶ pullback (Φ.δ (0 : Fin 2)) (Φ.δ (1 : Fin 2)) :=
  pullback.lift (Φ.δ (2 : Fin 3)) (Φ.δ (0 : Fin 3)) (δ_two_δ_zero Φ)

/-- Triangles are given by their short sides. -/
theorem IsSegalFamily.rlp_spineMap (hΦ : IsSegalFamily Φ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (spineMap Φ) :=
  hΦ.rlp_lift_of_eq (n := 2) (i := 1) (j := 1) rfl (a := SimplexCategory.δ 2)
    (b := SimplexCategory.δ 0) (c := SimplexCategory.δ 0) (d := SimplexCategory.δ 1)
    (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl (δ_two_δ_zero Φ)

variable {π} in
/-- Points of the short sides of a triangle are points of it, if triangles with points move along
homotopies. -/
theorem HasTriangleHomotopies.hasTriangleLifts (h : HasTriangleHomotopies π)
    (hΨ : IsSegalFamily Ψ) (hΦ : IsSegalFamily Φ) : HasTriangleLifts π := by
  intro A B i _ a t c₁ c₂ hat ha₁ ha₂ ht₁ ht₂ hc
  have hn : ∀ j, Ψ.δ j ≫ π.app (op ⦋1⦌) = π.app (op ⦋2⦌) ≫ Φ.δ j := fun j => π.naturality _
  have := hΨ.rlp_spineMap i inferInstance
  have sq : CommSq a i (spineMap Ψ) (pullback.lift c₁ c₂ hc) := ⟨pullback.hom_ext
    (by rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, ha₁])
    (by rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, ha₂])⟩
  let l := sq.lift
  have hl : i ≫ l = a := sq.fac_left
  have hl₁ : l ≫ Ψ.δ 2 = c₁ := by
    rw [← pullback.lift_fst (Ψ.δ (2 : Fin 3)) (Ψ.δ (0 : Fin 3)) (δ_two_δ_zero Ψ),
      reassoc_of% sq.fac_right, pullback.lift_fst]
  have hl₂ : l ≫ Ψ.δ 0 = c₂ := by
    rw [← pullback.lift_snd (Ψ.δ (2 : Fin 3)) (Ψ.δ (0 : Fin 3)) (δ_two_δ_zero Ψ),
      reassoc_of% sq.fac_right, pullback.lift_snd]
  have h₂ : (l ≫ π.app (op ⦋2⦌)) ≫ Φ.δ 2 = t ≫ Φ.δ 2 := by
    rw [Category.assoc, ← hn, reassoc_of% hl₁, ht₁]
  have h₀ : (l ≫ π.app (op ⦋2⦌)) ≫ Φ.δ 0 = t ≫ Φ.δ 0 := by
    rw [Category.assoc, ← hn, reassoc_of% hl₂, ht₂]
  obtain ⟨H, H₀, H₁, Hp, HA⟩ := exists_interval_homotopy_rel hΦ.rlp_spineMap
    (J := Δ[1]) (v₀ := SSet.stdSimplex.obj₀Equiv.symm 0) (v₁ := SSet.stdSimplex.obj₀Equiv.symm 1)
    (fun e => absurd (SSet.stdSimplex.obj₀Equiv.symm.injective e) (by decide))
    (f := l ≫ π.app (op ⦋2⦌)) (g := t) (pullback.hom_ext
      (by simpa only [Category.assoc, pullback.lift_fst] using h₂)
      (by simpa only [Category.assoc, pullback.lift_snd] using h₀)) i
      (by rw [reassoc_of% hl, hat])
  have Hp₂ : H ≫ Φ.δ 2 = snd _ _ ≫ (l ≫ π.app (op ⦋2⦌)) ≫ Φ.δ 2 := by
    rw [← pullback.lift_fst (Φ.δ (2 : Fin 3)) (Φ.δ (0 : Fin 3)) (δ_two_δ_zero Φ), reassoc_of% Hp,
      Category.assoc]
  have Hp₀ : H ≫ Φ.δ 0 = snd _ _ ≫ (l ≫ π.app (op ⦋2⦌)) ≫ Φ.δ 0 := by
    rw [← pullback.lift_snd (Φ.δ (2 : Fin 3)) (Φ.δ (0 : Fin 3)) (δ_two_δ_zero Φ), reassoc_of% Hp,
      Category.assoc]
  let G : B ⊗ Δ[1] ⟶ Φ _⦋2⦌ := lift (snd _ _) (fst _ _) ≫ H
  have hG₁ : ι₁ ≫ G = t := by
    refine Eq.trans ?_ H₁
    rfl
  obtain ⟨l', hl't, hl'A, hl'₁, hl'₂⟩ := h (SSet.Subcomplex.range i) l G
    (by
      refine Eq.trans ?_ H₀
      rfl)
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ ?_
      rintro ⟨⟨_, x, rfl⟩, s⟩
      exact congrArg (fun φ => φ.app d (s, x)) HA)
    (by rw [Category.assoc, Hp₂, lift_snd_assoc, Category.assoc])
    (by rw [Category.assoc, Hp₀, lift_snd_assoc, Category.assoc])
  refine ⟨l', ?_, hl't.trans hG₁, hl'₁.trans hl₁, hl'₂.trans hl₂⟩
  rw [← hl]
  exact congrArg (SSet.Subcomplex.toRange i ≫ ·) hl'A

variable {π} (hρ : IsCoCartesianFibration (relEnds π))
  (h₀ : (MorphismProperty.monomorphisms SSet.{u}).rlp (π.app (op ⦋0⦌)))

/-- The arrows with given ends, as a pullback. -/
theorem isPullback_arrowsMap (a b : Ψ _⦋0⦌ _⦋0⦌) :
    ∃ j : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ b) : SSet.{u}) ⟶
      pullback (segalFamilyEnds Φ) (π.app (op ⦋0⦌) ⊗ₘ π.app (op ⦋0⦌)),
      j ≫ pullback.fst _ _ = (arrowsBetween Φ _ _).ι ∧
        IsPullback (arrowsBetween Ψ a b).ι (arrowsMap π a b) (relEnds π) j := by
  let e : (Ψ _⦋0⦌ ⊗ Ψ _⦋0⦌ : SSet.{u}) _⦋0⦌ := (a, b)
  let X := arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ b)
  let j : (X : SSet.{u}) ⟶ pullback (segalFamilyEnds Φ) (π.app (op ⦋0⦌) ⊗ₘ π.app (op ⦋0⦌)) :=
    pullback.lift X.ι (SSet.const e) ((fibre_ι_comp _ _).trans
      (SSet.const_comp e (π.app (op ⦋0⦌) ⊗ₘ π.app (op ⦋0⦌))).symm)
  have hι : arrowsMap π a b ≫ X.ι = (arrowsBetween Ψ a b).ι ≫ π.app (op ⦋1⦌) :=
    SSet.Subcomplex.lift_ι _ _
  have hΨ : (arrowsBetween Ψ a b).ι ≫ segalFamilyEnds Ψ = SSet.const e := fibre_ι_comp _ _
  refine ⟨j, pullback.lift_fst _ _ _, IsPullback.mk' (pullback.hom_ext ?_ ?_)
    (fun T x y h _ => (cancel_mono _).1 h) fun T x y h => ?_⟩
  · rw [Category.assoc, relEnds_fst, Category.assoc, pullback.lift_fst, hι]
  · rw [Category.assoc, relEnds_snd, Category.assoc, pullback.lift_snd, hΨ, SSet.comp_const]
  · have hx : x ≫ segalFamilyEnds Ψ = SSet.const e := by
      rw [← relEnds_snd π, reassoc_of% h, pullback.lift_snd, SSet.comp_const]
    refine ⟨SSet.Subcomplex.lift x (range_le_fibre _ _ _ hx), SSet.Subcomplex.lift_ι _ _, ?_⟩
    refine (cancel_mono X.ι).1 ?_
    rw [Category.assoc, hι, SSet.Subcomplex.lift_ι_assoc, ← relEnds_fst π, reassoc_of% h,
      pullback.lift_fst]

include hρ in
/-- **The arrows with given ends** and points form a coCartesian fibration over those without. -/
theorem isCoCartesianFibration_arrowsMap (a b : Ψ _⦋0⦌ _⦋0⦌) :
    IsCoCartesianFibration (arrowsMap π a b) :=
  have ⟨_, _, sq⟩ := isPullback_arrowsMap a b
  hρ.of_isPullback sq

include h₀ in
/-- Points of the ends of arrows are unique. -/
theorem rlp_relEnds_fst : (MorphismProperty.monomorphisms SSet.{u}).rlp
    (pullback.fst (segalFamilyEnds Φ) (π.app (op ⦋0⦌) ⊗ₘ π.app (op ⦋0⦌))) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip (rlp_tensorHom h₀ h₀)

variable [SSet.Quasicategory (Φ _⦋1⦌)]

include hρ h₀

/-- The coCartesian maps of arrows with points, over those with points of the ends. -/
theorem isCoCartesianEdge_relEnds_iff (e : Ψ _⦋1⦌ _⦋1⦌) :
    IsCoCartesianEdge (relEnds π) e ↔ IsCoCartesianEdge (π.app (op ⦋1⦌)) e := by
  have hr := rlp_relEnds_fst h₀
  have := SSet.quasicategory_of_rlp hr
  rw [← relEnds_fst π]
  exact ⟨fun he => he.comp_of_app (isCoCartesianEdge_of_rlp hr _),
    fun he => .of_comp hρ.1 he (isCoCartesianEdge_of_rlp hr _)⟩

/-- The coCartesian maps of arrows with given ends. -/
theorem isCoCartesianEdge_arrowsMap_iff {a b : Ψ _⦋0⦌ _⦋0⦌}
    (e : (arrowsBetween Ψ a b : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (arrowsMap π a b) e ↔ IsCoCartesianEdge (π.app (op ⦋1⦌)) e.1 := by
  obtain ⟨j, -, sq⟩ := isPullback_arrowsMap (π := π) a b
  rw [← isCoCartesianEdge_relEnds_iff hρ h₀]
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hρ sq e).symm

/-- **A map of triangles with points is coCartesian if its short sides are.** -/
theorem isCoCartesianEdge_of_triangle_sides (hT : HasTriangleLifts π) {e : Ψ _⦋2⦌ _⦋1⦌}
    (he₂ : IsCoCartesianEdge (π.app (op ⦋1⦌)) ((Ψ.δ 2).app _ e))
    (he₀ : IsCoCartesianEdge (π.app (op ⦋1⦌)) ((Ψ.δ 0).app _ e)) :
    IsCoCartesianEdge (π.app (op ⦋2⦌)) e := by
  intro m σ τ w hd
  have hn : ∀ j, Ψ.δ j ≫ π.app (op ⦋1⦌) = π.app (op ⦋2⦌) ≫ Φ.δ j := fun j => π.naturality _
  have hn' : ∀ j, Ψ.δ j ≫ π.app (op ⦋0⦌) = π.app (op ⦋1⦌) ≫ Φ.δ j := fun j => π.naturality _
  obtain ⟨c₁, hc₁, hc₁'⟩ := he₂ m (σ ≫ Ψ.δ 2) (τ ≫ Φ.δ 2)
    (by rw [Category.assoc, hn, reassoc_of% w]) (congrArg ((Ψ.δ 2).app _) hd)
  have := h₀ (Λ[m + 2, 0] : (Δ[m + 2] : SSet.{u}).Subcomplex).ι inferInstance
  have sq : CommSq (σ ≫ Ψ.δ 0 ≫ Ψ.δ (0 : Fin 2)) (Λ[m + 2, 0] : (Δ[m + 2] : SSet.{u}).Subcomplex).ι
      (π.app (op ⦋0⦌)) (τ ≫ Φ.δ 0 ≫ Φ.δ (0 : Fin 2)) :=
    ⟨by rw [Category.assoc, Category.assoc, hn', reassoc_of% (hn 0), reassoc_of% w]⟩
  obtain ⟨c₂, hc₂, hc₂'⟩ := (isCoCartesianEdge_relEnds_iff hρ h₀ _).2 he₀ m (σ ≫ Ψ.δ 0)
    (pullback.lift (τ ≫ Φ.δ 0) (lift (c₁ ≫ Ψ.δ (0 : Fin 2)) sq.lift) (by
      rw [comp_lift, lift_map, sq.fac_right, Category.assoc c₁, hn', reassoc_of% hc₁',
        δ_two_δ_zero, Category.assoc, Category.assoc]))
    (pullback.hom_ext (by
      rw [Category.assoc, Category.assoc, relEnds_fst, Category.assoc, pullback.lift_fst, hn,
        reassoc_of% w]) (by
      rw [Category.assoc, Category.assoc, relEnds_snd, Category.assoc, pullback.lift_snd, comp_lift,
        comp_lift, comp_lift, sq.fac_left, reassoc_of% hc₁, δ_two_δ_zero]))
    (congrArg ((Ψ.δ 0).app _) hd)
  have hc₂π : c₂ ≫ π.app (op ⦋1⦌) = τ ≫ Φ.δ 0 := by
    rw [← relEnds_fst π, reassoc_of% hc₂', pullback.lift_fst]
  have hc₂e : c₂ ≫ segalFamilyEnds Ψ = lift (c₁ ≫ Ψ.δ (0 : Fin 2)) sq.lift := by
    rw [← relEnds_snd π, reassoc_of% hc₂', pullback.lift_snd]
  obtain ⟨l, hl, hlτ, -⟩ := hT (Λ[m + 2, 0] : (Δ[m + 2] : SSet.{u}).Subcomplex).ι σ τ c₁ c₂ w
    hc₁.symm hc₂.symm hc₁' hc₂π
    ((lift_fst _ _).symm.trans ((congrArg (· ≫ fst _ _) hc₂e).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (c₂ ≫ ·) (lift_fst _ _)))))
  exact ⟨l, hl, hlτ⟩

end Supplements

end
