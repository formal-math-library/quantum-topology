/-
Homotopies that move the base point along a loop.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConjugationMap

/-!
# Homotopies that move the base point along a loop

## Main definitions

* `Supplements.GraphHQFT.HomotopicAlong`: maps that are homotopic in this way.
* `Supplements.GraphHQFT.HasPushes`: the self-maps of `X` that conjugate the fundamental group
  push the base point along a loop.

## Main results

* `Supplements.GraphHQFT.hasPushes`: this holds for closed manifolds of type `K(G, 1)`.
-/

open Set FundamentalGroup unitInterval
open FurtherTheory.GraphHQFT

universe w' v' v

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {Y Z : Type*} [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The maps `f` and `g` are homotopic, and during the homotopy the image of `y` runs through a loop
of the class `α`. -/
def HomotopicAlong (f g : C(Y, X)) (y : Y) (α : Concat X x) : Prop :=
  ∃ (H : f.Homotopy g) (δ : Path x x), (∀ t, H (t, y) = δ t) ∧ Concat.mk δ = α

namespace HomotopicAlong

variable {f g l : C(Y, X)} {y : Y} {α β : Concat X x}

theorem symm (h : HomotopicAlong f g y α) : HomotopicAlong g f y α⁻¹ := by
  obtain ⟨H, δ, hδ, rfl⟩ := h
  exact ⟨H.symm, δ.symm, fun t => hδ _, rfl⟩

theorem trans (h : HomotopicAlong f g y α) (h' : HomotopicAlong g l y β) :
    HomotopicAlong f l y (α * β) := by
  obtain ⟨H, δ, hδ, rfl⟩ := h
  obtain ⟨H', δ', hδ', rfl⟩ := h'
  refine ⟨H.trans H', δ.trans δ', fun t => ?_, rfl⟩
  rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hδ _, hδ' _]

theorem comp (h : HomotopicAlong f g y α) (i : C(Z, Y)) {z : Z} (hz : i z = y) :
    HomotopicAlong (f.comp i) (g.comp i) z α := by
  obtain ⟨H, δ, hδ, rfl⟩ := h
  exact ⟨⟨⟨fun q => H (q.1, i q.2), by fun_prop⟩, fun _ => by simp, fun _ => by simp⟩, δ,
    fun t => (congrArg (fun y => H (t, y)) hz).trans (hδ t), rfl⟩

theorem homotopicRel (h : HomotopicAlong f g y (1 : Concat X x)) (hy : IsCollapsible y) :
    f.HomotopicRel g {y} := by
  obtain ⟨H, δ, hδ, h⟩ := h
  refine hy.homotopicRel (y := x) ((H.apply_zero y).symm.trans ((hδ 0).trans δ.source))
    ((H.apply_one y).symm.trans ((hδ 1).trans δ.target)) H hδ ?_
  exact Path.Homotopic.Quotient.eq.1 (congrArg (fun c => FundamentalGroup.toPath c.unop) h.symm)

theorem of_homotopicRel (h : f.HomotopicRel g {y}) (hy : f y = x) :
    HomotopicAlong f g y (1 : Concat X x) := by
  obtain ⟨H⟩ := h
  exact ⟨H.toHomotopy, .refl x, fun t => (H.eq_fst t rfl).trans hy, rfl⟩

end HomotopicAlong

/-- The identity can be deformed so that the base point runs through any given loop. -/
theorem exists_homotopicAlong (hx : IsCollapsible x) (α : Concat X x) :
    ∃ f : C(X, X), f x = x ∧ HomotopicAlong (.id X) f x α := by
  obtain ⟨γ, rfl⟩ := α.exists_mk_eq
  obtain ⟨ρ, f, hρx, hρ, hf, H⟩ := hx
  let k : C(I × X, X) := ⟨fun q => if ρ q.2 ≤ 1 then γ.extend (q.1 * (1 - ρ q.2)) else f q.2,
    Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) fun q hq => by
      rw [hf _ hq.le, hq, sub_self, mul_zero, γ.extend_zero]⟩
  have hk : ∀ t, k (t, x) = γ t := fun t =>
    (if_pos (hρx.trans_le zero_le_one)).trans (by simp [hρx])
  refine ⟨⟨fun y => k (1, y), by fun_prop⟩, (hk 1).trans γ.target, one_mul (Concat.mk γ) ▸
    (HomotopicAlong.of_homotopicRel H rfl).trans ⟨⟨k, fun y => ?_, fun _ => rfl⟩, γ, hk, rfl⟩⟩
  by_cases hy : ρ y ≤ 1
  · exact (if_pos hy).trans (by simp [hf y hy])
  · exact if_neg hy

variable {G : Type w'} [Group G] {φ : Concat X x ≃* G}

/-- The self-maps of `X` that conjugate its fundamental group push the base point along a loop. -/
def HasPushes (φ : Concat X x ≃* G) : Prop :=
  ∀ κ, (conjugationMap φ κ).1 = κ⁻¹ ∧
    HomotopicAlong (.id X) (conjugationMap φ κ).2.1.1 x (φ.symm κ)

/-- The self-maps of a closed manifold of type `K(G, 1)` do. -/
theorem hasPushes [T2Space X] [CompactSpace X] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (hX : IsEilenbergMacLaneOneB G X) : HasPushes φ := fun κ => by
  obtain ⟨h, e, H⟩ := exists_conjugationMap_eq (φ := φ) (n := n) hX κ
  obtain ⟨f, hf, hfκ⟩ := exists_homotopicAlong
    (isCollapsible_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x) (φ.symm κ)
  rw [e]
  refine ⟨rfl, mul_one (φ.symm κ) ▸ hfκ.trans (.of_homotopicRel (H ⟨⟨f, ?_⟩, fun α => ?_⟩) hf)⟩
  · rintro _ rfl
    exact hf
  · obtain ⟨K, δ, hδ, hκ⟩ := hfκ
    have key : ∀ {β α' : Concat X x}, β = φ.symm κ → α' = α →
        φ (β⁻¹ * α' * β) = κ⁻¹ * φ α * κ⁻¹⁻¹ := by
      rintro _ _ rfl rfl
      simp
    exact (congrArg φ (Concat.map_of_homotopy rfl hf K hδ α)).trans
      (key hκ (congrArg MulOpposite.op (Surface.MapOfEq.mapOfEq_id α.unop)))

end Supplements.GraphHQFT

end
