/-
The lifts to the universal cover of a minimal level without pieces of complexity zero.
-/
import Canon.Bridge.Proofs.Surface.UniversalCoverExtensor
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Topology.Grid.Basic
import Canon.Manifold3.ThurstonNorm.Proofs.CleanLevels.Sheets
import Canon.Other.Proofs.Lemmas.Topology.CoveringLocallyCompact
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable

/-!
# Levels in the universal cover are retracts

In the setting of `Manifold3.CleanLevels.bijective_map_sheetLevel` let `π : X' → N` be a simply
connected covering and let `Λ` be a real lift of `h / p` to `X'`. Then `X'` is the universal cover
of one sheet, and each level of `Λ` over `p` is the preimage of the level in that sheet, a surface
with the group of the sheet. So it is a plane or a half plane with boundary lines, and hence a
retract of `X'`.

## Main results

* `Manifold3.CleanLevels.exists_isCoveringMap_sheet`
* `Manifold3.CleanLevels.exists_sheet_liftLevel`
* `Manifold3.CleanLevels.isRetractOf_liftLevel`
-/

noncomputable section

open Set Function Topology Filter Surface
open scoped Real

universe u

namespace Manifold3.CleanLevels

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] {f : C(N, Circle)}
  {b₀ : Circle} {q : C(ℝ × ↥(f ⁻¹' {b₀}), N)} (hq : IsCoveringMap q)
  (hqf : ∀ a, f (q a) = b₀ * Circle.exp a.1) (hqi : ∀ s y y', q (s, y) = q (s, y') → y = y')
  (hqs : ∀ x s, f x = b₀ * Circle.exp s → ∃ y, q (s, y) = x)
  {d g n : ℕ} {X : Fin d → Set ↥(f ⁻¹' {b₀})} (hXo : ∀ i, IsOpen (X i))
  (hXd : Pairwise fun i j => Disjoint (X i) (X j)) (hXu : ⋃ i, X i = univ)
  (hXt : ∀ i, IsOfType (X i) g n 0)
  {h : C(N, Circle)} {L : C(N, ℝ)} (hL : ∀ x, h x = f x * Circle.exp (L x))
  {p : Circle} {U : Set Circle} (hU : IsOpen U) (hp : p ∈ U)
  {e : ↥(h ⁻¹' U) ≃ₜ ↥U × ↥(h ⁻¹' {p})} (he : ∀ x, ((e x).1 : Circle) = h x)
  {k : ℕ} {C : Fin k → Set ↥(h ⁻¹' {p})} {g' n' : Fin k → ℕ} (hCo : ∀ j, IsOpen (C j))
  (hCd : Pairwise fun i j => Disjoint (C i) (C j)) (hCu : ⋃ j, C j = univ)
  (hCt : ∀ j, IsOfType (C j) (g' j) (n' j) 0)
  (hsum : ∑ j, chiMinusOfType (g' j) (n' j) ≤ d * chiMinusOfType g n)

omit [T2Space N] [CompactSpace N] in
include hq hqs hXo hXd hXu hXt in
/-- **A simply connected covering space is the universal cover of a sheet.** -/
theorem exists_isCoveringMap_sheet [LocallyPathConnectedSpace N] (hgn : 0 < g ∨ 0 < n)
    {X' : Type u} [TopologicalSpace X'] [SimplyConnectedSpace X'] {π' : X' → N}
    (hπ : IsCoveringMap π') :
    ∃ (i : Fin d) (Q : C(X', ℝ × ↥(X i))), IsCoveringMap Q ∧ Surjective Q ∧
      ∀ x, q ((Q x).1, (Q x).2.1) = π' x := by
  classical
  have := hπ.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨x₀⟩ : Nonempty X' := inferInstance
  -- the sheet of the lift
  obtain ⟨y₀, hy₀⟩ := hqs (π' x₀) (Complex.arg (b₀⁻¹ * f (π' x₀) : Circle))
    (by rw [Circle.exp_arg, mul_inv_cancel_left])
  obtain ⟨Q, ⟨hQ₀, hQ⟩, -⟩ :=
    hq.existsUnique_continuousMap_lifts ⟨π', hπ.continuous⟩ x₀ _ hy₀
  have hQx : ∀ x, q (Q x) = π' x := congrFun hQ
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hXu ▸ mem_univ (Q x₀).2)
  have hXc : IsClosed (X i) := by
    rw [← isOpen_compl_iff, show (X i)ᶜ = ⋃ i' : {i' // i' ≠ i}, X i' from Subset.antisymm
      (fun y hy => by
        obtain ⟨i', hi'⟩ := mem_iUnion.1 (hXu ▸ mem_univ y)
        exact mem_iUnion.2 ⟨⟨i', fun h => hy (h ▸ hi')⟩, hi'⟩)
      (iUnion_subset fun i' => fun y hy => disjoint_left.1 (hXd i'.2) hy)]
    exact isOpen_iUnion fun i' => hXo i'
  have hmem : ∀ x, (Q x).2 ∈ X i := fun x =>
    (isPreconnected_range (continuous_snd.comp Q.continuous)).subset_isClopen ⟨hXc, hXo i⟩
      ⟨_, ⟨x₀, rfl⟩, hi⟩ ⟨x, rfl⟩
  let Q' : C(X', ℝ × ↥(X i)) :=
    ⟨fun x => ((Q x).1, ⟨(Q x).2, hmem x⟩), by fun_prop⟩
  let ι : C(ℝ × ↥(X i), ℝ × ↥(f ⁻¹' {b₀})) := ⟨fun a => (a.1, a.2.1), by fun_prop⟩
  have hι : Injective ι := fun a a' h =>
    Prod.ext (congrArg (fun b => b.1) h :) (Subtype.ext (congrArg (fun b => b.2) h :))
  -- the universal cover of the sheet
  obtain ⟨V, _, r, hr, hrs, _, _, -⟩ :=
    (hXt i).exists_isCoveringMap_tietzeExtension.{0, 0} hgn
  have : SimplyConnectedSpace (ℝ × V) := SimplyConnectedSpace.prod
  let P : C(ℝ × V, ℝ × ↥(X i)) := ⟨Prod.map id r, continuous_id.prodMap hr.continuous⟩
  have hP : IsCoveringMap P := IsCoveringMap.id.prodMap hr
  obtain ⟨v₀, hv₀⟩ := hrs (Q' x₀).2
  have hP₀ : P ((Q' x₀).1, v₀) = Q' x₀ := Prod.ext rfl hv₀
  -- the cover is that of the sheet
  obtain ⟨Φ, ⟨hΦ₀, hΦ⟩, -⟩ := hP.existsUnique_continuousMap_lifts Q' x₀ _ hP₀
  obtain ⟨Ψ, ⟨hΨ₀, hΨ⟩, -⟩ := hπ.existsUnique_continuousMap_lifts (q.comp (ι.comp P))
    ((Q' x₀).1, v₀) x₀ (by
      show π' x₀ = q (ι (P ((Q' x₀).1, v₀)))
      rw [hP₀]
      exact (hQx x₀).symm)
  have hΦΨ : ∀ z, Φ (Ψ z) = z := congrFun <| by
    have hlift : P ∘ (Φ.comp Ψ) = P ∘ id := funext fun z => hι <| congrFun
      (hq.eq_of_comp_eq (g₁ := fun z => ι (P (Φ (Ψ z)))) (g₂ := fun z => ι (P z)) (by fun_prop)
        (by fun_prop) (funext fun z => by
          show q (ι (P (Φ (Ψ z)))) = q (ι (P z))
          rw [show P (Φ (Ψ z)) = Q' (Ψ z) from congrFun hΦ (Ψ z)]
          exact (hQx (Ψ z)).trans (congrFun hΨ z))
        ((Q' x₀).1, v₀) (by simp [hΨ₀, hΦ₀])) z
    exact hP.eq_of_comp_eq (Φ.comp Ψ).continuous continuous_id hlift ((Q' x₀).1, v₀)
      (by simp [hΨ₀, hΦ₀])
  have hΨΦ : ∀ x, Ψ (Φ x) = x := congrFun <| hπ.eq_of_comp_eq (Ψ.comp Φ).continuous continuous_id
    (funext fun x => by
      show π' (Ψ (Φ x)) = π' x
      rw [show π' (Ψ (Φ x)) = q (ι (P (Φ x))) from congrFun hΨ (Φ x),
        show P (Φ x) = Q' x from congrFun hΦ x]
      exact hQx x)
    x₀ (by simp [hΨ₀, hΦ₀])
  let E : X' ≃ₜ ℝ × V :=
    { toFun := Φ, invFun := Ψ, left_inv := hΨΦ, right_inv := hΦΨ }
  have hQ'c : IsCoveringMap Q' := by
    rw [show (Q' : X' → ℝ × ↥(X i)) = P ∘ E from hΦ.symm]
    exact hP.comp_homeomorph E
  have hQ's : Surjective Q' := fun a => by
    obtain ⟨v, hv⟩ := hrs a.2
    exact ⟨E.symm (a.1, v), by
      rw [← congrFun hΦ (E.symm (a.1, v))]
      exact (congrArg P (E.apply_symm_apply (a.1, v))).trans (Prod.ext rfl hv)⟩
  exact ⟨i, Q', hQ'c, hQ's, hQx⟩

omit [T2Space N] [CompactSpace N] in
include hq hqf hqs hXo hXd hXu hXt hL in
/-- **The level in the universal cover of a sheet.** A lift of the level is the preimage of a
level of the height in one sheet. -/
theorem exists_sheet_liftLevel [LocallyPathConnectedSpace N] (hgn : 0 < g ∨ 0 < n)
    {X' : Type u} [TopologicalSpace X'] [SimplyConnectedSpace X'] {π' : X' → N}
    (hπ : IsCoveringMap π') {Λ : C(X', ℝ)} (hΛ : ∀ x, h (π' x) = p * Circle.exp (Λ x))
    {t : ℝ} (ht : Circle.exp t = 1) :
    ∃ (i : Fin d) (Q : C(X', ℝ × ↥(X i))) (r₀ : ℝ), IsCoveringMap Q ∧ Surjective Q ∧
      (∀ x, q ((Q x).1, (Q x).2.1) = π' x) ∧ b₀ * Circle.exp r₀ = p ∧
      ∀ x, Λ x = t ↔ (Q x).1 + L (q ((Q x).1, (Q x).2.1)) = r₀ := by
  obtain ⟨i, Q, hQc, hQs, hQx⟩ := exists_isCoveringMap_sheet hq hqs hXo hXd hXu hXt hgn hπ
  obtain ⟨x₀⟩ : Nonempty X' := inferInstance
  -- the lift differs from the height by a constant
  let r₁ : ℝ := Complex.arg (b₀⁻¹ * p : Circle)
  have hr₁ : b₀ * Circle.exp r₁ = p := by rw [Circle.exp_arg, mul_inv_cancel_left]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ x, (Q x).1 + L (π' x) = Λ x + r₁ + m ∧ Circle.exp m = 1 := by
    let w : X' → ℝ := fun x => (Q x).1 + L (π' x) - Λ x - r₁
    have hw : ∀ x, Circle.exp (w x) = 1 := fun x => by
      have h1 : h (π' x) = b₀ * Circle.exp ((Q x).1 + L (π' x)) := by
        rw [hL, ← hQx x, Circle.exp_add, ← mul_assoc]
        exact congrArg (· * _) (hqf ((Q x).1, (Q x).2.1))
      rw [hΛ, ← hr₁, mul_assoc, ← Circle.exp_add] at h1
      show Circle.exp ((Q x).1 + L (π' x) - Λ x - r₁) = 1
      rw [sub_sub, add_comm (Λ x) r₁, Circle.exp_sub, mul_left_cancel h1, div_self']
    have hloc : IsLocallyConstant w := IsLocallyConstant.iff_eventually_eq _ |>.2 fun x => by
      have hwc : Continuous w :=
        (((Q.continuous.fst).add (L.continuous.comp hπ.continuous)).sub Λ.continuous).sub
          continuous_const
      filter_upwards [Metric.continuous_iff'.1 hwc x (2 * π) Real.two_pi_pos] with y hy
      obtain ⟨a, ha⟩ := Circle.exp_eq_one.1 (hw x)
      obtain ⟨a', ha'⟩ := Circle.exp_eq_one.1 (hw y)
      rw [ha, ha', Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos] at hy
      have : |((a' : ℝ) - a)| < 1 := by
        by_contra hc
        nlinarith [Real.two_pi_pos, not_lt.1 hc]
      rw [ha, ha', show a' = a from
        Int.sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))]
    refine ⟨w x₀, fun x => ⟨?_, hw x₀⟩⟩
    have := hloc.apply_eq_of_preconnectedSpace x x₀
    simp only [w] at this ⊢
    linarith
  refine ⟨i, Q, t + r₁ + m, hQc, hQs, hQx, ?_, fun x => ?_⟩
  · rw [Circle.exp_add, Circle.exp_add, ht, (hm x₀).2, one_mul, mul_one, hr₁]
  · rw [hQx x, (hm x).1]
    constructor <;> intro <;> linarith

include hq hqf hqi hqs hXo hXd hXu hXt hL hU hp he hCo hCd hCu hCt hsum in
/-- **Without pieces of complexity zero, every lift of the level to the universal cover is simply
connected and a retract of it.** -/
theorem isRetractOf_liftLevel [LocallyPathConnectedSpace N] [SecondCountableTopology N]
    (hχ : 2 < 2 * g + n) (hclean : ∀ j, chiMinusOfType (g' j) (n' j) ≠ 0)
    {X' : Type u} [TopologicalSpace X'] [SimplyConnectedSpace X'] {π' : X' → N}
    (hπ : IsCoveringMap π') {Λ : C(X', ℝ)} (hΛ : ∀ x, h (π' x) = p * Circle.exp (Λ x))
    {t : ℝ} (ht : Circle.exp t = 1) :
    SimplyConnectedSpace ↥{x | Λ x = t} ∧ {x | Λ x = t}.IsRetractOf univ := by
  classical
  obtain ⟨i, Q, r₀, hQc, hQs, -, hr₀, hlev⟩ :=
    exists_sheet_liftLevel hq hqf hqs hXo hXd hXu hXt hL (by omega) hπ hΛ ht
  set A := {a : ℝ × ↥(X i) | a.1 + L (q (a.1, a.2.1)) = r₀}
  obtain ⟨⟨g₁, n₁, hA, hgn₁⟩, hbij⟩ := bijective_map_sheetLevel hq hqf hqi hqs hXo hXd hXu hXt hL
    hU hp he hCo hCd hCu hCt hsum hχ hclean hr₀ i
  have hS : {x | Λ x = t} = Q ⁻¹' A := Set.ext hlev
  have := hA.connectedSpace
  have : PathConnectedSpace A := hA.isTopologicalManifold.pathConnectedSpace
  have hsc : SimplyConnectedSpace ↥(Q ⁻¹' A) :=
    hQc.simplyConnectedSpace_preimage_of_bijective hQs hbij
  have : TietzeExtension.{u, u} ↥(Q ⁻¹' A) :=
    hA.tietzeExtension_of_isCoveringMap hgn₁ (hQc.restrictPreimage A)
  have := Canon.t2Space_of_isCoveringMap hπ
  have := Canon.locallyCompactSpace_of_isCoveringMap hπ
  have := Canon.secondCountableTopology_of_isCoveringMap hπ
  have hcl : IsClosed (Q ⁻¹' A) := hS ▸ isClosed_eq Λ.continuous continuous_const
  obtain ⟨R, hR⟩ := (ContinuousMap.id ↥(Q ⁻¹' A)).exists_restrict_eq hcl
  rw [hS]
  exact ⟨hsc, subset_univ _, fun x => R x,
    (continuous_subtype_val.comp R.continuous).continuousOn, fun x _ => (R x).2,
    fun x hx => congrArg Subtype.val (DFunLike.congr_fun hR ⟨x, hx⟩)⟩

end Manifold3.CleanLevels

end
