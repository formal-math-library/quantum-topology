/-
The boundary circles of a minimal level without pieces of complexity zero, in a sheet.
-/
import Canon.Bridge.Proofs.Surface.BoundaryCorrespondence
import Canon.Bridge.Proofs.Covering.LineDegreeOne
import Canon.Manifold3.ThurstonNorm.Proofs.CleanLevels.Sheets

/-!
# One circle in each boundary cylinder of a sheet

In the setting of `Manifold3.CleanLevels.bijective_map_sheetLevel` the level in a sheet `ℝ × X i`
projects onto `X i` by an isomorphism of fundamental groups and carries boundary to boundary, so
it has one boundary circle in each cylinder over a boundary circle of `X i`. Each line of the
cylinder crosses it once, so it projects to that circle with degree one.

## Main results

* `Manifold3.CleanLevels.exists_circle_sheetLevel`
-/

noncomputable section

open Set Function Topology Filter Surface
open scoped Real

namespace Manifold3.CleanLevels

/-- A map of the circle onto on fundamental groups is bijective on them. -/
private theorem bijective_map_circle_of_surjective {ψ : C(Circle, Circle)} {z : Circle}
    (h : Surjective (FundamentalGroup.map ψ z)) : Bijective (FundamentalGroup.map ψ z) := by
  let F : ℤ →+ ℤ := MonoidHom.toAdditive
    ((Circle.fundamentalGroupEquiv (ψ z)).toMonoidHom.comp ((FundamentalGroup.map ψ z).comp
      (Circle.fundamentalGroupEquiv z).symm.toMonoidHom))
  have hF : Surjective F := (Circle.fundamentalGroupEquiv (ψ z)).surjective.comp
    (h.comp (Circle.fundamentalGroupEquiv z).symm.surjective)
  have hinj : Injective F := by
    obtain ⟨m, hm⟩ := hF 1
    have h1 : F 1 ≠ 0 := fun h0 => by
      rw [← mul_one m, ← smul_eq_mul, map_zsmul, h0, smul_zero] at hm
      exact zero_ne_one hm
    intro a b hab
    rw [← mul_one a, ← mul_one b, ← smul_eq_mul a, ← smul_eq_mul b, map_zsmul, map_zsmul,
      smul_eq_mul, smul_eq_mul] at hab
    exact mul_right_cancel₀ h1 hab
  refine ⟨fun a b hab => (Circle.fundamentalGroupEquiv z).injective ?_, h⟩
  exact hinj (a₁ := (Circle.fundamentalGroupEquiv z a : Multiplicative ℤ).toAdd)
    (a₂ := (Circle.fundamentalGroupEquiv z b : Multiplicative ℤ).toAdd) (by
      show Multiplicative.toAdd (Circle.fundamentalGroupEquiv (ψ z) (FundamentalGroup.map ψ z
          ((Circle.fundamentalGroupEquiv z).symm (Circle.fundamentalGroupEquiv z a)))) =
        Multiplicative.toAdd (Circle.fundamentalGroupEquiv (ψ z) (FundamentalGroup.map ψ z
          ((Circle.fundamentalGroupEquiv z).symm (Circle.fundamentalGroupEquiv z b))))
      rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, hab])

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

include hq hqf hqi hqs hXo hXd hXu hXt hL hU hp he hCo hCd hCu hCt hsum in
/-- **One circle in each cylinder.** Without pieces of complexity zero the level in a sheet meets
the cylinder over a boundary circle in one circle, of degree one over it. -/
theorem exists_circle_sheetLevel (hχ : 2 < 2 * g + n)
    (hclean : ∀ j, chiMinusOfType (g' j) (n' j) ≠ 0) {r₀ : ℝ} (hr₀ : b₀ * Circle.exp r₀ = p)
    (i : Fin d) {γ : C(Circle, ↥(X i))} (hγi : Injective γ) (hγ : ∀ z, ¬ IsPlanarAt (γ z)) :
    ∃ (δ : C(Circle, ℝ × ↥(X i))) (ψ : C(Circle, Circle)), Injective δ ∧
      (∀ z, (δ z).2 = γ (ψ z)) ∧
      range δ = {a | a.1 + L (q (a.1, a.2.1)) = r₀ ∧ a.2 ∈ range γ} ∧
      ∀ z, Bijective (FundamentalGroup.map ψ z) := by
  classical
  obtain ⟨⟨g₁, n₁, hA, -⟩, hincl⟩ := bijective_map_sheetLevel hq hqf hqi hqs hXo hXd hXu hXt hL
    hU hp he hCo hCd hCu hCt hsum hχ hclean hr₀ i
  set A := {a : ℝ × ↥(X i) | a.1 + L (q (a.1, a.2.1)) = r₀}
  obtain ⟨cS, hSi, hSb, -, -⟩ := (hXt i).exists_boundary_circles_finrank_kernel
  have hn : 0 < n := ((hSb _).1 (hγ 1)).choose.pos
  obtain ⟨ε, c, hε, hεπ, hc, hqc, hcF, hch, hc0, hrange⟩ :=
    Topology.CircleBundle.exists_band_collar hq.isLocalHomeomorph hqi f hqf hqs h L hL hU hp e he
      hr₀
  let u₀ : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  -- the middle of the band
  have hlev' : ∀ x, (c (x, u₀)).1 + L (q (c (x, u₀))) = r₀ := fun x => by
    have := hcF (x, u₀)
    simp only [u₀, mul_zero] at this
    linarith
  have hmem : ∀ a : A, q (a.1.1, a.1.2.1) ∈ h ⁻¹' {p} := fun a => by
    show h (q (a.1.1, a.1.2.1)) = p
    rw [hL, hqf, mul_assoc, ← Circle.exp_add, ← hr₀]
    exact congrArg (fun t => b₀ * Circle.exp t) a.2
  have hlev : ∀ a : A, (a.1.1, a.1.2.1) = c (⟨_, hmem a⟩, u₀) := fun a => by
    obtain ⟨⟨x, t⟩, hxt⟩ : (a.1.1, a.1.2.1) ∈ range c := hrange ▸ (by
      show |a.1.1 + L (q (a.1.1, a.1.2.1)) - r₀| < ε
      rw [show a.1.1 + L (q (a.1.1, a.1.2.1)) = r₀ from a.2, sub_self, abs_zero]; exact hε)
    have ht : ε * (t : ℝ) = 0 := by
      have := hcF (x, t)
      rw [hxt, show a.1.1 + L (q (a.1.1, a.1.2.1)) = r₀ from a.2, sub_self] at this
      exact this.symm
    obtain rfl : t = u₀ := Subtype.ext ((mul_eq_zero.1 ht).resolve_left hε.ne')
    refine hxt.symm.trans ?_
    exact congrArg (fun u => c (u, u₀)) (Subtype.ext ((hc0 x).symm.trans (congrArg q hxt)))
  have hXc : IsClopen (X i) := isClopen_of_disjoint_cover_open
    (b := ⋃ i' : {i' // i' ≠ i}, X i') (fun y _ => by
      obtain ⟨i', hi'⟩ := mem_iUnion.1 (hXu ▸ mem_univ y)
      by_cases h : i' = i
      · exact Or.inl (h ▸ hi')
      · exact Or.inr (mem_iUnion.2 ⟨⟨i', h⟩, hi'⟩))
    (hXo i) (isOpen_iUnion fun i' => hXo i')
    (disjoint_iUnion_right.2 fun i' => (hXd i'.2).symm)
  have hIoo : PreconnectedSpace (Ioo (-1 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  -- the part of the band in the sheet
  have hband : ∀ x u u', (c (x, u)).2 ∈ X i → (c (x, u')).2 ∈ X i := fun x u u' hu =>
    (isPreconnected_range (continuous_snd.comp (hc.continuous.comp
      (Continuous.prodMk_right x)))).subset_isClopen hXc ⟨_, ⟨u, rfl⟩, hu⟩ ⟨u', rfl⟩
  let O : Set ↥(h ⁻¹' {p}) := {x | (c (x, u₀)).2 ∈ X i}
  have hO : IsOpen O := (hXo i).preimage
    (continuous_snd.comp (hc.continuous.comp (Continuous.prodMk_left u₀)))
  let Θ : A ≃ₜ O :=
    { toFun := fun a => ⟨⟨_, hmem a⟩, by
        show (c (⟨_, hmem a⟩, u₀)).2 ∈ X i
        rw [← hlev a]; exact a.1.2.2⟩
      invFun := fun x => ⟨((c (x.1, u₀)).1, ⟨(c (x.1, u₀)).2, x.2⟩), hlev' x.1⟩
      left_inv := fun a => Subtype.ext (Prod.ext (congrArg (fun v => v.1) (hlev a)).symm
        (Subtype.ext (congrArg (fun v => v.2) (hlev a)).symm))
      right_inv := fun x => Subtype.ext (Subtype.ext (hc0 x.1))
      continuous_toFun := by fun_prop
      continuous_invFun := by have := hc.continuous; fun_prop }
  let κ : ↥(Ioo (-1 : ℝ) 1) × A → N := fun v => q (c ((Θ v.2).1, v.1))
  have hκ : IsOpenEmbedding κ := hqc.comp
    (((hO.isOpenEmbedding_subtypeVal.comp Θ.isOpenEmbedding).prodMap IsOpenEmbedding.id).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding)
  have hql : IsLocalHomeomorph fun a : ℝ × ↥(X i) => q (a.1, a.2.1) :=
    hq.isLocalHomeomorph.comp
      (IsOpenEmbedding.id.prodMap (hXo i).isOpenEmbedding_subtypeVal).isLocalHomeomorph
  have hT : ∀ t : Ioo (-1 : ℝ) 1, ∃ φ : OpenPartialHomeomorph (Ioo (-1 : ℝ) 1) ℝ, t ∈ φ.source :=
    fun t => by
      have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨t⟩
      exact ⟨isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, mem_univ t⟩
  have hplan : ∀ (a : A) u, IsPlanarAt a ↔ IsPlanarAt
      (⟨(c ((Θ a).1, u)).2, hband _ u₀ u (Θ a).2⟩ : ↥(X i)) := fun a u =>
    (isPlanarAt_iff_of_isLocalHomeomorph hT hA κ hκ.isLocalHomeomorph u a).trans
      (isPlanarAt_iff_of_isLocalHomeomorph
        (fun t : ℝ => ⟨OpenPartialHomeomorph.refl ℝ, mem_univ t⟩) (hXt i) _ hql
        (c ((Θ a).1, u)).1 ⟨(c ((Θ a).1, u)).2, hband _ u₀ u (Θ a).2⟩).symm
  have hplan₀ : ∀ a : A, IsPlanarAt a ↔ IsPlanarAt a.1.2 := fun a =>
    (hplan a u₀).trans (by
      rw [show (⟨(c ((Θ a).1, u₀)).2, hband _ u₀ u₀ (Θ a).2⟩ : ↥(X i)) = a.1.2 from
        Subtype.ext (congrArg (fun v => v.2) (hlev a)).symm])
  -- the projection to the piece of the fibre
  let φ : C(A, ↥(X i)) := ⟨fun a => a.1.2, by fun_prop⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, |L x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_range (continuous_abs.comp L.continuous)).bddAbove
    exact ⟨M, fun x => hM ⟨x, rfl⟩⟩
  have honto : ∀ y, ¬ IsPlanarAt y → ∃ a : A, ¬ IsPlanarAt a ∧ φ a = y := fun y hy => by
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (q (0, y.1)))
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (a := r₀ - M) (b := r₀ + M) (by linarith)
      (f := fun s => s + L (q (s, y.1))) (by fun_prop)
      (show r₀ ∈ Icc _ _ from ⟨by linarith [abs_le.1 (hM (q (r₀ - M, y.1)))],
        by linarith [abs_le.1 (hM (q (r₀ + M, y.1)))]⟩)
    exact ⟨⟨(s, y), hs⟩, fun h => hy ((hplan₀ _).1 h), rfl⟩
  have hφ : ∀ a, Bijective (FundamentalGroup.map φ a) := fun a => by
    let pr : C(ℝ × ↥(X i), ↥(X i)) := .snd
    let E : ContinuousMap.HomotopyEquiv (ℝ × ↥(X i)) ↥(X i) :=
      ⟨pr, ⟨fun x => (0, x), by fun_prop⟩,
        ⟨{ toFun := fun u => ((u.1 : ℝ) * u.2.1, u.2.2)
           continuous_toFun := by fun_prop
           map_zero_left := fun u => by simp [pr]
           map_one_left := fun u => by simp }⟩,
        ⟨ContinuousMap.Homotopy.refl _⟩⟩
    have hpr : Bijective (FundamentalGroup.map pr (a : ℝ × ↥(X i))) :=
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv E).fullyFaithfulFunctor.map_bijective _ _
    have key : ∀ γ, FundamentalGroup.map φ a γ = FundamentalGroup.map pr (a : ℝ × ↥(X i))
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, ℝ × ↥(X i))) a γ) :=
      fun γ => by induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
    exact ⟨fun u v huv => (hincl a).1 (hpr.1 ((key u).symm.trans (huv.trans (key v)))),
      fun y => by
        obtain ⟨z, hz⟩ := hpr.2 y
        obtain ⟨w, hw⟩ := (hincl a).2 z
        exact ⟨w, (key w).trans (by rw [hw]; exact hz)⟩⟩
  obtain ⟨a₀, ha₀, -⟩ := honto _ (hγ 1)
  obtain ⟨cA, -, hAb, -, -⟩ := hA.exists_boundary_circles_finrank_kernel
  have hn₁ : 0 < n₁ := ((hAb _).1 ha₀).choose.pos
  have heq : 2 * g₁ + n₁ = 2 * g + n := by
    let μ := MulEquiv.ofBijective (FundamentalGroup.map φ a₀) (hφ a₀)
    have h1 := (hXt i).chiMinusOfType_le_of_surjective hA ⟨fun h => by omega, fun h => by omega⟩
      (f := μ.toMonoidHom) μ.surjective
    have h2 := hA.chiMinusOfType_le_of_surjective (hXt i) ⟨fun h => by omega, fun h => by omega⟩
      (f := μ.symm.toMonoidHom) μ.symm.surjective
    unfold chiMinusOfType at h1 h2
    omega
  obtain ⟨-, hcirc⟩ := hA.eq_and_forall_exists_circle_of_surjective (hXt i) φ
    (fun a ha hp => ha ((hplan₀ a).2 hp)) (hφ a₀).2 heq honto
  obtain ⟨δ₀, hδi, hδn, hδr⟩ := hcirc γ hγi hγ
  have hδγ : ∀ z, φ (δ₀ z) ∈ range γ := fun z => (hδr _ (hδn z)).2 ⟨z, rfl⟩
  have hγe : IsEmbedding γ := (γ.continuous.isClosedEmbedding hγi).isEmbedding
  let w : ↥(range γ) ≃ₜ Circle := hγe.toHomeomorph.symm
  have hw : ∀ y : ↥(range γ), γ (w y) = y.1 := fun y =>
    congrArg Subtype.val (hγe.toHomeomorph.apply_symm_apply y)
  let ψ : C(Circle, Circle) := ⟨fun z => w ⟨φ (δ₀ z), hδγ z⟩, by fun_prop⟩
  let δ : C(Circle, ℝ × ↥(X i)) := ⟨fun z => (δ₀ z).1, by fun_prop⟩
  refine ⟨δ, ψ, fun z z' hz => hδi (Subtype.ext hz), fun z => (hw ⟨_, hδγ z⟩).symm,
    Subset.antisymm (range_subset_iff.2 fun z => ⟨(δ₀ z).2, hδγ z⟩) fun a ⟨ha, ha'⟩ => ?_,
    fun z => bijective_map_circle_of_surjective ?_⟩
  · obtain ⟨v, hv⟩ := ha'
    obtain ⟨z, hz⟩ := (hδr ⟨a, ha⟩ fun h => hγ v (hv ▸ (hplan₀ _).1 h)).1 ⟨v, hv⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  -- the collar of the circle in the cylinder
  let ΓF : Set (ℝ × ↥(f ⁻¹' {b₀})) := {a | a.2 ∈ Subtype.val '' range γ}
  obtain ⟨j, hj⟩ := exists_range_eq_of_injective hSi hγi fun z => (hSb _).1 (hγ z)
  have hline : ∀ x u u', c (x, u) ∈ ΓF → c (x, u') ∈ ΓF := fun x u u' hu => by
    obtain ⟨y, hy, hyu⟩ := hu
    have hx : x ∈ O := hband x u u₀ (hyu ▸ y.2)
    let a : A := Θ.symm ⟨x, hx⟩
    have hax : (Θ a).1 = x := congrArg Subtype.val (Θ.apply_symm_apply ⟨x, hx⟩)
    let cu : C(↥(Ioo (-1 : ℝ) 1), ↥(X i)) :=
      ⟨fun v => ⟨(c (x, v)).2, hband x u₀ v hx⟩, by have := hc.continuous; fun_prop⟩
    have hpl : ∀ v, IsPlanarAt a ↔ IsPlanarAt (cu v) := fun v => by
      rw [hplan a v]
      exact iff_of_eq (congrArg IsPlanarAt
        (Subtype.ext (congrArg (fun x' => (c (x', v)).2) hax)))
    have hay : ¬ IsPlanarAt a := fun h => by
      obtain ⟨z, rfl⟩ := hy
      exact hγ z ((show cu u = γ z from Subtype.ext hyu.symm) ▸ (hpl u).1 h)
    have hsub := subset_range_of_isPreconnected hSi (isPreconnected_range cu.continuous)
      (fun v ⟨t, ht⟩ => (hSb v).1 (ht ▸ fun h => hay ((hpl t).2 h))) ⟨u, rfl⟩
      (i := j) (hj ▸ (show cu u = y from Subtype.ext hyu.symm) ▸ hy)
    exact ⟨cu u', hj ▸ hsub ⟨u', rfl⟩, rfl⟩
  have hδx : ∀ z, (Θ (δ₀ z)).1 ∈ {x | c (x, u₀) ∈ ΓF} := fun z => by
    show c ((Θ (δ₀ z)).1, u₀) ∈ ΓF
    exact ⟨φ (δ₀ z), hδγ z, congrArg (fun v => v.2) (hlev (δ₀ z))⟩
  have hδe : IsEmbedding δ₀ := (δ₀.continuous.isClosedEmbedding hδi).isEmbedding
  have hback : ∀ v : c ⁻¹' ΓF, ∀ (hO' : v.1.1 ∈ O), Θ.symm ⟨v.1.1, hO'⟩ ∈ range δ₀ :=
    fun v hO' => by
      obtain ⟨y, hy, hyv⟩ := hline v.1.1 v.1.2 u₀ v.2
      have heq : φ (Θ.symm ⟨v.1.1, hO'⟩) = y := Subtype.ext hyv.symm
      obtain ⟨z, rfl⟩ := hy
      exact (hδr _ fun h => hγ z (heq ▸ (hplan₀ _).1 h)).1 ⟨z, heq.symm⟩
  have hvO : ∀ v : c ⁻¹' ΓF, v.1.1 ∈ O := fun v => by
    obtain ⟨y, -, hyv⟩ := v.2
    exact hband v.1.1 v.1.2 u₀ (hyv ▸ y.2)
  let Ξ : Circle × ↥(Ioo (-1 : ℝ) 1) ≃ₜ c ⁻¹' ΓF :=
    { toFun := fun v => ⟨((Θ (δ₀ v.1)).1, v.2), hline _ u₀ v.2 (hδx v.1)⟩
      invFun := fun v => (hδe.toHomeomorph.symm ⟨_, hback v (hvO v)⟩, v.1.2)
      left_inv := fun v => Prod.ext (hδe.injective (by
        have h := congrArg Subtype.val (hδe.toHomeomorph.apply_symm_apply
          ⟨_, hback ⟨((Θ (δ₀ v.1)).1, v.2), hline _ u₀ v.2 (hδx v.1)⟩ (hvO _)⟩)
        exact h.trans (Θ.symm_apply_apply _))) rfl
      right_inv := fun v => Subtype.ext (Prod.ext (by
        have h := congrArg Subtype.val (hδe.toHomeomorph.apply_symm_apply ⟨_, hback v (hvO v)⟩)
        exact (congrArg (fun a => (Θ a).1) h).trans (congrArg Subtype.val (Θ.apply_symm_apply _)))
        rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hΓX : ∀ a : ΓF, a.1.2 ∈ X i := fun a => by
    obtain ⟨y, -, hy⟩ := a.2
    exact hy ▸ y.2
  have hΓγ : ∀ a : ΓF, (⟨a.1.2, hΓX a⟩ : ↥(X i)) ∈ range γ := fun a => by
    obtain ⟨y, hy, hya⟩ := a.2
    rwa [show (⟨a.1.2, hΓX a⟩ : ↥(X i)) = y from Subtype.ext hya.symm]
  let Ω : ΓF ≃ₜ Circle × ℝ :=
    { toFun := fun a => (w ⟨_, hΓγ a⟩, a.1.1)
      invFun := fun v => ⟨(v.2, (γ v.1).1), γ v.1, ⟨v.1, rfl⟩, rfl⟩
      left_inv := fun a => Subtype.ext (Prod.ext rfl (congrArg Subtype.val (hw ⟨_, hΓγ a⟩)))
      right_inv := fun v => Prod.ext (hγi (hw _)) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let cc : Circle × ↥(Ioo (-1 : ℝ) 1) → Circle × ℝ := fun v => Ω (ΓF.restrictPreimage c (Ξ v))
  have hcc : IsOpenEmbedding cc :=
    Ω.isOpenEmbedding.comp ((hc.restrictPreimage ΓF).comp Ξ.isOpenEmbedding)
  have hψc : ∀ z', ψ z' = (cc (z', u₀)).1 := fun z' => congrArg w <| Subtype.ext <| Subtype.ext <|
    congrArg (fun v => v.2) (hlev (δ₀ z'))
  -- the line over a point crosses the collar once
  let ρ : C(ℝ, ℝ) := ⟨fun t => max 0 (min 1 (t + 1 / 2)), by fun_prop⟩
  obtain ⟨h0, h1⟩ := Surface.ramp_step ρ fun t => rfl
  let a : C(ℝ, ℝ) := ⟨fun t => 2 * π * ρ ((t + L (q (t, (γ 1).1)) - r₀) / ε), by fun_prop⟩
  have hat : ∀ t : ℝ, a t = 2 * π * ρ ((t + L (q (t, (γ 1).1)) - r₀) / ε) := fun t => rfl
  have : LocallyPathConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace
  refine CrossingLine.surjective_map_of_crossed_once (G := Circle) (S := Circle) (w := Circle.exp)
    (x := 1) (a := a) (e := 2 * π)
    ⟨Circle.isCoveringMap_exp, Circle.exp_surjective, SimplyConnectedSpace.ofContractible ℝ⟩
    hcc hψc h0 h1 (fun t v hv => ?_) (fun t ht => ?_) ?_ (abs_of_pos Real.two_pi_pos) ?_ z
  · have hcv : c (Ξ v).1 = (t, (γ 1).1) := by
      have := congrArg Ω.symm (show Ω (ΓF.restrictPreimage c (Ξ v)) = (1, t) from hv)
      rw [Ω.symm_apply_apply] at this
      exact congrArg Subtype.val this
    have := hcF (Ξ v).1
    rw [hcv] at this
    rw [hat, this, mul_div_cancel_left₀ _ hε.ne']
    rfl
  · refine (?_ : Circle.exp (a t) = 1)
    have hge : ε ≤ |t + L (q (t, (γ 1).1)) - r₀| := not_lt.1 fun hlt => by
      obtain ⟨v, hv⟩ : (t, (γ 1).1) ∈ range c := hrange ▸ hlt
      have hvΓ : v ∈ c ⁻¹' ΓF := by
        show c v ∈ ΓF
        rw [hv]
        exact ⟨γ 1, ⟨1, rfl⟩, rfl⟩
      refine ht ⟨Ξ.symm ⟨v, hvΓ⟩, ?_⟩
      show Ω (ΓF.restrictPreimage c (Ξ (Ξ.symm ⟨v, hvΓ⟩))) = (1, t)
      rw [Ξ.apply_symm_apply, show ΓF.restrictPreimage c ⟨v, hvΓ⟩ = Ω.symm (1, t) from
        Subtype.ext hv, Ω.apply_symm_apply]
    rw [hat]
    rcases le_abs.1 hge with hh | hh
    · rw [h1 _ (by rw [ge_iff_le, le_div_iff₀ hε]; linarith), mul_one, Circle.exp_two_pi]
    · rw [h0 _ (by rw [div_le_iff₀ hε]; linarith), mul_zero, Circle.exp_zero]
  · filter_upwards [eventually_le_atBot (-(ε + M + |r₀|))] with t ht
    rw [hat, h0 _ (by
      rw [div_le_iff₀ hε]
      linarith [abs_le.1 (hM (q (t, (γ 1).1))), neg_abs_le r₀]), mul_zero]
  · filter_upwards [eventually_ge_atTop (ε + M + |r₀|)] with t ht
    rw [hat, h1 _ (by
      rw [ge_iff_le, le_div_iff₀ hε]
      linarith [abs_le.1 (hM (q (t, (γ 1).1))), le_abs_self r₀]), mul_one]

end Manifold3.CleanLevels

end
