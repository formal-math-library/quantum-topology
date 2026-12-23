/-
Functions with one exact principal part at one of finitely many branches.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.PrincipalParts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Jets
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.MarkedFunctions

/-!
# Functions with one principal part at the branches

Finitely many marked points are the branches and every component holds another one.  For each
branch and each `d` up to a fixed order there is a function with poles at the marked points which
at that branch is `ξ ^ d` and at the others is zero, all up to that order, with poles of bounded
order at the other points and values off small discs which grow at most geometrically with `|d|`.
The two branches of a node are the case needed for one node.

## Main definitions

* `FarTopology.ConformalBlocks.branchPoint`: the two branches, indexed by `Bool`.

## Main results

* `FarTopology.ConformalBlocks.exists_multiBranchFunctions`.
* `FarTopology.ConformalBlocks.exists_branchFunctions`: two branches.
-/

open Set Filter Metric CFT CFT.Propagation
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The branches: `a` and then `b`. -/
abbrev branchPoint {κ : Type*} (a b : κ) (s : Bool) : κ :=
  cond s b a

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {κ : Type*} [Finite κ] {P : InsertionData X κ} {a b : κ} {r : ℝ}

omit [CompactSpace X] [Finite κ] in
/-- Different branches are different points. -/
theorem branchPoint_injective (hab : a ≠ b) : Function.Injective (branchPoint a b) := by
  rintro (_ | _) (_ | _) h
  exacts [rfl, absurd h hab, absurd h.symm hab, rfl]

/-- A function with a principal part `ξ ^ (-N)` at one branch and none at the other, for every
`N`, with poles of bounded order elsewhere and geometric bounds off the discs. -/
theorem exists_principalBranch {ν : Type*} [DecidableEq ν] {β : ν → κ} (hβ : Function.Injective β)
    (hx : ∀ y : X, ∃ i, i ∉ range β ∧ P.point i ∈ connectedComponent y)
    (hr : IsDiscRadius P r) (s : ν) :
    ∃ (n : ℕ) (M R : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ ∀ N : ℕ, ∃ g : markedFunctions P,
      (∀ s', ∀ j < 0, (expansionHom P g (β s')).coeff j =
        if s' = s ∧ j = -(N : ℤ) then 1 else 0) ∧
      (∀ i ∉ range β, ∀ j < -(n : ℤ), (expansionHom P g i).coeff j = 0) ∧
      ∀ y ∈ discExterior P r, ‖g.1 y‖ ≤ M * R ^ N := by
  classical
  set t := β s
  have ht : ∀ i, i ∉ range β → i ≠ t := fun i hi h => hi ⟨s, h.symm⟩
  let ξ := P.coord t
  have hsub : closedBall (0 : ℂ) r ⊆ closedBall 0 (2 * r) :=
    closedBall_subset_closedBall (by linarith [hr.pos])
  have hfree : ∀ i, i ≠ t → P.point i ∉ ξ.symm '' closedBall 0 r := by
    rintro i hi ⟨w, hw, hwi⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hi (P.point_injective (hwi.symm.trans (coord_symm_zero P t)))
    · exact coord_symm_notMem_range hr (hsub hw) hw0 ⟨i, hwi.symm⟩
  obtain ⟨n, M, R, hM, hR, hg⟩ := exists_principalParts_bound
    (x := fun i : {i // i ∉ range β} => P.point i)
    (fun i j h => Subtype.ext (P.point_injective h))
    (fun y => let ⟨i, hi', hi⟩ := hx y; ⟨⟨i, hi'⟩, hi⟩)
    (fun i => P.point_injective.ne (ht i i.2)) (P.2 t).1 (P.2 t).2.1 (P.2 t).2.2 hr.pos
    (hsub.trans (hr.subset_target t)) (fun i => hfree i (ht i i.2))
    (isCompact_discExterior hr) (point_notMem_discExterior hr t)
    (fun i => point_notMem_discExterior hr i)
  refine ⟨n, M, R, hM, hR, fun N => ?_⟩
  obtain ⟨g, hgd, hgx, ⟨h, hh, hgh, -⟩, hgK⟩ := hg N
  have hd : ∀ p, p ∉ range P.point → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g p := fun p hp =>
    hgd p (fun e => hp ⟨t, e.symm⟩) fun i e => hp ⟨i, e⟩
  -- the expansion at the branch of the pole
  obtain ⟨e, he, he0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt
    (hh.differentiableOn.analyticAt (ball_mem_nhds 0 hr.pos))
  have het : LaurentSeries.IsExpansionAtZero (HahnSeries.single (-(N : ℤ)) (1 : ℂ) + e)
      (g ∘ ξ.symm) := by
    refine ((LaurentSeries.isExpansionAtZero_monomial (-(N : ℤ)) 1).add_series he).of_eventuallyEq
      ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hr.pos),
      self_mem_nhdsWithin] with w hw hw0
    rw [Pi.add_apply, Function.comp_apply, hgh w hw hw0, zpow_neg, zpow_natCast, one_mul]
  -- elsewhere the function is holomorphic, or has a pole of order at most `n`
  have hnear : ∀ i, i ∈ range β → i ≠ t →
      ∀ᶠ y in 𝓝 (P.point i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y := fun i hi hit => by
    have hc : IsClosed (P.point '' {j | j ≠ i}) := (toFinite _).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhds fun ⟨j, hj, hji⟩ => hj (P.point_injective hji)]
      with y hy
    exact hgd y (fun e => hy ⟨t, hit.symm, e.symm⟩) fun j e => hy ⟨j, fun h => j.2 (h ▸ hi), e⟩
  have hpole : ∀ i, i ∉ range β → ∃ c : LaurentSeries ℂ,
      c.IsExpansionAtZero (g ∘ (P.coord i).symm) ∧ ∀ j < -(n : ℤ), c.coeff j = 0 := by
    intro i hi
    set χ := chartAt ℂ (P.point i)
    obtain ⟨u, hu, hgu⟩ := hgx ⟨i, hi⟩
    set z₀ := χ (P.point i)
    have hmer : MeromorphicAt (fun w => ((w - z₀) ^ n)⁻¹) z₀ :=
      (((MeromorphicAt.id z₀).sub (MeromorphicAt.const z₀ z₀)).pow n).inv
    have hord : (-(n : ℤ) : ℤ) ≤ RiemannSurface.order g (P.point i) := by
      rw [RiemannSurface.order, meromorphicOrderAt_congr hgu,
        fun_meromorphicOrderAt_mul hmer hu.meromorphicAt, fun_meromorphicOrderAt_inv,
        fun_meromorphicOrderAt_pow_id_sub_const]
      calc ((-(n : ℤ) : ℤ) : WithTop ℤ) = -((n : ℕ) : WithTop ℤ) + 0 := by simp
        _ ≤ _ := add_le_add le_rfl hu.meromorphicOrderAt_nonneg
    have hχ : χ ((P.coord i).symm 0) = z₀ := by rw [coord_symm_zero]
    have hcm : MeromorphicAt (g ∘ (P.coord i).symm) 0 := by
      refine ((show MeromorphicAt (g ∘ χ.symm) ((χ ∘ (P.coord i).symm) 0) by
        rw [Function.comp_apply, hχ]
        exact (hmer.fun_mul hu.meromorphicAt).congr hgu.symm).comp_analyticAt
          (P.analyticAt_chart_coord_symm i)).congr ?_
      have h0 : (0 : ℂ) ∈ (P.coord i).target := hr.subset_target i (by simp [hr.pos.le])
      filter_upwards [mem_nhdsWithin_of_mem_nhds 
        (((P.coord i).continuousAt_symm h0).preimage_mem_nhds
        (χ.open_source.mem_nhds ((coord_symm_zero P i).symm ▸ mem_chart_source ℂ _)))] with w hw
      exact congrArg g (χ.left_inv hw)
    obtain ⟨c, hc⟩ := LaurentSeries.exists_isExpansionAtZero_of_meromorphicAt hcm
    refine ⟨c, hc, fun j hj => ?_⟩
    by_contra hne
    have hc0 : c ≠ 0 := fun h0 => hne (by rw [h0, HahnSeries.coeff_zero])
    rw [P.order_point, hc.meromorphicOrderAt_eq hc0, WithTop.coe_le_coe] at hord
    exact hne (HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_le hord))
  have hex : ∀ i, ∃ c : LaurentSeries ℂ, c.IsExpansionAtZero (g ∘ (P.coord i).symm) := fun i => by
    rcases eq_or_ne i t with rfl | hit
    · exact ⟨_, het⟩
    by_cases hi : i ∈ range β
    · have h0 : (0 : ℂ) ∈ (P.coord i).target := hr.subset_target i (by simp [hr.pos.le])
      have han : AnalyticAt ℂ (g ∘ (P.coord i).symm) 0 := by
        rw [Complex.analyticAt_iff_eventually_differentiableAt]
        filter_upwards [((P.coord i).continuousAt_symm h0).eventually
          ((coord_symm_zero P i).symm ▸ hnear i hi hit),
          (P.coord i).open_target.mem_nhds h0] with w hw hwt
        exact mdifferentiableAt_iff_differentiableAt.1 <| hw.comp w
          (((contMDiffOn_symm_of_mem_maximalAtlas (P.2 i).1).mdifferentiableOn (by simp) w
            hwt).mdifferentiableAt ((P.coord i).open_target.mem_nhds hwt))
      exact ⟨_, (LaurentSeries.exists_isExpansionAtZero_of_analyticAt han).choose_spec.1⟩
    · exact ⟨_, (hpole i hi).choose_spec.1⟩
  refine ⟨⟨g, hd, hex⟩, fun s' j hj => ?_, fun i hi j hj => ?_, hgK⟩
  · rcases eq_or_ne s' s with rfl | hs
    · rw [(isExpansionAtZero_expansionHom P _ _).eq_series het, HahnSeries.coeff_add, he0 j hj,
        add_zero, HahnSeries.coeff_single]
      simp
    · rw [if_neg fun h => hs h.1]
      exact coeff_expansion_eq_zero (isExpansionAtZero_expansionHom P _ _)
        (hnear _ (mem_range_self s') (hβ.ne hs)) hj
  · rw [(isExpansionAtZero_expansionHom P _ i).eq_series (hpole i hi).choose_spec.1]
    exact (hpole i hi).choose_spec.2 j hj

/-- **Functions with one exact principal part at finitely many branches**: at one branch `ξ ^ d`
and at the others zero, all up to the order `o`, for every `d ≤ o`, bounded geometrically. -/
theorem exists_multiBranchFunctions {ν : Type*} [Fintype ν] [DecidableEq ν] (β : ν → κ)
    (hβ : Function.Injective β)
    (hx : ∀ y : X, ∃ i, i ∉ range β ∧ P.point i ∈ connectedComponent y)
    (hr : IsDiscRadius P r) (o : ℕ) :
    ∃ (n : ℕ) (M R : ℝ) (g : ν → ℤ → markedFunctions P), 0 ≤ M ∧ 1 ≤ R ∧
      ∀ s, ∀ d ≤ (o : ℤ),
        (∀ s', ∀ j ≤ (o : ℤ), (expansionHom P (g s d) (β s')).coeff j =
          if s' = s ∧ j = d then 1 else 0) ∧
        (∀ i ∉ range β, ∀ j < -(n : ℤ), (expansionHom P (g s d) i).coeff j = 0) ∧
        ∀ y ∈ discExterior P r, ‖(g s d).1 y‖ ≤ M * R ^ d.natAbs := by
  classical
  have := Fintype.ofFinite κ
  choose n M R hM hR g hgb hgx hgK using exists_principalBranch hβ hx hr
  have hjet : ∀ (s : ν) (i : ℕ), ∃ φ : markedFunctions P, ∀ s', ∀ j ≤ (o : ℤ),
      (expansionHom P φ (β s')).coeff j = if s' = s ∧ j = i then 1 else 0 := by
    intro s i
    obtain ⟨x, hxβ, hxc⟩ := hx (P.point (β s))
    obtain ⟨c, hc, hcs, hcB⟩ := exists_expansions_jet_finset P
      (B := (Finset.univ.erase s).image β) (a := β s) (x := x)
      (by simp [hβ.eq_iff]) (fun h => hxβ ⟨s, h.symm⟩)
      (fun h => hxβ (by simp only [Finset.mem_image] at h; exact h.imp fun _ => And.right)) hxc
      (HahnSeries.single (i : ℤ) 1) ((o : ℤ) + 1) ((o : ℤ) + 1)
    obtain ⟨φ, rfl⟩ := (mem_expansions_iff_expansionHom P).1 hc
    refine ⟨φ, fun s' j hj => ?_⟩
    rcases eq_or_ne s' s with rfl | hs
    · have h := hcs j (by omega)
      rw [HahnSeries.coeff_sub, sub_eq_zero] at h
      rw [h, HahnSeries.coeff_single]
      simp
    · rw [hcB (β s') (Finset.mem_image.2 ⟨s', by simp [hs], rfl⟩) j (by omega),
        if_neg fun h => hs h.1]
  choose φ hφ using hjet
  choose B hB0 hB using fun p : ν × Fin (o + 1) => exists_norm_le_discExterior hr (φ p.1 p.2)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ (p : ν × Fin (o + 1)) i, ∀ j < -(m : ℤ),
      (expansionHom P (φ p.1 p.2) i).coeff j = 0 := by
    obtain ⟨m, hm⟩ := Finite.exists_le fun q : (ν × Fin (o + 1)) × κ =>
      (-(expansionHom P (φ q.1.1 q.1.2) q.2).order).toNat
    exact ⟨m, fun p i j hj => HahnSeries.coeff_eq_zero_of_lt_order
      (by have := hm (p, i); simp only at this; omega)⟩
  set R' := 1 + ∑ s, R s
  set M' := 1 + ∑ s, M s
  have hR0 : ∀ s, 0 ≤ R s := fun s => zero_le_one.trans (hR s)
  have hR1 : 1 ≤ R' := le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => hR0 s)
  have hR' : ∀ s, R s ≤ R' := fun s =>
    (Finset.single_le_sum (fun t _ => hR0 t) (Finset.mem_univ s)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hM1 : 1 ≤ M' := le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => hM s)
  have hM' : ∀ s, M s ≤ M' := fun s =>
    (Finset.single_le_sum (fun t _ => hM t) (Finset.mem_univ s)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hM'0 : 0 ≤ M' := zero_le_one.trans hM1
  have hr0 : ∀ p : ν × Fin (o + 1), 0 ≤ r ^ (-((p.2 : ℕ) : ℤ)) * B p := fun p =>
    mul_nonneg (zpow_nonneg hr.pos.le _) (hB0 p)
  have hA : 0 ≤ M' * (1 + ∑ p : ν × Fin (o + 1), r ^ (-((p.2 : ℕ) : ℤ)) * B p) :=
    mul_nonneg hM'0 (add_nonneg zero_le_one (Finset.sum_nonneg fun p _ => hr0 p))
  have hBs : 0 ≤ ∑ p, B p := Finset.sum_nonneg fun p _ => hB0 p
  let cor : ν → ℕ → ν × Fin (o + 1) → ℂ := fun s N p =>
    (expansionHom P (g s N) (β p.1)).coeff ((p.2 : ℕ) : ℤ)
  refine ⟨max (∑ s, n s) m,
    M' * (1 + ∑ p : ν × Fin (o + 1), r ^ (-((p.2 : ℕ) : ℤ)) * B p) + ∑ p, B p, R',
    fun s d => if d < 0 then g s d.natAbs - ∑ p, cor s d.natAbs p • φ p.1 p.2 else φ s d.toNat,
    ?_, hR1, fun s d hd => ?_⟩
  · exact add_nonneg hA hBs
  rcases lt_or_ge d 0 with hd0 | hd0
  · -- a principal part, corrected by jets
    obtain ⟨N, hN, rfl⟩ : ∃ N : ℕ, 1 ≤ N ∧ d = -(N : ℤ) := ⟨d.natAbs, by omega, by omega⟩
    simp only [if_pos hd0, Int.natAbs_neg, Int.natAbs_natCast]
    refine ⟨fun s' j hj => ?_, fun i hi j hj => ?_, fun y hy => ?_⟩
    · simp only [map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul,
        hφ _ _ s' j hj, mul_ite, mul_one, mul_zero]
      rcases lt_or_ge j 0 with h0 | h0
      · rw [hgb s N s' j h0, Finset.sum_eq_zero fun p _ => if_neg fun h => by omega, sub_zero]
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
        rw [Finset.sum_eq_single (s', (⟨k, by omega⟩ : Fin (o + 1)))
          (fun p _ hp => if_neg fun h => hp (Prod.ext h.1.symm (Fin.ext (by
            simp only; exact_mod_cast h.2.symm)))) (by simp), if_pos ⟨rfl, rfl⟩, sub_self,
          if_neg fun h => by omega]
    · simp only [map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul]
      have hn : n s ≤ ∑ t, n t := Finset.single_le_sum (fun t _ => Nat.zero_le _)
        (Finset.mem_univ s)
      rw [hgx s N i hi j (by omega), zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [hm p i j (by omega), mul_zero]
    · have hN' : M s * R s ^ N ≤ M' * R' ^ N :=
        mul_le_mul (hM' s) (pow_le_pow_left₀ (hR0 s) (hR' s) N) (pow_nonneg (hR0 s) N) hM'0
      rw [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, Pi.sub_apply, Finset.sum_apply]
      refine (norm_sub_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hBs) (pow_nonneg
          (zero_le_one.trans hR1) N)))
      rw [mul_right_comm, mul_add, mul_one, Finset.mul_sum]
      refine add_le_add ((hgK s N y hy).trans hN') ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun p _ => ?_))
      rw [Submodule.coe_smul, Pi.smul_apply, norm_smul, ← mul_assoc]
      refine mul_le_mul ?_ (hB p y hy) (norm_nonneg _) (mul_nonneg (mul_nonneg hM'0
        (pow_nonneg (zero_le_one.trans hR1) N)) (zpow_nonneg hr.pos.le _))
      exact (norm_coeff_expansionHom_le hr (hgK s N) le_rfl (by linarith [hr.pos]) _ _).trans
        (mul_le_mul_of_nonneg_right hN' (zpow_nonneg hr.pos.le _))
  · -- a jet
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
    simp only [if_neg hd0.not_gt, Int.toNat_natCast]
    refine ⟨fun s' j hj => hφ s k s' j hj, fun i _ j hj => ?_, fun y hy => ?_⟩
    · exact hm (s, ⟨k, by omega⟩) i j (by omega)
    · refine (hB (s, ⟨k, by omega⟩) y hy).trans ((Finset.single_le_sum (fun p _ => hB0 p)
        (Finset.mem_univ _)).trans ?_)
      exact (le_add_of_nonneg_left hA).trans
        (le_mul_of_one_le_right (add_nonneg hA hBs) (one_le_pow₀ hR1))

/-- **Functions with one exact principal part at the two branches of a node**, up to the order
`o`, bounded geometrically. -/
theorem exists_branchFunctions (hab : a ≠ b)
    (hx : ∀ y : X, ∃ i, i ≠ a ∧ i ≠ b ∧ P.point i ∈ connectedComponent y)
    (hr : IsDiscRadius P r) (o : ℕ) :
    ∃ (n : ℕ) (M R : ℝ) (g : Bool → ℕ → markedFunctions P), 0 ≤ M ∧ 1 ≤ R ∧ ∀ s N, 1 ≤ N →
      (∀ s', ∀ j ≤ (o : ℤ), (expansionHom P (g s N) (branchPoint a b s')).coeff j =
        if s' = s ∧ j = -(N : ℤ) then 1 else 0) ∧
      (∀ i, i ≠ a → i ≠ b → ∀ j < -(n : ℤ), (expansionHom P (g s N) i).coeff j = 0) ∧
      ∀ y ∈ discExterior P r, ‖(g s N).1 y‖ ≤ M * R ^ N := by
  obtain ⟨n, M, R, g, hM, hR, hg⟩ := exists_multiBranchFunctions (branchPoint a b)
    (branchPoint_injective hab)
    (fun y => (hx y).imp fun i h => ⟨by rintro ⟨_ | _, rfl⟩ <;> simp at h, h.2.2⟩) hr o
  refine ⟨n, M, R, fun s N => g s (-(N : ℤ)), hM, hR, fun s N _ => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hg s (-(N : ℤ)) (by omega)
  exact ⟨h₁, fun i hia hib => h₂ i (by rintro ⟨_ | _, rfl⟩ <;> simp_all),
    by simpa using h₃⟩

end FarTopology.ConformalBlocks

end
