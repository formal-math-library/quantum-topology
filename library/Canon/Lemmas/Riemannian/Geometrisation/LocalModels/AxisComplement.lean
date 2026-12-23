/-
The complement of an axis in a model with infinite cyclic deck group.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Product

/-!
# Complements of axes

Let `Y` be a covering of `X` with cyclic deck group and `Θ : Y ≃ₜ ℝ × ℂ`, and let `c` be a curve
in `Y` that meets each level of the first coordinate once and whose image is invariant.  The
complement of the image of `c` in `X` has a fundamental group that is an extension of a cyclic
group by `ℤ`, as the complement of the curve upstairs is `ℝ` times a punctured plane; so it is
finitely generated and has an abelian subgroup of finite index.  This is what the collapse needs
around a member with non-trivial image: no soul theorem and no classification of models.

## Main results

* `LocalModels.exists_abelian_finiteIndex_of_cyclic_ker`: cyclic by cyclic is virtually abelian.
* `LocalModels.exists_abelian_finiteIndex_compl_axis`: the complement of an axis.
-/

open Set Topology

namespace LocalModels

/-- An extension of a cyclic group by a cyclic group is finitely generated and has an abelian
subgroup of finite index. -/
theorem exists_abelian_finiteIndex_of_cyclic_ker {E H : Type*} [Group E] [Group H] [IsCyclic H]
    (f : E →* H) [IsCyclic f.ker] :
    Group.FG E ∧ ∃ A : Subgroup E, A.FiniteIndex ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  classical
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := f.ker)
  obtain ⟨h, hh⟩ := IsCyclic.exists_generator (α := f.range)
  obtain ⟨e, he⟩ := h.2
  have hker : ∀ x ∈ f.ker, ∃ n : ℤ, (a : E) ^ n = x := fun x hx => by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (ha ⟨x, hx⟩)
    exact ⟨n, by simpa using congrArg Subtype.val hn⟩
  have hdec : ∀ x : E, ∃ m n : ℤ, x = e ^ m * (a : E) ^ n := fun x => by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hh ⟨f x, x, rfl⟩)
    have hm' : f x = f e ^ m := by rw [he]; simpa using (congrArg Subtype.val hm).symm
    obtain ⟨n, hn⟩ := hker ((e ^ m)⁻¹ * x) (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hm', inv_mul_cancel])
    exact ⟨m, n, by rw [hn, mul_inv_cancel_left]⟩
  refine ⟨⟨⟨{e, (a : E)}, by
      rw [eq_top_iff]
      intro x _
      obtain ⟨m, n, rfl⟩ := hdec x
      exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) m)
        (zpow_mem (Subgroup.subset_closure (by simp)) n)⟩⟩, ?_⟩
  -- a power of `e` centralises the kernel
  obtain ⟨k, hk, hcomm⟩ : ∃ k : ℕ, 0 < k ∧ e ^ k * (a : E) * (e ^ k)⁻¹ = a := by
    obtain ⟨i, hi⟩ := hker (e * a * e⁻¹) (f.normal_ker.conj_mem _ a.2 e)
    by_cases h0 : IsOfFinOrder (a : E)
    · have hmem : ∀ m : ℕ, e ^ m * (a : E) * (e ^ m)⁻¹ ∈ Subgroup.zpowers (a : E) := fun m => by
        obtain ⟨n, hn⟩ := hker _ (f.normal_ker.conj_mem _ a.2 (e ^ m))
        exact Subgroup.mem_zpowers_iff.2 ⟨n, hn⟩
      have := h0.finite_zpowers.to_subtype
      obtain ⟨m, m', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
        fun m : ℕ => (⟨_, hmem m⟩ : Subgroup.zpowers (a : E))
      wlog hlt : m < m' generalizing m m'
      · exact this m' m hne.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      refine ⟨d + 1, by omega, ?_⟩
      have h : e ^ m * (a : E) * (e ^ m)⁻¹ =
          e ^ (m + (d + 1)) * (a : E) * (e ^ (m + (d + 1)))⁻¹ := congrArg Subtype.val heq
      calc e ^ (d + 1) * (a : E) * (e ^ (d + 1))⁻¹
          = (e ^ m)⁻¹ * (e ^ (m + (d + 1)) * (a : E) * (e ^ (m + (d + 1)))⁻¹) * e ^ m := by
            rw [pow_add]; group
        _ = a := by rw [← h]; group
    · obtain ⟨j, hj⟩ := hker (e⁻¹ * a * e) (by simpa using f.normal_ker.conj_mem _ a.2 e⁻¹)
      have h1 : (a : E) ^ (i * j) = a := by
        have h : e * (a : E) ^ j * e⁻¹ = a := by rw [hj]; group
        rwa [← conj_zpow, ← hi, ← zpow_mul] at h
      have h2 : i * j = 1 :=
        injective_zpow_iff_not_isOfFinOrder.2 h0 (h1.trans (zpow_one _).symm)
      have h3 : i * i = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with rfl | rfl <;> rfl
      refine ⟨2, two_pos, ?_⟩
      calc e ^ 2 * (a : E) * (e ^ 2)⁻¹ = e * (e * a * e⁻¹) * e⁻¹ := by rw [pow_two]; group
        _ = (e * a * e⁻¹) ^ i := by rw [conj_zpow, hi]
        _ = a := by rw [← hi, ← zpow_mul, h3, zpow_one]
  refine ⟨Subgroup.closure {(a : E), e ^ k}, ?_, ?_⟩
  · have hsurj : Function.Surjective fun r : Fin k =>
        (QuotientGroup.mk (e ^ (r : ℕ)) : E ⧸ Subgroup.closure {(a : E), e ^ k}) := fun q => by
      induction q using QuotientGroup.induction_on with
      | _ x =>
        obtain ⟨m, n, rfl⟩ := hdec x
        obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le
          (Int.emod_nonneg m (Int.natCast_ne_zero.2 hk.ne'))
        refine ⟨⟨r, by have := Int.emod_lt_of_pos m (Int.natCast_pos.2 hk); omega⟩, ?_⟩
        refine QuotientGroup.eq.2 ?_
        dsimp only
        rw [← mul_assoc, ← zpow_natCast e r, ← zpow_neg, ← zpow_add,
          show -(r : ℤ) + m = (k : ℤ) * (m / k) by have := Int.mul_ediv_add_emod m k; omega,
          zpow_mul, zpow_natCast]
        exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _)
          (zpow_mem (Subgroup.subset_closure (by simp)) _)
    have := Finite.of_surjective _ hsurj
    exact Subgroup.finiteIndex_of_finite_quotient
  · intro x hx y hy
    have hc : e ^ k * (a : E) = a * e ^ k := by rwa [mul_inv_eq_iff_eq_mul] at hcomm
    have hle : Subgroup.closure {(a : E), e ^ k} ≤
        Subgroup.centralizer (Subgroup.closure {(a : E), e ^ k} : Set E) := by
      rw [Subgroup.centralizer_closure]
      refine (Subgroup.closure_le _).2 fun z hz => ?_
      simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      rintro w hw
      rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> simp [hc]
    exact (Subgroup.mem_centralizer_iff.1 (hle hy) x hx)

/-- The fundamental group of a product with a simply connected space injects into that of the
other factor. -/
theorem injective_map_snd {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace A] (u : A × B) :
    Function.Injective (FundamentalGroup.map (⟨Prod.snd, continuous_snd⟩ : C(A × B, B)) u) := by
  intro α β h
  have h' : Path.Homotopic.projRight (α : Path.Homotopic.Quotient u u) =
      Path.Homotopic.projRight (β : Path.Homotopic.Quotient u u) := h
  rw [← Path.Homotopic.prod_projLeft_projRight (α : Path.Homotopic.Quotient u u),
    ← Path.Homotopic.prod_projLeft_projRight (β : Path.Homotopic.Quotient u u), h']
  congr 1
  exact Subsingleton.elim _ _

/-- The fundamental group of `ℝ × (ℂ \ 0)` is cyclic. -/
theorem isCyclic_fundamentalGroup_puncturedCylinder (u : ℝ × {z : ℂ // z ≠ 0}) :
    IsCyclic (FundamentalGroup (ℝ × {z : ℂ // z ≠ 0}) u) := by
  have h := Complex.isAddQuotientCoveringMap_exp
  obtain ⟨w, hw⟩ := h.surjective u.2
  have hcyc : IsCyclic (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I)))ᵐᵒᵖ :=
    (MulEquiv.isCyclic (MulEquiv.inv' _)).1 inferInstance
  have : IsCyclic (FundamentalGroup {z : ℂ // z ≠ 0} u.2) :=
    (MulEquiv.isCyclic (h.fundamentalGroupEquiv ⟨w, hw⟩)).2 hcyc
  exact isCyclic_of_injective _ (injective_map_snd u)

variable {Y X G : Type*} [TopologicalSpace Y] [TopologicalSpace X] [Group G]
  [IsCyclic G] [MulAction G Y] {p : Y → X}

/-- **The complement of an axis.** If a covering space with cyclic deck group is `ℝ × ℂ` and an
invariant closed curve in it meets each level once, the complement of its image has a fundamental
group that is finitely generated with an abelian subgroup of finite index. -/
theorem exists_abelian_finiteIndex_compl_axis (hp : IsQuotientCoveringMap p G) (Θ : Y ≃ₜ ℝ × ℂ)
    {c : ℝ → Y} (hc : Continuous c) (hlev : ∀ t, (Θ (c t)).1 = t)
    (hinv : ∀ (g : G) t, g • c t ∈ range c) (x : ↥(p '' range c)ᶜ) :
    Group.FG (FundamentalGroup ↥(p '' range c)ᶜ x) ∧
      ∃ A : Subgroup (FundamentalGroup ↥(p '' range c)ᶜ x), A.FiniteIndex ∧
        ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  let S : Set X := (p '' range c)ᶜ
  have hmem : ∀ y, p y ∈ S ↔ y ∉ range c := fun y => by
    refine not_congr ⟨?_, fun h => mem_image_of_mem p h⟩
    rintro ⟨_, ⟨t, rfl⟩, ht⟩
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 ht.symm
    exact hg ▸ hinv g t
  let _ : MulAction G (p ⁻¹' S) :=
    { smul := fun g y => ⟨g • (y : Y), show p (g • (y : Y)) ∈ S by rw [hp.map_smul]; exact y.2⟩
      one_smul := fun y => Subtype.ext (one_smul G (y : Y))
      mul_smul := fun g h y => Subtype.ext (mul_smul g h (y : Y)) }
  set q : p ⁻¹' S → S := S.restrictPreimage p
  have hq : IsQuotientCoveringMap q G :=
    { toIsQuotientMap := (hp.isCoveringMap.restrictPreimage S).isQuotientMap fun z =>
        let ⟨y, hy⟩ := hp.surjective z.1
        ⟨⟨y, show p y ∈ S from hy ▸ z.2⟩, Subtype.ext hy⟩
      continuous_const_smul := fun g => by
        have := hp.toContinuousConstSMul
        exact ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => by
        refine ⟨fun h => ?_, ?_⟩
        · obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (congrArg Subtype.val h)
          exact ⟨g, Subtype.ext hg⟩
        · rintro ⟨g, rfl⟩
          exact Subtype.ext (hp.map_smul g)
      disjoint := fun y => by
        obtain ⟨U, hU, hg⟩ := hp.disjoint (y : Y)
        refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
          fun g => ?_⟩
        rintro ⟨_, ⟨z, hz, rfl⟩, hz'⟩
        exact hg g ⟨_, ⟨z, hz, rfl⟩, hz'⟩ }
  -- upstairs the complement is a line times a punctured plane
  set κ : ℝ → ℂ := fun t => (Θ (c t)).2
  have hκ : Continuous κ := (Θ.continuous.comp hc).snd
  have hΘc : ∀ t, Θ (c t) = (t, κ t) := fun t => Prod.ext (hlev t) rfl
  have hout : ∀ y : Y, y ∉ range c ↔ (Θ y).2 - κ (Θ y).1 ≠ 0 := fun y => by
    refine ⟨fun hy h => hy ⟨(Θ y).1, Θ.injective ?_⟩, ?_⟩
    · rw [hΘc]
      exact Prod.ext rfl (sub_eq_zero.1 h).symm
    · rintro h ⟨t, rfl⟩
      rw [hΘc] at h
      exact h (sub_self _)
  let Φ : p ⁻¹' S ≃ₜ ℝ × {z : ℂ // z ≠ 0} :=
    { toFun := fun y => ((Θ (y : Y)).1, ⟨(Θ (y : Y)).2 - κ (Θ (y : Y)).1,
        (hout _).1 ((hmem _).1 y.2)⟩)
      invFun := fun u => ⟨Θ.symm (u.1, u.2.1 + κ u.1), (hmem _).2 ((hout _).2 (by
        simpa using u.2.2))⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun u => by
        refine Prod.ext (by simp) (Subtype.ext ?_)
        simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨y, hy⟩ := hq.surjective x
  have : IsCyclic (FundamentalGroup (p ⁻¹' S) y) :=
    have := isCyclic_fundamentalGroup_puncturedCylinder (Φ y)
    isCyclic_of_injective _ (FundamentalGroup.map_injective_of_comp_eq_id (Φ : C(p ⁻¹' S, ℝ × {z : ℂ // z ≠ 0}))
      (Φ.symm : C(ℝ × {z : ℂ // z ≠ 0}, p ⁻¹' S)) (ContinuousMap.ext fun z => Φ.symm_apply_apply z) y)
  let e : q ⁻¹' {x} := ⟨y, hy⟩
  have : IsCyclic Gᵐᵒᵖ := (MulEquiv.isCyclic (MulEquiv.inv' G)).1 inferInstance
  have : IsCyclic (hq.fundamentalGroupToMulOpposite e).ker := by
    rw [hq.ker_fundamentalGroupToMulOpposite e, hq.ker_monodromyPerm e]
    exact isCyclic_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  exact exists_abelian_finiteIndex_of_cyclic_ker (hq.fundamentalGroupToMulOpposite e)

end LocalModels
