/-
The genera of the limit over the body of a cluster.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Ramification
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PlaneCoverSurface
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Orders
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Components

/-!
# Counting the genera

The orders of the differential of a meromorphic function add up, over all components, to twice
the genera less two.  On the compact surface over a plane less finitely many points, where the
function is a `k`-th power at each end and `d` sheets lie over each, this is the number of points
less one, times `d`, less the number of ends.

## Main results

* `StableMappingClass.Moduli.sum_ramification_eq`: the count for any function.
* `StableMappingClass.Moduli.finsum_genus_of_ends`: the count for a completed covering.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- **The degree of a differential, on all components.**  If the increments of a meromorphic
function have order one off the finite set `Q`, the orders of its differential at `Q` add up to
the sum over the components of twice the genus less two. -/
theorem sum_ramification_eq
    {f : X → ℂ} {P Q : Finset X} (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0)
    (hne : ∀ x ∈ Q, RiemannSurface.order (fun y => f y - f x) x ≠ ⊤)
    (hreg : ∀ x ∉ Q, RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ)) :
    ∑ x ∈ Q, ramification f x = ∑ᶠ K : ConnectedComponents X,
      (2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ) - 2) := by
  classical
  have := finite_connectedComponents X
  have := Fintype.ofFinite (ConnectedComponents X)
  have hne' : ∀ x, RiemannSurface.order (fun y => f y - f x) x ≠ ⊤ := fun x => by
    by_cases hx : x ∈ Q
    exacts [hne x hx, by simp [hreg x hx]]
  have hK : ∀ K : ConnectedComponents X,
      ∑ x ∈ Q.filter (ConnectedComponents.mk · = K), ramification f x =
      2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ) - 2 := fun K => by
    obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe K
    have hset : connectedComponent x₀ =
        {x | ConnectedComponents.mk x = ConnectedComponents.mk x₀} :=
      (connectedComponents_preimage_singleton).symm
    change _ = 2 * (Surface.genus
      ↥{x | ConnectedComponents.mk x = ConnectedComponents.mk x₀} : ℤ) - 2
    rw [← genus_eq_of_homeomorph (Homeomorph.setCongr hset),
      ← finsum_mem_order_sub_one hhol hneg x₀ fun x _ => hne' x]
    refine (finsum_mem_eq_sum_of_inter_support_eq (ramification f) ?_).symm
    ext x
    have h0 : ramification f x ≠ 0 → x ∈ Q := fun h => by
      by_contra hx
      exact h (by simp [ramification, hreg x hx])
    simp only [hset, mem_inter_iff, Function.mem_support, Finset.coe_filter, mem_ofPred_eq]
    tauto
  rw [finsum_eq_sum_of_fintype]
  simp_rw [← hK]
  exact (Finset.sum_fiberwise _ _ _).symm

omit [CompactSpace X] in
/-- A local biholomorphism onto the plane has increments of order one. -/
theorem order_sub_eq_one_of_isLocalDiffeomorphAt {f : X → ℂ} {x : X}
    (hf : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω f x) :
    RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ) := by
  rw [show (fun y => f y - f x) = (fun w => w - f x) ∘ f from rfl,
    order_comp_isLocalDiffeomorphAt hf, order_eq_of_plane,
    meromorphicOrderAt_eq_int_iff (by fun_prop)]
  exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun w => by simp⟩

omit [CompactSpace X] in
/-- A function that is `C * uᵐ` near the origin of a coordinate, off that origin, has order `m`
there. -/
theorem order_eq_of_zpow {z : OpenPartialHomeomorph X ℂ}
    (hz : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (h0 : (0 : ℂ) ∈ z.target) {f : X → ℂ} {C : ℂ}
    (hC : C ≠ 0) {m : ℤ} (hf : ∀ᶠ u in 𝓝[≠] (0 : ℂ), f (z.symm u) = C * u ^ m) :
    RiemannSurface.order f (z.symm 0) = (m : WithTop ℤ) := by
  rw [← order_comp_isLocalDiffeomorphAt (isLocalDiffeomorphAt_coord_symm hz h0), order_eq_of_plane]
  have hmer : MeromorphicAt (fun u : ℂ => C * u ^ m) 0 :=
    (MeromorphicAt.const C 0).mul ((MeromorphicAt.id 0).zpow m)
  have he : (f ∘ z.symm) =ᶠ[𝓝[≠] (0 : ℂ)] fun u => C * u ^ m := hf
  rw [meromorphicOrderAt_congr he, meromorphicOrderAt_eq_int_iff hmer]
  exact ⟨fun _ => C, analyticAt_const, hC, Eventually.of_forall fun u => by simp [mul_comm]⟩

/-- **The genera of a completed covering.**  Let `φ` be a local biholomorphism off the centres of
disjoint coordinate discs, the parameter of an end at `uᵏ` in each, with `k` adding up to `d` over
every end.  Then twice the genera less two add up to the number of points less one, times `d`,
less the number of centres. -/
theorem finsum_genus_of_ends
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℂ) {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) {R : ℝ}
    (hR : 0 < R) {φ : X → ℂ} {m : ℕ} {o : Fin m → Option ι} {k : Fin m → ℕ}
    {z : Fin m → OpenPartialHomeomorph X ℂ} (hk : ∀ a, 0 < k a)
    (hz : ∀ a, z a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ (z a).target = ball 0 1)
    (hdisj : Pairwise (Disjoint on fun a => (z a).source))
    (hφ : ∀ x, x ∉ range (fun a => (z a).symm 0) → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ x)
    (hend : ∀ a, ∀ u ∈ ring 0 1, φ ((z a).symm u) = endValue p ρ R (o a) (u ^ k a))
    {d : ℕ} (hsum : ∀ e, ∑ a with o a = e, k a = d) :
    ∑ᶠ K : ConnectedComponents X,
      (2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ) - 2) =
      ((Fintype.card ι : ℤ) - 1) * d - m := by
  classical
  set c : Fin m → X := fun a => (z a).symm 0
  have h0 : ∀ a, (0 : ℂ) ∈ (z a).target := fun a => (hz a).2.symm ▸ mem_ball_self one_pos
  have hcs : ∀ a, c a ∈ (z a).source := fun a => (z a).map_target (h0 a)
  have hinj : Injective c := fun a b h => by_contra fun hab =>
    disjoint_left.1 (hdisj hab) (hcs a) (h ▸ hcs b)
  -- the function with the right values at the centres
  let v : Fin m → ℂ := fun a => (o a).elim 0 p
  let f : X → ℂ := extend c v φ
  have hfc : ∀ a, f (c a) = v a := fun a => hinj.extend_apply _ _ a
  have hfx : ∀ x, x ∉ range c → f x = φ x := fun x hx =>
    extend_apply' _ _ _ fun ⟨a, ha⟩ => hx ⟨a, ha⟩
  have hnot : ∀ a, ∀ u ∈ ring 0 1, (z a).symm u ∉ range c := by
    rintro a u hu ⟨b, hb⟩
    have hut : u ∈ (z a).target := (hz a).2.symm ▸ mem_ball_zero_iff.2 hu.2
    obtain rfl : b = a := by_contra fun hba =>
      disjoint_left.1 (hdisj hba) (hcs b) (hb ▸ (z a).map_target hut)
    exact ne_zero_of_mem_ring le_rfl hu ((z b).symm.injOn (h0 b) hut hb).symm
  have hfu : ∀ a, ∀ u ∈ ring 0 1, f ((z a).symm u) = endValue p ρ R (o a) (u ^ k a) := fun a u hu =>
    (hfx _ (hnot a u hu)).trans (hend a u hu)
  have hpunct : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ ring 0 1 := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
      with u hu hu0
    exact ⟨norm_pos_iff.2 hu0, mem_ball_zero_iff.1 hu⟩
  let mult : Option ι → ℕ → ℤ := fun e j => e.elim (-(j : ℤ)) fun _ => (j : ℤ)
  have hincr : ∀ a, RiemannSurface.order (fun y => f y - f (c a)) (c a) =
      ((mult (o a) (k a) : ℤ) : WithTop ℤ) := by
    intro a
    rw [hfc]
    cases ha : o a with
    | none =>
      refine order_eq_of_zpow (hz a).1 (h0 a) (C := (R : ℂ))
        (Complex.ofReal_ne_zero.2 hR.ne') ?_
      filter_upwards [hpunct] with u hu
      simp [v, ha, hfu a u hu, endValue, mult, div_eq_mul_inv]
    | some i =>
      refine order_eq_of_zpow (hz a).1 (h0 a) (C := (ρ i : ℂ))
        (Complex.ofReal_ne_zero.2 (hρ i).ne') ?_
      filter_upwards [hpunct] with u hu
      simp [v, ha, hfu a u hu, endValue, mult]
  set P : Finset X := (Finset.univ.filter fun a => o a = none).image c
  set Q : Finset X := Finset.univ.image c
  have hQ : ∀ {x}, x ∉ Q → x ∉ range c := fun {x} hx ⟨a, ha⟩ =>
    hx (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩)
  have hoff : ∀ x ∉ range c, f =ᶠ[𝓝 x] φ := fun x hx =>
    eventually_of_mem ((finite_range c).isClosed.isOpen_compl.mem_nhds hx) hfx
  have hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
    intro x hx
    by_cases hxc : x ∈ range c
    · obtain ⟨a, rfl⟩ := hxc
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 fun h => hx
        (Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩, rfl⟩)
      have hza : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z a) (c a) :=
        (contMDiffAt_of_mem_maximalAtlas (hz a).1 (hcs a)).mdifferentiableAt (by simp)
      refine (MDifferentiableAt.comp (c a) (g := fun u : ℂ => p i + ρ i * u ^ k a)
        (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop)) hza).congr_of_eventuallyEq ?_
      filter_upwards [(z a).open_source.mem_nhds (hcs a)] with y hy
      have hyt := (z a).map_source hy
      rw [(hz a).2, mem_ball_zero_iff] at hyt
      rw [comp_apply]
      rcases eq_or_ne (z a y) 0 with h | h
      · rw [show y = c a by rw [← (z a).left_inv hy, h], hfc]
        simp [v, hi, c, (z a).right_inv (h0 a), (hk a).ne']
      · rw [← (z a).left_inv hy, hfu a _ ⟨norm_pos_iff.2 h, hyt⟩, hi]
        simp [endValue, (z a).left_inv hy]
    · exact ((hφ x hxc).contMDiffAt.mdifferentiableAt (by simp)).congr_of_eventuallyEq (hoff x hxc)
  have hneg : ∀ x ∈ P, RiemannSurface.order f x < 0 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    have ha' := (Finset.mem_filter.1 ha).2
    have h := hincr a
    simp only [hfc, v, ha', Option.elim_none, sub_zero, mult] at h
    rw [h]
    exact_mod_cast Int.neg_neg_of_pos (Int.natCast_pos.2 (hk a))
  have hreg : ∀ x ∉ Q, RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ) :=
    fun x hx => order_sub_eq_one_of_isLocalDiffeomorphAt
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hφ x (hQ hx)) (hoff x (hQ hx)).symm)
  rw [← sum_ramification_eq hhol hneg (Q := Q)
    (fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; simp [hincr a]) hreg,
    Finset.sum_image hinj.injOn]
  have hval : ∀ a, ramification f (c a) = mult (o a) (k a) - 1 := fun a => by
    simp [ramification, hincr a]
  simp only [hval, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ o (fun a => mult (o a) (k a)), Fintype.sum_option]
  have he : ∀ e, ∑ a with o a = e, mult (o a) (k a) = e.elim (-(d : ℤ)) fun _ => (d : ℤ) := by
    intro e
    rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]]
    cases e <;>
      simp only [mult, Option.elim_none, Option.elim_some, Finset.sum_neg_distrib, neg_inj] <;>
      exact_mod_cast hsum _
  simp only [he, Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

end StableMappingClass.Moduli
