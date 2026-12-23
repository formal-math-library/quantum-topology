/-
The sides of an embedded product of the torus with the interval.
-/
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Connected.PathConnected

/-!
# The sides of an embedded product region

An embedded product `W` of the torus with the interval in a 3-manifold with boundary is open off
its two ends, by invariance of domain.  So a connected set off the ends lies in it or misses it,
a product neighbourhood of an end lies in it on one side exactly, and it is a neighbourhood of an
end which is a component of the boundary.

## Main results

* `NormalSurfaces.TorusFamily.subset_or_disjoint_of_isPreconnected`: connected sets off the ends.
* `NormalSurfaces.TorusFamily.exists_side`: the one side of a product neighbourhood of an end.
* `NormalSurfaces.TorusFamily.range_mem_nhds_boundary_end`: the end in the boundary.
-/

open Set Function Topology Filter
open scoped unitInterval

namespace NormalSurfaces.TorusFamily

variable {M : Type*} [TopologicalSpace M]

/-- An injective continuous image of an open part of the torus times the line in a 3-manifold
with boundary is open and lies in the interior. -/
theorem isOpen_image_and_subset_interior_torusLine
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) {U : Set ((Circle × Circle) × ℝ)}
    (hU : IsOpen U) {f : (Circle × Circle) × ℝ → M} (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) ∧ f '' U ⊆ Canon.manifoldInterior 3 M := by
  let pr : EuclideanSpace ℝ (Fin 3) → (Circle × Circle) × ℝ := fun v =>
    ((Circle.exp (v 0), Circle.exp (v 1)), v 2)
  have hpr : Continuous pr := by fun_prop
  suffices key : ∀ p ∈ U, ∃ W, IsOpen W ∧ W ⊆ f '' U ∧ W ⊆ Canon.manifoldInterior 3 M ∧ f p ∈ W by
    refine ⟨isOpen_iff_forall_mem_open.2 ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨W, hW, hWU, -, hpW⟩ := key p hp
      exact ⟨W, hWU, hW, hpW⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨W, -, -, hWi, hpW⟩ := key p hp
      exact hWi hpW
  rintro ⟨⟨z, w⟩, t⟩ hp
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  obtain ⟨b, rfl⟩ := Circle.exp_surjective w
  let V : Set (EuclideanSpace ℝ (Fin 3)) := pr ⁻¹' U ∩ ({v | |v 0 - a| < 1} ∩ {v | |v 1 - b| < 1})
  have hV : IsOpen V := (hU.preimage hpr).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  have hVi : InjOn pr V := fun v hv v' hv' h => by
    simp only [pr, Prod.mk.injEq] at h
    have hexp : ∀ {c x y : ℝ}, |x - c| < 1 → |y - c| < 1 → Circle.exp x = Circle.exp y → x = y :=
      fun {c x y} hx hy he => by
        obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 he
        obtain rfl | hne := eq_or_ne j 0
        · simpa using hj
        have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h3 : |x - y| = |(j : ℝ)| * (2 * Real.pi) := by
          rw [hj, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos]
        have h4 := abs_sub_le x c y
        rw [abs_sub_comm c y] at h4
        nlinarith [Real.pi_gt_three]
    ext i
    fin_cases i
    · exact hexp hv.2.1 hv'.2.1 h.1.1
    · exact hexp hv.2.2 hv'.2.2 h.1.2
    · exact h.2
  obtain ⟨ho, hint⟩ := Canon.isOpen_image_and_subset_manifoldInterior hM hV
    (hf.comp hpr.continuousOn fun v hv => hv.1) (hi.comp hVi fun v hv => hv.1)
  refine ⟨_, ho, ?_, hint, WithLp.toLp 2 ![a, b, t], ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨pr v, hv.1, rfl⟩
  · simpa [pr] using hp
  · simp
  · simp
  · simp [pr]

variable {Φ : (Circle × Circle) × I → M} (hΦ : IsEmbedding Φ)

include hΦ in
/-- An embedded product is open off its ends, and there it consists of interior points. -/
theorem isOpen_product_off_ends (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) :
    IsOpen (Φ '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1}) ∧
      Φ '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} ⊆ Canon.manifoldInterior 3 M := by
  have himg : Φ '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} = (fun p : (Circle × Circle) × ℝ =>
      Φ (p.1, projIcc 0 1 zero_le_one p.2)) '' {p | p.2 ∈ Ioo (0 : ℝ) 1} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨k, t⟩, ⟨h0, h1⟩, rfl⟩
      exact ⟨(k, t), ⟨t.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm),
        t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)⟩, by simp⟩
    · rintro _ ⟨⟨k, t⟩, ht, rfl⟩
      refine ⟨_, ⟨fun e => ?_, fun e => ?_⟩, rfl⟩ <;>
        simp [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht), Subtype.ext_iff] at e
      · exact ht.1.ne' e
      · exact ht.2.ne e
  rw [himg]
  refine isOpen_image_and_subset_interior_torusLine hM (isOpen_Ioo.preimage continuous_snd)
    (hΦ.continuous.comp (by fun_prop)).continuousOn fun p hp q hq h => ?_
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hΦ.injective h)
  rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hp),
    projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hq)] at h2
  exact Prod.ext h1 (congrArg Subtype.val h2)

include hΦ in
/-- A connected set off the two ends lies in the product or misses it. -/
theorem subset_or_disjoint_of_isPreconnected [T2Space M]
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) {S : Set M} (hS : IsPreconnected S)
    (h0 : ∀ k, Φ (k, 0) ∉ S) (h1 : ∀ k, Φ (k, 1) ∉ S) :
    S ⊆ range Φ ∨ Disjoint S (range Φ) := by
  have hsub : S ⊆ Φ '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} ∪ (range Φ)ᶜ := fun x hx => by
    by_cases hxΦ : x ∈ range Φ
    · obtain ⟨⟨k, t⟩, rfl⟩ := hxΦ
      exact .inl ⟨(k, t), ⟨fun (e : t = 0) => h0 k (e ▸ hx),
        fun (e : t = 1) => h1 k (e ▸ hx)⟩, rfl⟩
    · exact .inr hxΦ
  exact (hS.subset_or_subset (isOpen_product_off_ends hΦ hM).1
    (isCompact_range hΦ.continuous).isClosed.isOpen_compl
    (disjoint_left.2 fun x hx hx' => hx' (image_subset_range _ _ hx)) hsub).imp
    (fun h => h.trans (image_subset_range _ _)) subset_compl_iff_disjoint_right.1

include hΦ in
/-- **The side of a neighbourhood of an end**: a product neighbourhood of the first end that
misses the second lies in the product on one closed side exactly. -/
theorem exists_side [T2Space M] (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)
    {d : (Circle × Circle) × ℝ → M} (hd : IsOpenEmbedding d) (h0 : ∀ k, d (k, 0) = Φ (k, 0))
    (h1 : ∀ k, Φ (k, 1) ∉ range d) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ p, d p ∈ range Φ ↔ 0 ≤ s * p.2 := by
  have hlev : ∀ p : (Circle × Circle) × ℝ, p.2 ≠ 0 → ∀ k, d p ≠ Φ (k, 0) := fun p hp k e => by
    rw [← h0] at e
    exact hp (congrArg Prod.snd (hd.injective e) :)
  have hside : ∀ s : ℝ, (d '' {p | 0 < s * p.2}) ⊆ range Φ ∨
      Disjoint (d '' {p | 0 < s * p.2}) (range Φ) := fun s => by
    refine subset_or_disjoint_of_isPreconnected hΦ hM ?_ ?_ fun k h =>
      h1 k (image_subset_range _ _ h)
    · rw [show {p : (Circle × Circle) × ℝ | 0 < s * p.2} = univ ×ˢ {t | 0 < s * t} by ext; simp]
      exact (isPreconnected_univ.prod (convex_halfSpace_gt (IsLinearMap.mk' (fun t : ℝ => s * t)
        ⟨fun a b => mul_add s a b, fun c a => mul_left_comm s c a⟩).isLinear 0).isPreconnected
        ).image d hd.continuous.continuousOn
    · rintro k ⟨p, hp, e⟩
      exact hlev p (fun e0 => by simp [e0] at hp) k e
  obtain ⟨v, hv, hkv⟩ : ∃ v : Set I, IsOpen v ∧ (0 : I) ∈ v ∧ univ ×ˢ v ⊆ Φ ⁻¹' range d := by
    obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma
      (isCompact_univ (X := Circle × Circle))
      (isCompact_singleton (x := (0 : I))) (hd.isOpen_range.preimage hΦ.continuous)
      (by rintro ⟨k, t⟩ ⟨-, rfl : t = 0⟩; exact ⟨(k, 0), h0 k⟩)
    exact ⟨v, hv, h0v rfl, fun p hp => huv ⟨hu (mem_univ _), hp.2⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 hkv.1
  set V : Set I := {t | (t : ℝ) < ε}
  have hVv : V ⊆ v := fun t ht => hball <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simpa [abs_of_nonneg t.2.1] using (show (t : ℝ) < ε from ht)
  have hS0 : IsPreconnected (Φ '' (univ ×ˢ {t : I | (t : ℝ) ∈ Ioo 0 ε})) := by
    refine (isPreconnected_univ.prod ?_).image Φ hΦ.continuous.continuousOn
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have : (Subtype.val '' {t : I | (t : ℝ) ∈ Ioo 0 ε}) = Icc 0 1 ∩ Ioo 0 ε := by
      exact Subtype.image_preimage_coe _ _
    rw [this]
    exact ((convex_Icc 0 1).inter (convex_Ioo 0 ε)).isPreconnected
  have hS0d : Φ '' (univ ×ˢ {t : I | (t : ℝ) ∈ Ioo 0 ε}) ⊆
      d '' {p | 0 < p.2} ∪ d '' {p | p.2 < 0} := by
    rintro _ ⟨⟨k, t⟩, ⟨-, ht⟩, rfl⟩
    obtain ⟨q, hq⟩ := hkv.2 ⟨mem_univ k, hVv ht.2⟩
    rcases lt_trichotomy q.2 0 with h | h | h
    · exact .inr ⟨q, h, hq⟩
    · rw [show q = (q.1, 0) from Prod.ext rfl h, h0] at hq
      exact absurd (congrArg Subtype.val (congrArg Prod.snd (hΦ.injective hq))).symm ht.1.ne'
    · exact .inl ⟨q, h, hq⟩
  have hne : ∃ t : I, (t : ℝ) ∈ Ioo 0 ε :=
    ⟨⟨min (ε / 2) 1, ⟨by positivity, min_le_right _ _⟩⟩, by
      exact ⟨by positivity, (min_le_left _ _).trans_lt (by linarith)⟩⟩
  obtain ⟨s, hs, hS0s⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Φ '' (univ ×ˢ {t : I | (t : ℝ) ∈ Ioo 0 ε}) ⊆ d '' {p | 0 < s * p.2} := by
    rcases hS0.subset_or_subset (hd.isOpenMap _ (isOpen_lt continuous_const continuous_snd))
      (hd.isOpenMap _ (isOpen_lt continuous_snd continuous_const))
      ((disjoint_image_iff hd.injective).2 (disjoint_left.2 fun p (hp : 0 < p.2)
        (hp' : p.2 < 0) => hp.not_gt hp')) hS0d with h | h
    · exact ⟨1, .inl rfl, by simpa using h⟩
    · exact ⟨-1, .inr rfl, by simpa using h⟩
  have hin : d '' {p | 0 < s * p.2} ⊆ range Φ := (hside s).resolve_right fun h => by
    obtain ⟨t, ht⟩ := hne
    exact disjoint_left.1 h (hS0s ⟨((1, 1), t), ⟨trivial, ht⟩, rfl⟩) (mem_range_self _)
  have hout : Disjoint (d '' {p | 0 < -s * p.2}) (range Φ) := (hside (-s)).resolve_left fun h => by
    obtain ⟨U, hU, hUV⟩ := hΦ.isInducing.isOpen_iff.1
      (isOpen_univ.prod (isOpen_Iio.preimage continuous_subtype_val) :
        IsOpen (univ ×ˢ V : Set ((Circle × Circle) × I)))
    have hg : Continuous fun r : ℝ => d ((1, 1), -s * r) := hd.continuous.comp (by fun_prop)
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), d ((1, 1), -s * r) ∈ U :=
      Eventually.filter_mono nhdsWithin_le_nhds <| hg.continuousAt.eventually <| hU.mem_nhds <| by
        show d ((1, 1), -s * 0) ∈ U
        rw [mul_zero, h0]
        exact hUV.ge ⟨trivial, by simpa [V] using hε⟩
    obtain ⟨r, hrU, hr : (0 : ℝ) < r⟩ := (hev.and self_mem_nhdsWithin).exists
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨⟨k, t⟩, hkt⟩ := h ⟨((1, 1), -s * r), show 0 < -s * (-s * r) by nlinarith, rfl⟩
    have htV : (t : ℝ) < ε :=
      (hUV.le (show (k, t) ∈ Φ ⁻¹' U by rw [mem_preimage, hkt]; exact hrU)).2
    rcases t.2.1.eq_or_lt with h0t | h0t
    · exact hlev _ (by simp only; rcases hs with rfl | rfl <;> simp [hr.ne'])
        k (hkt.symm.trans (congrArg Φ (Prod.ext rfl (Subtype.ext h0t.symm))))
    · obtain ⟨q, hq, hqe⟩ := hS0s ⟨(k, t), ⟨trivial, h0t, htV⟩, rfl⟩
      rw [hd.injective (hqe.trans hkt)] at hq
      nlinarith [show 0 < s * (-s * r) from hq]
  refine ⟨s, hs, fun p => ⟨fun hp => not_lt.1 fun hlt => ?_, fun hp => ?_⟩⟩
  · exact disjoint_left.1 hout ⟨p, show 0 < -s * p.2 by linarith, rfl⟩ hp
  · rcases hp.eq_or_lt with h | h
    · have : p.2 = 0 := by
        rcases hs with rfl | rfl <;> linarith
      rw [show p = (p.1, 0) from Prod.ext rfl this, h0]
      exact mem_range_self _
    · exact hin ⟨p, h, rfl⟩

include hΦ in
/-- **An end in the boundary**: when the second end is a component of the boundary and the first
lies in the interior, the product is a neighbourhood of each point of the second. -/
theorem range_mem_nhds_boundary_end [T2Space M] (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)
    (h0 : ∀ k, Φ (k, 0) ∈ Canon.manifoldInterior 3 M) {x : M}
    (h1 : range (fun k => Φ (k, 1)) = connectedComponentIn (Canon.manifoldBoundary 3 M) x)
    (k : Circle × Circle) : range Φ ∈ 𝓝 (Φ (k, 1)) := by
  set g := Φ (k, 1)
  have hgG : g ∈ connectedComponentIn (Canon.manifoldBoundary 3 M) x := h1.le ⟨k, rfl⟩
  have hgb := connectedComponentIn_subset _ _ hgG
  obtain ⟨e, heg⟩ := hM.exists_chart g
  have he0 : (e g).val 0 = 0 := Canon.mem_manifoldBoundary_halfSpace_iff.1
    ((Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff e heg).1 hgb)
  have hT : IsClosed (range fun k => Φ (k, 0)) :=
    (isCompact_range (hΦ.continuous.comp (by fun_prop))).isClosed
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
    (e.isOpen_inter_preimage_symm hT.isOpen_compl)
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO (e g).val (by
    refine hOe.ge (show e g ∈ e.target ∩ e.symm ⁻¹' _ from ⟨e.map_source heg, ?_⟩)
    rw [mem_preimage, e.left_inv heg]
    exact fun ⟨k', hk'⟩ => hgb (hk' ▸ h0 k'))
  let B : Set (EuclideanHalfSpace 3) := Subtype.val ⁻¹' Metric.ball (e g).val r
  have hBt : ∀ v ∈ B, v ∈ e.target ∧ ∀ k', Φ (k', 0) ≠ e.symm v := fun v hv => by
    obtain ⟨h1, h2⟩ := hOe.le (show v ∈ Subtype.val ⁻¹' O from hrO hv)
    exact ⟨h1, fun k' e' => h2 ⟨k', e'⟩⟩
  have hsrc : IsOpen (e.symm '' B) :=
    e.isOpen_image_symm_of_subset_target (Metric.isOpen_ball.preimage continuous_subtype_val)
      fun v hv => (hBt v hv).1
  have hgB : g ∈ e.symm '' B := ⟨e g, Metric.mem_ball_self hr, e.left_inv heg⟩
  have hconv : ∀ C : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ C →
      C ⊆ {v | 0 ≤ v 0} → IsPreconnected (e.symm '' (B ∩ Subtype.val ⁻¹' C)) := fun C hC hC0 => by
    refine IsPreconnected.image ?_ e.symm (e.continuousOn_symm.mono fun v hv => (hBt v hv.1).1)
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have him : Subtype.val '' (B ∩ Subtype.val ⁻¹' C) = Metric.ball (e g).val r ∩ C :=
      Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact hv)
        fun v hv => ⟨⟨v, hC0 hv.2⟩, hv, rfl⟩
    exact (congrArg IsPreconnected him).mpr ((convex_ball _ _).inter hC).isPreconnected
  have hlin : IsLinearMap ℝ fun v : EuclideanSpace ℝ (Fin 3) => v 0 :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hbdB : ∀ v ∈ B, (e.symm v ∈ Canon.manifoldBoundary 3 M ↔ v.val 0 = 0) := fun v hv => by
    rw [Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff e (e.map_target (hBt v hv).1),
      e.right_inv (hBt v hv).1, Canon.mem_manifoldBoundary_halfSpace_iff]
  have hzero : e.symm '' (B ∩ Subtype.val ⁻¹' {v | v 0 = 0}) ⊆ range Φ := by
    refine ((hconv _ (convex_hyperplane hlin 0) fun v (hv : v 0 = 0) => hv.ge
      ).subset_connectedComponentIn ⟨e g, ⟨Metric.mem_ball_self hr, he0⟩, e.left_inv heg⟩
      (by rintro _ ⟨v, hv, rfl⟩; exact (hbdB v hv.1).2 hv.2)).trans ?_
    rw [← connectedComponentIn_eq hgG, ← h1]
    exact range_subset_iff.2 fun k' => mem_range_self _
  have hpos : e.symm '' (B ∩ Subtype.val ⁻¹' {v | 0 < v 0}) ⊆ range Φ := by
    refine (subset_or_disjoint_of_isPreconnected hΦ hM
      (hconv _ (convex_halfSpace_gt hlin 0) fun v (hv : 0 < v 0) => hv.le) ?_ ?_).resolve_right ?_
    · rintro k' ⟨v, hv, hve⟩
      exact (hBt v hv.1).2 k' hve.symm
    · rintro k' ⟨v, hv, hve⟩
      exact (ne_of_gt (show 0 < v.val 0 from hv.2)) ((hbdB v hv.1).1
        (hve ▸ connectedComponentIn_subset _ _ (h1.le ⟨k', rfl⟩)))
    · obtain ⟨t, htB, ht⟩ : ∃ t : I, Φ (k, t) ∈ e.symm '' B ∧ t ∈ {t : I | t ≠ 0 ∧ t ≠ 1} := by
        have hg : Continuous fun r : ℝ => Φ (k, projIcc 0 1 zero_le_one r) :=
          hΦ.continuous.comp (by fun_prop)
        have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), Φ (k, projIcc 0 1 zero_le_one r) ∈ e.symm '' B :=
          Eventually.filter_mono nhdsWithin_le_nhds <| hg.continuousAt.eventually <|
            hsrc.mem_nhds <| by
              show Φ (k, projIcc 0 1 zero_le_one (1 : ℝ)) ∈ _
              rw [projIcc_right]
              exact hgB
        obtain ⟨r, hrB, hr'⟩ :=
          (hev.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
        refine ⟨_, hrB, fun e' => ?_, fun e' => ?_⟩ <;>
          rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hr'), Subtype.ext_iff] at e'
        · exact hr'.1.ne' e'
        · exact hr'.2.ne e'
      obtain ⟨v, hvB, hv⟩ := htB
      refine fun hd => disjoint_left.1 hd ⟨v, ⟨hvB, ?_⟩, hv⟩ (mem_range_self _)
      refine v.2.lt_of_ne fun e0 => ?_
      exact (hbdB v hvB).2 e0.symm
        (hv ▸ (isOpen_product_off_ends hΦ hM).2 ⟨(k, t), ht, rfl⟩)
  refine mem_of_superset (hsrc.mem_nhds hgB) ?_
  rintro _ ⟨v, hv, rfl⟩
  rcases v.2.eq_or_lt with h | h
  · exact hzero ⟨v, ⟨hv, h.symm⟩, rfl⟩
  · exact hpos ⟨v, ⟨hv, h⟩, rfl⟩

end NormalSurfaces.TorusFamily
