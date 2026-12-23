import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarPeripheral
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# The complement of the cores of a planar model is injective on fundamental groups

In a planar model the complement of the cores and thin strips round them cover the surface and
meet in half strips. The turn of a half strip extends over its strip, and, up to sign, over the
complement of the cores as the direction seen from the puncture there, or from any puncture for
the end at infinity. So the complement of the cores maps injectively on fundamental groups.

## Main results

* `Canon.PlanarModel.injective_incl`: the inclusion of the complement of the cores;
* `Canon.PlanarModel.injective_hom`: the chart.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

open AxisPunctures

namespace PlanarModel

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g n : ℕ} {e : Fin g → ℝ × ℝ → S} (M : PlanarModel e n)

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- The direction from a puncture is, up to the sense of the model, the turn of the side at an
end. -/
private theorem exists_direction (hn : 0 < n) (k : Fin g × Bool) :
    ∃ χ : C(coreCompl e, Circle), ∀ (r t : ℝ) (y : coreCompl e), 0 < r → r < M.radius →
      (y : S) = e k.1 (t, coreSide k.2 * r) →
        χ y = Circle.exp (2 * Real.pi * t) ^ (M.sign k : ℤ) := by
  let c : Fin n := (M.endEquiv k).getD ⟨0, hn⟩
  have hz : ∀ y : coreCompl e, M.invFun y - ((c : ℕ) : ℂ) ≠ 0 := fun y =>
    sub_ne_zero.2 (M.mapsTo_invFun y.2 c)
  have hc : Continuous fun y : coreCompl e => M.invFun y :=
    M.contMDiffOn_invFun.continuousOn.comp_continuous continuous_subtype_val fun y => y.2
  have hmem : ∀ y : coreCompl e,
      (M.invFun y - ((c : ℕ) : ℂ)) / ‖M.invFun y - ((c : ℕ) : ℂ)‖ ∈
        Submonoid.unitSphere ℂ := fun y => by
    simp [Submonoid.unitSphere, hz y]
  refine ⟨⟨fun y => ⟨_, hmem y⟩, ?_⟩, fun r t y hr hrρ hy => ?_⟩
  · refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun y => ?_) _
    · fun_prop
    · fun_prop
    · simp [hz y]
  have hrn := M.radius_mul_le hrρ
  have hinv : M.invFun y = endPoint (M.endEquiv k) r ((M.sign k : ℤ) * t) := by
    rw [hy, ← M.toFun_endPoint k r t hr hrρ]
    exact M.leftInvOn (endPoint_mem_complement _ hr hrn _)
  have hpow : Circle.exp (2 * Real.pi * t) ^ (M.sign k : ℤ) =
      Circle.exp (2 * Real.pi * ((M.sign k : ℤ) * t)) := by
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
    congr 1
    ring
  rw [hpow]
  refine Circle.ext ?_
  change (M.invFun y - ((c : ℕ) : ℂ)) / ‖M.invFun y - ((c : ℕ) : ℂ)‖ = _
  rw [hinv, Circle.coe_exp]
  have key : ∀ (R : ℝ) (w : ℂ), 0 < R → ‖w‖ = 1 → (R : ℂ) * w / ‖(R : ℂ) * w‖ = w := by
    intro R w hR hw
    have : (R : ℂ) ≠ 0 := by simpa using hR.ne'
    rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le,
      mul_div_cancel_left₀ _ this]
  cases hl : M.endEquiv k with
  | some j =>
    simp only [c, hl, Option.getD_some, endPoint, add_sub_cancel_left]
    exact key _ _ hr (Complex.norm_exp_ofReal_mul_I _)
  | none =>
    simp only [c, hl, Option.getD_none, endPoint, Nat.cast_zero, sub_zero]
    exact key _ _ (inv_pos.2 hr) (Complex.norm_exp_ofReal_mul_I _)

include M in
/-- The complement of the cores of a planar model is injective on fundamental groups. -/
theorem injective_incl (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) (hn : 0 < n) (y : coreCompl e) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(coreCompl e, S)) y) := by
  classical
  choose b hb hbe using fun i => (he i).exists_isOpenEmbedding_circle
  -- the bands together
  let W : Fin g × (Circle × ℝ) → S := fun p => b p.1 p.2
  have hbr : ∀ i p, b i p ∈ range (e i) := fun i p => by
    refine ⟨(Complex.arg (p.1 : ℂ) / (2 * Real.pi), p.2), ?_⟩
    rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  have hW : IsOpenEmbedding W := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (hb i).continuous) ?_ fun V hV => ?_
    · rintro ⟨i, p⟩ ⟨j, q⟩ h
      obtain rfl : i = j := by_contra fun hij =>
        disjoint_left.1 (hd hij) (hbr i p) ((show b i p = b j q from h) ▸ hbr j q)
      exact Prod.ext rfl ((hb i).injective h)
    · have : W '' V = ⋃ i, b i '' (Prod.mk i ⁻¹' V) := by
        ext y
        simp [W]
      rw [this]
      exact isOpen_iUnion fun i => (hb i).isOpenMap _ (hV.preimage (by fun_prop))
  set ρ := M.radius
  revert y
  set A := coreCompl e
  intro y
  set B : Set S := W '' {p | |p.2.2| < ρ}
  have hA : IsOpen A := isOpen_coreCompl he
  have hB : IsOpen B := hW.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have hWe : ∀ i t u, W (i, (Circle.exp (2 * Real.pi * t), u)) = e i (t, u) := hbe
  have hAB : A ∪ B = univ := eq_univ_of_forall fun z => by
    by_cases hz : z ∈ A
    · exact Or.inl hz
    · simp only [A, coreCompl, mem_ofPred_eq, not_forall, not_not] at hz
      obtain ⟨i, t, rfl⟩ := hz
      exact Or.inr ⟨(i, (Circle.exp (2 * Real.pi * t), 0)),
        by simpa [ρ] using M.radius_pos, hWe i t 0⟩
  have hnice : ∀ z : S, ∀ O ∈ 𝓝 z,
      ∃ N : Set S, IsOpen N ∧ z ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := fun z O hO => by
    obtain ⟨V, hVO, hV, hzV, hs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡 2) z O hO
    exact ⟨V, hV, hzV, hVO, hs.simplyConnectedSpace⟩
  -- the coordinates on the overlap
  let h : Fin g × (Circle × ℝ) ≃ₜ range W := hW.toIsEmbedding.toHomeomorph
  have hBW : B ⊆ range W := image_subset_range _ _
  let q : C(↥(A ∩ B), Fin g × (Circle × ℝ)) :=
    ⟨fun z => h.symm ⟨z, hBW z.2.2⟩, by fun_prop⟩
  have hq : ∀ z : ↥(A ∩ B), W (q z) = z := fun z =>
    congrArg Subtype.val (h.apply_symm_apply ⟨z, hBW z.2.2⟩)
  have hlt : ∀ z, |(q z).2.2| < ρ := fun z => by
    obtain ⟨p, hp, hpz⟩ := z.2.2
    rwa [hW.injective ((hq z).trans hpz.symm)]
  have hne : ∀ z, (q z).2.2 ≠ 0 := fun z h0 => by
    refine z.2.1 (q z).1 (Complex.arg ((q z).2.1 : ℂ) / (2 * Real.pi)) ?_
    rw [← hq z, ← hWe, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg, ← h0]
  have hmem : ∀ i w u, u ≠ 0 → |u| < ρ → W (i, (w, u)) ∈ A ∩ B := fun i w u h0 h1 => by
    refine ⟨?_, ⟨_, h1, rfl⟩⟩
    obtain ⟨⟨t, u'⟩, ht⟩ := hbr i (w, u)
    obtain rfl : u' = u := by
      rw [← hbe] at ht
      exact congrArg Prod.snd ((hb i).injective ht)
    change b i (w, u') ∈ A
    exact ht ▸ apply_mem_coreCompl he hd i (q := (t, u')) h0
  -- a loop of the overlap stays on one side of one band
  have hkeep : ∀ {x : ↥(A ∩ B)} (γ : Path x x) (t : I),
      (q (γ t)).1 = (q x).1 ∧ 0 < (q x).2.2 * (q (γ t)).2.2 := fun {x} γ t => by
    refine ⟨?_, ?_⟩
    · simpa using isPreconnected_univ.constant
        (f := fun t => (q (γ t)).1) (by fun_prop : Continuous fun t => (q (γ t)).1).continuousOn
        (mem_univ t) (mem_univ (0 : I))
    · have hc : Continuous fun t => (q x).2.2 * (q (γ t)).2.2 := by fun_prop
      by_contra hle
      obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hc ⟨not_lt.1 hle, by
        simpa using mul_self_nonneg _⟩
      exact mul_ne_zero (hne x) (hne (γ s)) hs
  -- a loop of the overlap whose turn is null-homotopic is null-homotopic
  have hnull : ∀ (x : ↥(A ∩ B)) (γ : Path x x) (G : C(↥(A ∩ B), Circle)) (sg : C(Circle, Circle)),
      (∀ t, sg (G (γ t)) = (q (γ t)).2.1) →
      (Path.Homotopic.Quotient.mk γ).map G = .refl (G x) →
      Path.Homotopic.Quotient.mk γ = .refl x := by
    intro x γ G sg hσ hG
    obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hG
    set u₀ := (q x).2.2
    set i₀ := (q x).1
    have hi : ∀ t, (q (γ t)).1 = i₀ := fun t => (hkeep γ t).1
    have hside : ∀ t, 0 < u₀ * (q (γ t)).2.2 := fun t => (hkeep γ t).2
    have hmix : ∀ s t : I, (1 - (s : ℝ)) * (q (γ t)).2.2 + s * u₀ ≠ 0 ∧
        |(1 - (s : ℝ)) * (q (γ t)).2.2 + s * u₀| < ρ := fun s t => by
      refine ⟨fun h0 => ?_, ?_⟩
      · have h1 := congrArg (u₀ * ·) h0
        simp only [mul_zero] at h1
        rcases s.2.1.eq_or_lt with hs | hs
        · rw [← hs] at h0
          exact hne (γ t) (by simpa using h0)
        · nlinarith [mul_nonneg (sub_nonneg.2 s.2.2) (hside t).le,
            mul_pos hs (mul_self_pos.2 (hne x))]
      · have := convex_Ioo (-ρ) ρ (abs_lt.1 (hlt (γ t))) (abs_lt.1 (hlt x))
          (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ))
        exact abs_lt.2 this
    refine Path.Homotopic.Quotient.eq.2 ⟨
      { toFun := fun p => ⟨W (i₀, (sg (H p), (1 - (p.1 : ℝ)) * (q (γ p.2)).2.2 + p.1 * u₀)),
          hmem _ _ _ (hmix p.1 p.2).1 (hmix p.1 p.2).2⟩
        continuous_toFun := (hW.continuous.comp (by fun_prop)).subtype_mk _
        map_zero_left := fun t => Subtype.ext ?_
        map_one_left := fun t => Subtype.ext ?_
        prop' := fun s t ht => Subtype.ext ?_ }⟩
    · change W _ = (γ t : S)
      rw [← hq (γ t)]
      refine congrArg W (Prod.ext (hi t).symm (Prod.ext ?_ (by simp)))
      rw [show H (0, t) = G (γ t) from H.apply_zero t]
      exact hσ t
    · change W _ = (x : S)
      rw [← hq x]
      refine congrArg W (Prod.ext rfl (Prod.ext ?_ (by simp [u₀])))
      rw [show H (1, t) = G x from H.apply_one t]
      simpa using hσ 0
    · change W _ = (γ t : S)
      rw [← hq (γ t)]
      refine congrArg W (Prod.ext (hi t).symm (Prod.ext ?_ ?_))
      · rw [← hσ t]
        exact congrArg sg (H.prop' s t ht)
      · rcases ht with rfl | rfl <;> simp [u₀] <;> ring
  have hpw : ∀ (η : ℤˣ) (w : Circle), (w ^ (η : ℤ)) ^ (η : ℤ) = w := fun η w => by
    rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  refine fundamentalGroup_map_injective_of_union hA hB hAB hnice (fun x => ?_) (fun x => ?_) y
  · rw [fundamentalGroup_map_injective_iff]
    intro p hp
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    set k : Fin g × Bool := ((q x).1, decide (0 < (q x).2.2))
    obtain ⟨χ, hχ⟩ := M.exists_direction hn k
    let sg : C(Circle, Circle) := ⟨fun w => w ^ (M.sign k : ℤ), continuous_zpow _⟩
    refine hnull x γ (χ.comp ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩) sg
      (fun t => ?_) (by rw [Path.Homotopic.Quotient.map_comp, hp]; rfl)
    obtain ⟨hi, hs⟩ : (q (γ t)).1 = k.1 ∧ 0 < (q x).2.2 * (q (γ t)).2.2 := hkeep γ t
    have hu : (q (γ t)).2.2 = coreSide k.2 * |(q (γ t)).2.2| := by
      rcases mul_pos_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [k, coreSide, h1, abs_of_pos h2]
      · simp [k, coreSide, h1.not_gt, abs_of_neg h2]
    set w := (q (γ t)).2.1
    change (χ ⟨(γ t : S), (γ t).2.1⟩) ^ (M.sign k : ℤ) = w
    rw [hχ |(q (γ t)).2.2| (Complex.arg (w : ℂ) / (2 * Real.pi)) _ (abs_pos.2 (hne _)) (hlt _)
      ?_, hpw, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
    rw [← hu, ← hi, ← hWe, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
    exact (hq (γ t)).symm
  · rw [fundamentalGroup_map_injective_iff]
    intro p hp
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    let turn : C(B, Circle) := ⟨fun z => (h.symm ⟨z, hBW z.2⟩).2.1, by fun_prop⟩
    exact hnull x γ (turn.comp ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩) (.id _)
      (fun t => rfl) (by rw [Path.Homotopic.Quotient.map_comp, hp]; rfl)

/-- The chart of a planar model is injective on fundamental groups. -/
theorem injective_hom (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) (hn : 0 < n) : Injective M.hom := by
  intro c d hcd
  refine (fundamentalGroup_map_bijective_of_homeomorph M.homeomorph (base n)).1
    (M.injective_incl he hd hn _ ?_)
  rw [← fundamentalGroup_map_comp_apply, ← fundamentalGroup_map_comp_apply]
  exact hcd

end PlanarModel

end Canon

end
