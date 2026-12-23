/-
The word of a curve on an unrolled level, under commutativity off two curves.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.Returns
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.GridCover
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Covering.AddCircle

/-!
# The commutator lies in the normal closure of the word

On a level off a curve, unrolled with the data of the cut torus, the cocycle of level lines and
slits descends from the cut plane. Modulo the word of a lifted circle it is a coboundary on that
circle, and it is trivial on the level lines, so its holonomy kills both curves. If killing them
leaves commutative groups, then the quotient of the free group by the word is commutative.

## Main results

* `Manifold3.SeifertIsotopy.killsCurve_holonomy`
* `Manifold3.SeifertIsotopy.UnrolledPosition.commutator_mem_normalClosure`
-/

open Set Function Filter Topology
open scoped unitInterval commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {L F c c₂ : Set M} {Ψ : ℝ × ℝ → M}

/-- A set on which the cocycle has a potential is killed by the holonomy. -/
theorem killsCurve_holonomy {G : Type*} [Group G] {φ : F → F → G} (hφ : IsLocalCocycle φ)
    (κ : F → G) (hκ : ∀ y : F, (y : M) ∈ c →
      ∀ᶠ y' : F in 𝓝 y, (y' : M) ∈ c → κ y' = κ y * φ y y') (x : F) :
    KillsCurve (hφ.holonomy x) c := by
  intro y w q hq
  have hfix : ∀ e, hφ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk q) e = e := by
    rintro ⟨⟨y', g⟩, hy⟩
    obtain rfl : y' = y := hy
    have := hφ.monodromy_mk q (fun t => g * (κ y')⁻¹ * κ (q t)) fun t => by
      filter_upwards [(q.continuous.tendsto t).eventually (hκ _ (hq t))] with s hs
      rw [hs (hq s)]
      simp only [mul_assoc]
    simp only [Path.source, Path.target, inv_mul_cancel_right] at this
    exact Subtype.ext this
  show (hφ.isCoveringMap.monodromy
    (Path.Homotopic.Quotient.mk ((w.trans q).trans w.symm)) ⟨⟨x, 1⟩, rfl⟩).1.value⁻¹ = 1
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    hφ.isCoveringMap.monodromy_trans_apply, hφ.isCoveringMap.monodromy_trans_apply, hfix,
    ← hφ.isCoveringMap.monodromy_trans_apply, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, hφ.isCoveringMap.monodromy_refl, id, inv_one]

theorem eq_zero_of_norm_gridShift_lt {u : ℤ × ℤ} (h : ‖gridShift u‖ < 1) : u = 0 := by
  have a := (Complex.abs_re_le_norm _).trans_lt h
  have b := (Complex.abs_im_le_norm _).trans_lt h
  simp only [gridShift_re, gridShift_im, abs_mul, Nat.abs_ofNat] at a b
  have a' : (|u.1| : ℝ) < 1 := by linarith [abs_nonneg (u.1 : ℝ)]
  exact Prod.ext (Int.abs_lt_one_iff.1 (by exact_mod_cast a'))
    (Int.abs_lt_one_iff.1 (by exact_mod_cast b))

variable (hP : UnrolledPosition L F c₂ cutData Ψ) (hFL : F ⊆ L)
include hP hFL

/-- An unrolled level off the curve is Hausdorff. -/
theorem UnrolledPosition.t2Space : T2Space F := by
  set sec := surjInv hP.surjective_cover with hsecdef
  have hsec : ∀ x, hP.cover (sec x) = x := surjInv_eq hP.surjective_cover
  set P : CutPlane → AddCircle (2 : ℝ) × AddCircle (1 : ℝ) :=
    fun z => ((z.1.re : AddCircle (2 : ℝ)), (z.1.im : AddCircle (1 : ℝ))) with hPdef
  have hiff : ∀ z w, P z = P w ↔ hP.cover z = hP.cover w := fun z w => by
    simp only [hPdef, hP.cover_eq_iff, Prod.mk.injEq, QuotientAddGroup.eq,
      AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
    constructor
    · rintro ⟨⟨i, hi⟩, j, hj⟩
      exact ⟨(i, j), Complex.ext (by simp; linarith) (by simp; linarith)⟩
    · rintro ⟨⟨i, j⟩, e⟩
      exact ⟨⟨i, by rw [e]; simp; ring⟩, j, by rw [e]; simp⟩
  have hc : Continuous fun x => P (sec x) := by
    rw [((hP.isCoveringMap_cover hFL).isQuotientMap hP.surjective_cover).continuous_iff]
    have e : (fun x => P (sec x)) ∘ hP.cover = P := funext fun z => (hiff _ _).2 (hsec _)
    rw [e, hPdef]
    fun_prop
  exact .of_injective_continuous (fun x y e => by
    rw [← hsec x, ← hsec y]
    exact (hiff _ _).1 e) hc

/-- The cocycle of the cut plane, followed by a homomorphism, descends to the level. -/
theorem UnrolledPosition.exists_jump {G : Type*} [Group G] (proj : FreeGroup Bool →* G) :
    ∃ φ : F → F → G, IsLocalCocycle φ ∧ ∀ z w : CutPlane, dist z w < 1 / 4 →
      φ (hP.cover z) (hP.cover w) = proj (freeJump z.1 w.1) := by
  classical
  set sec := surjInv hP.surjective_cover with hsecdef
  have hsec : ∀ x, hP.cover (sec x) = x := surjInv_eq hP.surjective_cover
  set φ : F → F → G := fun p q =>
    if e : ∃ w, hP.cover w = q ∧ dist (sec p) w < 1 / 4 then proj (freeJump (sec p).1 e.choose.1) else 1
    with hφdef
  have heq : ∀ z w : CutPlane, dist z w < 1 / 4 →
      φ (hP.cover z) (hP.cover w) = proj (freeJump z.1 w.1) := fun z w hzw => by
    obtain ⟨u, hu⟩ := hP.cover_eq_iff.1 (hsec (hP.cover z)).symm
    set w' : CutPlane := ⟨w.1 + gridShift u, fun h => w.2 (isCentre_add_gridShift.1 h)⟩
    have hw' : hP.cover w' = hP.cover w := (hP.cover_eq_iff.2 ⟨u, rfl⟩).symm
    have hd : dist (sec (hP.cover z)) w' < 1 / 4 := by
      rw [Subtype.dist_eq, hu, show (w' : ℂ) = w.1 + gridShift u from rfl, dist_add_right]
      exact hzw
    have e : ∃ v, hP.cover v = hP.cover w ∧ dist (sec (hP.cover z)) v < 1 / 4 := ⟨w', hw', hd⟩
    obtain ⟨h1, h2⟩ := e.choose_spec
    have huniq : e.choose = w' := by
      obtain ⟨b, hb⟩ := hP.cover_eq_iff.1 (hw'.trans h1.symm)
      have h3 := dist_triangle_left e.choose w' (sec (hP.cover z))
      rw [Subtype.dist_eq e.choose w', hb, dist_eq_norm, add_sub_cancel_left] at h3
      have hb0 := eq_zero_of_norm_gridShift_lt (u := b) (by linarith)
      exact Subtype.ext (by rw [hb, hb0, gridShift_zero, add_zero])
    simp only [hφdef, dif_pos e, huniq, hu, w', freeJump_add_gridShift]
  refine ⟨φ, ⟨fun x => ?_, fun x => ?_⟩, heq⟩
  · rw [← hsec x, heq _ _ (by rw [dist_self]; norm_num), freeJump_self, map_one]
  obtain ⟨z, rfl⟩ := hP.surjective_cover x
  have hmap := (hP.isCoveringMap_cover hFL).isLocalHomeomorph.map_nhds_eq
  rw [← hmap z, eventually_map]
  filter_upwards [isLocalCocycle_freeJump.trans z,
    Metric.ball_mem_nhds z (show (0 : ℝ) < 1 / 8 by norm_num)] with y hy hyz
  rw [Metric.mem_ball, dist_comm] at hyz
  rw [← hmap y, eventually_map]
  filter_upwards [hy, Metric.ball_mem_nhds y (show (0 : ℝ) < 1 / 8 by norm_num)] with w hw hwy
  rw [Metric.mem_ball, dist_comm] at hwy
  rw [heq z w (by linarith [dist_triangle z y w]), heq z y (by linarith), heq y w (by linarith),
    ← map_mul, hw]

/-- **The word of a curve.** If killing a circle and the level lines leaves commutative groups,
the commutator of the generators is in the normal closure of the word of the circle. -/
theorem UnrolledPosition.commutator_mem_normalClosure {ℓ : ℝ → ℂ} {s : ℤ → ℝ} {row : ℤ → ℤ}
    {N : ℕ} {v : ℤ × ℤ} (h : CutLine ℓ s row N v)
    (hline : ∀ z : ℂ, ¬ IsCentre z → (IsLinePoint ℓ z ↔ Ψ (z.re, z.im) ∈ c))
    (hcomm : IsCommutativeOff F c c₂) :
    ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈
      Subgroup.normalClosure ({h.word} : Set (FreeGroup Bool)) := by
  classical
  set proj := QuotientGroup.mk' (Subgroup.normalClosure ({h.word} : Set (FreeGroup Bool))) with hpdef
  have hproj : proj h.word = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  obtain ⟨φ, hφ, heq⟩ := hP.exists_jump hFL proj
  have hT : T2Space F := hP.t2Space hFL
  have hmap := (hP.isCoveringMap_cover hFL).isLocalHomeomorph.map_nhds_eq
  -- the circle
  obtain ⟨K, hK, hK1⟩ := h.exists_follow_word
  set lift : ℝ → CutPlane := fun u => ⟨ℓ u, h.off u⟩
  have hlift : Continuous lift := h.continuous.subtype_mk _
  have hper : Periodic (fun u => hP.cover (lift u)) 1 := fun u =>
    (hP.cover_eq_iff.2 ⟨v, h.apply_add_one u⟩).symm
  have hperK : Periodic (fun u => proj (K u)) 1 := fun u => by
    simp only [hK1, map_mul, hproj, one_mul]
  set g : AddCircle (1 : ℝ) → F := hper.lift with hgdef
  have hgc : Continuous g :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 (hP.continuous_cover.comp hlift)
  have hgi : Injective g := by
    intro a b
    induction a using QuotientAddGroup.induction_on with | _ a =>
    induction b using QuotientAddGroup.induction_on with | _ b =>
    intro e
    obtain ⟨w, hw⟩ := hP.cover_eq_iff.1 e
    obtain ⟨n, rfl⟩ := h.eq_add_shift b a w hw
    simp
  set κ : F → FreeGroup Bool ⧸ Subgroup.normalClosure ({h.word} : Set (FreeGroup Bool)) :=
    extend g hperK.lift 1
  have hκeq : ∀ u, κ (hP.cover (lift u)) = proj (K u) := fun u =>
    hgi.extend_apply hperK.lift 1 (u : AddCircle (1 : ℝ))
  have hmem : ∀ y : F, (y : M) ∈ c → ∃ u, hP.cover (lift u) = y := fun y hy => by
    obtain ⟨z, rfl⟩ := hP.surjective_cover y
    obtain ⟨u, w, hw⟩ := (hline z.1 z.2).2 hy
    exact ⟨u, hP.cover_eq_iff.2 ⟨w, hw⟩⟩
  have hc : ∀ y : F, (y : M) ∈ c → ∀ᶠ y' : F in 𝓝 y, (y' : M) ∈ c → κ y' = κ y * φ y y' := by
    intro y hy
    obtain ⟨u, rfl⟩ := hmem y hy
    have hA := (hK u).and ((hlift.tendsto u).eventually
      (Metric.ball_mem_nhds (lift u) (show (0 : ℝ) < 1 / 4 by norm_num)))
    have hA' := (QuotientAddGroup.isOpenMap_coe
      (N := AddSubgroup.zmultiples (1 : ℝ))).image_mem_nhds hA
    rw [(hgc.isClosedEmbedding hgi).isInducing.nhds_eq_comap] at hA'
    obtain ⟨O, hO, hOA⟩ := mem_comap.1 hA'
    filter_upwards [hO] with y' hy' hc'
    obtain ⟨u', rfl⟩ := hmem y' hc'
    obtain ⟨t, ⟨ht, htd⟩, e⟩ := hOA (show (u' : AddCircle (1 : ℝ)) ∈ g ⁻¹' O from hy')
    have e' : hP.cover (lift u') = hP.cover (lift t) := congrArg g e.symm
    rw [e', hκeq, hκeq, heq _ _ (by rwa [dist_comm]), ht, map_mul]
  -- the level lines
  have hc₂ : ∀ y : F, (y : M) ∈ c₂ → ∀ᶠ y' : F in 𝓝 y, (y' : M) ∈ c₂ →
      (1 : FreeGroup Bool ⧸ Subgroup.normalClosure ({h.word} : Set (FreeGroup Bool))) =
        1 * φ y y' := by
    intro y hy
    obtain ⟨z, rfl⟩ := hP.surjective_cover y
    have hlev : ∀ w : CutPlane, (hP.cover w : M) ∈ c₂ → ∃ n : ℤ, w.1.im = n := fun w hw =>
      (hP.preimage_level _ fun h => w.2 (mem_holes_cutData_iff.1 h)).1 hw
    obtain ⟨k, hk⟩ := hlev z hy
    rw [← hmap z, eventually_map]
    filter_upwards [(continuous_subtype_val.tendsto z).eventually
      (eventually_slitJump_eq_zero hk), Metric.ball_mem_nhds z (show (0 : ℝ) < 1 / 4 by norm_num)]
      with w ⟨hw0, hwk⟩ hwd hw
    obtain ⟨n, hn⟩ := hlev w hw
    have hnk : n = k := by
      rw [← hwk, hn]
      exact (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm
    rw [heq z w (by rwa [dist_comm]), freeJump, hw0, hk, hn, hnk, sub_self, zpow_zero, zpow_zero,
      mul_one, map_one, mul_one]
  -- two loops
  set x₀ : F := hP.cover ⟨⟨0, 1 / 4⟩, fun hz => by simpa using hz.1⟩
  set ρ := hφ.holonomy x₀
  have hloop : ∀ b : Bool, ∃ γ, ρ γ =
      (proj (FreeGroup.of true ^ (if b then 1 else 0 : ℤ) * FreeGroup.of false))⁻¹ := by
    intro b
    set a : ℝ := if b then 1 else 0 with hadef
    set e : ℤ := if b then 1 else 0 with hedef
    set z : I → ℂ := fun t => ⟨a * (16 / 3 * ((t : ℝ) * (1 - t))), 1 / 4 + t⟩ with hzdef
    have hzc : Continuous z :=
      Complex.equivRealProdCLM.symm.continuous.comp (f := fun t : I =>
        (a * (16 / 3 * ((t : ℝ) * (1 - t))), 1 / 4 + (t : ℝ))) (by fun_prop)
    have hmid : ∀ t : I, (t : ℝ) = 1 / 4 → (z t).re = a ∧ (z t).im = 1 / 2 := fun t ht => by
      simp only [hzdef, ht]
      constructor <;> norm_num
    have hhalf : ∀ (t : I) (k : ℤ), (z t).im + 1 / 2 = k → (t : ℝ) = 1 / 4 := fun t k hk => by
      simp only [hzdef] at hk
      have h1 : ((0 : ℤ) : ℝ) < k := by push_cast; linarith [t.2.1]
      have h2 : (k : ℝ) < (2 : ℤ) := by push_cast; linarith [t.2.2]
      rw [Int.cast_lt] at h1 h2
      rw [show k = 1 by omega] at hk
      push_cast at hk
      linarith
    have hoff : ∀ t, ¬ IsCentre (z t) := by
      rintro t ⟨hcos, k, hk⟩
      rw [(hmid t (hhalf t (k + 1) (by rw [hk]; push_cast; ring))).1, hadef] at hcos
      cases b <;> simp at hcos
    set θ : I → CutPlane := fun t => ⟨z t, hoff t⟩ with hθdef
    have hθ : Continuous θ := hzc.subtype_mk _
    have h0 : hP.cover (θ 0) = x₀ := hP.cover_eq_iff.2 ⟨0, by
      refine Complex.ext ?_ ?_ <;> simp [hθdef, hzdef]⟩
    have h1 : hP.cover (θ 1) = x₀ := (hP.cover_eq_iff.2 ⟨(0, 1), by
      refine Complex.ext ?_ ?_ <;> simp [hθdef, hzdef]⟩).symm
    let γ : Path x₀ x₀ := ⟨⟨fun t => hP.cover (θ t), hP.continuous_cover.comp hθ⟩, h0, h1⟩
    set H : I → FreeGroup Bool ⧸ Subgroup.normalClosure ({h.word} : Set (FreeGroup Bool)) :=
      fun t => proj (FreeGroup.of true ^ (e * ⌊(z t).im + 1 / 2⌋) *
        FreeGroup.of false ^ ⌊(z t).im⌋) with hHdef
    refine ⟨Path.Homotopic.Quotient.mk γ, ?_⟩
    rw [hφ.holonomy_eq γ H fun t => ?_]
    · have e0 : ⌊(1 / 4 : ℝ) + 1 / 2⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
      have e1 : ⌊(1 / 4 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
      have e2 : ⌊(1 / 4 : ℝ) + 1 + 1 / 2⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
      have e3 : ⌊(1 / 4 : ℝ) + 1⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
      simp only [hHdef, hzdef, Set.Icc.coe_zero, Set.Icc.coe_one, add_zero, e0, e1, e2, e3]
      simp
    show ∀ᶠ u in 𝓝 t, H u = H t * φ (hP.cover (θ t)) (hP.cover (θ u))
    have hnear := (hθ.tendsto t).eventually
      (Metric.ball_mem_nhds (θ t) (show (0 : ℝ) < 1 / 4 by norm_num))
    have him : Continuous fun u => (z u).im := Complex.continuous_im.comp hzc
    by_cases ht : (t : ℝ) = 1 / 4
    · obtain ⟨hre, hti⟩ := hmid t ht
      have ht0 : ⌊(z t).im⌋ = 0 := by rw [hti, Int.floor_eq_iff]; norm_num
      filter_upwards [hnear, (him.tendsto t).eventually (eventually_floor_eq
        (x := (z t).im) (by rw [ht0, hti]; norm_num))] with u hu hu'
      rw [heq _ _ (by rwa [dist_comm]), hHdef, ← map_mul]
      simp only [hθdef, freeJump, slitJump, hu', ht0, hre, hadef, hedef, sub_self, zpow_zero,
        mul_one, one_mul, ← zpow_add]
      congr 2
      cases b <;> simp
    · filter_upwards [hnear, ((him.add continuous_const).tendsto t).eventually
        (eventually_floor_eq (x := (z t).im + 1 / 2) fun e => ht (hhalf t _ e.symm))] with u hu hu'
      replace hu' : ⌊(z u).im + 1 / 2⌋ = ⌊(z t).im + 1 / 2⌋ := hu'
      rw [heq _ _ (by rwa [dist_comm]), hHdef, ← map_mul]
      simp only [hθdef, freeJump, slitJump, hu', sub_self, ite_self, zpow_zero, mul_one,
        mul_assoc, ← zpow_add]
      congr 3
      ring
  -- commutation
  obtain ⟨γ₁, hγ₁⟩ := hloop false
  obtain ⟨γ₂, hγ₂⟩ := hloop true
  have hc' : Commute (ρ γ₁) (ρ γ₂) := hcomm x₀ _ ρ (killsCurve_holonomy hφ κ hc x₀)
    (killsCurve_holonomy hφ (fun _ => 1) hc₂ x₀) γ₁ γ₂
  rw [hγ₁, hγ₂] at hc'
  simp only [Bool.false_eq_true, if_false, if_true, zpow_zero, one_mul, zpow_one, map_mul] at hc'
  have hbx : Commute (proj (FreeGroup.of false)) (proj (FreeGroup.of true)) := by
    simpa using hc'.inv_inv.mul_right (Commute.refl (proj (FreeGroup.of false))).inv_right
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm]
  exact hbx

end Manifold3.SeifertIsotopy

end
