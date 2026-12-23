/-
The orbifold group of a small fibration read off the complement of an exceptional fibre.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.CableLevel
import Canon.Lemmas.FundamentalGroup.FreeLoopPower
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.Manifold3.SeifertIsotopy.CommutatorPairing

/-!
# The cores in the orbifold group

For the exterior presentation at an exceptional fibre of a small fibration the group of the
manifold maps onto the orbifold group, the fibre to one.  A core of multiplicity at least two goes
to a conjugate of a non-trivial power of its cone, and, when the triangle is hyperbolic, the
image of a core under a homeomorphism goes to an element of finite order: its power is central.

## Main results

* `Manifold3.SeifertFibration.exists_orbifoldMap`
* `Manifold3.SeifertFibration.exists_cone_zpow_of_representsLoop`
* `Manifold3.SeifertFibration.isOfFinOrder_map_image_coreLoop`
-/

open Set Function Topology FundamentalGroup NormalSurfaces.SeifertClass
open Manifold3.SeifertIsotopy (triangleCone)
open scoped Manifold commutatorElement

noncomputable section

universe u

namespace Manifold3.SeifertIsotopy

/-- A hyperbolic triangle group has no centre. -/
theorem eq_one_of_mem_center_triangle {α : Fin 3 → ℕ} (hα : ∀ i, 2 ≤ α i)
    (hsum : α 1 * α 2 + α 0 * α 2 + α 0 * α 1 < α 0 * α 1 * α 2) {z : OrbifoldGroup true 0 α}
    (hz : z ∈ Subgroup.center (OrbifoldGroup true 0 α)) : z = 1 := by
  have hc := Subgroup.mem_center_iff.1 hz
  obtain ⟨i, k, rfl⟩ := exists_cone_powers_of_isConj hα hsum (h := z)
    (by rw [← hc, mul_inv_cancel_right])
  have hone : ∀ j m, (α j : ℤ) ∣ m → triangleCone α j ^ m = 1 := fun j m ⟨d, hd⟩ => by
    rw [hd, zpow_mul, zpow_natCast, cone_pow, one_zpow]
  have h0 : (α 0 : ℤ) ∣ i := by
    by_contra hni
    refine not_isOfFinOrder_commutator_cone hα hsum (j := 1) (by decide) hni
      (n := 1) (fun h => absurd (Int.le_of_dvd one_pos h) (by have := hα 1; omega)) ?_
    rw [zpow_one, show ⁅triangleCone α 0 ^ i, triangleCone α 1⁆ = 1 from
      commutatorElement_eq_one_iff_mul_comm.2 (mul_right_cancel (b := triangleCone α 1 ^ k) (by
        rw [mul_assoc, mul_assoc, (Commute.self_zpow (triangleCone α 1) k).eq]
        simpa [mul_assoc] using (hc (triangleCone α 1)).symm))]
    exact IsOfFinOrder.one
  rw [hone 0 i h0, one_mul] at hc ⊢
  by_contra hne
  have hnk : ¬(α 1 : ℤ) ∣ k := fun h => hne (hone 1 k h)
  refine not_isOfFinOrder_commutator_cone hα hsum (i := 0) (j := 1) (m := 1) (by decide)
    (fun h => absurd (Int.le_of_dvd one_pos h) (by have := hα 0; omega)) hnk ?_
  rw [zpow_one, commutatorElement_eq_one_iff_mul_comm.2 (hc _)]
  exact IsOfFinOrder.one

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertFibration

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol} {K : Set M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] in
/-- The loops of a boundary torus run along the core. -/
theorem representsLoop_torusClass_core (T : S.FibredTube) {A : Set M}
    (hA : ∀ z, T.boundaryPoint z ∈ A) (a b : ℤ) :
    RepresentsLoop (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) _
      (FundamentalGroup.map (boundaryMap T hA) (1, 1) (torusClass (1, 1) a b)))
      ((coreLoop T).comp ⟨fun z => z ^ b, continuous_zpow b⟩) := by
  let inc : C(A, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hn : ∀ (t : unitInterval) (u : Circle), ‖((1 - (t : ℝ) : ℝ) : ℂ) * (u : ℂ)‖ ≤ 1 :=
    fun t u => by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      linarith [t.2.1]
  have hjM : (inc.comp (boundaryMap T hA)).Homotopic ((coreLoop T).comp ContinuousMap.snd) := by
    refine ⟨{
      toFun := fun a => T.toFun (⟨((1 - (a.1 : ℝ) : ℝ) : ℂ) * (a.2.1 : ℂ),
        mem_closedBall_zero_iff.2 (hn a.1 a.2.1)⟩, a.2.2)
      continuous_toFun := T.isClosedEmbedding.continuous.comp
        ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop))
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }⟩
    · show T.toFun _ = T.boundaryPoint x
      exact congrArg T.toFun (Prod.ext (Subtype.ext (by simp)) rfl)
    · show T.toFun _ = T.toFun _
      exact congrArg T.toFun (Prod.ext (Subtype.ext (by simp)) rfl)
  let c : C(Circle, Circle × Circle) := ⟨fun z => (z ^ a, z ^ b), Torus.continuous_slopeMap a b⟩
  have h1 : RepresentsLoop (torusClass (1, 1) a b) c := by
    refine (Torus.representsLoop_iff_torusEquiv c _).2
      ((torusEquiv_torusClass (1, 1) a b).trans ?_)
    rw [Torus.loopClass_slopeMap]
    rfl
  exact ((h1.map (boundaryMap T hA)).map inc).of_homotopic
    (hjM.comp (ContinuousMap.Homotopic.refl c))

/-- The triangle of the exterior presentation. -/
abbrev ExteriorPresentation.indices (P : ExteriorPresentation o S I K) : Fin 3 → ℕ :=
  ![P.tube.α, P.q, P.r]

/-- The base point of the exterior presentation in the manifold. -/
abbrev ExteriorPresentation.basePoint (P : ExteriorPresentation o S I K) : M :=
  (boundaryMap P.tube P.boundary_mem (1, 1)).1

/-- The inclusion of the complement on groups. -/
abbrev ExteriorPresentation.inclHom (P : ExteriorPresentation o S I K) :
    FundamentalGroup ↥Kᶜ (boundaryMap P.tube P.boundary_mem (1, 1)) →*
      FundamentalGroup M P.basePoint :=
  FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Kᶜ, M)) _

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- **The map to the orbifold group.** -/
theorem exists_orbifoldMap (P : ExteriorPresentation o S I K) :
    ∃ χ : FundamentalGroup M P.basePoint →* OrbifoldGroup true 0 P.indices,
      Surjective P.inclHom ∧ Surjective χ ∧ χ (P.inclHom P.x) = triangleCone P.indices 1 ∧
        χ (P.inclHom P.y) = triangleCone P.indices 2 ∧ χ (P.inclHom P.h) = 1 := by
  have := P.pathConnectedSpace
  set α := P.indices
  set C := triangleCone α
  have hinv : C 1 * C 2 = (C 0)⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← mul_assoc]; exact SeifertIsotopy.cone_mul_cone_mul_cone)
  obtain ⟨ξ, hξx, hξy, hξh⟩ := P.isTwoConeGroup.exists_hom (C 1) (C 2) 1
    (Commute.one_right _) (Commute.one_right _)
    (by rw [one_zpow, mul_one]; exact SeifertIsotopy.cone_pow 1)
    (by rw [one_zpow, mul_one]; exact SeifertIsotopy.cone_pow 2)
  obtain ⟨hsur, hext⟩ := surjective_and_exists_monoidHom_of_tubes (r := 0)
    (V := fun _ => P.tube) (fun i j hij => absurd (Fin.ext (by omega)) hij)
    (U := Kᶜ) (congrArg compl ((iUnion_const _).trans P.core_eq)).symm
    (x₀ := boundaryMap P.tube P.boundary_mem (1, 1)) (fun _ => P.boundary_mem)
    (fun _ => Path.refl _)
  obtain ⟨χ, hχ⟩ := hext ξ fun _ => by
    rw [fundamentalGroupMulEquivOfPath_refl, P.map_meridian, map_zpow, peripheralMeridian]
    simp only [map_mul, map_pow, map_inv, map_zpow, hξx, hξy, hξh, one_zpow, mul_one, hinv,
      inv_inv]
    rw [show C 0 ^ P.tube.α = 1 from SeifertIsotopy.cone_pow (α := α) 0, one_zpow]
  refine ⟨χ, hsur, ?_, (hχ _).trans hξx, (hχ _).trans hξy, (hχ _).trans hξh⟩
  rw [← MonoidHom.range_eq_top, ← top_le_iff, ← SeifertIsotopy.triangle_closure_eq_top,
    Subgroup.closure_le]
  have hC1 : C 1 ∈ χ.range := ⟨_, (hχ P.x).trans hξx⟩
  have hC2 : C 2 ∈ χ.range := ⟨_, (hχ P.y).trans hξy⟩
  rintro _ (rfl | rfl)
  · show C 0 ∈ χ.range
    rw [← inv_inv (C 0), ← hinv]
    exact inv_mem (mul_mem hC1 hC2)
  · exact hC1

variable (hI : I.IsNormalised)
include hI

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The multiplicities of the triangle are at least two. -/
theorem ExteriorPresentation.two_le_indices (P : ExteriorPresentation o S I K) (i : Fin 3) :
    2 ≤ P.indices i := by
  obtain ⟨hq, hr, hα⟩ := P.two_le hI
  fin_cases i <;> assumption

omit [CompactSpace M] [ConnectedSpace M] in
/-- **A core goes to a non-trivial power of its cone**, up to conjugation. -/
theorem exists_cone_zpow_of_representsLoop (P : ExteriorPresentation o S I K)
    {χ : FundamentalGroup M P.basePoint →* OrbifoldGroup true 0 P.indices}
    (hx : χ (P.inclHom P.x) = triangleCone P.indices 1)
    (hy : χ (P.inclHom P.y) = triangleCone P.indices 2) (hh : χ (P.inclHom P.h) = 1)
    (T : S.FibredTube) (hT : 2 ≤ T.α) {w : FundamentalGroup M P.basePoint}
    (hw : RepresentsLoop w (coreLoop T)) :
    ∃ (i : Fin 3) (m : ℤ) (u : OrbifoldGroup true 0 P.indices),
      ¬(P.indices i : ℤ) ∣ m ∧ χ w = u * triangleCone P.indices i ^ m * u⁻¹ ∧
        (if i = 0 then T.core = K
          else T.core = (P.sideTube (decide (i = 2))).core) := by
  set C := triangleCone P.indices
  -- a torus that keeps a cone
  suffices key : ∀ (V : S.FibredTube) (hV : ∀ z, V.boundaryPoint z ∈ Kᶜ)
      (t : Path (boundaryMap V hV (1, 1)) (boundaryMap P.tube P.boundary_mem (1, 1))) (i : Fin 3)
      (d : OrbifoldGroup true 0 P.indices), T.core = V.core →
      ((χ.comp P.inclHom).comp ((fundamentalGroupMulEquivOfPath t).toMonoidHom.comp
        (FundamentalGroup.map (boundaryMap V hV) (1, 1)))).range =
          (Subgroup.zpowers (C i)).map (MulAut.conj d).toMonoidHom →
      ∃ (m : ℤ) (u : OrbifoldGroup true 0 P.indices),
        ¬(P.indices i : ℤ) ∣ m ∧ χ w = u * C i ^ m * u⁻¹ by
    have h0 : C 1 * C 2 = (C 0)⁻¹ := eq_inv_of_mul_eq_one_right (by
      rw [← mul_assoc]; exact SeifertIsotopy.cone_mul_cone_mul_cone)
    have hmap : ∀ s : Set (FundamentalGroup ↥Kᶜ (boundaryMap P.tube P.boundary_mem (1, 1))),
        (Subgroup.closure s).map (χ.comp P.inclHom) = Subgroup.closure (χ.comp P.inclHom '' s) :=
      fun s => MonoidHom.map_closure _ s
    have hone : ∀ c : OrbifoldGroup true 0 P.indices,
        Subgroup.closure {c, 1} = Subgroup.zpowers c := fun c => by
      rw [Subgroup.zpowers_eq_closure, pair_comm, Subgroup.closure_insert_one]
    rcases P.exceptional T hT with hK | ⟨j, hj⟩
    · obtain ⟨m, u, hm, hu⟩ := key P.tube P.boundary_mem (Path.refl _) 0 1
        (hK.trans P.core_eq.symm) (by
        rw [show (fundamentalGroupMulEquivOfPath (Path.refl _)).toMonoidHom.comp
            (FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1)) =
            FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1) from
              MonoidHom.ext fun z => fundamentalGroupMulEquivOfPath_refl _,
          MonoidHom.range_comp, P.range_eq, hmap, image_pair, map_mul, MonoidHom.comp_apply,
          MonoidHom.comp_apply, MonoidHom.comp_apply, hx, hy, hh, h0, hone, Subgroup.zpowers_inv,
          map_one]
        exact (Subgroup.map_id _).symm)
      exact ⟨0, m, u, hm, hu, by rw [if_pos rfl]; exact hK⟩
    · obtain ⟨d, hd⟩ := P.side_range j
      obtain ⟨m, u, hm, hu⟩ := key (P.sideTube j) (P.side_mem j) (P.sideTether j) (cond j 2 1)
        (χ (P.inclHom d)) hj (by
        rw [MonoidHom.range_comp, hd, Subgroup.map_map,
          show (χ.comp P.inclHom).comp (MulAut.conj d).toMonoidHom =
            (MulAut.conj (χ (P.inclHom d))).toMonoidHom.comp (χ.comp P.inclHom) from
              MonoidHom.ext fun g =>
                (map_mul (χ.comp P.inclHom) (d * g) d⁻¹).trans
                  (congrArg₂ (· * ·) (map_mul (χ.comp P.inclHom) d g)
                    (map_inv (χ.comp P.inclHom) d)),
          ← Subgroup.map_map, hmap, image_pair, MonoidHom.comp_apply, MonoidHom.comp_apply, hh,
          hone]
        congr 2
        cases j
        exacts [hx, hy])
      exact ⟨cond j 2 1, m, u, hm, hu, by cases j <;> simp [hj]⟩
  intro V hV t i d hcore hrange
  set F := (χ.comp P.inclHom).comp ((fundamentalGroupMulEquivOfPath t).toMonoidHom.comp
    (FundamentalGroup.map (boundaryMap V hV) (1, 1)))
  -- every loop of the torus is a power of the core
  have hrep : ∀ v, ∃ (n : ℤ) (c : OrbifoldGroup true 0 P.indices),
      F v = c * χ w ^ n * c⁻¹ := by
    intro v
    obtain ⟨a, b, rfl⟩ := exists_eq_torusClass (1, 1) v
    set v := torusClass ((1, 1) : Circle × Circle) a b
    have h1 : RepresentsLoop (P.inclHom (fundamentalGroupMulEquivOfPath t
        (FundamentalGroup.map (boundaryMap V hV) (1, 1) v)))
          ((coreLoop V).comp ⟨fun z => z ^ b, continuous_zpow b⟩) := by
      rw [show P.inclHom (fundamentalGroupMulEquivOfPath t
          (FundamentalGroup.map (boundaryMap V hV) (1, 1) v)) =
        fundamentalGroupMulEquivOfPath (t.map continuous_subtype_val)
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Kᶜ, M)) _
            (FundamentalGroup.map (boundaryMap V hV) (1, 1) v)) from
          FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ t _]
      exact (representsLoop_mulEquivOfPath_iff _).2 (representsLoop_torusClass_core V hV a b)
    rcases hw.of_range_eq (injective_coreLoop T) (injective_coreLoop V)
      (by rw [range_coreLoop, range_coreLoop, hcore]) with h | h
    · obtain ⟨c, hc⟩ := isConj_iff.1 ((representsLoop_zpow h b).isConj h1)
      exact ⟨b, χ c, by rw [← map_zpow, ← map_inv, ← map_mul, ← map_mul, hc]; rfl⟩
    · obtain ⟨c, hc⟩ := isConj_iff.1 ((representsLoop_zpow h b).isConj h1)
      exact ⟨-b, χ c, by
        rw [zpow_neg, ← inv_zpow, ← map_inv χ w, ← map_zpow, ← map_inv, ← map_mul, ← map_mul, hc]
        rfl⟩
  -- the core itself is one of them
  obtain ⟨n₀, c₀, hn₀⟩ : ∃ (n : ℤ) (c : OrbifoldGroup true 0 P.indices),
      χ w = c * C i ^ n * c⁻¹ := by
    have hcone : ∀ v, ∃ n : ℤ, F v = d * C i ^ n * d⁻¹ := fun v => by
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (hrange.le ⟨v, rfl⟩)
      exact ⟨n, hn.symm⟩
    have h1 : RepresentsLoop (P.inclHom (fundamentalGroupMulEquivOfPath t
        (FundamentalGroup.map (boundaryMap V hV) (1, 1) (torusClass (1, 1) 0 1))))
          (coreLoop V) := by
      rw [show P.inclHom (fundamentalGroupMulEquivOfPath t
          (FundamentalGroup.map (boundaryMap V hV) (1, 1) (torusClass (1, 1) 0 1))) =
        fundamentalGroupMulEquivOfPath (t.map continuous_subtype_val)
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Kᶜ, M)) _
            (FundamentalGroup.map (boundaryMap V hV) (1, 1) (torusClass (1, 1) 0 1))) from
          FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ t _]
      have h := representsLoop_torusClass_core V hV 0 1
      rw [show (⟨fun z : Circle => z ^ (1 : ℤ), continuous_zpow 1⟩ : C(Circle, Circle)) =
        ContinuousMap.id Circle from ContinuousMap.ext fun z => zpow_one z,
        ContinuousMap.comp_id] at h
      exact (representsLoop_mulEquivOfPath_iff _).2 h
    obtain ⟨n, hn⟩ := hcone (torusClass (1, 1) 0 1)
    rcases hw.of_range_eq (injective_coreLoop T) (injective_coreLoop V)
      (by rw [range_coreLoop, range_coreLoop, hcore]) with h | h
    · obtain ⟨c, hc⟩ := isConj_iff.1 (h1.isConj h)
      refine ⟨n, χ c * d, ?_⟩
      rw [← hc, map_mul, map_mul, map_inv]
      exact (congrArg (fun z => χ c * z * (χ c)⁻¹) hn).trans (by group)
    · obtain ⟨c, hc⟩ := isConj_iff.1 (h1.isConj h)
      refine ⟨-n, χ c * d, ?_⟩
      rw [← inv_inv w, ← hc, map_inv, map_mul, map_mul, map_inv]
      exact (congrArg (fun z => (χ c * z * (χ c)⁻¹)⁻¹) hn).trans (by group)
  refine ⟨n₀, c₀, fun hdvd => ?_, hn₀⟩
  have hw1 : χ w = 1 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hn₀, hk, zpow_mul, zpow_natCast, SeifertIsotopy.cone_pow, one_zpow, mul_one,
      mul_inv_cancel]
  obtain ⟨v, hv⟩ : d * C i * d⁻¹ ∈ F.range :=
    hrange.ge ⟨_, Subgroup.mem_zpowers _, rfl⟩
  obtain ⟨n, c, hn⟩ := hrep v
  rw [hv, hw1, one_zpow, mul_one, mul_inv_cancel] at hn
  have h2 := P.two_le_indices hI i
  have h3 := orderOf_orbifold_cone (ε := true) (g := 0) (α := P.indices) (P.two_le_indices hI)
    (fun h => absurd h (by simp)) (fun _ _ => le_rfl) i
  rw [show (PresentedGroup.of (cone i) : OrbifoldGroup true 0 P.indices) = 1 by
    show C i = 1
    simpa [mul_assoc] using congrArg (fun z => d⁻¹ * z * d) hn, orderOf_one] at h3
  omega

omit [T2Space M] [CompactSpace M] in
/-- **The image of the core under a homeomorphism has finite order** in a hyperbolic triangle. -/
theorem isOfFinOrder_map_image_coreLoop (P : ExteriorPresentation o S I K)
    {χ : FundamentalGroup M P.basePoint →* OrbifoldGroup true 0 P.indices}
    (hsurj : Surjective P.inclHom) (hχ : Surjective χ)
    (hsum : P.indices 1 * P.indices 2 + P.indices 0 * P.indices 2 + P.indices 0 * P.indices 1 <
      P.indices 0 * P.indices 1 * P.indices 2)
    (g : M ≃ₜ M) {w : FundamentalGroup M P.basePoint}
    (hw : RepresentsLoop w ((g : C(M, M)).comp (coreLoop P.tube))) : IsOfFinOrder (χ w) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨c, hc⟩ := exists_representsLoop P.basePoint (coreLoop P.tube)
  -- the fibre is a power of the core
  have hcentral : c ^ (P.tube.α : ℤ) ∈ Subgroup.center _ := by
    have h := representsLoop_torusClass_core P.tube P.boundary_mem P.tube.p P.tube.α
    rw [P.map_fibre] at h
    obtain ⟨a, ha⟩ := isConj_iff.1 (h.isConj (representsLoop_zpow hc _))
    have hmem : P.inclHom (P.h ^ (-(P.sign : ℤ))) ∈ Subgroup.center _ :=
      Subgroup.mem_center_iff.2 fun z => by
        obtain ⟨z, rfl⟩ := hsurj z
        rw [← map_mul, ← map_mul]
        exact congrArg _ ((P.isTwoConeGroup.commute_fibre z).zpow_right (-(P.sign : ℤ))).eq
    have h2 := Subgroup.mem_center_iff.1 hmem a
    exact ha ▸ (by rw [h2, mul_inv_cancel_right]; exact hmem)
  -- carried by the homeomorphism
  let q : Path (g P.basePoint) P.basePoint := PathConnectedSpace.somePath _ _
  let Φ := (MulEquiv.ofBijective (FundamentalGroup.map (g : C(M, M)) P.basePoint)
    (map_homeomorph_bijective g P.basePoint)).trans (fundamentalGroupMulEquivOfPath q)
  have hΦ : RepresentsLoop (Φ c) ((g : C(M, M)).comp (coreLoop P.tube)) :=
    (representsLoop_mulEquivOfPath_iff q).2 (hc.map (g : C(M, M)))
  obtain ⟨a, ha⟩ := isConj_iff.1 (hΦ.isConj hw)
  have h1 : χ (Φ c ^ (P.tube.α : ℤ)) = 1 := by
    refine SeifertIsotopy.eq_one_of_mem_center_triangle (P.two_le_indices hI) hsum
      (Subgroup.mem_center_iff.2 fun z => ?_)
    obtain ⟨z, rfl⟩ := hχ z
    obtain ⟨z, rfl⟩ := Φ.surjective z
    rw [← map_zpow, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      Subgroup.mem_center_iff.1 hcentral z]
  refine isOfFinOrder_iff_zpow_eq_one.2 ⟨P.tube.α, by have := (P.two_le hI).2.2; omega, ?_⟩
  rw [← ha, ← map_zpow, conj_zpow, map_mul, map_mul, h1, mul_one, ← map_mul, mul_inv_cancel,
    map_one]

end Manifold3.SeifertFibration

end
