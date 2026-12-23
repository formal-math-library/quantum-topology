/-
The boundary map of a cone metric along a hyperbolic knot.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.AxisCusps
import Canon.Lemmas.RefinedNotions.DeformedVolume.Development
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.EquivariantMap

/-!
# The boundary map of a cone metric

A cone metric of cone angle less than `π` along a knot with hyperbolic complement has, with its
developing map, an equivariant map of the points at infinity: the holonomy of each stabiliser has a
fixed point, for the parabolic points since the holonomy of a meridian is a rotation that is not of
order two.

## Main results

* `RefinedNotions.exists_isConeDevelopment`.
-/

open Set Metric Filter Topology
open UniformSpace (Completion)

noncomputable section

namespace RefinedNotions

open Hyperbolic Hyperbolic.Branched Hyperbolic.Branched.LiftedSpace Hyperbolic.InfiniteCone
  Hyperbolic.ConeModel Hyperbolic.CompleteStructure KashaevVolumeConjecture.RepresentationVolume
open scoped MatrixGroups OnePoint

/-- A Möbius transformation that commutes with one of order more than two fixes its fixed points. -/
theorem moebiusAtInfinity_eq_self_of_mul_comm {A B : SL(2, ℂ)}
    (h : moebius A * moebius B = moebius B * moebius A) (h1 : moebius A ≠ 1)
    (h0 : (A : Matrix (Fin 2) (Fin 2) ℂ).trace ≠ 0) {z : OnePoint ℂ}
    (hz : moebiusAtInfinity A z = z) : moebiusAtInfinity B z = z := by
  have h2 : moebius ((B * A)⁻¹ * (A * B)) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, h, inv_mul_cancel]
  refine moebiusAtInfinity_eq_self_of_commute ?_ h1 hz
  rcases (moebius_eq_one_iff _).1 h2 with e | e
  · exact (inv_mul_eq_one.1 e).symm
  · refine (h0 ?_).elim
    have e1 : A = -(B * A * B⁻¹) := by
      rw [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] at e
      rw [← neg_mul, ← e, mul_inv_cancel_right]
    have e2 := congrArg (fun D : SL(2, ℂ) => (D : Matrix (Fin 2) (Fin 2) ℂ).trace) e1
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg,
      Matrix.SpecialLinearGroup.coe_mul] at e2
    rw [Matrix.trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left] at e2
    exact self_eq_neg.1 e2

variable {N : Type*} [MetricSpace N] [CompleteSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ}
  {h : IsLiftCover (coverMap S)}

/-- **The turn about an axis** belongs to the group, and its holonomy is a rotation. -/
theorem exists_turn {x : Completion (LiftedSpace h)} (C : AxisChart N K (proj x))
    (hC : MeridianFree C (coverMap S)) (hangle : C.angle < Real.pi)
    {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U,
      dist (dev q) (dev q') = dist (coverMap S q) (coverMap S q')) :
    ∃ τ : S.Γ, deckAction h (coverDeck τ) x = x ∧ ∀ A : SL(2, ℂ),
      (∀ p, dev (τ.1 p) = moebius A (dev p)) →
        moebius A ≠ 1 ∧ (A : Matrix (Fin 2) (Fin 2) ℂ).trace ≠ 0 := by
  have hrange := range_coverMap S
  obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange hC (x := x) rfl
  obtain ⟨g, M⟩ := hb.exists_isAxisModel hrange hdev
  obtain ⟨φ, hφ, hφΦ⟩ := exists_isTurn_shift hrange hC hb
  set o := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨γ, hγ, hγo⟩ := S.proj_eq_iff_exists_mem.1 (Subtype.ext (congrFun φ.2 o).symm)
  obtain rfl : coverDeck ⟨γ, hγ⟩ = φ := deck_ext_of_eq h (e := o) hγo
  refine ⟨⟨γ, hγ⟩, (hφ.mem_zpowers_iff _).2 (Subgroup.mem_zpowers _), fun A hA => ?_⟩
  -- the holonomy of the turn
  have hD := (isDeveloping_extension (h := h) hdev).lipschitz.continuous
  have hm : ∀ z, extend dev (deckAction h (coverDeck ⟨γ, hγ⟩) z) = moebius A (extend dev z) :=
    Completion.ext' (hD.comp (IsometryEquiv.continuous _)) ((moebius A).continuous.comp hD)
      fun p => ((congrArg (extend dev) (deckAction_coe _ p)).trans
        ((extend_coe hdev _).trans (hA p))).trans (congrArg (moebius A) (extend_coe hdev p)).symm
  obtain ⟨B, β, hβ, hAB, -⟩ := exists_moebius_eq M hm hφΦ
  have hα := C.angle_pos
  have hcos : Real.cos (β / 2) = Real.cos (C.angle / 2) := by
    rw [← Real.cos_abs, abs_div, hβ, abs_two, abs_of_pos hα]
  have hcos0 : 0 < Real.cos (C.angle / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos1 : Real.cos (C.angle / 2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have htr : ((B * axisRotation β * B⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (2 * Real.cos (C.angle / 2) : ℝ) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul, coe_axisRotation,
      Matrix.trace_fin_two_of, ← neg_mul, ← Complex.two_cos, ← hcos]
    push_cast
    rfl
  have hA' : (A : Matrix (Fin 2) (Fin 2) ℂ).trace = (2 * Real.cos (C.angle / 2) : ℝ) ∨
      (A : Matrix (Fin 2) (Fin 2) ℂ).trace = -(2 * Real.cos (C.angle / 2) : ℝ) := by
    have h1 : moebius (A * (B * axisRotation β * B⁻¹)⁻¹) = 1 := by
      rw [map_mul, map_inv, hAB, mul_inv_cancel]
    rcases (moebius_eq_one_iff _).1 h1 with e | e
    · rw [mul_inv_eq_one] at e
      exact Or.inl (e ▸ htr)
    · rw [mul_inv_eq_iff_eq_mul, neg_one_mul] at e
      rw [e, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, htr]
      exact Or.inr rfl
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h2 : (A : Matrix (Fin 2) (Fin 2) ℂ).trace = (2 : ℝ) ∨
        (A : Matrix (Fin 2) (Fin 2) ℂ).trace = (-2 : ℝ) := by
      rcases (moebius_eq_one_iff _).1 h1 with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
    rcases hA' with e | e <;> rcases h2 with e' | e' <;>
      have e1 := congrArg Complex.re (e'.symm.trans e) <;>
      simp only [Complex.neg_re, Complex.ofReal_re] at e1 <;> linarith
  · rcases hA' with e | e <;> have e1 := congrArg Complex.re (h1.symm.trans e) <;>
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at e1 <;> linarith

omit [CompleteSpace N] in
/-- Over every point of the locus lies a singular point of the completed universal cover. -/
theorem exists_proj_eq [CompleteSpace N] {y : N} (C : AxisChart N K y)
    (hC : MeridianFree C (coverMap S)) : ∃ x : Completion (LiftedSpace h), proj x = y := by
  obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.1
    (mem_closure_punctured (mem_ball_self C.radius_pos)) (C.radius / 4) (by linarith [C.radius_pos])
  obtain ⟨q, hq⟩ : C.fold v ∈ range (coverMap S) := by
    rw [range_coverMap]
    exact ((C.image_fold_punctured).subset (mem_image_of_mem _ hv)).2
  obtain ⟨x, hx, -⟩ := exists_over_center (h := h) C (range_coverMap S) hC q (by
    rw [show base (h := h) q = C.fold v from hq, C.dist_fold_center hv.1, dist_comm]
    exact hd)
  exact ⟨x, hx⟩

variable {m l : Fin 1 → S.Γ} {g : Fin 1 → SL(2, ℂ)} {a b : Fin 1 → ℂ} {θ : ℝ}

/-- **The boundary map.** -/
theorem exists_boundaryMap (hΓ : S.IsOriented) (hc : S.IsCuspCoordinates m l g a b)
    (hK : IsClosed K) (hne : K.Nonempty) (hcone : IsConeManifold N K fun _ => θ) (hθ : θ < Real.pi)
    {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U,
      dist (dev q) (dev q') = dist (coverMap S q) (coverMap S q'))
    (hol : ∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ p, dev (γ.1 p) = moebius A (dev p)) :
    letI := infinityAction hΓ
    ∃ φ : OnePoint ℂ → OnePoint ℂ, ∀ γ : S.Γ, ∃ A : SL(2, ℂ),
      (∀ p, dev (γ.1 p) = moebius A (dev p)) ∧
        ∀ w : OnePoint ℂ, φ (γ • w) = moebiusAtInfinity A (φ w) := by
  let _ := infinityAction hΓ
  have h := isLiftCover_coverMap S hK hcone
  choose A hA using hol
  have huniq : ∀ B B' : SL(2, ℂ), (∀ p, moebius B (dev p) = moebius B' (dev p)) →
      moebius B = moebius B' := fun B B' he => UpperHalfSpace.isometryEquiv_eq_of_eqOn
    (isLocalHomeomorph_of_dist_eq h hdev).isOpenMap.isOpen_range (range_nonempty _)
      (by rintro _ ⟨p, rfl⟩; exact he p)
  have hmul' : ∀ γ δ, moebius (A (γ * δ)) = moebius (A γ * A δ) := fun γ δ =>
    huniq _ _ fun p => by
      rw [← hA, map_mul, IsometryEquiv.mul_apply, ← hA, ← hA]
      rfl
  have hmul : ∀ γ δ w, moebiusAtInfinity (A (γ * δ)) w =
      moebiusAtInfinity (A γ) (moebiusAtInfinity (A δ) w) := fun γ δ w =>
    (SiteCells.moebiusAtInfinity_eq_of_moebius_eq (hmul' γ δ) w).trans (moebiusAtInfinity_mul _ _ _)
  have hone : ∀ w, moebiusAtInfinity (A 1) w = w := fun w =>
    (SiteCells.moebiusAtInfinity_eq_of_moebius_eq (huniq (A 1) 1 fun p => by
      rw [← hA, map_one]; rfl) w).trans (moebiusAtInfinity_one _)
  -- the turn about an axis and its cusp
  have hS : ∀ y ∈ K, ∃ C : AxisChart N K y, C.angle = θ ∧ MeridianFree C (coverMap S) :=
    fun y hy => exists_meridianFree S hK hcone (by linarith [Real.pi_pos]) hy
  have hS' : ∀ y ∈ K, ∃ C : AxisChart N K y, MeridianFree C (coverMap S) := fun y hy =>
    (hS y hy).imp fun C hC => hC.2
  obtain ⟨y, hy⟩ := hne
  obtain ⟨C, hCθ, hC⟩ := hS y hy
  obtain ⟨x₀, rfl⟩ := exists_proj_eq (h := h) C hC
  have hx₀ : x₀ ∈ Branched.singularSet h := (mem_singularSet_iff (range_coverMap S)).2 hy
  obtain ⟨τ, hτ, hτA⟩ := exists_turn C hC (hCθ ▸ hθ) hdev
  obtain ⟨hτ1, hτ0⟩ := hτA (A τ) (hA τ)
  obtain ⟨c, hcusp⟩ := exists_isCuspAt hΓ hc hS' hx₀
  have hτc : τ • c.1 = c.1 := by
    have h1 := hcusp.smul τ
    rw [hτ] at h1
    exact congrArg Subtype.val (h1.unique hcusp)
  obtain ⟨z₀, hz₀⟩ := exists_moebiusAtInfinity_eq_self (A τ)
  have hfix : ∀ σ : S.Γ, σ • c.1 = c.1 → moebiusAtInfinity (A σ) z₀ = z₀ := fun σ hσ => by
    have hcomm := mul_comm_of_smul_eq hΓ hc c.1 τ (MulAction.mem_stabilizer_iff.2 hτc) σ
      (MulAction.mem_stabilizer_iff.2 hσ)
    exact moebiusAtInfinity_eq_self_of_mul_comm (by
      rw [← map_mul, ← map_mul, ← hmul', hcomm, hmul']) hτ1 hτ0 hz₀
  obtain ⟨φ, hφ, -⟩ := @EquivariantChain.exists_equivariant_section S.Γ _ (OnePoint ℂ)
    (OnePoint ℂ) _ { smul γ w := moebiusAtInfinity (A γ) w, one_smul := hone, mul_smul := hmul }
    (fun _ _ => True) (fun _ _ _ _ => trivial) fun x => by
      by_cases hx : IsParabolicFixedPoint S.Γ x
      · obtain ⟨δ, rfl⟩ : ∃ δ : S.Γ, δ • c.1 = x := by
          obtain ⟨A₁, i, hA₁, h1⟩ := hc.exists_centre_eq hΓ c.2
          obtain ⟨A₂, j, hA₂, h2⟩ := hc.exists_centre_eq hΓ hx
          obtain rfl := Subsingleton.elim i j
          refine ⟨⟨moebius (A₂ * A₁⁻¹), by
            rw [map_mul, map_inv]
            exact S.Γ.mul_mem hA₂ (S.Γ.inv_mem hA₁)⟩, ?_⟩
          refine (SiteCells.moebiusAtInfinity_eq_of_moebius_eq (moebius_lift hΓ _) _).trans ?_
          rw [← h1, ← h2, ← moebiusAtInfinity_mul, ← mul_assoc, inv_mul_cancel_right]
        refine ⟨moebiusAtInfinity (A δ) z₀, trivial, fun γ hγ => ?_⟩
        show moebiusAtInfinity (A γ) _ = _
        have h1 := hfix (δ⁻¹ * γ * δ) (by rw [mul_smul, mul_smul, hγ, inv_smul_smul])
        conv_rhs => rw [← h1]
        rw [← hmul, ← hmul, mul_assoc, mul_inv_cancel_left]
      · obtain ⟨⟨σ, hσx⟩, hσ⟩ := (isCyclic_stabilizer hΓ hx).exists_generator
        obtain ⟨z, hz⟩ := exists_moebiusAtInfinity_eq_self (A σ)
        have hpow : ∀ n : ℤ, moebiusAtInfinity (A (σ ^ n)) z = z := fun n => by
          induction n with
          | zero => rw [zpow_zero, hone]
          | succ n ih => rw [zpow_add_one, hmul, hz, ih]
          | pred n ih =>
            have h1 := hmul σ⁻¹ σ z
            rw [inv_mul_cancel, hone, hz] at h1
            rw [zpow_sub_one, hmul, ← h1, ih]
        refine ⟨z, trivial, fun γ hγ => ?_⟩
        obtain ⟨n, hn⟩ := hσ ⟨γ, hγ⟩
        rw [← show σ ^ n = γ from congrArg Subtype.val hn]
        exact hpow n
  exact ⟨φ, fun γ => ⟨A γ, hA γ, hφ γ⟩⟩

/-- **Every cone metric** of cone angle less than `π` along a compact locus with one cusp has a
developing map and a boundary map with the same holonomy. -/
theorem exists_isConeDevelopment {N : Type*} [t : TopologicalSpace N] {K : Set N}
    {S : CompleteStructure ↥Kᶜ} {m l : Fin 1 → S.Γ} {g : Fin 1 → SL(2, ℂ)} {a b : Fin 1 → ℂ}
    (hΓ : S.IsOriented) (hc : S.IsCuspCoordinates m l g a b) (hK : IsCompact K) (hne : K.Nonempty)
    {θ : ℝ} (hθ : θ < Real.pi) (d : MetricSpace N) (ht : d.toUniformSpace.toTopologicalSpace = t)
    (hd : @CompleteSpace N d.toUniformSpace) (hcone : @IsConeManifold N d K fun _ => θ) :
    ∃ dev φ, IsConeDevelopment hΓ θ d dev φ := by
  subst ht
  obtain ⟨dev, hdev, hol⟩ := exists_dev_moebius hΓ hK.isClosed hcone
  obtain ⟨φ, hφ⟩ := exists_boundaryMap hΓ hc hK.isClosed hne hcone hθ hdev hol
  exact ⟨dev, φ, rfl, hd, hcone, hdev, hφ⟩

end RefinedNotions
