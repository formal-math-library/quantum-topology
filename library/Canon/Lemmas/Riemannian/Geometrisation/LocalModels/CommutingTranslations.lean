/-
Two independent translations of a three-dimensional model.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.CyclicSplitting
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.FlatSpace
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Models with two independent commuting motions

Two commuting isometries of a Euclidean space have a common point from which each translates by a
vector fixed by both linear parts.  So if a free abelian group of rank two acts properly by
isometries on a simply connected three-dimensional non-negatively curved space, the space is
Euclidean and the squares of two generators are independent translations.

## Main results

* `LocalModels.exists_common_translation`: commuting isometries of a Euclidean space.
* `LocalModels.exists_translations_of_two_generators`: the model is flat.
-/

noncomputable section

open Metric Set Function
open scoped RealInnerProductSpace

namespace LocalModels

open Riemannian.Coord (Space)

section Euclid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear isometry moves every vector orthogonally to its fixed vectors, and every vector is
such a difference plus a fixed one. -/
private theorem exists_sub_add_fixed (L : E ≃ₗᵢ[ℝ] E) (y : E) :
    ∃ x w, L w = w ∧ y = L x - x + w := by
  let M : E →ₗ[ℝ] E := (L.toLinearEquiv : E →ₗ[ℝ] E) - LinearMap.id
  have hle : LinearMap.range M ≤ (LinearMap.ker M)ᗮ := by
    rintro _ ⟨x, rfl⟩
    refine (Submodule.mem_orthogonal _ _).2 fun w hw => ?_
    have hw' : L w = w := sub_eq_zero.1 hw
    show ⟪w, L x - x⟫ = 0
    rw [inner_sub_right, show ⟪w, L x⟫ = ⟪L w, L x⟫ by rw [hw'], L.inner_map_map, sub_self]
  have heq : LinearMap.range M = (LinearMap.ker M)ᗮ := Submodule.eq_of_le_of_finrank_le hle (by
    have h1 := LinearMap.finrank_range_add_finrank_ker M
    have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker M)
    omega)
  obtain ⟨w, hw, z, hz, rfl⟩ := (LinearMap.ker M).exists_add_mem_mem_orthogonal y
  obtain ⟨x, hx⟩ := heq.ge hz
  exact ⟨x, w, sub_eq_zero.1 hw, by rw [← hx]; exact add_comm _ _⟩

/-- **Commuting isometries.**  Two commuting isometries of a Euclidean space translate a common
point by vectors that both linear parts fix, and so do their powers. -/
theorem exists_common_translation (A B : E ≃ᵢ E) (hAB : ∀ x, A (B x) = B (A x)) :
    ∃ z wa wb : E, A.toRealLinearIsometryEquiv wa = wa ∧ A.toRealLinearIsometryEquiv wb = wb ∧
      B.toRealLinearIsometryEquiv wa = wa ∧ B.toRealLinearIsometryEquiv wb = wb ∧
      (∀ x, A x = A.toRealLinearIsometryEquiv (x - z) + (z + wa)) ∧
      (∀ x, B x = B.toRealLinearIsometryEquiv (x - z) + (z + wb)) ∧
      ∀ m n : ℤ, (A ^ m) ((B ^ n) z) = z + ((m : ℝ) • wa + (n : ℝ) • wb) := by
  set LA := A.toRealLinearIsometryEquiv with hLA
  set LB := B.toRealLinearIsometryEquiv with hLB
  have hA : ∀ x, A x = LA x + A 0 := fun x => by simp [LA]
  have hB : ∀ x, B x = LB x + B 0 := fun x => by simp [LB]
  have hcomm : ∀ x, LA (LB x) = LB (LA x) := fun x => by
    have h1 := hAB x
    have h2 := hAB 0
    rw [hA, hB x, map_add, hB (A x), hA x, map_add] at h1
    rw [hA (B 0), hB (A 0)] at h2
    rw [add_assoc, add_assoc, h2] at h1
    exact add_right_cancel h1
  obtain ⟨x₀, wa, hwa, hta⟩ := exists_sub_add_fixed LA (A 0)
  set z₀ := -x₀
  have hz₀ : A z₀ = z₀ + wa := by rw [hA, hta, map_neg]; simp only [z₀]; abel
  -- `B` keeps the points that `A` translates by `wa`
  have hdiff : LA (B z₀ - z₀) - (B z₀ - z₀) = LB wa - wa := by
    have h := hAB z₀
    rw [hz₀, hA (B z₀), hB (z₀ + wa), map_add] at h
    rw [map_sub, eq_sub_of_add_eq h, eq_sub_of_add_eq ((hA z₀).symm.trans hz₀), hB z₀]
    abel
  have hLBwa : LB wa = wa := by
    have hfix : LA (LB wa - wa) = LB wa - wa := by rw [map_sub, hcomm, hwa]
    have h0 : ⟪LB wa - wa, LA (B z₀ - z₀) - (B z₀ - z₀)⟫ = 0 := by
      rw [inner_sub_right]
      nth_rewrite 1 [← hfix]
      rw [LA.inner_map_map, sub_self]
    rw [hdiff, inner_self_eq_zero, sub_eq_zero] at h0
    exact h0
  have hd : LA (B z₀ - z₀) = B z₀ - z₀ := sub_eq_zero.1 (by rw [hdiff, hLBwa, sub_self])
  -- on the vectors fixed by the first linear part
  let W : Submodule ℝ E := LinearMap.ker ((LA.toLinearEquiv : E →ₗ[ℝ] E) - LinearMap.id)
  have hW : ∀ v, v ∈ W ↔ LA v = v := fun v => by simp [W, LinearMap.mem_ker, sub_eq_zero]
  let LW : W →ₗᵢ[ℝ] W :=
    { toFun := fun v => ⟨LB v, (hW _).2 (by rw [hcomm, (hW _).1 v.2])⟩
      map_add' := fun v v' => Subtype.ext (by simp)
      map_smul' := fun c v => Subtype.ext (by simp)
      norm_map' := fun v => LB.norm_map _ }
  obtain ⟨x₁, wb, hwb, hd'⟩ := exists_sub_add_fixed (LW.toLinearIsometryEquiv rfl)
    ⟨B z₀ - z₀, (hW _).2 hd⟩
  have hwbA : LA (wb : E) = wb := (hW _).1 wb.2
  have hwbB : LB (wb : E) = wb := congrArg Subtype.val hwb
  have hdE : B z₀ - z₀ = LB x₁ - x₁ + wb := congrArg Subtype.val hd'
  set z := z₀ - (x₁ : E)
  have hAz : A z = z + wa := by
    rw [hA, map_sub, (hW _).1 x₁.2, eq_sub_of_add_eq ((hA z₀).symm.trans hz₀)]
    simp only [z]
    abel
  have hBz : B z = z + wb := by
    rw [hB z₀] at hdE
    rw [hB, map_sub, eq_add_of_sub_eq hdE |> eq_sub_of_add_eq]
    simp only [z]
    abel
  have hAx : ∀ x, A x = LA (x - z) + (z + wa) := fun x => by
    rw [← hAz, hA x, hA z, map_sub]; abel
  have hBx : ∀ x, B x = LB (x - z) + (z + wb) := fun x => by
    rw [← hBz, hB x, hB z, map_sub]; abel
  refine ⟨z, wa, wb, hwa, hwbA, hLBwa, hwbB, hAx, hBx, ?_⟩
  -- powers translate along the common fixed vectors
  have hpow : ∀ (T : E ≃ᵢ E) (LT : E ≃ₗᵢ[ℝ] E) (w : E), (∀ x, T x = LT (x - z) + (z + w)) →
      LT w = w → ∀ (c : E), LT c = c → ∀ m : ℤ, (T ^ m) (z + c) = z + (c + (m : ℝ) • w) := by
    intro T LT w hT hw c hc m
    have hstep : ∀ r : ℝ, T (z + (c + r • w)) = z + (c + (r + 1) • w) := fun r => by
      rw [hT, add_sub_cancel_left, map_add, map_smul, hc, hw, add_smul, one_smul]
      abel
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [add_comm (i : ℤ) 1, zpow_one_add, IsometryEquiv.mul_apply, ih, hstep]
      simp [add_comm]
    | pred i ih =>
      apply T.injective
      rw [hstep, ← IsometryEquiv.mul_apply, ← zpow_one_add,
        show (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) by ring, ih]
      simp
  intro m n
  have h1 : (B ^ n) z = z + (n : ℝ) • (wb : E) := by
    simpa using hpow B LB wb hBx hwbB 0 (map_zero _) n
  rw [h1, hpow A LA wa hAx hwa _ (by rw [map_smul, hwbA]) m]
  abel

omit [FiniteDimensional ℝ E] in
/-- If the fixed vectors of a linear isometry contain a hyperplane it is an involution. -/
theorem apply_apply_of_fix_hyperplane (L : E ≃ₗᵢ[ℝ] E) (U : Submodule ℝ E)
    [U.HasOrthogonalProjection] (hU : ∀ v ∈ U, L v = v) {n : E} (hn : Uᗮ = ℝ ∙ n) (x : E) :
    L (L x) = x := by
  obtain ⟨p, hp, q, hq, rfl⟩ := U.exists_add_mem_mem_orthogonal x
  have hLq : L q ∈ Uᗮ := (Submodule.mem_orthogonal _ _).2 fun v hv => by
    rw [← hU v hv, L.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).1 hq v hv
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [hU p hp]
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hn.le hq)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hn.le hLq)
  have hLn : L (a • n) = (b / a) • (a • n) := by
    rw [smul_smul, div_mul_cancel₀ _ (fun h => hq0 (by simp [h])), hb]
  have hsq : (b / a) * (b / a) = 1 := by
    have h := L.norm_map (a • n)
    rw [hLn, norm_smul] at h
    have hab : ‖b / a‖ = 1 := mul_right_cancel₀ (norm_ne_zero_iff.2 hq0) (h.trans (one_mul _).symm)
    rw [← abs_mul_abs_self (b / a), ← Real.norm_eq_abs, hab, one_mul]
  rw [map_add, map_add, hU p hp, hU p hp, hLn, map_smul, hLn, smul_smul, hsq, one_smul]

end Euclid

/-- **A flat model.**  If a free abelian group of rank two acts properly by isometries on a
simply connected three-dimensional non-negatively curved space, the space is
Euclidean and two of its elements are independent translations. -/
theorem exists_translations_of_two_generators {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [ChartedSpace (Space 3) Y] [SimplyConnectedSpace Y] {Γ : Type*} [Group Γ] [MulAction Γ Y]
    [IsIsometricSMul Γ Y] (hY : IsNonnegCurved Y) (o : Y)
    (hfin : ∀ R : ℝ, {g : Γ | dist (g • o) o ≤ R}.Finite)
    {f : Multiplicative (ℤ × ℤ) →* Γ} (hf : Injective f) :
    ∃ (Φ : Y ≃ᵢ Space 3) (u v : Space 3) (a b : Γ), LinearIndependent ℝ ![u, v] ∧
      (∀ y, Φ (a • y) = Φ y + u) ∧ ∀ y, Φ (b • y) = Φ y + v := by
  obtain ⟨k, F, hF⟩ := exists_euclideanFactor_no_line hY o
  obtain ⟨D, hD⟩ := exists_dist_π_orbit_le (Γ := Γ) hY F hF
  choose p hpP hpπ using fun v => F.surj o v
  let φ : Γ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun g v => F.P (g • p v)
  have hind : ∀ (g : Γ) (x : Y), F.P (g • x) = φ g (F.P x) := fun g x => by
    rw [← dist_eq_zero, F.dist_P_smul hF, hpP, dist_self]
  have hmul : ∀ (g h : Γ) v, φ (g * h) v = φ g (φ h v) := fun g h v => by
    rw [← hind]; simp only [φ, mul_smul]
  have hone : ∀ v, φ 1 v = v := fun v => by simp [φ, hpP]
  let ψ : Γ →* (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) := MonoidHom.mk'
    (fun g =>
      { toEquiv := ⟨φ g, φ g⁻¹, fun v => by rw [← hmul, inv_mul_cancel, hone],
          fun v => by rw [← hmul, mul_inv_cancel, hone]⟩
        isometry_toFun := Isometry.of_dist_eq fun v w => by
          show dist (F.P (g • p v)) (F.P (g • p w)) = _
          rw [F.dist_P_smul hF, hpP, hpP] })
    fun g h => IsometryEquiv.ext fun v => hmul g h v
  have hψ : ∀ g x, F.P (g • x) = ψ g (F.P x) := hind
  set a := f (Multiplicative.ofAdd (1, 0))
  set b := f (Multiplicative.ofAdd (0, 1))
  have hab : ∀ m n : ℤ, f (Multiplicative.ofAdd (m, n)) = a ^ m * b ^ n := fun m n => by
    rw [← map_zpow f, ← map_zpow f, ← map_mul f, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    simp
  obtain ⟨z, wa, wb, hAwa, hAwb, hBwa, hBwb, hAx, hBx, hmn⟩ :=
    exists_common_translation (ψ a) (ψ b) fun x => by
      rw [← IsometryEquiv.mul_apply, ← IsometryEquiv.mul_apply, ← map_mul ψ, ← map_mul ψ,
        show a * b = b * a by
          show f _ * f _ = f _ * f _
          rw [← map_mul f, mul_comm, map_mul f]]
  -- few group elements move the common point a bounded distance
  have hbdd : ∀ R : ℝ, {q : ℤ × ℤ | ‖(q.1 : ℝ) • wa + (q.2 : ℝ) • wb‖ ≤ R}.Finite := fun R => by
    refine (((hfin (R + 2 * ‖z‖ + |D|)).preimage hf.injOn).preimage
      Multiplicative.ofAdd.injective.injOn).subset fun q hq => ?_
    simp only [mem_preimage, mem_ofPred_eq] at hq ⊢
    set g := f (Multiplicative.ofAdd q)
    have hgz : ψ g z = z + ((q.1 : ℝ) • wa + (q.2 : ℝ) • wb) := by
      rw [show g = a ^ q.1 * b ^ q.2 from hab q.1 q.2, map_mul, map_zpow, map_zpow,
        IsometryEquiv.mul_apply, hmn]
    have h1 : dist (F.P (g • o)) (F.P o) ≤ R + 2 * ‖z‖ := by
      rw [hψ, F.P_base]
      have e1 := dist_triangle (ψ g 0) (ψ g z) 0
      rw [(ψ g).dist_eq, dist_zero_left, dist_zero_right, dist_zero_right, hgz] at e1
      rw [dist_zero_right]
      linarith [norm_add_le z ((q.1 : ℝ) • wa + (q.2 : ℝ) • wb)]
    have h2 : dist (F.π (g • o)) (F.π o) ≤ |D| := (hD g).trans (le_abs_self D)
    have hR : 0 ≤ R := (norm_nonneg _).trans hq
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [F.dist_sq]
    nlinarith [dist_nonneg (x := F.P (g • o)) (y := F.P o), abs_nonneg D,
      dist_nonneg (x := F.π (g • o)) (y := F.π o), norm_nonneg z]
  have hli : LinearIndependent ℝ ![wa, wb] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    by_contra hne
    have key : ∀ (w w' : EuclideanSpace ℝ (Fin k)) (c : ℝ), w' = c • w →
        {q : ℤ × ℤ | ‖(q.1 : ℝ) • w + (q.2 : ℝ) • w'‖ ≤ ‖w‖}.Infinite := fun w w' c hc => by
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ => (-⌊(n : ℝ) * c⌋, n))
        (fun n n' h => (Prod.ext_iff.1 h).2) fun n => ?_
      simp only [mem_ofPred_eq, hc, smul_smul, ← add_smul, norm_smul, Int.cast_neg]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [neg_add_eq_sub, Real.norm_eq_abs, Int.self_sub_floor,
        abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    rcases eq_or_ne t 0 with ht | ht
    · subst ht
      have hs : s ≠ 0 := fun hs => hne ⟨hs, rfl⟩
      rw [zero_smul, add_zero, smul_eq_zero] at hst
      refine (key wb wa 0 (by simp [hst.resolve_left hs])).image
        Prod.swap_injective.injOn ((hbdd ‖wb‖).subset ?_)
      rintro _ ⟨q, hq, rfl⟩
      simp only [mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap] at hq ⊢
      rwa [add_comm]
    · refine key wa wb (-s / t) ?_ (hbdd ‖wa‖)
      rw [eq_neg_of_add_eq_zero_left hst |> fun h => show wb = t⁻¹ • (t • wb) by
        rw [smul_smul, inv_mul_cancel₀ ht, one_smul],
        eq_neg_of_add_eq_zero_right hst, smul_neg, smul_smul, neg_div, neg_smul,
        div_eq_inv_mul]
  have hk2 : 2 ≤ k := by simpa using hli.fintype_card_le_finrank
  obtain rfl | rfl : k = 2 ∨ k = 3 := by have := F.le_three; omega
  · exact (F.false_of_two hY hF).elim
  · -- in three dimensions the squares translate
    obtain ⟨Φ, hΦ⟩ := F.exists_isometryEquiv
    let U := Submodule.span ℝ (range ![wa, wb])
    have hU : Module.finrank ℝ U = 2 := by simpa using finrank_span_eq_card hli
    obtain ⟨n, hn⟩ : ∃ n, Uᗮ = ℝ ∙ n := by
      have h : Module.finrank ℝ Uᗮ = 1 := by
        have := Submodule.finrank_add_finrank_orthogonal U
        rw [finrank_euclideanSpace_fin] at this
        omega
      obtain ⟨n, -, hspan⟩ := finrank_eq_one_iff'.1 h
      refine ⟨n, le_antisymm (fun q hq => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 n.2)⟩
      obtain ⟨c, hc⟩ := hspan ⟨q, hq⟩
      exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
    have hsq : ∀ (c : Γ) (L : Space 3 ≃ₗᵢ[ℝ] Space 3) (w : Space 3),
        L wa = wa → L wb = wb → L w = w →
        (∀ x, ψ c x = L (x - z) + (z + w)) → ∀ y, Φ ((c * c) • y) = Φ y + (w + w) := by
      intro c L w h1 h2 hw hc y
      have hfix : ∀ v ∈ U, L v = v := fun v hv => by
        obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1
          (show v ∈ Submodule.span ℝ {wa, wb} by rwa [← Matrix.range_cons_cons_empty])
        rw [map_add, map_smul, map_smul, h1, h2]
      rw [mul_smul, hΦ, hΦ, hψ, hψ, hc, hc, add_sub_assoc, add_sub_cancel_left, map_add, hw,
        apply_apply_of_fix_hyperplane L U hfix hn]
      abel
    refine ⟨Φ, wa + wa, wb + wb, a * a, b * b, ?_, hsq a _ wa hAwa hAwb hAwa hAx,
      hsq b _ wb hBwa hBwb hBwb hBx⟩
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    obtain ⟨hs, ht⟩ := LinearIndependent.pair_iff.1 hli (2 * s) (2 * t) (by
      rw [← hst]; module)
    exact ⟨by linarith, by linarith⟩

end LocalModels
