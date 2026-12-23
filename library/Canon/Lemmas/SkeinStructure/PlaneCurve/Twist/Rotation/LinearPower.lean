/-
The series of a power of a linear polynomial.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Weighted
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CutPoly
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Translate
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceTorus

/-!
# Powers of a linear polynomial

For `f = (y - c) ^ a` the series is the constant `h_a`.  After a translation `f = y ^ a`, and the
scalings of `x` act on the ideals of each colength.  A fixed ideal is the sum of its part free
of `x` and of the rest, and in positive colength the rest gives a non-zero summand of `I / x I`
killed by the covector, so the value is zero.  In colength zero the pair is one string.

## Main results

* `SkeinStructure.PlaneCurve.idealValue_omega`.
* `SkeinStructure.PlaneCurve.symSeries_linear_pow`.
-/

open Set Module Polynomial
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- A stable summand killed by the covector kills `omega`, on any space. -/
theorem omega_eq_zero_of_summand {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (a : End ℂ V) (η : Dual ℂ V) {A B : Submodule ℂ V} (hAB : IsCompl A B)
    (hA : A ≤ A.comap a) (hB : B ≤ B.comap a) (hη : B ≤ LinearMap.ker η)
    (hnil : IsNilpotent a) (hne : B ≠ ⊥) : omega a η = 0 := by
  set b := (Module.finBasis ℂ V).equivFun
  rw [← omega_conj b]
  refine omega_eq_zero_of_isCompl ((Submodule.orderIsoMapComap b).isCompl_iff.1 hAB)
    (hnil.map b.conjRingEquiv) ((map_le_comap_conj_iff b a A).2 hA)
    ((map_le_comap_conj_iff b a B).2 hB) ?_ (by simpa using hne)
  rintro _ ⟨x, hx, rfl⟩
  simp [LinearMap.mem_ker.1 (hη hx)]

variable {f : Polynomial (PowerSeries ℂ)} {L : ℕ}

/-- The value of an ideal is the function of the pair itself, without coordinates. -/
theorem idealValue_omega {W : Submodule ℂ (Fin L × Fin f.natDegree → ℂ)}
    (hW : ∀ v ∈ W, mulY f L f.natDegree v ∈ W)
    (h : shifted L f.natDegree W ≤
      (shifted L f.natDegree W).comap ((mulY f L f.natDegree).restrict hW)) :
    idealValue (fun _ a η => omega a η) f L W =
      omega (Submodule.mapQ _ _ ((mulY f L f.natDegree).restrict hW) h)
        ((shifted L f.natDegree W).liftQ ((topCoeff L f.natDegree).comp W.subtype)
          (shifted_le_ker_topCoeff W)) := by
  rw [idealValue, dif_pos ⟨hW, shifted_le_ker_topCoeff W⟩, dif_pos h]
  exact omega_conj _ _ _

/-- For `f = y ^ n` multiplication by `y` only moves the powers of `y`. -/
theorem mulY_apply_of_pow (h : ∀ i < f.natDegree, f.coeff i = 0)
    (v : Fin L × Fin f.natDegree → ℂ) (p : Fin L × Fin f.natDegree) :
    mulY f L f.natDegree v p = if hp : 0 < (p.2 : ℕ) then
      v (p.1, ⟨p.2 - 1, by have := p.2.isLt; omega⟩) else 0 := by
  rw [mulY, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    Finset.sum_eq_zero fun k _ => by simp [h p.2 p.2.isLt], sub_zero]
  split <;> rfl

/-- For `f = y ^ n` the operator of `y` is nilpotent. -/
theorem mulY_pow_eq_zero (h : ∀ i < f.natDegree, f.coeff i = 0) :
    mulY f L f.natDegree ^ f.natDegree = 0 := by
  have hz : ∀ k v (p : Fin L × Fin f.natDegree), (p.2 : ℕ) < k →
      (mulY f L f.natDegree ^ k) v p = 0 := by
    intro k
    induction k with
    | zero => exact fun _ _ hp => absurd hp (Nat.not_lt_zero _)
    | succ k ih =>
      intro v p hp
      rw [pow_succ', Module.End.mul_apply, mulY_apply_of_pow h]
      split
      · exact ih v _ (by simp only; omega)
      · rfl
  exact LinearMap.ext fun v => funext fun p => hz _ v p p.2.isLt

/-- The scaling of `x` on the window. -/
def scaleX (L n : ℕ) (t : ℂˣ) : (Fin L × Fin n → ℂ) ≃ₗ[ℂ] Fin L × Fin n → ℂ :=
  LinearEquiv.piCongrRight fun p => LinearEquiv.smulOfUnit (t ^ (p.1 : ℕ))

/-- The scaling in coordinates. -/
theorem scaleX_apply (n : ℕ) (t : ℂˣ) (v : Fin L × Fin n → ℂ) (p : Fin L × Fin n) :
    scaleX L n t v p = (t : ℂ) ^ (p.1 : ℕ) * v p := by
  simp [scaleX, LinearEquiv.piCongrRight_apply]
  rfl

/-- The scalings multiply `x` by a scalar. -/
theorem scaleX_mulX (n : ℕ) (t : ℂˣ) (v : Fin L × Fin n → ℂ) :
    scaleX L n t (mulX L n v) = (t : ℂ) • mulX L n (scaleX L n t v) := by
  funext p
  simp only [scaleX_apply, Pi.smul_apply, smul_eq_mul, mulX, LinearMap.pi_apply]
  split
  · next hp =>
    obtain ⟨j, hj⟩ : ∃ j, (p.1 : ℕ) = j + 1 := ⟨(p.1 : ℕ) - 1, by omega⟩
    simp only [LinearMap.proj_apply, scaleX_apply, hj, Nat.add_sub_cancel, pow_succ]
    ring
  · simp

/-- For `f = y ^ n` the scalings commute with `y`. -/
theorem scaleX_mulY (h : ∀ i < f.natDegree, f.coeff i = 0) (t : ℂˣ)
    (v : Fin L × Fin f.natDegree → ℂ) :
    scaleX L f.natDegree t (mulY f L f.natDegree v) =
      mulY f L f.natDegree (scaleX L f.natDegree t v) := by
  funext p
  rw [scaleX_apply, mulY_apply_of_pow h, mulY_apply_of_pow h]
  split
  · rw [scaleX_apply]
  · rw [mul_zero]

/-- The scalings keep the top coefficient. -/
theorem topCoeff_scaleX (n : ℕ) (t : ℂˣ) (v : Fin L × Fin n → ℂ) :
    topCoeff L n (scaleX L n t v) = topCoeff L n v := by
  unfold topCoeff
  split
  · simp [scaleX_apply]
  · rfl

/-- The scalings keep the ideals of a colength and their values. -/
theorem scaleX_mem_idealSubspaces (hf : f.Monic) (h : ∀ i < f.natDegree, f.coeff i = 0) {l : ℕ}
    {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)} (hW : W ∈ idealSubspaces f l)
    (t : ℂˣ) :
    W.map (scaleX (l + 1) f.natDegree t).toLinearMap ∈ idealSubspaces f l ∧
      idealValue (fun _ a η => omega a η) f (l + 1)
          (W.map (scaleX (l + 1) f.natDegree t).toLinearMap) =
        idealValue (fun _ a η => omega a η) f (l + 1) W := by
  set e := scaleX (l + 1) f.natDegree t
  have hY : ∀ v ∈ W.map e.toLinearMap,
      mulY f (l + 1) f.natDegree v ∈ W.map e.toLinearMap := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hW.2.1 hv, scaleX_mulY h t v⟩
  refine ⟨⟨?_, hY, by rw [e.finrank_map_eq]; exact hW.2.2⟩, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨(t : ℂ)⁻¹ • mulX (l + 1) f.natDegree v, W.smul_mem _ (hW.1 hv), ?_⟩
    simp [e, scaleX_mulX, smul_smul]
  refine idealValue_map (fun _ e' a η => omega_conj e' a η)
    (fun _ c a η => omega_add_scalar c a η) hf hf e hW.2.1 hY ?_ 0 (fun v _ => ?_) fun v _ =>
      topCoeff_scaleX _ t v
  · rw [← Submodule.map_comp, ← Submodule.map_comp, show e.toLinearMap ∘ₗ mulX (l + 1) f.natDegree =
      (t : ℂ) • (mulX (l + 1) f.natDegree ∘ₗ e.toLinearMap) from LinearMap.ext (scaleX_mulX _ t),
      Submodule.map_smul _ _ _ t.ne_zero]
  · rw [scaleX_mulY h, sub_self, zero_smul, add_zero]
    exact Submodule.zero_mem _

/-- A fixed ideal of positive colength has the value zero. -/
theorem idealValue_eq_zero_of_fixed (hf : f.Monic) (h : ∀ i < f.natDegree, f.coeff i = 0) {l : ℕ}
    (hl : 0 < l) {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)}
    (hW : W ∈ idealSubspaces f l)
    (hfix : ∀ t : ℂ, t ≠ 0 → W.map (coordScale (fun p => ((p.1 : ℕ) : ℤ)) t) = W) :
    idealValue (fun _ a η => omega a η) f (l + 1) W = 0 := by
  classical
  -- the part with `x` and the part free of it
  let E : (Fin (l + 1) × Fin f.natDegree → ℂ) →ₗ[ℂ] Fin (l + 1) × Fin f.natDegree → ℂ :=
    LinearMap.pi fun p => if (p.1 : ℕ) = 0 then 0 else LinearMap.proj p
  have hE : ∀ v p, E v p = if (p.1 : ℕ) = 0 then 0 else v p := fun v p => by
    simp only [E, LinearMap.pi_apply]
    split <;> rfl
  have hP := (map_coordScale_eq_self_iff _ W).1 hfix
  have hEW : ∀ v ∈ W, E v ∈ W := fun v hv => by
    rw [← toMatrix_subspaceCoord_mulVec_eq_self_iff W]
    funext p
    conv_rhs => rw [hE, ← (toMatrix_subspaceCoord_mulVec_eq_self_iff W v).2 hv]
    simp only [Matrix.mulVec, dotProduct, hE]
    split
    · next hp =>
      refine Finset.sum_eq_zero fun q _ => ?_
      split
      · exact mul_zero _
      · next hq => rw [hP p q (by omega), zero_mul]
    · next hp =>
      refine Finset.sum_congr rfl fun q _ => ?_
      split
      · next hq => rw [hP p q (by omega), zero_mul, zero_mul]
      · rfl
  have hEY : ∀ v, E (mulY f (l + 1) f.natDegree v) = mulY f (l + 1) f.natDegree (E v) :=
    fun v => funext fun p => by
    rw [hE, mulY_apply_of_pow h, mulY_apply_of_pow h]
    split_ifs with h1 h2 <;> simp [hE, h1]
  rw [idealValue_omega hW.2.1 (shifted_le_comap_mulY hf hW.2.1)]
  set S := shifted (l + 1) f.natDegree W with hS
  let E' : W →ₗ[ℂ] W := E.restrict hEW
  refine omega_eq_zero_of_summand _ _ (A := (LinearMap.ker E').map S.mkQ)
    (B := (LinearMap.range E').map S.mkQ) ⟨?_, ?_⟩ ?_ ?_ ?_ ?_ ?_
  · rw [Submodule.disjoint_def]
    rintro _ ⟨u, hu, rfl⟩ ⟨_, ⟨w, rfl⟩, hw⟩
    simp only [Submodule.mkQ_apply, Submodule.Quotient.eq] at hw
    obtain ⟨z, -, hz⟩ := hw
    have hu0 : ∀ p, (p.1 : ℕ) ≠ 0 → u.1 p = 0 := fun p hp => by
      have := congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 hu)) p
      simpa [E', hE, hp] using this
    have : u = 0 := Subtype.ext (funext fun p => by
      by_cases hp : (p.1 : ℕ) = 0
      · have e := congrFun hz p
        rw [mulX, LinearMap.pi_apply, dif_neg (by omega), LinearMap.zero_apply] at e
        simpa [E', hE, hp] using e.symm
      · exact hu0 p hp)
    rw [this, map_zero]
  · rw [codisjoint_iff, ← Submodule.map_sup, eq_top_iff]
    rintro q -
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective S q
    refine ⟨v, Submodule.mem_sup.2 ⟨v - E' v, ?_, E' v, ⟨v, rfl⟩, sub_add_cancel _ _⟩, rfl⟩
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    refine Subtype.ext (funext fun p => ?_)
    simp only [E', LinearMap.coe_restrict_apply, hE]
    split_ifs <;> rfl
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨⟨_, hW.2.1 u.2⟩, Subtype.ext ?_, rfl⟩
    have hu' : E u.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hu)
    change E (mulY f (l + 1) f.natDegree u.1) = 0
    rw [hEY, hu', map_zero]
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨⟨_, hW.2.1 (E' u).2⟩, ⟨⟨_, hW.2.1 u.2⟩, Subtype.ext (hEY u.1)⟩, rfl⟩
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    change topCoeff (l + 1) f.natDegree (E u.1) = 0
    unfold topCoeff
    split
    · simp [hE]
    · rfl
  · refine ⟨f.natDegree, LinearMap.ext fun q => ?_⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective S q
    rw [← Submodule.mapQ_pow, Submodule.mapQ_apply, LinearMap.zero_apply]
    rw [show ((mulY f (l + 1) f.natDegree).restrict hW.2.1 ^ f.natDegree) u = 0 from
      Subtype.ext (by
      rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply, mulY_pow_eq_zero h]
      rfl), Submodule.Quotient.mk_zero]
  intro hbot
  -- otherwise every power of `x` lies in the ideal
  have hstep : ∀ k, LinearMap.range (mulX (l + 1) f.natDegree ^ (k + 1)) ≤ W →
      LinearMap.range (mulX (l + 1) f.natDegree ^ k) ≤ W := by
    rintro k hk _ ⟨u, rfl⟩
    set v := (mulX (l + 1) f.natDegree ^ k) u
    have hxv : mulX (l + 1) f.natDegree v ∈ W := hk ⟨u, by rw [pow_succ', Module.End.mul_apply]⟩
    have hEx : E (mulX (l + 1) f.natDegree v) = mulX (l + 1) f.natDegree v := funext fun p => by
      rw [hE]
      split
      · next hp =>
        rw [mulX, LinearMap.pi_apply, dif_neg (by omega), LinearMap.zero_apply]
      · rfl
    have hmem : S.mkQ (E' ⟨_, hxv⟩) = 0 := by
      have : S.mkQ (E' ⟨_, hxv⟩) ∈ (LinearMap.range E').map S.mkQ := ⟨_, ⟨_, rfl⟩, rfl⟩
      rwa [hbot, Submodule.mem_bot] at this
    obtain ⟨w, hw, hwv⟩ := (Submodule.Quotient.mk_eq_zero S).1 hmem
    have hker : v - w ∈ LinearMap.ker (mulX (l + 1) f.natDegree) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact (hwv.trans hEx).symm
    rw [← sub_add_cancel v w]
    refine W.add_mem ?_ hw
    exact range_mulX_pow_le_of_finrank (Submodule.map_le_iff_le_comap.2 hW.1) hW.2.2.ge
      (ker_mulX_eq_range_pow l f.natDegree ▸ hker)
  have htop : LinearMap.range (mulX (l + 1) f.natDegree ^ 0) ≤ W :=
    Nat.decreasingInduction
      (motive := fun k _ => LinearMap.range (mulX (l + 1) f.natDegree ^ k) ≤ W)
      (fun k _ => hstep k)
      (range_mulX_pow_le_of_finrank (Submodule.map_le_iff_le_comap.2 hW.1) hW.2.2.ge)
      (Nat.zero_le l)
  rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, top_le_iff] at htop
  have h1 := hW.2.2
  rw [htop, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h1
  omega

/-- The series of `y ^ n` has nothing in positive colength. -/
theorem subspaceSum_idealSubspaces_eq_zero (hf : f.Monic) (h : ∀ i < f.natDegree, f.coeff i = 0)
    {l : ℕ} (hl : 0 < l) :
    subspaceSum (idealSubspaces f l) (idealValue (fun _ a η => omega a η) f (l + 1)) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rcases eq_or_ne v 0 with hv | hv
  · rw [hv, smul_zero]
  set S := idealSubspaces f l ∩ idealValue (fun _ a η => omega a η) f (l + 1) ⁻¹' {v}
  suffices hchi : subspaceChi S = 0 by rw [hchi, zero_smul]
  by_cases hS : IsConstructible (subspaceCoord '' S)
  · have hmap : ∀ (t : ℂˣ) (W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)),
        W.map (coordScale (fun p => ((p.1 : ℕ) : ℤ)) (t : ℂ)) =
          W.map (scaleX (l + 1) f.natDegree t).toLinearMap := fun t W => by
      congr 1
    rw [subspaceChi_eq_fixed (fun p => ((p.1 : ℕ) : ℤ)) hS fun t ht W hW => ?_,
      show {W ∈ S | ∀ t : ℂ, t ≠ 0 → W.map (LinearMap.pi fun p => t ^ ((p.1 : ℕ) : ℤ) •
        LinearMap.proj p) = W} = ∅ from ?_]
    · rw [subspaceChi, image_empty, chi_empty]
    · refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro W ⟨⟨hW, hWv⟩, hfix⟩
      exact hv ((show _ = v from hWv).symm.trans (idealValue_eq_zero_of_fixed hf h hl hW hfix))
    · obtain ⟨h1, h2⟩ := scaleX_mem_idealSubspaces hf h hW.1 (Units.mk0 t ht)
      change W.map (coordScale _ ((Units.mk0 t ht : ℂˣ) : ℂ)) ∈ S
      rw [hmap]
      exact ⟨h1, h2.trans hW.2⟩
  · unfold IsConstructible at hS
    rw [subspaceChi, chi, integral, dif_neg hS]

/-- In colength zero the pair is a string whose end the covector sees. -/
theorem subspaceSum_idealSubspaces_zero (hf : f.Monic) (h : ∀ i < f.natDegree, f.coeff i = 0) :
    subspaceSum (idealSubspaces f 0) (idealValue (fun _ a η => omega a η) f 1) =
      complete ℤ f.natDegree := by
  classical
  set n := f.natDegree with hn
  have hmx : mulX 1 n = 0 := LinearMap.ext fun v => funext fun p => by
    simp [mulX]
  have hmem : (⊤ : Submodule ℂ (Fin 1 × Fin n → ℂ)) ∈ idealSubspaces f 0 :=
    ⟨le_top, le_top, by simp [finrank_top]⟩
  have hset : idealSubspaces f 0 = {⊤} := eq_singleton_iff_unique_mem.2 ⟨hmem, fun W hW => by
    refine Submodule.eq_top_of_finrank_eq ?_
    have := hW.2.2
    simp only [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at this ⊢
    omega⟩
  have hsum : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (W : Submodule ℂ (ι → ℂ))
      (φ : Submodule ℂ (ι → ℂ) → MvPolynomial ℕ ℤ), subspaceSum {W} φ = φ W := fun W φ => by
    rw [subspaceSum, finsum_eq_single _ (φ W) fun v hv => by
      rw [show {W} ∩ φ ⁻¹' {v} = ∅ by
        rw [singleton_inter_eq_empty]; exact fun e => hv e.symm,
        subspaceChi, image_empty, chi_empty, zero_smul],
      singleton_inter_of_mem (show W ∈ φ ⁻¹' {φ W} from rfl), subspaceChi, image_singleton,
      chi_singleton, one_smul]
  rw [hset, hsum, idealValue_omega hmem.2.1 (shifted_le_comap_mulY hf hmem.2.1)]
  have hbot : shifted 1 n (⊤ : Submodule ℂ (Fin 1 × Fin n → ℂ)) = ⊥ := by
    simp [shifted, hmx]
  rw [← omega_conj (Submodule.quotEquivOfEqBot _ hbot ≪≫ₗ Submodule.topEquiv)]
  have hstable : {U : Submodule ℂ (Fin 1 × Fin n → ℂ) | U ≤ U.comap (mulY f 1 n) ∧
      U ≤ LinearMap.ker (topCoeff 1 n)} = {⊥} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨bot_le, bot_le⟩, fun U hU => ?_⟩
    rw [Submodule.eq_bot_iff]
    have key : ∀ k, ∀ u ∈ U, ∀ p : Fin 1 × Fin n, (p.2 : ℕ) + k + 1 = n → u p = 0 := by
      intro k
      induction k with
      | zero =>
        intro u hu p hp
        have := LinearMap.mem_ker.1 (hU.2 hu)
        rw [topCoeff, dif_pos ⟨one_pos, by omega⟩, LinearMap.proj_apply] at this
        rwa [show p = (⟨0, one_pos⟩, ⟨n - 1, by omega⟩) from
          Prod.ext (Subsingleton.elim _ _) (Fin.ext (by simp only; omega))]
      | succ k ih =>
        intro u hu p hp
        have := ih _ (hU.1 hu) (p.1, ⟨p.2 + 1, by omega⟩) (by simp only; omega)
        rw [mulY_apply_of_pow h, dif_pos (Nat.succ_pos _)] at this
        exact this
    exact fun u hu => funext fun p => key (n - 1 - p.2) u hu p (by have := p.2.isLt; omega)
  refine (omega_eq_subspaceSum_self (mulY f 1 n) (topCoeff 1 n)).trans ?_
  rw [hstable, hsum, omegaTerm, dif_pos bot_le, finrank_bot, pow_zero, one_mul,
    blockProd_of_subsingleton, one_mul,
    blockProd_of_linearEquiv (fun k => complete ℤ k) (a := mulY f 1 n)
      (Submodule.quotEquivOfEqBot _ rfl).symm fun v => rfl]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have : IsEmpty (Fin n) := h0 ▸ Fin.isEmpty'
    rw [blockProd_of_subsingleton, show f.natDegree = 0 from hn ▸ h0, Nat.cast_zero]
    simp [complete]
  · refine blockProd_string (fun k => complete ℤ k)
      ((Pi.basisFun ℂ (Fin 1 × Fin n)).reindex (Equiv.uniqueProd (Fin n) (Fin 1))) h0 fun i => ?_
    funext p
    rw [mulY_apply_of_pow h]
    have hb : ∀ (j : Fin n) (q : Fin 1 × Fin n),
        ((Pi.basisFun ℂ (Fin 1 × Fin n)).reindex (Equiv.uniqueProd (Fin n) (Fin 1))) j q =
          if (q.2 : ℕ) = j then 1 else 0 := fun j q => by
      simp [Pi.single_apply, Prod.ext_iff, Fin.ext_iff, Subsingleton.elim q.1 0]
    have := i.isLt
    have := p.2.isLt
    have := hn
    by_cases hi : (i : ℕ) + 1 < n
    · rw [dif_pos hi, hb]
      by_cases hp : 0 < (p.2 : ℕ)
      · rw [dif_pos hp, hb]
        simp only
        split_ifs <;> first | rfl | omega
      · rw [dif_neg hp, if_neg (by simp only; omega)]
    · rw [dif_neg hi, Pi.zero_apply]
      by_cases hp : 0 < (p.2 : ℕ)
      · rw [dif_pos hp, hb, if_neg (by simp only; omega)]
      · rw [dif_neg hp]

/-- The series of a power of a linear polynomial is the complete function of the exponent. -/
theorem symSeries_linear_pow (a : ℕ) (c : ℂ) :
    symSeries ((Polynomial.X - Polynomial.C (PowerSeries.C c)) ^ a) =
      PowerSeries.C (complete ℤ a) := by
  rw [← X_pow_comp, symSeries_comp _ (monic_X_pow a)]
  have hd : (X ^ a : Polynomial (PowerSeries ℂ)).natDegree = a := natDegree_X_pow a
  have h : ∀ i < (X ^ a : Polynomial (PowerSeries ℂ)).natDegree,
      (X ^ a : Polynomial (PowerSeries ℂ)).coeff i = 0 := fun i hi => by
    rw [coeff_X_pow, if_neg (by omega)]
  refine PowerSeries.ext fun l => ?_
  rw [symSeries, orbitSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  split
  · next hl =>
    subst hl
    rw [subspaceSum_idealSubspaces_zero (monic_X_pow a) h, hd]
  · next hl => exact subspaceSum_idealSubspaces_eq_zero (monic_X_pow a) h (Nat.pos_of_ne_zero hl)

end SkeinStructure.PlaneCurve

end
