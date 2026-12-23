import Canon.Lemmas.Subfactor.ConditionalExpectation
import Canon.Lemmas.VonNeumann.DirectedSup
import Canon.Lemmas.VonNeumann.NormalHom.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The normal expectation of a zigzag

Let `N ≤ M` on `H`, let `M` act normally by `π` on `K`, let `V : H → K` intertwine the action of
`N` and compress `M` into `N`, and let `W : K → H` satisfy `W ∘ π x ∘ V = x`. Then `V⋆ V` is an
invertible element of the centre of `N`, and normalising `x ↦ V⋆ π(x) V` by it gives a normal
conditional expectation of `M` onto `N` with the complete inequality of Pimsner and Popa. No
algebra is assumed to be a factor.

## Main results

* `Subfactor.IsExpectation.isNormalOn_of_isNormalMap`: an expectation continuous on bounded sets
  preserves suprema.
* `Subfactor.exists_normal_expectation_of_zigzag`: the expectation and its inequality.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Subfactor

open VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H}

/-- An expectation that is continuous on bounded sets for the weak operator topology is normal. -/
theorem IsExpectation.isNormalOn_of_isNormalMap {E : (H →L[ℂ] H) → H →L[ℂ] H}
    (hE : IsExpectation N M E) (h : IsNormalMap fun x : M.toStarSubalgebra => E x) :
    IsNormalOn M E := by
  intro s hs hne hdir x hx
  obtain ⟨p₀, hp₀⟩ := hne
  have hxM : x ∈ M := mem_of_isLUB M hs ⟨p₀, hp₀⟩ hdir hx
  have hmono : ∀ a ∈ M, ∀ b ∈ M, a ≤ b → E a ≤ E b := fun a ha b hb hab => by
    rw [← sub_nonneg, ← hE.map_sub hb ha]
    exact hE.map_nonneg (sub_mem hb ha) (sub_nonneg.2 hab)
  refine ⟨?_, fun u hu => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hmono p (hs hp) x hxM (hx.1 hp)
  have : Nonempty s := ⟨⟨p₀, hp₀⟩⟩
  have : IsDirected s (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a a.2 b b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  let f : M.toStarSubalgebra →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun a => E a
      map_add' := fun a b => hE.map_add a.2 b.2
      map_smul' := fun c a => hE.map_smul c a.2 }
  let g : s → M.toStarSubalgebra := fun p => ⟨p, hs p.2⟩
  have hlim := tendsto_apply_of_isLUB ⟨p₀, hp₀⟩ hdir hx
  have hbd : ∀ᶠ p : s in atTop, ‖(g p : H →L[ℂ] H)‖ ≤ ‖p₀‖ + ‖x - p₀‖ := by
    filter_upwards [Ici_mem_atTop (⟨p₀, hp₀⟩ : s)] with p hp
    have h0 : 0 ≤ (p : H →L[ℂ] H) - p₀ := sub_nonneg.2 hp
    have h1 : ‖(p : H →L[ℂ] H) - p₀‖ ≤ ‖x - p₀‖ :=
      CStarAlgebra.norm_le_norm_of_nonneg_of_le h0 (sub_le_sub_right (hx.1 p.2) p₀)
    calc ‖(g p : H →L[ℂ] H)‖ = ‖p₀ + ((p : H →L[ℂ] H) - p₀)‖ := by simp [g]
      _ ≤ ‖p₀‖ + ‖(p : H →L[ℂ] H) - p₀‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hwot : Tendsto (fun p => toWOT (g p)) atTop (𝓝 (toWOT (⟨x, hxM⟩ : M.toStarSubalgebra))) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.2 fun v w =>
      tendsto_const_nhds.inner (hlim v)
  have key := IsNormalMap.tendsto f h hbd hwot
  have hsym : ∀ᶠ p : s in atTop, (u - E p).IsPositive := Eventually.of_forall fun p =>
    (ContinuousLinearMap.nonneg_iff_isPositive _).1 (sub_nonneg.2 (hu ⟨p, p.2, rfl⟩))
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have hvv : Tendsto (fun p : s => ⟪v, (u - E p) v⟫_ℂ) atTop (𝓝 ⟪v, (u - E x) v⟫_ℂ) := by
    simp only [sub_apply, inner_sub_right]
    exact tendsto_const_nhds.sub (key v v)
  have h0 : 0 ≤ (⟪v, (u - E x) v⟫_ℂ).re := ge_of_tendsto
    ((Complex.continuous_re.tendsto _).comp hvv) (hsym.mono fun p hp => hp.re_inner_nonneg_right v)
  have him : (⟪v, (u - E x) v⟫_ℂ).im = 0 := tendsto_nhds_unique
    ((Complex.continuous_im.tendsto _).comp hvv)
    (tendsto_const_nhds.congr' (hsym.mono fun p hp =>
      (hp.inner_nonneg_right v |> Complex.nonneg_iff.1).2))
  have hre : ⟪v, (u - E x) v⟫_ℂ = ((⟪v, (u - E x) v⟫_ℂ).re : ℂ) :=
    Complex.ext (by simp) (by simpa using him)
  rw [← inner_conj_symm, hre]
  simp only [Complex.conj_ofReal, RCLike.re_to_complex, Complex.ofReal_re, true_and]
  exact h0

/-- **A zigzag gives a normal expectation** with
`‖∑ xᵢ vᵢ‖² ≤ C ∑ ⟪vᵢ, E (xᵢ⋆ xⱼ) vⱼ⟫`. -/
theorem exists_normal_expectation_of_zigzag (hNM : N ≤ M)
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (hπ : IsNormalMap fun x => π x)
    (V : H →L[ℂ] K) (W : K →L[ℂ] H)
    (hVN : ∀ (a : H →L[ℂ] H) (ha : a ∈ N), π ⟨a, hNM ha⟩ ∘L V = V ∘L a)
    (hVM : ∀ x, ContinuousLinearMap.adjoint V ∘L π x ∘L V ∈ N)
    (hzig : ∀ x, W ∘L π x ∘L V = (x : H →L[ℂ] H)) :
    ∃ (E : (H →L[ℂ] H) → H →L[ℂ] H) (C : ℝ), IsExpectation N M E ∧
      IsNormalMap (fun x : M.toStarSubalgebra => E x) ∧ IsNormalOn M E ∧ 0 < C ∧
      ∀ (n : ℕ) (x : Fin n → H →L[ℂ] H), (∀ i, x i ∈ M) → ∀ v : Fin n → H,
        ‖∑ i, x i (v i)‖ ^ 2 ≤
          C * (∑ i, ∑ j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ).re := by
  classical
  set d := ContinuousLinearMap.adjoint V ∘L V with hd
  have hd1 : d = ContinuousLinearMap.adjoint V ∘L π 1 ∘L V := by rw [map_one]; rfl
  have hdN : d ∈ N := hd1 ▸ hVM 1
  have hNV : ∀ (a : H →L[ℂ] H) (ha : a ∈ N),
      ContinuousLinearMap.adjoint V ∘L π ⟨a, hNM ha⟩ = a ∘L ContinuousLinearMap.adjoint V := by
    intro a ha
    have h := congrArg ContinuousLinearMap.adjoint (hVN (star a) (star_mem ha))
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint (star a),
      star_star, ← map_star] at h
    refine Eq.trans ?_ h
    congr 2
    exact Subtype.ext (star_star a).symm
  have hdc : ∀ a ∈ N, Commute a d := fun a ha => by
    show a ∘L (ContinuousLinearMap.adjoint V ∘L V) = (ContinuousLinearMap.adjoint V ∘L V) ∘L a
    rw [← ContinuousLinearMap.comp_assoc, ← hNV a ha, ContinuousLinearMap.comp_assoc, hVN a ha,
      ← ContinuousLinearMap.comp_assoc]
  have hd0 : 0 ≤ d := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact ContinuousLinearMap.isPositive_adjoint_comp_self V
  -- `d` is bounded below
  have hWV : ∀ v, W (V v) = v := fun v => by
    simpa using congrArg (fun T : H →L[ℂ] H => T v) (hzig 1)
  have hle : (((‖W‖ + 1) ^ 2)⁻¹ : ℝ) • (1 : H →L[ℂ] H) ≤ d := by
    rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_iff_complex]
    intro v
    have hin : ⟪(d - (((‖W‖ + 1) ^ 2)⁻¹ : ℝ) • (1 : H →L[ℂ] H)) v, v⟫_ℂ =
        ((‖V v‖ ^ 2 - ((‖W‖ + 1) ^ 2)⁻¹ * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, hd,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, ← Complex.coe_smul,
        inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      simp
    have hb : ((‖W‖ + 1) ^ 2)⁻¹ * ‖v‖ ^ 2 ≤ ‖V v‖ ^ 2 := by
      have h1 : ‖v‖ ≤ (‖W‖ + 1) * ‖V v‖ := by
        nlinarith [W.le_opNorm (V v), hWV v, congrArg (‖·‖) (hWV v), norm_nonneg (V v)]
      rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hin]
    simp only [Complex.ofReal_re, RCLike.re_to_complex, true_and]
    exact sub_nonneg.2 hb
  have hone : IsStrictlyPositive ((((‖W‖ + 1) ^ 2)⁻¹ : ℝ) • (1 : H →L[ℂ] H)) := by
    refine IsStrictlyPositive.iff_of_unital.2 ⟨smul_nonneg (by positivity) zero_le_one, ?_⟩
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 (by positivity)))).map _
  obtain ⟨du, hdu⟩ : IsUnit d := (hone.of_le hle).isUnit
  set e : H →L[ℂ] H := ↑du⁻¹ with he
  have hde : d * e = 1 := by rw [← hdu]; exact du.mul_inv
  have hed : e * d = 1 := by rw [← hdu]; exact du.inv_mul
  have hec : ∀ a : H →L[ℂ] H, Commute a d → Commute a e := fun a ha =>
    (hdu ▸ ha : Commute a (du : H →L[ℂ] H)).units_inv_right
  have hesa : IsSelfAdjoint e := left_inv_eq_right_inv
    (by rw [← hd0.isSelfAdjoint.star_eq, ← star_mul, hde, star_one] : star e * d = 1) hde
  have he0 : 0 ≤ e := by
    have h := hesa.conjugate_nonneg hd0
    rwa [mul_assoc, hde, mul_one] at h
  have hmemN : ∀ a : H →L[ℂ] H, (∀ g ∈ N.commutant, Commute g a) → a ∈ N := fun a h => by
    rw [← N.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    exact fun g hg => (h g hg).eq
  set t := CFC.sqrt e with ht
  have htt : t * t = e := CFC.sqrt_mul_sqrt_self e he0
  have htsa : star t = t := (CFC.sqrt_nonneg e).isSelfAdjoint.star_eq
  have htc : ∀ a : H →L[ℂ] H, Commute a d → Commute a t := fun a ha =>
    ((hec a ha).symm.cfcₙ_nnreal _).symm
  have hdtc : Commute d t := htc d (Commute.refl d)
  have htN : t ∈ N := hmemN t fun g hg =>
    htc g (VonNeumannAlgebra.mem_commutant_iff.1 hg d hdN).symm
  set s := d * t with hs
  have hsN : s ∈ N := mul_mem hdN htN
  have hsc : ∀ a ∈ N, Commute a s := fun a ha => (hdc a ha).mul_right (htc a (hdc a ha))
  have hssa : star s = s := by rw [hs, star_mul, htsa, hd0.isSelfAdjoint.star_eq, hdtc.eq]
  have hts : t * s = 1 := by
    rw [hs, ← mul_assoc, ← hdtc.eq, mul_assoc, htt, hde]
  -- the normalised compression
  set U := V ∘L t with hU
  have hUU : ContinuousLinearMap.adjoint U ∘L U = 1 := by
    rw [hU, ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint t, htsa,
      ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc
      (ContinuousLinearMap.adjoint V)]
    show t * (d * t) = 1
    rw [← hs, hts]
  have hU1 : ‖U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    have h := congrArg (fun T : H →L[ℂ] H => ⟪v, T v⟫_ℂ) hUU
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, one_apply_eq_self] at h
    rw [one_mul]
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h))
  have hUN : ∀ (a : H →L[ℂ] H) (ha : a ∈ N), π ⟨a, hNM ha⟩ ∘L U = U ∘L a := fun a ha => by
    rw [hU, ← ContinuousLinearMap.comp_assoc, hVN a ha, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc]
    exact congrArg (V ∘L ·) (htc a (hdc a ha)).eq
  have hNU : ∀ (a : H →L[ℂ] H) (ha : a ∈ N),
      ContinuousLinearMap.adjoint U ∘L π ⟨a, hNM ha⟩ = a ∘L ContinuousLinearMap.adjoint U := by
    intro a ha
    rw [hU, ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint t, htsa,
      ContinuousLinearMap.comp_assoc, hNV a ha, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc]
    exact congrArg (· ∘L ContinuousLinearMap.adjoint V) (htc a (hdc a ha)).eq.symm
  let Φ : M.toStarSubalgebra → H →L[ℂ] H := fun x => ContinuousLinearMap.adjoint U ∘L π x ∘L U
  have hΦ : ∀ x, Φ x = t * (ContinuousLinearMap.adjoint V ∘L π x ∘L V) * t := fun x => by
    simp only [Φ, hU, ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint t,
      htsa, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  let E : (H →L[ℂ] H) → H →L[ℂ] H := fun x => if h : x ∈ M then Φ ⟨x, h⟩ else 0
  have hEx : ∀ x (h : x ∈ M), E x = Φ ⟨x, h⟩ := fun x h => dif_pos h
  have hEN : ∀ x ∈ M, E x ∈ N := fun x hx => by
    rw [hEx x hx, hΦ]
    exact mul_mem (mul_mem htN (hVM _)) htN
  have hpos : ∀ x (h : x ∈ M), 0 ≤ x → 0 ≤ E x := fun x hx h0 => by
    rw [hEx x hx, ContinuousLinearMap.nonneg_iff_isPositive]
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ M, star y * y = x := by
      refine ⟨CFC.sqrt x, ?_, ?_⟩
      · rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
        intro g hg
        exact ((Commute.cfcₙ_nnreal (VonNeumannAlgebra.mem_commutant_iff.mp hg x hx) _)).symm
      · rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg x)).star_eq]
        exact CFC.sqrt_mul_sqrt_self x h0
    have h : 0 ≤ π ⟨star y * y, hx⟩ := by
      rw [show (⟨star y * y, hx⟩ : M.toStarSubalgebra) = star ⟨y, hy⟩ * ⟨y, hy⟩ from rfl,
        map_mul, map_star]
      exact star_mul_self_nonneg _
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp h).adjoint_conj U
  have hE : IsExpectation N M E := by
    refine ⟨hNM, hEN, fun x hx y hy => ?_, fun c x hx => ?_, fun x hx => hpos x hx,
      fun a ha x hx b hb => ?_, fun a ha => ?_⟩
    · rw [hEx x hx, hEx y hy, hEx _ (add_mem hx hy)]
      show _ ∘L π (⟨x, hx⟩ + ⟨y, hy⟩) ∘L _ = _
      rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    · rw [hEx x hx, hEx _ (M.toStarSubalgebra.smul_mem hx c)]
      show _ ∘L π (c • ⟨x, hx⟩) ∘L _ = _
      rw [map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    · rw [hEx x hx, hEx _ (mul_mem (mul_mem (hNM ha) hx) (hNM hb))]
      show _ ∘L π (⟨a, hNM ha⟩ * ⟨x, hx⟩ * ⟨b, hNM hb⟩) ∘L _ = _
      simp only [map_mul, ContinuousLinearMap.mul_def, Φ, ContinuousLinearMap.comp_assoc, hUN b hb]
      rw [← ContinuousLinearMap.comp_assoc, hNU a ha]
      simp only [ContinuousLinearMap.comp_assoc]
    · rw [hEx a (hNM ha)]
      show _ ∘L π ⟨a, hNM ha⟩ ∘L _ = a
      rw [hUN a ha, ← ContinuousLinearMap.comp_assoc, hUU]
      rfl
  have hnormal : IsNormalMap fun x : M.toStarSubalgebra => E x := by
    have h : IsNormalMap Φ := hπ.compress U hU1
    refine (funext fun x => ?_ : (fun x : M.toStarSubalgebra => E x) = Φ) ▸ h
    exact hEx x x.2
  refine ⟨E, ((‖W‖ + 1) * (‖s‖ + 1)) ^ 2, hE, hnormal, hE.isNormalOn_of_isNormalMap hnormal,
    by positivity, fun n x hx v => ?_⟩
  -- the vectors `∑ π(xᵢ) U uᵢ`
  let Ψ : (Fin n → H) → K := fun u => ∑ i, π ⟨x i, hx i⟩ (U (u i))
  have hform : ∀ u, ((‖Ψ u‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, ⟪u i, E (star (x i) * x j) (u j)⟫_ℂ := by
    intro u
    rw [Complex.ofReal_pow]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Ψ u)).symm.trans ?_
    simp only [Ψ, inner_sum, sum_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hEx _ (mul_mem (star_mem (hx i)) (hx j))]
    simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [show (⟨star (x i) * x j, mul_mem (star_mem (hx i)) (hx j)⟩ : M.toStarSubalgebra) =
      star ⟨x i, hx i⟩ * ⟨x j, hx j⟩ from rfl, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  -- the factor `s`
  set w := CFC.sqrt ((‖s‖ ^ 2 : ℝ) • (1 : H →L[ℂ] H) - star s * s) with hw
  have hw0 : (0 : H →L[ℂ] H) ≤ (‖s‖ ^ 2 : ℝ) • (1 : H →L[ℂ] H) - star s * s := by
    rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
    exact CStarAlgebra.star_mul_le_algebraMap_norm_sq
  have hwsa : star w = w := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hwc : ∀ a ∈ N, Commute a w := fun a ha => by
    refine (Commute.cfcₙ_nnreal (Commute.sub_left (Commute.smul_left (Commute.one_left a) _) ?_)
      _).symm
    rw [hssa]
    exact (hsc a ha).symm.mul_left (hsc a ha).symm
  have hbound : ‖Ψ (fun i => s (v i))‖ ^ 2 ≤ ‖s‖ ^ 2 * ‖Ψ v‖ ^ 2 := by
    have hsum : ((‖Ψ (fun i => s (v i))‖ ^ 2 : ℝ) : ℂ) + ((‖Ψ (fun i => w (v i))‖ ^ 2 : ℝ) : ℂ) =
        ((‖s‖ ^ 2 * ‖Ψ v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, hform, hform, hform, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have key : ∀ (T : H →L[ℂ] H), star T = T → (∀ a ∈ N, Commute a T) →
          ⟪T (v i), E (star (x i) * x j) (T (v j))⟫_ℂ =
            ⟪v i, E (star (x i) * x j) ((star T * T) (v j))⟫_ℂ := fun T hT hTc => by
        have hc := DFunLike.congr_fun (hTc _ (hEN _ (mul_mem (star_mem (hx i)) (hx j)))).eq
          (T (v j))
        simp only [mul_apply_eq_comp] at hc
        rw [hT, mul_apply_eq_comp, hc, ← ContinuousLinearMap.adjoint_inner_right T,
          ← ContinuousLinearMap.star_eq_adjoint, hT]
      rw [key s hssa hsc, key w hwsa hwc, ← inner_add_right, ← map_add, ← add_apply,
        show star w * w = w * w by rw [hwsa], CFC.sqrt_mul_sqrt_self _ hw0, add_sub_cancel,
        smul_apply, one_apply_eq_self, ← Complex.coe_smul, map_smul, inner_smul_right]
    have h := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.ofReal_re] at h
    nlinarith [sq_nonneg ‖Ψ (fun i => w (v i))‖]
  have hsum : ∑ i, x i (v i) = W (Ψ fun i => s (v i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := DFunLike.congr_fun (hzig ⟨x i, hx i⟩) (v i)
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [← h]
    refine congrArg (fun z => W (π _ (V z))) ?_
    show v i = (t * s) (v i)
    rw [hts, one_apply_eq_self]
  have hnorm : (∑ i, ∑ j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ).re = ‖Ψ v‖ ^ 2 := by
    rw [← hform, Complex.ofReal_re]
  rw [hsum, hnorm]
  calc ‖W (Ψ fun i => s (v i))‖ ^ 2 ≤ (‖W‖ * ‖Ψ fun i => s (v i)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (W.le_opNorm _) 2
    _ ≤ ‖W‖ ^ 2 * (‖s‖ ^ 2 * ‖Ψ v‖ ^ 2) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ ≤ _ := by
        rw [← mul_assoc, ← mul_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _)
        nlinarith [norm_nonneg W, norm_nonneg s]

end Subfactor
