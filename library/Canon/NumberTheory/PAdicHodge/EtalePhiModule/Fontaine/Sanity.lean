import Canon.Lemmas.ComplementaryLemmas.PhiGamma.FractionsTopology
import Canon.NumberTheory.PAdicHodge.EtalePhiModule.Fontaine
import Mathlib.RingTheory.AdicCompletion.Completeness

open TensorProduct

noncomputable section

namespace PreTilt.LaurentSeriesEmbedding

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Fact (¬IsUnit (p : O))] {k : Type*}
  [Field k] [CharP k p] [PerfectRing k p] {j : k →+* ModP O p} {π : PreTilt O p}
  {πhat : WittVector p (PreTilt O p)} (J : LaurentSeriesEmbedding p j π πhat)

/-- `A_K` contains an inverse of `π̂` (the image of `X⁻¹`): `A_K` is not `A_K^+ = j(W(k)⟦X⟧)`. -/
theorem exists_mem_cohenRing_mul_eq_one :
    ∃ u ∈ J.cohenRing,
      u * WittVector.map (algebraMap (PreTilt O p) (FractionRing (PreTilt O p))) πhat = 1 := by
  refine ⟨J.toRingHom (algebraMap (LaurentSeries (WittVector p k)) _ (HahnSeries.single (-1) 1)),
    RingHom.mem_range.mpr ⟨_, rfl⟩, ?_⟩
  rw [← J.map_X, ← map_mul, ← map_mul, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
    HahnSeries.single_zero_one, map_one, map_one]

/-- The residue field `A_K/(p) ⊆ Frac R` of `A_K` contains `π_K⁻¹`, as `E_K = E_K^+[1/π_K]` does. -/
theorem exists_mem_cohenRing_constantCoeff_mul_eq_one :
    ∃ x ∈ J.cohenRing, WittVector.constantCoeff x *
      algebraMap (PreTilt O p) (FractionRing (PreTilt O p)) π = 1 := by
  obtain ⟨u, hu, h⟩ := J.exists_mem_cohenRing_mul_eq_one
  refine ⟨u, hu, ?_⟩
  have h2 : WittVector.constantCoeff
      (WittVector.map (algebraMap (PreTilt O p) (FractionRing (PreTilt O p))) πhat) =
      algebraMap (PreTilt O p) (FractionRing (PreTilt O p)) π := by
    rw [← J.constantCoeff_lift]
    simp only [WittVector.constantCoeff_apply, WittVector.map_coeff]
  have h3 := congrArg WittVector.constantCoeff h
  rwa [map_mul, map_one, h2] at h3

/-- Upper bound: `A_K` lies in the `p`-adic closure of `W(R)[1/π̂] ⊆ W(Frac R)`. In the source
`R[1/π_K] = Frac R`, so this closure is all of `W(Frac R)` and the bound does not exclude `A_K = ⊤`;
`cohenRing_residue_le` does. Each element of the completion is a Laurent series `X^{-m} F`
(`F ∈ W(k)⟦X⟧`) modulo `p^n`, and `j` sends `X⁻¹ ↦ u`, `W(k)⟦X⟧ → W(R)`. -/
theorem cohenRing_le_adicClosure (u : WittVector p (FractionRing (PreTilt O p)))
    (hu : u * WittVector.map (algebraMap (PreTilt O p) (FractionRing (PreTilt O p))) πhat = 1) :
    J.cohenRing ≤ (Subring.closure
      (Set.range (WittVector.map (algebraMap (PreTilt O p) (FractionRing (PreTilt O p)))) ∪
        {u})).adicClosure (Ideal.span {(p : WittVector p (FractionRing (PreTilt O p)))}) := by
  set S := Subring.closure
    (Set.range (WittVector.map (algebraMap (PreTilt O p) (FractionRing (PreTilt O p)))) ∪ {u})
  set ι := algebraMap (LaurentSeries (WittVector p k)) (AdicCompletion
    (Ideal.span {(p : LaurentSeries (WittVector p k))}) (LaurentSeries (WittVector p k)))
  have hinv : J.toRingHom (ι (HahnSeries.single (-1) 1)) = u := by
    have h1 : J.toRingHom (ι (HahnSeries.single (-1) 1)) *
        WittVector.map (algebraMap (PreTilt O p) (FractionRing (PreTilt O p))) πhat = 1 := by
      rw [← J.map_X, ← map_mul, ← map_mul, HahnSeries.single_mul_single, neg_add_cancel,
        mul_one, HahnSeries.single_zero_one, map_one, map_one]
    calc J.toRingHom (ι (HahnSeries.single (-1) 1))
        = J.toRingHom (ι (HahnSeries.single (-1) 1)) *
          (WittVector.map (algebraMap (PreTilt O p) (FractionRing (PreTilt O p))) πhat * u) := by
          rw [mul_comm _ u, hu, mul_one]
      _ = u := by rw [← mul_assoc, h1, one_mul]
  have hS : ∀ f : LaurentSeries (WittVector p k), J.toRingHom (ι f) ∈ S := by
    intro f
    set m := f.order.natAbs
    have hm : 0 ≤ (m : ℤ) + f.order := by omega
    have hf : f = HahnSeries.single (-1) 1 ^ m * HahnSeries.ofPowerSeries ℤ _
        (PowerSeries.X ^ ((m : ℤ) + f.order).toNat * f.powerSeriesPart) := by
      rw [map_mul, LaurentSeries.ofPowerSeries_powerSeriesPart, HahnSeries.ofPowerSeries_X_pow,
        Int.toNat_of_nonneg hm, ← mul_assoc, ← mul_assoc, HahnSeries.single_pow,
        HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_pow, mul_one, mul_one,
        nsmul_eq_mul, mul_neg_one]
      have : -(m : ℤ) + ((m : ℤ) + f.order) + -f.order = 0 := by ring
      rw [this, HahnSeries.single_zero_one, one_mul]
    rw [hf, map_mul, map_mul, map_pow, map_pow, hinv]
    refine S.mul_mem (S.pow_mem (Subring.subset_closure (Set.mem_union_right _ rfl)) m) ?_
    obtain ⟨w, hw⟩ := J.mem_range (PowerSeries.X ^ ((m : ℤ) + f.order).toNat * f.powerSeriesPart)
    rw [← hw]
    exact Subring.subset_closure (Set.mem_union_left _ ⟨w, rfl⟩)
  rintro _ ⟨x, rfl⟩ n
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  refine ⟨J.toRingHom (ι f), hS f, ?_⟩
  have hker : x - ι f ∈ (Ideal.span {(p : LaurentSeries (WittVector p k))}) ^ n •
      (⊤ : Submodule (LaurentSeries (WittVector p k)) (AdicCompletion
        (Ideal.span {(p : LaurentSeries (WittVector p k))}) (LaurentSeries (WittVector p k)))) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker,
      map_sub, sub_eq_zero, AdicCompletion.eval_apply, ← hf]
    rfl
  rw [← map_sub]
  refine Submodule.smul_induction_on hker (fun r hr y _ => ?_) (fun a b ha hb => ?_)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hr
    obtain ⟨a, rfl⟩ := hr
    rw [show (a * (p : LaurentSeries (WittVector p k)) ^ n) • y = ι (a * (p : _) ^ n) * y by
      ext m; exact Algebra.smul_def (a * (p : LaurentSeries (WittVector p k)) ^ n) (y.val m),
      map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast,
      Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  · rw [map_add]; exact Ideal.add_mem _ ha hb

/-- The residue `A_K/(p) ⊆ Frac R` of `A_K` lies in `E_K = E_K^+[1/π_K]`, `E_K^+ = θ_K(k⟦X⟧)`;
false for `A_K = W(Frac R)`, whose residue is `Frac R`.
Key step: on `W(k)⟦X⟧` the residue of `j` is `θ_K` of the reduction mod `p` (the two ring maps agree
on polynomials and differ by `π_K^N R` for every `N`, and `⋂_N π_K^N R = 0`). -/
theorem cohenRing_residue_le [IsDomain (PreTilt O p)] (hπ : IsNilpotent (PreTilt.coeff 0 π)) :
    J.cohenRing.map (WittVector.constantCoeff (p := p)) ≤
      Subring.closure
        (((PreTilt.normFieldTheta p j π hπ).range.map
            (algebraMap (PreTilt O p) (FractionRing (PreTilt O p))) : Set _) ∪
          {(algebraMap (PreTilt O p) (FractionRing (PreTilt O p)) π)⁻¹}) := by
  set a := algebraMap (PreTilt O p) (FractionRing (PreTilt O p))
  set θ := PreTilt.normFieldTheta p j π hπ
  set T := Subring.closure ((θ.range.map a : Set _) ∪ {(a π)⁻¹})
  set ι := algebraMap (LaurentSeries (WittVector p k)) (AdicCompletion
    (Ideal.span {(p : LaurentSeries (WittVector p k))}) (LaurentSeries (WittVector p k)))
  have ha : Function.Injective a := IsFractionRing.injective _ _
  have hθC (c : k) : θ (PowerSeries.C c) = PreTilt.residueFieldEmbedding p j c := by
    refine Perfection.ext fun n => ?_
    let _ : UniformSpace k := ⊥
    let _ : UniformSpace (ModP O p) := ⊥
    simp only [θ, PreTilt.normFieldTheta, PreTilt.powerSeriesEval, PowerSeries.coe_eval₂Hom]
    exact PowerSeries.eval₂_C _ _ _
  have hθX : θ PowerSeries.X = π := by
    refine Perfection.ext fun n => ?_
    let _ : UniformSpace k := ⊥
    let _ : UniformSpace (ModP O p) := ⊥
    simp only [θ, PreTilt.normFieldTheta, PreTilt.powerSeriesEval, PowerSeries.coe_eval₂Hom]
    exact PowerSeries.eval₂_X _ _
  set ψ₁ : PowerSeries (WittVector p k) →+* FractionRing (PreTilt O p) :=
    (WittVector.constantCoeff (p := p)).comp
      (J.toRingHom.comp (ι.comp (HahnSeries.ofPowerSeries ℤ (WittVector p k))))
  set ψ₂ : PowerSeries (WittVector p k) →+* FractionRing (PreTilt O p) :=
    a.comp (θ.comp (PowerSeries.map (WittVector.constantCoeff (p := p))))
  have hcc (w : WittVector p (PreTilt O p)) :
      WittVector.constantCoeff (WittVector.map a w) = a (WittVector.constantCoeff w) := by
    simp only [WittVector.constantCoeff_apply, WittVector.map_coeff]
  have hψ₁R (F : PowerSeries (WittVector p k)) : ∃ r, ψ₁ F = a r := by
    obtain ⟨w, hw⟩ := J.mem_range F
    exact ⟨WittVector.constantCoeff w, (congrArg WittVector.constantCoeff hw).symm.trans (hcc w)⟩
  have hpoly : ψ₁.comp Polynomial.coeToPowerSeries.ringHom =
      ψ₂.comp Polynomial.coeToPowerSeries.ringHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [ψ₁, ψ₂, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, HahnSeries.ofPowerSeries_C, PowerSeries.map_C, hθC]
      rw [J.map_C]
      simp only [WittVector.constantCoeff_apply, WittVector.map_coeff, RingHom.comp_apply]
      rfl
    · simp only [ψ₁, ψ₂, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, HahnSeries.ofPowerSeries_X, PowerSeries.map_X, hθX]
      rw [J.map_X, hcc, J.constantCoeff_lift]
  have hsep (d : PreTilt O p) (hd : ∀ N : ℕ, ∃ y, d = π ^ N * y) : d = 0 := by
    refine Perfection.ext fun n => ?_
    obtain ⟨m, hm⟩ : IsNilpotent (PreTilt.coeff n π) := IsNilpotent.of_pow (m := p ^ n) <|
      (Perfection.coeffMonoidHom_pow_p_pow_self π n).symm ▸ hπ
    obtain ⟨y, rfl⟩ := hd m
    change PreTilt.coeff n (π ^ m * y) = PreTilt.coeff n 0
    rw [map_mul, map_pow, hm, zero_mul, map_zero]
  have hψ : ψ₁ = ψ₂ := by
    refine RingHom.ext fun F => ?_
    obtain ⟨r₁, h₁⟩ := hψ₁R F
    have hd : ∀ N : ℕ, ∃ y, r₁ - θ (PowerSeries.map WittVector.constantCoeff F) = π ^ N * y := by
      intro N
      obtain ⟨G, hG⟩ :
          PowerSeries.X ^ N ∣ F - (PowerSeries.trunc N F : PowerSeries (WittVector p k)) := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro m hm
        rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hm, sub_self]
      obtain ⟨r₂, h₂⟩ := hψ₁R G
      refine ⟨r₂ - θ (PowerSeries.map WittVector.constantCoeff G), ha ?_⟩
      have hF :
          F = (PowerSeries.trunc N F : PowerSeries (WittVector p k)) + PowerSeries.X ^ N * G := by
        rw [← hG, add_sub_cancel]
      have e₁ := congrArg ψ₁ hF
      have e₂ := congrArg ψ₂ hF
      have hp := RingHom.congr_fun hpoly (PowerSeries.trunc N F)
      simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply] at hp
      rw [map_add, map_mul, map_pow] at e₁ e₂
      have hX₁ : ψ₁ PowerSeries.X = a π := by
        simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coe_X, ψ₂, PowerSeries.map_X, hθX] using
          RingHom.congr_fun hpoly Polynomial.X
      have hX₂ : ψ₂ PowerSeries.X = a π := by
        simp only [ψ₂, RingHom.comp_apply, PowerSeries.map_X, hθX]
      rw [hX₁] at e₁
      rw [hX₂] at e₂
      rw [map_sub, map_mul, map_pow, map_sub, ← h₂, ← h₁, e₁]
      have : a (θ (PowerSeries.map WittVector.constantCoeff F)) = ψ₂ F := rfl
      have h' : a (θ (PowerSeries.map WittVector.constantCoeff G)) = ψ₂ G := rfl
      rw [this, h', e₂, hp]
      ring
    have h0 := hsep _ hd
    rw [sub_eq_zero] at h0
    rw [h₁, h0]
    rfl
  have hinv : WittVector.constantCoeff (J.toRingHom (ι (HahnSeries.single (-1) 1))) = (a π)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have h1 : J.toRingHom (ι (HahnSeries.single (-1) 1)) *
        WittVector.map a πhat = 1 := by
      rw [← J.map_X, ← map_mul, ← map_mul, HahnSeries.single_mul_single, neg_add_cancel,
        mul_one, HahnSeries.single_zero_one, map_one, map_one]
    have h3 := congrArg WittVector.constantCoeff h1
    rwa [map_mul, map_one WittVector.constantCoeff, hcc, J.constantCoeff_lift] at h3
  have hL (f : LaurentSeries (WittVector p k)) :
      WittVector.constantCoeff (J.toRingHom (ι f)) ∈ T := by
    set m := f.order.natAbs
    have hm : 0 ≤ (m : ℤ) + f.order := by omega
    have hf : f = HahnSeries.single (-1) 1 ^ m * HahnSeries.ofPowerSeries ℤ _
        (PowerSeries.X ^ ((m : ℤ) + f.order).toNat * f.powerSeriesPart) := by
      rw [map_mul, LaurentSeries.ofPowerSeries_powerSeriesPart, HahnSeries.ofPowerSeries_X_pow,
        Int.toNat_of_nonneg hm, ← mul_assoc, ← mul_assoc, HahnSeries.single_pow,
        HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_pow, mul_one, mul_one,
        nsmul_eq_mul, mul_neg_one]
      have : -(m : ℤ) + ((m : ℤ) + f.order) + -f.order = 0 := by ring
      rw [this, HahnSeries.single_zero_one, one_mul]
    rw [hf, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hinv]
    refine T.mul_mem (T.pow_mem (Subring.subset_closure (Set.mem_union_right _ rfl)) m) ?_
    have := RingHom.congr_fun hψ (PowerSeries.X ^ ((m : ℤ) + f.order).toNat * f.powerSeriesPart)
    simp only [ψ₁, ψ₂, RingHom.comp_apply] at this
    rw [this]
    exact Subring.subset_closure (Set.mem_union_left _ ⟨_, ⟨_, rfl⟩, rfl⟩)
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (x.val 1)
  have hker : x - ι f ∈ (Ideal.span {(p : LaurentSeries (WittVector p k))}) ^ 1 •
      (⊤ : Submodule (LaurentSeries (WittVector p k)) (AdicCompletion
        (Ideal.span {(p : LaurentSeries (WittVector p k))}) (LaurentSeries (WittVector p k)))) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker,
      map_sub, sub_eq_zero, AdicCompletion.eval_apply, ← hf]
    rfl
  have hp0 : (p : FractionRing (PreTilt O p)) = 0 := by
    rw [← map_natCast a, CharP.cast_eq_zero, map_zero]
  have hmem : J.toRingHom (x - ι f) ∈ RingHom.ker (WittVector.constantCoeff (p := p)) := by
    refine Submodule.smul_induction_on hker (fun r hr y _ => ?_) (fun a b ha hb => ?_)
    · rw [pow_one, Ideal.mem_span_singleton'] at hr
      obtain ⟨c, rfl⟩ := hr
      rw [show (c * (p : LaurentSeries (WittVector p k))) • y = ι (c * (p : _)) * y by
        ext m; exact Algebra.smul_def (c * (p : LaurentSeries (WittVector p k))) (y.val m),
        RingHom.mem_ker]
      simp only [map_mul, map_natCast, hp0, mul_zero, zero_mul]
    · rw [map_add]; exact Ideal.add_mem _ ha hb
  rw [RingHom.mem_ker, map_sub, map_sub, sub_eq_zero] at hmem
  change WittVector.constantCoeff (J.toRingHom x) ∈ T
  rw [hmem]
  exact hL f

end PreTilt.LaurentSeriesEmbedding

namespace WittVector

variable (p : ℕ) [Fact p.Prime] {F : Type*} [CommRing F] {K Kbar : Type*} [Field K] [Field Kbar]
  [Algebra K Kbar] (A : IntermediateField K Kbar → Subring (WittVector p F))

/-- Each `A_L`, `L/K` finite, lies in `A`. -/
theorem le_sepClosureCohenRing (L : IntermediateField K Kbar) [FiniteDimensional K L] :
    A L ≤ sepClosureCohenRing p A := by
  intro x hx
  rw [sepClosureCohenRing, Subring.mem_adicClosure]
  intro n
  exact ⟨x, le_iSup₂ (f := fun (L : IntermediateField K Kbar) (_ : FiniteDimensional K L) => A L)
    L ‹_› hx, by rw [sub_self]; exact Ideal.zero_mem _⟩

/-- `A` is `p`-adically complete over the `A_L`: a Witt vector approximated modulo every `p^n` by
elements of the `A_L` (`L/K` finite) lies in `A`. -/
theorem mem_sepClosureCohenRing_of_approx (x : WittVector p F)
    (hx : ∀ n : ℕ, ∃ L : IntermediateField K Kbar, FiniteDimensional K L ∧
      ∃ y ∈ A L, x - y ∈ Ideal.span {(p : WittVector p F)} ^ n) :
    x ∈ sepClosureCohenRing p A := by
  rw [sepClosureCohenRing, Subring.mem_adicClosure]
  intro n
  obtain ⟨L, hL, y, hy, h⟩ := hx n
  exact ⟨y, le_iSup₂ (f := fun (L : IntermediateField K Kbar) (_ : FiniteDimensional K L) => A L)
    L hL hy, h⟩

/-- Minimality: if every `A_L`, `L/K` finite, lies in `S`, then `A` lies in the `p`-adic closure
of `S`. False for `A = W(F)`. -/
theorem sepClosureCohenRing_le_adicClosure (S : Subring (WittVector p F))
    (hA : ∀ L : IntermediateField K Kbar, FiniteDimensional K L → A L ≤ S) :
    sepClosureCohenRing p A ≤ S.adicClosure (Ideal.span {(p : WittVector p F)}) := by
  intro x hx n
  obtain ⟨y, hy, h⟩ := hx n
  exact ⟨y, iSup₂_le hA hy, h⟩

/-- Degenerate constant tower: a constant, `p`-adically closed family `A_L = S` returns `S`. False
for `A = W(F)`. -/
theorem sepClosureCohenRing_const (S : Subring (WittVector p F))
    (hS : S.adicClosure (Ideal.span {(p : WittVector p F)}) = S) :
    sepClosureCohenRing p (fun _ : IntermediateField K Kbar => S) = S := by
  have h : (⨆ (L : IntermediateField K Kbar) (_ : FiniteDimensional K L), S) = S :=
    le_antisymm (iSup₂_le fun _ _ => le_rfl)
      (le_iSup₂ (f := fun (L : IntermediateField K Kbar) (_ : FiniteDimensional K L) => S) ⊥
        inferInstance)
  rw [sepClosureCohenRing, h, hS]

end WittVector

namespace BTilde

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p] (A : Subring (WittVector p F))

/-- `1/p ∈ A[1/p]`. -/
theorem inv_mem_adjoinInvP : (p : BTilde p F)⁻¹ ∈ adjoinInvP p A :=
  Subring.subset_closure (Set.mem_union_right _ rfl)

/-- Every element of `A[1/p]` is `a / p^n` with `a ∈ A`: `A[1/p]` is the localisation, not the
fraction field of `A`. -/
theorem exists_mul_pow_eq_of_mem_adjoinInvP {x : BTilde p F} (hx : x ∈ adjoinInvP p A) :
    ∃ a ∈ A, ∃ n : ℕ, x * (p : BTilde p F) ^ n = algebraMap (WittVector p F) (BTilde p F) a := by
  rw [adjoinInvP] at hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := Subring.mem_map.mp hx
      exact ⟨a, ha, 0, by rw [pow_zero, mul_one]⟩
    · rw [Set.mem_singleton_iff.mp hx]
      refine ⟨p, natCast_mem A p, 2, ?_⟩
      rw [map_natCast]
      rcases eq_or_ne (p : BTilde p F) 0 with h | h
      · rw [h]; simp only [inv_zero, zero_mul]
      · rw [sq, inv_mul_cancel_left₀ h]
  | zero => exact ⟨0, zero_mem A, 0, by simp only [zero_mul, map_zero]⟩
  | one => exact ⟨1, one_mem A, 0, by simp only [pow_zero, mul_one, map_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, n, hn⟩ := hx
    obtain ⟨b, hb, m, hm⟩ := hy
    refine ⟨a * (p : WittVector p F) ^ m + b * (p : WittVector p F) ^ n,
      A.add_mem (A.mul_mem ha (A.pow_mem (natCast_mem A p) m))
        (A.mul_mem hb (A.pow_mem (natCast_mem A p) n)), n + m, ?_⟩
    simp only [map_add, map_mul, map_pow, map_natCast]
    rw [← hn, ← hm]; ring
  | neg x _ hx =>
    obtain ⟨a, ha, n, hn⟩ := hx
    exact ⟨-a, A.neg_mem ha, n, by rw [map_neg, ← hn]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, n, hn⟩ := hx
    obtain ⟨b, hb, m, hm⟩ := hy
    exact ⟨a * b, A.mul_mem ha hb, n + m, by rw [map_mul, ← hn, ← hm]; ring⟩

end BTilde

namespace PhiGammaModule

variable {Γ R : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CommRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [MulSemiringAction Γ R] [ContinuousSMul Γ R]
  (σ : R →+* R)

/-- The unit object: `R` itself, with `φ = σ` and `Γ` acting through its action on `R`, is a
`(φ,Γ)`-module over `R` (`D(ℤ_p(0)) = A_K`), given that `σ` commutes with `Γ`. -/
theorem exists_unit (hσ : ∀ (γ : Γ) (r : R), σ (γ • r) = γ • σ r) :
    ∃ M : PhiGammaModule Γ R σ R, M.phi = σ.toSemilinearMap ∧ ∀ γ r, M.act γ r = γ • r :=
  ⟨{ act := DistribMulAction.toAddMonoidEnd Γ R
     finite := Module.Finite.self R
     act_smul := fun γ b x => show γ • (b * x) = (γ • b) * (γ • x) from smul_mul' γ b x
     continuous_act := continuous_smul
     phi := σ.toSemilinearMap
     act_phi := fun γ x => (hσ γ x).symm }, rfl, fun _ _ => rfl⟩

/-- The unit `(φ,Γ)`-module `(R, σ)` is étale for every `σ`, bijective or not (a Frobenius lift on
`A_K` is not surjective). -/
theorem isEtale_of_phi_eq (M : PhiGammaModule Γ R σ R) (hM : M.phi = σ.toSemilinearMap) :
    M.IsEtale := by
  unfold IsEtale PhiModule.IsEtale
  intro N _ _ g
  refine ⟨LinearMap.toSpanSingleton R N (g 1), LinearMap.ext fun r => ?_, fun f hf => ?_⟩
  · rw [LinearMap.comp_apply, hM, RingHom.toSemilinearMap_apply, LinearMap.toSpanSingleton_apply]
    have h1 := g.map_smulₛₗ r 1
    rw [smul_eq_mul, mul_one] at h1
    exact h1.symm
  · refine LinearMap.ext_ring ?_
    have h1 := LinearMap.congr_fun hf 1
    have hσ1 : σ.toSemilinearMap (1 : R) = 1 := map_one σ
    rw [LinearMap.comp_apply, hM, hσ1] at h1
    rw [LinearMap.toSpanSingleton_apply, one_smul, h1]

/-- Non-instance: over a nonzero ring, `R` with `φ = 0` is not étale. -/
theorem not_isEtale_of_phi_eq_zero [Nontrivial R] (M : PhiGammaModule Γ R σ R) (hM : M.phi = 0) :
    ¬ M.IsEtale := by
  intro h
  obtain ⟨f, hf, -⟩ := h R σ.toSemilinearMap
  have h1 := LinearMap.congr_fun hf 1
  have hσ1 : σ.toSemilinearMap (1 : R) = 1 := map_one σ
  rw [LinearMap.comp_apply, hM, LinearMap.zero_apply, map_zero, hσ1] at h1
  exact zero_ne_one h1

end PhiGammaModule

namespace EtalePhiGammaModuleCat

open CategoryTheory

variable {Γ R : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CommRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [MulSemiringAction Γ R] [ContinuousSMul Γ R]
  (σ : R →+* R) (hσ : ∀ (γ : Γ) (r : R), σ (γ • r) = γ • σ r)

/-- The unit object `(R, σ)` of `Mod^ét(φ,Γ)` (`D(ℤ_p(0)) = A_K`). -/
abbrev unitObj : EtalePhiGammaModuleCat Γ R σ :=
  ⟨R, (PhiGammaModule.exists_unit σ hσ).choose,
    PhiGammaModule.isEtale_of_phi_eq σ _ (PhiGammaModule.exists_unit σ hσ).choose_spec.1⟩

/-- Morphisms commute with `φ`: an endomorphism `f` of the unit object has `σ(f(1)) = f(1)`. Fails
if morphisms were all `R`-linear maps. -/
theorem unitObj_hom_apply_one (f : unitObj σ hσ ⟶ unitObj σ hσ) :
    σ (f.1 (1 : R)) = f.1 (1 : R) := by
  obtain ⟨hphi, -⟩ := (PhiGammaModule.exists_unit σ hσ).choose_spec
  have h : f.1 ((PhiGammaModule.exists_unit σ hσ).choose.phi 1) =
      (PhiGammaModule.exists_unit σ hσ).choose.phi (f.1 1) := LinearMap.congr_fun f.2.1 1
  have e (x : R) : (PhiGammaModule.exists_unit σ hσ).choose.phi x = σ x :=
    LinearMap.congr_fun hphi x
  rw [e, e, map_one] at h
  exact h.symm

/-- Morphisms commute with `Γ`: an endomorphism `f` of the unit object sends `1` to a
`Γ`-invariant, `γ(f(1)) = f(1)`. Fails if morphisms only commuted with `φ`. -/
theorem unitObj_smul_hom_apply_one (f : unitObj σ hσ ⟶ unitObj σ hσ) (γ : Γ) :
    γ • f.1 (1 : R) = f.1 (1 : R) := by
  obtain ⟨-, hact⟩ := (PhiGammaModule.exists_unit σ hσ).choose_spec
  have h : f.1 ((PhiGammaModule.exists_unit σ hσ).choose.act γ 1) =
      (PhiGammaModule.exists_unit σ hσ).choose.act γ (f.1 1) := f.2.2 γ 1
  rw [hact, hact, smul_one] at h
  exact h.symm

/-- Composition is composition of the underlying `R`-linear maps, and it commutes with every
`γ ∈ Γ`. -/
theorem comp_apply_act {M N P : EtalePhiGammaModuleCat Γ R σ} (f : M ⟶ N) (g : N ⟶ P) (γ : Γ)
    (x : M.carrier) : (f ≫ g).1 (M.toPhiGammaModule.act γ x) =
      P.toPhiGammaModule.act γ (g.1 (f.1 x)) :=
  (f ≫ g).2.2 γ x

end EtalePhiGammaModuleCat

namespace PhiModule

/-- `σ = id` on `ℚ` extends `σ₀ = id` on `ℤ`. -/
theorem ratIdCompat :
    ∀ r : ℤ, RingHom.id ℚ (algebraMap ℤ ℚ r) = algebraMap ℤ ℚ (RingHom.id ℤ r) :=
  fun _ => rfl

/-- `ℤ ⊆ ℚ` is an étale `ℤ`-lattice of the unit φ-module `(ℚ, id)`. -/
theorem isEtaleLattice_span_one :
    IsEtaleLattice ratIdCompat (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (Submodule.span ℤ {(1 : ℚ)}) := by
  unfold IsEtaleLattice
  refine ⟨Submodule.fg_span_singleton 1, ?_, fun x hx => hx, ?_⟩
  · rw [Submodule.span_span_of_tower]; exact Ideal.span_singleton_one
  · unfold IsEtale
    intro N _ _ g
    exact ⟨g, LinearMap.ext fun _ => rfl,
      fun f hf => LinearMap.ext fun x => (LinearMap.congr_fun hf x : _)⟩

/-- Non-instance: `(ℚ, φ = 2)` has no étale `ℤ`-lattice, although `2` is invertible in `ℚ`
(so `φ` is étale over `ℚ` itself): étaleness over `B_K` is not étaleness of the linearization
over `B_K`. -/
theorem not_isEtaleLattice_two (L : Submodule ℤ ℚ) :
    ¬ IsEtaleLattice ratIdCompat ((2 : ℚ) • LinearMap.id : ℚ →ₗ[ℚ] ℚ) L := by
  rintro ⟨hfg, hspan, hL, het⟩
  obtain ⟨f, hf, -⟩ := het L LinearMap.id
  have hle : L ≤ Ideal.span {(2 : ℤ)} • L := by
    intro x hx
    have h := LinearMap.congr_fun hf ⟨x, hx⟩
    have h2 : restrictLattice ratIdCompat ((2 : ℚ) • LinearMap.id) L hL ⟨x, hx⟩ =
        (2 : ℤ) • (⟨x, hx⟩ : L) :=
      Subtype.ext <| show (2 : ℚ) • x = (2 : ℤ) • x by rw [two_smul, two_smul]
    rw [LinearMap.comp_apply, h2, map_smul, LinearMap.id_apply] at h
    have hx2 : (2 : ℤ) • (f ⟨x, hx⟩ : ℚ) = x := congrArg Subtype.val h
    rw [← hx2]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) (f ⟨x, hx⟩).2
  obtain ⟨r, hr, hr0⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ L hfg hle
  have hr' : r ≠ 0 := by
    rintro rfl
    rw [Ideal.mem_span_singleton] at hr
    omega
  have hbot : Submodule.span ℚ (L : Set ℚ) = ⊥ := by
    rw [Submodule.span_eq_bot]
    intro x hx
    exact (smul_eq_zero.mp (hr0 x hx)).resolve_left hr'
  rw [hbot] at hspan
  exact bot_ne_top hspan

end PhiModule

namespace PhiGammaModule

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [MulSemiringAction Γ ℚ] [ContinuousSMul Γ ℚ]

/-- Non-instance: a `(φ,Γ)`-module over `ℚ` with `φ = 2` is not étale over `ℤ`, for any `Γ`. -/
theorem not_hasEtaleLattice_two (M : PhiGammaModule Γ ℚ (RingHom.id ℚ) ℚ)
    (hM : M.phi = (2 : ℚ) • LinearMap.id) : ¬ M.HasEtaleLattice ℤ PhiModule.ratIdCompat := by
  rintro ⟨L, -, hL⟩
  rw [hM] at hL
  exact PhiModule.not_isEtaleLattice_two L hL

end PhiGammaModule

namespace Representation

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
  {R : Type*} [CommRing R] {Λ : Type*} [CommRing Λ] [Algebra Λ R]
  (B : Type*) [AddCommGroup B] [Module R B] [Module Λ B] [IsScalarTower Λ R B]
  [DistribMulAction Gal(Kbar/K) B] [SMulCommClass Gal(Kbar/K) Λ B]
  {T : Type*} [AddCommGroup T] [Module Λ T] (ρ : Representation Λ Gal(Kbar/K) T)

/-- Degenerate case `K∞ = K̄`: `G_{K∞}` is trivial and `D(T) = A ⊗ T`. -/
theorem phiGammaModule_top [SMulCommClass (⊤ : IntermediateField K Kbar).fixingSubgroup R B] :
    phiGammaModule ⊤ (R := R) B ρ = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  simp only [phiGammaModule, phiModule, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  rintro ⟨h, hh⟩
  rw [IntermediateField.fixingSubgroup_top, Subgroup.mem_bot] at hh
  subst hh
  change ((ofDistribMulAction Λ Gal(Kbar/K) B).tprod ρ) 1 x = x
  rw [map_one, Module.End.one_apply]

/-- Degenerate case `K∞ = K`: `D(T) = (A ⊗ T)^{G_K}`, the full invariants. -/
theorem mem_phiGammaModule_bot [SMulCommClass (⊥ : IntermediateField K Kbar).fixingSubgroup R B]
    (x : B ⊗[Λ] T) : x ∈ phiGammaModule ⊥ (R := R) B ρ ↔
      ∀ g : Gal(Kbar/K), ((ofDistribMulAction Λ Gal(Kbar/K) B).tprod ρ) g x = x := by
  simp only [phiGammaModule, phiModule, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  exact ⟨fun h g => h ⟨g, by rw [IntermediateField.fixingSubgroup_bot]; exact Subgroup.mem_top g⟩,
    fun h g => h g⟩

/-- `G_{K∞}` acts trivially on `D(T)`: the `G_K`-action factors through `Γ = Gal(K∞/K)`. -/
theorem phiGammaModuleSubrep_apply_of_mem (Kinf : IntermediateField K Kbar)
    [SMulCommClass Kinf.fixingSubgroup R B] [Kinf.fixingSubgroup.Normal] (h : Kinf.fixingSubgroup)
    {x : B ⊗[Λ] T} (hx : x ∈ (phiGammaModuleSubrep Kinf (R := R) B ρ).toSubmodule) :
    ((ofDistribMulAction Λ Gal(Kbar/K) B).tprod ρ) h x = x := by
  change x ∈ phiGammaModule Kinf (R := R) B ρ at hx
  simp only [phiGammaModule, phiModule, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx
  exact hx h

end Representation

namespace PhiGammaModule

variable {Γ R D : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CommRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [MulSemiringAction Γ R] [ContinuousSMul Γ R]
  {σ : R →+* R} [AddCommGroup D] [Module R D] [TopologicalSpace D] [IsModuleTopology R D]
  (M : PhiGammaModule Γ R σ D) {B : Type*} [AddCommGroup B] [Module R B] [DistribMulAction Γ B]
  (hB : ∀ (g : Γ) (r : R) (b : B), g • (r • b) = (g • r) • (g • b))
  {Λ : Type*} [CommRing Λ] [Algebra Λ R]
  (hΛ : ∀ c : Λ, σ (algebraMap Λ R c) = algebraMap Λ R c) [Module Λ B] [IsScalarTower Λ R B]
  (σB : B →ₛₗ[σ] B) (hG : ∀ (g : Γ) (b : B), σB (g • b) = g • σB b)

/-- On a pure tensor of `T(D)` the action is diagonal: `g(a ⊗ d) = g(a) ⊗ g(d)`. -/
theorem coe_fontaineTAction_tmul (g : Γ) (b : B) (d : D)
    (hbd : b ⊗ₜ[R] d ∈ PhiModule.fixedPoints hΛ σB M.phi) :
    (M.fontaineTAction hB hΛ σB hG g ⟨b ⊗ₜ d, hbd⟩ : B ⊗[R] D) = (g • b) ⊗ₜ M.act g d :=
  rfl

/-- The action on `T(D)` is unital. -/
theorem fontaineTAction_one : M.fontaineTAction hB hΛ σB hG 1 = 1 := by
  refine AddMonoidHom.ext fun ⟨z, hz⟩ => Subtype.ext ?_
  change M.diagonalAction hB 1 z = z
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b d =>
    change (1 • b) ⊗ₜ M.act 1 d = b ⊗ₜ d
    rw [one_smul, map_one] ; rfl
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The action on `T(D)` is a left action: `(gh)x = g(hx)`. -/
theorem fontaineTAction_mul (g h : Γ) :
    M.fontaineTAction hB hΛ σB hG (g * h) =
      M.fontaineTAction hB hΛ σB hG g * M.fontaineTAction hB hΛ σB hG h := by
  refine AddMonoidHom.ext fun ⟨z, hz⟩ => Subtype.ext ?_
  change M.diagonalAction hB (g * h) z = M.diagonalAction hB g (M.diagonalAction hB h z)
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b d =>
    change ((g * h) • b) ⊗ₜ M.act (g * h) d = (g • h • b) ⊗ₜ M.act g (M.act h d)
    rw [mul_smul, map_mul] ; rfl
  | add z w hz hw => simp only [map_add, hz, hw]

end PhiGammaModule

namespace IsNaturalTopology

section

variable {R D : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalAddGroup R]
  [SeparatelyContinuousMul R] [AddCommGroup D] [Module R D] [TopologicalSpace D]

/-- A linear map `Rⁿ → Rᵐ` is continuous. -/
theorem continuous_linearMap {n m : ℕ} (f : (Fin n → R) →ₗ[R] (Fin m → R)) : Continuous f := by
  have h : (f : (Fin n → R) → Fin m → R) = _ := funext f.pi_apply_eq_sum_univ
  rw [h]
  refine continuous_finsetSum _ fun i _ => continuous_pi fun j => ?_
  exact SeparatelyContinuousMul.continuous_mul_const.comp (continuous_apply i)

/-- If one surjection `Rⁿ → D` is a quotient map, then all are: the natural topology does not depend
on a presentation. -/
theorem of_isQuotientMap {n : ℕ} (f : (Fin n → R) →ₗ[R] D) (hf : Topology.IsQuotientMap f) :
    IsNaturalTopology R D where
  isQuotientMap {m} g hg := by
    obtain ⟨a, ha⟩ := Module.projective_lifting_property g f hg
    obtain ⟨b, hb⟩ := Module.projective_lifting_property f g hf.surjective
    have ha' : (g : (Fin m → R) → D) ∘ a = f := funext fun x => LinearMap.congr_fun ha x
    have hb' : (f : (Fin n → R) → D) ∘ b = g := funext fun x => LinearMap.congr_fun hb x
    have hgc : Continuous g := by
      rw [← hb']; exact hf.continuous.comp (continuous_linearMap b)
    exact .of_comp (continuous_linearMap a) hgc (by rw [ha']; exact hf)

variable (R) in
/-- The topology of `R` is its natural topology as a module over itself. -/
theorem self : IsNaturalTopology R R :=
  of_isQuotientMap (n := 1) (LinearMap.proj 0) (Homeomorph.funUnique (Fin 1) R).isQuotientMap

end

/-- Over a topological ring, the natural topology of a finite module is Mathlib's module
topology. -/
theorem iff_isModuleTopology {R D : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [AddCommGroup D] [Module R D] [Module.Finite R D] [TopologicalSpace D] :
    IsNaturalTopology R D ↔ IsModuleTopology R D := by
  refine ⟨fun h => ⟨?_⟩, fun _ => inferInstance⟩
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R D
  rw [(h.isQuotientMap f hf).eq_coinduced, ModuleTopology.eq_coinduced_of_surjective hf]

end IsNaturalTopology

namespace PhiGammaModule

open ComplementaryLemmas.PhiGamma

section

variable {Γ R D : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CommRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [MulSemiringAction Γ R] [ContinuousSMul Γ R]
  {σ : R →+* R} [AddCommGroup D] [Module R D] [TopologicalSpace D] [IsModuleTopology R D]

/-- Over a topological ring such as `A_K`, a `(φ,Γ)`-module is a semilinear representation of `Γ`
with a Frobenius that commutes with `Γ`. -/
theorem exists_iff_semilinearRep (act : Γ →* AddMonoid.End D) (phi : D →ₛₗ[σ] D) :
    (∃ M : PhiGammaModule Γ R σ D, M.act = act ∧ M.phi = phi) ↔
      (∃ ρ : SemilinearRep Γ R D, ρ.act = act) ∧
        ∀ (γ : Γ) (x : D), act γ (phi x) = phi (act γ x) := by
  constructor
  · rintro ⟨M, rfl, rfl⟩
    exact ⟨⟨⟨M.act, M.finite, M.act_smul, M.continuous_act⟩, rfl⟩, M.act_phi⟩
  · rintro ⟨⟨ρ, rfl⟩, h⟩
    exact ⟨⟨ρ.act, ρ.finite, ρ.act_smul, ρ.continuous_act, phi, h⟩, rfl, rfl⟩

end

section

attribute [local instance] IsNaturalTopology.self

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [MulSemiringAction Γ A] [ContinuousSMul Γ A]

/-- For every topological ring `A` with a Frobenius `σ` that commutes with `Γ`, the ring `A[1/p]`
with its natural topology is an étale `(φ,Γ)`-module over itself, with the lattice `A`. -/
theorem exists_unit_hasEtaleLattice (p : ℕ) (hp : (p : A) ∈ nonZeroDivisors A) (σ : A →+* A)
    (hσ : ∀ (γ : Γ) (a : A), σ (γ • a) = γ • σ a) :
    ∃ M : PhiGammaModule Γ (Fractions (p : A)) (Fractions.map p σ) (Fractions (p : A)),
      M.phi = (Fractions.map p σ).toSemilinearMap ∧ (∀ γ x, M.act γ x = γ • x) ∧
        M.HasEtaleLattice A (Fractions.map_algebraMap p σ) := by
  refine ⟨⟨DistribMulAction.toAddMonoidEnd Γ _, Module.Finite.self _, fun γ b x => smul_mul' γ b x,
    continuous_smul, (Fractions.map p σ).toSemilinearMap,
    fun γ x => (Fractions.map_smul_of_commutes p hσ γ x).symm⟩, rfl, fun _ _ => rfl, ?_⟩
  have hinj : Function.Injective (Algebra.linearMap A (Fractions (p : A))) :=
    IsLocalization.injective (M := Submonoid.powers (p : A)) _ (Submonoid.powers_le.2 hp)
  let e := LinearEquiv.ofInjective _ hinj
  have hL : ∀ x ∈ LinearMap.range (Algebra.linearMap A (Fractions (p : A))),
      (Fractions.map p σ).toSemilinearMap x ∈ LinearMap.range (Algebra.linearMap A _) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨σ a, (Fractions.map_algebraMap p σ a).symm⟩
  refine ⟨LinearMap.range (Algebra.linearMap A _), ?_, ?_, ?_, hL, ?_⟩
  · rintro γ _ ⟨a, rfl⟩
    exact ⟨γ • a, (Fractions.smul_algebraMap p γ a).symm⟩
  · rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  · exact (Ideal.eq_top_iff_one _).2 (Submodule.subset_span ⟨1, map_one (algebraMap A _)⟩)
  · intro N _ _ g
    let u : LinearMap.range (Algebra.linearMap A (Fractions (p : A))) := e 1
    have he (a : A) : e a = a • u := by rw [← map_smul, smul_eq_mul, mul_one]
    have hu : PhiModule.restrictLattice (Fractions.map_algebraMap p σ) _ _ hL u = u :=
      Subtype.ext (by
        show Fractions.map p σ (algebraMap A _ 1) = algebraMap A _ 1
        rw [map_one, map_one])
    let f₀ := (LinearMap.toSpanSingleton A N (g u)).comp e.symm.toLinearMap
    have hf₀ (a : A) : f₀ (a • u) = a • g u := by
      rw [← he]
      exact congrArg (· • g u) (e.symm_apply_apply a)
    refine ⟨f₀, LinearMap.ext fun x => ?_, fun f hf => LinearMap.ext fun x => ?_⟩
    · obtain ⟨a, rfl⟩ := e.surjective x
      rw [LinearMap.comp_apply, he, LinearMap.map_smulₛₗ, hu, hf₀, LinearMap.map_smulₛₗ]
    · obtain ⟨a, rfl⟩ := e.surjective x
      have h1 : f u = g u := by
        conv_lhs => rw [← hu]
        exact LinearMap.congr_fun hf u
      rw [he, map_smul, h1, hf₀]

end

open CohenRing PowerSeries

variable (p : ℕ) [Fact p.Prime]

/-- The `(φ,Γ)`-module `D(ℤ_p) = A_{ℚ_p}` of the cyclotomic tower over `ℚ_p`: the `p`-adic
completion of `ℤ_p⟦X⟧[1/X]` with its weak topology, its Frobenius and the action of `Γ = ℤ_p^×`.
See more: Brinon–Conrad, CMI notes, Definition 13.6.4 and §13.5 (the cyclotomic case `K = ℚ_p`).
Catalogue: nt-def-module. -/
def cyclotomicUnit : PhiGammaModule (CycGamma p) (CohenRing p) (frobenius p) (CohenRing p) where
  act := DistribMulAction.toAddMonoidEnd (CycGamma p) (CohenRing p)
  finite := Module.Finite.self _
  act_smul γ b x := smul_mul' γ b x
  continuous_act := continuous_smul
  phi := (frobenius p).toSemilinearMap
  act_phi γ x := (frobenius_smul γ x).symm

/-- `φ_D(X) = (1 + X)^p - 1`. -/
theorem cyclotomicUnit_phi_X :
    (cyclotomicUnit p).phi (ofPowerSeries p X) = (1 + ofPowerSeries p X) ^ p - 1 := by
  change frobenius p (ofPowerSeries p X) = _
  rw [frobenius_ofPowerSeries, cycFrob_apply, cycEnd_apply, subst_X (hasSubst_cycSeries p _),
    cycSeries_natCast, map_sub, map_pow, map_add, map_one]

/-- `γ(X) = (1 + X)^{χ(γ)} - 1`: `Γ` acts through the cyclotomic character. -/
theorem cyclotomicUnit_act_X (γ : CycGamma p) : (cyclotomicUnit p).act γ (ofPowerSeries p X) =
    ofPowerSeries p (binomialSeries ℤ_[p] (cycChar p γ) - 1) := by
  change γ • ofPowerSeries p X = _
  rw [smul_ofPowerSeries, smul_def, cycEnd_apply, subst_X (hasSubst_cycSeries p _), cycSeries]

/-- `A_{ℚ_p}` as an object of `Mod^ét(φ,Γ)`.
See more: Brinon–Conrad, CMI notes, Definition 13.6.4 and Example 13.6.6 (`r = 0`).
Catalogue: nt-def-module. -/
def cyclotomicUnitObj :
    EtalePhiGammaModuleCat.{0} (CycGamma p) (CohenRing p) (frobenius p) where
  carrier := CohenRing p
  toPhiGammaModule := cyclotomicUnit p
  isEtale := isEtale_of_phi_eq _ _ rfl

attribute [local instance] IsNaturalTopology.self in
/-- The field `B_{ℚ_p} = A_{ℚ_p}[1/p]` with its natural topology, in which multiplication is not
continuous, is a `(φ,Γ)`-module over itself with the étale lattice `A_{ℚ_p}`.
See more: Brinon–Conrad, CMI notes, p. 227 (the cyclotomic case `K = ℚ_p`).
Catalogue: nt-def-module-qp-coefficient-without-the-tale-condition. -/
theorem exists_cyclotomicUnit_hasEtaleLattice :
    ¬ ContinuousMul (Fractions (p : CohenRing p)) ∧
      ∃ M : PhiGammaModule (CycGamma p) (Fractions (p : CohenRing p))
          (Fractions.map p (frobenius p)) (Fractions (p : CohenRing p)),
        M.phi = (Fractions.map p (frobenius p)).toSemilinearMap ∧ (∀ γ x, M.act γ x = γ • x) ∧
          M.HasEtaleLattice (CohenRing p) (Fractions.map_algebraMap p (frobenius p)) :=
  ⟨not_continuousMul_fractions p, exists_unit_hasEtaleLattice p
    (mem_nonZeroDivisors_of_ne_zero irreducible_prime.ne_zero) _ frobenius_smul⟩

end PhiGammaModule
