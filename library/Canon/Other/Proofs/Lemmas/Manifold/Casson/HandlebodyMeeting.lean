import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Matrix
import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Slice
import Canon.Other.Proofs.Lemmas.Manifold.Casson.LocalSign
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The representations common to the two handlebodies of a homology sphere

Let the words of two handlebodies generate their free groups and satisfy the surface relation,
and let their homology matrix be invertible over the integers. The only reducible representation
common to the two handlebodies is the trivial one, and it is isolated among the common ones
because the linearisation there is the homology matrix. So the irreducible common representations
form a compact set.

## Main results

* `Canon.CassonHeegaard.handlebodyImage_subset_surfaceRepresentations`
* `Canon.CassonHeegaard.isCompact_inter_handlebodyImage`
-/

noncomputable section

open Matrix Set Topology Filter

namespace Canon.CassonHeegaard

variable {g : ℕ} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}

/-- Exponent sums turn products into sums. -/
theorem exponentSum_mul (k : Fin g) (v w : FreeGroup (Fin g)) :
    exponentSum k (v * w) = exponentSum k v + exponentSum k w := by
  simp [exponentSum]

/-- Exponent sums turn inverses into opposites. -/
theorem exponentSum_inv (k : Fin g) (v : FreeGroup (Fin g)) :
    exponentSum k v⁻¹ = -exponentSum k v := by
  simp [exponentSum]

/-- The exponent sums of a generator. -/
theorem exponentSum_of (k i : Fin g) :
    exponentSum k (FreeGroup.of i) = if i = k then 1 else 0 := by
  simp [exponentSum]

/-- In a commutative group a word has the value given by its exponent sums. -/
theorem map_eq_prod_zpow_exponentSum {A : Type*} [CommGroup A] (φ : FreeGroup (Fin g) →* A)
    (w : FreeGroup (Fin g)) : φ w = ∏ k, φ (FreeGroup.of k) ^ exponentSum k w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [exponentSum]
  | of i => simp [exponentSum_of]
  | inv_of i _ => simp [exponentSum_inv, exponentSum_of]
  | mul v w hv hw =>
    rw [map_mul, hv, hw, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by rw [exponentSum_mul, _root_.zpow_add]

/-- With an invertible homology matrix, combinations of the bases of the two handlebodies that
agree on every surface generator vanish. -/
theorem eq_zero_of_homologyMatrix {A : Type*} [AddCommGroup A]
    (hdet : IsUnit (homologyMatrix wU wV).det) {a b : Fin g → A}
    (h : ∀ j, ∑ k, exponentSum k (wU j) • a k = ∑ k, exponentSum k (wV j) • b k) :
    a = 0 ∧ b = 0 := by
  set H := homologyMatrix wU wV with hH
  let e : Fin g ⊕ Fin g ≃ Fin g × Fin 2 :=
    finSumFinEquiv.trans ((finCongr (by omega : g + g = g * 2)).trans finProdFinEquiv.symm)
  have he : ∀ x, 2 * ((e x).1 : ℕ) + (e x).2 = Sum.elim (fun k : Fin g => (k : ℕ))
      (fun k : Fin g => g + (k : ℕ)) x := fun x => by
    have h1 : finProdFinEquiv (e x) = finCongr (by omega : g + g = g * 2) (finSumFinEquiv x) :=
      finProdFinEquiv.apply_symm_apply _
    have h2 := congrArg (fun t : Fin (g * 2) => (t : ℕ)) h1
    rcases x with k | k <;> simp [finProdFinEquiv] at h2 ⊢ <;> omega
  have hl : ∀ k c, H (e (Sum.inl k)) c = exponentSum k (wU c) := fun k c => by
    have := he (Sum.inl k)
    simp only [Sum.elim_inl] at this
    simp only [hH, homologyMatrix, Matrix.of_apply]
    rw [dif_pos (by omega)]
    congr 2

  have hr : ∀ k c, H (e (Sum.inr k)) c = exponentSum k (wV c) := fun k c => by
    have := he (Sum.inr k)
    simp only [Sum.elim_inr] at this
    simp only [hH, homologyMatrix, Matrix.of_apply]
    rw [dif_neg (by omega)]
    exact congrArg (fun q => exponentSum q (wV c))
      (Fin.ext (show 2 * ((e (Sum.inr k)).1 : ℕ) + (e (Sum.inr k)).2 - g = k by omega))
  let z : Fin g × Fin 2 → A := fun r => Sum.elim a (fun k => -b k) (e.symm r)
  have hz : ∀ c, ∑ r, H r c • z r = 0 := fun c => by
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [z, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, hl, hr, smul_neg,
      Finset.sum_neg_distrib, h c, add_neg_cancel]
  have key : ∀ r, z r = 0 := fun r => by
    have h1 : ∀ s, (H * H⁻¹) s r • z s = ∑ c, H⁻¹ c r • (H s c • z s) := fun s => by
      simp only [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]
    have h2 : ∑ s, (H * H⁻¹) s r • z s = z r := by
      rw [Matrix.mul_nonsing_inv H hdet]
      simp [Matrix.one_apply]
    rw [← h2]
    simp only [h1]
    rw [Finset.sum_comm]
    simp [← Finset.smul_sum, hz]
  constructor <;> funext k
  · simpa [z] using key (e (Sum.inl k))
  · simpa [z] using key (e (Sum.inr k))

/-- The representation given by a restricted tuple is the composite. -/
theorem lift_restriction (w : Fin g × Fin 2 → FreeGroup (Fin g)) (u : SUTwoTuple (Fin g)) :
    FreeGroup.lift (restriction w u) = (FreeGroup.lift u).comp (FreeGroup.lift w) :=
  FreeGroup.ext_hom _ _ fun j => by simp [restriction]

/-- Words which generate take the tuple to one with the same values. -/
theorem range_lift_restriction {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : Subgroup.closure (range w) = ⊤) (u : SUTwoTuple (Fin g)) :
    (FreeGroup.lift (restriction w u)).range = (FreeGroup.lift u).range := by
  rw [lift_restriction, MonoidHom.range_comp, FreeGroup.range_lift_eq_closure, hw,
    ← MonoidHom.range_eq_map]

/-- A tuple is irreducible exactly when its values do not all commute. -/
theorem isIrreducibleTuple_iff_range {ι : Type*} (u : SUTwoTuple ι) :
    IsIrreducibleTuple u ↔
      ∃ p ∈ (FreeGroup.lift u).range, ∃ q ∈ (FreeGroup.lift u).range, p * q ≠ q * p :=
  (CharacterVariety.isIrreducible_iff_exists_not_commute _).trans
    ⟨fun ⟨x, y, h⟩ => ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, h⟩,
      fun ⟨_, ⟨x, hx⟩, _, ⟨y, hy⟩, h⟩ => ⟨x, y, by rwa [hx, hy]⟩⟩

/-- Restriction along words which generate keeps irreducibility, both ways. -/
theorem isIrreducibleTuple_restriction_iff {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : Subgroup.closure (range w) = ⊤) (u : SUTwoTuple (Fin g)) :
    IsIrreducibleTuple (restriction w u) ↔ IsIrreducibleTuple u := by
  simp [isIrreducibleTuple_iff_range, range_lift_restriction hw]

/-- The irreducible representations of a handlebody restrict to irreducible ones of the surface
when the surface generates the group of the handlebody. -/
theorem handlebodyImage_subset_surfaceRepresentations {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : Subgroup.closure (range w) = ⊤)
    (hrel : FreeGroup.lift w (SurfaceWord.orientableWord g) = 1) :
    handlebodyImage w ⊆ surfaceRepresentations g := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨relatorValue_restriction hrel u, (isIrreducibleTuple_restriction_iff hw u).2 hu⟩

/-- A reducible representation common to both handlebodies is trivial. -/
theorem eq_one_of_not_isIrreducibleTuple (hU : Subgroup.closure (range wU) = ⊤)
    (hV : Subgroup.closure (range wV) = ⊤) (hdet : IsUnit (homologyMatrix wU wV).det)
    {u v : SUTwoTuple (Fin g)} (h : restriction wU u = restriction wV v)
    (hu : ¬ IsIrreducibleTuple u) : u = 1 ∧ v = 1 := by
  set S := (FreeGroup.lift u).range with hS
  have hvS : ∀ k, FreeGroup.lift v k ∈ S := fun k => by
    rw [hS, ← range_lift_restriction hU, h, range_lift_restriction hV]
    exact ⟨k, rfl⟩
  let inst : CommGroup S :=
    { (inferInstance : Group S) with
      mul_comm := fun p q => Subtype.ext (by
        by_contra hne
        exact hu ((isIrreducibleTuple_iff_range u).2 ⟨p, p.2, q, q.2, hne⟩)) }
  let φ : FreeGroup (Fin g) →* S := (FreeGroup.lift u).rangeRestrict
  let ψ : FreeGroup (Fin g) →* S := (FreeGroup.lift v).codRestrict S hvS
  have hj : ∀ j, φ (wU j) = ψ (wV j) := fun j => Subtype.ext (congrFun h j)
  have hab := eq_zero_of_homologyMatrix (A := Additive S) hdet
    (a := fun k => Additive.ofMul (φ (FreeGroup.of k)))
    (b := fun k => Additive.ofMul (ψ (FreeGroup.of k))) fun j => by
      have := hj j
      rw [map_eq_prod_zpow_exponentSum φ, map_eq_prod_zpow_exponentSum ψ] at this
      simpa [ofMul_prod, ofMul_zpow] using congrArg Additive.ofMul this
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · rw [← FreeGroup.lift_apply_of (f := u)]
    exact congrArg Subtype.val (congrArg Additive.toMul (congrFun hab.1 k))
  · rw [← FreeGroup.lift_apply_of (f := v)]
    exact congrArg Subtype.val (congrArg Additive.toMul (congrFun hab.2 k))

/-- Evaluation of a word is continuous on tuples. -/
theorem continuous_lift_apply {κ : Type*} (w : FreeGroup κ) :
    Continuous fun u : SUTwoTuple κ => FreeGroup.lift u w := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa using continuous_const
  | of i => simpa using continuous_apply i
  | inv_of i _ =>
    refine continuous_induced_rng.2 ?_
    simp only [Function.comp_def, map_inv, FreeGroup.lift_apply_of]
    exact (continuous_subtype_val.comp (continuous_apply i : Continuous fun u : SUTwoTuple κ =>
      u i)).star
  | mul v w hv hw =>
    simp only [map_mul]
    exact hv.mul hw

/-- Restriction along words is continuous. -/
theorem continuous_restriction (w : Fin g × Fin 2 → FreeGroup (Fin g)) :
    Continuous (restriction w) :=
  continuous_pi fun j => continuous_lift_apply (w j)

section Linearisation

open scoped Matrix.Norms.Operator

/-- A word extends to a map of matrices whose derivative at the identity is given by the exponent
sums. -/
theorem exists_matrix_extension (w : FreeGroup (Fin g)) :
    ∃ (P : (Fin g → Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
      (D : (Fin g → Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      P 1 = 1 ∧
      (∀ u : SUTwoTuple (Fin g), P (fun k => ↑(u k)) = ↑(FreeGroup.lift u w)) ∧
      HasFDerivAt P D 1 ∧ ∀ X, D X = ∑ k, exponentSum k w • X k := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨fun _ => 1, 0, rfl, fun u => by simp, hasFDerivAt_const 1 1,
      fun X => by simp [exponentSum]⟩
  | of i => exact ⟨fun X => X i, ContinuousLinearMap.proj i, rfl, fun u => by simp,
      hasFDerivAt_apply i 1, fun X => by simp [exponentSum_of]⟩
  | inv_of i _ =>
    refine ⟨fun X => Ring.inverse (X i), -ContinuousLinearMap.proj i, by simp, fun u => ?_, ?_,
      fun X => by simp [exponentSum_inv, exponentSum_of]⟩
    · rw [map_inv, FreeGroup.lift_apply_of]
      let U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
        ⟨(u i : Matrix (Fin 2) (Fin 2) ℂ), ((u i)⁻¹ : specialUnitaryGroup (Fin 2) ℂ),
          by exact congrArg Subtype.val (mul_inv_cancel (u i)),
          by exact congrArg Subtype.val (inv_mul_cancel (u i))⟩
      exact Ring.inverse_unit U
    · have h := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
      refine ((h.comp (1 : Fin g → Matrix (Fin 2) (Fin 2) ℂ)
        (hasFDerivAt_apply (𝕜 := ℝ) i 1))).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun X => ?_
      simp
      rfl
  | mul v w hv hw =>
    obtain ⟨P, D, hP, hPu, hD, hDs⟩ := hv
    obtain ⟨Q, E, hQ, hQu, hE, hEs⟩ := hw
    refine ⟨fun X => P X * Q X, D + E, by simp [hP, hQ], fun u => by simp [hPu, hQu], ?_,
      fun X => by simp [hDs, hEs, exponentSum_mul, add_smul, Finset.sum_add_distrib]⟩
    refine (hD.mul' hE).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun X => ?_
    show P 1 * E X + D X * Q 1 = D X + E X
    rw [hP, hQ, one_mul, mul_one, add_comm]

/-- The trivial pair is isolated among the pairs with the same restriction to the surface. -/
theorem eventually_eq_one_of_restriction_eq (hdet : IsUnit (homologyMatrix wU wV).det) :
    ∀ᶠ p : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) in 𝓝 1,
      restriction wU p.1 = restriction wV p.2 → p = 1 := by
  choose P D hP hPu hD hDs using fun j => exists_matrix_extension (wU j)
  choose Q E hQ hQu hE hEs using fun j => exists_matrix_extension (wV j)
  let M := Fin g → Matrix (Fin 2) (Fin 2) ℂ
  let F : M × M → Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun p j => P j p.1 - Q j p.2
  let F' : M × M →L[ℝ] Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ContinuousLinearMap.pi fun j => (D j).comp (.fst ℝ M M) - (E j).comp (.snd ℝ M M)
  have hF : HasFDerivAt F F' (1, 1) := hasFDerivAt_pi.2 fun j =>
    ((hD j).comp ((1, 1) : M × M) hasFDerivAt_fst).sub
      ((hE j).comp ((1, 1) : M × M) hasFDerivAt_snd)
  have hinj : LinearMap.ker F'.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun p hp => ?_
    obtain ⟨h1, h2⟩ := eq_zero_of_homologyMatrix hdet (a := p.1) (b := p.2) fun j => by
      have := congrFun hp j
      simp [F', hDs, hEs, sub_eq_zero] at this
      simpa [zsmul_eq_mul] using this
    exact Prod.ext h1 h2
  obtain ⟨C, -, hC⟩ := F'.toLinearMap.exists_antilipschitzWith hinj
  have hne : ∀ᶠ z in 𝓝[≠] ((1, 1) : M × M), F z ≠ 0 := by
    have h0 : F (1, 1) = 0 := funext fun j => by simp [F, hP, hQ]
    have := hF.eventually_ne (c := F (1, 1)) ⟨C, hC⟩
    rwa [h0] at this
  rw [eventually_nhdsWithin_iff] at hne
  let c : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → M × M := fun p =>
    (fun k => ↑(p.1 k), fun k => ↑(p.2 k))
  have hc : Continuous c := by fun_prop
  filter_upwards [hc.tendsto' 1 (1, 1) (by rfl) hne] with p hp hmeet
  by_contra hne1
  refine hp (fun he => hne1 ?_) (funext fun j => ?_)
  · obtain ⟨e1, e2⟩ := Prod.mk.inj he
    exact Prod.ext (funext fun k => Subtype.ext (congrFun e1 k))
      (funext fun k => Subtype.ext (congrFun e2 k))
  · show P j (fun k => ↑(p.1 k)) - Q j (fun k => ↑(p.2 k)) = 0
    rw [hPu, hQu, sub_eq_zero]
    exact congrArg Subtype.val (congrFun hmeet j)

end Linearisation

/-- The irreducible representations common to the two handlebodies form a compact set. -/
theorem isCompact_inter_handlebodyImage (hU : Subgroup.closure (range wU) = ⊤)
    (hV : Subgroup.closure (range wV) = ⊤) (hdet : IsUnit (homologyMatrix wU wV).det) :
    IsCompact (handlebodyImage wU ∩ handlebodyImage wV) := by
  have := CharacterVariety.compactSpace_suTwo
  let S : Set (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) :=
    {p | restriction wU p.1 = restriction wV p.2}
  let W := interior {p | p ∈ S → p = 1}
  have hS : IsClosed S := isClosed_eq ((continuous_restriction wU).comp continuous_fst)
    ((continuous_restriction wV).comp continuous_snd)
  have h1 : (1 : SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) ∈ W :=
    mem_interior_iff_mem_nhds.2 (eventually_eq_one_of_restriction_eq hdet)
  have hone : ¬ IsIrreducibleTuple (1 : SUTwoTuple (Fin g)) := by
    rw [isIrreducibleTuple_iff_range]
    rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy⟩
    have h : FreeGroup.lift (1 : Fin g → specialUnitaryGroup (Fin 2) ℂ) = 1 :=
      FreeGroup.ext_hom _ _ fun i => by simp
    simp [h] at hxy
  suffices e : handlebodyImage wU ∩ handlebodyImage wV =
      (fun p => restriction wU p.1) '' (S ∩ Wᶜ) by
    rw [e]
    exact ((hS.inter isOpen_interior.isClosed_compl).isCompact).image
      ((continuous_restriction wU).comp continuous_fst)
  ext x
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, v, hv, hvu⟩
    refine ⟨(u, v), ⟨hvu.symm, fun hW => hone ?_⟩, rfl⟩
    have : (u, v) = 1 := interior_subset hW hvu.symm
    obtain rfl : u = 1 := congrArg Prod.fst this
    exact hu
  · rintro ⟨p, ⟨hp, hpW⟩, rfl⟩
    have hu : IsIrreducibleTuple p.1 := by
      by_contra h
      obtain ⟨e1, e2⟩ := eq_one_of_not_isIrreducibleTuple hU hV hdet hp h
      exact hpW (by rwa [show p = 1 from Prod.ext e1 e2])
    refine ⟨⟨p.1, hu, rfl⟩, p.2, ?_, hp.symm⟩
    show IsIrreducibleTuple p.2
    rw [← isIrreducibleTuple_restriction_iff hV, ← hp,
      isIrreducibleTuple_restriction_iff hU]
    exact hu

end Canon.CassonHeegaard

end
