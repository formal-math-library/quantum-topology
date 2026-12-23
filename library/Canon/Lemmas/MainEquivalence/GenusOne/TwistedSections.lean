import Canon.Lemmas.MainEquivalence.GenusOne.CentralTwist

/-!
# Sections of twisted families

Let the parameters be the combinations of the powers of a nilpotent element `τ`.  A section of a
bundle associated with a constant family is a polynomial in `τ`, and a section of the twist of the
family along a central tangent vector is a pair of polynomials that differ by an exponential.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.exists_coordRows`: the coefficients of a section.
* `SatakeTheory.CoarseFunctor.mapRows_expHom`: the exponential on constant sections.
* `SatakeTheory.CoarseFunctor.exists_expansion`: the sections of a twisted family.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.AffineTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H A B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A]
  [Algebra k A] [CommRing B] [Algebra k B] {P : AffineTorsor k H (k ⊗[k] A)} {n : ℕ}
  {c : Fin n → Fin n → H} {P' : AffineTorsor k H (B ⊗[k] A)}

/-- **The coefficients of sections** over an extension of the parameters. -/
theorem Hom.exists_coordRows {ι : Type*} {S : Finset ι} {x : ι → B} {l : ι → B →ₗ[k] k}
    (hx : ∀ b, ∑ i ∈ S, l i b • x i = b) (f : AffineTorsor.Hom (Algebra.TensorProduct.map
      (Algebra.ofId k B) (AlgHom.id k A)) P P') (hc : FDComod.IsComatrix (k := k) c) :
    ∃ κ : ι → P'.rows c →+ P.rows c,
      (∀ i (b : B) w, κ i ((b ⊗ₜ[k] (1 : A)) • f.mapRows w) = (l i b ⊗ₜ[k] (1 : A)) • w) ∧
      ∀ v, ∑ i ∈ S, (x i ⊗ₜ[k] (1 : A)) • f.mapRows (κ i v) = v := by
  obtain ⟨e, he⟩ : ∃ e : B ⊗[k] P.rows c ≃ₗ[B] P'.rows c,
      ∀ s v, e (s ⊗ₜ v) = (s ⊗ₜ[k] (1 : A)) • f.mapRows v :=
    AffineTorsor.Hom.exists_rowsEquiv (R := k) (f := f) hc
  let κ (i : ι) : P'.rows c →+ P.rows c := ((TensorProduct.lid k (P.rows c)).toLinearMap ∘ₗ
    (l i).rTensor (P.rows c)).toAddMonoidHom.comp e.symm.toAddEquiv.toAddMonoidHom
  have hκ (i b w) : κ i (e (b ⊗ₜ w)) = (l i b ⊗ₜ[k] (1 : A)) • w := by
    change TensorProduct.lid k _ ((l i).rTensor _ (e.symm (e (b ⊗ₜ w)))) = _
    rw [e.symm_apply_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    rfl
  refine ⟨κ, fun i b w ↦ by rw [← he, hκ], fun v ↦ ?_⟩
  obtain ⟨t, rfl⟩ := e.surjective v
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, Finset.sum_add_distrib, hx, hy]
  | tmul b w =>
    have h (i : ι) : (x i ⊗ₜ[k] (1 : A)) • f.mapRows (κ i (e (b ⊗ₜ w))) =
        ((l i b • x i) ⊗ₜ[k] (1 : A)) • f.mapRows w := by
      rw [hκ, f.mapRows_smul, smul_smul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, map_one, mul_one, mul_comm, Algebra.smul_def]
      rfl
    rw [Finset.sum_congr rfl fun i _ ↦ h i, ← Finset.sum_smul, ← TensorProduct.sum_tmul, hx, he]

/-- A section without constant coefficient is killed by the last power of the parameter. -/
theorem Hom.smul_eq_zero_of_coeff_eq_zero (f : AffineTorsor.Hom (Algebra.TensorProduct.map
    (Algebra.ofId k B) (AlgHom.id k A)) P P') {τ : B} {m : ℕ} (hτ : τ ^ (m + 1) = 0)
    {κ : ℕ → P'.rows c →+ P.rows c}
    (hκ : ∀ v, ∑ i ∈ Finset.range (m + 1), ((τ ^ i) ⊗ₜ[k] (1 : A)) • f.mapRows (κ i v) = v)
    {v : P'.rows c} (hv : κ 0 v = 0) : ((τ ^ m) ⊗ₜ[k] (1 : A)) • v = 0 := by
  rw [← hκ v, Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hv, map_zero, smul_zero, smul_zero]
  · rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, ← pow_add,
      pow_eq_zero_of_le (by omega) hτ, zero_tmul]
    exact zero_smul (B ⊗[k] A) (_ : P'.rows c)

end HopfAlgebra.AffineTorsor

namespace SatakeTheory.CoarseFunctor

variable {k H B : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing B] [Algebra k B] {n : ℕ} {c : Fin n → Fin n → H}
  {ζ : PointDerivation k H}

section Exponential

variable {A : Type u} [CommRing A] [Algebra k A] {P : AffineTorsor k H (k ⊗[k] A)}
  {P' : AffineTorsor k H (B ⊗[k] A)}
  (f : AffineTorsor.Hom (Algebra.TensorProduct.map (Algebra.ofId k B) (AlgHom.id k A)) P P')
  (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1) (h : A) {τ : B} {m : ℕ}

include f

/-- **The exponential of a central tangent vector on constant sections.** -/
theorem mapRows_expHom (hm : τ ^ m = 0) (hb : IsNilpotent (τ ⊗ₜ[k] h)) (w : P.rows c) :
    (expHom (centralNilpotent P' hζ hb)).mapRows (f.mapRows w) = ∑ i ∈ Finset.range m,
      ((τ ^ i) ⊗ₜ[k] ((i.factorial : k)⁻¹ • h ^ i)) • f.mapRows ((centralRows P hζ c ^ i) w) := by
  refine Subtype.ext (funext fun j ↦ ?_)
  have h₀ : ((centralNilpotent P' hζ hb).1 ^ m) (f.toAlgHom ((w : Fin n → P) j)) = 0 := by
    refine (smul_pow_apply (centralDerivation_mem hζ) _ _ _).trans ?_
    rw [Algebra.TensorProduct.tmul_pow, hm, zero_tmul, map_zero, zero_mul]
  refine (Module.End.locExp_apply_eq_truncExp (centralNilpotent P' hζ hb).2.2 h₀ le_rfl).trans ?_
  rw [Module.End.truncExp_apply, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : (centralDerivation P' ζ ^ i) (f.toAlgHom ((w : Fin n → P) j)) =
      (f.mapRows ((centralRows P hζ c ^ i) w) : Fin n → P') j := by
    rw [mapRows_centralRows_pow f hζ, centralRows_pow_apply]
    rfl
  refine (congrArg _ (smul_pow_apply (centralDerivation_mem hζ) _ _ _)).trans ?_
  rw [hp, Algebra.TensorProduct.tmul_pow, tmul_smul, ← Algebra.smul_def]
  exact (smul_assoc _ _ _).symm

/-- The coefficients of the exponential of a polynomial in the parameter. -/
theorem coeff_mapRows_expHom (hm : τ ^ (m + 1) = 0) {l : ℕ → B →ₗ[k] k}
    (hl : ∀ i ≤ m, ∀ j, l i (τ ^ j) = if j = i then 1 else 0) (hb : IsNilpotent (τ ⊗ₜ[k] h))
    {κ : ℕ → P'.rows c →+ P.rows c}
    (hκ : ∀ i b w, κ i ((b ⊗ₜ[k] (1 : A)) • f.mapRows w) = (l i b ⊗ₜ[k] (1 : A)) • w)
    (t : ℕ → P.rows c) {i : ℕ} (hi : i ≤ m) :
    κ i ((expHom (centralNilpotent P' hζ hb)).mapRows
      (∑ j ∈ Finset.range (m + 1), ((τ ^ j) ⊗ₜ[k] (1 : A)) • f.mapRows (t j))) =
      ∑ a ∈ Finset.range (i + 1), ((1 : k) ⊗ₜ[k] ((a.factorial : k)⁻¹ • h ^ a)) •
        (centralRows P hζ c ^ a) (t (i - a)) := by
  let F (a j : ℕ) : P.rows c :=
    ((1 : k) ⊗ₜ[k] ((a.factorial : k)⁻¹ • h ^ a)) • (centralRows P hζ c ^ a) (t j)
  have e' (j a : ℕ) : ((τ ^ j) ⊗ₜ[k] (1 : A)) • ((τ ^ a) ⊗ₜ[k] ((a.factorial : k)⁻¹ • h ^ a)) •
      f.mapRows ((centralRows P hζ c ^ a) (t j)) =
        ((τ ^ (j + a)) ⊗ₜ[k] (1 : A)) • f.mapRows (F a j) := by
    rw [f.mapRows_smul, smul_smul, smul_smul]
    simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, map_one,
      AlgHom.id_apply, one_mul, mul_one, pow_add]
  have e (j : ℕ) : κ i ((expHom (centralNilpotent P' hζ hb)).mapRows
      (((τ ^ j) ⊗ₜ[k] (1 : A)) • f.mapRows (t j))) =
        ∑ a ∈ Finset.range (m + 1), if j + a = i then F a j else 0 := by
    rw [AffineTorsor.Hom.mapRows_smul, AlgHom.id_apply, mapRows_expHom f hζ h hm hb,
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [e', hκ, hl i hi]
    split_ifs with h
    · exact one_smul _ _
    · rw [zero_tmul]
      exact zero_smul (k ⊗[k] A) (_ : P.rows c)
  rw [map_sum, map_sum, Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_comm,
    ← Finset.sum_subset (Finset.range_mono (show i + 1 ≤ m + 1 by omega))]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha := Finset.mem_range.1 ha
    rw [Finset.sum_eq_single (i - a), if_pos (by omega)]
    · exact fun j _ hj ↦ if_neg (by omega)
    · exact fun h ↦ absurd (Finset.mem_range.2 (by omega)) h
  · intro a _ ha
    have ha : i + 1 ≤ a := not_lt.1 fun h ↦ ha (Finset.mem_range.2 h)
    exact Finset.sum_eq_zero fun j _ ↦ if_neg (by omega)

end Exponential

attribute [local instance] AffineTorsor.rowsModule

variable {C : TwoChartCurve k} {U₀ : TwoChartTorsor H C k} {U : TwoChartTorsor H C B}

/-- **The sections of a family twisted along a central tangent vector** are pairs of polynomials in
the parameter that differ by an exponential. -/
theorem exists_expansion (f : TwoChartTorsor.Hom (Algebra.ofId k B) U₀ U)
    (hc : FDComod.IsComatrix (k := k) c) (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1) (h : C.A) {τ : B}
    {m : ℕ} (hm : τ ^ (m + 1) = 0) {l : ℕ → B →ₗ[k] k}
    (hl : ∀ i ≤ m, ∀ j, l i (τ ^ j) = if j = i then 1 else 0)
    (hx : ∀ b, ∑ i ∈ Finset.range (m + 1), l i b • τ ^ i = b) (hb : IsNilpotent (τ ⊗ₜ[k] h))
    {v : U.P₀.rows c × U.P₁.rows c} (hv : U.ι₀.mapRows v.1 =
      (expHom (centralNilpotent U.P hζ hb)).mapRows (U.ι₁.mapRows v.2)) :
    ∃ (s : ℕ → U₀.P₀.rows c) (t : ℕ → U₀.P₁.rows c),
      (∀ i ≤ m, U₀.ι₀.mapRows (s i) = ∑ j ∈ Finset.range (i + 1),
        ((1 : k) ⊗ₜ[k] ((j.factorial : k)⁻¹ • h ^ j)) •
          (centralRows U₀.P hζ c ^ j) (U₀.ι₁.mapRows (t (i - j)))) ∧
      (s 0 = 0 → t 0 = 0 → τ ^ m • v = 0) := by
  obtain ⟨κ₀, -, h₀⟩ := f.hom₀.exists_coordRows hx hc
  obtain ⟨κ₁, -, h₁⟩ := f.hom₁.exists_coordRows hx hc
  obtain ⟨κ, hκ, -⟩ := f.homOverlap.exists_coordRows hx hc
  have e₀ : U.ι₀.mapRows v.1 = ∑ j ∈ Finset.range (m + 1), ((τ ^ j) ⊗ₜ[k] (1 : C.A)) •
      f.homOverlap.mapRows (U₀.ι₀.mapRows (κ₀ j v.1)) := by
    conv_lhs => rw [← h₀ v.1, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ (U.ι₀.mapRows_smul _ _).trans (congrArg₂ _ (by simp) ?_)
    exact Subtype.ext (funext fun i ↦ (DFunLike.congr_fun f.comm₀ _).symm)
  have e₁ : U.ι₁.mapRows v.2 = ∑ j ∈ Finset.range (m + 1), ((τ ^ j) ⊗ₜ[k] (1 : C.A)) •
      f.homOverlap.mapRows (U₀.ι₁.mapRows (κ₁ j v.2)) := by
    conv_lhs => rw [← h₁ v.2, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ (U.ι₁.mapRows_smul _ _).trans (congrArg₂ _ (by simp) ?_)
    exact Subtype.ext (funext fun i ↦ (DFunLike.congr_fun f.comm₁ _).symm)
  refine ⟨fun i ↦ κ₀ i v.1, fun i ↦ κ₁ i v.2, fun i hi ↦ ?_, fun hs ht ↦
    Prod.ext (f.hom₀.smul_eq_zero_of_coeff_eq_zero hm h₀ hs)
      (f.hom₁.smul_eq_zero_of_coeff_eq_zero hm h₁ ht)⟩
  rw [← coeff_mapRows_expHom f.homOverlap hζ h hm hl hb hκ (fun j ↦ U₀.ι₁.mapRows (κ₁ j v.2)) hi,
    ← e₁, ← hv, e₀, map_sum]
  have e (j : ℕ) : κ i (((τ ^ j) ⊗ₜ[k] (1 : C.A)) •
      f.homOverlap.mapRows (U₀.ι₀.mapRows (κ₀ j v.1))) =
        if j = i then U₀.ι₀.mapRows (κ₀ j v.1) else 0 := by
    rw [hκ, hl i hi]
    split_ifs with h
    · exact one_smul _ _
    · rw [zero_tmul]
      exact zero_smul (k ⊗[k] C.A) (_ : U₀.P.rows c)
  rw [Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_ite_eq', if_pos (by simp; omega)]

end SatakeTheory.CoarseFunctor
