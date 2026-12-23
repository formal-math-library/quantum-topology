import Canon.Lemmas.Subfactor.Haagerup.Gamma
import Canon.Lemmas.Subfactor.Haagerup.CoreTrace
import Canon.Lemmas.Cuntz.Cut
import Canon.Lemmas.VonNeumann.TracialAF.Hyperfinite
import Canon.Subfactor.Factor
import Canon.VonNeumann.Hyperfinite

/-!
# The model of the Haagerup subfactor: the two von Neumann algebras

For an Izumi system `S` and a tracial datum `D` with a star-homomorphism `π` of the twisted core
into `D.alg` that carries `Tr` to `D.tr`, the model is the pair of von Neumann algebras
`D.subAlg (S.algN π) ≤ D.subAlg (S.algM π)`.

## Main results

* `Haagerup.IzumiSystem.isIIOneFactor_subAlg_algN`: the small algebra is a factor of type II₁.
  Its trace is unique: a tracial functional on the matrices `Γ(a, 0)` that is bounded by the
  two-norm pulls back to a tracial functional on the part of degree `0`, which is a multiple of
  the weight functional (`Haagerup.IzumiSystem.eq_mul_ω_of_tracial`). It is infinite-dimensional,
  because the projections `t₀ⁿ s s⋆ t₀⋆ⁿ` are mutually orthogonal and have non-zero trace.
* `Haagerup.IzumiSystem.isHyperfiniteB_subAlg_algM`: the big algebra is hyperfinite, because the
  twisted core is the union of an increasing sequence of finite-dimensional star-subalgebras
  (`Cuntz.IsCuntzFamily.exists_starSubalgebra_matrix`).
* `Haagerup.IzumiSystem.not_finiteDimensional_subAlg_algM`: the big algebra is
  infinite-dimensional.
-/

open Cuntz

open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace Cuntz

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {B : Type*} [Ring B] [StarRing B] {v : ι → B}

/-- For distinct letters `a ≠ b` and `m ≠ n` the words `aᵐ b` and `aⁿ b` are incomparable, so
the isometries `v_{aᵐ b}` and `v_{aⁿ b}` have orthogonal ranges. -/
theorem IsCuntzFamily.star_wordProd_replicate_mul (hv : IsCuntzFamily v) {a b : ι} (hab : a ≠ b)
    {m n : ℕ} (hmn : m ≠ n) :
    star (wordProd v (List.replicate m a ++ [b])) * wordProd v (List.replicate n a ++ [b]) = 0 := by
  induction m generalizing n with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Ne.symm hmn)
    simp only [List.replicate_zero, List.nil_append, wordProd_cons, wordProd_nil, mul_one,
      List.replicate_succ, List.cons_append]
    rw [← mul_assoc, hv.star_mul, if_neg (Ne.symm hab), zero_mul]
  | succ m ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [List.replicate_zero, List.nil_append, wordProd_cons, wordProd_nil, mul_one,
        List.replicate_succ, List.cons_append, StarMul.star_mul]
      rw [mul_assoc, hv.star_mul, if_neg hab, mul_zero]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp only [List.replicate_succ, List.cons_append, wordProd_cons, StarMul.star_mul]
      rw [mul_assoc, ← mul_assoc (star (v a)), hv.star_mul, if_pos rfl, one_mul]
      exact ih (fun h => hmn (by rw [h]))

end Cuntz

namespace Haagerup

namespace IzumiSystem

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (S : IzumiSystem A)

/-! ### The matrices `Γ(a, 0)` -/

/-- The map `a ↦ S.Γ a 0` is multiplicative. -/
theorem Γ_zero_mul (a a' : A) : S.Γ a 0 * S.Γ a' 0 = S.Γ (a * a') 0 := by
  rw [Γ_mul]
  simp

/-- The map `a ↦ S.Γ a 0` commutes with adjoints. -/
theorem star_Γ_zero (a : A) : star (S.Γ a 0) = S.Γ (star a) 0 := by
  rw [star_Γ]
  simp

/-- The map `a ↦ S.Γ a 0` is additive. -/
theorem Γ_zero_add (a a' : A) : S.Γ (a + a') 0 = S.Γ a 0 + S.Γ a' 0 := by
  rw [← Γ_add, add_zero]

/-- The map `a ↦ S.Γ a 0` commutes with scalar multiplication. -/
theorem Γ_zero_smul (c : ℂ) (a : A) : S.Γ (c • a) 0 = c • S.Γ a 0 := by
  rw [← Γ_smul, smul_zero]

/-- `S.Γ a 0` lies in the small algebra when `a` has degree zero. -/
theorem Γ_zero_mem_smallAlg {a : A} (ha : a ∈ S.gr 0) : S.Γ a 0 ∈ S.smallAlg :=
  S.mem_smallAlg_iff.mpr ⟨a, ha, rfl⟩

/-- `S.Γ a 0` lies in the twisted core when `a` has degree zero. -/
theorem Γ_zero_mem_twistedCore {a : A} (ha : a ∈ S.gr 0) : S.Γ a 0 ∈ S.twistedCore :=
  S.bigAlg_le_twistedCore (S.smallAlg_le_bigAlg (S.Γ_zero_mem_smallAlg ha))

/-- The trace of `Γ(a, 0)` is the weight of `a`. -/
theorem Tr_Γ_zero (a : A) : S.Tr (S.Γ a 0) = S.ω a := by
  have hd : (1 + (d : ℂ)) ≠ 0 := by
    have h : (0 : ℝ) < 1 + d := by linarith [d_pos]
    exact_mod_cast h.ne'
  rw [Tr_apply]
  simp only [Γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    map_zero, mul_zero, smul_zero, add_zero, S.ω_ρ]
  field_simp

/-! ### A sequence of orthogonal projections of the core -/

/-- The projection `t₀ⁿ s s⋆ t₀⋆ⁿ` of the part of degree `0`. -/
def towerProj (n : ℕ) : A :=
  wordUnit S.v (List.replicate n (some 0) ++ [none], List.replicate n (some 0) ++ [none])

/-- The tower projections have degree zero. -/
theorem towerProj_mem_gr (n : ℕ) : S.towerProj n ∈ S.gr 0 :=
  wordUnit_mem_graded (sub_self _)

/-- Each tower projection is idempotent. -/
theorem towerProj_mul_self (n : ℕ) : S.towerProj n * S.towerProj n = S.towerProj n := by
  unfold towerProj wordUnit
  rw [mul_assoc, ← mul_assoc (star _), S.cuntz.star_wordProd_mul_wordProd_of_length_eq rfl,
    if_pos rfl, one_mul]

/-- Distinct tower projections have product zero. -/
theorem towerProj_mul_of_ne {m n : ℕ} (h : m ≠ n) : S.towerProj m * S.towerProj n = 0 := by
  unfold towerProj wordUnit
  rw [mul_assoc, ← mul_assoc (star _),
    S.cuntz.star_wordProd_replicate_mul (by simp) h, zero_mul, mul_zero]

/-- The functional `S.ω` does not vanish on a tower projection. -/
theorem ω_towerProj_ne_zero (n : ℕ) : S.ω (S.towerProj n) ≠ 0 := by
  unfold towerProj
  rw [S.ω_wordUnit, if_pos rfl]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast d_pos.ne'
  exact pow_ne_zero _ (inv_ne_zero hd)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {D : TracialData K} (π : S.twistedCore →⋆ₐ[ℂ] D.alg)

/-! ### The small algebra in the tracial datum -/

/-- The linear map `a ↦ Γ(a, 0)` from the part of degree `0` to the twisted core. -/
noncomputable def coreΓ : S.gr 0 →ₗ[ℂ] S.twistedCore where
  toFun a := ⟨S.Γ a 0, S.Γ_zero_mem_twistedCore a.2⟩
  map_add' a b := Subtype.ext (S.Γ_zero_add a b)
  map_smul' c a := Subtype.ext (S.Γ_zero_smul c a)

/-- The matrix underlying `S.coreΓ a` is `S.Γ a 0`. -/
theorem coe_coreΓ (a : S.gr 0) : (S.coreΓ a : Matrix (Fin 2) (Fin 2) A) = S.Γ a 0 := rfl

/-- The image of `S.coreΓ a` under `π` lies in the algebra `S.algN π`. -/
theorem π_coreΓ_mem_algN (a : S.gr 0) : π (S.coreΓ a) ∈ S.algN π :=
  StarSubalgebra.mem_map.mpr
    ⟨S.coreΓ a, (StarSubalgebra.mem_comap _ _ _).mpr (S.Γ_zero_mem_smallAlg a.2), rfl⟩

/-- Every element of `S.algN π` is the image under `π` of some `S.coreΓ a`. -/
theorem exists_eq_π_coreΓ_of_mem_algN {b : D.alg} (hb : b ∈ S.algN π) :
    ∃ a : S.gr 0, b = π (S.coreΓ a) := by
  obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.mp hb
  obtain ⟨a, ha, hxa⟩ := S.mem_smallAlg_iff.mp ((StarSubalgebra.mem_comap _ _ _).mp hx)
  exact ⟨⟨a, ha⟩, congrArg π (Subtype.ext hxa)⟩

/-- The algebra `S.algN π` is contained in `S.algM π`. -/
theorem algN_le_algM : S.algN π ≤ S.algM π :=
  StarSubalgebra.map_mono (StarSubalgebra.comap_mono S.smallAlg_le_bigAlg)

/-- The map `a ↦ π (S.coreΓ a)` is multiplicative whenever the product has degree zero. -/
theorem π_coreΓ_mul (a b : S.gr 0) (hab : (a : A) * b ∈ S.gr 0) :
    π (S.coreΓ a) * π (S.coreΓ b) = π (S.coreΓ ⟨(a : A) * b, hab⟩) := by
  rw [← map_mul]
  exact congrArg π (Subtype.ext (S.Γ_zero_mul a b))

/-- The map `a ↦ π (S.coreΓ a)` commutes with adjoints whenever the adjoint has degree zero. -/
theorem star_π_coreΓ (a : S.gr 0) (ha : star (a : A) ∈ S.gr 0) :
    star (π (S.coreΓ a)) = π (S.coreΓ ⟨star (a : A), ha⟩) := by
  rw [← map_star]
  exact congrArg π (Subtype.ext (S.star_Γ_zero a))

/-- If `π` carries `S.Tr` to the trace of `D`, the trace of `π (S.coreΓ a)` is `S.ω a`. -/
theorem tr_π_coreΓ (hπ : ∀ T, D.tr (π T) = S.Tr T) (a : S.gr 0) :
    D.tr (π (S.coreΓ a)) = S.ω a := by
  rw [hπ, coe_coreΓ, Tr_Γ_zero]

/-- The von Neumann algebra of the small algebra is a factor: its trace is unique. -/
theorem isFactorB_subAlg_algN (hπ : ∀ T, D.tr (π T) = S.Tr T) :
    (D.subAlg (S.algN π)).IsFactorB := by
  refine TracialData.isFactor_subAlg_of_forall_functional _ (fun ψ hψ hC b hb => ?_)
  obtain ⟨C, hC⟩ := hC
  -- the functional on the core, extended to `A`
  obtain ⟨ψ', hψ'⟩ := LinearMap.exists_extend
    (ψ ∘ₗ (π.toAlgHom.toLinearMap ∘ₗ S.coreΓ) : S.gr 0 →ₗ[ℂ] ℂ)
  have hval : ∀ a : S.gr 0, ψ' a = ψ (π (S.coreΓ a)) := fun a =>
    LinearMap.congr_fun hψ' a
  have h0 : ∀ {a b : A}, a ∈ S.gr 0 → b ∈ S.gr 0 → a * b ∈ S.gr 0 := by
    intro a b ha hb
    have := S.cuntz.mul_mem_graded ha hb
    rwa [add_zero] at this
  have hstar : ∀ {a : A}, a ∈ S.gr 0 → star a ∈ S.gr 0 := by
    intro a ha
    have := star_mem_graded ha
    rwa [neg_zero] at this
  have key := S.eq_mul_ω_of_tracial ψ' (fun a ha b hb => ?_) ⟨C, fun a ha => ?_⟩
  · obtain ⟨a, rfl⟩ := S.exists_eq_π_coreΓ_of_mem_algN π hb
    have h1 := key a a.2
    have hone : ψ' 1 = ψ 1 := by
      have h2 := hval ⟨1, one_mem_graded⟩
      have h3 : S.coreΓ ⟨1, one_mem_graded⟩ = 1 := Subtype.ext S.Γ_one
      rw [h3, map_one π] at h2
      exact h2
    rw [← hval, h1, hone, S.tr_π_coreΓ π hπ]
  · have h1 := hval ⟨a * b, h0 ha hb⟩
    have h2 := hval ⟨b * a, h0 hb ha⟩
    rw [h1, h2, ← S.π_coreΓ_mul π ⟨a, ha⟩ ⟨b, hb⟩, ← S.π_coreΓ_mul π ⟨b, hb⟩ ⟨a, ha⟩]
    exact hψ _ (S.π_coreΓ_mem_algN π _) _ (S.π_coreΓ_mem_algN π _)
  · have h1 := hval ⟨a, ha⟩
    have h2 := hC _ (S.π_coreΓ_mem_algN π ⟨a, ha⟩)
    rw [S.star_π_coreΓ π ⟨a, ha⟩ (hstar ha),
      S.π_coreΓ_mul π ⟨star a, hstar ha⟩ ⟨a, ha⟩ (h0 (hstar ha) ha), S.tr_π_coreΓ π hπ] at h2
    rw [h1]
    exact h2

/-- The von Neumann algebra of the small algebra is infinite-dimensional. -/
theorem not_finiteDimensional_subAlg_algN (hπ : ∀ T, D.tr (π T) = S.Tr T) :
    ¬ FiniteDimensional ℂ (D.subAlg (S.algN π)).toStarSubalgebra := by
  refine TracialData.not_finiteDimensional_subAlg_of_orthogonal _
    (fun n => π (S.coreΓ ⟨S.towerProj n, S.towerProj_mem_gr n⟩))
    (fun n => S.π_coreΓ_mem_algN π _) (fun m n hmn => ?_) (fun n => ?_)
  · have h0 : S.towerProj m * S.towerProj n ∈ S.gr 0 := by
      rw [S.towerProj_mul_of_ne hmn]
      exact zero_mem _
    rw [S.π_coreΓ_mul π _ _ h0]
    have h1 : (⟨S.towerProj m * S.towerProj n, h0⟩ : S.gr 0) = 0 :=
      Subtype.ext (S.towerProj_mul_of_ne hmn)
    rw [h1, map_zero, map_zero]
  · have h0 : S.towerProj n * S.towerProj n ∈ S.gr 0 := by
      rw [S.towerProj_mul_self]
      exact S.towerProj_mem_gr n
    rw [S.π_coreΓ_mul π _ _ h0, S.tr_π_coreΓ π hπ]
    simp only [S.towerProj_mul_self]
    exact S.ω_towerProj_ne_zero n

/-- **The small von Neumann algebra of the model is a factor of type II₁.** -/
theorem isIIOneFactor_subAlg_algN (hπ : ∀ T, D.tr (π T) = S.Tr T) :
    (D.subAlg (S.algN π)).IsIIOneFactor :=
  ⟨S.isFactorB_subAlg_algN π hπ, S.not_finiteDimensional_subAlg_algN π hπ, _,
    TracialData.isTrace_subAlg _⟩

/-- **The big von Neumann algebra of the model is hyperfinite.** -/
theorem isHyperfiniteB_subAlg_algM : (D.subAlg (S.algM π)).IsHyperfiniteB := by
  obtain ⟨G, hG, hfin, hmem⟩ :=
    S.cuntz.exists_starSubalgebra_matrix letterWeight_pos (J := Fin 2) ![0, 1]
  refine TracialData.isHyperfiniteB_subAlg _
    (fun n => ((G n).comap S.twistedCore.subtype).map π)
    (fun m n h => StarSubalgebra.map_mono (StarSubalgebra.comap_mono (hG h))) (fun n => ?_)
    (fun b hb => ?_)
  · have := hfin n
    let f : ((G n).comap S.twistedCore.subtype) →ₗ[ℂ] G n :=
      { toFun := fun x => ⟨(x : S.twistedCore), (StarSubalgebra.mem_comap _ _ _).mp x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf : Function.Injective f := fun x y hxy =>
      Subtype.ext (Subtype.ext (congrArg (fun z : G n => (z : Matrix (Fin 2) (Fin 2) A)) hxy))
    have hfd : FiniteDimensional ℂ ((G n).comap S.twistedCore.subtype) :=
      FiniteDimensional.of_injective f hf
    let g : ((G n).comap S.twistedCore.subtype) →ₗ[ℂ]
        (((G n).comap S.twistedCore.subtype).map π) :=
      { toFun := fun x => ⟨π x, StarSubalgebra.mem_map.mpr ⟨x, x.2, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add π _ _)
        map_smul' := fun c x => Subtype.ext (map_smul π c _) }
    have hg : Function.Surjective g := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
    exact Module.Finite.of_surjective g hg
  · obtain ⟨x, -, rfl⟩ := StarSubalgebra.mem_map.mp hb
    obtain ⟨h00, h01, h10, h11⟩ := S.mem_twistedCore_iff.mp x.2
    obtain ⟨m, hm⟩ := (hmem (x : Matrix (Fin 2) (Fin 2) A)).mpr (fun i j => by
      fin_cases i <;> fin_cases j
      · simpa using h00
      · simpa using h01
      · simpa using h10
      · simpa using h11)
    exact ⟨m, StarSubalgebra.mem_map.mpr ⟨x, (StarSubalgebra.mem_comap _ _ _).mpr hm, rfl⟩⟩

/-- **The big von Neumann algebra of the model is infinite-dimensional.** -/
theorem not_finiteDimensional_subAlg_algM (hπ : ∀ T, D.tr (π T) = S.Tr T) :
    ¬ FiniteDimensional ℂ (D.subAlg (S.algM π)).toStarSubalgebra := by
  intro hfin
  refine S.not_finiteDimensional_subAlg_algN π hπ ?_
  have hle : (D.subAlg (S.algN π)).toStarSubalgebra ≤ (D.subAlg (S.algM π)).toStarSubalgebra :=
    TracialData.subAlg_mono (S.algN_le_algM π)
  exact FiniteDimensional.of_injective (StarSubalgebra.inclusion hle).toAlgHom.toLinearMap
    (StarSubalgebra.inclusion_injective hle)

end IzumiSystem

end Haagerup
