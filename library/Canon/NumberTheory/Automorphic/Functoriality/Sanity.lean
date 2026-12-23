import Canon.Lemmas.ComplementaryLemmas.Automorphic.CompletedLFunction
import Canon.Lemmas.ComplementaryLemmas.Automorphic.SphericalVector
import Canon.NumberTheory.Automorphic.Functoriality
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.Logic.Equiv.Fin.Rotate

noncomputable section

open Filter NumberField IsDedekindDomain

/-- `det(1 - t • (a • 1)) = 1 - t a` on the line `ℂ`. -/
theorem det_one_sub_smul_smul_one (t a : ℂ) :
    LinearMap.det (1 - t • (a • (1 : Module.End ℂ ℂ))) = 1 - t * a := by
  rw [smul_smul, show (1 : Module.End ℂ ℂ) - (t * a) • 1 = (1 - t * a) • 1 by
    rw [sub_smul, one_smul], LinearMap.det_smul, Module.finrank_self, pow_one, map_one, mul_one]

/-- The scalar representation `u ↦ u • 1` of `ℂˣ` on `ℂ`, as a twist of the trivial one. -/
theorem twist_trivial_id_apply (u : ℂˣ) :
    (Representation.trivial ℂ ℂˣ ℂ).twist (MonoidHom.id ℂˣ) u = (u : ℂ) • (1 : Module.End ℂ ℂ) :=
  rfl

/-- Every `g ∈ GL_n(R)` lies in the standard parabolic of the one-block composition `(n)`. -/
theorem mem_standardParabolic_single {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (g : GL (Fin n) R) :
    g ∈ Matrix.GeneralLinearGroup.standardParabolic (Composition.single n hn) R :=
  fun i j h => absurd h <| by
    have hl : ((Composition.single n hn).index j : ℕ) = (Composition.single n hn).index i := by
      have := ((Composition.single n hn).index j).2
      have := ((Composition.single n hn).index i).2
      simp only [Composition.single_length] at *
      omega
    exact (Fin.ext hl).not_lt

namespace Representation

/-- For the trivial `r` on `ℂ`, `q_v = 2`, `s = 1`: `L = (1 - 2⁻¹)⁻¹ = 2`, the Euler
factor of `ζ` at `2`.
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
theorem unramifiedLFactor_trivial_two :
    (trivial ℂ Unit ℂ).unramifiedLFactor () 2 1 = 2 := by
  have h := det_one_sub_smul_smul_one ((2 : ℂ) ^ (-1 : ℂ)) 1
  rw [one_smul, mul_one] at h
  rw [unramifiedLFactor, show (trivial ℂ Unit ℂ) () = 1 from rfl, Nat.cast_ofNat, h,
    Complex.cpow_neg_one]
  norm_num

/-- Agreement with `LinearMap.det`: for the trivial `r` on `ℂ`, `q = 2`, `s = 1`, the factor is
the inverse determinant of `1 - 2⁻¹ • 1 = 2⁻¹ • 1` (a `+` sign would give `3/2 • 1`).
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
theorem unramifiedLFactor_trivial_eq_det :
    (trivial ℂ Unit ℂ).unramifiedLFactor () 2 1 =
      (LinearMap.det ((2 : ℂ)⁻¹ • (1 : Module.End ℂ ℂ)))⁻¹ := by
  rw [unramifiedLFactor, show (trivial ℂ Unit ℂ) () = 1 from rfl, Nat.cast_ofNat,
    Complex.cpow_neg_one]
  congr 2
  rw [sub_eq_iff_eq_add, ← add_smul]
  norm_num

/-- Characterisation: for `ᴸG = ℂˣ` acting on `ℂ` by scalars, `L(s) = (1 - u q^{-s})⁻¹` at the
class `u` (arithmetic: `r(c_v)`, not `r(c_v)⁻¹`).
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
theorem unramifiedLFactor_scalar (u : ℂˣ) (q : ℕ) (s : ℂ) :
    ((trivial ℂ ℂˣ ℂ).twist (MonoidHom.id ℂˣ)).unramifiedLFactor u q s =
      (1 - (q : ℂ) ^ (-s) * u)⁻¹ := by
  rw [unramifiedLFactor, twist_trivial_id_apply, det_one_sub_smul_smul_one]

/-- The partial L-function of the trivial representation of `ᴸGL_1` over all primes
(`c_p = 1`, `q_p = p`) is `ζ(s)` for `Re s > 1` (Euler product).
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
theorem partialLFunction_trivial_eq_riemannZeta (s : ℂ) (hs : 1 < s.re) :
    (trivial ℂ Unit ℂ).partialLFunction (fun _ : Nat.Primes => ()) (fun p => p) s =
      riemannZeta s := by
  rw [← riemannZeta_eulerProduct_tprod hs]
  refine tprod_congr fun p => ?_
  have h := det_one_sub_smul_smul_one ((p : ℂ) ^ (-s)) 1
  rw [one_smul, mul_one] at h
  rw [unramifiedLFactor, show (trivial ℂ Unit ℂ) () = 1 from rfl, h]

/-- Degenerate: with no places (`S` everything), `L^S(s, π, r) = 1`.
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
theorem partialLFunction_empty {L V : Type*} [Group L] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (r : Representation ℂ L V) (c : Empty → L) (q : Empty → ℕ) (s : ℂ) :
    r.partialLFunction c q s = 1 :=
  tprod_empty

/-- In `Perm (Fin 3)`, conjugating by the rotation `σ = finRotate 3` sends
`τ = (0 1)` to `σ τ σ⁻¹ = (1 2)`, so `r^σ((0 1)) = r((1 2))` (not `r((0 2))`, which `σ⁻¹ τ σ`
would give).
Catalogue: nt-con-cyclic-extension-e-f-of-prime-degree-notation-r-r-bijections. -/
theorem conjugateNormal_finRotate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) V) :
    r.conjugateNormal (finRotate 3) ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩ =
      r ⟨Equiv.swap 1 2, Subgroup.mem_top _⟩ := by
  simp only [conjugateNormal, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
  congr 1
  ext1
  rw [MulAut.conjNormal_apply]
  decide

/-- Degenerate: conjugation by `σ = 1` is the identity bijection.
Catalogue: nt-con-cyclic-extension-e-f-of-prime-degree-notation-r-r-bijections. -/
theorem conjugateNormal_one {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {H : Subgroup G}
    [H.Normal] (r : Representation ℂ H V) : r.conjugateNormal 1 = r := by
  ext τ v
  simp only [conjugateNormal, map_one, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, MulAut.coe_one, Function.comp_apply, id_eq]

/-- Agreement (base change is Mathlib's `Rep.res`): restricting to `H = Γ_E` kills a twist by
a character `η` trivial on `H`, `(r_ℓ ⊗ η)|_{Γ_E} = r_ℓ|_{Γ_E}`.
Catalogue: nt-con-base-change-galois-representations. -/
theorem rep_res_twist_eq {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (η : G →* ℂˣ) (H : Subgroup G) (hη : ∀ h ∈ H, η h = 1) :
    (Rep.res H.subtype (Rep.of (ρ.twist η))).ρ = (Rep.res H.subtype (Rep.of ρ)).ρ := by
  ext h v
  simp only [twist, MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_subtype,
    Function.comp_apply, hη h h.2, Units.val_one, one_smul]

/-- Characterisation (`c = (n)`): the Levi projection of `P = GL_n(R)` is `g` itself up to the
reindexing `Fin n_1 = Fin n`, so it keeps `det g` (the trivial projection would give `1`).
Catalogue: nt-def-isobaric-sum. -/
theorem det_standardLeviProjection_single {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup.standardParabolic (Composition.single n hn) R)
    (i : Fin (Composition.single n hn).length) :
    (Matrix.GeneralLinearGroup.standardLeviProjection (Composition.single n hn) R g i).det =
      (g : GL (Fin n) R).det := by
  obtain ⟨i, hi⟩ := i
  obtain rfl : i = 0 := by simp only [Composition.single_length] at hi; omega
  have he : ⇑((Composition.single n hn).embedding ⟨0, hi⟩) =
      ⇑(finCongr (Composition.single_blocksFun hn ⟨0, hi⟩)) :=
    funext fun j => Fin.ext <| by
      simp only [Composition.coe_embedding, Composition.sizeUpTo_zero, zero_add, finCongr_apply,
        Fin.val_cast]
  ext
  simp only [Matrix.GeneralLinearGroup.val_det_apply]
  show Matrix.det (Matrix.submatrix _ _ _) = _
  rw [he, Matrix.det_submatrix_equiv_self]

end Representation

namespace ComplementaryLemmas.Isobaric

open scoped TensorProduct Topology

/-- A tensor product of copies of `ℂ` is a line: `x = (∏ x_i) (1 ⊗ ⋯ ⊗ 1)`. -/
theorem eq_smul_tprod_one {ι : Type*} [Fintype ι] (x : ⨂[ℂ] _ : ι, ℂ) :
    x = PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℂ ι ℂ) x •
      PiTensorProduct.tprod ℂ (fun _ => (1 : ℂ)) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r z =>
    rw [map_smul, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply, smul_assoc,
      ← MultilinearMap.map_smul_univ]
    simp
  | add x y hx hy => rw [map_add, add_smul, ← hx, ← hy]

/-- The lower unipotent matrix `[[1, 0], [a, 1]]`. -/
def lowerUnipotent {R : Type*} [CommRing R] (a : R) : GL (Fin 2) R where
  val := !![1, 0; a, 1]
  inv := !![1, 0; -a, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

theorem map_lowerUnipotent {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    Matrix.GeneralLinearGroup.map φ (lowerUnipotent a) = lowerUnipotent (φ a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotent]

theorem lowerUnipotent_zero {R : Type*} [CommRing R] : lowerUnipotent (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotent]

/-- The blocks of a composition follow one another. -/
theorem lt_of_index_lt {n : ℕ} {c : Composition n} {i j : Fin n} (h : c.index j < c.index i) :
    j < i :=
  Fin.lt_def.2 <| (c.lt_sizeUpTo_index_succ j).trans_le <|
    (c.monotone_sizeUpTo (Nat.succ_le_of_lt h)).trans (c.sizeUpTo_index_le i)

/-- The Borel subgroup of `GL_2` consists of the matrices with lower left entry zero. -/
theorem mem_standardParabolic_ones_two {R : Type*} [CommRing R] {g : GL (Fin 2) R}
    (hg : (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    g ∈ Matrix.GeneralLinearGroup.standardParabolic (Composition.ones 2) R := by
  intro i j hij
  have := lt_of_index_lt hij
  fin_cases i <;> fin_cases j <;> first | exact hg | exact absurd this (by decide)

variable {F : Type} [Field F] [NumberField F]

theorem contentPow_zero : (contentPow 0 : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ) = 1 := by
  ext x
  simp [contentPow]

/-- `δ_P = 1` for `P = GL_n`. -/
theorem sqrtModulus_single {n : ℕ} (hn : 0 < n) :
    (sqrtModulus (Composition.single n hn) :
      Matrix.GeneralLinearGroup.standardParabolic _ (AdeleRing (𝓞 F) F) →* ℂˣ) = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  have hi : (i : ℕ) = 0 := by
    have := i.2
    simp only [Composition.single_length] at this
    omega
  have h1 : (Composition.single n hn).sizeUpTo 1 = n := by
    simpa using (Composition.single n hn).sizeUpTo_length
  rw [hi, zero_add, h1, Composition.sizeUpTo_zero]
  simp [contentPow_zero]

/-- `δ_P^{1/2}(x) = |x_{11} / x_{22}|^{1/2}` for the Borel subgroup of `GL_2`. -/
theorem sqrtModulus_ones_two
    (x : Matrix.GeneralLinearGroup.standardParabolic (Composition.ones 2) (AdeleRing (𝓞 F) F)) :
    sqrtModulus (Composition.ones 2) x =
      contentPow (1 / 2) (Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.standardLeviProjection _ _ x ⟨0, by decide⟩)) *
      contentPow (-1 / 2) (Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.standardLeviProjection _ _ x ⟨1, by decide⟩)) :=
  SphericalVector.sqrtModulus_ones_two x

/-- The sum of two trivial characters of `GL_1` is not zero: it contains the spherical vector, which
has no zero on `GL_2(𝔸_F)`. -/
theorem exists_mem_space_forall_ne_zero :
    ∃ f ∈ space (F := F) (Composition.ones 2) (fun i => Representation.trivial ℂ
      (GL (Fin ((Composition.ones 2).blocksFun i)) (AdeleRing (𝓞 F) F)) ℂ), ∀ g, f g ≠ 0 :=
  ⟨SphericalVector.sphericalVector, SphericalVector.sphericalVector_mem_space,
    SphericalVector.sphericalVector_ne_zero⟩

open scoped Classical in
/-- A function in the sum of two characters of `GL_1` that vanishes off the Borel subgroup is zero:
the sum consists of smooth functions, and the Borel subgroup is not open. -/
theorem eq_zero_of_support_subset
    {π : ∀ i, Representation ℂ (GL (Fin ((Composition.ones 2).blocksFun i)) (AdeleRing (𝓞 F) F)) ℂ}
    {f : GL (Fin 2) (AdeleRing (𝓞 F) F) → ⨂[ℂ] _ : Fin (Composition.ones 2).length, ℂ}
    (hf : f ∈ space (Composition.ones 2) π)
    (h : ∀ g : GL (Fin 2) (AdeleRing (𝓞 F) F),
      (g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 1 0 ≠ 0 → f g = 0) : f = 0 := by
  obtain ⟨φ, hφ, e⟩ := hf.2.2 (fun _ => ContinuousLinearMap.id ℂ ℂ) 1
  -- the adèle with archimedean part `t` and finite part `0`
  let a (t : ℝ) : AdeleRing (𝓞 F) F :=
    ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (t • 1), 0)
  have ha (t : ℝ) : archimedeanPart F (a t) = t • 1 :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply _
  have ha' (t : ℝ) : finitePart F (a t) = 0 := rfl
  have hφt (t : ℝ) (ht : t ≠ 0) : φ ![![1, 0], ![t • 1, 1]] = 0 := by
    have := e (lowerUnipotent (a t)) (by rw [map_lowerUnipotent, ha', lowerUnipotent_zero])
    rw [map_lowerUnipotent, ha, h, map_zero] at this
    · exact this.symm
    · intro h0
      have h1 : archimedeanPart F (a t) = 0 := by
        rw [show a t = 0 from h0, map_zero]
      rw [ha] at h1
      exact one_ne_zero ((smul_eq_zero_iff_right ht).1 h1)
  have h1 : f 1 = 0 := by
    have hψ : Continuous fun t : ℝ => φ ![![1, 0], ![t • 1, 1]] := by
      refine hφ.continuousOn.comp_continuous (continuous_pi fun i => continuous_pi fun j => ?_)
        fun t => (lowerUnipotent (t • (1 : mixedEmbedding.mixedSpace F))).isUnit
      fin_cases i <;> fin_cases j
      · exact continuous_const
      · exact continuous_const
      · exact continuous_id.smul continuous_const
      · exact continuous_const
    have h0 := congrFun (hψ.ext_on (dense_compl_singleton (0 : ℝ)) continuous_const hφt) 0
    have h1 := e 1 (map_one _)
    rw [eq_smul_tprod_one (f 1)]
    refine (congrArg (· • _) (h1.trans ?_)).trans (zero_smul _ _)
    refine (congrArg φ (funext fun i => funext fun j => ?_)).trans h0
    rw [map_one]
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact (zero_smul ℝ _).symm
    · rfl
  funext g
  by_cases hg : (g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 1 0 = 0
  · have := hf.1 ⟨g, mem_standardParabolic_ones_two hg⟩ 1
    rw [mul_one, h1, map_zero] at this
    exact this
  · exact h g hg

variable {n : ℕ} {c : Composition n} {W : Fin c.length → Type*} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, NormedSpace ℂ (W i)]
  {π : ∀ i, Representation ℂ (GL (Fin (c.blocksFun i)) (AdeleRing (𝓞 F) F)) (W i)}

/-- The transformation rule of the functions in an isobaric sum. -/
theorem apply_mul {f : GL (Fin n) (AdeleRing (𝓞 F) F) → ⨂[ℂ] i, W i} (hf : f ∈ space c π)
    (x : Matrix.GeneralLinearGroup.standardParabolic c (AdeleRing (𝓞 F) F)) (g) :
    f (x * g) = (sqrtModulus c x : ℂ) • PiTensorProduct.map
      (fun i => π i (Matrix.GeneralLinearGroup.standardLeviProjection c _ x i)) (f g) :=
  hf.1 x g

end ComplementaryLemmas.Isobaric

namespace Representation

open ComplementaryLemmas.Isobaric

/-- Test (`p = 1`): the isobaric sum of one representation `π_1 = χ ∘ det` of `GL_n(𝔸_F)` acts as
`π_1`: `(g · f)(1) = χ(det g) f(1)`.
Catalogue: nt-def-isobaric-sum. -/
theorem isobaricSum_single {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : 0 < n)
    (χ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (f) :
    (isobaricSum (Composition.single n hn) (fun i => (trivial ℂ
      (GL (Fin ((Composition.single n hn).blocksFun i)) (AdeleRing (𝓞 F) F)) ℂ).twist
        (χ.comp Matrix.GeneralLinearGroup.det)) g f).1 1 =
      PiTensorProduct.map (fun _ => ((χ g.det : ℂˣ) : ℂ) • (1 : Module.End ℂ ℂ)) (f.1 1) := by
  have h := apply_mul f.2 ⟨g, mem_standardParabolic_single hn g⟩ 1
  rw [mul_one, sqrtModulus_single, MonoidHom.one_apply, Units.val_one, one_smul] at h
  change f.1 (1 * g) = _
  rw [one_mul]
  refine h.trans (congrArg (fun φ => PiTensorProduct.map φ (f.1 1)) (funext fun i => ?_))
  rw [← det_standardLeviProjection_single hn ⟨g, mem_standardParabolic_single hn g⟩ i]
  rfl

end Representation

namespace Matrix.GeneralLinearGroup

/-- For `c = (1, 1)` (the Borel of `GL_2`), the second Levi block of `g = [[a, b], [0, d]]`
is `(d)`, the entry `g₁₁` (not `1`, nor the first block `(a)`).
Catalogue: nt-def-isobaric-sum. -/
theorem standardLeviProjection_ones_two {R : Type*} [CommRing R]
    (g : standardParabolic (Composition.ones 2) R) :
    (standardLeviProjection (Composition.ones 2) R g ⟨1, by decide⟩).val ⟨0, by decide⟩
      ⟨0, by decide⟩ = ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1 :=
  rfl

end Matrix.GeneralLinearGroup

namespace LanglandsDual

/-- `Λ(s) = π^{-s/2}Γ(s/2)ζ(s)` satisfies the functional equation with `ε = 1`,
`S = ∅` (`G = GL_1`, `r` trivial, `r^∨ = r`).
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
theorem isGlobalFunctionalEquation_completedRiemannZeta :
    IsGlobalFunctionalEquation (∅ : Finset Unit) (fun _ => id) (fun _ => id) (fun _ _ => 1)
      completedRiemannZeta completedRiemannZeta := by
  have h := ComplementaryLemmas.meromorphic_completedRiemannZeta
  refine ⟨fun _ _ => rfl, ?_, ?_, Eventually.of_forall fun s => ?_⟩
  · simpa using h
  · simpa using h
  · simp [completedRiemannZeta_one_sub]

/-- `ε` is the product of the local `ε_v`: two places, both in `S` (with `L_v = 1`), with
`ε = 2` and `ε = 1/2` give `ε = 1`, so `Λ` still satisfies the functional equation (a sum `5/2`
would not).
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
theorem isGlobalFunctionalEquation_two_places :
    IsGlobalFunctionalEquation (Finset.univ : Finset Bool) (fun _ _ => 1) (fun _ _ => 1)
      (fun v _ => if v then 2 else 1 / 2) completedRiemannZeta completedRiemannZeta := by
  have h := ComplementaryLemmas.meromorphic_completedRiemannZeta
  refine ⟨fun v hv => absurd (Finset.mem_univ v) hv, ?_, ?_, Eventually.of_forall fun s => ?_⟩
  · simpa using h
  · simpa using h
  · rw [finprod_eq_prod_of_fintype, Fintype.prod_bool]
    norm_num [completedRiemannZeta_one_sub]

/-- Non-instance: `ε_v = 2` at every `v ∈ ℕ`, `S = ∅`: the product `∏_v ε_v` is infinite, and
`ε_v ≠ 1` at the unramified `v ∉ S` (`∏ᶠ` alone would read it as `1` and accept `Λ`).
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
theorem not_isGlobalFunctionalEquation_nat_two :
    ¬ IsGlobalFunctionalEquation (∅ : Finset ℕ) (fun _ => id) (fun _ => id) (fun _ _ => 2)
      completedRiemannZeta completedRiemannZeta := fun h => by
  have := congrFun (h.1 0 (Finset.notMem_empty 0)) 0
  norm_num at this

/-- Non-instance: `L(s) = s` (with `ε = 1`, `S = ∅`) does not satisfy `L(s) = ε L(1 - s)`: the two
sides agree at `s = 1/2` only.
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
theorem not_isGlobalFunctionalEquation_id :
    ¬ IsGlobalFunctionalEquation (∅ : Finset Unit) (fun _ => id) (fun _ => id) (fun _ _ => 1)
      id id := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨s, hs, hs2⟩ :=
    ((ComplementaryLemmas.eventually_codiscrete_iff.1 h (1 / 2)).and eventually_mem_nhdsWithin).exists
  simp at hs
  refine hs2 ?_
  rw [Set.mem_singleton_iff]
  linear_combination hs / 2

variable {ι L R : Type*} [Group L]

/-- For `G' = G`, `ρ = id`, functoriality holds with `π = π'`.
Catalogue: nt-def-langlands-functoriality-2. -/
theorem functoriality_id (P : Set R) (c : R → Germ (cofinite : Filter ι) (ConjClasses L)) :
    Functoriality (MonoidHom.id L) P c P c := by
  intro π hπ
  refine ⟨π, hπ, ?_⟩
  induction c π using Filter.Germ.inductionOn with
  | h f =>
    rw [Filter.Germ.map_coe]
    congr 1
    funext v
    obtain ⟨a, ha⟩ := ConjClasses.mk_surjective (f v)
    simp only [Function.comp_apply, ← ha]
    rfl

/-- Non-instance: no automorphic `π` of `G` (`P = ∅`) — functoriality fails for any `π'`.
Catalogue: nt-def-langlands-functoriality-2. -/
theorem not_functoriality_empty {L' : Type*} [Group L'] (ρ : L' →* L)
    (c' : Unit → Germ (cofinite : Filter ι) (ConjClasses L'))
    (c : R → Germ (cofinite : Filter ι) (ConjClasses L)) :
    ¬ Functoriality ρ {()} c' (∅ : Set R) c := by
  intro h
  obtain ⟨π, hπ, -⟩ := h () rfl
  exact hπ

/-- Test (fails here): in `ℤ/2`, `ρ = id`, `c'(π') ≡ [1̄]` and `c(π) ≡ [0̄]`: `c(π) ≠ ρ(c(π'))`.
Catalogue: nt-def-langlands-functoriality-2. -/
theorem not_functoriality_zmod_two :
    ¬ Functoriality (MonoidHom.id (Multiplicative (ZMod 2))) {()}
      (fun _ => ((ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 2)) :
        ConjClasses (Multiplicative (ZMod 2))) : Germ (cofinite : Filter ℕ) _))
      {()} (fun _ => ((ConjClasses.mk 1 : ConjClasses (Multiplicative (ZMod 2))) :
        Germ (cofinite : Filter ℕ) _)) := by
  intro h
  obtain ⟨_, -, h⟩ := h () rfl
  rw [Filter.Germ.map_const, Filter.Germ.const_inj] at h
  exact absurd (ConjClasses.mk_eq_mk_iff_isConj.1 h) (by rw [isConj_iff_eq]; decide)

/-- Test (holds here): `X = Φ`, `rec = rec' = id`, `ρ_v = id`, `T = id`, components matching.
Catalogue: nt-def-local-langlands-functoriality. -/
theorem isLocalFunctorialTransfer_id {X : Type*} (P' : Set R) (loc : R → X) :
    IsLocalFunctorialTransfer id id id id P' id loc loc :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Non-instance: `T ≡ true` on `Bool` does not match parameters (`rec = id`, `ρ_v = id`).
Catalogue: nt-def-local-langlands-functoriality. -/
theorem not_isLocalFunctorialTransfer_const :
    ¬ IsLocalFunctorialTransfer (id : Bool → Bool) id id (fun _ => true) (∅ : Set Unit) id
      (fun _ => true) (fun _ => true) :=
  fun h => absurd (h.1 false) (by decide)

/-- Non-instance: parameters match (`T = id`) but the global correspondence is incompatible
with `T`: `(glob π')_v = ¬ π'_v ≠ T(π'_v)`.
Catalogue: nt-def-local-langlands-functoriality. -/
theorem not_isLocalFunctorialTransfer_incompatible :
    ¬ IsLocalFunctorialTransfer (id : Bool → Bool) id id id (Set.univ : Set Bool) id id not :=
  fun h => absurd (h.2 true trivial) (by decide)

/-- Test (holds here): `Γ = ᴸG = ℤ/2`, `ρ = id`, `Frob_v = 1̄` at every `v`; `π` with
`c_v(π) = [1̄] = ρ(Frob_v)` (the trivial class `[0̄]` would not do).
Catalogue: nt-def-langlands-s-conjecture-on-galois-representations. -/
theorem galoisFunctoriality_zmod_two :
    GaloisFunctoriality (MonoidHom.id (Multiplicative (ZMod 2)))
      (MonoidHom.id (Multiplicative (ZMod 2))) rfl
      (fun _ : ℕ => ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 2))) {()}
      (fun _ => ((ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 2)) :
        ConjClasses (Multiplicative (ZMod 2))) : Germ (cofinite : Filter ℕ) _)) := by
  intro _ _
  refine ⟨(), rfl, ?_⟩
  beta_reduce
  rw [Filter.Germ.map_coe]
  rfl

/-- Non-instance: with no automorphic `π` (`P = ∅`) the conjecture, as we formalise it, fails.
Catalogue: nt-def-langlands-s-conjecture-on-galois-representations. -/
theorem not_galoisFunctoriality_empty {Γ : Type*} [Group Γ] (p : L →* Γ) (ρ : Γ →* L)
    (hρ : p.comp ρ = MonoidHom.id Γ) (frob : ι → ConjClasses Γ)
    (c : R → Germ (cofinite : Filter ι) (ConjClasses L)) :
    ¬ GaloisFunctoriality p ρ hρ frob ∅ c := by
  intro h
  obtain ⟨π, hπ, -⟩ := h () rfl
  exact hπ

/-- Test (fails here): over `K = F = ℚ`, with no automorphic `π` (`P = ∅`), no `π` matches.
Catalogue: nt-def-langlands-s-conjecture-on-galois-representations-2. -/
theorem not_galoisReciprocityGL_empty (r : Gal(ℚ/ℚ) →* GL (Fin 2) ℂ)
    (c : Unit → Germ (cofinite : Filter (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (ConjClasses (GL (Fin 2) ℂ))) :
    ¬ GaloisReciprocityGL r (∅ : Set Unit) c := by
  rintro ⟨π, hπ, -⟩
  exact hπ

/-- Test (holds here): `F = K`, `r` the trivial representation of `Gal(K/K) = 1` on `GL_1(ℂ)`,
and `π` with `c_v(π) = [1]` at every prime: `σ = 1` is the arithmetic Frobenius at `Q = v`, since
`x ^ N(v) ≡ x` mod `v`. Fails for a definition that asks of `σ` a condition no Frobenius meets.
Catalogue: nt-def-langlands-s-conjecture-on-galois-representations-2. -/
theorem galoisReciprocityGL_self (K : Type*) [Field K] [NumberField K] :
    GaloisReciprocityGL (F := K) (1 : Gal(K/K) →* GL (Fin 1) ℂ) ({()} : Set Unit)
      (fun _ => ((fun _ => ConjClasses.mk 1 :
        IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ConjClasses (GL (Fin 1) ℂ)) : Germ _ _)) := by
  have hv (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : v.asIdeal.under (𝓞 K) = v.asIdeal := by
    ext x; exact Iff.rfl
  refine ⟨(), rfl, _, rfl, Eventually.of_forall fun v =>
    ⟨1, v.asIdeal, v.isPrime, ⟨(hv v).symm⟩, ?_, rfl⟩⟩
  intro x
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  erw [hv]
  rw [MulSemiringAction.toAlgHom_apply, one_smul, ← Ideal.Quotient.eq, map_pow,
    Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- Characterisation: a `π ∈ P` whose family `c(π) = [f]` is `r(Frob_v)` at EVERY prime is a
witness (the exceptional finite set may be empty).
Catalogue: nt-def-langlands-s-conjecture-on-galois-representations-2. -/
theorem galoisReciprocityGL_of_forall {K F : Type*} [Field K] [Field F] [NumberField K]
    [NumberField F] [Algebra K F] [IsGalois K F] {n : ℕ} (r : Gal(F/K) →* GL (Fin n) ℂ)
    (P : Set R) (c : R → Germ (cofinite : Filter (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
      (ConjClasses (GL (Fin n) ℂ))) (π : R) (hπ : π ∈ P)
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ConjClasses (GL (Fin n) ℂ)) (hf : ↑f = c π)
    (hfrob : ∀ v, ∃ (σ : Gal(F/K)) (Q : Ideal (𝓞 F)), Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧
      IsArithFrobAt (𝓞 K) σ Q ∧ f v = ConjClasses.mk (r σ)) :
    GaloisReciprocityGL r P c :=
  ⟨π, hπ, f, hf, Eventually.of_forall hfrob⟩

end LanglandsDual

namespace ComplementaryLemmas

open Complex LanglandsDual

/-- The Riemann zeta function, with the factor `Γ_ℝ(s) = π^{-s/2}Γ(s/2)` at the infinite place and
`ε = 1`, satisfies the functional equation, although `Γ_ℝ` has poles where `ζ` vanishes.
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
theorem isGlobalFunctionalEquation_riemannZeta :
    IsGlobalFunctionalEquation ({none} : Finset (Option Nat.Primes)) (fun _ => Gammaℝ)
      (fun _ => Gammaℝ) (fun _ _ => 1) riemannZeta riemannZeta := by
  have h := eventually_codiscrete_Gammaℝ_mul_riemannZeta
  have hm : Meromorphic fun s => Gammaℝ s * riemannZeta s :=
    meromorphic_completedRiemannZeta.congr_codiscrete (h.mono fun s hs => hs.symm)
  refine ⟨fun _ _ => rfl, by simpa using hm, by simpa using hm, ?_⟩
  filter_upwards [h, eventually_codiscrete_one_sub h] with s hs hs'
  simp [hs, hs', completedRiemannZeta_one_sub]

/-- The functional equation is an equality of numbers at every `s` where both sides are continuous,
so away from the poles.
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
theorem eq_of_isGlobalFunctionalEquation {ι : Type*} {S : Finset ι} {Lv Ld ε : ι → ℂ → ℂ}
    {LS LSd : ℂ → ℂ} (h : IsGlobalFunctionalEquation S Lv Ld ε LS LSd) {s : ℂ}
    (h₁ : ContinuousAt (fun s => (∏ v ∈ S, Lv v s) * LS s) s)
    (h₂ : ContinuousAt
      (fun s => (∏ᶠ v, ε v s) * ((∏ v ∈ S, Ld v (1 - s)) * LSd (1 - s))) s) :
    (∏ v ∈ S, Lv v s) * LS s = (∏ᶠ v, ε v s) * ((∏ v ∈ S, Ld v (1 - s)) * LSd (1 - s)) :=
  tendsto_nhds_unique_of_eventuallyEq (h₁.mono_left nhdsWithin_le_nhds)
    (h₂.mono_left nhdsWithin_le_nhds) (eventually_codiscrete_iff.1 h.2.2.2 s)

open scoped Classical in
/-- The L-function of a non-trivial Dirichlet character `χ` of prime conductor `p` satisfies the
functional equation with that of `χ⁻¹`: the ramified places are `∞`, with the Gamma factor of `χ`
and `ε_∞ = i^{-a}`, and `p`, with `L_p = 1` and `ε_p(s) = τ(χ) p^{-s}` for the Gauss sum `τ(χ)`.
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
theorem isGlobalFunctionalEquation_dirichlet {p : ℕ} [hp : Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    IsGlobalFunctionalEquation ({none, some ⟨p, hp.out⟩} : Finset (Option Nat.Primes))
      (fun v => if v = none then χ.gammaFactor else 1)
      (fun v => if v = none then χ⁻¹.gammaFactor else 1)
      (fun v s => if v = none then (I ^ (if χ.Even then 0 else 1))⁻¹ else
        if v = some ⟨p, hp.out⟩ then gaussSum χ ZMod.stdAddChar * (p : ℂ) ^ (-s) else 1)
      χ.LFunction χ⁻¹.LFunction := by
  have hp1 : p ≠ 1 := hp.out.ne_one
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hprim : χ.IsPrimitive := by
    rcases (Nat.dvd_prime hp.out).1 χ.conductor_dvd_level with h | h
    · exact absurd (χ.eq_one_iff_conductor_eq_one.2 h) hχ
    · exact h
  have hne : (none : Option Nat.Primes) ≠ some ⟨p, hp.out⟩ := by simp
  have h (ψ : DirichletCharacter ℂ p) (hψ : ψ ≠ 1) :
      Meromorphic fun s => ψ.gammaFactor s * ψ.LFunction s :=
    Meromorphic.congr_codiscrete
      (fun x => ((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt x).meromorphicAt)
      ((eventually_codiscrete_gammaFactor_mul_LFunction hp1).mono fun s hs => hs.symm)
  refine ⟨fun v hv => ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [hv.1, hv.2]
  · simpa [Finset.prod_pair hne] using h χ hχ
  · simpa [Finset.prod_pair hne] using h χ⁻¹ (inv_ne_one.2 hχ)
  · filter_upwards [eventually_codiscrete_gammaFactor_mul_LFunction (χ := χ) hp1,
      eventually_codiscrete_one_sub
        (eventually_codiscrete_gammaFactor_mul_LFunction (χ := χ⁻¹) hp1)] with s hs hs'
    rw [finprod_eq_prod_of_mulSupport_subset (s := {none, some ⟨p, hp.out⟩})]
    · simp only [Finset.prod_pair hne, if_true, hne.symm, if_false, Pi.one_apply, mul_one, hs, hs']
      have := hprim.completedLFunction_one_sub (1 - s)
      rw [sub_sub_cancel] at this
      rw [this, DirichletCharacter.rootNumber, show (1 : ℂ) - s - 1 / 2 = -s + 1 / 2 by ring,
        cpow_add _ _ hp0]
      have hsq : (p : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hp0]
      field_simp
    · intro v hv
      by_contra hv'
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hv'
      simp [hv'.1, hv'.2] at hv

end ComplementaryLemmas

namespace NumberField.ArtinReciprocityMap

variable {E : Type*} [Field E] [NumberField E] (r : ArtinReciprocityMap E)

/-- Characterisation: the class of an idèle `x` goes to `rec_E(x)` (arithmetic normalisation, not
Langlands' `art_E(x) = rec_E(x)⁻¹`).
Catalogue: nt-con-artin-reciprocity-law. -/
theorem ideleClassHom_mk (x : (AdeleRing (𝓞 E) E)ˣ) :
    r.ideleClassHom (QuotientGroup.mk x) = r.reciprocity x :=
  rfl

/-- Agreement with `QuotientGroup.lift`: `ideleClassHom` is the lift of `rec_E` through
`𝔸_E^× → E^×\𝔸_E^×`.
Catalogue: nt-con-artin-reciprocity-law. -/
theorem ideleClassHom_eq_lift :
    r.ideleClassHom = QuotientGroup.lift _ r.reciprocity
      (by rintro _ ⟨x, rfl⟩; exact r.reciprocity_principal x) :=
  rfl

/-- The map `E^×\𝔸_E^× → Gal(E^ab/E)` is surjective, as (26.5) requires.
Catalogue: nt-con-artin-reciprocity-law. -/
theorem ideleClassHom_surjective : Function.Surjective r.ideleClassHom := fun σ => by
  obtain ⟨x, hx⟩ := r.surjective_reciprocity σ
  exact ⟨QuotientGroup.mk x, hx⟩

/-- Frobenius law (26.5): the class of an idèle `α` that is a uniformiser at `v` and `1` at every
other place acts on a finite normal `L ⊆ E^ab` as `x ↦ x ^ N(v)` modulo every prime `P` of `𝓞 L`
over `v` unramified over `E` (the arithmetic Frobenius; Langlands' `art_E` gives its inverse).
Catalogue: nt-con-artin-reciprocity-law. -/
theorem ideleClassHom_mk_uniformizer
    (L : IntermediateField E ↥(maximalAbelianExtension E (AlgebraicClosure E)))
    [FiniteDimensional E L] [Normal E L] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
    (α : (AdeleRing (𝓞 E) E)ˣ) (hinf : (α : AdeleRing (𝓞 E) E).1 = 1)
    (hw : ∀ w, w ≠ v → (α : AdeleRing (𝓞 E) E).2 w = 1)
    (hv : Valued.v ((α : AdeleRing (𝓞 E) E).2 v) = WithZero.exp (-1 : ℤ))
    (P : Ideal (𝓞 L)) (hP : P.IsPrime) (hPv : P.LiesOver v.asIdeal)
    (he : P.ramificationIdx (𝓞 E) = 1) (x : 𝓞 L) :
    ∃ y ∈ P, (r.ideleClassHom (QuotientGroup.mk α)).restrictNormal L (x : L) =
      (x : L) ^ Nat.card (𝓞 E ⧸ v.asIdeal) + (y : L) :=
  r.reciprocity_uniformizer L v α hinf hw hv P hP hPv he x

end NumberField.ArtinReciprocityMap

end
