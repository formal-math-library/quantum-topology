/-
The quantum representation of the torus at roots of unity of odd order and of twice an odd order.
-/
import Canon.Lemmas.Checks.WRT.TorusSpace
import Canon.Lemmas.QuantumRep.TorusBands
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# The quantum representation of the torus

Let `A` be a parameter such that `A²` has the odd order `N ≥ 3`, and let the first handlebody be the
first solid torus of the Clifford torus.  The vectors `v_j` of its core with the even colours
`0, 2, …, N - 3` form a basis of the space of the torus, and the meridian and the longitude with the
colour two generate all endomorphisms.

The exchange `(z, w) ↦ (w⁻¹, z)` of the factors is carried by the matrix `[(i + 1) (j + 1)]`.  Where
`A` has the order `2N`, the Dehn twist `(z, w) ↦ (z, z w)` is carried by the diagonal matrix of the
`A^(-j (j + 2))`.

## Main definitions and results

* `WRT.SO3Torus.CarriesCurves`: an automorphism carries the operators of curves as `f` does.
* `WRT.SO3Torus.exists_evenBasis`, `WRT.SO3Torus.adjoin_eq_top`: the basis and the generation.
* `WRT.SO3Torus.exists_twist`, `WRT.SO3Torus.exists_swap`: the `T`-matrix and the `S`-matrix.
-/

open scoped Manifold ContDiff
open Polynomial Skein Set Function Export.CliffordTorus

noncomputable section

namespace WRT.SO3Torus

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The automorphism `T` **carries curves as `f` does**: it carries the operator of every subset `γ`
of the surface, taken as a curve, to that of `f(γ)`. -/
def CarriesCurves (s : HeegaardSplitting oF g) (A : ℂˣ) (f : F ≃ₜ F)
    (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) : Prop :=
  ∀ γ : Set F, T.conj (skeinOperator s ℂ A (curveClass oF ℂ A γ)) =
    skeinOperator s ℂ A (curveClass oF ℂ A (f '' γ))

/-- Conjugation commutes with polynomials. -/
theorem conj_aeval {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V ≃ₗ[ℂ] V) (x : Module.End ℂ V)
    (P : ℂ[X]) : T.conj (aeval x P) = aeval (T.conj x) P :=
  (aeval_algHom_apply (T.conjAlgEquiv ℂ).toAlgHom x P).symm

/-- The band over the image of a set under a diffeomorphism is the image of the band. -/
theorem coe_ofSet_image (f : Surface.diffeoGroup oF (∅ : Set F)) (γ : Set F) :
    ((FramedLink.ofSet (J.prod 𝓘(ℝ, ℝ)) (((f : F ≃ₜ F) '' γ) ×ˢ Icc (-1 : ℝ) 1) :
        FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
      Prod.map (f : F ≃ₜ F) id '' (FramedLink.ofSet (J.prod 𝓘(ℝ, ℝ)) (γ ×ˢ Icc (-1 : ℝ) 1) :
        FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) := by
  have key : ∀ (e : Surface.diffeoGroup oF (∅ : Set F)) (δ : Set F)
      (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)), (L : Set (F × ℝ)) = δ ×ˢ Icc (-1 : ℝ) 1 →
        ((L.map (Prod.map (e : F ≃ₜ F) id) : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
          Set (F × ℝ)) = ((e : F ≃ₜ F) '' δ) ×ˢ Icc (-1 : ℝ) 1 := fun e δ L hL => by
    have he := Surface.contMDiff_of_mem_diffeoGroup e.2
    rw [FramedLink.coe_map (he.prodMap contMDiff_id)
      ((e : F ≃ₜ F).injective.prodMap injective_id)
      (preserves_prodMap_id_of_contMDiff he e.2.1.1.2.2) L, hL, prodMap_image_prod, image_id]
  by_cases h : ∃ L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = γ ×ˢ Icc (-1 : ℝ) 1
  · obtain ⟨L, hL⟩ := h
    have h1 := key f γ L hL
    rw [← h1, ← hL, FramedLink.ofSet_coe, FramedLink.ofSet_coe, h1, hL, prodMap_image_prod,
      image_id]
  · have hempty : ∀ S : Set (F × ℝ), (¬ ∃ L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        (L : Set (F × ℝ)) = S) → FramedLink.ofSet (J.prod 𝓘(ℝ, ℝ)) S = ∅ := fun S hS => by
      unfold FramedLink.ofSet
      exact dif_neg fun hb => hS ⟨⟨S, hb⟩, rfl⟩
    rw [hempty _ h, hempty _ fun ⟨L, hL⟩ => h ⟨_, (key f⁻¹ _ L hL).trans (by
      rw [← image_comp]
      congr 1
      refine (image_congr fun x _ => ?_).trans (image_id γ)
      exact (f : F ≃ₜ F).symm_apply_apply x)⟩]
    simp

/-- The map of a diffeomorphism takes the class of a curve to the class of its image. -/
theorem map_curveClass [BoundarylessManifold J F]
    (f : Surface.diffeoGroup oF (∅ : Set F)) (A : ℂˣ) (γ : Set F) :
    SkeinModule.map (thickenedOrientation oF) (thickenedOrientation oF) ℂ A
        (Prod.map (f : F ≃ₜ F) id) (curveClass oF ℂ A γ) =
      curveClass oF ℂ A ((f : F ≃ₜ F) '' γ) := by
  have hf := Surface.contMDiff_of_mem_diffeoGroup f.2
  rw [curveClass_of_boundaryless, curveClass_of_boundaryless]
  exact SkeinModule.map_mk_of_coe_eq (hf.prodMap contMDiff_id)
    ((f : F ≃ₜ F).injective.prodMap injective_id)
    (preserves_prodMap_id_of_contMDiff hf f.2.1.1.2.2) (coe_ofSet_image f γ)

/-- The images of a curve under isotopic diffeomorphisms have the same class. -/
theorem curveClass_image_eq [BoundarylessManifold J F]
    {f f' : Surface.diffeoGroup oF (∅ : Set F)}
    (h : (QuotientGroup.mk f : Surface.Mod oF (∅ : Set F)) = QuotientGroup.mk f') (A : ℂˣ)
    (γ : Set F) :
    curveClass oF ℂ A ((f : F ≃ₜ F) '' γ) = curveClass oF ℂ A ((f' : F ≃ₜ F) '' γ) := by
  obtain ⟨G, hG, hs, h0, h1⟩ := Surface.Mod.mk_eq_mk_iff.1 h
  rw [← map_curveClass, ← map_curveClass, ← h0, ← h1]
  exact LinearMap.congr_fun (SkeinModule.map_prodMap_id_eq_of_family (G := fun u => G u) hs
    (fun u _ => (G u).injective) fun u _ => (hG u).1.1.2.2) _

end General

section Torus

variable {A : ℂˣ} (s : HeegaardSplitting Surface.torusOrientation 1) {N : ℕ}

/-- Conjugation is determined on a basis. -/
private theorem conj_eq_of_basis {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : Module.Basis ι ℂ V) {T : V ≃ₗ[ℂ] V} {x y : Module.End ℂ V}
    (h : ∀ i, T (x (e i)) = y (T (e i))) : T.conj x = y := by
  have h' : T.toLinearMap ∘ₗ x = y ∘ₗ T.toLinearMap := e.ext h
  refine LinearMap.ext fun v => ?_
  rw [LinearEquiv.conj_apply_apply]
  simpa using LinearMap.congr_fun h' (T.symm v)

/-- Two operators generate all endomorphisms if the first has distinct eigenvalues on a basis and
the second moves each vector of the basis to its neighbours. -/
private theorem adjoin_pair_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (e : Module.Basis (Fin n) ℂ V) {x y : Module.End ℂ V} {ev : Fin n → ℂ} (hev : Injective ev)
    (hx : ∀ i, x (e i) = ev i • e i)
    (hy : ∀ k l : Fin n, (l : ℕ) = k + 1 ∨ (l : ℕ) + 1 = k → e.repr (y (e k)) l = 1) :
    Algebra.adjoin ℂ ({x, y} : Set (Module.End ℂ V)) = ⊤ :=
  eq_top_iff.2 fun X _ => Clifford.forall_mem_of_path _ e e.span_eq
    (Algebra.subset_adjoin (mem_insert _ _))
    (Algebra.subset_adjoin (mem_insert_of_mem _ (mem_singleton y))) hev hx
    (fun k => ⟨fun l => e.repr (y (e k)) l, hy k, (e.sum_repr _).symm⟩) X

/-- The squares of `x + x⁻¹`, for odd powers `x` of a primitive root of odd order `N` below the
`N`-th, differ. -/
private theorem eq_of_sq_eq {q : ℂ} (hN : Odd N) (hq : IsPrimitiveRoot q N) {i j : ℕ}
    (hi : 2 * i + 1 < N) (hj : 2 * j + 1 < N)
    (h : (q ^ (2 * i + 1) + (q ^ (2 * i + 1))⁻¹) ^ 2 =
      (q ^ (2 * j + 1) + (q ^ (2 * j + 1))⁻¹) ^ 2) :
    i = j := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hpow (k : ℕ) : (q ^ k) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  have hx : q ^ (2 * i + 1) ≠ 0 := pow_ne_zero _ hq0
  have hy : q ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hq0
  have h1 : (q ^ (2 * i + 1) - q ^ (2 * j + 1)) * (q ^ (2 * i + 1) * q ^ (2 * j + 1) - 1) *
      ((q ^ (2 * i + 1) + q ^ (2 * j + 1)) * (q ^ (2 * i + 1) * q ^ (2 * j + 1) + 1)) = 0 := by
    generalize q ^ (2 * i + 1) = x at *
    generalize q ^ (2 * j + 1) = y at *
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.1 h1 with h | h <;> rcases mul_eq_zero.1 h with h | h
  · have := hq.pow_inj hi hj (sub_eq_zero.1 h)
    omega
  · rw [← pow_add] at h
    have h2 : N ∣ 2 * (i + j + 1) := by
      rw [show 2 * (i + j + 1) = 2 * i + 1 + (2 * j + 1) by ring]
      exact hq.dvd_of_pow_eq_one _ (sub_eq_zero.1 h)
    have := Nat.le_of_dvd (by omega) ((Nat.coprime_two_right.2 hN).dvd_of_dvd_mul_left h2)
    omega
  · have h2 := congrArg (· ^ N) (eq_neg_of_add_eq_zero_left h)
    simp only [hN.neg_pow, hpow] at h2
    norm_num at h2
  · have h2 := congrArg (· ^ N) (eq_neg_of_add_eq_zero_left h)
    simp only [hN.neg_pow, mul_pow, hpow] at h2
    norm_num at h2

/-- Moving the neighbours from the vectors to the coefficients of a sum over the even colours, for
coefficients and vectors symmetric about `h - 1/2`. -/
private theorem sum_smul_neighbours {V : Type*} [AddCommGroup V] [Module ℂ V] (h : ℕ) {c : ℤ → ℂ}
    {v : ℤ → V} (hc : ∀ m, c (2 * h - 1 - m) = c m) (hv : ∀ m, v (2 * h - 1 - m) = v m)
    (hc1 : c (-1) = 0) (hv1 : v (-1) = 0) :
    ∑ j ∈ Finset.range h, c (2 * (j : ℤ)) • (v (2 * (j : ℤ) + 1) + v (2 * (j : ℤ) - 1)) =
      ∑ j ∈ Finset.range h, (c (2 * (j : ℤ) + 1) + c (2 * (j : ℤ) - 1)) • v (2 * (j : ℤ)) := by
  simp only [smul_add, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [← hc (2 * j + 1), ← hv (2 * j)]
    congr 2 <;> push_cast [Nat.sub_sub, Nat.cast_sub (show 1 + j ≤ h by omega)] <;> ring
  · cases h with
    | zero => rfl
    | succ h =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      congr 1
      · rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        rw [← hc (2 * ((j + 1 : ℕ) : ℤ) - 1), ← hv (2 * ((j + 1 : ℕ) : ℤ))]
        congr 2 <;> push_cast [Nat.sub_sub, Nat.cast_sub (show 1 + j ≤ h by omega)] <;> ring
      · simp [hc1, hv1]

/-- The entry `[(n + 1) (m + 1)]` of the `S`-matrix, with the sign `(-1)^(n + m)`. -/
def sEntry (A : ℂˣ) (n m : ℤ) : ℂ :=
  (-1) ^ (n + m) * (((A : ℂ) ^ (2 * ((n + 1) * (m + 1))) - (A : ℂ) ^ (-(2 * ((n + 1) * (m + 1))))) /
    ((A : ℂ) ^ 2 - ((A : ℂ) ^ 2)⁻¹))

private theorem sEntry_comm (A : ℂˣ) (n m : ℤ) : sEntry A n m = sEntry A m n := by
  rw [sEntry, sEntry, add_comm, mul_comm (n + 1)]

private theorem sEntry_neg_one (A : ℂˣ) (n : ℤ) : sEntry A n (-1) = 0 := by
  simp [sEntry]

private theorem sEntry_add (A : ℂˣ) (n m : ℤ) : sEntry A n (m + 1) + sEntry A n (m - 1) =
    -(((A ^ (2 * (n + 1)) : ℂˣ) : ℂ) + ((A ^ (-(2 * (n + 1))) : ℂˣ) : ℂ)) * sEntry A n m := by
  have ha : (A : ℂ) ≠ 0 := A.ne_zero
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  simp only [sEntry, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, zpow_neg]
  rw [show 2 * ((n + 1) * (m + 1 + 1)) = 2 * ((n + 1) * (m + 1)) + 2 * (n + 1) by ring,
    show 2 * ((n + 1) * (m - 1 + 1)) = 2 * ((n + 1) * (m + 1)) - 2 * (n + 1) by ring,
    zpow_add₀ ha, zpow_sub₀ ha, ← add_assoc, ← add_sub_assoc, zpow_add₀ h1 (n + m), zpow_sub₀ h1]
  have hX : (A : ℂ) ^ (2 * ((n + 1) * (m + 1))) ≠ 0 := zpow_ne_zero _ ha
  have hY : (A : ℂ) ^ (2 * (n + 1)) ≠ 0 := zpow_ne_zero _ ha
  generalize (A : ℂ) ^ (2 * ((n + 1) * (m + 1))) = X at *
  generalize (A : ℂ) ^ (2 * (n + 1)) = Y at *
  generalize (-1 : ℂ) ^ (n + m) = e
  rw [zpow_one, div_neg, div_one]
  generalize ((A : ℂ) ^ 2 - ((A : ℂ) ^ 2)⁻¹) = d
  simp only [div_eq_mul_inv]
  generalize d⁻¹ = d'
  field_simp
  ring

private theorem sEntry_sub (hN : Odd N) (hA : (A : ℂ) ^ (2 * N) = 1) (n m : ℤ) :
    sEntry A n ((N : ℤ) - 2 - m) = sEntry A n m := by
  have ha : (A : ℂ) ≠ 0 := A.ne_zero
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  have e1 : (A : ℂ) ^ (2 * ((n + 1) * ((N : ℤ) - 2 - m + 1))) =
      (A : ℂ) ^ (-(2 * ((n + 1) * (m + 1)))) := by
    rw [show 2 * ((n + 1) * ((N : ℤ) - 2 - m + 1)) =
      ((2 * N : ℕ) : ℤ) * (n + 1) + -(2 * ((n + 1) * (m + 1))) by push_cast; ring, zpow_add₀ ha,
      zpow_mul, zpow_natCast, hA, one_zpow, one_mul]
  have e2 : (-1 : ℂ) ^ (n + ((N : ℤ) - 2 - m)) = -(-1) ^ (n + m) := by
    have h2 : (-1 : ℂ) ^ ((N : ℤ) - 2 * (m + 1)) = -1 := by
      refine Odd.neg_one_zpow (Odd.sub_even (by exact_mod_cast hN) (even_two_mul _))
    rw [show n + ((N : ℤ) - 2 - m) = n + m + ((N : ℤ) - 2 * (m + 1)) by ring, zpow_add₀ h1, h2,
      mul_neg_one]
  rw [sEntry, sEntry, e2, zpow_neg, e1, zpow_neg, inv_inv]
  ring

/-- A nonzero map that exchanges two operators is injective if polynomials in them generate all
endomorphisms. -/
private theorem injective_of_exchange {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : Module.Basis ι ℂ V) {x y T : Module.End ℂ V} {P : ℂ[X]}
    (h : Algebra.adjoin ℂ ({aeval x P, aeval y P} : Set (Module.End ℂ V)) = ⊤) (hx : T * x = y * T)
    (hy : T * y = x * T) {i : ι} (hi : T (e i) ≠ 0) : Injective T := by
  have hP {a b : Module.End ℂ V} (hab : T * a = b * T) (Q : ℂ[X]) :
      T * aeval a Q = aeval b Q * T := by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, mul_add, add_mul, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, aeval_monomial, ← mul_assoc, ← Algebra.commutes, mul_assoc, mul_assoc,
        (SemiconjBy.pow_right (show SemiconjBy T a b from hab) n).eq]
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  obtain ⟨k, hk⟩ : ∃ k, e.repr v k ≠ 0 := by
    by_contra! hk
    exact hv0 (e.repr.map_eq_zero_iff.1 (Finsupp.ext hk))
  have key : ∀ X : Module.End ℂ V, ∀ u, T u = 0 → T (X u) = 0 := fun X => by
    have hX : X ∈ Algebra.adjoin ℂ ({aeval x P, aeval y P} : Set (Module.End ℂ V)) :=
      h ▸ Algebra.mem_top
    induction hX using Algebra.adjoin_induction with
    | mem z hz =>
      intro u hu
      rcases hz with rfl | rfl
      · rw [← Module.End.mul_apply, hP hx, Module.End.mul_apply, hu, map_zero]
      · rw [← Module.End.mul_apply, hP hy, Module.End.mul_apply, hu, map_zero]
    | algebraMap r =>
      intro u hu
      rw [Module.algebraMap_end_apply, map_smul, hu, smul_zero]
    | add z z' _ _ hz hz' =>
      intro u hu
      rw [LinearMap.add_apply, map_add, hz u hu, hz' u hu, add_zero]
    | mul z z' _ _ hz hz' =>
      intro u hu
      exact hz _ (hz' u hu)
  refine hi ?_
  have h2 := key ((e.coord k).smulRight ((e.repr v k)⁻¹ • e i)) v hv
  rwa [LinearMap.smulRight_apply, Module.Basis.coord_apply, smul_smul, mul_inv_cancel₀ hk,
    one_smul] at h2

/-- The operator of the curve of slope `(p, q)`. -/
def slopeOperator (A : ℂˣ) (p q : ℤ) : Module.End ℂ (BHMVSpace s ℂ A) :=
  skeinOperator s ℂ A (curveClass Surface.torusOrientation ℂ A (torusCurve p q))

/-- An automorphism carries curves as `f` does if it does so for the meridian and the longitude. -/
theorem carriesCurves_of_generators (hA : (A : ℂ) ^ 4 ≠ 1)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    {T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A}
    (hM : T.conj (slopeOperator s A 0 1) = skeinOperator s ℂ A (curveClass
      Surface.torusOrientation ℂ A ((f : Circle × Circle ≃ₜ Circle × Circle) '' torusCurve 0 1)))
    (hL : T.conj (slopeOperator s A 1 0) = skeinOperator s ℂ A (curveClass
      Surface.torusOrientation ℂ A ((f : Circle × Circle ≃ₜ Circle × Circle) '' torusCurve 1 0))) :
    CarriesCurves s A f T := by
  intro γ
  obtain ⟨κ, hκ⟩ := s.exists_algHom_skeinOperator ℂ A
  have hf := Surface.contMDiff_of_mem_diffeoGroup f.2
  let φ := SkeinAlgebra.mapAlgHom (R := ℂ) (A := A) hf
    (f : Circle × Circle ≃ₜ Circle × Circle).injective f.2.1.1.2.2
  have hφ (δ : Set (Circle × Circle)) : φ (curveClass Surface.torusOrientation ℂ A δ) =
      curveClass Surface.torusOrientation ℂ A ((f : Circle × Circle ≃ₜ Circle × Circle) '' δ) :=
    map_curveClass f A δ
  have h : (T.conjAlgEquiv ℂ).toAlgHom.comp κ = κ.comp φ := by
    refine AlgHom.ext_of_adjoin_eq_top (adjoin_meridian_longitude_eq_top hA) ?_
    rintro _ (rfl | rfl)
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, hφ, hκ, hκ, ← hM]
      rfl
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, hφ, hκ, hκ, ← hL]
      rfl
  rw [← hφ, ← hκ, ← hκ]
  exact DFunLike.congr_fun h _

omit s in
/-- The scalars of the operator of the curve of slope `(1, 1)`. -/
private theorem smul_commutator {V : Type*} [AddCommGroup V] [Module ℂ V] (A : ℂˣ) (n : ℤ)
    (v w : V) :
    (A : ℂ) • -(((A ^ (2 * (n + 1)) : ℂˣ) : ℂ) + ((A ^ (-(2 * (n + 1))) : ℂˣ) : ℂ)) • (v + w) -
        ((A⁻¹ : ℂˣ) : ℂ) •
          (-(((A ^ (2 * (n + 1 + 1)) : ℂˣ) : ℂ) + ((A ^ (-(2 * (n + 1 + 1))) : ℂˣ) : ℂ)) • v +
            -(((A ^ (2 * (n - 1 + 1)) : ℂˣ) : ℂ) + ((A ^ (-(2 * (n - 1 + 1))) : ℂˣ) : ℂ)) • w) =
      ((A : ℂ) * A - ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) •
        (-((A : ℂ) ^ (-(2 * n + 3)) • v) - (A : ℂ) ^ (2 * n + 1) • w) := by
  have ha : (A : ℂ) ≠ 0 := A.ne_zero
  have hX : (A : ℂ) ^ (2 * n) ≠ 0 := zpow_ne_zero _ ha
  have key (k : ℕ) : (A : ℂ) ^ (2 * n + k) = (A : ℂ) ^ (2 * n) * (A : ℂ) ^ k := by
    rw [zpow_add₀ ha, zpow_natCast]
  simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, zpow_neg]
  rw [show 2 * (n + 1) = 2 * n + (2 : ℕ) by push_cast; ring,
    show 2 * (n + 1 + 1) = 2 * n + (4 : ℕ) by push_cast; ring,
    show 2 * (n - 1 + 1) = 2 * n + (0 : ℕ) by push_cast; ring,
    show 2 * n + 3 = 2 * n + (3 : ℕ) by push_cast; ring,
    show 2 * n + 1 = 2 * n + (1 : ℕ) by push_cast; ring, key, key, key, key, key]
  generalize (A : ℂ) ^ (2 * n) = X at hX
  generalize (A : ℂ) = a at ha
  match_scalars <;> field_simp <;> ring

variable (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar)
include hl hb

/-- The operator of the curve of slope `(1, 1)` on the coloured cores. -/
theorem slopeOperator_one_one (hA : (A : ℂ) ^ 4 ≠ 1) (n : ℤ) :
    slopeOperator s A 1 1 (colour s A n) =
      -((A : ℂ) ^ (-(2 * n + 3)) • colour s A (n + 1)) -
        (A : ℂ) ^ (2 * n + 1) • colour s A (n - 1) := by
  obtain ⟨κ, hκ⟩ := s.exists_algHom_skeinOperator ℂ A
  have hd : (A : ℂ) * A - ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) ≠ 0 := fun h => hA (by
    have hab : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv A
    linear_combination ((A : ℂ) ^ 2) * h + ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * hab)
  have e1 : torusThreaded ℂ A (1, 0) * torusThreaded ℂ A (0, 1) =
      (A : ℂ) • torusThreaded ℂ A (1, 1) + ((A⁻¹ : ℂˣ) : ℂ) • torusThreaded ℂ A (1, -1) := by
    rw [torusThreaded_mul_eq]
    norm_num
  have e2 : torusThreaded ℂ A (0, 1) * torusThreaded ℂ A (1, 0) =
      ((A⁻¹ : ℂˣ) : ℂ) • torusThreaded ℂ A (1, 1) + (A : ℂ) • torusThreaded ℂ A (1, -1) := by
    rw [torusThreaded_mul_eq, ← torusThreaded_neg ℂ A (1, -1)]
    norm_num
  have e3 : ((A : ℂ) * A - ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) • torusThreaded ℂ A (1, 1) =
      (A : ℂ) • (torusThreaded ℂ A (1, 0) * torusThreaded ℂ A (0, 1)) -
        ((A⁻¹ : ℂˣ) : ℂ) • (torusThreaded ℂ A (0, 1) * torusThreaded ℂ A (1, 0)) := by
    rw [e1, e2]
    match_scalars <;> ring
  have h := congrArg (fun x => κ x (colour s A n)) e3
  simp only [map_smul, map_sub, map_mul, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.mul_apply] at h
  rw [torusThreaded_of_isCoprime ℂ A (isCoprime_one_left : IsCoprime 1 (1 : ℤ)),
    torusThreaded_of_isCoprime ℂ A (isCoprime_one_left : IsCoprime 1 (0 : ℤ)),
    torusThreaded_of_isCoprime ℂ A (isCoprime_zero_left.2 isUnit_one), hκ, hκ, hκ,
    meridian_colour s hl hb, map_smul, longitude_colour, map_add, meridian_colour s hl hb,
    meridian_colour s hl hb] at h
  refine smul_right_injective _ hd (h.trans ?_)
  exact smul_commutator A n _ _

omit hl hb in
private theorem aeval_S_two (x : Module.End ℂ (BHMVSpace s ℂ A)) :
    aeval x (Chebyshev.S ℂ (2 : ℕ)) = x * x - 1 := by
  rw [Nat.cast_ofNat, Chebyshev.S_two, map_sub, map_pow, aeval_X, map_one, pow_two]

omit hl hb in
/-- The longitude with the colour two on the coloured cores. -/
private theorem longitude_two (n : ℤ) :
    aeval (slopeOperator s A 1 0) (Chebyshev.S ℂ (2 : ℕ)) (colour s A n) =
      colour s A (n + 2) + colour s A n + colour s A (n - 2) := by
  rw [aeval_S_two, LinearMap.sub_apply, Module.End.mul_apply, slopeOperator, longitude_colour,
    map_add, longitude_colour, longitude_colour, Module.End.one_apply, add_sub_cancel_right,
    sub_add_cancel, add_assoc n 1 1, sub_sub n 1 1, one_add_one_eq_two]
  abel

/-- The meridian with the colour two on the coloured cores. -/
private theorem meridian_two (n : ℤ) :
    aeval (slopeOperator s A 0 1) (Chebyshev.S ℂ (2 : ℕ)) (colour s A n) =
      ((((A ^ (2 * (n + 1)) : ℂˣ) : ℂ) + ((A ^ (-(2 * (n + 1))) : ℂˣ) : ℂ)) ^ 2 - 1) •
        colour s A n := by
  rw [aeval_S_two, LinearMap.sub_apply, Module.End.mul_apply, slopeOperator,
    meridian_colour s hl hb, map_smul, meridian_colour s hl hb, Module.End.one_apply]
  module

variable (hN : Odd N) (h3 : 3 ≤ N) (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N)
include hN h3 hA

/-- **The label set**: the vectors of the core with the even colours `0, 2, …, N - 3` form a basis
of the space of the torus. -/
theorem exists_evenBasis :
    ∃ e : Module.Basis (Fin ((N - 1) / 2)) ℂ (BHMVSpace s ℂ A),
      ∀ i, e i = colour s A (2 * (i : ℕ) : ℤ) := by
  have hsub := Checks.TorusSpace.colour_sub_two_sub s hN h3 hA hl hb
  have hspan : ⊤ ≤ Submodule.span ℂ
      (range fun i : Fin ((N - 1) / 2) => colour s A (2 * (i : ℕ) : ℤ)) := by
    rw [← Checks.TorusSpace.span_colour_eq_top s hN h3 hA hl hb, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨d, hd⟩ := hN
    have hi := i.2
    rcases Nat.even_or_odd' (i : ℕ) with ⟨k, hk | hk⟩
    · exact Submodule.subset_span ⟨⟨k, by omega⟩, by simp only [hk]; push_cast; rfl⟩
    · refine Submodule.subset_span ⟨⟨d - 1 - k, by omega⟩, ?_⟩
      simp only [hk]
      rw [← hsub]
      congr 1
      omega
  have : FiniteDimensional ℂ (BHMVSpace s ℂ A) :=
    (Checks.TorusSpace.exists_basis s hN h3 hA hl hb).choose.finiteDimensional_of_finite
  exact ⟨basisOfTopLeSpanOfCardEqFinrank _ hspan
    (by rw [Fintype.card_fin, Checks.TorusSpace.finrank_eq s hN h3 hA hl hb]), fun i => by simp⟩

/-- **The coloured curves of the torus** generate all endomorphisms: the meridian and the longitude
with the colour two do. -/
theorem adjoin_eq_top :
    Algebra.adjoin ℂ ({aeval (slopeOperator s A 0 1) (Chebyshev.S ℂ (2 : ℕ)),
      aeval (slopeOperator s A 1 0) (Chebyshev.S ℂ (2 : ℕ))} :
        Set (Module.End ℂ (BHMVSpace s ℂ A))) = ⊤ := by
  obtain ⟨e, he⟩ := exists_evenBasis s hl hb hN h3 hA
  have hrep (j : ℤ) (hj : 0 ≤ j) (hj' : 2 * j ≤ N - 1) (l : Fin ((N - 1) / 2)) :
      e.repr (colour s A (2 * j)) l = if j = (l : ℕ) then 1 else 0 := by
    have hl' := l.2
    rcases eq_or_lt_of_le hj' with h | h
    · rw [h, Checks.TorusSpace.colour_sub_one s hN h3 hA hl hb, map_zero, Finsupp.zero_apply,
        if_neg (by omega)]
    · lift j to ℕ using hj
      rw [← he ⟨j, by obtain ⟨d, rfl⟩ := hN; omega⟩, e.repr_self, Finsupp.single_apply]
      simp [Fin.ext_iff]
  refine adjoin_pair_eq_top e (ev := fun i => (((A ^ (2 * (2 * ((i : ℕ) : ℤ) + 1)) : ℂˣ) : ℂ) +
      ((A ^ (-(2 * (2 * ((i : ℕ) : ℤ) + 1))) : ℂˣ) : ℂ)) ^ 2 - 1) (fun i j hij => ?_)
    (fun i => by rw [he, meridian_two s hl hb]) fun k l hl' => ?_
  · have hi := i.2
    have hj := j.2
    have hpow (k : ℕ) : ((A ^ (2 * (2 * (k : ℤ) + 1)) : ℂˣ) : ℂ) = ((A : ℂ) ^ 2) ^ (2 * k + 1) ∧
        ((A ^ (-(2 * (2 * (k : ℤ) + 1))) : ℂˣ) : ℂ) = (((A : ℂ) ^ 2) ^ (2 * k + 1))⁻¹ := by
      have h1 : ((A ^ (2 * (2 * (k : ℤ) + 1)) : ℂˣ) : ℂ) = ((A : ℂ) ^ 2) ^ (2 * k + 1) := by
        rw [show 2 * (2 * (k : ℤ) + 1) = ((2 * (2 * k + 1) : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, Units.val_pow_eq_pow_val, pow_mul]
      exact ⟨h1, by rw [zpow_neg, Units.val_inv_eq_inv_val, h1]⟩
    simp only [hpow, sub_left_inj] at hij
    exact Fin.ext (eq_of_sq_eq hN hA (by omega) (by omega) hij)
  · have hk := k.2
    have hl2 := l.2
    have h0 : e.repr (colour s A (2 * (k : ℕ) - 2 : ℤ)) l = if (l : ℕ) + 1 = k then 1 else 0 := by
      rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
      · have h2 := colour_neg_sub_two s (A := A) 0
        rw [show (2 * (k : ℕ) - 2 : ℤ) = -0 - 2 by rw [h]; norm_num, h2, map_neg, Finsupp.neg_apply,
          show (0 : ℤ) = 2 * 0 by norm_num, hrep 0 le_rfl (by omega), if_neg (by omega),
          if_neg (by omega), neg_zero]
      · rw [show (2 * (k : ℕ) - 2 : ℤ) = 2 * ((k : ℕ) - 1) by ring, hrep _ (by omega) (by omega)]
        exact if_congr (by omega) rfl rfl
    rw [he, longitude_two, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, h0,
      hrep _ (by omega) (by omega), show (2 * (k : ℕ) + 2 : ℤ) = 2 * ((k : ℕ) + 1) by ring,
      hrep _ (by omega) (by omega)]
    rcases hl' with h | h
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
      norm_num
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      norm_num

/-- The values of a linear map on the even colours give those on the other colours. -/
private theorem apply_colour {T : Module.End ℂ (BHMVSpace s ℂ A)} {w : ℤ → BHMVSpace s ℂ A}
    (hT : ∀ i : Fin ((N - 1) / 2), T (colour s A (2 * (i : ℕ) : ℤ)) = w (2 * (i : ℕ) : ℤ))
    (h1 : w (-1) = 0) (hw : ∀ n, w ((N : ℤ) - 2 - n) = w n) {n : ℤ} (hn : -1 ≤ n)
    (hn' : n ≤ (N : ℤ) - 1) : T (colour s A n) = w n := by
  wlog he : Even n generalizing n
  · rw [← Checks.TorusSpace.colour_sub_two_sub s hN h3 hA hl hb, ← hw]
    refine this (by omega) (by omega) ?_
    rw [Int.not_even_iff_odd] at he
    have hN' : Odd (N : ℤ) := by exact_mod_cast hN
    exact (hN'.sub_even even_two).sub_odd he
  obtain ⟨k, rfl⟩ := he.two_dvd
  rcases eq_or_lt_of_le hn' with h | h
  · have h2 := hw (-1)
    rw [show (N : ℤ) - 2 - -1 = N - 1 by ring, h1] at h2
    rw [h, h2, Checks.TorusSpace.colour_sub_one s hN h3 hA hl hb, map_zero]
  · lift k to ℕ using by omega
    exact hT ⟨k, by obtain ⟨d, rfl⟩ := hN; omega⟩

/-- The matrix with rows `(1, 0)` and `(1, 1)`, of the Dehn twist `(z, w) ↦ (z, z w)` along the
meridian of the first solid torus. -/
def meridianTwist : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

omit s hl hb hN h3 hA in
private theorem image_meridianTwist
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    (Torus.slDiffeo o meridianTwist : Circle × Circle ≃ₜ Circle × Circle) '' torusCurve 0 1 =
        torusCurve 0 1 ∧
      (Torus.slDiffeo o meridianTwist : Circle × Circle ≃ₜ Circle × Circle) '' torusCurve 1 0 =
        torusCurve 1 1 := by
  constructor <;> rw [QuantumRep.image_slDiffeo_torusCurve] <;> simp [meridianTwist]

/-- **The Dehn twist** at a root of unity of order `2N`. -/
theorem exists_twist (hAN : (A : ℂ) ^ N = -1) :
    ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A,
      CarriesCurves s A (Torus.slDiffeo Surface.torusOrientation meridianTwist) T ∧
      ∀ i : Fin ((N - 1) / 2), T (colour s A (2 * (i : ℕ) : ℤ)) =
        (A : ℂ) ^ (-(2 * (i : ℕ) * (2 * (i : ℕ) + 2)) : ℤ) • colour s A (2 * (i : ℕ) : ℤ) := by
  have hA4 := Checks.TorusSpace.pow_four_ne_one h3 hA
  have ha : (A : ℂ) ≠ 0 := A.ne_zero
  obtain ⟨e, he⟩ := exists_evenBasis s hl hb hN h3 hA
  let μ : ℤ → ℂ := fun n => (-1) ^ n * (A : ℂ) ^ (-(n * (n + 2)))
  let T := e.equiv (e.unitsSMul fun i => A ^ (-(2 * (i : ℕ) * (2 * (i : ℕ) + 2)) : ℤ))
    (Equiv.refl _)
  have hTe (i : Fin ((N - 1) / 2)) : T (colour s A (2 * (i : ℕ) : ℤ)) =
      (A : ℂ) ^ (-(2 * (i : ℕ) * (2 * (i : ℕ) + 2)) : ℤ) • colour s A (2 * (i : ℕ) : ℤ) := by
    rw [← he, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply, Units.smul_def,
      Units.val_zpow_eq_zpow_val]
    rfl
  have hT {n : ℤ} (hn : -1 ≤ n) (hn' : n ≤ (N : ℤ) - 1) :
      T (colour s A n) = μ n • colour s A n := by
    refine apply_colour (T := T.toLinearMap) (w := fun n => μ n • colour s A n) s hl hb hN h3 hA
      (fun i => ?_) (by simp [colour_neg_one]) (fun n => ?_) hn hn'
    · refine (hTe i).trans ?_
      simp only [μ, (even_two_mul (((i : ℕ) : ℤ))).neg_one_zpow, one_mul]
    · have e1 : (A : ℂ) ^ (-(((N : ℤ) - 2 - n) * ((N : ℤ) - 2 - n + 2))) =
          (-1) ^ (2 * (n + 1) - (N : ℤ)) * (A : ℂ) ^ (-(n * (n + 2))) := by
        rw [← hAN, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ ha]
        congr 1
        ring
      simp only [μ, Checks.TorusSpace.colour_sub_two_sub s hN h3 hA hl hb, e1]
      rw [← mul_assoc, ← zpow_add₀ (by norm_num)]
      congr 3
      ring
  have hμ (n : ℤ) : μ (n + 1) = -μ n * (A : ℂ) ^ (-(2 * n + 3)) ∧
      μ (n - 1) = -μ n * (A : ℂ) ^ (2 * n + 1) := by
    have h1 : (-1 : ℂ) ≠ 0 := by norm_num
    simp only [μ]
    constructor
    · rw [zpow_add₀ h1, zpow_one, mul_neg_one, neg_mul, neg_mul, mul_assoc, ← zpow_add₀ ha]
      congr 3
      ring
    · rw [zpow_sub₀ h1, zpow_one, div_neg, div_one, neg_mul, neg_mul, mul_assoc, ← zpow_add₀ ha]
      congr 3
      ring
  refine ⟨T, carriesCurves_of_generators s hA4 _ (conj_eq_of_basis e fun i => ?_)
    (conj_eq_of_basis e fun i => ?_), hTe⟩
  · rw [(image_meridianTwist _).1, he, hTe, slopeOperator, meridian_colour s hl hb, map_smul, hTe,
      map_smul, meridian_colour s hl hb, smul_comm]
  · have hi := i.2
    have h2 : T (colour s A (2 * (i : ℕ) : ℤ)) = μ (2 * (i : ℕ)) • colour s A (2 * (i : ℕ) : ℤ) :=
      hT (by omega) (by omega)
    rw [(image_meridianTwist _).2, he, slopeOperator, longitude_colour, map_add, h2,
      hT (by omega) (by omega), hT (by omega) (by omega), map_smul]
    refine Eq.trans ?_ (congrArg _ (slopeOperator_one_one s hl hb hA4 _).symm)
    rw [(hμ _).1, (hμ _).2]
    module

omit s hl hb h3 hN hA in
private theorem image_swap (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    (Torus.slDiffeo o ModularGroup.S : Circle × Circle ≃ₜ Circle × Circle) '' torusCurve 0 1 =
        torusCurve 1 0 ∧
      (Torus.slDiffeo o ModularGroup.S : Circle × Circle ≃ₜ Circle × Circle) '' torusCurve 1 0 =
        torusCurve 0 1 := by
  have h : torusCurve (-1) 0 = torusCurve 1 0 := by simpa using torusCurve_neg_neg 1 0
  constructor <;> rw [QuantumRep.image_slDiffeo_torusCurve] <;> simp [ModularGroup.S, h]

/-- **The exchange of the two factors**, with the `S`-matrix. -/
theorem exists_swap : ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A,
    CarriesCurves s A (Torus.slDiffeo Surface.torusOrientation ModularGroup.S) T ∧
    ∀ i : Fin ((N - 1) / 2), T (colour s A (2 * (i : ℕ) : ℤ)) =
      ∑ j ∈ Finset.range ((N - 1) / 2), sEntry A (2 * (i : ℕ)) (2 * j) • colour s A (2 * j) := by
  have hA4 := Checks.TorusSpace.pow_four_ne_one h3 hA
  have hA2N : (A : ℂ) ^ (2 * N) = 1 := by rw [pow_mul, hA.pow_eq_one]
  have hh : 2 * (((N - 1) / 2 : ℕ) : ℤ) - 1 = N - 2 := by obtain ⟨d, rfl⟩ := hN; omega
  obtain ⟨e, he⟩ := exists_evenBasis s hl hb hN h3 hA
  let w : ℤ → BHMVSpace s ℂ A := fun n =>
    ∑ j ∈ Finset.range ((N - 1) / 2), sEntry A n (2 * j) • colour s A (2 * j)
  have hwM (n : ℤ) : slopeOperator s A 0 1 (w n) = w (n + 1) + w (n - 1) := by
    simp only [w, map_sum, map_smul, ← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [slopeOperator, meridian_colour s hl hb, smul_smul, sEntry_comm _ (n + 1),
      sEntry_comm _ (n - 1), sEntry_add, sEntry_comm, mul_comm]
  have hwL (n : ℤ) : slopeOperator s A 1 0 (w n) =
      -(((A ^ (2 * (n + 1)) : ℂˣ) : ℂ) + ((A ^ (-(2 * (n + 1))) : ℂˣ) : ℂ)) • w n := by
    simp only [w, map_sum, map_smul, Finset.smul_sum, smul_smul, ← sEntry_add]
    simp only [slopeOperator, longitude_colour]
    exact sum_smul_neighbours _ (fun m => by rw [hh, sEntry_sub hN hA2N])
      (fun m => by rw [hh, Checks.TorusSpace.colour_sub_two_sub s hN h3 hA hl hb])
      (sEntry_neg_one A n) (colour_neg_one s)
  let T₀ : Module.End ℂ (BHMVSpace s ℂ A) := e.constr ℂ fun i => w (2 * (i : ℕ) : ℤ)
  have hTe (i : Fin ((N - 1) / 2)) : T₀ (e i) = w (2 * (i : ℕ) : ℤ) := e.constr_basis _ _ _
  have hT {n : ℤ} (hn : -1 ≤ n) (hn' : n ≤ (N : ℤ) - 1) : T₀ (colour s A n) = w n := by
    refine apply_colour s hl hb hN h3 hA (fun i => by rw [← he, hTe]) ?_ (fun n => ?_) hn hn'
    · simp [w, sEntry_comm _ (-1), sEntry_neg_one]
    · simp only [w, sEntry_comm _ ((N : ℤ) - 2 - n), sEntry_sub hN hA2N, sEntry_comm _ n]
  have hM : T₀ * slopeOperator s A 0 1 = slopeOperator s A 1 0 * T₀ := e.ext fun i => by
    rw [Module.End.mul_apply, Module.End.mul_apply, hTe, hwL, he, slopeOperator,
      meridian_colour s hl hb, map_smul, ← he, hTe]
  have hL : T₀ * slopeOperator s A 1 0 = slopeOperator s A 0 1 * T₀ := e.ext fun i => by
    have hi := i.2
    rw [Module.End.mul_apply, Module.End.mul_apply, hTe, hwM, he, slopeOperator, longitude_colour,
      map_add, hT (by omega) (by omega), hT (by omega) (by omega)]
  have h0 : T₀ (e ⟨0, by omega⟩) ≠ 0 := fun h => by
    have hd : (A : ℂ) ^ 2 - ((A : ℂ) ^ 2)⁻¹ ≠ 0 := fun hd => hA4 (by
      have h2 : (A : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ A.ne_zero
      field_simp at hd
      linear_combination hd)
    have h1 : w 0 = ∑ i : Fin ((N - 1) / 2), sEntry A 0 (2 * (i : ℕ)) • e i := by
      simp only [w, he]
      exact Finset.sum_range fun j : ℕ => sEntry A 0 (2 * j) • colour s A (2 * j)
    have h2 := congrArg (fun v => e.repr v ⟨0, by omega⟩) ((hTe ⟨0, by omega⟩).symm.trans h)
    simp only [Nat.cast_zero, mul_zero, h1] at h2
    rw [e.repr_sum_self] at h2
    simp [sEntry, hd] at h2
  have := e.finiteDimensional_of_finite
  refine ⟨LinearEquiv.ofInjectiveEndo T₀
      (injective_of_exchange e (adjoin_eq_top s hl hb hN h3 hA) hM hL h0),
    carriesCurves_of_generators s hA4 _ (conj_eq_of_basis e fun i => ?_)
      (conj_eq_of_basis e fun i => ?_), fun i => ?_⟩
  · rw [(image_swap _).1]
    exact LinearMap.congr_fun hM (e i)
  · rw [(image_swap _).2]
    exact LinearMap.congr_fun hL (e i)
  · rw [← he]
    exact hTe i

end Torus

end WRT.SO3Torus

end
