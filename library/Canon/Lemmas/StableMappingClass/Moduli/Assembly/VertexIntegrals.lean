/-
Integrals over the vertices of a stable graph of a translated theory of degree zero.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.FurtherNotions.GiventalAction.Translation
import Canon.Lemmas.StableMappingClass.CohFT.RMatrix
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.DegreeZero

/-!
# Integrals over vertices

Integration over `M(g, n)` kills the classes of degree other than twice the dimension.  So a
translate of a theory of degree zero has as integral against a product of cotangent classes only
the terms of the right degree: on `M(0, 3)` the three-point number, on a space of dimension one
the number times one `ψ`, and the term with one more point carrying `T_2 ψ^2`.

## Main definitions

* `StableMappingClass.Moduli.IsPureDegree k x`: the class is homogeneous of degree `k`.
* `StableMappingClass.Moduli.psiProduct M k`: the product of powers of the cotangent classes.
* `StableMappingClass.Moduli.IntegralFacts M`: the integrals vanish off the top degree, are
  multiplicative on products and are normalised on `M(0, 3)`.

## Main results

* `StableMappingClass.Moduli.Frame.vertexIntegral_dimZero`: the integral over `M(0, 3)`.
* `StableMappingClass.Moduli.Frame.vertexIntegral_dimOne`: the integral in dimension one.
* `StableMappingClass.Moduli.Frame.integral_omega_eq`: the integral of a theory as a sum over
  graphs of products over vertices.
* `StableMappingClass.Moduli.Frame.repr_edgeCoeff`: the first edge term in the idempotents.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData TensorProduct

noncomputable section

namespace StableMappingClass.Moduli

universe u

section PureDegree

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class is homogeneous of degree `k`. -/
def IsPureDegree (k : ℕ) (x : ComplexCohomology X) : Prop :=
  ∃ a, x = ComplexCohomology.of k a

/-- The unit has degree zero. -/
theorem isPureDegree_one : IsPureDegree 0 (1 : ComplexCohomology X) := ⟨_, rfl⟩

/-- Degrees add up in products. -/
theorem IsPureDegree.mul {i j : ℕ} {x y : ComplexCohomology X} (hx : IsPureDegree i x)
    (hy : IsPureDegree j y) : IsPureDegree (i + j) (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨_, DirectSum.of_mul_of a b⟩

/-- Pulling back keeps the degree. -/
theorem IsPureDegree.pullback {k : ℕ} (f : C(X, Y)) {x : ComplexCohomology Y}
    (hx : IsPureDegree k x) : IsPureDegree k (ComplexCohomology.pullback f x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨_, singularCohomologyRingMap_of ℂ f k a⟩

/-- A power multiplies the degree. -/
theorem IsPureDegree.pow {k : ℕ} {x : ComplexCohomology X} (hx : IsPureDegree k x) (m : ℕ) :
    IsPureDegree (m * k) (x ^ m) := by
  induction m with
  | zero => simpa using isPureDegree_one
  | succ m ih => simpa [add_mul, pow_succ] using ih.mul hx

/-- The degree-zero part has degree zero. -/
theorem isPureDegree_degreeZero (x : ComplexCohomology X) :
    IsPureDegree 0 (ComplexCohomology.degreeZero X x) := ⟨_, rfl⟩

/-- The degree of an ordered product. -/
theorem isPureDegree_prod {m : ℕ} (x : Fin m → ComplexCohomology X) (d : Fin m → ℕ)
    (h : ∀ i, IsPureDegree (d i) (x i)) : IsPureDegree (∑ i, d i) (List.ofFn x).prod := by
  induction m with
  | zero => simpa using isPureDegree_one
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact (h 0).mul (ih _ _ fun i => h i.succ)

end PureDegree

/-- The product of the powers `k` of the cotangent classes. -/
def psiProduct (M : ModuliIntersectionData.{u}) {g m : ℕ} (k : Fin m → ℕ) :
    ComplexCohomology (M.space g m) :=
  (List.ofFn fun a => M.psiClass a ^ k a).prod

/-- The degree of a product of cotangent classes. -/
theorem isPureDegree_psiProduct (M : ModuliIntersectionData.{u}) {g m : ℕ} (k : Fin m → ℕ) :
    IsPureDegree (∑ a, k a * 2) (psiProduct M (g := g) k) :=
  isPureDegree_prod _ _ fun a => IsPureDegree.pow (⟨_, rfl⟩ : IsPureDegree 2 (M.psiClass a)) (k a)

/-- **The integrals**: they vanish off the top degree, are multiplicative on cross products and
give one on `M(0, 3)`. -/
structure IntegralFacts (M : ModuliIntersectionData.{u}) : Prop where
  integral_of : ∀ g n, 2 < 2 * g + n → ∀ k (a : singularCohomologyB ℂ (M.space g n) ℂ k),
    k ≠ 2 * (3 * g + n - 3) → M.integral g n (ComplexCohomology.of k a) = 0
  integrates : ∀ (N : ℕ) (gs ns : Fin N → ℕ),
    IntegratesCrossProducts (fun i => M.integral (gs i) (ns i)) (M.productIntegral gs ns)
  integral_one : M.integral 0 3 1 = 1

/-- The integral of a class of the wrong degree. -/
theorem IntegralFacts.eq_zero {M : ModuliIntersectionData.{u}} (H : IntegralFacts M) {g n k : ℕ}
    (h : 2 < 2 * g + n) {x : ComplexCohomology (M.space g n)} (hx : IsPureDegree k x)
    (hk : k ≠ 2 * (3 * g + n - 3)) : M.integral g n x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  exact H.integral_of g n h k a hk

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

/-- Against any class, the terms of a translate by a series starting in degree two with more than
`3g - 3 + n` forgotten points integrate to zero. -/
theorem IntegralFacts.integral_translationTerm_mul (H : IntegralFacts M) {T : ℕ → V}
    (hT : ∀ j < 2, T j = 0) {g n m : ℕ} (h : 2 < 2 * g + n) (hm : 3 * g + n - 2 ≤ m)
    (v : Fin n → V) (y : ComplexCohomology (M.space g (n + m))) :
    M.integral g (n + m)
      (M.translationTerm T (fun g n => ⇑(F.degreeZero.omega g n)) g n m v * y) = 0 := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | of l b =>
    rw [translationTerm, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hs : ∃ j, (k j : ℕ) < 2
    · obtain ⟨j, hj⟩ := hs
      have hz : F.degreeZero.omega g (n + m) (Fin.append v fun i => T (k i)) = 0 :=
        MultilinearMap.map_coord_zero _ (Fin.natAdd n j) (by rw [Fin.append_right]; exact hT _ hj)
      simp only [hz, zero_mul, map_zero]
    · push Not at hs
      refine H.eq_zero (by omega) (((isPureDegree_degreeZero _).mul
        (isPureDegree_prod _ _ fun j => IsPureDegree.pow (⟨_, rfl⟩ : IsPureDegree 2 _) _)).mul
          ⟨b, rfl⟩) ?_
      have h2 := Finset.card_nsmul_le_sum univ (fun i => (k i : ℕ)) 2 fun i _ => hs i
      rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
      rw [← Finset.sum_mul]
      omega

namespace Frame

variable (f : Frame F) (H : IntegralFacts M) (R : RMatrix F.pairing)
  {Θ : M.ClassFamily V}
  (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)

include H hΘ

omit f in
/-- The integral over a vertex as a sum over the numbers of forgotten points. -/
theorem vertexIntegral_eq {g n : ℕ} (h : 2 < 2 * g + n) (x : Fin n → V) (k : Fin n → ℕ) :
    M.integral g n (Θ g n x * psiProduct M k) =
      ∑ m ∈ Finset.range (3 * g + n - 2), (Nat.factorial m : ℂ)⁻¹ •
        ∑ k' : Fin m → Fin (3 * g + n + m - 2),
          if ∑ j, (k' j : ℕ) + ∑ a, k a = 3 * g + n + m - 3 then
            M.integral g (n + m) ((F.degreeZero.omega g (n + m)
                (Fin.append x fun j => R.translationCoeff F.unit (k' j)) *
              (List.ofFn fun j => M.psiClass (Fin.natAdd n j) ^ (k' j : ℕ)).prod) *
              ComplexCohomology.pullback (M.forgetMany h m) (psiProduct M k))
          else 0 := by
  obtain ⟨β, hβ, e⟩ := FurtherNotions.GiventalAction.exists_map_eq_sum hΘ h x
    ((M.integral g n).comp (LinearMap.mulRight ℂ (psiProduct M k))) (N := 3 * g + n - 2)
    fun m β hm hβ => (hβ _).trans <| H.integral_translationTerm_mul
      (fun j hj => translationCoeff_of_lt_two R F.unit hj) h hm x _
  refine e.trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply, hβ m, translationTerm, Finset.sum_mul,
    map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k' _ => ?_)
  split_ifs with hk
  · rfl
  · refine H.eq_zero (by omega) (((isPureDegree_degreeZero _).mul
      (isPureDegree_prod _ _ fun j => IsPureDegree.pow (⟨_, rfl⟩ : IsPureDegree 2 _) _)).mul
        ((isPureDegree_psiProduct M k).pullback _)) ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, zero_add]
    omega

/-- **The integral over `M(0, 3)`.** -/
theorem vertexIntegral_dimZero [Nonempty (M.space 0 3)] [Subsingleton (M.space 0 3)] {g n : ℕ}
    (hg : g = 0) (hn : n = 3) (x : Fin n → V) (k : Fin n → ℕ) :
    M.integral g n (Θ g n x * psiProduct M k) =
      if ∀ a, k a = 0 then f.tqftValue g x else 0 := by
  subst hg hn
  rw [vertexIntegral_eq H R hΘ (by norm_num) x k, Finset.sum_range_one, Fintype.sum_unique]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  have hx : ∀ w : Fin 0 → V, Fin.append x w = x := fun w =>
    funext fun i => Fin.append_left x w i
  by_cases hk : ∀ a, k a = 0
  · rw [if_pos hk, if_pos (by simp [hk])]
    have hp : psiProduct M (g := 0) k = 1 := by simp [psiProduct, hk]
    rw [hp, map_one, mul_one, List.ofFn_zero, List.prod_nil, mul_one]
    suffices key : ∀ w : Fin 0 → V,
        M.integral 0 3 (F.degreeZero.omega 0 3 (Fin.append x w)) = f.tqftValue 0 x from key _
    intro w
    rw [f.hasTQFTValues_zero_three, map_smul, H.integral_one, smul_eq_mul, mul_one]
    exact congrArg (f.tqftValue 0) (hx w)
  · rw [if_neg hk, if_neg]
    simpa using hk

/-- **The integral in dimension one.** -/
theorem vertexIntegral_dimOne {g n : ℕ} (hd : 3 * g + n = 4) (h : 2 < 2 * g + n)
    (h₀ : f.HasTQFTValues g n) (h₁ : f.HasTQFTValues g (n + 1)) (x : Fin n → V) (k : Fin n → ℕ) :
    M.integral g n (Θ g n x * psiProduct M k) =
      (if ∑ a, k a = 1 then f.tqftValue g x * M.integral g n (psiProduct M k) else 0) +
      if ∀ a, k a = 0 then
        f.tqftValue g (Fin.snoc x (PowerSeries.coeff 1 R.series F.unit)) *
          M.integral g (n + 1) (M.psiClass (Fin.last n) ^ 2)
      else 0 := by
  rw [vertexIntegral_eq H R hΘ h x k, show 3 * g + n - 2 = 2 by omega, Finset.sum_range_succ,
    Finset.sum_range_one]
  congr 1
  · rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_smul]
    rw [show 3 * g + n + 0 - 3 = 1 by omega]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    suffices key : ∀ w : Fin 0 → V,
        M.integral g n ((F.degreeZero.omega g n (Fin.append x w) * 1) *
          ComplexCohomology.pullback (ContinuousMap.id _) (psiProduct M k)) =
            f.tqftValue g x * M.integral g n (psiProduct M k) from key _
    intro w
    rw [mul_one, ComplexCohomology.pullback, singularCohomologyRingMap_id, AlgHom.id_apply,
      h₀, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
    congr 2
    exact funext fun i => Fin.append_left x w i
  · let two : Fin 1 → Fin (3 * g + n + 1 - 2) := fun _ => ⟨2, by omega⟩
    rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, Fintype.sum_eq_single two]
    · rw [Fin.sum_univ_one, show 3 * g + n + 1 - 3 = 2 by omega]
      refine ite_congr (by simp [two]) (fun hk => ?_) fun _ => rfl
      have hp : psiProduct M (g := g) k = 1 := by simp [psiProduct, hk]
      rw [hp, map_one, mul_one]
      show M.integral g (n + 1) (F.degreeZero.omega g (n + 1)
          (Fin.append x fun _ => R.translationCoeff F.unit 2) *
        (List.ofFn fun _ : Fin 1 => M.psiClass (Fin.last n) ^ 2).prod) = _
      rw [h₁, smul_mul_assoc, one_mul, map_smul, smul_eq_mul, translationCoeff_two,
        List.ofFn_succ, List.ofFn_zero, List.prod_singleton]
      congr 2
      exact Fin.append_right_eq_snoc x _
    · intro k' hk'
      rw [Fin.sum_univ_one]
      split_ifs with hk
      · have hlt : (k' 0 : ℕ) < 2 := by
          by_contra hge
          refine hk' (funext fun j => Fin.ext ?_)
          rw [Subsingleton.elim j 0]
          show (k' 0 : ℕ) = 2
          omega
        have hz : F.degreeZero.omega g (n + 1)
            (Fin.append x fun j => R.translationCoeff F.unit (k' j)) = 0 := by
          refine MultilinearMap.map_coord_zero _ (Fin.natAdd n 0) ?_
          rw [Fin.append_right]
          exact translationCoeff_of_lt_two R F.unit hlt
        simp [hz]
      · rfl

omit hΘ f in
/-- **The integral of a theory as a sum over graphs.** -/
theorem integral_omega_eq {g n : ℕ} (h : 2 < 2 * g + n) {Ω : M.ClassFamily V}
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ Ω) {r : ℕ}
    (b : Module.Basis (Fin r) ℂ V) (v : Fin n → V) :
    M.integral g n (Ω g n v) = ∑ Γ : StableGraph g n, (Γ.weight : ℂ) *
      ∑ k : Γ.Slot → Fin (3 * g + n - 2), ∑ i : Fin Γ.numEdges × Bool → Fin r,
        (∏ e, (b.tensorProduct b).repr
            (R.edgeCoeff F.pairing_nondegenerate (k (.inr (e, false))) (k (.inr (e, true))))
            (i (e, false), i (e, true))) *
          ∏ w, M.integral (Γ.genus w) (Γ.valence w)
            (Θ (Γ.genus w) (Γ.valence w)
                (fun a => Sum.elim (fun l => R.invCoeff (k (.inl l)) (v l)) (fun h => b (i h))
                  (Γ.slot w a)) *
              psiProduct M fun a => (k (Γ.slot w a) : ℕ)) := by
  obtain ⟨β, hβ, hv⟩ := hΩ g n h v r b
  rw [hv, map_sum]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  rw [map_smul, smul_eq_mul, ← mul_one (β Γ), hβ Γ 1, map_one, mul_one, graphTerm, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, H.integrates]
  rfl

omit H hΘ

/-- The copairing in the idempotents. -/
theorem copairing_eq :
    F.pairing.copairing F.pairing_nondegenerate =
      ∑ a, F.pairing.dualBasis F.pairing_nondegenerate f.basis a ⊗ₜ[ℂ] f.basis a := by
  have h : (dualTensorHomEquiv ℂ V V).symm LinearMap.id =
      ∑ a, f.basis.dualBasis a ⊗ₜ[ℂ] f.basis a := by
    rw [LinearEquiv.symm_apply_eq, map_sum]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    refine (f.basis.sum_repr x).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
    show _ = dualTensorHom ℂ V V (f.basis.dualBasis a ⊗ₜ[ℂ] f.basis a) x
    rw [dualTensorHom_apply, Module.Basis.coe_dualBasis, Module.Basis.coord_apply]
  rw [LinearMap.BilinForm.copairing, h, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.BilinForm.dualBasis,
    Module.Basis.map_apply]
  rfl

/-- **The constant term of the edge series in the idempotents.** -/
theorem repr_edgeCoeff (p q : Fin f.rank) :
    (f.basis.tensorProduct f.basis).repr (R.edgeCoeff F.pairing_nondegenerate 0 0) (p, q) =
      f.coord (PowerSeries.coeff 1 R.series (f.basis q)) p * (f.theta q)⁻¹ := by
  have hd : ∀ a, F.pairing.dualBasis F.pairing_nondegenerate f.basis a =
      (f.theta a)⁻¹ • f.basis a := fun a => f.coord.injective <| funext fun i => by
    rw [coord_dualBasis, map_smul, Pi.smul_apply, coord_basis]
    split_ifs <;> simp
  rw [edgeCoeff_zero_zero, f.copairing_eq, map_sum, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single q]
  · rw [TensorProduct.map_tmul, hd, Module.Basis.tensorProduct_repr_tmul_apply, LinearMap.id_apply,
      map_smul, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      basis, Module.Basis.ofEquivFun_repr_apply]
    simp [mul_comm]
  · intro a _ ha
    rw [TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply, LinearMap.id_apply,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm ha), zero_smul]
  · simp

end Frame

end StableMappingClass.Moduli
