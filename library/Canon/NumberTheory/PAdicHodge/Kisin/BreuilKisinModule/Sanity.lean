import Canon.NumberTheory.PAdicHodge.Kisin.BreuilKisinModule
import Mathlib.RingTheory.WittVector.Compare

noncomputable section

open TensorProduct CategoryTheory

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k]

local notation "𝔖" => BreuilKisinRing p k

/-- Characterisation: `φ_𝔖(u) = u^p`.
Catalogue: nt-con-breuil-kisin-ring-s-w-k-u. -/
theorem BreuilKisinRing.frobenius_X :
    BreuilKisinRing.frobenius p k PowerSeries.X = PowerSeries.X ^ p := by
  simp only [BreuilKisinRing.frobenius, RingHom.comp_apply, PowerSeries.map_X,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, PowerSeries.expand_X]

/-- Characterisation: `φ_𝔖` restricts to the Witt vector Frobenius `F` on `W(k)`.
Catalogue: nt-con-breuil-kisin-ring-s-w-k-u. -/
theorem BreuilKisinRing.frobenius_C (w : WittVector p k) :
    BreuilKisinRing.frobenius p k (PowerSeries.C w) = PowerSeries.C (WittVector.frobenius w) := by
  simp only [BreuilKisinRing.frobenius, RingHom.comp_apply, PowerSeries.map_C,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, PowerSeries.expand_C]

/-- `φ_𝔖` as a `φ_𝔖`-semilinear self-map of `𝔖`. -/
def BreuilKisinRing.frobeniusSL : 𝔖 →ₛₗ[BreuilKisinRing.frobenius p k] 𝔖 where
  toFun := BreuilKisinRing.frobenius p k
  map_add' := map_add _
  map_smul' a b := map_mul _ a b

variable {p k} (E : Polynomial (WittVector p k))

/-- `c · m` lies in the `𝔖`-span of the image of `c · φ_𝔖`. -/
theorem BreuilKisinRing.mul_mem_span_twist (c m : 𝔖) :
    c * m ∈ Submodule.span 𝔖 (Set.range (c • BreuilKisinRing.frobeniusSL p k)) := by
  have h1 : (c • BreuilKisinRing.frobeniusSL p k) 1 = c := by
    simp [BreuilKisinRing.frobeniusSL]
  have h0 : (c • BreuilKisinRing.frobeniusSL p k) 1 ∈
      Submodule.span 𝔖 (Set.range (c • BreuilKisinRing.frobeniusSL p k)) :=
    Submodule.subset_span (Set.mem_range_self 1)
  have h2 := Submodule.smul_mem _ m h0
  rwa [h1, smul_eq_mul, mul_comm] at h2

/-- The unit object `(𝔖, φ_𝔖)`, of `E`-height `0`. -/
abbrev BreuilKisinModule.unit : BreuilKisinModule p k E where
  carrier := 𝔖
  phi := (1 : 𝔖) • BreuilKisinRing.frobeniusSL p k
  exists_pow_smul_mem := ⟨0, fun m => by
    have h := BreuilKisinRing.mul_mem_span_twist (p := p) (k := k) 1 m
    rwa [one_mul, ← one_smul 𝔖 m, ← pow_zero (Polynomial.aeval (PowerSeries.X : 𝔖) E)] at h⟩

/-- Test (Breuil–Kisin twist): `(𝔖, E · φ_𝔖)` is a Breuil–Kisin module (of `E`-height `1`), for
every `E`; it is not étale, so finite `E`-height is strictly weaker than étaleness.
Catalogue: nt-def-breuil-kisin-module-2. -/
theorem BreuilKisinModule.exists_eisenstein_twist :
    ∃ (M : BreuilKisinModule p k E) (e : M.carrier ≃ₗ[𝔖] 𝔖), ∀ m,
      e (M.phi m) = Polynomial.aeval (PowerSeries.X : 𝔖) E * BreuilKisinRing.frobenius p k (e m) :=
  ⟨{ carrier := 𝔖
     phi := Polynomial.aeval (PowerSeries.X : 𝔖) E • BreuilKisinRing.frobeniusSL p k
     exists_pow_smul_mem := ⟨1, fun m => by
       rw [pow_one, smul_eq_mul]
       exact BreuilKisinRing.mul_mem_span_twist _ m⟩ }, LinearEquiv.refl _ _, fun _ => rfl⟩

variable (p) in
/-- `E = u - p ∈ W(𝔽_p)[u]`, the Eisenstein polynomial of `π = p` for `K = ℚ_p`. -/
def eisensteinP : Polynomial (WittVector p (ZMod p)) :=
  Polynomial.X - Polynomial.C (p : WittVector p (ZMod p))

variable (p) in
/-- Non-instance: `(𝔖, u · φ_𝔖)` over `k = 𝔽_p` is not of finite `(u - p)`-height, since
`(u - p)^h ∉ u 𝔖`.
Catalogue: nt-def-breuil-kisin-module-2. -/
theorem BreuilKisinModule.not_exists_u_twist :
    ¬ ∃ (M : BreuilKisinModule p (ZMod p) (eisensteinP p))
      (e : M.carrier ≃ₗ[BreuilKisinRing p (ZMod p)] BreuilKisinRing p (ZMod p)), ∀ m,
        e (M.phi m) = PowerSeries.X * BreuilKisinRing.frobenius p (ZMod p) (e m) := by
  rintro ⟨M, e, he⟩
  obtain ⟨h, hh⟩ := M.exists_pow_smul_mem
  have hle : Submodule.map (e : M.carrier →ₗ[BreuilKisinRing p (ZMod p)] _)
      (Submodule.span _ (Set.range M.phi)) ≤ Ideal.span {PowerSeries.X} := by
    rw [Submodule.map_span_le]
    rintro _ ⟨m, rfl⟩
    rw [LinearEquiv.coe_coe, he]
    exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  have hmem := hle (Submodule.mem_map_of_mem (hh (e.symm 1)))
  rw [LinearEquiv.coe_coe, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one,
    Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_pow] at hmem
  have hc : PowerSeries.constantCoeff (Polynomial.aeval (PowerSeries.X :
      BreuilKisinRing p (ZMod p)) (eisensteinP p)) = -(p : WittVector p (ZMod p)) := by
    simp [eisensteinP]
  rw [hc] at hmem
  have hp : (p : WittVector p (ZMod p)) ≠ 0 := fun h0 => by
    have h1 := congrArg (WittVector.equiv p) h0
    rw [map_natCast, map_zero] at h1
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h1
  exact hp (neg_eq_zero.1 (eq_zero_of_pow_eq_zero hmem))

/-- Characterisation (Mod^φ ⊆ Mod^{φ,N} via `N = 0`): every Breuil–Kisin module with `N = 0` is an
object of `Mod^{φ,N}_{/𝔖}`.
Catalogue: nt-def-category-mod-phi-n-s-of-breuil-kisin-modules-with-a-monodrom. -/
theorem BreuilKisinPhiNModule.exists_monodromy_zero (K₀ : Type u) [Field K₀]
    [Algebra (WittVector p k) K₀] (σ : K₀ →+* K₀)
    (hσW : ∀ w, σ (algebraMap (WittVector p k) K₀ w) =
      algebraMap (WittVector p k) K₀ (WittVector.frobenius w))
    (M : BreuilKisinModule p k E) :
    ∃ M' : BreuilKisinPhiNModule p k E K₀ σ hσW, M'.toBreuilKisinModule = M ∧ M'.monodromy = 0 :=
  ⟨⟨M, 0, fun x => by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]⟩,
    rfl, rfl⟩

variable (p) in
/-- `ℚ_p` as a `W(𝔽_p)`-algebra, through `W(𝔽_p) ≅ ℤ_p ⊆ ℚ_p`. -/
instance wittZModAlgebraPadic : Algebra (WittVector p (ZMod p)) ℚ_[p] :=
  ((PadicInt.Coe.ringHom).comp (WittVector.equiv p).toRingHom).toAlgebra

variable (p) in
/-- `σ = id` on `ℚ_p` lifts the Frobenius `F = id` of `W(𝔽_p)`. -/
theorem id_algebraMap_wittZMod (w : WittVector p (ZMod p)) :
    RingHom.id ℚ_[p] (algebraMap _ ℚ_[p] w) = algebraMap _ ℚ_[p] (WittVector.frobenius w) := by
  rw [WittVector.frobenius_zmodp, RingHom.id_apply]

/-- Non-instance: on the unit object `(𝔖, φ_𝔖)` over `𝔽_p` (`K₀ = ℚ_p`, `σ = id`) the identity is
not a monodromy operator: `N φ = p φ N` would give `φ = p φ` on `ℚ_p ⊗ 𝔖/u𝔖 = ℚ_p`.
Catalogue: nt-def-category-mod-phi-n-s-of-breuil-kisin-modules-with-a-monodrom. -/
theorem BreuilKisinPhiNModule.not_exists_unit_monodromy_id
    (E : Polynomial (WittVector p (ZMod p))) :
    ¬ ∃ M : BreuilKisinPhiNModule p (ZMod p) E ℚ_[p] (RingHom.id ℚ_[p]) (id_algebraMap_wittZMod p),
      M.toBreuilKisinModule = BreuilKisinModule.unit E ∧ M.monodromy = LinearMap.id := by
  rintro ⟨⟨M, N, hN⟩, hM, hN'⟩
  dsimp only at hM hN'
  subst hM
  set x : ℚ_[p] ⊗[WittVector p (ZMod p)] (BreuilKisinModule.unit E).fiber :=
    1 ⊗ₜ Submodule.Quotient.mk (1 : BreuilKisinRing p (ZMod p)) with hx
  have hΦ : (BreuilKisinModule.unit E).baseFiberPhi ℚ_[p] (RingHom.id ℚ_[p])
      (id_algebraMap_wittZMod p) x = x := by
    rw [hx]
    change (RingHom.id ℚ_[p] 1) ⊗ₜ Submodule.Quotient.mk
      ((1 : BreuilKisinRing p (ZMod p)) • BreuilKisinRing.frobenius p (ZMod p) 1) = _
    rw [map_one, map_one, one_smul]
  have h1 := hN x
  rw [hN', LinearMap.id_apply, LinearMap.id_apply, hΦ] at h1
  have hx0 : x = 0 := by
    have h2 : ((p : ℚ_[p]) - 1) • x = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left
      (sub_ne_zero.2 (by exact_mod_cast (Fact.out : p.Prime).ne_one))
  let g : (BreuilKisinModule.unit E).fiber →ₗ[WittVector p (ZMod p)] WittVector p (ZMod p) :=
    Submodule.liftQ _ (PowerSeries.coeff 0) fun y hy => by
      rw [Submodule.restrictScalars_mem] at hy
      change PowerSeries.coeff 0 (y : BreuilKisinRing p (ZMod p)) = 0
      refine Submodule.smul_induction_on (p := fun y => PowerSeries.coeff 0 y = 0) hy
        (fun r hr n _ => ?_) fun a b ha hb => by rw [map_add, ha, hb, add_zero]
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      rw [smul_eq_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
        PowerSeries.constantCoeff_X, mul_zero, zero_mul]
  have h3 := congrArg (TensorProduct.rid (WittVector p (ZMod p)) ℚ_[p] ∘ LinearMap.lTensor ℚ_[p] g)
    hx0
  simp only [hx, Function.comp_apply, LinearMap.lTensor_tmul, map_zero, g,
    TensorProduct.rid_tmul] at h3
  have h4 : PowerSeries.coeff 0 (1 : BreuilKisinRing p (ZMod p)) • (1 : ℚ_[p]) = 0 := h3
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, one_smul] at h4
  exact one_ne_zero h4

section Isogeny

variable {E} {K₀ : Type u} [Field K₀] [Algebra (WittVector p k) K₀]

variable {σ : K₀ →+* K₀} {hσW : ∀ w, σ (algebraMap (WittVector p k) K₀ w) =
    algebraMap (WittVector p k) K₀ (WittVector.frobenius w)}

/-- Multiplication by `n` on an object of `Mod^{φ,N}_{/𝔖}`. -/
def BreuilKisinPhiNModule.nsmulHom (M : BreuilKisinPhiNModule p k E K₀ σ hσW) (n : ℕ) : M ⟶ M :=
  ⟨⟨n • LinearMap.id, fun m => by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_nsmul]⟩, fun x => by
    have h : ∀ y, BreuilKisinModule.baseFiberMap K₀
        (⟨n • LinearMap.id, fun m => by
          simp only [LinearMap.smul_apply, LinearMap.id_apply, map_nsmul]⟩ :
          M.toBreuilKisinModule ⟶ M.toBreuilKisinModule) y = n • y := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero, smul_zero]
      | tmul c z =>
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        change c ⊗ₜ Submodule.Quotient.mk (n • m) = _
        rw [Submodule.Quotient.mk_smul, TensorProduct.tmul_smul]
      | add y z hy hz => rw [map_add, hy, hz, smul_add]
    rw [h, h, map_nsmul]⟩

/-- Characterisation: multiplication by `p` is a `p`-isogeny, so it becomes invertible in
`Mod^{φ,N}_{/𝔖} ⊗ ℚ_p`.
Catalogue: nt-con-the-functor-theta-mod-phi-n-s-x-qp-mod-phi-n-0-o. -/
theorem BreuilKisinPhiNModule.isogeny_nsmulHom_p (M : BreuilKisinPhiNModule p k E K₀ σ hσW) :
    BreuilKisinPhiNModule.isogeny p k E K₀ σ hσW (M.nsmulHom p) :=
  ⟨M.nsmulHom 1, 1, LinearMap.ext fun m => by
    change 1 • p • m = p ^ 1 • m
    rw [one_smul, pow_one], LinearMap.ext fun m => by
    change p • 1 • m = p ^ 1 • m
    rw [one_smul, pow_one]⟩

end Isogeny

section Theta

open PowerSeries.openUnitDiscAlgebra

variable {E}

variable {K₀ : Type u} [NormedField K₀] [IsUltrametricDist K₀] [Algebra (WittVector p k) K₀]

/-- Characterisation: the inclusion `𝔖 → 𝒪` sends `u` to the coordinate `u` of the open disc.
Catalogue: nt-con-the-functor-theta-mod-phi-n-s-x-qp-mod-phi-n-0-o. -/
theorem BreuilKisinRing.toOpenUnitDisc_X (hW : ∀ w : WittVector p k, ‖algebraMap _ K₀ w‖ ≤ 1) :
    BreuilKisinRing.toOpenUnitDisc p k hW PowerSeries.X = coordinate K₀ :=
  Subtype.ext (PowerSeries.map_X _)

variable {σ : K₀ →+* K₀} {hσW : ∀ w, σ (algebraMap (WittVector p k) K₀ w) =
    algebraMap (WittVector p k) K₀ (WittVector.frobenius w)}

variable [Fact (∀ w : WittVector p k, ‖algebraMap (WittVector p k) K₀ w‖ ≤ 1)]
  {hσ : ∀ a, ‖σ a‖ = ‖a‖} {R : RobbaRing K₀} {φR : R.Frobenius σ hσ p}
  (Θ : BreuilKisinPhiNModule.Theta p k E σ hσW hσ φR)

/-- Characterisation: `Θ` preserves rank, `rank_𝒪 Θ(M) = rank_𝔖 M`.
Catalogue: nt-con-the-functor-theta-mod-phi-n-s-x-qp-mod-phi-n-0-o. -/
theorem BreuilKisinPhiNModule.Theta.finrank_obj [Nontrivial k]
    (M : BreuilKisinPhiNModule p k E K₀ σ hσW) :
    Module.finrank (PowerSeries.openUnitDiscAlgebra K₀) (Θ.functor.obj M).obj.toPhiModule.carrier =
      Module.finrank 𝔖 M.toBreuilKisinModule.carrier := by
  rw [(Θ.equiv M).finrank_eq, Module.finrank_baseChange]

/-- Characterisation: on `M ⊆ Θ(M)` (`m ↦ 1 ⊗ m`) the Frobenius of `Θ(M)` is `φ_M`.
Catalogue: nt-con-the-functor-theta-mod-phi-n-s-x-qp-mod-phi-n-0-o. -/
theorem BreuilKisinPhiNModule.Theta.phi_one_tmul (M : BreuilKisinPhiNModule p k E K₀ σ hσW)
    (m : M.toBreuilKisinModule.carrier) :
    Θ.equiv M ((Θ.functor.obj M).obj.toPhiModule.phi ((Θ.equiv M).symm (1 ⊗ₜ m))) =
      1 ⊗ₜ M.toBreuilKisinModule.phi m := by
  rw [Θ.phi_equiv_symm, map_one, LinearEquiv.apply_symm_apply]

/-- Characterisation: `Θ` detects the monodromy, `N_{Θ(M)} = 0 ↔ N_M = 0`.
Catalogue: nt-con-the-functor-theta-mod-phi-n-s-x-qp-mod-phi-n-0-o. -/
theorem BreuilKisinPhiNModule.Theta.monodromy_eq_zero_iff
    (M : BreuilKisinPhiNModule p k E K₀ σ hσW) :
    (Θ.functor.obj M).obj.monodromy = 0 ↔ M.monodromy = 0 := by
  constructor
  · intro h
    refine LinearMap.ext fun x => (Θ.fiberEquiv M).injective ?_
    rw [← Θ.monodromy_fiberEquiv, h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  · intro h
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (Θ.fiberEquiv M).surjective y
    rw [Θ.monodromy_fiberEquiv, h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- Characterisation: `Θ` is compatible with multiplication by `n`, `Θ(n · 1_M) = n · 1_{Θ(M)}`.
Catalogue: nt-con-the-functor-theta-mod-phi-n-s-x-qp-mod-phi-n-0-o. -/
theorem BreuilKisinPhiNModule.Theta.map_nsmulHom (M : BreuilKisinPhiNModule p k E K₀ σ hσW)
    (n : ℕ) (x : (Θ.functor.obj M).obj.toPhiModule.carrier) :
    (Θ.functor.map (M.nsmulHom n)).hom.hom.toLinearMap x = n • x := by
  refine (Θ.equiv M).injective ?_
  rw [Θ.equiv_map, map_nsmul]
  induction Θ.equiv M x using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | tmul a m =>
    rw [LinearMap.lTensor_tmul]
    change a ⊗ₜ (n • m) = _
    rw [TensorProduct.tmul_smul]
  | add y z hy hz => rw [map_add, hy, hz, smul_add]

end Theta

