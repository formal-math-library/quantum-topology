import Canon.NumberTheory.PAdicHodge.Kisin.Variety
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open WithConv HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian

namespace KisinVarietySanity

section PGL2

/-- The root datum of `PGL₂`: weights `Dual ℤ ℤ`, coweights `ℤ`, roots `±id`,
coroots `±2`. -/
def pgl2 : RootPairing Bool ℤ (Module.Dual ℤ ℤ) ℤ where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := ⟨fun b => if b then LinearMap.id else -LinearMap.id, by
    intro a b h
    cases a <;> cases b <;>
      first | rfl | (have := LinearMap.congr_fun h 1; simp only [Bool.false_eq_true, ↓reduceIte,
        LinearMap.neg_apply, LinearMap.id_coe, id_eq, Int.reduceNeg, reduceCtorEq] at this)⟩
  coroot := ⟨fun b => if b then 2 else -2, by
    intro a b h
    cases a <;> cases b <;> simp_all only [Bool.false_eq_true, ↓reduceIte, Int.reduceNeg,
      reduceCtorEq]⟩
  root_coroot_two i := by cases i <;> rfl
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> ext <;> rfl
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> rfl

/-- Roots of `PGL₂`. -/
@[simp] theorem pgl2_root (b : Bool) :
    pgl2.root b = if b then LinearMap.id else -LinearMap.id := rfl

/-- Coroots of `PGL₂`. -/
@[simp] theorem pgl2_coroot (b : Bool) : pgl2.coroot b = if b then 2 else -2 := rfl

/-- The pairing of `PGL₂` is evaluation. -/
@[simp] theorem pgl2_toLinearMap : pgl2.toLinearMap = LinearMap.id := rfl

/-- The base `{α}` of the `PGL₂` root datum. -/
def pgl2Base : pgl2.Base where
  support := {true}
  linearIndepOn_root := by
    simpa only [Finset.coe_singleton, linearIndepOn_singleton_iff, pgl2_root, ↓reduceIte, ne_eq]
      using LinearIndepOn.singleton (R := ℤ) (v := pgl2.root) (i := true) (pgl2.ne_zero true)
  linearIndepOn_coroot := by
    simp only [Finset.coe_singleton, pgl2_coroot, ↓reduceIte, Int.zsmul_eq_mul, mul_eq_zero,
      OfNat.ofNat_ne_zero, or_false, imp_self, implies_true, LinearIndepOn.singleton']
  root_mem_or_neg_mem i := by
    cases i
    · right
      simpa only [pgl2_root, Finset.coe_singleton, Set.image_singleton, ↓reduceIte,
        Bool.false_eq_true, neg_neg, SetLike.mem_coe] using
        AddSubmonoid.subset_closure (Set.mem_image_of_mem pgl2.root
          (by simp only [Finset.coe_singleton, Set.mem_singleton_iff] :
            true ∈ (({true} : Finset Bool) : Set Bool)))
    · left
      exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _
        (by simp only [Finset.coe_singleton, Set.mem_singleton_iff]))
  coroot_mem_or_neg_mem i := by
    cases i
    · right
      simpa only [pgl2_coroot, Int.reduceNeg, Finset.coe_singleton, Set.image_singleton,
        ↓reduceIte, Bool.false_eq_true, neg_neg, SetLike.mem_coe] using
        AddSubmonoid.subset_closure (Set.mem_image_of_mem pgl2.coroot
          (by simp only [Finset.coe_singleton, Set.mem_singleton_iff] :
            true ∈ (({true} : Finset Bool) : Set Bool)))
    · left
      exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _
        (by simp only [Finset.coe_singleton, Set.mem_singleton_iff]))

/-- For `PGL₂`, `0 ≤ α^∨`: the trivial coweight lies below the simple coroot `α^∨ = 2`
(`Gr_{≤α^∨}` contains the base point). -/
theorem pgl2_zero_isDominantLE_coroot : pgl2Base.IsDominantLE (0 : ℤ) 2 := by
  refine ⟨fun i _ => by
    simp only [pgl2_toLinearMap, pgl2_root, LinearMap.id_coe, id_eq, map_zero, Std.le_refl], ?_⟩
  rw [sub_zero]
  exact AddSubmonoid.subset_closure
    ⟨true, by simp only [pgl2Base, Finset.coe_singleton, Set.mem_singleton_iff], rfl⟩

/-- For `PGL₂`, `-α^∨ ≰ 0` although `0 - (-α^∨)` is a simple coroot: `-α^∨` is not dominant
(its orbit is that of `α^∨`, which is not in `Gr_{≤0}`). -/
theorem pgl2_not_isDominantLE_neg_coroot : ¬ pgl2Base.IsDominantLE (-2 : ℤ) 0 := by
  rintro ⟨h, -⟩
  have := h true (by simp only [pgl2Base, Finset.mem_singleton])
  simp only [pgl2_toLinearMap, pgl2_root, ↓reduceIte, LinearMap.id_coe, id_eq, Int.reduceNeg,
    Int.neg_nonneg, Int.reduceLE] at this

end PGL2

section Gm

variable (p : ℕ) [Fact p.Prime]

/-- `𝔾_m` over `𝔽_p`, as the Hopf algebra `𝔽_p[T, T⁻¹]`. -/
abbrev Gm := LaurentPolynomial (ZMod p)

/-- The root datum of `𝔾_m`: no roots, coweights `ℤ`. -/
def gmDatum : RootPairing Empty ℤ (Module.Dual ℤ ℤ) ℤ where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := ⟨Empty.elim, fun a => a.elim⟩
  coroot := ⟨Empty.elim, fun a => a.elim⟩
  root_coroot_two i := i.elim
  reflectionPerm _ := Equiv.refl _
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The (empty) base of the `𝔾_m` root datum. -/
def gmBase : gmDatum.Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- The cocharacter `T ↦ Tⁿ` of `𝔾_m`. -/
def gmCochar (n : ℤ) : Gm p →ₐc[ZMod p] LaurentPolynomial (ZMod p) :=
  AddMonoidAlgebra.mapDomainBialgHom (ZMod p) (AddMonoidHom.mulLeft n)

/-- The value `g(T)` of a point `g ∈ 𝔾_m(R)`. -/
def ev {R : Type*} [CommRing R] [Algebra (ZMod p) R] (g : Points (ZMod p) (Gm p) R) : R :=
  (g : WithConv (Gm p →ₐ[ZMod p] R)).ofConv (LaurentPolynomial.T 1)

variable {p} in
/-- `(fg)(T) = f(T) g(T)`: `T` is group-like. -/
theorem ev_mul {R : Type*} [CommRing R] [Algebra (ZMod p) R] (f g : Points (ZMod p) (Gm p) R) :
    ev p (f * g) = ev p f * ev p g := by
  simp only [ev, Units.val_mul, AlgHom.convMul_def, AlgHom.coe_comp, Function.comp_apply,
    Bialgebra.comulAlgHom_apply, LaurentPolynomial.comul_T, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

variable {p} in
/-- `g(T) g⁻¹(T) = 1`. -/
theorem ev_mul_inv {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (g : Points (ZMod p) (Gm p) R) : ev p g * ev p g⁻¹ = 1 := by
  rw [← ev_mul, mul_inv_cancel]
  simp only [ev, Units.val_one, AlgHom.convOne_apply, LaurentPolynomial.counit_T, map_one]

variable {p} in
/-- A point `g ∈ 𝔾_m(R)` is determined by its value `g(T)`. -/
theorem ev_injective {R : Type*} [CommRing R] [Algebra (ZMod p) R] :
    Function.Injective (ev p (R := R)) := fun _ _ h =>
  Units.ext (WithConv.ofConv_injective
    (AddMonoidAlgebra.algHom_ext' (MonoidHom.ext_mint h) (Subsingleton.elim _ _)))

variable {p} in
/-- `φ(g)(T)` is `g(T)` with `t ↦ t^p` substituted, `Σ aₙ tⁿ ↦ Σ aₙ t^{pn}`: the coefficient of
`t^{pn}` in `φ(g)(T)` is that of `tⁿ` in `g(T)`, and the coefficients off `pℤ` vanish. -/
theorem ev_absoluteFrobenius {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (g : LoopGroup (ZMod p) (Gm p) R) :
    (∀ n : ℤ, (ev p (LoopGroup.absoluteFrobenius p (Gm p) R g)).coeff ((p : ℤ) * n) =
      (ev p g).coeff n) ∧
    ∀ m : ℤ, ¬ (p : ℤ) ∣ m → (ev p (LoopGroup.absoluteFrobenius p (Gm p) R g)).coeff m = 0 := by
  change (∀ n : ℤ, (HahnSeries.embDomainRingHom (Γ := ℤ) (AddMonoidHom.mulLeft (p : ℤ)) _ _
      (ev p g)).coeff ((p : ℤ) * n) = _) ∧ ∀ m : ℤ, ¬ (p : ℤ) ∣ m →
    (HahnSeries.embDomainRingHom (Γ := ℤ) (AddMonoidHom.mulLeft (p : ℤ)) _ _ (ev p g)).coeff m = 0
  simp only [HahnSeries.embDomainRingHom_apply]
  exact ⟨fun _ => HahnSeries.embDomain_coeff,
    fun _ hm => HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩⟩

variable {p} in
/-- `φ` fixes the constants of `R`: if `g(T) = c ∈ R ⊆ R((t))` then `φ(g)(T) = c` (the
substitution `t ↦ t^p` is `R`-linear; `f ↦ f^p` would give `c^p`). -/
theorem ev_absoluteFrobenius_of_eq_C {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (g : LoopGroup (ZMod p) (Gm p) R) (c : R) (hg : ev p g = HahnSeries.C c) :
    ev p (LoopGroup.absoluteFrobenius p (Gm p) R g) = HahnSeries.C c := by
  change HahnSeries.embDomainRingHom (Γ := ℤ) (AddMonoidHom.mulLeft (p : ℤ)) _ _ (ev p g) = _
  rw [hg]
  exact HahnSeries.embDomainRingHom_C

/-- `t^0 = 1`: the zero cocharacter of `𝔾_m` gives the unit of the loop group. -/
theorem tPow_gmCochar_zero : tPow (ZMod p) (Gm p) (gmCochar p 0) = 1 := by
  refine Units.ext (WithConv.ofConv_injective
    (AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)))
  change LaurentPolynomial.toLaurentSeriesAlgHom (ZMod p)
      (gmCochar p 0 (AddMonoidAlgebra.single n 1)) =
    algebraMap (ZMod p) (LaurentSeries (ZMod p))
      (Coalgebra.counit (AddMonoidAlgebra.single n (1 : ZMod p)))
  rw [gmCochar, AddMonoidAlgebra.mapDomainBialgHom_single,
    show AddMonoidHom.mulLeft (0 : ℤ) n = 0 from zero_mul n, ← AddMonoidAlgebra.one_def, map_one]
  simp only [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul, LaurentPolynomial.counit_T]

variable (K : Type*) [Field K] [Algebra (ZMod p) K]

/-- The point `t ∈ 𝔾_m(K((t)))`. -/
def tK : LoopGroup (ZMod p) (Gm p) K :=
  Points.ofAlgHom (ZMod p) (Gm p) (AddMonoidAlgebra.lift (ZMod p) (LaurentSeries K) ℤ
    { toFun := fun n => HahnSeries.single n.toAdd 1
      map_one' := by simp only [toAdd_one, HahnSeries.single_zero_one]
      map_mul' := fun a b => by simp only [toAdd_mul, HahnSeries.single_mul_single, mul_one] })

/-- `t(T) = t`. -/
theorem ev_tK : ev p (tK p K) = HahnSeries.single 1 1 := by
  change AddMonoidAlgebra.lift (ZMod p) (LaurentSeries K) ℤ _ (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
  rfl

/-- The absolute Frobenius sends the point `t ∈ 𝔾_m(K((t)))` to `t^p`
(`Σ aᵢ tⁱ ↦ Σ aᵢ t^{ip}`; the relative Frobenius would fix `t`). -/
theorem absoluteFrobenius_tK :
    ev p (LoopGroup.absoluteFrobenius p (Gm p) K (tK p K)) = HahnSeries.single (p : ℤ) 1 := by
  change HahnSeries.embDomainRingHom (Γ := ℤ) (AddMonoidHom.mulLeft (p : ℤ)) _ _
    (ev p (tK p K)) = _
  rw [ev_tK, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_single]
  exact congrArg (HahnSeries.single · 1) (mul_one (p : ℤ))

/-- `t⁻¹(T) = t⁻¹`. -/
theorem ev_tK_inv : ev p (tK p K)⁻¹ = HahnSeries.single (-1) 1 := by
  have h := ev_mul_inv (tK p K)
  rw [ev_tK] at h
  refine mul_left_cancel₀ (HahnSeries.single_ne_zero one_ne_zero) (h.trans ?_)
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]

/-- `t^n(T) = tⁿ` for the cocharacter `T ↦ Tⁿ`, base-changed to `K`. -/
theorem ev_map_tPow_gmCochar (n : ℤ) :
    ev p (LoopGroup.map (ZMod p) (Gm p) (Algebra.ofId (ZMod p) K)
      (tPow (ZMod p) (Gm p) (gmCochar p n))) = HahnSeries.single n 1 := by
  change LaurentSeries.mapAlgHom (Algebra.ofId (ZMod p) K)
      (LaurentPolynomial.toLaurentSeriesAlgHom (ZMod p)
        (gmCochar p n (AddMonoidAlgebra.single 1 1))) = _
  rw [gmCochar, AddMonoidAlgebra.mapDomainBialgHom_single, LaurentPolynomial.toLaurentSeriesAlgHom,
    AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
  simp only [LaurentSeries.mapAlgHom, Algebra.toRingHom_ofId, AddMonoidHom.coe_mulLeft, mul_one,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, AlgHom.coe_mk, RingHom.coe_mk]
  exact (HahnSeries.map_single ((algebraMap (ZMod p) K : ZMod p →+* K) : ZeroHom (ZMod p) K)).trans
    (congrArg (HahnSeries.single n) (map_one (algebraMap (ZMod p) K)))

variable [IsAlgClosed K]

/-- Degenerate case: for `G = 𝔾_m`, `γ = 1`, `μ = 0`, the base point `G(K[[t]])` lies on the
Kisin variety (`φ(1) = 1 ∈ (LG)_{≤0}`). -/
theorem kisinVariety_gm_basePoint_mem :
    (QuotientGroup.mk 1 : AffineGrassmannian (ZMod p) (Gm p) K) ∈
      kisinVariety p (Gm p) gmBase (gmCochar p) 1 0 K :=
  ⟨1, rfl, 0, ⟨fun i => i.elim, by simp only [sub_self, zero_mem]⟩, 1, 1,
    by simp only [inv_one, map_one, mul_one, tPow_gmCochar_zero]⟩

/-- Test, `n = 1` (`𝔾_m`, `γ = 1`): `t G(K[[t]])` lies on `X(Φ, (p - 1)·1)`, since
`t⁻¹ φ(t) = t^{p-1} = t^λ` for `λ = p - 1`. -/
theorem kisinVariety_gm_t_mem :
    (QuotientGroup.mk (tK p K) : AffineGrassmannian (ZMod p) (Gm p) K) ∈
      kisinVariety p (Gm p) gmBase (gmCochar p) 1 (((p : ℤ) - 1) * 1) K := by
  refine ⟨tK p K, rfl, ((p : ℤ) - 1) * 1, ⟨fun i => i.elim, ?_⟩, 1, 1, ?_⟩
  · rw [sub_self]
    exact zero_mem _
  · simp only [map_one, mul_one, one_mul]
    apply ev_injective
    rw [ev_mul, ev_tK_inv, absoluteFrobenius_tK, ev_map_tPow_gmCochar,
      HahnSeries.single_mul_single, mul_one, neg_add_eq_sub]

/-- For `G = 𝔾_m`, `γ = 1`, `μ = 0`, the point `t G(K[[t]])` is NOT on the Kisin variety:
`g = t·u` gives `g⁻¹ φ(g) = t^{p-1} u⁻¹ φ(u) ∉ G(K[[t]]) = (LG)_{≤0}`. Under the relative
Frobenius, or with `φ` omitted, every `t^n` would lie on it. -/
theorem kisinVariety_gm_t_not_mem :
    (QuotientGroup.mk (tK p K) : AffineGrassmannian (ZMod p) (Gm p) K) ∉
      kisinVariety p (Gm p) gmBase (gmCochar p) 1 0 K := by
  rintro ⟨g, hg, lam, ⟨-, hlam⟩, a, c, hac⟩
  have hl : lam = 0 := by
    simpa only [gmBase, Finset.coe_empty, Set.image_empty, AddSubmonoid.closure_empty, zero_sub,
      AddSubmonoid.mem_bot, neg_eq_zero] using hlam
  subst hl
  rw [map_one, mul_one, tPow_gmCochar_zero, map_one, mul_one] at hac
  obtain ⟨u, hu⟩ := QuotientGroup.eq.mp hg.symm
  have hg' : g = tK p K * ArcGroup.toLoopGroup (ZMod p) (Gm p) K u := by
    rw [hu, mul_inv_cancel_left]
  have hF : LoopGroup.absoluteFrobenius p (Gm p) K g =
      g * (ArcGroup.toLoopGroup (ZMod p) (Gm p) K a *
        ArcGroup.toLoopGroup (ZMod p) (Gm p) K c) := by
    rw [← hac, mul_inv_cancel_left]
  have hp1 : ¬ (p : ℤ) ∣ 1 := fun h => (Fact.out : p.Prime).one_lt.ne'
    (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h)
  have h1 := congrArg (fun x => (ev p x).coeff 1) hF
  rw [(ev_absoluteFrobenius g).2 1 hp1, ev_mul, ev_mul, hg', ev_mul, ev_tK] at h1
  change (0 : K) = (HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ K (ev p u) *
    (HahnSeries.ofPowerSeries ℤ K (ev p a) * HahnSeries.ofPowerSeries ℤ K (ev p c))).coeff 1 at h1
  rw [← HahnSeries.ofPowerSeries_X, ← map_mul, ← map_mul, ← map_mul] at h1
  change (0 : K) = (HahnSeries.ofPowerSeries ℤ K _).coeff ((0 + 1 : ℕ) : ℤ) at h1
  rw [HahnSeries.ofPowerSeries_apply_coeff, mul_assoc, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul] at h1
  have hU : PowerSeries.constantCoeff (ev p u) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (by rw [← map_mul, ev_mul_inv, map_one])
  have hA : PowerSeries.constantCoeff (ev p a) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (by rw [← map_mul, ev_mul_inv, map_one])
  have hC : PowerSeries.constantCoeff (ev p c) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (by rw [← map_mul, ev_mul_inv, map_one])
  exact mul_ne_zero hU (mul_ne_zero hA hC) h1.symm

end Gm

end KisinVarietySanity
