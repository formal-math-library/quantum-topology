import Canon.NumberTheory.ArithmeticDuality.EulerCharacteristic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic

open CategoryTheory Limits

noncomputable section

namespace NT.Witnesses.NumberTheory.ArithmeticDuality.EulerCharacteristic

section OortTate

open Module AlgebraicGeometry AlgebraicGeometry.GroupScheme Polynomial
open TensorProduct Coalgebra

variable {K H : Type*} [Field K] [CommRing H] [HopfAlgebra K H]

/-- A bialgebra of dimension `2` has a nonzero element in the augmentation ideal. -/
theorem exists_ne_zero_counit_eq_zero [Module.Finite K H] (hH : finrank K H = 2) :
    ∃ x : H, x ≠ 0 ∧ counit (R := K) x = 0 := by
  by_contra! h
  have hinj : Function.Injective (counit (R := K) (A := H)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    exact h x hx0 hx
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [hH, Module.finrank_self] at this
  omega

/-- `1, x` with `ε(x) = 0`, `x ≠ 0` are linearly independent (in coordinates). -/
theorem coeffs_eq_zero {x : H} (hx : x ≠ 0) (hε : counit (R := K) x = 0) {s t : K}
    (hst : s • (1 : H) + t • x = 0) : s = 0 ∧ t = 0 := by
  have h1 := congrArg (counit (R := K)) hst
  simp only [map_add, map_smul, Bialgebra.counit_one, hε, smul_eq_mul, mul_one, mul_zero,
    add_zero, map_zero] at h1
  subst h1
  rw [zero_smul, zero_add] at hst
  exact ⟨rfl, (smul_eq_zero.1 hst).resolve_right hx⟩

/-- `1, x` with `ε(x) = 0`, `x ≠ 0` are linearly independent. -/
theorem linearIndependent_one {x : H} (hx : x ≠ 0) (hε : counit (R := K) x = 0) :
    LinearIndependent K ![1, x] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg (counit (R := K)) hst
  simp only [map_add, map_smul, Bialgebra.counit_one, hε, smul_eq_mul, mul_one, mul_zero,
    add_zero, map_zero] at h1
  subst h1
  rw [zero_smul, zero_add] at hst
  exact ⟨rfl, (smul_eq_zero.1 hst).resolve_right hx⟩

/-- The basis `1, x` of a two-dimensional bialgebra, `x` in the augmentation ideal. -/
noncomputable def basisOne [Module.Finite K H] (hH : finrank K H = 2) {x : H} (hx : x ≠ 0)
    (hε : counit (R := K) x = 0) : Basis (Fin 2) K H :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_one hx hε) (by simp [hH])

theorem basisOne_zero [Module.Finite K H] (hH : finrank K H = 2) {x : H} (hx : x ≠ 0)
    (hε : counit (R := K) x = 0) : basisOne hH hx hε 0 = 1 := by
  simp [basisOne]

theorem basisOne_one [Module.Finite K H] (hH : finrank K H = 2) {x : H} (hx : x ≠ 0)
    (hε : counit (R := K) x = 0) : basisOne hH hx hε 1 = x := by
  simp [basisOne]

/-- Every element is `d + e x`. -/
theorem eq_of_basisOne [Module.Finite K H] (hH : finrank K H = 2) {x : H} (hx : x ≠ 0)
    (hε : counit (R := K) x = 0) (z : H) : ∃ d e : K, z = d • 1 + e • x := by
  refine ⟨(basisOne hH hx hε).repr z 0, (basisOne hH hx hε).repr z 1, ?_⟩
  conv_lhs => rw [← (basisOne hH hx hε).sum_repr z]
  rw [Fin.sum_univ_two, basisOne_zero, basisOne_one]

/-- Every element of `H ⊗ H` in the basis `1 ⊗ 1, 1 ⊗ x, x ⊗ 1, x ⊗ x`. -/
theorem eq_of_tensor [Module.Finite K H] (hH : finrank K H = 2) {x : H} (hx : x ≠ 0)
    (hε : counit (R := K) x = 0) (P : H ⊗[K] H) : ∃ c : Fin 2 → Fin 2 → K,
    P = c 0 0 • (1 ⊗ₜ 1) + c 0 1 • (1 ⊗ₜ x) + c 1 0 • (x ⊗ₜ 1) + c 1 1 • (x ⊗ₜ x) := by
  let b := basisOne hH hx hε
  let B := b.tensorProduct b
  refine ⟨fun i j => B.repr P (i, j), ?_⟩
  conv_lhs => rw [← B.sum_repr P]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [B, Basis.tensorProduct_apply, b, basisOne_zero, basisOne_one]
  abel

theorem tmul_self_ne_zero [Module.Finite K H] (hH : finrank K H = 2) {x : H} (hx : x ≠ 0)
    (hε : counit (R := K) x = 0) : x ⊗ₜ[K] x ≠ 0 := by
  have := ((basisOne hH hx hε).tensorProduct (basisOne hH hx hε)).ne_zero (1, 1)
  rwa [Basis.tensorProduct_apply, basisOne_one] at this

/-- The counit laws force `Δx = x ⊗ 1 + 1 ⊗ x + λ x ⊗ x`. -/
theorem exists_comul_eq [Module.Finite K H] (hH : finrank K H = 2) {x : H} (hx : x ≠ 0)
    (hε : counit (R := K) x = 0) :
    ∃ l : K, comul (R := K) x = x ⊗ₜ 1 + 1 ⊗ₜ x + l • (x ⊗ₜ x) := by
  obtain ⟨c, hc⟩ := eq_of_tensor hH hx hε (comul (R := K) x - x ⊗ₜ 1 - 1 ⊗ₜ x)
  have hr := congrArg (LinearMap.rTensor H (counit (R := K) (A := H))) hc
  have hl := congrArg (LinearMap.lTensor H (counit (R := K) (A := H))) hc
  simp only [map_sub, map_add, map_smul, rTensor_counit_comul, lTensor_counit_comul,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hε, Bialgebra.counit_one, zero_tmul,
    tmul_zero, sub_zero, sub_self, smul_zero, add_zero] at hr hl
  have hr' := congrArg (TensorProduct.lid K H) hr
  have hl' := congrArg (TensorProduct.rid K H) hl
  simp only [map_add, map_smul, map_zero, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
    one_smul] at hr' hl'
  have h1 := coeffs_eq_zero hx hε hr'.symm
  have h2 := coeffs_eq_zero hx hε hl'.symm
  refine ⟨c 1 1, ?_⟩
  rw [h1.1, h1.2, h2.2, zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add] at hc
  rw [← hc]
  abel

/-- `λ ≠ 0` when `2 ≠ 0`: a primitive `x` with `x² = ex` has `2 x ⊗ x = 0`. -/
theorem l_ne_zero [Module.Finite K H] (h2 : (2 : K) ≠ 0) (hH : finrank K H = 2) {x : H}
    (hx : x ≠ 0) (hε : counit (R := K) x = 0) {l : K}
    (hl : comul (R := K) x = x ⊗ₜ 1 + 1 ⊗ₜ x + l • (x ⊗ₜ x)) : l ≠ 0 := by
  rintro rfl
  obtain ⟨d, e, hde⟩ := eq_of_basisOne hH hx hε (x * x)
  have hd : d = 0 := by
    have := congrArg (counit (R := K)) hde
    simpa [Bialgebra.counit_mul, hε] using this.symm
  subst hd
  rw [zero_smul, zero_add] at hde
  have hm := Bialgebra.comul_mul (R := K) x x
  rw [hde, map_smul, hl, zero_smul, add_zero] at hm
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hde,
    ← smul_tmul', tmul_smul] at hm
  have h0 : (2 : K) • (x ⊗ₜ[K] x) = 0 := by
    calc (2 : K) • (x ⊗ₜ[K] x)
        = (e • x ⊗ₜ[K] 1 + x ⊗ₜ[K] x + (x ⊗ₜ[K] x + e • 1 ⊗ₜ[K] x)) -
          e • (x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x) := by rw [two_smul, smul_add]; abel
      _ = 0 := by rw [← hm, sub_self]
  exact tmul_self_ne_zero hH hx hε ((smul_eq_zero.1 h0).resolve_left h2)

/-- `1 + λx` is group-like. -/
theorem isGroupLikeElem_one_add [Module.Finite K H] {x : H} (hε : counit (R := K) x = 0) {l : K}
    (hl : comul (R := K) x = x ⊗ₜ 1 + 1 ⊗ₜ x + l • (x ⊗ₜ x)) :
    IsGroupLikeElem K (1 + l • x) where
  counit_eq_one := by simp [hε]
  comul_eq_tmul_self := by
    rw [map_add, map_smul, hl, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    simp only [add_tmul, tmul_add, ← smul_tmul', tmul_smul, smul_add, smul_smul]
    abel

/-- A two-dimensional Hopf algebra over a field with `2 ≠ 0` has a group-like `g ≠ 1`. -/
theorem exists_groupLike_ne_one [Module.Finite K H] (h2 : (2 : K) ≠ 0)
    (hH : finrank K H = 2) : ∃ g : GroupLike K H, g ≠ 1 := by
  obtain ⟨x, hx, hε⟩ := exists_ne_zero_counit_eq_zero hH
  obtain ⟨l, hl⟩ := exists_comul_eq hH hx hε
  refine ⟨⟨1 + l • x, isGroupLikeElem_one_add hε hl⟩, fun h => ?_⟩
  have h' : (1 : H) + l • x = 1 := congrArg GroupLike.val h
  rw [add_eq_left] at h'
  exact (smul_eq_zero.1 h').elim (l_ne_zero h2 hH hx hε hl) hx

/-- Group-likes are linearly independent, so a group-like `g ≠ 1` in dimension `2` has `g² = 1`. -/
theorem sq_eq_one [Module.Finite K H] (hH : finrank K H = 2) (g : GroupLike K H) (hg : g ≠ 1) :
    g ^ 2 = 1 := by
  by_contra h
  have h3 : g ^ 2 ≠ g := fun h' => hg (by
    rw [pow_two] at h'
    simpa using congrArg (g⁻¹ * ·) h')
  have hinj : Function.Injective ![1, g, g ^ 2] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have := (linearIndep_groupLikeVal.comp _ hinj).fintype_card_le_finrank
  rw [hH, Fintype.card_fin] at this
  omega

/-- The homomorphism `ℤ/2 → G`, `1 ↦ g`, for `g² = 1`. -/
def twoHom {G : Type*} [Monoid G] (g : G) (hg : g ^ 2 = 1) : Multiplicative (ZMod 2) →* G where
  toFun a := g ^ ZMod.val (Multiplicative.toAdd a)
  map_one' := pow_zero g
  map_mul' a b := by
    have key (n : ℕ) : g ^ (n % 2) = g ^ n := by
      conv_rhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, hg, one_pow, mul_one]
    change g ^ ZMod.val (Multiplicative.toAdd a + Multiplicative.toAdd b) = _
    rw [ZMod.val_add, key, pow_add]

/-- `ℤ/2`, written multiplicatively, is finite. -/
instance fintypeMulZModTwo : Fintype (Multiplicative (ZMod 2)) := inferInstanceAs (Fintype (ZMod 2))

/-- A two-dimensional commutative Hopf algebra over a field with `2 ≠ 0` is the group algebra
of `ℤ/2`. -/
noncomputable def bialgEquivOfFinrankTwo [Module.Finite K H] (h2 : (2 : K) ≠ 0)
    (hH : finrank K H = 2) : MonoidAlgebra K (Multiplicative (ZMod 2)) ≃ₐc[K] H :=
  let g := (exists_groupLike_ne_one h2 hH).choose
  let hg := (exists_groupLike_ne_one h2 hH).choose_spec
  let f := twoHom g (sq_eq_one hH g hg)
  let φ := (MonoidAlgebra.liftGroupLikeBialgHom (R := K) (A := H)).comp
    (MonoidAlgebra.mapDomainBialgHom K f)
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro a ha
    change g ^ ZMod.val (Multiplicative.toAdd a) = 1 at ha
    have hlt := ZMod.val_lt (Multiplicative.toAdd a)
    interval_cases h : ZMod.val (Multiplicative.toAdd a)
    · exact (ZMod.val_eq_zero _).1 h
    · exact absurd (by simpa using ha) hg
  have hli : LinearIndependent K (fun a => (f a : H)) := linearIndep_groupLikeVal.comp f hfinj
  let B2 := basisOfLinearIndependentOfCardEqFinrank hli (by rw [hH]; rfl)
  let e := (MonoidAlgebra.basis (Multiplicative (ZMod 2)) K).equiv B2 (Equiv.refl _)
  have hφ : (φ : MonoidAlgebra K (Multiplicative (ZMod 2)) →ₗ[K] H) = e.toLinearMap :=
    (MonoidAlgebra.basis (Multiplicative (ZMod 2)) K).ext fun a => by
      rw [LinearEquiv.coe_coe]
      simp only [e, B2]
      rw [Basis.equiv_apply, coe_basisOfLinearIndependentOfCardEqFinrank,
        MonoidAlgebra.basis_apply]
      simp [φ]
  BialgEquiv.ofBijective φ (by
    change Function.Bijective (φ : MonoidAlgebra K (Multiplicative (ZMod 2)) →ₗ[K] H)
    rw [hφ]
    exact e.bijective)

/-- The group algebra `ℚ[ℤ/2] = ℚ[T]/(T² - 1)`. -/
abbrev QZ2 : Type := MonoidAlgebra ℚ (Multiplicative (ZMod 2))

/-- `ℚ[ℤ/2]` is cocommutative. -/
instance isCocommQZ2 : IsCocomm ℚ QZ2 where
  comm_comp_comul := by
    refine MonoidAlgebra.lhom_ext' fun x => LinearMap.ext fun a => ?_
    simp

/-- `(ℤ/2)_ℚ = μ₂ = Spec ℚ[ℤ/2]` over `Spec ℚ`. -/
noncomputable def muTwoQ : CommGrp (Over (Spec (.of ℚ))) :=
  ⟨(Spec (.of QZ2)).asOver (Spec (.of ℚ))⟩

/-- `μ₂` over `Spec ℚ` is finite flat of order `2`. -/
theorem isFiniteFlatOfOrder_muTwoQ : IsFiniteFlatOfOrder muTwoQ.X 2 := by
  have : Module.Free ℚ QZ2 := .of_equiv (MonoidAlgebra.coeffLinearEquiv _).symm
  have : Module.FinitePresentation ℚ QZ2 := Module.finitePresentation_of_projective _ _
  have hF : IsFinite (Spec (.of QZ2) ↘ Spec (.of ℚ)) := by
    rw [specOverSpec_over, IsFinite.SpecMap_iff]; exact RingHom.finite_algebraMap.2 inferInstance
  have hFl : Flat (Spec (.of QZ2) ↘ Spec (.of ℚ)) := by
    rw [specOverSpec_over, Flat.SpecMap_iff]; exact RingHom.flat_algebraMap_iff.2 inferInstance
  have hP : LocallyOfFinitePresentation (Spec (.of QZ2) ↘ Spec (.of ℚ)) := by
    rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.2 inferInstance
  refine ⟨inferInstance, hF, hFl, hP, two_pos, fun s => ?_⟩
  change Scheme.Hom.finrank (Spec (.of QZ2) ↘ Spec (.of ℚ)) s = 2
  rw [specOverSpec_over]
  refine (Scheme.Hom.finrank_SpecMap_algebraMap ℚ QZ2 s).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  change finrank ℚ QZ2 = 2
  rw [(MonoidAlgebra.coeffLinearEquiv ℚ).finrank_eq, Module.finrank_finsupp_self]
  rfl

/-- The generator `σ` of `ℤ/2` in `ℚ[ℤ/2]`. -/
noncomputable abbrev sig : QZ2 := MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1

theorem sig_mul_sig : sig * sig = 1 := by
  rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.one_def]
  rfl

theorem root_sq (a : ℚ) : AdjoinRoot.root (X ^ 2 - C a * X) ^ 2 -
    algebraMap ℚ (AdjoinRoot (X ^ 2 - C a * X)) a * AdjoinRoot.root (X ^ 2 - C a * X) = 0 := by
  have := AdjoinRoot.eval₂_root (X ^ 2 - C a * X)
  simpa [AdjoinRoot.algebraMap_eq] using this

/-- `X ↦ (a/2)(1 + σ)`: `ℚ[X]/(X² - aX) → ℚ[ℤ/2]`. -/
noncomputable def coordFwd (a : ℚ) : AdjoinRoot (X ^ 2 - C a * X) →ₐ[ℚ] QZ2 :=
  AdjoinRoot.liftAlgHom (X ^ 2 - C a * X) (Algebra.ofId ℚ QZ2)
    (algebraMap ℚ QZ2 (a / 2) * (1 + sig)) (by
    simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]
    rw [AlgHom.coe_toRingHom, Algebra.ofId_apply]
    have h : algebraMap ℚ QZ2 a = 2 * algebraMap ℚ QZ2 (a / 2) := by
      rw [← map_ofNat (algebraMap ℚ QZ2) 2, ← map_mul]; congr 1; ring
    rw [h]
    linear_combination (algebraMap ℚ QZ2 (a / 2)) ^ 2 * sig_mul_sig)

/-- `σ ↦ (2/a)X - 1`: `ℚ[ℤ/2] → ℚ[X]/(X² - aX)`, `a ≠ 0`. -/
noncomputable def coordBwd (a : ℚ) (ha : a ≠ 0) : QZ2 →ₐ[ℚ] AdjoinRoot (X ^ 2 - C a * X) :=
  MonoidAlgebra.lift ℚ (AdjoinRoot (X ^ 2 - C a * X)) (Multiplicative (ZMod 2))
    (twoHom (algebraMap ℚ _ (2 / a) * AdjoinRoot.root _ - 1) (by
      have hd : algebraMap ℚ (AdjoinRoot (X ^ 2 - C a * X)) (2 / a) *
          algebraMap ℚ (AdjoinRoot (X ^ 2 - C a * X)) a - 2 = 0 := by
        rw [← map_mul, div_mul_cancel₀ _ ha, map_ofNat, sub_self]
      linear_combination (algebraMap ℚ _ (2 / a)) ^ 2 * root_sq a +
        algebraMap ℚ _ (2 / a) * AdjoinRoot.root (X ^ 2 - C a * X) * hd))

theorem coordFwd_root (a : ℚ) :
    coordFwd a (AdjoinRoot.root _) = algebraMap ℚ QZ2 (a / 2) * (1 + sig) := by
  simp [coordFwd]

theorem algebraMap_half_mul {A : Type*} [Ring A] [Algebra ℚ A] {a : ℚ} (ha : a ≠ 0) :
    algebraMap ℚ A (2 / a) * algebraMap ℚ A (a / 2) = 1 := by
  rw [← map_mul, div_mul_div_comm, mul_comm 2 a, div_self (mul_ne_zero ha two_ne_zero), map_one]

theorem coordBwd_sig (a : ℚ) (ha : a ≠ 0) :
    coordBwd a ha sig = algebraMap ℚ _ (2 / a) * AdjoinRoot.root _ - 1 := by
  simp [coordBwd, twoHom, AdjoinRoot.algebraMap_eq]
  rw [show ZMod.val (1 : ZMod 2) = 1 from rfl, pow_one]

/-- `ℚ[X]/(X² - aX) ≅ ℚ[ℤ/2]` for `a ≠ 0`. -/
noncomputable def coordEquiv (a : ℚ) (ha : a ≠ 0) : AdjoinRoot (X ^ 2 - C a * X) ≃ₐ[ℚ] QZ2 :=
  AlgEquiv.ofAlgHom (coordFwd a) (coordBwd a ha)
    (by
      refine MonoidAlgebra.algHom_ext (M := Multiplicative (ZMod 2)) (fun m => ?_)
        (Subsingleton.elim _ _)
      have hm : ∀ m : Multiplicative (ZMod 2), m = 1 ∨ m = Multiplicative.ofAdd 1 := by decide
      rcases hm m with rfl | rfl
      · rw [← MonoidAlgebra.one_def, map_one, map_one]
      · change coordFwd a (coordBwd a ha sig) = sig
        rw [coordBwd_sig, map_sub, map_mul, AlgHom.commutes, map_one, coordFwd_root]
        linear_combination (1 + sig) * algebraMap_half_mul (A := QZ2) ha)
    (by
      refine AdjoinRoot.algHom_ext ?_
      rw [AlgHom.comp_apply, coordFwd_root, map_mul, map_add, map_one, AlgHom.commutes,
        coordBwd_sig, AlgHom.id_apply]
      linear_combination AdjoinRoot.root (X ^ 2 - C a * X) *
        algebraMap_half_mul (A := AdjoinRoot (X ^ 2 - C a * X)) ha)

/-- The underlying `ℚ`-scheme of `μ₂` is `Spec ℚ[X]/(X² - aX)` for `a ≠ 0`. -/
theorem coordinateRing_muTwoQ (a : ℚ) (ha : a ≠ 0) :
    Nonempty (muTwoQ.X ≅ Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ (AdjoinRoot (X ^ 2 - C a * X : ℚ[X])))))) :=
  ⟨Over.isoMk (Scheme.Spec.mapIso (coordEquiv a ha).toRingEquiv.toCommRingCatIso.op) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => (coordEquiv a ha).commutes x)⟩

/-- `μ₂` over `Spec ℚ` as a group object, i.e. `hopfSpec ℚ[ℤ/2]`. -/
noncomputable def muTwoQGrpIso : (CommGrp.forget₂Grp (Over (Spec (CommRingCat.of ℚ)))).obj muTwoQ ≅
    (hopfSpec (.of ℚ)).obj (Opposite.op (CommHopfAlgCat.of (CommRingCat.of ℚ) QZ2)) :=
  Iso.refl _

/-- Every finite flat commutative group scheme of order `2` over `Spec ℚ` is isomorphic to `μ₂`
(`muTwoQ`). -/
theorem exists_iso_muTwoQ (N : CommGrp (Over (Spec (.of ℚ)))) (hN : IsFiniteFlatOfOrder N.X 2) :
    Nonempty (N ≅ muTwoQ) := by
  have : IsFinite N.X.hom := hN.isFinite
  have : Flat N.X.hom := hN.flat
  have : IsAffine N.X.left := isAffine_of_isAffineHom N.X.hom
  obtain ⟨H, ⟨e⟩⟩ :
      (hopfSpec (.of ℚ)).essImage ((CommGrp.forget₂Grp (Over (Spec (CommRingCat.of ℚ)))).obj N) :=
    essImage_hopfSpec.2 this
  let fi := (Over.forget _).mapIso ((Grp.forget _).mapIso e)
  let f : Spec (CommRingCat.of H.unop) ⟶ N.X.left := fi.hom
  have : IsIso f := fi.isIso_hom
  have hw : f ≫ N.X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℚ H.unop)) :=
    Over.w ((Grp.forget _).map e.hom)
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℚ H.unop))) := by
    rw [← hw]; infer_instance
  have hflat : Flat (Spec.map (CommRingCat.ofHom (algebraMap ℚ H.unop))) := by
    rw [← hw]; infer_instance
  have : Module.Finite ℚ H.unop := RingHom.finite_algebraMap.1 ((IsFinite.SpecMap_iff _).1 hfin)
  have : Module.Flat ℚ H.unop := RingHom.flat_algebraMap_iff.1 (Flat.SpecMap_iff.1 hflat)
  have hrank : finrank ℚ H.unop = 2 := by
    let s : Spec (.of ℚ) := Nonempty.some inferInstance
    have h2 : Scheme.Hom.finrank (Spec.map (CommRingCat.ofHom (algebraMap ℚ H.unop))) =
        Scheme.Hom.finrank N.X.hom := by
      rw [← hw]; exact Scheme.Hom.finrank_comp_left_of_isIso f N.X.hom
    have h3 := congrFun h2 s
    rw [hN.finrank_eq s] at h3
    have h4 := Scheme.Hom.finrank_SpecMap_algebraMap ℚ H.unop s
    rw [Module.rankAtStalk_eq_finrank_of_free] at h4
    exact h4.symm.trans h3
  let i := CommHopfAlgCat.isoMk (bialgEquivOfFinrankTwo (K := ℚ) two_ne_zero hrank)
  exact ⟨((CommGrp.fullyFaithfulForget₂Grp _).preimageIso
    (muTwoQGrpIso ≪≫ (hopfSpec _).mapIso i.symm.op ≪≫ e)).symm⟩

/-- The Oort–Tate family for `R = ℚ`, `p = 2` (`2` is a unit, so `a ≠ 0` and `b = 2/a`): every
`N_{a,b}` is `μ₂ = (ℤ/2)_ℚ = Spec ℚ[ℤ/2]`, with coordinate ring `ℚ[X]/(X² - aX)` via
`X ↦ (a/2)(1 + σ)`; any two `N_{a,b}`, `N_{a',b'}` differ by the unit `u = a'/a`; and every
finite flat group scheme of order `2` over `ℚ` is `μ₂`, because a two-dimensional commutative
Hopf algebra over a field with `2 ≠ 0` is `ℚ[ℤ/2]` (`bialgEquivOfFinrankTwo`).
Catalogue: nt-con-oort-tate-classification-of-group-schemes-of-order-p. -/
noncomputable def oortTateFamilyRatTwo : OortTateFamily ℚ 2 where
  group _ _ _ := muTwoQ
  isFiniteFlatOfOrder _ _ _ := isFiniteFlatOfOrder_muTwoQ
  coordinateRing a b hab := coordinateRing_muTwoQ a (by rintro rfl; norm_num at hab)
  iso_iff a b a' b' hab hab' := by
    have ha : a ≠ 0 := by rintro rfl; norm_num at hab
    have ha' : a' ≠ 0 := by rintro rfl; norm_num at hab'
    refine ⟨fun _ => ⟨Units.mk0 (a' / a) (div_ne_zero ha' ha), ?_, ?_⟩, fun _ => ⟨Iso.refl _⟩⟩
    · simp [div_mul_cancel₀ _ ha]
    · simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_div, Nat.add_one_sub_one, pow_one]
      push_cast at hab hab'
      field_simp
      linear_combination hab' - hab
  exists_iso N hN := ⟨1, 2, by norm_num, exists_iso_muTwoQ N hN⟩

end OortTate

end NT.Witnesses.NumberTheory.ArithmeticDuality.EulerCharacteristic
