import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.NilpotentVector
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.NilpotentConjugate

/-!
# Families of nilpotent tangent vectors

A tangent vector of a reductive group with values in a domain is nilpotent if its values at a dense
set of points are.  Over an open set it is then orthogonal to a conjugate of the Lie algebra of a
parabolic subgroup.

## Main results

* `HopfAlgebra.WeightRep.isNilpotent_tangentMat_of_dense`
* `HopfAlgebra.WeightRep.exists_away_forall_trace_eq_zero`
-/

noncomputable section

universe u

open Matrix

/-- A map of an algebra of finite type to the fractions of a domain has values in a localisation. -/
theorem Algebra.FiniteType.exists_away_comp_eq {k A B : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [CommRing B] [IsDomain B] [Algebra k B] (g : A →ₐ[k] FractionRing B) :
    ∃ b : B, b ≠ 0 ∧ ∃ (j : Localization.Away b →ₐ[B] FractionRing B)
      (g' : A →ₐ[k] Localization.Away b), Function.Injective j ∧
        ∀ a, j (g' a) = g a := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k A›.out
  obtain ⟨⟨b, hb⟩, h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors B) s g
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hM := powers_le_nonZeroDivisors_of_noZeroDivisors hb0
  let j : Localization.Away b →ₐ[B] FractionRing B :=
    IsLocalization.liftAlgHom (M := Submonoid.powers b) (f := Algebra.ofId B (FractionRing B))
      fun y ↦ IsLocalization.map_units (FractionRing B) (⟨y, hM y.2⟩ : nonZeroDivisors B)
  have hj : Function.Injective j := (IsLocalization.lift_injective_iff _).2 fun x y ↦ by
    rw [(IsLocalization.injective (Localization.Away b) hM).eq_iff]
    exact (IsFractionRing.injective B (FractionRing B)).eq_iff.symm
  have hle : (⊤ : Subalgebra k A) ≤ (j.restrictScalars k).range.comap g := by
    rw [← hs]
    refine Algebra.adjoin_le fun x hx ↦ ?_
    obtain ⟨c, hc⟩ := h x hx
    refine ⟨IsLocalization.mk' _ c (⟨b, Submonoid.mem_powers b⟩ : Submonoid.powers b), ?_⟩
    refine (IsLocalization.lift_mk'_spec _ _ _ _).2 ?_
    exact hc.trans (Algebra.smul_def _ _)
  refine ⟨b, hb0, j, (AlgEquiv.ofInjective (j.restrictScalars k) hj).symm.toAlgHom.comp
    (g.codRestrict _ fun a ↦ hle (Algebra.mem_top (x := a))), hj, fun a ↦ ?_⟩
  exact congrArg Subtype.val ((AlgEquiv.ofInjective (j.restrictScalars k) hj).apply_symm_apply _)

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Combinations of root vectors are natural. -/
theorem CellDatum.tangentBaseChange_sum_rootTangent {ι X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] (D : CellDatum k H ι X Y) [Fintype ι] {R S : Type*} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (a : ι → R) :
    tangentBaseChange φ (∑ i, a i • (D.isRootHom i).rootTangent R) =
      ∑ i, φ (a i) • (D.isRootHom i).rootTangent S := by
  let T : tangentSpace k H R →+ tangentSpace k H S :=
    .mk' (tangentBaseChange φ) (tangentBaseChange_add φ)
  refine (map_sum T _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact (tangentBaseChange_smul _ _ _).trans
    (congrArg _ ((D.isRootHom i).tangentBaseChange_rootTangent _))

namespace WeightRep

section

variable {X : Type*} [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ}
  (V : WeightRep T n)

/-- A tangent vector with values in a domain is nilpotent if its values at a dense set are. -/
theorem isNilpotent_tangentMat_of_dense {B F : Type*} [CommRing B] [Algebra k B] [Field F]
    [Algebra k F] {v : tangentSpace k H B}
    (h : ∀ b : B, b ≠ 0 → ∃ y : B →ₐ[k] F, y b ≠ 0 ∧
      IsNilpotent (V.tangentMat (tangentBaseChange y v))) : IsNilpotent (V.tangentMat v) := by
  refine ⟨n, Matrix.ext fun i j ↦ ?_⟩
  by_contra hij
  obtain ⟨y, hy, r, hr⟩ := h _ hij
  have h1 := Matrix.aeval_self_charpoly (V.tangentMat (tangentBaseChange y v))
  rw [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨r, hr⟩).eq_zero, map_pow,
    Polynomial.aeval_X, Fintype.card_fin, V.tangentMat_baseChange] at h1
  refine hy ?_
  exact (congrFun (congrFun ((map_pow y.toRingHom.mapMatrix (V.tangentMat v) n).trans h1) i) j)

end

variable [CharZero k] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y}
  {n : ℕ} [Finite ι] [Module.Finite ℤ X] [D.P.IsReduced] (V : WeightRep D.torus n) (b : D.P.Base)
  {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r)
include hr

omit [Finite ι] [Module.Finite ℤ X] [D.P.IsReduced] in
/-- A conjugate of a combination of positive root vectors is orthogonal to a conjugate of the
triangular matrices. -/
theorem trace_tangentMat_mul_eq_zero [Fintype ι] {R : Type u} [CommRing R] [Algebra k R]
    {v w : tangentSpace k H R} {g : Points k H R} {a : ι → R} (ha : ∀ i, ¬ b.IsPos i → a i = 0)
    (h : tangentAdjoint g v = ∑ i, a i • (D.isRootHom i).rootTangent R)
    (hw : ∀ i j, V.exps r i < V.exps r j → V.tangentMat w i j = 0) :
    (V.tangentMat v * V.tangentMat (tangentAdjoint g⁻¹ w)).trace = 0 := by
  have h1 : (V.tangentMat v * V.tangentMat (tangentAdjoint g⁻¹ w)).trace =
      (V.tangentMat (tangentAdjoint g v) * V.tangentMat w).trace := by
    rw [V.tangentMat_tangentAdjoint, V.tangentMat_tangentAdjoint, inv_inv, ← mul_assoc, ← mul_assoc,
      trace_mul_comm, ← mul_assoc, ← mul_assoc]
  rw [h1, h, Matrix.trace]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [diag_apply, mul_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_contra h0
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun i ↦ a i * V.tangentMat ((D.isRootHom i).rootTangent R) l m) (by
      refine fun h2 ↦ left_ne_zero_of_mul h0 ?_
      simpa [Matrix.sum_apply] using h2)
  have hp : b.IsPos i := by
    by_contra hp
    exact left_ne_zero_of_mul hi (ha i hp)
  have h3 : V.exps r l - V.exps r m = D.P.root' i r := by
    rw [WeightRep.exps, WeightRep.exps, ← LinearMap.sub_apply, ← map_sub,
      V.sub_eq_root_of_tangentMat_ne_zero (right_ne_zero_of_mul hi)]
  exact right_ne_zero_of_mul h0 (hw m l (by have := hr i hp; omega))

/-- **A nilpotent vector is orthogonal to a parabolic subalgebra**, up to a conjugation over an open
set. -/
theorem exists_away_forall_trace_eq_zero [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {B : Type u} [CommRing B] [IsDomain B] [Algebra k B]
    {v : tangentSpace k H B} (hv : IsNilpotent (V.tangentMat v)) :
    ∃ a : B, a ≠ 0 ∧ ∃ g : Points k H (Localization.Away a), ∀ {R : Type u} [CommRing R]
      [Algebra k R] (e : Localization.Away a →ₐ[k] R) (w : tangentSpace k H R),
      (∀ i j, V.exps r i < V.exps r j → V.tangentMat w i j = 0) →
        (V.tangentMat (tangentBaseChange (e.comp (IsScalarTower.toAlgHom k B _)) v) *
          V.tangentMat (tangentAdjoint (pointsMap k H e g) w)).trace = 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨g, a, ha, h⟩ := exists_tangentAdjoint_eq_sum V b (K := FractionRing B)
    (v := tangentBaseChange (IsScalarTower.toAlgHom k B _) v)
    (hv.map (IsScalarTower.toAlgHom k B (FractionRing B)).toRingHom.mapMatrix)
  have : Algebra.FiniteType k (MvPolynomial ι H) := .trans ‹Algebra.FiniteType k H› inferInstance
  obtain ⟨c, hc, j, f, hj, hf⟩ := Algebra.FiniteType.exists_away_comp_eq
    (MvPolynomial.aevalTower g.toAlgHom a)
  let f₀ := Points.ofAlgHom k H (f.comp (IsScalarTower.toAlgHom k H _))
  have hg : pointsMap k H (j.restrictScalars k) f₀ = g := Points.toAlgHom_injective
    (AlgHom.ext fun x ↦ (hf _).trans (MvPolynomial.aevalTower_C _ _ _))
  have h1 : tangentAdjoint f₀ (tangentBaseChange (IsScalarTower.toAlgHom k B _) v) =
      ∑ i, f (MvPolynomial.X i) • (D.isRootHom i).rootTangent (Localization.Away c) := by
    have hinj : Function.Injective (tangentBaseChange (k := k) (H := H) (j.restrictScalars k)) :=
      fun x y h ↦ Subtype.ext (LinearMap.ext fun z ↦ hj (LinearMap.congr_fun
        (congrArg Subtype.val h) z))
    refine hinj ?_
    rw [tangentMap_tangentAdjoint, hg, D.tangentBaseChange_sum_rootTangent]
    refine (congrArg (tangentAdjoint g) ?_).trans (h.trans (Finset.sum_congr rfl fun i _ ↦
      congrArg (· • _) ((MvPolynomial.aevalTower_X _ _ _).symm.trans (hf _).symm)))
    rw [tangentBaseChange_comp]
    exact congrArg (tangentBaseChange · v) (AlgHom.ext j.commutes)
  refine ⟨c, hc, f₀⁻¹, fun e w hw ↦ ?_⟩
  rw [map_inv]
  refine V.trace_tangentMat_mul_eq_zero b hr (a := fun i ↦ e (f (MvPolynomial.X i))) (fun i hi ↦ ?_)
    ?_ hw
  · have : f (MvPolynomial.X i) = 0 :=
      hj (by rw [hf, MvPolynomial.aevalTower_X, ha i hi, map_zero])
    simp only [this, map_zero]
  · have h2 := congrArg (tangentBaseChange e) h1
    rwa [tangentMap_tangentAdjoint, tangentBaseChange_comp, D.tangentBaseChange_sum_rootTangent]
      at h2

end WeightRep

end HopfAlgebra

end
