import Canon.Lemmas.NumberTheory.ArtinFactor
import Canon.Lemmas.NumberTheory.GaussianFrobenius
import Canon.NumberTheory.Zeta.HasseWeil
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Valuation.LocalSubring

open CategoryTheory Polynomial IsDedekindDomain AlgebraicGeometry IntermediateField

universe u

namespace HasseWeilSanity

/-- The field `𝔽₈`. -/
abbrev F8 : Type := GaloisField 2 3

/-- The arithmetic Frobenius `x ↦ x²` of `𝔽₈/𝔽₂`. -/
noncomputable abbrev frob : F8 ≃ₐ[ZMod 2] F8 := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F8

/-- A group of order `2`, acting trivially on `𝔽₂` below. -/
def C2 : Type := Multiplicative (ZMod 2)

instance : Group C2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

instance : Fintype C2 := inferInstanceAs (Fintype (Multiplicative (ZMod 2)))

/-- `C2` acts trivially on `𝔽₂`. -/
instance : MulSemiringAction C2 (ZMod 2) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

instance : SMulCommClass C2 (ZMod 2) (ZMod 2) := ⟨fun _ _ _ => rfl⟩

theorem natCard_quotient_under_bot : Nat.card (ZMod 2 ⧸ (⊥ : Ideal F8).under (ZMod 2)) = 2 := by
  show Nat.card (ZMod 2 ⧸ Ideal.comap (algebraMap (ZMod 2) F8) ⊥) = 2
  rw [Ideal.comap_bot_of_injective _ (algebraMap (ZMod 2) F8).injective,
    Nat.card_congr (RingEquiv.quotientBot (ZMod 2)).toEquiv, Nat.card_zmod]

theorem isArithFrobAt_bot_iff (σ : F8 ≃ₐ[ZMod 2] F8) :
    IsArithFrobAt (ZMod 2) σ (⊥ : Ideal F8) ↔ σ = frob := by
  show (∀ x : F8, σ • x - x ^ Nat.card (ZMod 2 ⧸ (⊥ : Ideal F8).under (ZMod 2)) ∈ (⊥ : Ideal F8))
    ↔ σ = frob
  rw [natCard_quotient_under_bot, AlgEquiv.ext_iff]
  simp only [Ideal.mem_bot, sub_eq_zero, AlgEquiv.smul_def, frob,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

theorem unitGroup_top {L : Type*} [Field L] : (⊤ : ValuationSubring L).unitGroup = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [ValuationSubring.mem_unitGroup_iff]
  exact ((⊤ : ValuationSubring L).valuation_eq_one_iff ⟨(x : L), ValuationSubring.mem_top _⟩).1
    (isUnit_iff_ne_zero.2 fun h => x.ne_zero (congrArg Subtype.val h))

/-- The non-units of the trivial place are `0`. -/
theorem mem_nonunits_top {L : Type*} [Field L] {x : L} :
    x ∈ (⊤ : ValuationSubring L).nonunits ↔ x = 0 := by
  rw [ValuationSubring.mem_nonunits_iff_or]
  simp only [ValuationSubring.mem_top, not_true_eq_false, or_false]

/-- The trivial place restricts to the trivial place. -/
theorem valuationSubring_comap_top {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    (⊤ : ValuationSubring L).comap f = ⊤ := by
  ext x; simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top]

/-- On a place containing all of `K` the residue map is a bijection onto the residue field. -/
theorem separable_map_residue_iff {K : Type*} [Field K] (O : ValuationSubring K)
    (hO : ∀ k, k ∈ O) (f : Polynomial O) :
    (f.map (IsLocalRing.residue O)).Separable ↔ (f.map O.subtype).Separable := by
  have hs : Function.Bijective O.subtype := ⟨Subtype.val_injective, fun k => ⟨⟨k, hO k⟩, rfl⟩⟩
  let e : O ≃+* K := RingEquiv.ofBijective O.subtype hs
  let g : IsLocalRing.ResidueField O →+* K :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal O) O.subtype fun x hx => by
      by_contra h
      refine (IsLocalRing.mem_maximalIdeal x).1 hx (isUnit_iff_exists_inv.2
        ⟨⟨(x : K)⁻¹, hO _⟩, Subtype.ext (mul_inv_cancel₀ h)⟩)
  have hg : g.comp (IsLocalRing.residue O) = O.subtype := by
    ext x; rfl
  have hr : ((IsLocalRing.residue O).comp (e.symm : K →+* O)).comp O.subtype =
      IsLocalRing.residue O := by
    ext x
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    congr 1; exact e.symm_apply_apply x
  constructor
  · intro h
    have := h.map (f := g)
    rwa [Polynomial.map_map, hg] at this
  · intro h
    have := h.map (f := (IsLocalRing.residue O).comp (e.symm : K →+* O))
    rwa [Polynomial.map_map, hr] at this

/-- In an algebraic extension, a place containing `K` is the trivial place. -/
theorem eq_top_of_comap_eq_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (O' : ValuationSubring L)
    (h : O'.comap (algebraMap K L) = ⊤) : O' = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have hK : ∀ k : K, algebraMap K L k ∈ O' := fun k =>
    ValuationSubring.mem_comap.1 (h ▸ ValuationSubring.mem_top k)
  let φ : K →+* O' := (algebraMap K L).codRestrict O'.toSubring hK
  have hint : IsIntegral O' y := by
    have hy := Algebra.IsIntegral.isIntegral (R := K) y
    refine ⟨(minpoly K y).map φ, (minpoly.monic hy).map φ, ?_⟩
    rw [eval₂_map]
    exact minpoly.aeval K y
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact z.2

/-- `det(1 - cT) = (1 - cT)^{dim V}` for a scalar `c`. -/
theorem reverse_charpoly_smul_one {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (c : E) :
    (c • (1 : Module.End E V)).charpoly.reverse = (1 - C c * X) ^ Module.finrank E V := by
  classical
  let I := Module.Free.ChooseBasisIndex E V
  have h : (c • (1 : Matrix I I E)).map C = C c • 1 := by
    ext1 i j
    by_cases hij : i = j <;> simp [hij]
  rw [LinearMap.charpoly_def, Matrix.reverse_charpoly, map_smul, LinearMap.toMatrix_one,
    Matrix.charpolyRev, h, smul_smul, ← one_smul E[X] (1 : Matrix _ _ E[X]), smul_smul, mul_one,
    ← sub_smul, Matrix.det_smul, Matrix.det_one, mul_one, Module.finrank_eq_card_chooseBasisIndex,
    mul_comm]

/-- `ρ.charpolyRev σ = (1 - T)^{dim V}` when `ρ(σ)` is the identity. -/
theorem charpolyRev_of_eq_one {G E V : Type*} [Group G] [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (ρ : Representation E G V) {σ : G} (h : ρ σ = 1) :
    ρ.charpolyRev σ = (1 - X) ^ Module.finrank E V := by
  rw [Representation.charpolyRev_eq_reverse_charpoly, h, ← one_smul E (1 : Module.End E V),
    reverse_charpoly_smul_one, map_one, one_mul]

/-- `C2` has two elements. -/
theorem natCard_C2 : Nat.card C2 = 2 := by
  show Nat.card (Multiplicative (ZMod 2)) = 2
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- A height-one prime of `ℤ` is `(p)`, `p` the prime Mathlib attaches to it. -/
theorem asIdeal_int (v : HeightOneSpectrum ℤ) :
    v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ)} := by
  change v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : ℤ)}
  rw [Rat.HeightOneSpectrum.span_natGenerator]
  ext y
  rw [Ideal.mem_map_of_equiv]
  simp only [eq_intCast, Int.cast_id, exists_eq_right]

/-- `N(p) = #(ℤ/(p)) = p`. -/
theorem natCard_quotient_int (v : HeightOneSpectrum ℤ) :
    Nat.card (ℤ ⧸ v.asIdeal) = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  rw [asIdeal_int, Nat.card_congr (Int.quotientSpanNatEquivZMod _).toEquiv, Nat.card_zmod]

/-- Membership in a height-one prime `(p)` of `ℤ` is divisibility by `p`. -/
theorem mem_asIdeal_int (v : HeightOneSpectrum ℤ) (y : ℤ) :
    y ∈ v.asIdeal ↔ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ y := by
  rw [← Ideal.mem_span_singleton, ← asIdeal_int]

/-- `ℤ` has only the trivial automorphism. -/
instance : Unique (ℤ ≃ₐ[ℤ] ℤ) where
  default := 1
  uniq σ := AlgEquiv.ext fun x => by simp only [eq_intCast, Int.cast_id]

/-- Agreement: Mathlib's `residueDegree` of `f : X ⟶ Spec k` at `x` is the source's
`deg x = [κ(x) : k]`, for the `k`-structure `k = Γ(Spec k) → κ(f x) → κ(x)`.
Catalogue: nt-def-degree-of-a-closed-point-and-its-local-contribution-to-the-p. -/
theorem residueDegree_eq_finrank {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (x : X) :
    letI : Algebra k (X.residueField x) := ((Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec (.of k)).presheaf.germ ⊤ (f x) trivial ≫ (Spec (.of k)).residue (f x) ≫
      f.residueFieldMap x).hom.toAlgebra
    f.residueDegree x = Module.finrank k (X.residueField x) := by
  let A1 : Algebra k ((Spec (.of k)).residueField (f x)) := ((Scheme.ΓSpecIso (.of k)).inv ≫
    (Spec (.of k)).presheaf.germ ⊤ (f x) trivial ≫ (Spec (.of k)).residue (f x)).hom.toAlgebra
  let A2 : Algebra ((Spec (.of k)).residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  let A3 : Algebra k (X.residueField x) := ((Scheme.ΓSpecIso (.of k)).inv ≫
    (Spec (.of k)).presheaf.germ ⊤ (f x) trivial ≫ (Spec (.of k)).residue (f x) ≫
    f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k ((Spec (.of k)).residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : (f x).asIdeal.IsPrime := PrimeSpectrum.isPrime (f x)
  have : (f x).asIdeal.IsMaximal := by
    rw [Ideal.eq_bot_of_prime (I := (f x).asIdeal)]; exact Ideal.bot_isMaximal
  have hg := congrArg CommRingCat.Hom.hom (Scheme.Spec.algebraMap_residueFieldIso_inv (.of k) (f x))
  have hsurj : Function.Surjective (algebraMap k ((Spec (.of k)).residueField (f x))) := by
    change Function.Surjective ((Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec (.of k)).presheaf.germ ⊤ (f x) trivial ≫ (Spec (.of k)).residue (f x)).hom
    rw [← hg]
    exact (Scheme.Spec.residueFieldIso (.of k) (f x)).commRingCatIsoToRingEquiv.symm.surjective.comp
      (f x).asIdeal.algebraMap_residueField_surjective
  have h1 : Module.finrank k ((Spec (.of k)).residueField (f x)) = 1 :=
    (AlgEquiv.ofBijective (Algebra.ofId k _) ⟨(algebraMap k _).injective, hsurj⟩).toLinearEquiv
      |>.finrank_eq.symm.trans (Module.finrank_self k)
  have := Module.finrank_mul_finrank k ((Spec (.of k)).residueField (f x)) (X.residueField x)
  rw [h1, one_mul] at this
  exact this

/-- Test (the source's count): over a finite `L/k`, a point `x` with `deg x ∣ [L : k]` contributes
`N_m(x) = deg x` points.
Catalogue: nt-def-degree-of-a-closed-point-and-its-local-contribution-to-the-p. -/
theorem localPointCount_of_dvd {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (x : X) (L : Type*) [Field L] [Algebra k L] [Finite L]
    (h : f.residueDegree x ∣ Module.finrank k L) : f.localPointCount x L = f.residueDegree x := by
  let : Algebra k (X.residueField x) := ((Scheme.ΓSpecIso (.of k)).inv ≫
    (Spec (.of k)).presheaf.germ ⊤ (f x) trivial ≫ (Spec (.of k)).residue (f x) ≫
    f.residueFieldMap x).hom.toAlgebra
  rw [residueDegree_eq_finrank f x] at h ⊢
  exact FiniteField.natCard_algHom_of_finrank_dvd h

/-- Test (the source's count): over a finite `L/k`, a point `x` with `deg x ∤ [L : k]` contributes
no point.
Catalogue: nt-def-degree-of-a-closed-point-and-its-local-contribution-to-the-p. -/
theorem localPointCount_of_not_dvd {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (x : X) (L : Type*) [Field L] [Algebra k L] [Finite L]
    (h : ¬ f.residueDegree x ∣ Module.finrank k L) : f.localPointCount x L = 0 := by
  let : Algebra k (X.residueField x) := ((Scheme.ΓSpecIso (.of k)).inv ≫
    (Spec (.of k)).presheaf.germ ⊤ (f x) trivial ≫ (Spec (.of k)).residue (f x) ≫
    f.residueFieldMap x).hom.toAlgebra
  rw [residueDegree_eq_finrank f x] at h
  exact Nat.card_eq_zero.2
    (Or.inl (not_nonempty_iff.1 (mt FiniteField.nonempty_algHom_iff_finrank_dvd.1 h)))

/-- The arithmetic Frobenius elements of `𝔽₈/𝔽₂` at its prime are exactly `x ↦ x²`.
Catalogue: nt-con-frobenius-element. -/
theorem arithFrobeniusSet_bot :
    (⊥ : Ideal (ZMod 2)).arithFrobeniusSet F8 (F8 ≃ₐ[ZMod 2] F8) = {frob} := by
  ext σ
  simp only [Ideal.arithFrobeniusSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Q, hQ, -, h⟩
    have := hQ
    rw [Ideal.eq_bot_of_prime (I := Q)] at h
    exact (isArithFrobAt_bot_iff σ).1 h
  · rintro rfl
    exact ⟨⊥, Ideal.isPrime_bot,
      ⟨(Ideal.comap_bot_of_injective _ (algebraMap (ZMod 2) F8).injective).symm⟩,
      (isArithFrobAt_bot_iff _).2 rfl⟩

/-- Degenerate: no prime lies over the unit ideal, so there is no Frobenius element at it.
Catalogue: nt-con-frobenius-element. -/
theorem arithFrobeniusSet_top :
    (⊤ : Ideal (ZMod 2)).arithFrobeniusSet F8 (F8 ≃ₐ[ZMod 2] F8) = ∅ := by
  ext σ
  simp only [Ideal.arithFrobeniusSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨Q, hQ, hl, -⟩
  have h1 : (1 : ZMod 2) ∈ Q.under (ZMod 2) := by rw [← hl.over]; exact Submodule.mem_top
  have h2 : algebraMap (ZMod 2) F8 1 ∈ Q := Ideal.mem_comap.1 h1
  rw [map_one] at h2
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h2)

/-- The geometric Frobenius elements of `𝔽₈/𝔽₂` are exactly `F = φ⁻¹`.
Catalogue: nt-con-frobenius-element. -/
theorem geomFrobeniusSet_bot :
    (⊥ : Ideal (ZMod 2)).geomFrobeniusSet F8 (F8 ≃ₐ[ZMod 2] F8) = {frob⁻¹} := by
  ext σ
  simp only [Ideal.geomFrobeniusSet, Set.mem_ofPred_eq, arithFrobeniusSet_bot,
    Set.mem_singleton_iff, inv_eq_iff_eq_inv]

/-- Non-instance: the arithmetic Frobenius `x ↦ x²` of `𝔽₈/𝔽₂` is not a geometric Frobenius (it
has order `3`, so `φ ≠ φ⁻¹`).
Catalogue: nt-con-frobenius-element. -/
theorem frob_not_mem_geomFrobeniusSet :
    frob ∉ (⊥ : Ideal (ZMod 2)).geomFrobeniusSet F8 (F8 ≃ₐ[ZMod 2] F8) := by
  rw [geomFrobeniusSet_bot, Set.mem_singleton_iff]
  intro h
  have h2 : frob ^ 2 = 1 := by rw [sq]; nth_rw 2 [h]; exact mul_inv_cancel frob
  have h3 : orderOf frob = 3 := by
    rw [frob, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
      GaloisField.finrank 2 (show (3 : ℕ) ≠ 0 by norm_num)]
  have h4 := orderOf_dvd_of_pow_eq_one h2
  rw [h3] at h4
  norm_num at h4

/-- In the trivial extension `K/K` every place has ramification index `1`.
Catalogue: nt-con-tame-fundamental-group. -/
theorem ramificationIndex_self {K : Type*} [Field K] (O : ValuationSubring K) :
    O.ramificationIndex K = 1 := by
  have h : (Units.map (algebraMap K K).toMonoidHom).range = ⊤ :=
    MonoidHom.range_eq_top.2 fun u => ⟨u, Units.ext rfl⟩
  rw [ValuationSubring.ramificationIndex, h, sup_top_eq, Subgroup.index_top]

/-- Characterisation: the trivial place `L` of any extension `L/K` is unramified (`e = 1`), although
`K^×` has index `> 1` in `L^×` for `L ≠ K` (`7` for `𝔽₈/𝔽₂`).
Catalogue: nt-con-tame-fundamental-group. -/
theorem ramificationIndex_top {K L : Type*} [Field K] [Field L] [Algebra K L] :
    (⊤ : ValuationSubring L).ramificationIndex K = 1 := by
  rw [ValuationSubring.ramificationIndex, unitGroup_top, top_sup_eq, Subgroup.index_top]

/-- The trivial extension `K/K` is tamely ramified at every place.
Catalogue: nt-con-tame-fundamental-group. -/
theorem isTamelyRamified_self {K : Type*} [Field K] (O : ValuationSubring K) :
    O.IsTamelyRamified K := by
  refine ⟨fun h => CharP.ringChar_ne_one (Nat.dvd_one.1 (by rwa [ramificationIndex_self] at h)),
    fun x hx => ?_⟩
  have hx' : x ∈ O.comap (algebraMap K K) := ValuationSubring.mem_comap.2 hx
  refine ⟨X - C ⟨x, hx'⟩, ?_, ?_⟩
  · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact separable_X_sub_C
  · have h0 : (algebraMap K K).comp (O.comap (algebraMap K K)).subtype ⟨x, hx'⟩ = x := rfl
    rw [eval₂_sub, eval₂_X, eval₂_C, h0, sub_self]
    exact zero_mem _

/-- Non-instance: the trivial place of an extension `L/K` is tamely ramified exactly when `L/K` is
separable, so a purely inseparable extension is not tame at it.
Catalogue: nt-con-tame-fundamental-group. -/
theorem isTamelyRamified_top_iff {K L : Type*} [Field K] [Field L] [Algebra K L] :
    (⊤ : ValuationSubring L).IsTamelyRamified K ↔ Algebra.IsSeparable K L := by
  set O := (⊤ : ValuationSubring L).comap (algebraMap K L)
  have hO : ∀ k, k ∈ O := fun k => ValuationSubring.mem_top _
  have hev : ∀ (f : Polynomial O) (x : L),
      f.eval₂ ((algebraMap K L).comp O.subtype) x = aeval x (f.map O.subtype) := by
    intro f x; rw [aeval_def, eval₂_map]
  refine ⟨fun h => ⟨fun x => ?_⟩, fun h => ⟨?_, fun x _ => ?_⟩⟩
  · obtain ⟨f, hf, hx⟩ := h.2 x (ValuationSubring.mem_top x)
    rw [separable_map_residue_iff O hO] at hf
    rw [hev, mem_nonunits_top] at hx
    exact hf.of_dvd (minpoly.dvd K x hx)
  · rw [ramificationIndex_top]
    exact fun h1 => CharP.ringChar_ne_one (Nat.dvd_one.1 h1)
  · let e : O ≃+* K := RingEquiv.ofBijective O.subtype
      ⟨Subtype.val_injective, fun k => ⟨⟨k, hO k⟩, rfl⟩⟩
    have hm : ((minpoly K x).map (e.symm : K →+* O)).map O.subtype = minpoly K x := by
      rw [Polynomial.map_map]
      convert Polynomial.map_id
      ext k; exact e.apply_symm_apply k
    refine ⟨(minpoly K x).map (e.symm : K →+* O), ?_, ?_⟩
    · exact (separable_map_residue_iff O hO _).2
        (by rw [hm]; exact Algebra.IsSeparable.isSeparable K x)
    · rw [hev, hm, mem_nonunits_top]; exact minpoly.aeval K x

/-- Ramified place: a place of `L` that is trivial on `K` but not on `L` (such as a place of `k(T)`
over `k`) is not unramified, `e ≠ 1`, since `K^×` lies in its units.
Catalogue: nt-con-tame-fundamental-group. -/
theorem ramificationIndex_ne_one_of_comap_eq_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    (O' : ValuationSubring L) (hK : O'.comap (algebraMap K L) = ⊤) (hO' : O' ≠ ⊤) :
    O'.ramificationIndex K ≠ 1 := by
  intro h1
  rw [ValuationSubring.ramificationIndex, Subgroup.index_eq_one] at h1
  have hle : (Units.map (algebraMap K L).toMonoidHom).range ≤ O'.unitGroup := by
    rintro _ ⟨u, rfl⟩
    have hK' : ∀ k : K, algebraMap K L k ∈ O' := fun k =>
      ValuationSubring.mem_comap.1 (hK ▸ ValuationSubring.mem_top k)
    rw [ValuationSubring.mem_unitGroup_iff]
    refine (O'.valuation_eq_one_iff ⟨_, hK' u⟩).1 (isUnit_iff_exists_inv.2
      ⟨⟨_, hK' (u⁻¹ : Kˣ)⟩, Subtype.ext ?_⟩)
    simp only [MulMemClass.mk_mul_mk, ← map_mul, Units.mul_inv, map_one, OneMemClass.coe_one]
  rw [sup_eq_left.2 hle, ← unitGroup_top] at h1
  exact hO' (ValuationSubring.unitGroup_injective h1)

/-- Test (degenerate): with no condition at any place, `K^tame` is the whole algebraic `Ω`.
Catalogue: nt-con-tame-fundamental-group. -/
theorem tameExtension_empty {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] : Field.tameExtension K Ω ∅ ∅ = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hfin : FiniteDimensional K K⟮x⟯ :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hle : K⟮x⟯ ≤ Field.tameExtension K Ω ∅ ∅ := by
    unfold Field.tameExtension
    exact le_iSup_of_le K⟮x⟯ (le_iSup_of_le hfin
      (le_iSup_of_le (fun _ h => (Set.notMem_empty _ h).elim)
      (le_iSup_of_le (fun _ h => (Set.notMem_empty _ h).elim) le_rfl)))
  exact hle (mem_adjoin_simple_self K x)

/-- Characterisation: asking for more unramified places gives a smaller `K^tame`.
Catalogue: nt-con-tame-fundamental-group. -/
theorem tameExtension_anti {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {U U' S : Set (ValuationSubring K)} (h : U ⊆ U') :
    Field.tameExtension K Ω U' S ≤ Field.tameExtension K Ω U S :=
  iSup_mono fun _ => iSup_mono fun _ =>
    iSup_le fun hU' => le_iSup_of_le (fun O' hO => hU' O' (h hO)) le_rfl

/-- Test (degenerate): with no condition at any place, `π₁^tame` is `Gal(Ω/K)`.
Catalogue: nt-con-tame-fundamental-group. -/
theorem tameFundamentalGroup_empty {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] :
    Nonempty (Field.TameFundamentalGroup K Ω ∅ ∅ ≃* (Ω ≃ₐ[K] Ω)) :=
  ⟨AlgEquiv.autCongr ((IntermediateField.equivOfEq tameExtension_empty).trans
    IntermediateField.topEquiv)⟩

/-- Characterisation (a place condition that bites): asking the trivial place to be unramified
cuts `K^tame` down to the separable closure of `K` in `Ω`.
Catalogue: nt-con-tame-fundamental-group. -/
theorem tameExtension_top {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] :
    Field.tameExtension K Ω {⊤} ∅ = separableClosure K Ω := by
  apply le_antisymm
  · refine iSup_le fun E => iSup_le fun _ => iSup_le fun hU => iSup_le fun _ => ?_
    have : Algebra.IsSeparable K E :=
      isTamelyRamified_top_iff.1 (hU ⊤ (valuationSubring_comap_top (algebraMap K E))).2
    exact le_separableClosure K Ω E
  · intro x hx
    have hsep : IsSeparable K x := (mem_separableClosure_iff).1 hx
    have hfin : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional hsep.isIntegral
    have hs : Algebra.IsSeparable K K⟮x⟯ := (isSeparable_adjoin_simple_iff_isSeparable K Ω).2 hsep
    have hle : K⟮x⟯ ≤ Field.tameExtension K Ω {⊤} ∅ :=
      le_iSup_of_le K⟮x⟯ (le_iSup_of_le hfin (le_iSup_of_le (fun O' hO' => by
        obtain rfl := eq_top_of_comap_eq_top O' hO'
        exact ⟨ramificationIndex_top, isTamelyRamified_top_iff.2 hs⟩)
      (le_iSup_of_le (fun _ h => (Set.notMem_empty _ h).elim) le_rfl)))
    exact hle (mem_adjoin_simple_self K x)

/-- Characterisation: with the trivial place unramified, `π₁^tame` is the absolute Galois group
`Gal(K^sep/K)` of `K`, computed in `Ω`.
Catalogue: nt-con-tame-fundamental-group. -/
theorem tameFundamentalGroup_top {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] :
    Nonempty (Field.TameFundamentalGroup K Ω {⊤} ∅ ≃*
      (separableClosure K Ω ≃ₐ[K] separableClosure K Ω)) :=
  ⟨AlgEquiv.autCongr (IntermediateField.equivOfEq tameExtension_top)⟩

/-- For `Gal(𝔽₈/𝔽₂)` the Euler factor is `det(1 - ρ(φ)T)` at the arithmetic Frobenius
`φ(x) = x²`, for every representation `ρ`.
Catalogue: nt-con-artin-l-function-3. -/
theorem artinEulerFactor_bot {E V : Type*} [Field E] [CharZero E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (ρ : Representation E (F8 ≃ₐ[ZMod 2] F8) V) :
    ρ.artinEulerFactor F8 (⊥ : Ideal (ZMod 2)) = ρ.charpolyRev frob := by
  have := Algebra.isInvariant_of_isGalois' (ZMod 2) (ZMod 2) F8 F8
  have : (⊥ : Ideal F8).LiesOver (⊥ : Ideal (ZMod 2)) :=
    ⟨(Ideal.comap_bot_of_injective _ (algebraMap (ZMod 2) F8).injective).symm⟩
  refine ρ.artinEulerFactor_of_inertia_eq_bot (Q := ⊥) ((isArithFrobAt_bot_iff _).2 rfl) ?_
  exact eq_bot_iff.2 fun σ hσ => AlgEquiv.ext fun x => sub_eq_zero.1 (Ideal.mem_bot.1 (hσ x))

/-- Degenerate: with no prime over it (at the unit ideal) the Euler factor is `0`.
Catalogue: nt-con-artin-l-function-3. -/
theorem artinEulerFactor_top {E V : Type*} [Field E] [CharZero E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (ρ : Representation E (F8 ≃ₐ[ZMod 2] F8) V) :
    ρ.artinEulerFactor F8 (⊤ : Ideal (ZMod 2)) = 0 := by
  have h : (⊤ : Ideal (ZMod 2)).primesOver F8 = ∅ := Set.eq_empty_iff_forall_notMem.2 fun Q hQ =>
    hQ.1.ne_top (Ideal.comap_eq_top_iff.1 hQ.2.over.symm)
  rw [Representation.artinEulerFactor, h, finsum_mem_empty]

/-- Two Frobenius elements: for `C2` acting trivially on `𝔽₂` both elements are arithmetic
Frobenius elements at `⊥`.
Catalogue: nt-con-frobenius-element. -/
theorem arithFrobeniusSet_C2 :
    (⊥ : Ideal (ZMod 2)).arithFrobeniusSet (ZMod 2) C2 = Set.univ := by
  refine Set.eq_univ_of_forall fun σ => ⟨⊥, Ideal.isPrime_bot, ⟨?_⟩, fun x => ?_⟩
  · exact (Ideal.comap_bot_of_injective _ (algebraMap (ZMod 2) (ZMod 2)).injective).symm
  · rw [Ideal.under, Ideal.comap_bot_of_injective _ (algebraMap (ZMod 2) (ZMod 2)).injective,
      Nat.card_congr (RingEquiv.quotientBot (ZMod 2)).toEquiv, Nat.card_zmod, Ideal.mem_bot]
    exact sub_eq_zero.2 (ZMod.pow_card x).symm

/-- Characterisation at a prime with inertia: `C2` acting trivially on `𝔽₂` is the inertia group of
`⊥`, and the Euler factor of `V` is `(1 - T)^{dim V^{C2}}`. Catches the mean of `det(1 - ρ(σ)T)`
over the Frobenius elements, which is `1 + T²` when the generator acts by `-1` on a plane.
Catalogue: nt-con-artin-l-function-3. -/
theorem artinEulerFactor_C2 {E V : Type*} [Field E] [CharZero E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (ρ : Representation E C2 V) :
    ρ.artinEulerFactor (ZMod 2) (⊥ : Ideal (ZMod 2)) =
      (1 - X) ^ Module.finrank E ρ.invariants := by
  have : Finite C2 := inferInstance
  have : Algebra.IsInvariant (ZMod 2) (ZMod 2) C2 := ⟨fun x _ => ⟨x, rfl⟩⟩
  have : (⊥ : Ideal (ZMod 2)).LiesOver (⊥ : Ideal (ZMod 2)) :=
    ⟨(Ideal.comap_bot_of_injective _ (algebraMap (ZMod 2) (ZMod 2)).injective).symm⟩
  have h1 : IsArithFrobAt (ZMod 2) (1 : C2) (⊥ : Ideal (ZMod 2)) := by
    obtain ⟨Q, hQ, -, h⟩ := arithFrobeniusSet_C2.ge (Set.mem_univ 1)
    rwa [Ideal.eq_bot_of_prime (I := Q)] at h
  obtain ⟨f, hf, h⟩ := ρ.exists_artinEulerFactor_eq (p := ⊥) h1
  have hW : Representation.invariants (ρ.comp ((⊥ : Ideal (ZMod 2)).inertia C2).subtype) =
      ρ.invariants := Submodule.ext fun v =>
    ⟨fun hv σ => hv ⟨σ, fun x => Ideal.mem_bot.2 (sub_self x)⟩, fun hv σ => hv σ⟩
  obtain rfl : f = 1 := LinearMap.ext fun v => Subtype.ext ((hf v).trans (by rw [map_one]; rfl))
  rw [h, ← hW, ← charpolyRev_of_eq_one (Representation.trivial E C2 _) (σ := 1) rfl,
    Representation.charpolyRev_eq_reverse_charpoly, map_one]

/-- Every automorphism of `ℤ` (only the identity) is an arithmetic Frobenius at each prime `(p)`:
Fermat's little theorem `x^p ≡ x mod p`.
Catalogue: nt-con-frobenius-element. -/
theorem arithFrobeniusSet_int (v : HeightOneSpectrum ℤ) :
    v.asIdeal.arithFrobeniusSet ℤ (ℤ ≃ₐ[ℤ] ℤ) = Set.univ := by
  have hu : v.asIdeal.under ℤ = v.asIdeal := by
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  refine Set.eq_univ_of_forall fun σ => ⟨v.asIdeal, v.isPrime, ⟨hu.symm⟩, fun x => ?_⟩
  have := Fact.mk (Rat.HeightOneSpectrum.primesEquiv v).2
  rw [hu, natCard_quotient_int, mem_asIdeal_int, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [eq_intCast, Int.cast_id, Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]

/-- The Euler factor of a representation of the trivial group `Aut(ℤ)` on `ℚ` is `1 - T` at every
prime of `ℤ`.
Catalogue: nt-con-artin-l-function-3. -/
theorem artinEulerFactor_int (ρ : Representation ℚ (ℤ ≃ₐ[ℤ] ℤ) ℚ) (v : HeightOneSpectrum ℤ) :
    ρ.artinEulerFactor ℤ v.asIdeal = 1 - X := by
  have : Algebra.IsInvariant ℤ ℤ (ℤ ≃ₐ[ℤ] ℤ) := ⟨fun x _ => ⟨x, rfl⟩⟩
  have : v.asIdeal.LiesOver v.asIdeal :=
    ⟨by rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]⟩
  have h1 : IsArithFrobAt ℤ (1 : ℤ ≃ₐ[ℤ] ℤ) v.asIdeal := by
    obtain ⟨Q, -, hQ, h⟩ := (arithFrobeniusSet_int v).ge (Set.mem_univ 1)
    rwa [hQ.over, Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  rw [ρ.artinEulerFactor_of_inertia_eq_bot h1 (Subsingleton.elim _ _),
    charpolyRev_of_eq_one ρ (map_one ρ), Module.finrank_self, pow_one]

/-- For `A = B = ℤ`, `G` trivial and `ρ` its one-dimensional representation over `ℚ ⊆ ℂ`,
`L_Artin(s, ρ)` is the Riemann zeta function for `Re s > 1`.
Catalogue: nt-con-artin-l-function-3. -/
theorem artinLFunction_int (ρ : Representation ℚ (ℤ ≃ₐ[ℤ] ℤ) ℚ) {s : ℂ} (hs : 1 < s.re) :
    ρ.artinLFunction ℤ ℤ (Rat.castHom ℂ) s = riemannZeta s := by
  rw [← riemannZeta_eulerProduct_tprod hs,
    ← (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).tprod_eq]
  refine tprod_congr fun v => ?_
  rw [artinEulerFactor_int, natCard_quotient_int]
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, eval_sub, eval_one, eval_X]

/-- The representation of `Gal(ℚ(i)/ℚ)`, acting on `ℤ[i]`, in which the complex conjugation is
`-1`. -/
noncomputable def signRep (E V : Type*) [Field E] [AddCommGroup V] [Module E V] :
    Representation E GaussianFrobenius.Gal V where
  toFun σ := (GaussianFrobenius.sign σ : E) • 1
  map_one' := by rw [map_one, Int.cast_one, one_smul]
  map_mul' σ τ := by rw [map_mul, Int.cast_mul, smul_mul_smul_comm, one_mul]

/-- The mean of this representation over the Frobenius elements at a prime over `p` is `χ₄(p)`. -/
theorem frobeniusMean_signRep {E V : Type*} [Field E] [CharZero E] [AddCommGroup V] [Module E V]
    {p : ℕ} [Fact p.Prime] (Q : Ideal GaussianInt) [Q.IsPrime]
    [hQ : Q.LiesOver (Ideal.span {(p : ℤ)})] :
    (signRep E V).frobeniusMean ℤ Q = ((ZMod.χ₄ p : ℤ) : E) • 1 := by
  obtain rfl | hp := eq_or_ne p 2
  · have hS : {σ : GaussianFrobenius.Gal | IsArithFrobAt ℤ σ Q} = {1, GaussianFrobenius.conj} :=
      Set.ext fun σ => ⟨fun _ => GaussianFrobenius.eq_one_or_eq_conj σ,
        fun _ => GaussianFrobenius.isArithFrobAt_two σ⟩
    rw [Representation.frobeniusMean, hS, finsum_mem_pair GaussianFrobenius.conj_ne_one.symm]
    simp [signRep, GaussianFrobenius.sign_conj]
  · obtain ⟨σ, hσ⟩ : ∃ σ, GaussianFrobenius.sign σ = ZMod.χ₄ p := by
      rw [ZMod.χ₄_eq_neg_one_pow ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.2 hp)]
      exact (neg_one_pow_eq_or ℤ (p / 2)).elim (fun h => ⟨1, by rw [h, map_one]⟩)
        fun h => ⟨GaussianFrobenius.conj, by rw [h, GaussianFrobenius.sign_conj]⟩
    have hS : {σ : GaussianFrobenius.Gal | IsArithFrobAt ℤ σ Q} = {σ} :=
      Set.ext fun τ => (GaussianFrobenius.isArithFrobAt_iff_sign hp τ).trans
        ⟨fun h => GaussianFrobenius.sign_injective (h.trans hσ.symm), fun h => h ▸ hσ⟩
    rw [Representation.frobeniusMean, hS, finsum_mem_singleton, ← hσ]
    simp [signRep]

/-- The Euler factors of `Gal(ℚ(i)/ℚ)` when the complex conjugation is `-1`: the factor at `p` is
`(1 - χ₄(p)T)^{dim V}`, which is `1` at the ramified prime `2`.
Catalogue: nt-con-artin-l-function-3. -/
theorem artinEulerFactor_gaussianInt {E V : Type*} [Field E] [CharZero E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] (v : HeightOneSpectrum ℤ) :
    (signRep E V).artinEulerFactor GaussianInt v.asIdeal =
      (1 - C ((ZMod.χ₄ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) : E) * X) ^
        Module.finrank E V := by
  have := Algebra.IsInvariant.isIntegral ℤ GaussianInt GaussianFrobenius.Gal
  have := Fact.mk (Rat.HeightOneSpectrum.primesEquiv v).2
  obtain ⟨Q, hQ, hv⟩ := Ideal.nonempty_primesOver (S := GaussianInt) v.asIdeal
  have : Q.LiesOver (Ideal.span {((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ)}) :=
    asIdeal_int v ▸ hv
  rw [Representation.artinEulerFactor_eq_reverse_charpoly _ Q,
    frobeniusMean_signRep (p := Rat.HeightOneSpectrum.primesEquiv v), reverse_charpoly_smul_one]

/-- The Artin L-series of `Gal(ℚ(i)/ℚ)` when the complex conjugation is `-1` is a power of the
Dirichlet L-series of `χ₄`.
Catalogue: nt-con-artin-l-function-3. -/
theorem artinLFunction_gaussianInt {E V : Type*} [Field E] [CharZero E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] (ι : E →+* ℂ) {s : ℂ} (hs : 1 < s.re) :
    (signRep E V).artinLFunction ℤ GaussianInt ι s =
      LSeries (fun n => ((ZMod.χ₄ n : ℤ) : ℂ)) s ^ Module.finrank E V := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have h := DirichletCharacter.LSeries_eulerProduct_hasProd χ hs
  rw [show LSeries (fun n => ((ZMod.χ₄ n : ℤ) : ℂ)) s = _ from h.tprod_eq.symm,
    ← h.multipliable.tprod_pow, ← (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).tprod_eq]
  refine tprod_congr fun v => ?_
  rw [artinEulerFactor_gaussianInt, natCard_quotient_int]
  simp [χ]

/-- Degenerate: over a field (no nonzero prime) the Artin L-series is the empty product `1`.
Catalogue: nt-con-artin-l-function-3. -/
theorem artinLFunction_field {K B G E V : Type*} [Field K] [CommRing B] [Algebra K B] [Group G]
    [MulSemiringAction G B] [SMulCommClass G K B] [Field E] [CharZero E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] (ρ : Representation E G V) (ι : E →+* ℂ) (s : ℂ) :
    ρ.artinLFunction K B ι s = 1 := by
  have : IsEmpty (HeightOneSpectrum K) :=
    ⟨fun p => p.ne_bot (Ideal.eq_bot_of_prime (I := p.asIdeal))⟩
  simp only [Representation.artinLFunction, tprod_empty]

end HasseWeilSanity
