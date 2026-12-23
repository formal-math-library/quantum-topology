/-
The l-centre of the quantum group on the slice of the scheme of flags at a highest line.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BorelCentre
import Canon.Lemmas.StatementNotions.GenusOne.BorelTorus
import Canon.Lemmas.StatementNotions.GenusOne.ChartFields
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalFlagField
import Canon.Lemmas.StatementNotions.GenusOne.FlagSlice
import Canon.Lemmas.StatementNotions.GenusOne.PowerCentre
import Canon.Lemmas.StatementNotions.GenusOne.SliceBasis

/-!
# The `l`-centre on a slice of the scheme of flags

Lemmas only.  A family of flags over a reductive group `G` is cut by the slice of the flags whose
line is the highest line of a representation.  On the slice the group has its values in the Borel
subgroup.  So the powers of the positive root vectors in the `l`-centre vanish there, and those of
the negative ones vanish over the torus.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.apply_eq_zero_of_negRootVector`: the torus.
* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.exists_slice`: the slice.
-/

open ChainFactorization HopfAlgebra IsLocalRing Module QuantumGroup SatakeCategory Uq
open FurtherNotions.QuantumGroup.ReductiveDatum
open Multiplicative (ofAdd)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q} {w : List I}

/-- The powers of the lower root vectors vanish at the points of the torus. -/
theorem HalfRMatrix.IsClassicalMap.apply_eq_zero_of_negRootVector {hq : G.IsFrobeniusOrder q}
    {j : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ : IsWeightTorus G φ)
    (hj : P.IsClassicalMap hq j) (hj' : Function.Injective j) (hP : P.IsRMatrix)
    (hw : G.cartan.IsLongestWord w) (hg : Uq.IsGoodValue G.cartan q) {Z : Type*} [CommRing Z]
    [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    {A : Type*} [CommRing A] {π : Z →+* A}
    (hπ : ∀ z a, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z = j a → φ a = 0 →
      π z = 0) {z : Z} {r : Fin w.length}
    (hz : algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.ofRootLattice _
        (deConciniKacSpecialization.negRootVector ℂ G.cartan q w r) ^ orderOf q) : π z = 0 := by
  obtain ⟨x, -, f, hf, hf0⟩ := hj.exists_eq_K_mul_lowerPower hφ hj' hP hw (n := Pi.single r 1)
    (by simp)
  obtain ⟨c, hc, hc'⟩ := exists_negRootVector_eq_smul (k := ℂ) G.isFiniteType hg w r
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have h1 : algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      c ^ orderOf q • lowerPower G q w (Pi.single r 1) := by
    rw [hz, hc', map_smul, smul_pow, ← map_pow, ← specMonomial_single_neg G.isFiniteType hg hw,
      lowerPower, specF_nsmul G.isFiniteType hq.one_lt hq.odd hq.coprime hζ hg hw]
    simp [← Pi.single_smul]
  have hK (y : Λ) : ∃ z, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.K ℂ G.weightDatum q (orderOf q • y) := by
    refine (hZ' _).2 ?_
    rw [← toSubmodule_powerPart hq hw hg]
    exact (le_sup_right : _ ≤ powerPart G q) (Algebra.subset_adjoin ⟨y, rfl⟩)
  obtain ⟨z₁, hz₁⟩ := hK (2 • x)
  obtain ⟨z₂, hz₂⟩ := hK (-(2 • x))
  have h2 : z₂ * z₁ = 1 := hZ (by
    rw [map_mul, hz₁, hz₂, latticeSpecialization.K_mul_K, ← smul_add, neg_add_cancel, smul_zero,
      latticeSpecialization.K_zero, map_one])
  have h3 : π (z₁ * z) = 0 := by
    have h4 : c ^ orderOf q ≠ 0 := pow_ne_zero _ hc
    refine hπ _ (c ^ orderOf q • f) ?_ (by rw [map_smul, hf0, smul_zero])
    rw [map_mul, hz₁, h1, map_smul, hf, mul_smul_comm, smul_comm 2]
  rw [← one_mul z, ← h2, mul_assoc, map_mul, h3, mul_zero]

/-- **The `l`-centre on the slice** at the highest line of the family of flags. -/
theorem HalfRMatrix.IsClassicalMap.exists_slice [hq : Fact (G.IsFrobeniusOrder q)]
    {j : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hj : P.IsClassicalMap hq.1 j) (hj' : Function.Injective j) (hP : P.IsRMatrix)
    (hw : G.cartan.IsLongestWord w) (hg : IsGoodValue G.cartan q)
    -- the `l`-centre
    {Z : Type} [CommRing Z] [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    -- the torus, and a representation with its highest weight
    (hG : ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = μ i)
    {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ : IsWeightTorus G φ)
    [Finite G.cartan.roots] [Algebra.FiniteType ℂ (ClassicalFunctions G)]
    [ConnectedSpace (PrimeSpectrum (ClassicalFunctions G))] (F : RootDecomposition φ (rootDatum G))
    {r : Module.Dual ℤ Λ} (hr : ∀ i, (base G).IsPos i → 0 < (rootDatum G).root' i r) {N : ℕ}
    {c : Fin N → Fin N → ClassicalFunctions G} (hc : FDComod.IsComatrix (k := ℂ) c)
    {χ : Fin N → Λ}
    (hχ : ∀ i j, φ (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) {i₀ : Fin N}
    (hi₀ : ∀ i ≠ i₀, (rootDatum G).toLinearMap (χ i) r < (rootDatum G).toLinearMap (χ i₀) r)
    -- the base ring
    {s : Multiplicative Λ →* ℂˣ}
    (hs : ∀ β, s (ofAdd ((rootDatum G).root β)) = 1 → (rootDatum G).coroot' β (χ i₀) ≠ 0)
    {n : ℕ} (hn : n ≠ 0) {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    [Algebra (ClassicalFunctions G) R] [IsScalarTower ℂ (ClassicalFunctions G) R]
    [Algebra.FormallyEtale (ClassicalFunctions G) R]
    [Algebra.EssFiniteType (ClassicalFunctions G) R] {ε : R →ₐ[ℂ] ℂ}
    (hε : ∀ a, ε (algebraMap (ClassicalFunctions G) R a) = torusValue s (φ a))
    -- the functions on the pairs
    {H : Type} [CommRing H] [Algebra ℂ H] [Algebra R H] [IsScalarTower ℂ R H] [Algebra Z H]
    (hZH : ∀ z a, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z = j a →
      algebraMap Z H z = algebraMap R H (algebraMap (ClassicalFunctions G) R a))
    [Algebra (torusGerm ℂ Λ) H] [IsScalarTower ℂ (torusGerm ℂ Λ) H]
    (hcl : ∀ f ∈ classFunctions ℂ (ClassicalFunctions G),
      algebraMap R H (algebraMap (ClassicalFunctions G) R f) =
        algebraMap (torusGerm ℂ Λ) H (torusGerm.expand s n (φ f)))
    -- the field of flags
    {L : Type} [Field L] [Algebra ℂ L] [Algebra (ClassicalFunctions G) L]
    [IsScalarTower ℂ (ClassicalFunctions G) L] [FaithfulSMul (ClassicalFunctions G) L]
    [Algebra.FormallyEtale (ClassicalFunctions G) L] [Algebra R L] [IsScalarTower ℂ R L]
    [IsScalarTower (ClassicalFunctions G) R L] [Algebra (torusGerm ℂ Λ) L]
    [IsScalarTower ℂ (torusGerm ℂ Λ) L] [FaithfulSMul (torusGerm ℂ Λ) L] [Algebra H L]
    [IsScalarTower R H L] [IsScalarTower (torusGerm ℂ Λ) H L] {a : G.cartan.roots → L}
    (ha : ∀ f, ((F.cellDatum (base G)).flagPt ((algebraMap (torusGerm ℂ Λ) L : _ →* L).comp
      (torusGerm.point s n)) a).toAlgHom f = algebraMap (ClassicalFunctions G) L f)
    {x : Fin N → L} (hx0 : x i₀ ≠ 0) {u : L}
    (hx : ∀ i, x i = u * ((F.cellDatum (base G)).lowerPt a).toAlgHom (c i i₀))
    [Algebra H (chartRing R x i₀)] [IsScalarTower H (chartRing R x i₀) L]
    -- the highest line over the closed point
    {p : chartRing R x i₀ →ₐ[ℂ] ℂ} (hp : ∀ f, p (algebraMap R _ f) = ε f)
    (hpx : ∀ j (h : x j / x i₀ ∈ chartRing R x i₀), p ⟨_, h⟩ = if j = i₀ then 1 else 0)
    [(RingHom.ker p).IsPrime] {O : Type} [CommRing O] [IsRegularLocalRing O] [Algebra ℂ O]
    [Algebra (chartRing R x i₀) O] [IsScalarTower ℂ (chartRing R x i₀) O]
    [IsLocalization.AtPrime O (RingHom.ker p)] [Algebra O L] [IsScalarTower (chartRing R x i₀) O L]
    [Algebra H O] [IsScalarTower H (chartRing R x i₀) O] (ξ : G.cartan.roots → Derivation ℂ O O)
    (hξ : ∀ i f, algebraMap O L (ξ i f) = ((F.cellDatum (base G)).rootDerivation
      i).conjugationField.etaleExtension L (algebraMap O L f)) :
    (∀ f, ε f = 0 → algebraMap H O (algebraMap R H f) ∈ maximalIdeal O) ∧
      IsLocalHom ((algebraMap H O).comp (algebraMap (torusGerm ℂ Λ) H)) ∧
    ∃ (k : ℕ) (y : Fin k → O) (i : Fin k → G.cartan.roots), (∀ j, y j ∈ maximalIdeal O) ∧
      IsUnit (Matrix.of fun l j => ξ (i l) (y j)).det ∧ (Ideal.span (Set.range y)).IsPrime ∧
      (∀ z r, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
        latticeSpecialization.ofRootLattice _
          (deConciniKacSpecialization.posRootVector ℂ G.cartan q w r) ^ orderOf q →
        Ideal.Quotient.mk (Ideal.span (Set.range y)) (algebraMap H O (algebraMap Z H z)) = 0) ∧
      (∀ z x, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
        latticeSpecialization.K ℂ _ q (2 • orderOf q • x) →
        Ideal.Quotient.mk (Ideal.span (Set.range y)) (algebraMap H O (algebraMap Z H z)) =
          Ideal.Quotient.mk (Ideal.span (Set.range y))
            (algebraMap H O (algebraMap _ H (torusGerm.point s n (ofAdd (-x)))))) ∧
      ∃ 𝔮 : Ideal (O ⧸ Ideal.span (Set.range y)), 𝔮.IsPrime ∧
        (∀ z r, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
          latticeSpecialization.ofRootLattice _
            (deConciniKacSpecialization.negRootVector ℂ G.cartan q w r) ^ orderOf q →
          Ideal.Quotient.mk (Ideal.span (Set.range y)) (algebraMap H O (algebraMap Z H z)) ∈ 𝔮) ∧
        ∀ x ≠ 0, Transcendental ℂ (Ideal.Quotient.mk 𝔮 (Ideal.Quotient.mk (Ideal.span (Set.range y))
          (algebraMap H O (algebraMap _ H (torusGerm.point s n (ofAdd x)))))) := by
  let D := F.cellDatum (base G)
  let C := chartRing R x i₀
  have : D.P.IsReduced := inferInstanceAs (rootDatum G).IsReduced
  -- the functions on the group, near the point
  let _ : Algebra (ClassicalFunctions G) O :=
    ((algebraMap C O).comp (algebraMap (ClassicalFunctions G) C)).toAlgebra
  have : IsScalarTower (ClassicalFunctions G) C O := .of_algebraMap_eq fun _ => rfl
  have hHC (f : H) : algebraMap H O f = algebraMap C O (algebraMap H C f) :=
    IsScalarTower.algebraMap_apply H C O f
  have hRC (f : R) : algebraMap H C (algebraMap R H f) = algebraMap R C f :=
    Subtype.ext (((IsScalarTower.algebraMap_apply H C L _).symm.trans
      (IsScalarTower.algebraMap_apply R H L f).symm))
  have hGO (f) : algebraMap (ClassicalFunctions G) O f =
      algebraMap H O (algebraMap R H (algebraMap (ClassicalFunctions G) R f)) := by
    rw [hHC, hRC]
    exact congrArg (algebraMap C O)
      (Subtype.ext (IsScalarTower.algebraMap_apply (ClassicalFunctions G) R L f))
  -- the value at the point
  let ψ : O →ₐ[ℂ] ℂ := IsLocalization.liftAlgHom (M := (RingHom.ker p).primeCompl) (f := p)
    fun f => isUnit_iff_ne_zero.2 f.2
  have hψ (f : C) : ψ (algebraMap C O f) = p f := IsLocalization.lift_eq _ f
  have hψO (f : O) : f - algebraMap ℂ O (ψ f) ∈ maximalIdeal O := fun h => by
    have h1 := h.map ψ
    rw [map_sub, ψ.commutes, Algebra.algebraMap_self_apply, sub_self] at h1
    exact not_isUnit_zero h1
  have hmax : RingHom.ker ε = maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ε fun z =>
      ⟨algebraMap ℂ R z, ε.commutes z⟩)
  obtain ⟨y, τ, b, hy, hdet, hgen, hline, 𝔮, h𝔮, hb𝔮, hτ𝔮⟩ := GenusOne.exists_slice D
    (fun i => mem_lpos_cellDatum F (base G)) hr hc hχ hi₀ (fun i h => hs i (Units.ext h)) ε hε
    ((FaithfulSMul.algebraMap_injective (torusGerm ℂ Λ) L).comp (torusGerm.point_injective s hn))
    (AlgHom.ext ha) hx hx0 p (fun f hf => by rwa [hp, ← RingHom.mem_ker, hmax]) hpx
    (P := RingHom.ker p) (fun f => RingHom.mem_ker) ξ hξ
  let J := Ideal.span (Set.range y)
  have hyO (i) : y i ∈ maximalIdeal O := hy i
  let _ : Algebra ℚ O := ((algebraMap ℂ O).comp (algebraMap ℚ ℂ)).toAlgebra
  have hJ : J.IsPrime := isPrime_span_range_of_slice hyO
    (fun i => (ξ (D.lneg.get i)).restrictScalars ℤ) hdet
  have : Nontrivial (O ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJ.ne_top
  have : IsLocalRing (O ⧸ J) := .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hmk : IsLocalHom (Ideal.Quotient.mk J) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hmk' {f : O} (hf : f ∈ maximalIdeal O) : Ideal.Quotient.mk J f ∈ maximalIdeal (O ⧸ J) :=
    fun h => hf (isUnit_of_map_unit (Ideal.Quotient.mk J) f h)
  -- the general point of the torus
  let v : torusGerm ℂ Λ →+* O := (algebraMap H O).comp (algebraMap (torusGerm ℂ Λ) H)
  have hv (z : ℂ) : v (algebraMap ℂ _ z) = algebraMap ℂ O z := by
    change algebraMap H O (algebraMap _ H (algebraMap ℂ _ z)) = _
    rw [hHC, IsScalarTower.algebraMap_apply ℂ C O]
    refine congrArg (algebraMap C O) (Subtype.ext ?_)
    exact ((IsScalarTower.algebraMap_apply H C L _).symm.trans
      (IsScalarTower.algebraMap_apply (torusGerm ℂ Λ) H L _).symm).trans
        (IsScalarTower.algebraMap_apply ℂ (torusGerm ℂ Λ) L z).symm
  have hv' : IsLocalHom v := ⟨fun z hz => by_contra fun h => by
    have h1 : RingHom.ker ((ψ : O →+* ℂ).comp v) = maximalIdeal (torusGerm ℂ Λ) :=
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun r =>
        ⟨algebraMap ℂ _ r, (congrArg ψ (hv r)).trans (ψ.commutes r)⟩)
    have h2 : z ∈ RingHom.ker ((ψ : O →+* ℂ).comp v) := h1 ▸ h
    exact (hz.map ψ).ne_zero h2⟩
  have hτ (x : Λ) (hx : x ≠ 0) : Transcendental ℂ (τ (ofAdd x)) := fun h =>
    hτ𝔮 x hx (h.algHom (Ideal.Quotient.mkₐ ℂ 𝔮))
  have hψG (f) : ψ (algebraMap (ClassicalFunctions G) O f) = torusValue s (φ f) := by
    rw [hGO, hHC, hRC, hψ, hp, hε]
  have key : τ = ((Ideal.Quotient.mk J).comp v : torusGerm ℂ Λ →* O ⧸ J).comp
      (torusGerm.point s n) := by
    refine eq_of_borelPt_of_mem_classFunctions (b := b) hG F (fun z => ?_) (fun f hf => ?_)
      (fun f => ?_) hτ hc hχ ?_ hs
    · exact congrArg (Ideal.Quotient.mk J) (hv z)
    · rw [← hgen, hGO, hcl f hf]
      rfl
    · rw [← hgen, ← hψG]
      exact (map_sub (Ideal.Quotient.mk J) _ _).symm ▸ hmk' (hψO _)
    · -- the eigenvalue of the highest line
      have := faithfulSMul_atPrime (RingHom.ker p) O
      have hOL (f : C) : algebraMap O L (algebraMap C O f) = f :=
        (IsScalarTower.algebraMap_apply C O L f).symm
      have h1 := sum_flagPt_mul_lowerPt D (fun i => (mem_lpos_cellDatum F (base G)).1) hr hc hχ hi₀
        ((algebraMap (torusGerm ℂ Λ) L : _ →* L).comp (torusGerm.point s n)) a i₀
      let z (j : Fin N) : O := algebraMap C O ⟨x j / x i₀, Algebra.subset_adjoin ⟨j, rfl⟩⟩
      have hz (j) : algebraMap O L (z j) * x i₀ = x j := by rw [hOL, div_mul_cancel₀ _ hx0]
      have hz' (j) : Ideal.Quotient.mk J (z j) = if j = i₀ then 1 else 0 := hline j _
      have h2 : ∑ j, algebraMap (ClassicalFunctions G) O (c i₀ j) * z j =
          v (torusGerm.point s n (ofAdd (χ i₀))) := by
        refine FaithfulSMul.algebraMap_injective O L (mul_right_cancel₀ hx0 ?_)
        have h3 : algebraMap O L (v (torusGerm.point s n (ofAdd (χ i₀)))) =
            algebraMap (torusGerm ℂ Λ) L (torusGerm.point s n (ofAdd (χ i₀))) := by
          change algebraMap O L (algebraMap H O (algebraMap _ H _)) = _
          rw [hHC, hOL, IsScalarTower.algebraMap_apply (torusGerm ℂ Λ) H L]
          exact (IsScalarTower.algebraMap_apply H C L _).symm
        have hx' (j) : u * (D.lowerPt a).toAlgHom (c j i₀) = x j := (hx j).symm
        have h4 := congrArg (u * ·) h1
        simp only [Finset.mul_sum, mul_left_comm u, hx'] at h4
        rw [h3, map_sum, Finset.sum_mul]
        refine (Finset.sum_congr rfl fun j _ => ?_).trans h4
        rw [map_mul, mul_assoc, hz, ha, IsScalarTower.algebraMap_apply _ C O, hOL]
        rfl
      have h3 := congrArg (Ideal.Quotient.mk J) h2
      simp only [map_sum, map_mul, hz', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h3
      exact (hgen _).symm.trans h3
  obtain ⟨hE, hK⟩ := hj.apply_borelPt hφ F hj' hP hw hg hZ hZ'
    (π := (Ideal.Quotient.mk J).comp ((algebraMap H O).comp (algebraMap Z H))) fun z a hza => by
      rw [← hgen, hGO, ← hZH z a hza]
      rfl
  refine ⟨fun f hf => ?_, hv', _, y, fun i => D.lneg.get i, hyO, hdet, hJ, hE,
    fun z x hz => (hK z x hz).trans ?_, 𝔮, h𝔮, fun z r hz => ?_, fun x hx => ?_⟩
  · have h1 := hψO (algebraMap H O (algebraMap R H f))
    rwa [hHC, hRC, hψ, hp, hf, map_zero, sub_zero, ← hRC, ← hHC] at h1
  · rw [key]
    rfl
  · refine Ideal.Quotient.eq_zero_iff_mem.1 (hj.apply_eq_zero_of_negRootVector hφ hj' hP hw hg hZ
      hZ' (π := (Ideal.Quotient.mk 𝔮).comp ((Ideal.Quotient.mk J).comp
        ((algebraMap H O).comp (algebraMap Z H)))) (fun z a hza ha0 => ?_) hz)
    have h1 : Ideal.Quotient.mk J (algebraMap H O (algebraMap Z H z)) =
        (D.borelPt τ b).toAlgHom a := by
      rw [← hgen, hGO, ← hZH z a hza]
    have h2 : pointsMap ℂ (ClassicalFunctions G) (Ideal.Quotient.mkₐ ℂ 𝔮) (D.borelPt τ b) =
        D.tor ((Ideal.Quotient.mkₐ ℂ 𝔮 : O ⧸ J →* _).comp τ) := by
      rw [D.map_borelPt, CellDatum.borelPt, List.prod_eq_one fun g hg => ?_, mul_one]
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
      exact (congrArg (D.x i) (Ideal.Quotient.eq_zero_iff_mem.2 (hb𝔮 i hi))).trans (D.x_zero i)
    have h3 := congrArg (fun g => g.toAlgHom a) h2
    rw [CellDatum.tor, HopfAlgebra.torusPoint, Points.toAlgHom_ofAlgHom] at h3
    refine (congrArg (Ideal.Quotient.mk 𝔮) h1).trans (h3.trans ?_)
    exact (congrArg (AddMonoidAlgebra.lift ℂ _ Λ _) ha0).trans (map_zero _)
  · have h1 := hτ𝔮 x hx
    rwa [key] at h1

end StatementNotions.GenusOne
