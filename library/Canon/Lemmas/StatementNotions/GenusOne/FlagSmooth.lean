/-
The charts of the family of flags are smooth.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CellRoots
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Canon.Lemmas.StatementNotions.GenusOne.FaithfulSum
import Canon.Lemmas.StatementNotions.GenusOne.FlagEtale

/-!
# The charts of the family of flags

The family of flags consists of the points of the group with a line that they keep, the image of a
highest line.  Over an algebra that is étale over the functions on the group, its charts are
regular, and they are smooth over the characters of the parabolic subgroup of the highest line, also
over roots of these characters.

## Main results

* `HopfAlgebra.CellDatum.exists_eq_smul`: characters in the étale coordinates of a chart.
* `StatementNotions.GenusOne.exists_formallySmooth_chartRing`: the charts are smooth.
-/

noncomputable section

open HopfAlgebra RootPairing StatementNotions.GenusOne
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra.CellDatum

variable {k H ι X Y : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base}

/-- Characters of the parabolic subgroup at a point of the Borel subgroup. -/
theorem IsParabolicCharacter.apply_borelPt {f : H} {μ : X} (hf : D.IsParabolicCharacter b μ f)
    (hb : ∀ i ∈ D.lpos, b.IsPos i) {A : Type u} [CommRing A] [Algebra k A]
    (t : Multiplicative X →* A) (a : ι → A) : (D.borelPt t a).toAlgHom f = t (ofAdd μ) := by
  have h1 := (hf.2 (1 : Points k H A)).1 t
  rw [one_mul, hf.apply_one, one_mul] at h1
  exact (hf.apply_mul_rootProd (D.tor t) (fun i hi => .inl (hb i hi)) a).trans h1

variable [CharZero k] [Module.Free ℤ X] {F : RootDecomposition D.torus D.P} {n d : ℕ}
  [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Finite ι]
  [D.P.IsReduced]

/-- The characters of a point of the parabolic subgroup are those of the torus. -/
theorem exists_eq_smul (F : RootDecomposition D.torus D.P) {L : Type*} [Field L] [Algebra k L]
    {lam : X} (hlam : ∀ i ∈ b.support, 0 ≤ D.P.coroot' i lam) {t t' : Multiplicative X →* L}
    (h : ∀ {d : H} {μ : X}, D.IsParabolicCharacter b μ d →
      (∀ i, D.P.coroot' i lam = 0 → D.P.coroot' i μ = 0) →
        ∃ z : k, t (ofAdd μ) = algebraMap k L z * t' (ofAdd μ))
    {ν : X} (hν : ∀ i, D.P.coroot' i lam = 0 → D.P.coroot' i ν = 0) :
    ∃ z : k, t (ofAdd ν) = algebraMap k L z * t' (ofAdd ν) := by
  have := Fintype.ofFinite ι
  let N : ℕ := ∑ i, (D.P.coroot' i ν).natAbs
  have hN (i : ι) : (D.P.coroot' i ν).natAbs ≤ N :=
    Finset.single_le_sum (f := fun i => (D.P.coroot' i ν).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  obtain ⟨d₁, h₁⟩ := D.exists_parabolicCharacter F (b := b) (μ := N • lam) fun i hi => by
    rw [map_nsmul]
    exact nsmul_nonneg (hlam i hi) N
  obtain ⟨d₂, h₂⟩ := D.exists_parabolicCharacter F (b := b) (μ := ν + N • lam) fun i hi => by
    rw [map_add, map_nsmul]
    obtain h0 | h0 := (hlam i hi).eq_or_lt
    · rw [hν i h0.symm, ← h0, smul_zero, add_zero]
    · have h1 := hN i
      have h2 : (N : ℤ) ≤ N * D.P.coroot' i lam := le_mul_of_one_le_right (by positivity) h0
      rw [nsmul_eq_mul]
      omega
  obtain ⟨z₁, hz₁⟩ := h h₁ fun i hi => by rw [map_nsmul, hi, smul_zero]
  obtain ⟨z₂, hz₂⟩ := h h₂ fun i hi => by
    rw [map_add, map_nsmul, hi, hν i hi, smul_zero, add_zero]
  have hunit (u : Multiplicative X →* L) (x : X) : u (ofAdd x) ≠ 0 :=
    ((Group.isUnit (ofAdd x)).map u).ne_zero
  refine ⟨z₂ / z₁, ?_⟩
  have hz0 : algebraMap k L z₁ ≠ 0 := fun h0 => hunit t _ (by rw [hz₁, h0, zero_mul])
  rw [ofAdd_add, map_mul, map_mul, hz₁] at hz₂
  rw [map_div₀, div_mul_eq_mul_div, eq_div_iff hz0]
  refine mul_right_cancel₀ (hunit t' (N • lam)) ?_
  linear_combination hz₂


/-- **The charts of the family of flags**, for a cell whose lower roots are sorted. -/
theorem exists_formallySmooth_chartRing_of_append [Module.Finite ℤ X] (hF : D.root = F.rootCurve)
    (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r)
    {c : Fin d → Fin d → H} (hc : FDComod.IsComatrix (k := k) c) {χ : Fin d → X}
    (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
    {i₀ : Fin d} (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r)
    (hli : LinearIndependent k (c i₀)) {l₁ l₂ : List ι} (hl : D.lneg = l₁ ++ l₂)
    (h₁ : ∀ i ∈ l₁, D.P.coroot' i (χ i₀) ≠ 0) (h₂ : ∀ i ∈ l₂, D.P.coroot' i (χ i₀) = 0)
    {R L : Type u} [CommRing R] [Algebra H R] [Algebra.FormallyEtale H R]
    [Algebra.EssFiniteType H R] [Field L] [Algebra k L] [Algebra H L] [Algebra R L]
    [IsScalarTower k H L] [IsScalarTower H R L] [FaithfulSMul H L] {t : Multiplicative X →* L}
    {a : ι → L} {g : Points k H L} (hgy : Function.Injective (g * D.borelPt t a).toAlgHom)
    (hpt : ∀ f, (g * D.borelPt t a * g⁻¹).toAlgHom f = algebraMap H L f) {x : Fin d → L} {s : L}
    (hx : ∀ j, x j = s * g.toAlgHom (c j i₀)) (i : Fin d) (hi : x i ≠ 0)
    [IsFractionRing (chartRing R x i) L] {Λ : Type*} [AddCommGroup Λ] (e : Λ →+ X)
    (he : Function.Injective e) (hΛ : ∀ i, D.P.coroot' i (χ i₀) = 0 → ∀ μ, D.P.coroot' i (e μ) = 0)
    [Algebra (AddMonoidAlgebra k Λ) L] [IsScalarTower k (AddMonoidAlgebra k Λ) L] (z : Λ → k)
    {l : ℕ} (hl0 : l ≠ 0) (h : ∀ μ, algebraMap (AddMonoidAlgebra k Λ) L (.single μ 1) ^ l =
      z μ • t (ofAdd (e μ))) :
    IsRegularRing (chartRing R x i) ∧ IsIntegrallyClosedIn (chartRing R x i) L ∧
      ∃ (_ : Algebra (AddMonoidAlgebra k Λ) (chartRing R x i))
        (_ : IsScalarTower (AddMonoidAlgebra k Λ) (chartRing R x i) L),
        Algebra.FormallySmooth (AddMonoidAlgebra k Λ) (chartRing R x i) := by
  classical
  have hH : IsReduced H := by
    have : UniqueSums X :=
      (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
    have : IsDomain (AddMonoidAlgebra k X) := NoZeroDivisors.to_isDomain _
    exact isReduced_of_injective _ D.cell.1
  let : Algebra k R := ((algebraMap H R).comp (algebraMap k H)).toAlgebra
  have : IsScalarTower k H R := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R L := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k H R, ← IsScalarTower.algebraMap_apply H R L,
      ← IsScalarTower.algebraMap_apply k H L]
  have hess : Algebra.EssFiniteType k (chartRing R x i) := by
    have : Algebra.EssFiniteType k R := .comp k H R
    have : Algebra.FiniteType R (chartRing R x i) :=
      (chartRing R x i).fg_iff_finiteType.1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
    exact .comp k R _
  obtain ⟨n, -, W, -⟩ := exists_weightRep D.torus
  obtain ⟨V, h22, h12, -, hVχ⟩ := W.exists_append hc hχ
  have hpos {i : ι} (hi : ¬ b.IsPos i) :
      0 < (-(D.P.toLinearMap.flip r).toAddMonoidHom : X →+ ℤ) (D.P.root i) := by
    have h1 := hr (D.P.reflectionPerm i i) ((Base.IsPos.neg_iff_not b i).2 hi)
    have h2 : D.P.root' (D.P.reflectionPerm i i) r = -D.P.toLinearMap (D.P.root i) r := by
      rw [RootPairing.root', D.P.root_reflectionPerm, D.P.reflection_apply_self, map_neg]
      rfl
    rwa [h2] at h1
  have hdom (i : ι) (hi : i ∈ b.support) : 0 ≤ D.P.coroot' i (χ i₀) :=
    coroot'_nonneg hc hχ hi₀ (hr i (b.isPos_of_mem_support hi))
  refine exists_formallySmooth_of_forall_prime.{u} (k := k) (ι := ι) e he hl0 fun P _ => ?_
  -- the local ring
  let T := Localization.AtPrime P
  have hBL : Function.Injective (algebraMap (chartRing R x i) L) := IsFractionRing.injective _ L
  let jT : T →ₐ[chartRing R x i] L := IsLocalization.liftAlgHom (M := P.primeCompl)
    (f := Algebra.ofId (chartRing R x i) L) fun y => IsUnit.mk0 _ fun h0 =>
      y.2 ((map_eq_zero_iff _ hBL).1 h0 ▸ P.zero_mem)
  let : Algebra T L := jT.toRingHom.toAlgebra
  have : IsScalarTower (chartRing R x i) T L := .of_algebraMap_eq fun b => (jT.commutes b).symm
  have : IsFractionRing T L := IsFractionRing.isFractionRing_of_isLocalization P.primeCompl T L
    P.primeCompl_le_nonZeroDivisors
  have hTL : Function.Injective (algebraMap T L) := IsFractionRing.injective T L
  have : FaithfulSMul T L := (faithfulSMul_iff_algebraMap_injective _ _).2 hTL
  have : IsScalarTower k T L := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k (chartRing R x i) T,
      ← IsScalarTower.algebraMap_apply (chartRing R x i) T L,
      ← IsScalarTower.algebraMap_apply k (chartRing R x i) L]
  have hHTL (f : H) : algebraMap T L (algebraMap H T f) = algebraMap H L f := by
    rw [IsScalarTower.algebraMap_apply H (chartRing R x i) T,
      ← IsScalarTower.algebraMap_apply (chartRing R x i) T L,
      ← IsScalarTower.algebraMap_apply H (chartRing R x i) L]
  have : FaithfulSMul H T := (faithfulSMul_iff_algebraMap_injective _ _).2 fun f f' hff =>
    FaithfulSMul.algebraMap_injective H L (by rw [← hHTL, hff, hHTL])
  let ξ' (p : Fin d) : T := algebraMap (chartRing R x i) T
    ⟨x p / x i, Algebra.subset_adjoin ⟨p, rfl⟩⟩
  have hξ' (p : Fin d) : algebraMap T L (ξ' p) = x p / x i :=
    (IsScalarTower.algebraMap_apply (chartRing R x i) T L _).symm
  have hξ'₁ : ξ' i = 1 := hTL (by rw [hξ', div_self hi, map_one])
  let ξ : Fin (n + d) → T := Fin.addCases (fun _ => 0) ξ'
  have hξl (p : Fin n) : ξ (Fin.castAdd d p) = 0 := Fin.addCases_left _
  have hξr (p : Fin d) : ξ (Fin.natAdd n p) = ξ' p := Fin.addCases_right _
  obtain ⟨γ, hγ⟩ := exists_isUnit_sum hli (ξ := ξ') (i := i) (hξ'₁ ▸ isUnit_one)
  have hT (y : T) : ∃ u ∈ Algebra.adjoin R (Set.range ξ), ∃ v ∈ Algebra.adjoin R (Set.range ξ),
      IsUnit v ∧ y * v = u := by
    have hmem (w : chartRing R x i) : algebraMap _ T w ∈ Algebra.adjoin R (Set.range ξ) := by
      obtain ⟨w, hw⟩ := w
      induction hw using Algebra.adjoin_induction with
      | mem w hw =>
        obtain ⟨p, rfl⟩ := hw
        exact Algebra.subset_adjoin ⟨Fin.natAdd n p, hξr p⟩
      | algebraMap w => exact Subalgebra.algebraMap_mem _ w
      | add v w hv hw hv' hw' =>
        have h1 := add_mem hv' hw'
        rwa [← map_add] at h1
      | mul v w hv hw hv' hw' =>
        have h1 := mul_mem hv' hw'
        rwa [← map_mul] at h1
    obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj P.primeCompl y
    exact ⟨_, hmem u, _, hmem v, IsLocalization.map_units T v, huv⟩
  have hξV (p : Fin (n + d)) :
      algebraMap T L (ξ p) = s / x i * V.mat g p (Fin.natAdd n i₀) := by
    refine Fin.addCases (fun p => ?_) (fun p => ?_) p
    · rw [hξl, map_zero, WeightRep.mat_apply, h12, map_zero, mul_zero]
    · rw [hξr, hξ', hx, WeightRep.mat_apply, h22, div_mul_eq_mul_div]
      rfl
  have hγV : IsUnit (∑ p, algebraMap k T ((γ⁻¹)⁻¹.toAlgHom (V.c (Fin.natAdd n i₀) p)) * ξ p) := by
    rw [Fin.sum_univ_add, inv_inv]
    simpa only [hξl, hξr, h22, mul_zero, Finset.sum_const_zero, zero_add] using hγ
  obtain ⟨t', a', het, hchar⟩ := exists_formallyEtale (R := R) (T := T) (L := L) hF
    (V := V) (q := Fin.natAdd n i₀) (b := b) (-(D.P.toLinearMap.flip r).toAddMonoidHom)
    (fun i hi => rootMat_eq_zero V (fun i => h12 i i₀) hVχ hi₀ (hr i hi)) hb (fun _ => hpos) hl
    (by rwa [hVχ]) (by rwa [hVχ]) (borelPt_mem_borel (fun i hi => (hb i).1 hi) t a) hgy
    (fun f => (hpt f).trans (hHTL f).symm) hξV ((hξr i).trans hξ'₁) hγV hT
  rw [hVχ] at hchar
  choose κ hκ using fun μ : Λ => exists_eq_smul F hdom (t := t)
    (t' := (algebraMap T L : T →* L).comp t') (fun {f μ} h1 h2 => by
      obtain ⟨z, hz⟩ := hchar h1 h2
      rw [h1.apply_borelPt fun i hi => (hb i).1 hi] at hz
      exact ⟨z, hz⟩) (ν := e μ) fun i hi => hΛ i hi μ
  let := (cellEval (k := k) t' a').toRingHom.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial ι (AddMonoidAlgebra k X)) T := het
  refine ⟨P.primeCompl, le_rfl, T, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun μ => z μ * κ μ, fun c => ?_, fun μ => ?_⟩
  · change cellEval (k := k) t' a' (algebraMap k _ c) = _
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply k (chartRing R x i) T]
  · have h1 : algebraMap (MvPolynomial ι (AddMonoidAlgebra k X)) T (.C (.single (e μ) 1)) =
        t' (ofAdd (e μ)) := (cellEval_C t' a' _).trans (by simp)
    rw [h, hκ, h1, mul_smul, Algebra.smul_def (κ μ)]
    rfl

end HopfAlgebra.CellDatum

namespace StatementNotions.GenusOne

/-- **The charts of the family of flags** are regular, integrally closed, and smooth over the
characters of the parabolic subgroup of the highest line. -/
theorem exists_formallySmooth_chartRing {k H L R ι X Y : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup X]
    [AddCommGroup Y] [Finite ι] [Module.Free ℤ X] [Module.Finite ℤ X] (D : CellDatum k H ι X Y)
    [D.P.IsReduced] (hD : Function.Surjective D.torus) {b : D.P.Base}
    (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r)
    -- the representation with its highest weight
    {d : ℕ} {c : Fin d → Fin d → H} (hc : FDComod.IsComatrix (k := k) c) {χ : Fin d → X}
    (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
    {i₀ : Fin d} (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r)
    (hli : LinearIndependent k (c i₀))
    -- the étale algebra and the field of a flag
    [CommRing R] [Algebra H R] [Algebra.FormallyEtale H R] [Algebra.EssFiniteType H R]
    [Field L] [Algebra k L] [Algebra H L] [Algebra R L] [IsScalarTower k H L]
    [IsScalarTower H R L] [FaithfulSMul H L] {t : Multiplicative X →* L} {a : ι → L}
    (ha : ∀ f, (D.flagPt t a).toAlgHom f = algebraMap H L f) {x : Fin d → L} {s : L}
    (hx : ∀ j, x j = s * (D.lowerPt a).toAlgHom (c j i₀)) (i : Fin d) (hi : x i ≠ 0)
    [IsFractionRing (chartRing R x i) L]
    -- the characters of the parabolic subgroup
    {Λ : Type*} [AddCommGroup Λ] (e : Λ →+ X) (he : Function.Injective e)
    (hΛ : ∀ i, D.P.coroot' i (χ i₀) = 0 → ∀ μ, D.P.coroot' i (e μ) = 0)
    [Algebra (AddMonoidAlgebra k Λ) L] [IsScalarTower k (AddMonoidAlgebra k Λ) L] (z : Λ → k)
    {l : ℕ} (hl : l ≠ 0) (h : ∀ μ, algebraMap (AddMonoidAlgebra k Λ) L (.single μ 1) ^ l =
      z μ • t (ofAdd (e μ))) :
    IsRegularRing (chartRing R x i) ∧ IsIntegrallyClosedIn (chartRing R x i) L ∧
      ∃ (_ : Algebra (AddMonoidAlgebra k Λ) (chartRing R x i))
        (_ : IsScalarTower (AddMonoidAlgebra k Λ) (chartRing R x i) L),
        Algebra.FormallySmooth (AddMonoidAlgebra k Λ) (chartRing R x i) := by
  classical
  obtain ⟨F, hF⟩ := D.exists_rootDecomposition hD
  have : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain (AddMonoidAlgebra k X) := NoZeroDivisors.to_isDomain _
  have : IsDomain H := D.cell.1.isDomain
    (bigCellMap (D.torus : H →ₐ[k] AddMonoidAlgebra k X) D.root D.lneg D.lpos)
  let l₁ := D.lneg.filter fun i => D.P.coroot' i (χ i₀) ≠ 0
  let l₂ := D.lneg.filter fun i => D.P.coroot' i (χ i₀) = 0
  have hmem (i : ι) : i ∈ l₁ ++ l₂ ↔ i ∈ D.lneg := by
    simp only [l₁, l₂, List.mem_append, List.mem_filter, decide_eq_true_eq]
    tauto
  have hnd : (l₁ ++ l₂).Nodup := (D.lneg_nodup.filter _).append (D.lneg_nodup.filter _)
    fun i h₁ h₂ => by
      simp only [l₂, List.mem_filter, decide_eq_true_eq] at h₁ h₂
      exact h₁.2 h₂.2
  let D' : CellDatum k H ι X Y :=
    { D with
      lneg := l₁ ++ l₂
      lneg_nodup := hnd
      mem_lneg_iff := fun i => (hmem i).trans (D.mem_lneg_iff i)
      cell := hF ▸ F.isDenseBasicOpenImmersion_bigCellMap b (l₁ ++ l₂) D.lpos hnd D.lpos_nodup
        (fun i => by rw [hmem, D.mem_lneg_iff, hb]) hb }
  have : D'.P.IsReduced := ‹D.P.IsReduced›
  have hinj : Function.Injective (D.lowerPt a * D.borelPt t a).toAlgHom := by
    let t₀ := (MvPolynomial.C (σ := ι) (R := AddMonoidAlgebra k X)).toMonoidHom.comp
      (AddMonoidAlgebra.of k X)
    have ht₀ : (cellEval (k := k) t a : _ →* L).comp t₀ = t := MonoidHom.ext fun x =>
      (cellEval_C t a _).trans (by simp)
    have h1 : (cellEval t a).comp (D.flagPt t₀ MvPolynomial.X).toAlgHom =
        (D.flagPt t a).toAlgHom := by
      rw [← Points.toAlgHom_pointsMap, D.map_flagPt, ht₀]
      simp only [cellEval_X]
    have h2 := D.cellEval_injective (t := t) (a := a) (D.flagPt t₀ MvPolynomial.X).toAlgHom (by
      rw [h1]
      exact fun f f' hff => FaithfulSMul.algebraMap_injective H L (by rw [← ha, hff, ha]))
    rw [D.lowerPt_mul_borelPt, CellDatum.cellPt, toAlgHom_cellPoint]
    exact h2.comp D.cell.1
  exact CellDatum.exists_formallySmooth_chartRing_of_append (D := D') (F := F) (b := b) hF.symm hb
    hr hc hχ hi₀ hli (l₁ := l₁) (l₂ := l₂) rfl
    (fun i hi => of_decide_eq_true (List.mem_filter.1 hi).2)
    (fun i hi => of_decide_eq_true (List.mem_filter.1 hi).2) (t := t) (a := a) (g := D.lowerPt a)
    hinj ha hx i hi e he hΛ z hl h

end StatementNotions.GenusOne
