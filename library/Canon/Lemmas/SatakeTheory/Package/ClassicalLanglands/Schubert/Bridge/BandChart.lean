import Canon.ClassicalLanglands.ClosedSubfunctor
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Topology
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.AffineGrassmannian.QuotientIso
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.LatticePoint

/-!
# Closed subfunctors are closed sets of lattices

On the chart of the windows where a given Plücker coordinate does not vanish the lattices in a band
are matrices with the identity in the given columns.  Those that come from a point of a closed
subfunctor of `LG/L⁺G` are the zeros of an ideal of the ring of these matrices, so their Plücker
points form a closed set.

## Main definitions

* `Grassmannian.chartGenericMatrix`: the generic matrix of a chart.

## Main results

* `Grassmannian.isClosed_setOf_eval_coordinateMatrix`: equations on charts give closed cones.
* `HopfAlgebra.WeightRep.exists_ideal_chart`: the ideal of a closed subfunctor on a chart.
* `HopfAlgebra.WeightRep.isIndClosed_preimage`: closed subfunctors give ind-closed sets of loops.
-/

noncomputable section

open CategoryTheory PowerSeries

open AlgebraicGeometry (LoopGroup loopQuotient loopQuotientPoint IsClosedSubfunctor
  loopQuotientPoint_ground_eq_iff loopQuotientPoint_ground_surjective)

open scoped Matrix

universe u

namespace SatakePackage.Grassmannian

open _root_.Grassmannian

attribute [local instance] AffineVariety.zariskiTopology

variable {k : Type*} [Field k] {ι : Type*} {d : ℕ}

/-- Coordinates on a chart do not see scaling. -/
theorem coordinateMatrix_smul {c : k} (hc : c ≠ 0) (p : (Fin d → ι) → k) (J : Fin d → ι) :
    coordinateMatrix (c • p) J = coordinateMatrix p J := by
  ext a i
  simp only [coordinateMatrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_inv]
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hc, one_mul]

/-- The zeros of an equation on a chart, with the complement of the chart, form a closed set. -/
theorem isClosed_setOf_eval_coordinateMatrix (J : Fin d → ι) (f : MvPolynomial (Fin d × ι) k) :
    IsClosed {v : (Fin d → ι) → k |
      v J ≠ 0 → MvPolynomial.eval (fun q => coordinateMatrix v J q.1 q.2) f = 0} := by
  obtain ⟨m, G, hG⟩ : ∃ (m : ℕ) (G : MvPolynomial (Fin d → ι) k), ∀ v : (Fin d → ι) → k, v J ≠ 0 →
      MvPolynomial.eval v G =
        v J ^ m * MvPolynomial.eval (fun q => coordinateMatrix v J q.1 q.2) f := by
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨0, MvPolynomial.C c, fun v _ => by simp⟩
    | add p q hp hq =>
      obtain ⟨m, G, hG⟩ := hp
      obtain ⟨m', G', hG'⟩ := hq
      refine ⟨m + m', MvPolynomial.X J ^ m' * G + MvPolynomial.X J ^ m * G', fun v hv => ?_⟩
      simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X, hG v hv, hG' v hv]
      ring
    | mul_X p q hp =>
      obtain ⟨m, G, hG⟩ := hp
      refine ⟨m + 1, G * MvPolynomial.X (Function.update J q.1 q.2), fun v hv => ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, hG v hv, coordinateMatrix, Matrix.of_apply]
      field_simp
      ring
  convert AffineVariety.isClosed_setOf_eval_eq_zero (MvPolynomial.X J * G) using 1
  ext v
  rcases eq_or_ne (v J) 0 with hv | hv <;> simp [hv, hG v]

variable [DecidableEq ι]

/-- The coordinates of a subspace on a chart present it and are the identity in the columns of
the chart. -/
theorem Presents.coordinateMatrix_minors [Fintype ι] {M : Matrix (Fin d) ι k}
    {W : Submodule k (ι → k)} (h : Presents M W) {J : Fin d → ι} (hJ : minors M J ≠ 0) :
    Presents (coordinateMatrix (minors M) J) W ∧
      (coordinateMatrix (minors M) J).submatrix id J = 1 := by
  set G := M.submatrix id J
  have hG : IsUnit G.det := isUnit_iff_ne_zero.2 hJ
  have he : coordinateMatrix (minors M) J = G⁻¹ * M := by
    ext a i
    simp only [coordinateMatrix, Matrix.of_apply]
    rw [minors_update, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.inv_def,
      Matrix.smul_mul, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rfl
  have hid : (G⁻¹ * M).submatrix id J = 1 := by
    rw [Matrix.submatrix_mul _ _ id id J Function.bijective_id, Matrix.submatrix_id_id,
      Matrix.nonsing_inv_mul _ hG]
  rw [he]
  refine ⟨⟨⟨J, by rw [hid, Matrix.det_one]; exact isUnit_one⟩, h.eq_ker.trans ?_⟩, hid⟩
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  refine ⟨fun hv => by rw [hv, Matrix.mulVec_zero], fun hv => ?_⟩
  simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hG] using
    congrArg (G *ᵥ ·) hv

/-- The generic matrix with the identity in given columns. -/
def chartGenericMatrix (J : Fin d → ι) : Matrix (Fin d) ι (MvPolynomial (Fin d × ι) k) :=
  Matrix.of fun a i =>
    if J a = i then 1 else if ∃ b, J b = i then 0 else MvPolynomial.X (a, i)

/-- It has the identity in the given columns. -/
theorem chartGenericMatrix_submatrix {J : Fin d → ι} (hJ : Function.Injective J) :
    (chartGenericMatrix (k := k) J).submatrix id J = 1 := by
  ext a b
  rcases eq_or_ne a b with rfl | h
  · simp [chartGenericMatrix]
  · simp [chartGenericMatrix, h, hJ.ne h]

/-- Its value at a matrix with the identity in the given columns is that matrix. -/
theorem chartGenericMatrix_map {J : Fin d → ι} (hJ : Function.Injective J)
    {M : Matrix (Fin d) ι k} (hM : M.submatrix id J = 1) :
    (chartGenericMatrix (k := k) J).map (MvPolynomial.aeval fun q : Fin d × ι => M q.1 q.2) =
      M := by
  ext a i
  by_cases hi : ∃ b, J b = i
  · obtain ⟨b, rfl⟩ := hi
    have h := congrFun (congrFun hM a) b
    rcases eq_or_ne a b with rfl | hab
    · simpa [chartGenericMatrix] using h.symm
    · simpa [chartGenericMatrix, hab, hJ.ne hab] using h.symm
  · have ha : ¬J a = i := fun h => hi ⟨a, h⟩
    simp [chartGenericMatrix, hi, ha]

end SatakePackage.Grassmannian

namespace SatakePackage.HopfAlgebra.WeightRep

open _root_.HopfAlgebra

open SatakePackage

section Chart

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)

/-- The coordinates of the lattice of a point are its window, reordered. -/
theorem mem_bandCoords_pointLattice_iff {g : LoopGroup k H k} {N : ℕ}
    {v : ULift.{u} (Fin (2 * N)) × Fin n → k} :
    v ∈ DiscBand.bandCoords k N (pointLattice k⟦X⟧ V.c g.1.ofConv) ↔
      (fun p => v (ULift.up p.2, p.1)) ∈ LaurentSeries.bandWindow N (V.lattice g) := by
  have h : divPow (LaurentSeries k) (PowerSeries.X : k⟦X⟧) n N
      (BeilinsonDrinfeldGrassmannian.twistMap k n (DiscBand.monomials k N) v) =
      LaurentSeries.windowVec N (fun p => v (ULift.up p.2, p.1)) := by
    funext i
    have hmon : ∀ (r : k) (j : ℕ), algebraMap k⟦X⟧ (LaurentSeries k) (r • PowerSeries.X ^ j) =
        HahnSeries.single (j : ℤ) r := fun r j => by
      rw [PowerSeries.smul_eq_C_mul, map_mul,
        show algebraMap k⟦X⟧ (LaurentSeries k) ((PowerSeries.X : k⟦X⟧) ^ j) =
          HahnSeries.single (j : ℤ) (1 : k) from HahnSeries.ofPowerSeries_X_pow j,
        show algebraMap k⟦X⟧ (LaurentSeries k) (PowerSeries.C r) = HahnSeries.C r from
          HahnSeries.ofPowerSeries_C r,
        HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    refine (isUnit_algebraMap_pow (PowerSeries.X : k⟦X⟧) N).mul_left_cancel ?_
    rw [pow_mul_divPow,
      show algebraMap k⟦X⟧ (LaurentSeries k) ((PowerSeries.X : k⟦X⟧) ^ N) =
        HahnSeries.single (N : ℤ) (1 : k) from HahnSeries.ofPowerSeries_X_pow N,
      BeilinsonDrinfeldGrassmannian.twistMap_apply, map_sum]
    simp only [LaurentSeries.windowVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum,
      HahnSeries.single_mul_single, one_mul, DiscBand.monomials, hmon, add_sub_cancel]
    exact (Equiv.ulift.symm.sum_comp _).symm
  rw [show v ∈ DiscBand.bandCoords k N (pointLattice k⟦X⟧ V.c g.1.ofConv) ↔
      divPow (LaurentSeries k) (PowerSeries.X : k⟦X⟧) n N
        (BeilinsonDrinfeldGrassmannian.twistMap k n (DiscBand.monomials k N) v) ∈
          pointLattice k⟦X⟧ V.c g.1.ofConv from Iff.rfl, V.mem_pointLattice_iff, h]
  rfl

variable [IsAlgClosed k] [Algebra.Smooth k H]
  (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
  {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
  {W : Subfunctor (loopQuotient k H)}

include hgen hμ

/-- **A closed subfunctor on a chart.**  The matrices with the identity in given columns whose
kernel is the window of a loop in a closed subfunctor are the zeros of an ideal. -/
theorem exists_ideal_chart (hW : IsClosedSubfunctor W) {N d : ℕ}
    {J : Fin d → Fin n × Fin (2 * N)} (hJ : Function.Injective J) :
    ∃ 𝔞 : Ideal (MvPolynomial (Fin d × (Fin n × Fin (2 * N))) k),
      ∀ M : Matrix (Fin d) (Fin n × Fin (2 * N)) k, M.submatrix id J = 1 →
        ((∃ g, loopQuotientPoint k H (CommAlgCat.of k k) g ∈ W.obj (CommAlgCat.of k k) ∧
            LaurentSeries.InBand N (V.lattice g) ∧
            LaurentSeries.bandWindow N (V.lattice g) = LinearMap.ker M.mulVecLin) ↔
          ∀ f ∈ 𝔞, MvPolynomial.eval (fun q => M q.1 q.2) f = 0) := by
  obtain ⟨e, he⟩ := (V.matrixModel hgen hμ).exists_loopQuotient_iso
  let R := MvPolynomial (Fin d × (Fin n × Fin (2 * N))) k
  let σ : ULift.{u} (Fin (2 * N)) × Fin n ≃ Fin n × Fin (2 * N) :=
    (Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr Equiv.ulift)
  let A : Matrix (Fin d) (ULift.{u} (Fin (2 * N)) × Fin n) R :=
    (Grassmannian.chartGenericMatrix J).submatrix id σ
  have hA : A.submatrix id (σ.symm ∘ J) = 1 := by
    rw [← Grassmannian.chartGenericMatrix_submatrix (k := k) hJ]
    ext a b
    simp [A]
  obtain ⟨S, hS⟩ := Grassmannian.exists_rightInverse (M := A) (J := σ.symm ∘ J)
    (by rw [hA, Matrix.det_one]; exact isUnit_one)
  have : Module.Projective R
      ((ULift.{u} (Fin (2 * N)) × Fin n → R) ⧸ LinearMap.ker A.mulVecLin) :=
    .of_equiv (A.mulVecLin.quotKerEquivOfSurjective fun w =>
      ⟨S.mulVec w, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]⟩).symm
  obtain ⟨I, hI⟩ := DiscBand.exists_ideal_isBandCoords (R := R) (N := N) hμ V.isComatrix
    (LinearMap.ker A.mulVecLin)
  obtain ⟨Λ, hband, hfr, hadm, hcoords⟩ := (hI (R ⧸ I)).2 (by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker])
  let x : (V.matrixModel hgen hμ).latticeFunctor.obj (CommAlgCat.of k (R ⧸ I)) := ⟨Λ, hfr, hadm⟩
  let y := e.inv.app (CommAlgCat.of k (R ⧸ I)) (ULift.up x)
  obtain ⟨J₀, hJ₀⟩ := hW _ y
  refine ⟨J₀.comap (Ideal.Quotient.mk I), fun M hM => ?_⟩
  let φ : R →ₐ[k] k := MvPolynomial.aeval fun q => M q.1 q.2
  let : Algebra R k := φ.toRingHom.toAlgebra
  have : IsScalarTower k R k := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have hφ : ∀ f : R, φ f = MvPolynomial.eval (fun q => M q.1 q.2) f := fun f => rfl
  have hext : Grassmannian.extendSubmodule k (LinearMap.ker A.mulVecLin) =
      LinearMap.ker (M.submatrix id σ).mulVecLin := by
    rw [Grassmannian.extendSubmodule_ker hS]
    congr 2
    rw [← Matrix.submatrix_map]
    exact congrArg (fun B : Matrix _ _ k => B.submatrix id σ)
      (Grassmannian.chartGenericMatrix_map hJ hM)
  have hwin : ∀ g, DiscBand.bandCoords k N (pointLattice k⟦X⟧ V.c g.1.ofConv) =
        LinearMap.ker (M.submatrix id σ).mulVecLin ↔
      LaurentSeries.bandWindow N (V.lattice g) = LinearMap.ker M.mulVecLin := by
    intro g
    simp only [SetLike.ext_iff, V.mem_bandCoords_pointLattice_iff, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, Matrix.submatrix_mulVec_equiv, Function.comp_id]
    refine ⟨fun h w => ?_, fun h v => h _⟩
    have h' := h (w ∘ σ)
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h'
  -- the point over the quotient at a zero of `I`
  have key : ∀ hle : ∀ a ∈ I, φ a = 0,
      let ψ : CommAlgCat.of k (R ⧸ I) ⟶ CommAlgCat.of k k :=
        CommAlgCat.ofHom (Ideal.Quotient.liftₐ I φ hle)
      InBand (PowerSeries.X : k⟦X⟧) N ((V.matrixModel hgen hμ).latticeFunctor.map ψ x).1 ∧
        DiscBand.bandCoords k N ((V.matrixModel hgen hμ).latticeFunctor.map ψ x).1 =
          LinearMap.ker (M.submatrix id σ).mulVecLin ∧
        ∀ g, (loopQuotient k H).map ψ y = loopQuotientPoint k H (CommAlgCat.of k k) g ↔
          ((V.matrixModel hgen hμ).latticeFunctor.map ψ x).1 =
            pointLattice k⟦X⟧ V.c g.1.ofConv := by
    intro hle ψ
    refine ⟨(V.matrixModel hgen hμ).inBand_map ψ hband, ?_, fun g => ?_⟩
    · let : Algebra (R ⧸ I) k := ψ.hom.toRingHom.toAlgebra
      have : IsScalarTower k (R ⧸ I) k := .of_algebraMap_eq fun c => (ψ.hom.commutes c).symm
      have : IsScalarTower R (R ⧸ I) k := .of_algebraMap_eq fun r => rfl
      rw [← hext, ← Grassmannian.extendSubmodule_extendSubmodule (B := R ⧸ I) k
        (LinearMap.ker A.mulVecLin), ← hcoords, ← DiscBand.bandCoords_mapLattice (k := k) hband]
      rfl
    · have hy : e.hom.app (CommAlgCat.of k k) ((loopQuotient k H).map ψ y) =
          ULift.up ((V.matrixModel hgen hμ).latticeFunctor.map ψ x) := by
        refine (NatTrans.naturality_apply e.hom ψ y).trans
          ((congrArg _ (?_ : e.hom.app _ y = ULift.up x)).trans rfl)
        exact (e.app _).toEquiv.apply_symm_apply _
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h, he] at hy
        exact (congrArg (fun z => z.down.1) hy).symm
      · refine (e.app (CommAlgCat.of k k)).toEquiv.injective ?_
        refine hy.trans ((congrArg ULift.up (Subtype.ext ?_)).trans (he _ g).symm)
        exact h
  constructor
  · rintro ⟨g, hgW, hgb, hgw⟩ f hf
    have hband' := V.inBand_pointLattice_iff.2 hgb
    have hle : ∀ a ∈ I, φ a = 0 := fun a ha => (hI k).1 ⟨_, hband',
      isFrameLattice_pointLattice V.isComatrix _, isAdmissible_pointLattice V.isComatrix _,
      ((hwin g).2 hgw).trans hext.symm⟩ ha
    obtain ⟨hb, hc, hiff⟩ := key hle
    have hmap := (hJ₀ _ _).1 ((hiff g).2
      (DiscBand.bandCoords_injective hb hband' (hc.trans ((hwin g).2 hgw).symm)) ▸ hgW) _ hf
    exact (hφ f).symm.trans hmap
  · intro hf
    have hle : ∀ a ∈ I, φ a = 0 := fun a ha => (hφ a).trans (hf a (by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
      exact J₀.zero_mem))
    obtain ⟨hb, hc, hiff⟩ := key hle
    have hmem := (hJ₀ _ (CommAlgCat.ofHom (Ideal.Quotient.liftₐ I φ hle))).2 fun a ha => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact (hφ r).trans (hf r ha)
    obtain ⟨g, hg⟩ := loopQuotientPoint_ground_surjective
      ((loopQuotient k H).map (CommAlgCat.ofHom (Ideal.Quotient.liftₐ I φ hle)) y)
    have heq := (hiff g).1 hg.symm
    rw [heq] at hb hc
    exact ⟨g, hg ▸ hmem, V.inBand_pointLattice_iff.1 hb, (hwin g).1 hc⟩

end Chart

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

open _root_.LaurentSeries (windowFamily mem_windowFamily_iff window_injective isClosed_windowFamily)

open _root_.Grassmannian (coordinateMatrix)

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n) [Finite ι] [D.P.IsReduced]
  [Module.Finite ℤ X]

/-- **A closed subfunctor of `LG/L⁺G` gives an ind-closed set of loops.** -/
theorem isIndClosed_preimage (b : D.P.Base)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    {W : Subfunctor (loopQuotient k H)} (hW : IsClosedSubfunctor W) :
    V.IsIndClosed
      {g | loopQuotientPoint k H (CommAlgCat.of k k) g ∈ W.obj (CommAlgCat.of k k)} := by
  refine ⟨fun g hg c hc => ?_, fun N₀ e => ⟨N₀, e, fun g hg => hg.2, fun N d hN hd _ => ?_⟩⟩
  · rw [Set.mem_ofPred_eq,
      ← (loopQuotientPoint_ground_eq_iff (g := g) (g' := g * c)).2 (by simpa using hc)]
    exact hg
  choose 𝔞 h𝔞 using fun (J : Fin d → Fin n × Fin (2 * N)) (hJ : Function.Injective J) =>
    V.exists_ideal_chart hgen hμ hW hJ
  let C : Set ((Fin d → Fin n × Fin (2 * N)) → k) := {v | ∀ J hJ, ∀ f ∈ 𝔞 J hJ,
    v J ≠ 0 → MvPolynomial.eval (fun q => coordinateMatrix v J q.1 q.2) f = 0}
  have hCc : IsClosed C := by
    simp only [C, Set.ofPred_forall]
    exact isClosed_iInter fun J => isClosed_iInter fun _ => isClosed_iInter fun f =>
      isClosed_iInter fun _ => Grassmannian.isClosed_setOf_eval_coordinateMatrix J f
  have hC : AffineVariety.IsCone C := fun c v hv J hJ f hf hne => by
    rw [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hne
    rw [Grassmannian.coordinateMatrix_smul hne.1]
    exact hv J hJ f hf hne.2
  convert (isClosed_windowFamily (k := k) n N N₀ d).inter
    (AffineVariety.isClosed_pointsOf hCc hC) using 1
  ext p
  constructor
  · rintro ⟨_, ⟨g, ⟨hg, hb⟩, rfl⟩, rfl⟩
    refine ⟨⟨_, V.window_mem_windowFamily b hN hd hb, rfl⟩, fun J hJ f hf hv => ?_⟩
    obtain ⟨M, hM⟩ := Grassmannian.exists_presents (V.finrank_of_mem_band b hN hd hb)
    obtain ⟨a, ha⟩ := Grassmannian.exists_rep_pluckerPoint hM
    rw [ha, Units.smul_def] at hv ⊢
    rw [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hv
    rw [Grassmannian.coordinateMatrix_smul a.ne_zero]
    obtain ⟨hM', hid⟩ := hM.coordinateMatrix_minors hv.2
    exact (h𝔞 J hJ _ hid).1 ⟨g, hg, hb.1.mono hN, hM'.eq_ker⟩ f hf
  · rintro ⟨⟨W', hW', rfl⟩, hp⟩
    obtain ⟨Λ, hΛ, -, rfl, hΛd⟩ := (mem_windowFamily_iff hN).1 hW'
    obtain ⟨M, hM⟩ := Grassmannian.exists_presents hΛd
    obtain ⟨a, ha⟩ := Grassmannian.exists_rep_pluckerPoint hM
    obtain ⟨J, hJ⟩ := hM.exists_isUnit_minor
    obtain ⟨hM', hid⟩ := hM.coordinateMatrix_minors hJ.ne_zero
    have hinj : Function.Injective J := fun c c' hcc => by
      by_contra hne
      have h := congrFun (congrFun hid c) c'
      rw [Matrix.submatrix_apply, ← hcc, Matrix.one_apply_ne hne] at h
      have h' := congrFun (congrFun hid c) c
      rw [Matrix.submatrix_apply, h, Matrix.one_apply_eq] at h'
      exact zero_ne_one h'
    obtain ⟨g, hg, hgb, hgw⟩ := (h𝔞 J hinj _ hid).2 fun f hf => by
      have h := hp J hinj f hf
      rw [ha, Units.smul_def, Grassmannian.coordinateMatrix_smul a.ne_zero] at h
      exact h (mul_ne_zero a.ne_zero hJ.ne_zero)
    have hΛg : V.lattice g = Λ :=
      window_injective hgb (hΛ.mono hN) (hgw.trans hM'.eq_ker.symm)
    have hdeg := V.finrank_window_lattice b hgb
    rw [hΛg, hΛd] at hdeg
    exact ⟨_, ⟨g, ⟨hg, hΛg ▸ hΛ, by linarith⟩, rfl⟩, by simp only [hΛg]⟩

end SatakePackage.HopfAlgebra.WeightRep

end
