import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.MainEquivalence.Connected.AdjointDuality
import Canon.Lemmas.MainEquivalence.Connected.EquationRank
import Canon.Lemmas.MainEquivalence.Connected.FamilySolutions
import Canon.Lemmas.MainEquivalence.Connected.FreeNearPoints
import Canon.Lemmas.MainEquivalence.Connected.GeneralMembers
import Canon.Lemmas.MainEquivalence.Connected.Genus
import Canon.Lemmas.MainEquivalence.Connected.LinearFamily
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Pullback

/-!
# Connections on the members of a versal family

On a curve of genus at least two, consider a versal family of torsors under a semisimple group over
a smooth domain. The obstructions to connections vanish on the general member, and on special ones
their number is less than the height. So the connections on the members, which are the solutions of
a system of linear equations over the parameters, form one irreducible family.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.IsVersalFamily.exists_family_connection`
* `ClassicalLanglands.BunG.TwoChartTorsor.IsVersalFamily.nonempty_familyConnection`
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open SatakeTheory.CoarseFunctor (exists_comp_eq_of_formallySmooth)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

section Smooth

variable {k H R R' K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [Field K] [Algebra k K]
  {T₀ : TwoChartTorsor H C R} {T : TwoChartTorsor H C R'} {f : R →ₐ[k] R'}

/-- A family whose parameters are smooth over those of a versal family is versal. -/
theorem IsVersalFamily.of_formallySmooth (hT₀ : T₀.IsVersalFamily) (h : Hom f T₀ T)
    (hf : f.toRingHom.FormallySmooth) : T.IsVersalFamily := by
  intro K _ _ x D φ E q
  obtain ⟨x₀, φ₀, hx₀, hφ₀⟩ := hT₀ _ D (φ.comp h) E q
  obtain ⟨x', hx', rfl⟩ := exists_comp_eq_of_formallySmooth hf (p := TrivSqZeroExt.fstHom k K K)
    (fun y ↦ ⟨.inl y, rfl⟩) ⟨2, TrivSqZeroExt.kerIdeal_sq K K⟩ x₀ x hx₀
  obtain ⟨φ', ⟨h₀, h₁, h₂⟩, -⟩ := h.existsUnique_factor (χ := x')
    (fun r ↦ (DFunLike.congr_fun hx' r).symm) φ₀
  refine ⟨x', φ', rfl, congrArg Hom.maps
    ((h.existsUnique_factor (fun _ ↦ rfl) (φ.comp h)).unique ?_ ⟨rfl, rfl, rfl⟩)⟩
  simp only [Hom.maps, Prod.mk.injEq] at hφ₀
  exact ⟨(congrArg q.map₀.comp h₀).trans hφ₀.1, (congrArg q.map₁.comp h₁).trans hφ₀.2.1,
    (congrArg q.map.comp h₂).trans hφ₀.2.2⟩

end Smooth

variable {k H R K F₀ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (PointDerivation k H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
  {y₀ : C.toTwoChartCurve.A₀} {y₁ : C.toTwoChartCurve.A₁} [CommRing R] [Algebra k R]
  [Algebra.Smooth k R] {T₀ : TwoChartTorsor H C.toTwoChartCurve R} [Field F₀] [Algebra k F₀]
  [Algebra C.toTwoChartCurve.A F₀] [IsScalarTower k C.toTwoChartCurve.A F₀]
  [IsFractionRing C.toTwoChartCurve.A F₀] [Field K] [IsAlgClosed K] [Algebra k K] {f : R →ₐ[k] K}
  {T : TwoChartTorsor H C.toTwoChartCurve K} {d : ℕ} {e : Basis (Fin d) k (adjointComodule k H)}

/-- **Obstructions to connections** vanish on the members of a versal family which are not special
enough. -/
theorem IsVersalFamily.finrank_coker_eq_zero (hG : HopfAlgebra.IsReductive k H)
    (hg : 2 ≤ genus k F₀) (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hT₀ : T₀.IsVersalFamily)
    (h : Hom f T₀ T) (hf : (RingHom.ker f).height ≤ finrank K
      (T.P.rows (adjointCoeff e) ⧸ LinearMap.range (T.scaledCech (adjointCoeff e) E.g))) :
    finrank K (T.P.rows (adjointCoeff e) ⧸
      LinearMap.range (T.scaledCech (adjointCoeff e) E.g)) = 0 := by
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  have := C.toTwoChartCurve.isDomain (K := K)
  let F := FractionRing (K ⊗[k] C.toTwoChartCurve.A)
  let ψ : K ⊗[k] C.toTwoChartCurve.A →ₐ[K] F := IsScalarTower.toAlgHom K _ F
  have hψ : TwoChartCurve.IsFunctionField ψ := ⟨IsFractionRing.injective _ _, fun z ↦ by
    obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (K ⊗[k] C.toTwoChartCurve.A) z
    exact ⟨a, b, h.symm⟩⟩
  have := hψ.isCurveField
  have hdet := hG.det_coeff_adjointComodule e
  rw [finrank_coker_scaledCech (T := T) hψ hdet hy₀ hy₁] at hf ⊢
  rw [hT₀.H0_eq_bot h hψ hdet (by rwa [hψ.genus_eq F₀]) hf, finrank_bot]

variable [IsDomain R]

/-- The connections on the members of a versal family form one irreducible family, if the equations
have a basis. -/
theorem IsVersalFamily.exists_family_connection_of_basis (hG : HopfAlgebra.IsReductive k H)
    (hg : 2 ≤ genus k F₀) (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hT₀ : T₀.IsVersalFamily)
    {a p : ℕ} {φ : (Fin a → R) →ₗ[R] T₀.P.rows (adjointCoeff e)}
    (hφ : Function.Surjective ((T₀.scaledCech (adjointCoeff e) E.g).coprod φ))
    (A : AdjustedConnections E T₀ (FDComod.coact_basis (adjointComodule k H) e) φ)
    (w : Basis (Fin p) R (LinearMap.ker ((T₀.scaledCech (adjointCoeff e) E.g).coprod φ)))
    {ι : Type*} [Nonempty ι] {z : ι → R →ₐ[k] k} {T : ι → TwoChartTorsor H C.toTwoChartCurve k}
    (h : ∀ i, Hom (z i) T₀ (T i)) (c : ∀ i, FamilyConnection E (T i)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (_ : Algebra.FiniteType k B)
      (T' : TwoChartTorsor H C.toTwoChartCurve B) (c' : FamilyConnection E T') (b : ι → B →ₐ[k] k)
      (m : ∀ i, Hom (b i) T' (T i)), ∀ i, (m i).IsHorizontal c' (c i) := by
  choose x hx hxc using fun i ↦ A.exists_solution (w := w) hφ (h i) (c i)
  let M : Matrix (Fin a) (Fin p) R := .of fun i j ↦ (w j).1.2 i
  let I : Ideal (MvPolynomial (Fin p) R) := .span (Set.range fun i ↦
    ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j - MvPolynomial.C (A.shift i))
  -- the points of the space of solutions
  let v (i : ι) : MvPolynomial (Fin p) R →ₐ[k] k := MvPolynomial.aevalTower (z i) (x i)
  have hI (i : ι) : I ≤ RingHom.ker (v i) := Ideal.span_le.2 (by
    rintro _ ⟨l, rfl⟩
    simp [v, M, RingHom.mem_ker, hx i l])
  have hone := Algebra.FiniteType.subsingleton_minimalPrimes.{u, u, u} k (A := M) (s := A.shift)
    fun Q hQ ↦ by
      have := hQ.isPrime
      let q := Q.comap (MvPolynomial.C : R →+* MvPolynomial (Fin p) R)
      let L := AlgebraicClosure (FractionRing (R ⧸ q))
      let f : R →ₐ[k] L := (IsScalarTower.toAlgHom k (R ⧸ q) L).comp (Ideal.Quotient.mkₐ k q)
      have hinj : Function.Injective (algebraMap (R ⧸ q) L) := by
        rw [IsScalarTower.algebraMap_eq (R ⧸ q) (FractionRing (R ⧸ q)) L]
        exact (algebraMap (FractionRing (R ⧸ q)) L).injective.comp (IsFractionRing.injective _ _)
      refine ⟨L, inferInstance, f, ?_, fun hle ↦ ?_⟩
      · ext r
        rw [RingHom.mem_ker]
        refine (map_eq_zero_iff _ hinj).trans ?_
        exact Ideal.Quotient.eq_zero_iff_mem
      · obtain ⟨T', ⟨g⟩⟩ := T₀.exists_hom f
        have hr := rank_add_finrank_coker (FDComod.isComatrix_coeff (adjointComodule k H)
          e).transpose_antipode hφ w g
        have h0 := hT₀.finrank_coker_eq_zero (F₀ := F₀) (e := e) hG hg hy₀ hy₁ g (by
          refine (ENat.add_le_add_iff_right (ENat.natCast_ne_top (M.map f).rank)).1
            (hle.trans_eq ?_)
          rw [add_comm]
          exact_mod_cast hr.symm)
        rw [h0, add_zero] at hr
        exact hr
  have (i : ι) : (RingHom.ker (v i)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le (hI i₀)
  have := hQ.isPrime
  have hv (i : ι) : Q ≤ RingHom.ker (v i) := by
    obtain ⟨Q', hQ', h'⟩ := Ideal.exists_minimalPrimes_le (hI i)
    exact hone.1 hQ hQ' ▸ h'
  let B := MvPolynomial (Fin p) R ⧸ Q
  obtain ⟨T', ⟨g⟩⟩ := T₀.exists_hom (IsScalarTower.toAlgHom k R B)
  let x' (j : Fin p) : B := Ideal.Quotient.mk Q (MvPolynomial.X j)
  obtain ⟨c', hc'⟩ := A.exists_isCombination (w := w) g (x := x') fun i ↦ by
    have h' := Ideal.Quotient.eq_zero_iff_mem.2 (hQ.1.2 (Ideal.subset_span ⟨i, rfl⟩))
    rw [map_sub, map_sum, sub_eq_zero] at h'
    simp only [map_mul] at h'
    exact h'
  let b (i : ι) : B →ₐ[k] k := Ideal.Quotient.liftₐ Q (v i) (hv i)
  choose m hm hm' using fun i ↦ g.existsUnique_factor (χ := b i) (χ' := z i) (fun r ↦
    (MvPolynomial.aevalTower_C (z i) (x i) r).symm) (h i)
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, T', c', b, m, fun i ↦ ?_⟩
  refine hc'.isHorizontal (m i) ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · have hb (j) : (b i ∘ x') j = x i j := MvPolynomial.aevalTower_X (z i) (x i) j
    simp only [hb]
    have h₀ (y) : ((m i).comp g).map₀ y = (h i).map₀ y := DFunLike.congr_fun (hm i).1 y
    simp only [h₀]
    exact (hxc i).apply₀ y
  · have hb (j) : (b i ∘ x') j = x i j := MvPolynomial.aevalTower_X (z i) (x i) j
    simp only [hb]
    have h₁ (y) : ((m i).comp g).map₁ y = (h i).map₁ y := DFunLike.congr_fun (hm i).2.1 y
    simp only [h₁]
    exact (hxc i).apply₁ y

/-- **The connections on the members of a versal family** over a smooth domain form one irreducible
family. -/
theorem IsVersalFamily.exists_family_connection (hG : HopfAlgebra.IsReductive k H)
    (hg : 2 ≤ genus k F₀) (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hT₀ : T₀.IsVersalFamily)
    {z : Fin 2 → R →ₐ[k] k} {T : Fin 2 → TwoChartTorsor H C.toTwoChartCurve k}
    (h : ∀ i, Hom (z i) T₀ (T i)) (c : ∀ i, FamilyConnection E (T i)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (_ : Algebra.FiniteType k B)
      (T' : TwoChartTorsor H C.toTwoChartCurve B) (c' : FamilyConnection E T')
      (b : Fin 2 → B →ₐ[k] k) (m : ∀ i, Hom (b i) T' (T i)), ∀ i, (m i).IsHorizontal c' (c i) := by
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  have := hG.1
  let e := finBasis k (adjointComodule k H)
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨a, φ, hφ, _, _⟩ := T₀.exists_scaledCech_model E.g hc
  obtain ⟨A⟩ := nonempty_adjustedConnections (hb := FDComod.coact_basis (adjointComodule k H) e)
    E hμ hφ
  obtain ⟨r, hr₀, hr₁, _⟩ := Module.exists_free_localization_pair
    (LinearMap.ker ((T₀.scaledCech _ E.g).coprod φ)) (z 0) (z 1)
  let R₁ := Localization.Away r
  obtain ⟨T₁, ⟨h₁⟩⟩ := T₀.exists_hom (IsScalarTower.toAlgHom k R R₁)
  obtain ⟨A₁, -⟩ := A.exists_baseChange h₁
  obtain ⟨eK, -⟩ := h₁.exists_scaledKerEquiv hc hφ
  have : Module.Free R₁ _ := .of_equiv ((LocalizedModule.equivTensorProduct (.powers r) _).trans eK)
  have : Module.Finite R₁ _ := .equiv eK
  have : IsDomain R₁ := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h ↦ hr₀ (by rw [h, map_zero]))
  have : Algebra.Smooth R R₁ := .of_isLocalization_Away r
  have : Algebra.Smooth k R₁ := .comp k R R₁
  have hr (i : Fin 2) : z i r ≠ 0 := by
    fin_cases i
    exacts [hr₀, hr₁]
  let z₁ (i : Fin 2) : R₁ →ₐ[k] k := IsLocalization.liftAlgHom (M := .powers r) (f := z i) <| by
    rintro ⟨_, n, rfl⟩
    simp [hr i]
  choose m hm using fun i ↦ (h₁.existsUnique_factor (χ := z₁ i) (fun x ↦ by
    simp [z₁]) (h i)).exists
  exact IsVersalFamily.exists_family_connection_of_basis (F₀ := F₀) hG hg hy₀ hy₁
    (hT₀.of_formallySmooth h₁ (RingHom.formallySmooth_algebraMap.2 inferInstance))
    (h₁.surjective_scaledCech_coprod hc hφ) A₁ (finBasis R₁ _) m c

/-- **The general member** of a versal family has a connection. -/
theorem IsVersalFamily.nonempty_familyConnection (hG : HopfAlgebra.IsReductive k H)
    (hg : 2 ≤ genus k F₀) (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hT₀ : T₀.IsVersalFamily)
    (hf : Function.Injective f) (h : Hom f T₀ T) : Nonempty (FamilyConnection E T) := by
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  have := hG.1
  let e := finBasis k (adjointComodule k H)
  obtain ⟨a, φ, hφ, -⟩ := T.exists_scaledCech_model E.g
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  let N := LinearMap.range (T.scaledCech (adjointCoeff e) E.g)
  have : Module.Finite K (T.P.rows (adjointCoeff e) ⧸ N) := .of_surjective (N.mkQ ∘ₗ φ) fun y ↦ by
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    obtain ⟨⟨v, x⟩, rfl⟩ := hφ y
    refine ⟨x, ((Submodule.Quotient.eq N).2 ?_).symm⟩
    simpa using ⟨v, rfl⟩
  have h0 := hT₀.finrank_coker_eq_zero (F₀ := F₀) (e := e) hG hg hy₀ hy₁ h (by
    rw [(RingHom.injective_iff_ker_eq_bot f).1 hf, Ideal.height_bot]
    exact zero_le)
  have hN : N = ⊤ := Submodule.Quotient.subsingleton_iff.1 (finrank_zero_iff.1 h0)
  obtain ⟨A⟩ := nonempty_adjustedConnections (hb := FDComod.coact_basis (adjointComodule k H) e)
    E hμ (ψ := (0 : (Fin 0 → K) →ₗ[K] _)) fun y ↦ by
      obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 hN y
      exact ⟨(v, 0), by simpa using hv⟩
  have hA : A.res₀ = A.res₁ := by simpa using A.res₀_eq
  exact ⟨⟨A.conn₀, A.conn₁, A.res₁, A.isConnection₀, A.isConnection₁, A.isConnection_res₁,
    hA ▸ A.isRestriction₀, A.isRestriction₁⟩⟩

end ClassicalLanglands.BunG.TwoChartTorsor

end
