import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi
import Canon.Lemmas.MainEquivalence.Slice.InexactWeights
import Canon.Lemmas.MainEquivalence.Slice.IrreducibleFrames
import Canon.Lemmas.MainEquivalence.Slice.LeviFamilies
import Canon.Lemmas.MainEquivalence.Slice.RegularForms
import Canon.Lemmas.MainEquivalence.Slice.SliceConditions
import Canon.Lemmas.MainEquivalence.Slice.TwistConstant
import Canon.MainEquivalence.SliceBundle

/-!
# Slices at local systems of maximal Levi subgroups

An irreducible local system of a maximal Levi subgroup `M` of a reductive group `G` has, after a
twist by a central form, forms of weights `1` and `-1` with values in the adjoint bundle of `G`
whose classes do not vanish.

## Main results

* `MainEquivalence.exists_sliceBundle`: the bundle with its connections.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG
  CurveField HopfAlgebra TensorProduct TrivSqZeroExt PositiveGradedBialgebra SatakeTheory.Parabolic
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection RationalPoint)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open SatakeTheory.MainEquivalence (curveGenus)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {F : Type u} [Field F] [Algebra k F]
  [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {E : C.toTwoChartCurve.CoordinateFields} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ) {d : Derivation k F F}
  (hd : ∀ a, d (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))

include hψ hd

/-- **An irreducible local system of a maximal Levi subgroup** has a slice bundle. -/
theorem exists_sliceBundle (hE : E.IsDual) (hX : 2 ≤ curveGenus X) (hH : IsReductive k H)
    {P : BorelTorus k H Λ} {α : Λ} (hα : α ∈ P.simpleRoots) {l : Λ →+ ℤ}
    (hl : P.IsFundamental α l) {n : ℕ} (V : WeightRep P.torus n)
    {σ : LocalSystemPoint X (leviGroup (innerAction P.torus) l)}
    (hσ : Function.Bijective (algebraMap k σ.toBunPoint.algebra)) (hσ' : σ.IsIrreducible) :
    ∃ (S : SliceBundle E ψ d V l) (W : Restriction C (leviBundle σ.toBunPoint)),
      Nonempty (TwoChartTorsor.Hom (Algebra.ofId k _) S.torsor W.family) := by
  have hM := isReductive_levi hH P l
  have hg : 2 ≤ genus k F := hψ.genus_eq_curveGenus ▸ hX
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have := Algebra.FinitePresentation.of_finiteType.1 this
  let π : H →ₐc[k] H ⧸ fixedIdeal (innerAction P.torus) l := Bialgebra.Quotient.mkBialgHom _
  -- the bundle over `k`, with its connection at a rational point
  let e : σ.toBunPoint.algebra →ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k _) hσ).symm
  obtain ⟨⟨⟨S, Q⟩, c₀⟩, m, hm⟩ := σ.exists_lift (CommAlgCat.ofHom e)
  obtain rfl : S = CommAlgCat.of k k :=
    IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) (CommAlgCat.ofHom e) m
  let W := SatakeTheory.CoarseFunctor.Presentation.restriction C σ.toBunPoint
  let W' := SatakeTheory.CoarseFunctor.Presentation.restriction C ⟨.of k k, Q⟩
  obtain ⟨K, hK⟩ := exists_isConnectionOf E W σ.connection
  obtain ⟨K', hK'⟩ := exists_isConnectionOf E W' c₀
  have hh := isHorizontal_hom hK hK' m
  let U : TwoChartTorsor (H ⧸ fixedIdeal (innerAction P.torus) l) C.toTwoChartCurve k := W'.family
  obtain ⟨p⟩ := TwoChartTorsor.nonempty_rationalPoint hM U hψ.injective
  obtain ⟨c, hc, -⟩ := existsUnique_isConnectionAt (D := d) (δ := K'.conn) U.P.isTorsor
    (x := p.eval) fun a ↦ by
      rw [p.eval_algebraMap, K'.isConnection.apply_algebraMap, p.eval_algebraMap]
      exact apply_baseDerivation hd a
  have hc₀ := hc.map_fst_eq_one U.P.isTorsor
  have hπ {g : Points k (H ⧸ fixedIdeal (innerAction P.torus) l) (DualNumber F)} {a : H}
      (ha : a ∈ fixedIdeal (innerAction P.torus) l) : pointHom (Points.comap π g) a = 0 :=
    subgroupPoints_vanish _ g ha
  -- the twist
  obtain ⟨y, f, hy, hf, hf'⟩ := exists_smul_mem_regularForms hd hE (by omega : genus k F ≠ 0)
  obtain ⟨a, ha⟩ := exists_twist_constant V (d := d) (l := l) hy
    (C := (V.mat (Points.comap π c)).map snd)
    (V.map_snd_mem_lieMatrices ((congrArg (Points.comap π) hc₀).trans (map_one _))) hf hf'
  obtain ⟨K₀, c₁, hc₁, hcc⟩ := exists_twist hψ hd hE K' p hc (adjointCoact_torusLie ..) hy
    (f := a • f) fun x ↦ by
      rw [smul_assoc]
      exact (regularForms x).smul_mem a (hf' x)
  have hct : c₁ = c * twistPoint (leviTorus P.torus l) l (a • f) :=
    eq_mul_of_snd (hc₁.map_fst_eq_one U.P.isTorsor) hc₀ (pointsMap_fst_twistPoint ..) fun b ↦ by
      rw [hcc, snd_twistPoint]
  have hmat : (V.mat (Points.comap π c₁)).map snd = (V.mat (Points.comap π c)).map snd +
      a • f • Matrix.diagonal fun i ↦ ((l (V.χ i) : ℤ) : F) := by
    ext i j
    refine (hcc (π (V.c i j))).trans (congrArg (_ + ·) ?_)
    rw [← snd_twistPoint, ← smul_assoc, ← map_snd_mat_twistPoint P.torus l V]
    rfl
  -- the induced bundle and its connections
  obtain ⟨N, e, s, he, hs, -, htop⟩ := exists_isSelfPairing_det_eq_one k H
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨T, ⟨r⟩⟩ := LanglandsSpectral.exists_familyAlong π hs he hμ htop U
  obtain ⟨K₁, -, -, hK₁⟩ := FamilyConnection.exists_along hμ r K₀
  have h₁ := hc₁.comp_along r.hom hK₁
  have hw {w : ℤ} (hw₀ : w ≠ 0) (hw : ∃ β ∈ P.roots, l β = w) :=
    exists_familyConnection_weight hψ hd hE hg V hK₁ p h₁ hw
      (fun Y hY ↦ (hmat ▸ ha w hw₀ Y hY).1) fun Y hY ↦ (hmat ▸ ha w hw₀ Y hY).2
  have hα := P.positiveRoots_subset hα.1
  have hα' : -α ∈ P.roots := by
    obtain ⟨ι, _, R, _, G, -⟩ := exists_leviDecomposition hH P l
    rwa [← G.range_root, R.neg_mem_range_root_iff, G.range_root]
  obtain ⟨K₂, c₂, h₂, hA, hA'⟩ := hw (w := 1) one_ne_zero ⟨α, hα, hl.2.1⟩
  obtain ⟨K₃, c₃, h₃, hB, hB'⟩ := hw (w := -1) (by simp) ⟨-α, hα', by rw [map_neg, hl.2.1]⟩
  have hS : IsSliceDatum V d l (Points.comap π c₁)
      ((V.mat c₂).map snd - (V.mat (Points.comap π c₁)).map snd)
      ((V.mat c₃).map snd - (V.mat (Points.comap π c₁)).map snd) := by
    refine isSliceDatum_of_forall_ne V (h₁.map_fst_eq_one T.P.isTorsor) (fun a ha ↦ hπ ha)
      (fun m hm x hx ↦ attractorIdeal_le_fixedIdeal_of_gauge (c := c) (f := a • f)
        (fun g hg ↦ ?_) hm (hct ▸ hx))
      (fun w hw Y hY ↦ (hmat ▸ ha w hw Y hY).1) hA hA' hB hB'
    have h := injective_of_gauge hψ hE hσ' hK hh p hc
      (isParabolic_attractor hM (leviBorelTorus hH P l) x) fun a ha ↦
        hg a (Ideal.Quotient.eq_zero_iff_mem.1 ha)
    exact (Submodule.eq_bot_iff _).2 fun a ha ↦
      h ((Ideal.Quotient.eq_zero_iff_mem.2 ha).trans (map_zero _).symm)
  obtain ⟨W₁, hW⟩ := exists_hom_leviBundle hσ (W.hom W' m.toBunHom) r
  let i (s : SignType) : FamilyConnection E T × Points k H (DualNumber F) :=
    SignType.rec (K₁, Points.comap π c₁) (K₃, c₃) (K₂, c₂) s
  exact ⟨⟨U, T, r, fun s ↦ (i s).1, p, fun s ↦ (i s).2, fun s ↦ by
    cases s <;> assumption, hS⟩, W₁, hW⟩

end MainEquivalence

end
