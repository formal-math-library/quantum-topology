import Canon.Lemmas.MainEquivalence.Atlas.RootElements
import Canon.Lemmas.MainEquivalence.DeepBundles.BorelCoordinates
import Canon.Lemmas.MainEquivalence.DeepBundles.DeepDegrees
import Canon.Lemmas.MainEquivalence.Parabolic.SourceDegree
import Canon.Lemmas.MainEquivalence.Reducible.BorelDegree

/-!
# Borel degrees from the degrees of rational points

A rational point of a bundle on a curve may become regular at each place after a translation by a
point of a Borel subgroup. Then the bundle has a reduction to this subgroup, and the parts of the
translations in the torus give its degrees.

## Main results

* `HopfAlgebra.BorelTorus.comap_retraction_eq`: the parts in the torus of corresponding points of
  two Borel subgroups.
* `HopfAlgebra.CellDatum.hasBorelDegree_of_degreePart`: the degrees of rational points are Borel
  degrees.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory AlgebraicGeometry AlgebraicSet CurveField ClassicalLanglands
open ClassicalLanglands.BunG HopfAlgebra.BorelTorus LanglandsSpectral MainEquivalence
open PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.BunG.TwoChartTorsor (RationalPoint)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace HopfAlgebra

section Torus

variable {k H L Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {ρ : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hρ : ∀ f, P.productHom (ρ f) = f ⊗ₜ[k] 1)

include hρ

/-- The retraction of a Borel subgroup onto its torus. -/
theorem BorelTorus.torusRestriction_retraction (f : AddMonoidAlgebra k Λ) :
    P.torusRestriction (ρ f) = f :=
  DFunLike.congr_fun (algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans
    ((torusInclusion_borelProjection hρ).trans algHomEquivSpec_id.symm))) f

/-- A character of a Borel subgroup is the restriction of a function of weight zero. -/
theorem BorelTorus.exists_mem_grading_zero (χ : Λ) : ∃ a ∈ (innerAction P.torus).grading 0,
    Ideal.Quotient.mk P.borel a = ρ (AddMonoidAlgebra.single χ 1) := by
  have hg := (AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) χ).map ρ
  have hc := comatrix_mem_grading (φ := P.torusRestriction) (n := 1)
    (c := fun _ _ ↦ ρ (AddMonoidAlgebra.single χ 1)) (χ := fun _ ↦ χ)
    ⟨fun i j ↦ by simp [hg.comul_eq_tmul_self], fun i j ↦ by simp [Subsingleton.elim i j]⟩
    (fun i j ↦ by rw [torusRestriction_retraction hρ, if_pos (Subsingleton.elim i j)]) 0 0
  rw [sub_self] at hc
  exact exists_mem_grading_of_surjective (φ := P.torus)
    (c := Bialgebra.Quotient.mkBialgHom (R := k) P.borel) Ideal.Quotient.mk_surjective rfl hc

variable [CharZero k] [CommRing L] [HopfAlgebra k L] [Algebra.FiniteType k L]
  [ConnectedSpace (PrimeSpectrum L)] {P' : BorelTorus k L Λ} {φ : H →ₐc[k] L}
  {ρ' : AddMonoidAlgebra k Λ →ₐc[k] L ⧸ P'.borel}

/-- **The parts in the torus** of corresponding points of Borel subgroups of two groups. -/
theorem BorelTorus.comap_retraction_eq (hL : IsReductive k L)
    (hφ : ∀ a, P'.torus (φ a) = P.torus a) (hρ' : ∀ f, P'.productHom (ρ' f) = f ⊗ₜ[k] 1)
    {R : Type u} [CommRing R] [Algebra k R] {g : Points k (H ⧸ P.borel) R}
    {g' : Points k (L ⧸ P'.borel) R}
    (h : Points.comap φ (subgroupPoints P'.borel g') = subgroupPoints P.borel g) :
    Points.comap ρ' g' = Points.comap ρ g := by
  obtain ⟨l, hl⟩ := exists_isContraction_borel hL hρ'
  refine Points.toAlgHom_injective (algHom_ext_single fun χ ↦ ?_)
  obtain ⟨a, ha, hχ⟩ := exists_mem_grading_zero hρ χ
  have h₁ : φ a ∈ (innerAction P'.torus).grading 0 := map_mem_grading (s := .id Λ)
    (by rw [AddMonoidAlgebra.mapDomainBialgHom_id]; exact DFunLike.ext _ _ hφ) ha
  have h₂ : Ideal.Quotient.mk P'.borel (φ a) ∈ (innerAction P'.torusRestriction).grading 0 :=
    map_mem_grading (s := .id Λ) (c := Bialgebra.Quotient.mkBialgHom (R := k) P'.borel)
      (by rw [AddMonoidAlgebra.mapDomainBialgHom_id]; rfl) h₁
  have h₃ : Ideal.Quotient.mk P'.borel (φ a) = ρ' (AddMonoidAlgebra.single χ 1) :=
    (hl.apply_apply_of_eq_zero (map_zero l) h₂).symm.trans (congrArg ρ' ((hφ a).trans
      ((congrArg P.torusRestriction hχ).trans (torusRestriction_retraction hρ _))))
  change pointHom g' (ρ' (AddMonoidAlgebra.single χ 1)) =
    pointHom g (ρ (AddMonoidAlgebra.single χ 1))
  rw [← h₃, ← hχ]
  exact DFunLike.congr_fun (congrArg pointHom h) a

end Torus

namespace CellDatum

variable {k H L Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base}
  (hH : IsReductive k H) {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
  (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})

include hH hD hb

/-- The root elements of positive roots are points of the unipotent radical. -/
theorem rootSubgroup_le_radical {R : Type u} [CommRing R] [Algebra k R] :
    D.rootSubgroup {i | b.IsPos i} ≤ (subgroupPoints (R := R) P.radical).range := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨i, hi, r, rfl⟩
  exact exists_subgroupPoints_eq P.radical fun a ha ↦ (congrArg (Polynomial.aeval r)
    ((hD ▸ D.isRootHom i).apply_eq_zero_of_mem_radical hH (hb.ge ⟨i, hi, rfl⟩) ha)).trans
      (map_zero _)

variable [Field F] [Algebra k F] [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)

include hψ

/-- **Bundles with the degrees of rational points have these Borel degrees.** -/
theorem hasBorelDegree_of_degreePart [Algebra.FiniteType k H] [CommRing L] [HopfAlgebra k L]
    [Algebra.FinitePresentation k L] [ConnectedSpace (PrimeSpectrum L)] (hL : IsReductive k L)
    {φ : H →ₐc[k] L} {P' : BorelTorus k L Λ} (hφ : ∀ a, P'.torus (φ a) = P.torus a)
    (hB : P'.borel ≤ P.borel.map φ) {E : BunPoint X P'.ambientGroup} {d : Λ →+ ℤ}
    (hd : D.degreePart b φ C ψ {d} E) : HasBorelDegree P' E d := by
  classical
  obtain ⟨W, _, rfl, ⟨w, β, m, rfl, hm⟩, ⟨z⟩⟩ := hd
  obtain ⟨_, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction (P.productHom_injective (P.injective_torus_radical hH))
    hA
  have hinj := P'.productHom_injective (P'.injective_torus_radical hL)
  obtain ⟨_, hA', -⟩ := P'.exists_isPositiveGrading_radical hL
  obtain ⟨ρ', hρ'⟩ := P'.exists_torusRetraction hinj hA'
  -- the points of the Borel subgroup and their parts in the torus
  have key (x) : ∃ p : Points k (L ⧸ P'.borel) F, subgroupPoints P'.borel p = m x ∧
      Points.comap ρ' p = torusPoint (AlgHom.id k _) (β.torus x) := by
    obtain ⟨n, hn⟩ := rootSubgroup_le_radical hH hD hb (β.unipotent_mem x)
    let g : Points k (H ⧸ P.borel) F := Points.comap P.radicalRestriction n *
      torusPoint (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ) (β.torus x)
    have hg : subgroupPoints P.borel g = β.point x := by
      refine (map_mul (subgroupPoints P.borel) _ _).trans (congrArg₂ (· * ·) hn ?_)
      exact congrArg (fun τ : H →ₐc[k] AddMonoidAlgebra k Λ ↦
        torusPoint (τ : H →ₐ[k] AddMonoidAlgebra k Λ) (β.torus x)) hD.symm
    obtain ⟨p, hp⟩ := exists_subgroupPoints_eq P'.borel (g := m x) fun a ha ↦
      (Ideal.map_le_iff_le_comap (K := RingHom.ker (pointHom (m x)))).2 (fun b hb ↦
        (DFunLike.congr_fun (congrArg pointHom ((hm x).1.trans hg.symm)) b).trans
          (subgroupPoints_vanish P.borel g hb)) (hB ha)
    refine ⟨p, hp, (comap_retraction_eq hρ hL hφ hρ' (g := g) ?_).trans ?_⟩
    · rw [hp, hg, (hm x).1]
    · rw [map_mul, comap_radicalRestriction hρ, one_mul]
      exact Points.toAlgHom_injective (AlgHom.ext fun f ↦
        congrArg (AddMonoidAlgebra.lift k F Λ (β.torus x)) (torusRestriction_retraction hρ f))
  choose p hp hβ using key
  obtain ⟨U, r, t, -, ht⟩ := w.exists_familyAlong hψ
    (π := Bialgebra.Quotient.mkBialgHom (R := k) P'.borel) Ideal.Quotient.mk_surjective p
      fun x ↦ (congrArg (fun g ↦ (w.act g).IsRegularAt x) (hp x)).mpr (hm x).2
  have : Algebra.FiniteType k (AddMonoidAlgebra k Λ) :=
    .of_surjective (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) P.torus_surjective
  have : Algebra.FinitePresentation k (AddMonoidAlgebra k Λ) := .of_finiteType.1 inferInstance
  have : Algebra.FiniteType k (L ⧸ P'.borel) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FinitePresentation k (L ⧸ P'.borel) := .of_finiteType.1 inferInstance
  -- the reduction over the ground field
  obtain ⟨T, q₀, q₁, hT⟩ := exists_isRealisation_torsor W
  obtain ⟨B, s₀, s₁, hU⟩ := exists_isRealisation_torsor U
  obtain ⟨j, hj, hj', -⟩ := exists_equivariant_of_familyHomAlong hT hU
    (r := Bialgebra.Quotient.mkBialgHom (R := k) P'.borel) (f := AlgHom.id k k)
    ⟨⟨r.hom₀.toAlgHom, r.hom₀.coact_apply, fun b ↦ by simp [r.hom₀.map_algebraMap]⟩,
      ⟨r.hom₁.toAlgHom, r.hom₁.coact_apply, fun b ↦ by simp [r.hom₁.map_algebraMap]⟩,
      ⟨r.hom.toAlgHom, r.hom.coact_apply, fun b ↦ by simp [r.hom.map_algebraMap]⟩,
      r.comm₀, r.comm₁⟩
  have hid : X ◁ algHomEquivSpec (AlgHom.id k k) = 𝟙 _ := by
    rw [algHomEquivSpec_id, whiskerLeft_id]
  obtain ⟨T', t', h₁, h₂⟩ := SchemeTorsor.exists_induced_of_monHom (borelProjection ρ') B
  obtain ⟨d, hd⟩ := exists_hasFibreDegree_character T'
  have h : HasBorelDegree P' ⟨.of k k, T⟩ d := ⟨B, T', j, t', ⟨hj.trans (congrArg _ hid), hj'⟩,
    (inducesTorusTorsor_iff hinj hρ').2 ⟨h₁.trans (Category.comp_id _).symm, h₂⟩, hd⟩
  -- its degrees
  let V : BunPoint X P'.torusGroup := ⟨.of k k, T'⟩
  obtain ⟨μ, -⟩ := exists_familyHomAlong (r := ρ') (f := AlgHom.id k k)
    (restriction C V).isRealisation hU (t := t')
      (h₁.trans ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hid.symm))) h₂
  obtain ⟨v⟩ := nonempty_familyAlong_of_eq_id μ rfl
  have hdeg : d = β.degree := AddMonoidHom.ext fun χ ↦ by
    refine neg_injective (Eq.trans ?_ (neg_neg _).symm)
    exact (finsum_ord_eq_of_hasFibreDegree hψ (V := V) (f := AlgHom.id k k) (.id _) (hd χ)
      β.finite_torus (s := t.map v) fun x ↦ by
        rw [← hβ, ← RationalPoint.map_act]
        exact (ht x).map).symm
  let A : Restriction C (⟨.of k k, T⟩ : BunPoint X P'.ambientGroup) := ⟨W, q₀, q₁, hT⟩
  obtain ⟨a, -⟩ := A.exists_hom_eq (restriction C E)
    (f := CommAlgCat.ofHom (Algebra.ofId k E.algebra)) z
  exact (hdeg ▸ h).of_hom hL ⟨_, a⟩

end CellDatum

end HopfAlgebra

end
