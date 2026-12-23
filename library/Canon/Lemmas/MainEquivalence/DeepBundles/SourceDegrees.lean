import Canon.Lemmas.MainEquivalence.DeepBundles.DeepDegrees
import Canon.Lemmas.MainEquivalence.DeepBundles.ParabolicDegrees
import Canon.Lemmas.MainEquivalence.Parabolic.LeviPoles
import Canon.Lemmas.MainEquivalence.Parabolic.TupleSources

/-!
# Degrees of the Levi part of a modification

Let `M ⊆ P ⊆ G` be the fixed points and the attractor of a one-parameter group of a maximal torus of
a reductive group, and `Q` a deep bundle under `M`. A modification of the bundle under `P` that `Q`
induces has poles, which bound the degrees of the highest weights. If the modified bundle does not
have smaller degrees under `G`, then its bundle under `M` reaches these bounds.

## Main results

* `HopfAlgebra.CellDatum.degreePart_leviBundle`: degrees of the bundle that a bundle under `M`
  induces.
* `HopfAlgebra.CellDatum.exists_forall_hasBorelDegree_source`: the bounds are reached.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory AlgebraicGeometry AlgebraicSet CurveField ClassicalLanglands
open ClassicalLanglands.BunG HopfAlgebra.BorelTorus
open LanglandsTheory.BunPicard LanglandsSpectral LanglandsStatement MainEquivalence
open PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

/-- The part under `M` of a modification is over the same map of algebras. -/
theorem MainEquivalence.leviPart_map {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {I : Type u} [Fintype I] {G M : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj M]
    {i : M ⟶ G} {r : G ⟶ M} [IsMonHom i] [IsMonHom r] [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] [IsAffineHom M.hom] [Flat M.hom]
    [LocallyOfFinitePresentation M.hom] {R : Type u} [CommRing R] [Algebra k R] {A : Type u}
    [CommRing A] [Algebra k A] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
    {Q : SchemeTorsor M (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} (h : i ≫ r = 𝟙 M)
    (m : Modification A x (inducedAlong i Q)) : (leviPart h m).map = m.map :=
  rfl

namespace HopfAlgebra.CellDatum

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base} [Field F] [Algebra k F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}

/-- **The degrees of a bundle under a Levi subgroup** are those of the bundle that it induces. -/
theorem degreePart_leviBundle {l : Λ →+ ℤ} {E : BunPoint X (leviGroup (innerAction D.torus) l)}
    (hE : Function.Bijective (algebraMap k E.algebra)) {S : Set (Λ →+ ℤ)}
    (h : D.degreePart b (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction D.torus) l)) C ψ S E) :
    D.degreePart b (BialgHom.id k H) C ψ S (leviBundle E) := by
  obtain ⟨W, μ, hμ, hW, ⟨w⟩⟩ := h
  obtain ⟨f, hf⟩ := exists_algHom_bijective hE
  have hf' : f.comp (Algebra.ofId k E.algebra) = AlgHom.id k k := Subsingleton.elim _ _
  have hf'' : (Algebra.ofId k E.algebra).comp f = AlgHom.id k E.algebra := AlgHom.ext fun x ↦ hf.1
    (DFunLike.congr_fun hf' (f x))
  let E₁ := (inducedFunctor X (leviToParabolic (innerAction D.torus) l)).obj E
  let G := restriction C (leviBundle E)
  obtain ⟨r₁⟩ : Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k)
    (attractorIdeal (innerAction D.torus) l)) G.family (restriction C E₁).family) :=
    nonempty_familyAlong_inducedFunctor _ G
  obtain ⟨r₂⟩ : Nonempty (FamilyAlong (inclusionHom (k := k)
    (attractorIdeal_le_fixedIdeal (innerAction D.torus) l)) (restriction C E₁).family
      (restriction C E).family) :=
    nonempty_familyAlong_inducedFunctor _ _
  obtain ⟨w'⟩ := w.nonempty_symm (g := f) hf'
  obtain ⟨T, ⟨hT⟩⟩ := G.family.exists_hom f
  obtain ⟨r, -⟩ := (r₁.trans r₂).exists_familyAlong_hom hT w'
  exact ⟨T, μ, hμ, hW.of_familyAlong r, hT.nonempty_symm (g := Algebra.ofId k E.algebra) hf''⟩

variable [CharZero k] [Finite ι] [D.P.IsReduced] [IsCurveField k F]
  (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))

include hψ hδ

/-- The bound for the first cohomology holds for a bundle if the degree of the highest weight has it
and the degrees of the other weights are small. -/
theorem FundamentalRep.lineDegreeLE_of_degreePart {i : ι} {m : ℕ} (V : D.FundamentalRep b i m)
    (hi : i ∈ b.support) {E : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {μ : Λ →+ ℤ}
    (h : D.degreePart b (BialgHom.id k H) C ψ {μ} E) {t : ℤ} (h₀ : μ (V.weight 0) ≤ t)
    (h₁ : ∀ p ≠ 0, 2 * (genus k F : ℤ) - 2 + δ < t - μ (V.weight p)) :
    (restriction C E).family.LineDegreeLE V.c δ (genus k F) t := by
  obtain ⟨W, _, rfl, ⟨s, β, p, rfl, hp⟩, ⟨w⟩⟩ := h
  have hs (x) : (s.act (β.point x)).IsRegularAt x := (hp x).1 ▸ (hp x).2
  exact (V.lineDegreeLE_of_degree_le hψ hs hδ hi h₀ h₁).of_hom V.isComatrix _ w

variable [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i)) (hH : IsReductive k H)
  {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
  (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})

include hH hD hb

/-- **The degrees of the Levi part of a modification** of a deep bundle, if the modified bundle does
not have smaller degrees than the poles allow. -/
theorem exists_forall_hasBorelDegree_source {l : Λ →+ ℤ}
    {P' : BorelTorus k (H ⧸ fixedIdeal (innerAction D.torus) l) Λ}
    (hφ : ∀ a, P'.torus (Ideal.Quotient.mk _ a) = P.torus a)
    (hN : ∀ a ∈ P.radical, Ideal.Quotient.mk _ a ∈ P'.radical) :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
        {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
        {Q : SchemeTorsor (leviGroup (innerAction D.torus) l)
          (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
        (m : Modification k x (inducedAlong (leviToParabolic (innerAction D.torus) l) Q))
        {E : BunPoint X (leviGroup (innerAction D.torus) l)}
        {v : (⟨.of k R, Q⟩ : BunPoint X (leviGroup (innerAction D.torus) l)) ⟶ E}
        {e : E.algebra →ₐ[k] k}, e.comp v.map.hom = m.map →
        ∀ {r : ℕ} {χ : Fin r → Λ} {J : Set b.support} {d : Fin r → ℤ},
        ∀ μ ∈ D.degreeSet V χ (genus k F) J θ d, HasBorelDegree P' E μ →
        ∀ a : b.support → I → ℤ, (∀ j ∈ J, HasPolesLE (a j) (V j).c
          (inducedModification (parabolicInclusion (innerAction D.torus) l) m).off) →
        (∀ j ∈ J, ¬ (restriction C ⟨.of k k, inducedAlong (parabolicInclusion (innerAction D.torus)
          l) m.source⟩).family.LineDegreeLE (V j).c δ (genus k F) (θ j + ∑ i, a j i - 1)) →
        ∃ μ' : Λ →+ ℤ, (∀ j ∈ J, μ' ((V j).weight 0) = θ j + ∑ i, a j i) ∧ HasBorelDegree P'
          ⟨.of k k, inducedAlong (parabolicToLevi (innerAction D.torus) l) m.source⟩ μ' := by
  obtain ⟨_, _, _, _, R, -, -, -, _, -⟩ := P.exists_cellDatum hH
  have hL : IsReductive k (H ⧸ fixedIdeal (innerAction D.torus) l) := hD ▸ isReductive_fixed R l
  obtain ⟨N, h⟩ := exists_forall_lt_sub_weight V (c := 2 * genus k F) (by positivity)
    (2 * (genus k F : ℤ) - 1 + δ)
  refine ⟨N, fun θ hθ I _ R _ _ x Q m E v e hv r χ J d μ hμ hE a ha hlow ↦ ?_⟩
  obtain ⟨m', h₁, h₂, h₃⟩ : ∃ m' : Modification k x Q, m'.map = m.map ∧
      m'.source = inducedAlong (parabolicToLevi (innerAction D.torus) l) m.source ∧
      ∀ j ∈ J, HasPolesLE (a j) (fun p q ↦ Ideal.Quotient.mk _ ((V j).c p q)) m'.off :=
    ⟨leviPart (leviToParabolic_parabolicToLevi _ l) m, leviPart_map _ m, rfl,
      fun j hj ↦ (ha j hj).leviPart (V j).isComatrix (V j).mem_grading⟩
  obtain ⟨μ', hμ', hle⟩ := HasBorelDegree.exists_source_tuple hL m' (hv.trans h₁.symm) hE
  rw [h₂] at hμ'
  refine ⟨μ', fun j hj ↦ ?_, hμ'⟩
  have hc := isComatrix_comp (Bialgebra.Quotient.mkBialgHom (R := k)
    (fixedIdeal (innerAction D.torus) l)) (V j).isComatrix
  have hp := hle (χ := (V j).weight) hc
    (fun p q ↦ (hφ _).trans ((DFunLike.congr_fun hD _).symm.trans ((V j).torus_c p q))) (h₃ j hj)
  have h₀ := hμ.2.2.1 j hj
  by_contra hne
  have hlt : μ' ((V j).weight 0) ≤ θ j + ∑ i, a j i - 1 := by
    have := hp 0
    omega
  -- the bundle for the whole group would have smaller degrees
  refine hlow j hj (cohomologyLE_of_leviBundle (E := ⟨.of k k, m.source⟩) (V j).mem_grading
    (V j).isComatrix ((V j).lineDegreeLE_of_degreePart hψ hδ j.2 (degreePart_leviBundle
      Function.bijective_id (degreePart_of_hasBorelDegree hψ hH hD hb hL hφ hN
        Function.bijective_id hμ')) hlt fun p hp0 ↦ ?_))
  have := h θ hθ μ hμ.1 hμ.2.1 j p hp0
  have := hp p
  omega

end HopfAlgebra.CellDatum

end
