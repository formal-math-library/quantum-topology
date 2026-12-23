import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.BorelFrames
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.ChartReductions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.NilpotentReduction
import Canon.Lemmas.SatakeTheory.HiggsCovectors.SubgroupTangents
import Canon.Lemmas.SatakeTheory.Parabolic.Contraction
import Canon.Lemmas.SatakeTheory.Parabolic.Minimal

/-!
# Nilpotent covectors on two charts

A covector of the stack of bundles over the constants with nilpotent residues has a residue form on
two charts that vanishes on a Borel subgroup which contains the transition.  If it also vanishes on
the root vector of a simple root of the opposite Borel subgroup, the covector vanishes on the
deformations of a reduction to a larger parabolic subgroup.

## Main results

* `SatakeTheory.CoarseFunctor.ChartFrames.exists_minimal_reduction`
* `SatakeTheory.CoarseFunctor.exists_borelChartFrames`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra
open ClassicalLanglands LanglandsStatement DerivedGeometry.ClassicalPrestack
open SatakeTheory.MainEquivalence SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (TorsorMapAlong)

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
  {η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint R E)}

/-- **A covector that vanishes on a Borel subgroup and a root vector** of an opposite simple root
vanishes on the deformations of a reduction to a parabolic subgroup that is not solvable. -/
theorem ChartFrames.exists_minimal_reduction (hH : IsReductive k H) {D : TwoChartCover X.hom}
    {g : Points k H (overlapAlg D R)} (s : ChartFrames D E g) {Q : BorelTorus k H Λ}
    {Z : SchemeTorsor Q.borelGroup (X ⊗ testScheme R)}
    (z : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k) Q.borel) Z E)
    {ρ : (chartCover D R).disc ⟶ Z.tot} (hρ : ρ ≫ Z.proj = (chartCover D R).discι)
    (hs : s.frame₁ = ρ ≫ z.hom)
    (h : ∀ v : tangentSpace k H (overlapAlg D R), (∀ f ∈ Q.borel, v.1 f = 0) → s.form η v = 0)
    {γ : Λ} (hγ : γ ∈ Q.simpleRoots) {ξ : PointDerivation k H} (hξ : ξ ∈ Q.weightSpace (-γ))
    (hξ0 : ξ ≠ 0) (h' : ∀ a : overlapAlg D R, s.form η (a • constTangent _ ξ) = 0) :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H'), IsParabolic π ∧
      ¬ Group.IsSolvable (Points k H' k) ∧
      ∃ (Z' : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme R)) (z' : TorsorMapAlong π Z' E),
        ∀ {N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (dual R))}
          {W : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme (dual R))}
          (w : TorsorMapAlong π W N) (m : MapOver (X ◁ testHom (dualπ R)) Z' W)
          (n : MapOver (X ◁ testHom (dualπ R)) E N), z'.hom ≫ n.hom = m.hom ≫ w.hom →
            deformationValue η n = 0 := by
  obtain ⟨l, hl, hsol, hL⟩ := exists_minimalParabolic hH Q hγ
  let I := attractorIdeal (innerAction Q.torus) l
  have : Algebra.FiniteType k (H ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have : Algebra.FinitePresentation k (H ⧸ I) := .of_finiteType.1 ‹_›
  have : Algebra.Smooth k (H ⧸ I) := smooth_of_finiteType_of_charZero k _
  obtain ⟨Z', t, z', ht⟩ := exists_larger_reduction (Bialgebra.Quotient.mkBialgHom (R := k) I)
    (inclusionHom (k := k) hl) (fun _ ↦ rfl) z
  refine ⟨H ⧸ I, _, _, _, isParabolic_attractor hH Q l, hsol, Z', z', fun {N W} w m n hn ↦
    s.deformationValue_eq_zero z' (ρ := ρ ≫ t.hom) (by rw [Category.assoc, t.hom_proj, hρ])
      (by rw [hs, ht, Category.assoc]) (fun v v' hv ↦
        eq_zero_of_forall_smul_constTangent (s.form η) _ (fun r τ hτ ↦ ?_) hv) w m n hn⟩
  obtain ⟨b, hb, _, hx, rfl⟩ := Submodule.mem_sup.1 (hL ξ hξ hξ0 (x := τ) fun a ha ↦
    hτ a (Ideal.Quotient.eq_zero_iff_mem.2 ha))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [constTangent_add, smul_add, map_add, constTangent, constTangent, map_smul (pointTangent k H),
    tangentBaseChange_smul, smul_smul]
  refine (congrArg₂ (· + ·) (h _ fun f hf ↦ ?_) (h' _)).trans (add_zero 0)
  exact (congrArg (fun x ↦ r * Algebra.ofId k _ x) (Q.mem_borelLie.1 hb f hf)).trans (by simp)

/-- **Covectors with nilpotent residues over the constants, on two charts**: for every Borel
subgroup there are frames with a transition in it such that the residue form vanishes on it. -/
theorem exists_borelChartFrames (hH : IsReductive k H) (hR : IsField R)
    (hR' : Function.Bijective (algebraMap k R))
    (hη : letI := hR.toField; HasNilpotentResidues (F := R) (E := E) η) (Q : BorelTorus k H Λ) :
    ∃ (D : TwoChartCover X.hom) (g : Points k H (overlapAlg D R)) (s : ChartFrames D E g)
      (Z : SchemeTorsor Q.borelGroup (X ⊗ testScheme R))
      (z : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k) Q.borel) Z E)
      (ρ : (chartCover D R).disc ⟶ Z.tot), ρ ≫ Z.proj = (chartCover D R).discι ∧
        s.frame₁ = ρ ≫ z.hom ∧ (∀ f ∈ Q.borel, g.toAlgHom f = 0) ∧
        ∀ v : tangentSpace k H (overlapAlg D R), (∀ f ∈ Q.borel, v.1 f = 0) → s.form η v = 0 := by
  obtain ⟨F, _, _, rfl⟩ : ∃ (F : Type u) (_ : Field F) (_ : Algebra k F), R = .of k F :=
    ⟨R, hR.toField, inferInstance, rfl⟩
  have hη' : HasNilpotentResidues (F := F) (E := E) η := by exact hη
  have : IsAlgClosed F := IsAlgClosed.of_ringEquiv k F (RingEquiv.ofBijective _ hR')
  obtain ⟨Z, z, -, hz⟩ := hη'.exists_borelReduction hH Q
  obtain ⟨D, ρ₀, ρ₁, h₀, h₁⟩ := exists_borelFrames hH Q hR' Z
  obtain ⟨b, s, hs⟩ := exists_chartFrames_along z h₀ h₁
  have : Algebra.FiniteType k (H ⧸ Q.borel) :=
    .of_surjective (Ideal.Quotient.mkₐ k Q.borel) Ideal.Quotient.mk_surjective
  have : Algebra.Smooth k (H ⧸ Q.borel) := smooth_of_finiteType_of_charZero k _
  refine ⟨D, _, s, Z, z, ρ₁, h₁, hs, fun f hf ↦
    (congrArg b (Ideal.Quotient.eq_zero_iff_mem.2 hf)).trans (map_zero b), fun v hv ↦ ?_⟩
  let v' : tangentSpace k (H ⧸ Q.borel) (overlapAlg D (.of k F)) :=
    ⟨(Q.borel.restrictScalars k).liftQ v.1 hv, fun a b ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact v.2 a b⟩
  refine s.form_eq_zero_of_reduction z h₁ hs (fun {W} m ↦ ?_) (v' := v') fun a ↦ rfl
  obtain ⟨N, ⟨w⟩⟩ := DiscCover.exists_induced (Bialgebra.Quotient.mkBialgHom (R := k) Q.borel) W
  obtain ⟨n, hn⟩ := exists_mapOver_along z w m
  exact ⟨N, w, n, hn, hz w m n hn⟩

end SatakeTheory.CoarseFunctor

end
