import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrderDensity
import Canon.Lemmas.StatementNotions.GenusOne.FixedFunctional
import Canon.Lemmas.StatementNotions.GenusOne.TorusNormaliser

/-!
# Cosets of a maximal torus in its normaliser

The points of the normaliser of a maximal torus of a connected reductive group act on the Lie
algebra of the torus as elements of the Weyl group, which is finite.  Those that act trivially are
the points of the torus.

## Main result

* `StatementNotions.GenusOne.exists_finset_torusNormaliser`: the cosets of the torus in its normaliser
  have finitely many representatives.
-/

noncomputable section

open AffineGroup StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

/-- A tangent vector that vanishes on the functions that are zero on a closed subgroup is tangent to
the subgroup. -/
theorem mem_range_map_of_forall_eq_zero {k H H' : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing H'] [HopfAlgebra k H'] {φ : H →ₐc[k] H'} (hφ : Function.Surjective φ)
    {ξ : PointDerivation k H} (h : ∀ f, φ f = 0 → PointDerivation.toForm k H ξ f = 0) :
    ξ ∈ (PointDerivation.map φ).range := by
  obtain ⟨η, hη⟩ : PointDerivation.toForm k H ξ ∈ LinearMap.range φ.toLinearMap.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact h
  have hη (f) : η (φ f) = PointDerivation.toForm k H ξ f := LinearMap.congr_fun hη f
  refine ⟨.mk η fun a b => ?_, ?_⟩
  · obtain ⟨f, rfl⟩ := hφ a
    obtain ⟨g, rfl⟩ := hφ b
    have h1 (f : H) : Coalgebra.counit (R := k) (φ f) = Coalgebra.counit (R := k) f :=
      CoalgHomClass.counit_comp_apply φ f
    rw [← map_mul, hη, hη, hη, h1, h1, PointDerivation.toForm_mul]
  · exact Subtype.ext (WithConv.ofConv_injective (LinearMap.ext hη))

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- The normaliser of a torus preserves its tangent vectors. -/
theorem adjoint_map_mem_range (hφ₀ : Function.Surjective φ₀) {n : Points ℂ H ℂ}
    (hn : n ∈ torusNormaliser φ₀) (x : PointDerivation ℂ (AddMonoidAlgebra ℂ Λ)) :
    PointDerivation.adjoint n.hom (PointDerivation.map φ₀ x) ∈ (PointDerivation.map φ₀).range := by
  have := (finiteType_connectedSpace_addMonoidAlgebra ℂ Λ).1
  refine mem_range_map_of_forall_eq_zero hφ₀ fun f hf => ?_
  suffices h : φ₀ (pointConjugation n.hom f) = 0 from
    (congrArg (PointDerivation.toForm ℂ _ x) h).trans (map_zero _)
  refine eq_zero_of_forall_point (k := ℂ) fun g => ?_
  obtain ⟨τ, hτ⟩ := (Subgroup.mem_normalizer_iff.1 hn (torusPoints φ₀ (.of g))).1 ⟨_, rfl⟩
  exact (apply_conj n (torusPoints φ₀ (.of g)) f).symm.trans
    ((congrArg (fun m : Points ℂ H ℂ => m.hom f) hτ.symm).trans
      ((congrArg τ.hom hf).trans (map_zero _)))

variable [Algebra.FiniteType ℂ H] [ConnectedSpace (PrimeSpectrum H)] {Y ι : Type} [AddCommGroup Y]
  [Finite ι] {R : RootDatum ι Λ Y} [R.IsReduced]

/-- **The cosets of the torus in its normaliser** have finitely many representatives. -/
theorem exists_finset_torusNormaliser (F : RootDecomposition φ₀ R) :
    ∃ s : Finset (Points ℂ H ℂ), (s : Set (Points ℂ H ℂ)) ⊆ torusNormaliser φ₀ ∧
      ∀ n ∈ torusNormaliser φ₀, ∃! m, m ∈ s ∧ ∃ τ, n = m * torusPoints φ₀ τ := by
  classical
  obtain ⟨l, -, hl⟩ := exists_mem_forall_apply_ne_zero (⊤ : AddSubgroup (Λ →+ ℤ)) R.root fun i =>
    ⟨(R.coroot' i).toAddMonoidHom, trivial, by simp⟩
  choose w hw hwl using fun n : torusNormaliser φ₀ =>
    exists_weylGroup_adjoint F (adjoint_map_mem_range F.surjective n.2)
  let ρ : Representation ℂ (Points ℂ H ℂ) (PointDerivation ℂ H) := lieAdjointRepresentation ℂ H
  let T := (torusPoints φ₀ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ →* Points ℂ H ℂ).range.subgroupOf
    (torusNormaliser φ₀)
  let x := torusVector ℂ Λ ((Int.castAddHom ℂ).comp l)
  have hx (n : torusNormaliser φ₀) : ρ n (PointDerivation.map φ₀ x) =
      torusLie φ₀ (((Int.castAddHom ℂ).comp l).comp (w n : Λ →+ Λ)) := by
    rw [map_torusVector]
    exact hwl n _
  have hT {m n : torusNormaliser φ₀} (h : w m = w n) : m⁻¹ * n ∈ T := by
    have h1 : ρ ((m : Points ℂ H ℂ)⁻¹ * n) (PointDerivation.map φ₀ x) =
        PointDerivation.map φ₀ x := by
      rw [map_mul, Module.End.mul_apply, hx, ← h, ← hx, Representation.inv_self_apply]
    obtain ⟨τ, hτ⟩ := exists_eq_torusPoints F
      (fun i => ⟨_, hl i, characterDifferential_torusVector _ _⟩) h1
    exact ⟨τ, hτ.symm⟩
  have hfin : Finite (torusNormaliser φ₀ ⧸ T) := by
    have := finite_closure_reflection (P := R)
    refine Finite.of_injective (fun q => (⟨w q.out, hw q.out⟩ : Subgroup.closure
      (Set.range R.reflection))) fun p q h => ?_
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (hT (congrArg Subtype.val h))
  have := Fintype.ofFinite (torusNormaliser φ₀ ⧸ T)
  refine ⟨Finset.univ.image fun q : torusNormaliser φ₀ ⧸ T => (q.out : Points ℂ H ℂ), ?_,
    fun n hn => ?_⟩
  · intro m hm
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hm
    exact q.out.2
  · let q : torusNormaliser φ₀ ⧸ T := QuotientGroup.mk ⟨n, hn⟩
    obtain ⟨τ, hτ⟩ : q.out⁻¹ * ⟨n, hn⟩ ∈ T := QuotientGroup.eq.1 q.out_eq'
    refine ⟨q.out, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q), τ,
      inv_mul_eq_iff_eq_mul.1 hτ.symm⟩, ?_⟩
    rintro _ ⟨hm, τ', h⟩
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hm
    have h1 : p.out⁻¹ * ⟨n, hn⟩ ∈ T := ⟨τ', (inv_mul_eq_iff_eq_mul.2 h).symm⟩
    rw [show p = q from p.out_eq'.symm.trans (QuotientGroup.eq.2 h1)]

end StatementNotions.GenusOne

end
