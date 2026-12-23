/-
The kappa classes generate freely where their classes of the group are the stable ones.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ComplexProducts
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Smooth
import Canon.Lemmas.StableMappingClass.Kappa.StableIndependence
import Canon.Lemmas.StableMappingClass.Kappa.ClosedInjective
import Canon.Lemmas.StableMappingClass.Closing.Proofs.Model
import Canon.Lemmas.StableMappingClass.UpperBound.Proofs.Bound
import Canon.Lemmas.StableMappingClass.UpperBound.Monomials

/-!
# Free generation by the kappa classes

A stable additive non-vanishing family on the stabilisers of the surface words gives their rational
cohomology freely in the range of stability: it is independent, and the rank is at most the number
of monomials.  If an injective multiplicative map takes classes of a space to non-zero multiples of
the complex classes of such a family, then the classes generate the cohomology of the space freely.

## Main results

* `StableMappingClass.Recon.bijective_evenEval_kappa`: the rational classes.
* `StableMappingClass.Recon.isFreelyGeneratedAt_of_complexClass`: along an injective map.
-/

universe u

open CategoryTheory DirectSum groupCohomology MvPolynomial AlgebraicTopology
open Surface.Johnson (wordStabilizer)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable (κ : ∀ a (j : ℕ), groupCohomology (Rep.trivial ℚ (wordStabilizer a) ℚ) (2 * (j + 1)))

/-- **A stable additive non-vanishing family gives the rational cohomology freely** in the range
of stability. -/
theorem bijective_evenEval_kappa
    (hadd : ∀ a b, 2 ≤ a → 2 ≤ b → ∀ j,
      groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer (a + b)) ℚ)
          (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ) (Kappa.blockSum a b) (𝟙 _)
          (2 * (j + 1)) (κ (a + b) j) =
        groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer a) ℚ)
            (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ)
            (MonoidHom.fst (wordStabilizer a) (wordStabilizer b)) (𝟙 _) (2 * (j + 1)) (κ a j) +
          groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer b) ℚ)
            (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ)
            (MonoidHom.snd (wordStabilizer a) (wordStabilizer b)) (𝟙 _) (2 * (j + 1)) (κ b j))
    (hstab : ∀ a b, 2 ≤ a → 2 ≤ b → ∀ j,
      groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer (a + b)) ℚ)
          (B := Rep.trivial ℚ (wordStabilizer a) ℚ)
          ((Kappa.blockSum a b).comp (MonoidHom.inl _ _)) (𝟙 _) (2 * (j + 1)) (κ (a + b) j) =
        κ a j)
    (hne : ∀ a j, 6 * (j + 1) + 3 ≤ a → κ a j ≠ 0) {g d : ℕ} (hd : 3 * d + 3 ≤ g) :
    Function.Bijective fun P : weightedHomogeneousSubmodule ℚ (fun j => 2 * (j + 1)) d =>
      component ℚ ℕ (Graded ℚ (wordStabilizer g)) d (Graded.evenEval (κ g) P.1) := by
  obtain ⟨S, _, _, _, o, -, -, hS⟩ := Closing.exists_oneBoundarySurface g
  obtain ⟨e⟩ := UpperBound.nonempty_modEquiv o hS (show 2 ≤ g by omega)
  let f : RationalLoop.polynomialPart d →ₗ[ℚ]
      groupCohomology (Rep.trivial ℚ (wordStabilizer g) ℚ) d :=
    (component ℚ ℕ (Graded ℚ (wordStabilizer g)) d).comp
      ((Graded.evenEval (κ g)).toLinearMap.comp (Submodule.subtype _))
  refine RationalLoop.bijective_of_injective_of_rank_le f
    ((injective_iff_map_eq_zero f).2 fun P hP => Subtype.ext ?_) ?_
  · refine Kappa.eq_zero_of_evenEval_stable κ hadd hstab hne hd P.2 ?_
    rw [← Graded.of_component_evenEval (κ g) P.2]
    exact (congrArg _ hP).trans (map_zero _)
  · refine le_trans ?_ (UpperBound.rank_groupCohomology_mod_le o hS hd)
    exact LinearMap.rank_le_of_injective (groupCohomology.map
      (A := Rep.trivial ℚ (wordStabilizer g) ℚ) (B := Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ)
      e.toMonoidHom (𝟙 _) d).hom (Kappa.map_injective_of_mulEquiv e d)

section Abstract

variable {G : Type} [Group G]

/-- The complex classes of degree zero are the multiples of the unit, uniquely. -/
theorem bijective_smul_one :
    Function.Bijective fun r : ℂ => r • (GradedMonoid.GOne.one : Graded ℂ G 0) := by
  refine ⟨fun r s h => ?_, fun a => ?_⟩
  · let one₀ := cocyclesMk (A := Rep.trivial ℂ G ℂ) (n := 0) (fun _ => (1 : ℂ))
      (TrivialCup.d_const ℂ G 1)
    obtain ⟨b, hb⟩ := (TrivialCup.π_eq_zero_iff ((r - s) • one₀)).1 <| by
      rw [map_smul, sub_smul]
      exact sub_eq_zero.2 h
    have e := congrFun (congrArg (iCocycles (Rep.trivial ℂ G ℂ) 0) hb) ![]
    rw [iCocycles_toCocycles, HomologicalComplex.shape _ _ _ (by simp), map_smul, Pi.smul_apply,
      iCocycles_mk] at e
    exact sub_eq_zero.1 (((mul_one _).symm.trans e.symm).trans rfl)
  · obtain ⟨z, rfl⟩ := exists_π_eq (a : groupCohomology (Rep.trivial ℂ G ℂ) 0)
    refine ⟨iCocycles (Rep.trivial ℂ G ℂ) 0 z ![], (map_smul _ _ _).symm.trans (congrArg _ ?_)⟩
    apply (ModuleCat.mono_iff_injective (iCocycles (Rep.trivial ℂ G ℂ) 0)).1 inferInstance
    funext x
    rw [map_smul, iCocycles_mk, Subsingleton.elim x ![]]
    exact mul_one _

/-- **Polynomials in the complex classes** are bijective also in degree zero. -/
theorem bijective_evenEval_complexClass_kappa
    (u : (j : ℕ) → groupCohomology (Rep.trivial ℚ G ℚ) (2 * (j + 1))) {d : ℕ}
    (h : Function.Bijective fun P : weightedHomogeneousSubmodule ℚ (fun j => 2 * (j + 1)) d =>
      component ℚ ℕ (Graded ℚ G) d (Graded.evenEval u P.1)) :
    Function.Bijective fun P : weightedHomogeneousSubmodule ℂ (fun j => 2 * (j + 1)) d =>
      component ℂ ℕ (Graded ℂ G) d (Graded.evenEval (fun j => complexClass (u j)) P.1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hval : ∀ r : ℂ, component ℂ ℕ (Graded ℂ G) 0
        (Graded.evenEval (fun j => complexClass (u j)) (C r)) =
          r • (GradedMonoid.GOne.one : Graded ℂ G 0) := fun r => by
      rw [← mul_one (C r : MvPolynomial ℕ ℂ), ← smul_eq_C_mul, map_smul, map_smul, map_one,
        DirectSum.one_def]
      exact congrArg (r • ·) (component.lof_self ℂ _ _)
    have hC : ∀ P : weightedHomogeneousSubmodule ℂ (fun j : ℕ => 2 * (j + 1)) 0,
        P.1 = C (coeff 0 P.1) := fun P => MvPolynomial.ext _ _ fun ν => by
      rw [coeff_C]
      split_ifs with h0
      · rw [h0]
      · exact P.2.coeff_eq_zero ν fun h' =>
          h0 (StableMappingClass.eq_zero_of_weight_eq_zero h').symm
    refine ⟨fun P Q e => Subtype.ext ?_, fun a => ?_⟩
    · rw [hC P, hC Q]
      refine congrArg C ((bijective_smul_one (G := G)).1 ?_)
      dsimp only at e ⊢
      rw [← hval, ← hval, ← hC P, ← hC Q]
      exact e
    · obtain ⟨r, rfl⟩ := bijective_smul_one.2 a
      exact ⟨⟨C r, isWeightedHomogeneous_C _ r⟩, hval r⟩
  · exact bijective_evenEval_complexClass (w := fun j => j + 1) u hd.ne'
      (RationalLoop.finite_monomial d) h

variable {Y : Type u} [TopologicalSpace Y]

/-- **Free generation along an injective map**: classes whose images under an injective map
respecting products are non-zero multiples of complex classes, whose rational classes give the
cohomology of the group bijectively, generate the cohomology of the space freely. -/
theorem isFreelyGeneratedAt_of_complexClass
    (u : (j : ℕ) → groupCohomology (Rep.trivial ℚ G ℚ) (2 * (j + 1))) {n : ℕ}
    (L : ∀ m, singularCohomologyB ℂ Y ℂ m →ₗ[ℂ] Graded ℂ G m) (hL : Function.Injective (L n))
    (hone : L 0 (GradedMonoid.GOne.one (A := fun m => singularCohomologyB ℂ Y ℂ m)) =
      GradedMonoid.GOne.one)
    (hmul : ∀ p q, Even p → ∀ a b,
      L (p + q) (GradedMonoid.GMul.mul (A := fun m => singularCohomologyB ℂ Y ℂ m) a b) =
        GradedMonoid.GMul.mul (L p a) (L q b))
    (v : ∀ j, singularCohomologyB ℂ Y ℂ (kappaWeight j)) (t : ℕ → ℂ)
    (hv : ∀ j, kappaWeight j ≤ n →
      t j ≠ 0 ∧ L (kappaWeight j) (v j) = t j • Graded.cls (complexClass (u j)))
    (hbij : Function.Bijective fun P : weightedHomogeneousSubmodule ℚ (fun j => 2 * (j + 1)) n =>
      component ℚ ℕ (Graded ℚ G) n (Graded.evenEval u P.1)) :
    IsFreelyGeneratedAt ℂ kappaWeight even_kappaWeight v n := by
  classical
  let s : ℕ → ℂ := fun j => if kappaWeight j ≤ n then t j else 1
  have hs : ∀ j, s j ≠ 0 := fun j => by
    simp only [s]
    split_ifs with h
    exacts [(hv j h).1, one_ne_zero]
  let scale : (ℕ → ℂ) → MvPolynomial ℕ ℂ →ₐ[ℂ] MvPolynomial ℕ ℂ := fun r =>
    aeval fun j => C (r j) * X j
  have hmem : ∀ r, ∀ {P}, IsWeightedHomogeneous kappaWeight P n →
      IsWeightedHomogeneous kappaWeight (scale r P) n := fun r P hP => by
    rw [P.as_sum, map_sum]
    refine Submodule.sum_mem (weightedHomogeneousSubmodule ℂ kappaWeight n) fun ν hν => ?_
    rw [mem_weightedHomogeneousSubmodule, aeval_monomial, Finsupp.prod]
    have hw := hP (mem_support_iff.1 hν)
    rw [Finsupp.weight_apply, Finsupp.sum] at hw
    rw [← zero_add n, ← hw]
    refine (isWeightedHomogeneous_C _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun j _ => ?_)
    have hp := ((isWeightedHomogeneous_C kappaWeight (r j)).mul
      (isWeightedHomogeneous_X ℂ kappaWeight j)).pow (ν j)
    rwa [zero_add] at hp
  have hinv : ∀ r r' : ℕ → ℂ, (∀ j, r j * r' j = 1) → ∀ P, scale r (scale r' P) = P :=
    fun r r' h P => by
      refine DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (scale r).comp (scale r'))
        (g := AlgHom.id ℂ _) fun j => ?_) P
      simp only [scale, AlgHom.comp_apply, aeval_X, map_mul, algHom_C, algebraMap_eq,
        AlgHom.id_apply]
      rw [← mul_assoc, ← map_mul, mul_comm (r' j), h j, map_one, one_mul]
  have hscale : Function.Bijective fun P : weightedHomogeneousSubmodule ℂ kappaWeight n =>
      (⟨scale s P.1, hmem s P.2⟩ : weightedHomogeneousSubmodule ℂ kappaWeight n) :=
    Function.bijective_iff_has_inverse.2 ⟨fun P => ⟨scale s⁻¹ P.1, hmem _ P.2⟩,
      fun P => Subtype.ext (hinv _ _ (fun j => inv_mul_cancel₀ (hs j)) P.1),
      fun P => Subtype.ext (hinv _ _ (fun j => mul_inv_cancel₀ (hs j)) P.1)⟩
  have hmon : ∀ ν : ℕ →₀ ℕ, Finsupp.weight kappaWeight ν = n →
      component ℂ ℕ (Graded ℂ G) n (Graded.evenEval (fun j => complexClass (u j))
          (scale s (monomial ν 1))) =
        L n (AlgebraicTopology.evenEval ℂ kappaWeight even_kappaWeight v (monomial ν 1) n) :=
    fun ν hν => by
      have hX : ∀ j, kappaWeight j ≤ n → ∃ a : singularCohomologyB ℂ Y ℂ (kappaWeight j),
          AlgebraicTopology.evenEval ℂ kappaWeight even_kappaWeight v (X j) =
              DirectSum.of (fun m => singularCohomologyB ℂ Y ℂ m) (kappaWeight j) a ∧
            (Graded.evenEval fun j => complexClass (u j)).comp (scale s) (X j) =
              DirectSum.of (Graded ℂ G) (kappaWeight j) (L (kappaWeight j) a) := fun j hj => by
        refine ⟨v j, AlgebraicTopology.evenEval_X _ _ _ j, ?_⟩
        rw [(hv j hj).2]
        simp only [scale, s, AlgHom.comp_apply, aeval_X, if_pos hj, C_mul', map_smul,
          Graded.evenEval_X]
        exact (DirectSum.of_smul ℂ _ _ _).symm
      obtain ⟨d, y, hd, h₁, h₂⟩ := exists_monomial_eq_of even_kappaWeight
        (A := fun m => singularCohomologyB ℂ Y ℂ m) (B := Graded ℂ G)
        (AlgebraicTopology.evenEval ℂ kappaWeight even_kappaWeight v).toRingHom
        ((Graded.evenEval fun j => complexClass (u j)).comp (scale s)).toRingHom
        (fun m => L m) hone hmul hX ν hν.le
      obtain rfl : n = d := hν.symm.trans hd
      have h₁' : AlgebraicTopology.evenEval ℂ kappaWeight even_kappaWeight v (monomial ν 1) =
          DirectSum.of _ n y := h₁
      have h₂' : Graded.evenEval (fun j => complexClass (u j)) (scale s (monomial ν 1)) =
          DirectSum.of (Graded ℂ G) n (L n y) := h₂
      rw [h₁', h₂', DirectSum.of_eq_same]
      exact component.lof_self ℂ _ _
  refine isFreelyGeneratedAt_of_injective hL ?_
  have key : ∀ P : weightedHomogeneousSubmodule ℂ kappaWeight n,
      L n (AlgebraicTopology.evenEval ℂ kappaWeight even_kappaWeight v P.1 n) =
        component ℂ ℕ (Graded ℂ G) n
          (Graded.evenEval (fun j => complexClass (u j)) (scale s P.1)) := fun P => by
    let A : MvPolynomial ℕ ℂ →ₗ[ℂ] Graded ℂ G n :=
      (L n).comp ((component ℂ ℕ (fun m => singularCohomologyB ℂ Y ℂ m) n).comp
        (AlgebraicTopology.evenEval ℂ kappaWeight even_kappaWeight v).toLinearMap)
    let B : MvPolynomial ℕ ℂ →ₗ[ℂ] Graded ℂ G n :=
      (component ℂ ℕ (Graded ℂ G) n).comp
        ((Graded.evenEval fun j => complexClass (u j)).comp (scale s)).toLinearMap
    show A P.1 = B P.1
    rw [P.1.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [← mul_one (coeff ν P.1), ← smul_eq_mul, ← smul_monomial, LinearMap.map_smul,
      LinearMap.map_smul]
    exact congrArg (coeff ν P.1 • ·) (hmon ν (P.2 (mem_support_iff.1 hν))).symm
  have hB : Function.Bijective fun P : weightedHomogeneousSubmodule ℂ kappaWeight n =>
      component ℂ ℕ (Graded ℂ G) n (Graded.evenEval (fun j => complexClass (u j)) P.1) :=
    bijective_evenEval_complexClass_kappa u hbij
  have h2 := hB.comp hscale
  rw [funext key]
  exact h2

end Abstract

end StableMappingClass.Recon
