/-
Semisimple representations of the fundamental group of the torus have closed orbits.
-/
import Canon.Lemmas.RingTheory.Derivation.DualNumbers
import Canon.Lemmas.ShortProofs.GoodLocus.CharacterVariety
import Canon.Lemmas.StatementNotions.CommutingPairs.Rigidity
import Canon.Lemmas.StatementNotions.GenusOne.ClosedOrbits

/-!
# Semisimple commuting pairs have closed orbits

A pair of commuting semisimple points of a connected affine group over `ℂ` has a closed orbit under
conjugation.  The closure of the orbit contains a closed orbit, and near a pair of the latter the
pairs in the closure are semisimple, hence conjugate to it over every algebra of finite dimension:
the two orbits are the same.

## Main results

* `StatementNotions.GenusOne.isClosedOrbit_of_isSemisimpleMatrix`: the orbit is closed.
-/

noncomputable section

open AffineGroup ChainFactorization ClassicalCharacterVariety ShortProofs.GoodLocus
open Polynomial StatementNotions.CommutingPairs TensorProduct

namespace StatementNotions.GenusOne

/-- The orbit map of a representation at a point of the group is the conjugate representation. -/
theorem map_comp_orbitMap {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {g : ℕ} {S : Type*}
    [CommRing S] [Algebra ℂ S] (ρ : Representation H g) (w : Points ℂ H S) (i : Loops g) :
    Points.map (w.hom.comp (orbitMap isAlgebraCoaction_repComodule ρ.eval)) (repPoint H g i) =
      w⁻¹ * Points.map (Algebra.ofId ℂ S) (ρ.1 i) * w := by
  let Φ : RepRing H g ⊗[ℂ] H →ₐ[ℂ] S := w.hom.comp
    ((Algebra.TensorProduct.lid ℂ H).toAlgHom.comp
      (Algebra.TensorProduct.map ρ.eval (AlgHom.id ℂ H)))
  rw [show w.hom.comp (orbitMap isAlgebraCoaction_repComodule ρ.eval) = Φ.comp (repCoact H g)
    from rfl, map_repCoact]
  have h1 : Points.map Φ (conjugator H g) = w := Points.ext fun x ↦ by simp [Φ, conjugator]
  have h2 : Φ.comp Algebra.TensorProduct.includeLeft = (Algebra.ofId ℂ S).comp ρ.eval :=
    AlgHom.ext fun x ↦ by simp [Φ, Algebra.ofId_apply, Algebra.smul_def]
  have h3 : Points.map ρ.eval (repPoint H g i) = ρ.1 i := map_framedLift_universalPoint ρ.1 i
  rw [h1, h2, Points.map_comp, h3]

/-- A polynomial that kills the matrix of a point kills those of its conjugates. -/
theorem aeval_pointMatrix_conj {N : ℕ} {H R : Type*} [CommRing H] [HopfAlgebra ℂ H] [CommRing R]
    [Algebra ℂ R] {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := ℂ) c) {x : Points ℂ H R}
    {p : ℂ[X]} (h : aeval (pointMatrix c x) p = 0) (g : Points ℂ H R) :
    aeval (pointMatrix c (g⁻¹ * x * g)) p = 0 := by
  have h1 : pointMatrix c g * pointMatrix c g⁻¹ = 1 := by
    rw [← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc]
  have h2 : pointMatrix c g⁻¹ * pointMatrix c g = 1 := by
    rw [← pointMatrix_mul hc, inv_mul_cancel, pointMatrix_one hc]
  let u : (Matrix (Fin N) (Fin N) R)ˣ := ⟨pointMatrix c g⁻¹, pointMatrix c g, h2, h1⟩
  have h3 := aeval_algHom_apply (MulSemiringAction.toAlgHom ℂ _ (ConjAct.toConjAct u))
    (pointMatrix c x) p
  rw [h, map_zero] at h3
  rw [pointMatrix_mul hc, pointMatrix_mul hc]
  exact h3

variable {N : ℕ} {H : Type} [CommRing H] [HopfAlgebra ℂ H] {c : Fin N → Fin N → H}
  {ρ σ : ClassicalCharacterVariety.Representation H 1}

/-- Infinitely near semisimple representations in the closure of an orbit are conjugate to the
one that they are near to. -/
theorem apply_eq_zero_of_orbitMap_eq_zero (hc : FDComod.IsComatrix (k := ℂ) c)
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)
    (h : ∀ i, IsSemisimpleMatrix (pointMatrix c (ρ.1 i))) {R : Type} [CommRing R] [Algebra ℂ R]
    [Module.Finite ℂ R] [IsLocalRing R] {q : RepRing H 1 →ₐ[ℂ] R}
    (hq : ∀ a, orbitMap isAlgebraCoaction_repComodule ρ.eval a = 0 → q a = 0) {π : R →ₐ[ℂ] ℂ}
    (hπ : π.comp q = σ.eval) {a : RepRing H 1}
    (ha : orbitMap isAlgebraCoaction_repComodule σ.eval a = 0) : q a = 0 := by
  have hs (i : Loops 1) : IsSemisimpleMatrix (pointMatrix c (Points.map q (repPoint H 1 i))) := by
    obtain ⟨p, hp, hpi⟩ := isSemisimpleMatrix_iff.1 (h i)
    refine isSemisimpleMatrix_iff.2 ⟨p, hp, ?_⟩
    have h1 : (orbitMap isAlgebraCoaction_repComodule ρ.eval).mapMatrix
        (aeval (pointMatrix c (repPoint H 1 i)) p) = 0 := by
      rw [← aeval_algHom_apply]
      have h2 := map_comp_orbitMap ρ (.of (AlgHom.id ℂ H)) i
      have h3 := aeval_pointMatrix_conj hc (x := Points.map (Algebra.ofId ℂ H) (ρ.1 i)) (p := p)
        (by rw [pointMatrix_map, ← AlgHom.mapMatrix_apply, aeval_algHom_apply, hpi, map_zero])
        (.of (AlgHom.id ℂ H))
      rw [← h2] at h3
      exact h3
    have h2 : pointMatrix c (Points.map q (repPoint H 1 i)) =
      q.mapMatrix (pointMatrix c (repPoint H 1 i)) := rfl
    rw [h2, aeval_algHom_apply]
    ext k l
    exact hq _ (congrFun (congrFun h1 k) l)
  have hst : Commute (repPoint H 1 (.inl 0)) (repPoint H 1 (.inr 0)) := by
    simpa [commutatorProduct, commutatorElement_eq_one_iff_commute] using
      commutatorProduct_repPoint (H := H) (g := 1)
  obtain ⟨g, s₀, t₀, -, -, -, hg, hg'⟩ := exists_conj_eq_const hc hgen
    (hst.map (Points.map q)) (hs _) (hs _)
  have hgi (i : Loops 1) : ∃ u : Points ℂ H ℂ,
      g * Points.map q (repPoint H 1 i) * g⁻¹ = Points.map (Algebra.ofId ℂ R) u := by
    obtain i | i := i <;> obtain rfl := Subsingleton.elim 0 i
    exacts [⟨s₀, hg⟩, ⟨t₀, hg'⟩]
  let w : Points ℂ H R := (Points.map (Algebra.ofId ℂ R) (Points.map π g))⁻¹ * g
  have hw : q = w.hom.comp (orbitMap isAlgebraCoaction_repComodule σ.eval) := by
    refine repRing_algHom_ext fun i ↦ ?_
    obtain ⟨u, hu⟩ := hgi i
    have h1 : Points.map π (Points.map q (repPoint H 1 i)) = σ.1 i := by
      rw [← Points.map_comp, hπ]
      exact map_framedLift_universalPoint σ.1 i
    have h2 : Points.map π g * σ.1 i * (Points.map π g)⁻¹ = u := by
      have h3 := congrArg (Points.map π) hu
      rw [map_mul, map_mul, map_inv, h1, ← Points.map_comp] at h3
      rw [h3]
      exact Points.ext fun x ↦ by simp
    rw [map_comp_orbitMap, ← mul_right_inj g, ← mul_left_inj g⁻¹, hu, ← h2, map_mul, map_mul,
      map_inv]
    simp only [w]
    group
  rw [hw, AlgHom.comp_apply, ha, map_zero]

/-- **Semisimple commuting pairs have closed orbits.** -/
theorem isClosedOrbit_of_isSemisimpleMatrix [IsDomain H] [Algebra.FiniteType ℂ H]
    (hc : FDComod.IsComatrix (k := ℂ) c)
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)
    (h : ∀ i, IsSemisimpleMatrix (pointMatrix c (ρ.1 i))) :
    IsClosedOrbit isAlgebraCoaction_repComodule ρ.eval := by
  have hP : (repComodule H 1).IsAlgebraCoaction := isAlgebraCoaction_repComodule
  have : Algebra.FiniteType ℂ (RepRing H 1) := finiteType_repRing
  let J := RingHom.ker (orbitMap hP ρ.eval)
  have hJ : J.IsPrime := RingHom.ker_isPrime _
  obtain ⟨χ, hχ, hχJ⟩ := exists_isClosedOrbit hP (J := J) (fun g a ha ↦ RingHom.mem_ker.2 <|
    ext_points (k := ℂ) fun g' ↦ by
      rw [apply_orbitMap_point, RingHom.mem_ker.1 ha, map_zero, map_zero]) hJ.ne_top
  obtain ⟨σ, rfl⟩ := exists_eval_eq χ
  have key (a : RepRing H 1) (ha : orbitMap hP σ.eval a = 0) : orbitMap hP ρ.eval a = 0 := by
    let χ' : RepRing H 1 ⧸ J →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ J σ.eval hχJ
    let m := RingHom.ker χ'
    have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun z ↦
      ⟨algebraMap ℂ _ z, AlgHom.commutes _ z⟩
    have := Algebra.FiniteType.isNoetherianRing ℂ (RepRing H 1)
    have : Algebra.FiniteType ℂ (RepRing H 1 ⧸ J) :=
      .of_surjective (Ideal.Quotient.mkₐ ℂ J) Ideal.Quotient.mk_surjective
    refine Ideal.Quotient.eq_zero_iff_mem.1 (?_ : Ideal.Quotient.mk J a = 0)
    have h1 := Ideal.iInf_pow_eq_bot_of_isDomain m hm.ne_top
    rw [← Ideal.mem_bot, ← h1, Ideal.mem_iInf]
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have := m.isLocalRing_quotient_pow hn
    have := m.module_finite_quotient_pow hn ℂ
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    refine apply_eq_zero_of_orbitMap_eq_zero hc hgen h (q := (Ideal.Quotient.mkₐ ℂ (m ^ n)).comp
      (Ideal.Quotient.mkₐ ℂ J)) (π := Ideal.Quotient.liftₐ (m ^ n) χ' fun b hb ↦
        RingHom.mem_ker.1 (Ideal.pow_le_self hn hb)) (fun b hb ↦ ?_) ?_ ha
    · have h2 : Ideal.Quotient.mkₐ ℂ J b = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 hb)
      rw [AlgHom.comp_apply, h2, map_zero]
    · exact AlgHom.ext fun b ↦ rfl
  obtain ⟨g, hg⟩ := hχ ρ.eval fun a ha ↦ by
    have h1 := apply_orbitMap hP ρ.eval 1 a
    rw [key a ha, map_zero, point_one] at h1
    exact h1.symm
  rw [hg]
  exact hχ.comp_point g

end StatementNotions.GenusOne
