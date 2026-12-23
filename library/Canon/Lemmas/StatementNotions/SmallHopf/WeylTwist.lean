/-
The twist of the R-matrix on the Weyl modules of a connected reductive group.
-/
import Canon.Lemmas.Checks.ChainFactorization.TwistValue
import Canon.Lemmas.FloerLinks.Webster.ExtremalLine
import Canon.Lemmas.FloerLinks.Webster.IntegralWeylModule
import Canon.Lemmas.FloerLinks.Webster.WeightBasis

/-!
# The twist on Weyl modules

The Weyl module of a dominant weight `λ` is an object of `Rep_q(G)` for every `q`.  Its highest
weight vector generates the extremal vector of weight `w₀ λ`, which is a lowest weight vector.  So
the twist of the R-matrix is `q^(-B (λ, λ + 2ρ))` on the highest weight vector.

* `StatementNotions.SmallHopf.exists_braidTwist_apply`
-/

open QuantumGroup ChainFactorization FurtherTheory.CharacterVariety Checks.TwistValue
open FloerLinks.Webster Module

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (n : I → ℕ) {x : Λ} (hn : ∀ i, G.coroot i x = n i)
  {N : ℕ} (e : Basis (Fin N) (RatFunc ℚ) (IntegrableModule.RootForm G.cartan n))
  (deg : Fin N → I →₀ ℕ) (he : ∀ s, e s ∈ IntegrableModule.RootForm.weightSpace G.cartan n (deg s))
  (hspan : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range e) =
    IntegrableModule.RootForm.integralForm G.cartan n)

/-- The weight of the specialised extremal vector of a reduced word. -/
theorem specVec_extremalVector_mem (q : ℂˣ) {l : List I} (hl : G.cartan.IsReducedWord l) :
    IntegrableModule.RootForm.extremalVector G.cartan n l ∈
        IntegrableModule.RootForm.integralForm G.cartan n ∧
      specVec G n e ℂ q (IntegrableModule.RootForm.extremalVector G.cartan n l) ∈
        (weylModule G n x hn e deg he hspan ℂ q).weight (G.weightWord l x) := by
  induction l with
  | nil =>
    refine ⟨IntegrableModule.RootForm.vector_mem_dividedPowerSpan G.cartan n _, ?_⟩
    have h := specVec_mem_coordDegree G n x e deg he ℂ q
      (IntegrableModule.vector_mem_weightSpace G.cartan n)
    rwa [Finsupp.sum_zero_index, sub_zero] at h
  | cons i l ih =>
    obtain ⟨h1, h2⟩ := ih (CartanDatum.IsReducedWord.of_append_right (u := [i]) G.cartan hl)
    have h0 := (IntegrableModule.RootForm.extremalVector_cons G.cartan n G.isFiniteType hl).2.1
    have hi : IntegrableModule.RootForm.extremalVector G.cartan n (i :: l) =
        dividedPowerB (genericParameter ℚ ^ G.cartan.d i) (IntegrableModule.opF G.cartan n i)
          (IntegrableModule.RootForm.extremalWeight G.cartan n l i).toNat
          (IntegrableModule.RootForm.extremalVector G.cartan n l) := by
      rw [IntegrableModule.RootForm.extremalVector,
        IntegrableModule.RootForm.dividedPower_F_smul]
    have hw : IntegrableModule.RootForm.extremalWeight G.cartan n l i =
        G.coroot i (G.weightWord l x) := by
      rw [IntegrableModule.RootForm.extremalWeight_eq_foldr, ← funext hn]
      exact (congrFun (G.coroot_weightWord l x) i).symm
    refine ⟨hi ▸ IntegrableModule.RootForm.dividedPower_opF_mem_integralForm G.cartan n i _ h1, ?_⟩
    have h : G.weightWord (i :: l) x = G.weightWord l x -
        (IntegrableModule.RootForm.extremalWeight G.cartan n l i).toNat • G.root i := by
      rw [G.weightWord_cons, ReductiveDatum.reflection, ← hw, ← natCast_zsmul,
        Int.toNat_of_nonneg h0]
    rw [hi, ← weylRep_F_specVec G n x hn e deg he hspan ℂ q i _ h1, h]
    exact (weylModule G n x hn e deg he hspan ℂ q).F_mem i _ _ _ h2

variable {G}

omit [DecidableEq I] in
/-- **The twist on Weyl modules**: every dominant weight has a highest weight vector with the value
`q^(-B (λ, λ + 2ρ))` of the twist. -/
theorem exists_braidTwist_apply {q : ℂˣ} (D : RibbonDatum G ℂ q) {x : Λ}
    (hx : ∀ i, 0 ≤ G.coroot i x) :
    ∃ (V : FreeLusztigRep G ℂ q) (v : V.obj.V), v ≠ 0 ∧ v ∈ V.obj.weight x ∧
      (∀ i n, n ≠ 0 → V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i n) v = 0) ∧
      ((braidTwist D).hom.app V).hom.1 v =
        (((D.bicharacter x (x + G.twoRho))⁻¹ : ℂˣ) : ℂ) • v := by
  classical
  obtain ⟨w, hw⟩ := G.cartan.exists_isLongestWord_iff.2 G.isFiniteType
  let n (i : I) : ℕ := (G.coroot i x).toNat
  have hn (i : I) : G.coroot i x = n i := (Int.toNat_of_nonneg (hx i)).symm
  obtain ⟨N, e, deg, top, low, he, hspan, htop, hlow⟩ :=
    exists_weightBasis G.cartan n G.isFiniteType hw
  have hw' := CartanDatum.IsLongestWord.reverse G.cartan hw
  let V : FreeLusztigRep G ℂ q := ⟨weylModule G n x hn e deg he hspan ℂ q,
    inferInstanceAs (Module.Finite ℂ (Fin N → ℂ)), inferInstanceAs (Module.Free ℂ (Fin N → ℂ))⟩
  let v : V.obj.V := specVec G n e ℂ q (IntegrableModule.RootForm.vector G.cartan n)
  let u : V.obj.V := specVec G n e ℂ q
    (IntegrableModule.RootForm.extremalVector G.cartan n w.reverse)
  have hv : v = Pi.single top 1 := by
    change specVec G n e ℂ q _ = _
    rw [← htop, specVec_basis]
  have hu : u = Pi.single low 1 := by
    change specVec G n e ℂ q _ = _
    rw [← hlow, specVec_basis]
  have hvx : v ∈ V.obj.weight x :=
    (specVec_extremalVector_mem G n hn e deg he hspan q 
      (CartanDatum.isReducedWord_nil G.cartan)).2
  obtain ⟨hint, huy⟩ := specVec_extremalVector_mem G n hn e deg he hspan q hw'.1
  have hF : ∀ i r, r ≠ 0 → V.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i r) u = 0 := by
    intro i r hr
    refine (weylRep_F_specVec G n x hn e deg he hspan ℂ q i r hint).trans (funext fun t =>
      specVec_apply_eq_zero G n e ℂ q ?_)
    obtain ⟨_, -, -, h⟩ := IntegrableModule.RootForm.prod_braidOp_extremalVector G.cartan n
      G.isFiniteType hw'.1
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    rw [dividedPowerB, LinearMap.smul_apply, pow_succ, Module.End.mul_apply,
      IntegrableModule.RootForm.opF_eq_zero_of_prod_map_braidOp_eq_vector G.cartan n
        G.isFiniteType (CartanDatum.IsLongestWord.reverse G.cartan hw') h i, map_zero, smul_zero,
      map_zero, Finsupp.zero_apply]
  have hθu := braidTwist_apply_of_forall_F_eq_zero D V huy hF
  obtain ⟨a, ha⟩ := surjective_weylRep_specVec_vector G n x hn e deg he hspan ℂ q u
  obtain ⟨f, hf⟩ : ∃ f : V ⟶ V, f = (braidTwist D).hom.app V := ⟨_, rfl⟩
  rw [← hf] at hθu
  obtain ⟨c, hc⟩ : ∃ c : ℂ, f.hom.1 v = c • v := by
    let z : Fin N → ℂ := f.hom.1 v
    refine ⟨z top, funext fun t => (?_ : z t = z top * (v : Fin N → ℂ) t)⟩
    rw [hv]
    rcases eq_or_ne t top with rfl | ht
    · rw [Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne ht, mul_zero]
      refine f.hom.2.2 x v hvx t fun h => ht ?_
      have h1 : Finsupp.linearCombination ℤ G.root
          ((deg t).mapRange (fun m : ℕ => (m : ℤ)) Nat.cast_zero) = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index
          (h := fun i (m : ℤ) => m • G.root i) fun i => zero_smul ℤ _]
        simpa only [natCast_zsmul] using sub_eq_self.1 h
      have h2 : deg t = 0 := Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective
        ((G.linearCombination_root_injective (h1.trans (map_zero _).symm)).trans
          (Finsupp.mapRange_zero ..).symm)
      obtain ⟨c, hc⟩ := exists_eq_smul_extremalVector G.isFiniteType n
        (CartanDatum.isReducedWord_nil G.cartan)
        (IntegrableModule.vector_mem_weightSpace G.cartan n) (h2 ▸ he t)
      have h3 := congrArg (fun y => e.repr y t) (hc.trans (congrArg (c • ·) htop.symm))
      by_contra ht'
      simp [Finsupp.single_eq_of_ne ht'] at h3
  have hu0 : u ≠ 0 := fun h => one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin N => ℂ) low
    1).symm.trans (congrFun (hu.symm.trans h) low))
  refine ⟨V, v, fun h => hu0 (by rw [← ha]; exact (congrArg _ h).trans (map_zero _)), hvx,
    fun i r hr => weylRep_E_vector G n x hn e deg he hspan ℂ q i hr, ?_⟩
  have h1 : f.hom.1 u = c • u := by
    rw [← ha]
    exact (LinearMap.congr_fun (f.hom.2.1 a) v).trans ((congrArg (V.obj.ρ a) hc).trans
      (map_smul _ _ _))
  have h2 := smul_left_injective ℂ hu0 (h1.symm.trans hθu)
  rw [hf] at hc
  rw [hc]
  refine congrArg (· • v) (h2.trans (congrArg Units.val ?_))
  rw [(isBraidingForm_bicharacter D).weightWord, ← pivotUnit_zero_eq D,
    G.pivotUnit_weightWord q (fun _ => rfl) hw', pivotUnit_zero_eq D,
    (isBraidingForm_bicharacter D).neg_left, (isBraidingForm_bicharacter D).add_right, mul_inv]

end StatementNotions.SmallHopf
