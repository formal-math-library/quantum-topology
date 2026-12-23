import Canon.Lemmas.OblomkovRozansky.CharacterTwist
import Canon.Lemmas.OblomkovRozansky.FinitenessFiltration
import Canon.Lemmas.OblomkovRozansky.HyperQuasiIso
import Canon.Lemmas.OblomkovRozansky.InvariantCech
import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite.Cech
import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite.Invariant
import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite.Weights

/-!
# The cohomology of a twist of the functions by a character is finite in each degree

For a complex with no differential whose module is free on one vector on which the group acts by
a character, the cycles of each weight of the torus are finitely generated modulo boundaries
(`exists_fg_weight_cycles`), so every degree of the hypercohomology is finite-dimensional
(`finiteDimensional_hypercohomology_of_character`).  The classes are those of the Čech complex of
the semi-invariant rational functions, which are finitely generated over the polynomials in the
diagonal entries of `X`, and a given weight meets only finitely many degrees of these.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple

set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {P : PeriodicComplex n}

variable (P) in
/-- A Čech cochain as a cochain without forms. -/
def zeroForms (u : ∀ J : Finset (ChartIndex n), P.Local J) : P.Cochain :=
  fun J => Pi.single ∅ (u J)

/-- The total differential of an invariant Čech cochain. -/
theorem hyperDifferential_zeroForms (hd : P.differential = 0)
    {u : ∀ J : Finset (ChartIndex n), P.Local J}
    (hu : ∀ J, ceMap (P.isRationalRep_localRep J) (Pi.single ∅ (u J)) = 0) :
    P.hyperDifferential (P.zeroForms u) = P.zeroForms fun J =>
      ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
        P.restriction (J.erase i) J (u (J.erase i)) := by
  funext J T
  rw [hyperDifferential_apply, localMap, hd, map_zero, LinearMap.zero_apply, smul_zero, zero_add,
    show P.zeroForms u J = Pi.single ∅ (u J) from rfl, hu J, Pi.zero_apply, smul_zero, add_zero]
  by_cases hT : T = ∅
  · subst hT
    simp [zeroForms]
  · rw [zeroForms, Pi.single_eq_of_ne hT]
    exact Finset.sum_eq_zero fun i _ => by
      rw [zeroForms, Pi.single_eq_of_ne hT, map_zero, smul_zero]

variable {e : P.carrier} (he : Function.Bijective fun f : functions n => f • e)
  (K : Type) [Field K] [Algebra (functions n) K] [IsFractionRing (functions n) K]

/-- The fraction of an alternating sum of restrictions. -/
theorem fraction_sum_restriction (u : ∀ J : Finset (ChartIndex n), P.Local J)
    (J : Finset (ChartIndex n)) :
    fraction he K J (∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
        P.restriction (J.erase i) J (u (J.erase i))) =
      ∑ i ∈ J, FinsetComplex.sign i J •
        (supportUnit K J * fraction he K (J.erase i) (u (J.erase i))) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← fraction_restriction he K (J.erase_subset i), ← map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
  simp [FinsetComplex.sign]

/-- A transition map of the system, as rational functions. -/
theorem coe_trans_system {χB : borelSubgroup n → ℂ} (J L : Finset (ChartIndex n)) (h : L ⊆ J)
    (y : (system χB K).obj L) :
    (chartSections χB K J).subtype (FinsetComplex.trans (system χB K) h y) =
      supportUnit K J * y.1 :=
  rfl

/-- The boundary of a family of semi-invariant functions, as rational functions. -/
theorem coe_familyBoundary {χB : borelSubgroup n → ℂ}
    (y : ∀ J, (system χB K).obj J) (J : Finset (ChartIndex n)) :
    ((familyBoundary (system χB K) y J).1 : K) =
      ∑ i ∈ J, FinsetComplex.sign i J • (supportUnit K J * (y (J.erase i)).1) :=
  (congrArg Subtype.val (familyBoundary_eq y J)).trans
    ((map_sum (chartSections χB K J).subtype _ _).trans
      (Finset.sum_congr rfl fun i _ => (map_zsmul (chartSections χB K J).subtype
        (FinsetComplex.sign i J) _).trans (congrArg (fun r : K => FinsetComplex.sign i J • r)
          (coe_trans_system K (χB := χB) J (J.erase i) (J.erase_subset i) (y (J.erase i))))))

variable {χ : EquivGroup Unit n 1 → ℂ} (hχ : ∀ h, P.rep h e = χ h • e)
  {η : borelSubgroup n →* ℂˣ} (hη : ∀ i j h t, η (borelTransvection i j h t) = 1)

include he hχ in
/-- The character does not vanish on `B`. -/
theorem character_borelElement_ne_zero (b : borelSubgroup n) : χ (borelElement b) ≠ 0 :=
  fun h0 => by
  have h := congrArg (P.rep (borelElement b)⁻¹) (hχ (borelElement b))
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, h0,
    zero_smul, map_zero] at h
  exact zero_ne_one
    (he.1 (show (0 : functions n) • e = (1 : functions n) • e by rw [h, smul_zero, smul_zero]))

include he K hχ hη in
/-- **Finitely many families generate the Čech cocycles killed by the infinitesimal action on which
the diagonal matrices act by a character, over the polynomials in the diagonal entries.** -/
theorem exists_generators_invariant_cocycles :
    ∃ (κ' : Type) (_ : Fintype κ') (c : κ' → ∀ J, P.Local J),
      ∀ u : ∀ J, P.Local J, u ∅ = 0 →
        (∀ J, ceMap (P.isRationalRep_localRep J) (Pi.single ∅ (u J)) = 0) →
        (∀ J d, P.localRep J (borelElement (borelDiag d)) (u J) =
          (η (borelDiag d) : ℂ) • u J) →
        (∀ J, ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
            P.restriction (J.erase i) J (u (J.erase i)) = 0) →
        ∃ (b : κ' → diagonalEntries n) (y : ∀ J, P.Local J), y ∅ = 0 ∧
          (∀ J, ceMap (P.isRationalRep_localRep J) (Pi.single ∅ (y J)) = 0) ∧
          ∀ J, u J = (∑ a, (b a : functions n) • c a J) +
            ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
              P.restriction (J.erase i) J (y (J.erase i)) := by
  classical
  obtain ⟨κ', hκ, c, hc⟩ := exists_finite_cocycle_generators (finite_homology_system
    (χ := fun b => χ (borelElement b) / η b) (K := K)
    fun b => div_ne_zero (character_borelElement_ne_zero he hχ b) (η b).ne_zero)
  choose lift hlift hliftce using fun (J : Finset (ChartIndex n))
    (r : (system (fun b => χ (borelElement b) / η b) K).obj J) =>
      exists_invariant_section he K hχ hη r.2
  refine ⟨κ', hκ, fun a J => if J.Nonempty then lift J (c a J) else 0,
    fun u hu₀ huce hudiag hucyc => ?_⟩
  let x : ∀ J, (system (fun b => χ (borelElement b) / η b) K).obj J := fun J =>
    ⟨fraction he K J (u J), fraction_mem_chartSections he K hχ hη (huce J) (hudiag J)⟩
  obtain ⟨b, y, hy₀, hxy⟩ := hc x fun J _ => Subtype.ext <| by
    rw [coe_familyBoundary]
    refine (fraction_sum_restriction he K u J).symm.trans ?_
    rw [hucyc J, map_zero]
    rfl
  refine ⟨b, fun J => if J.Nonempty then lift J (y J) else 0,
    if_neg Finset.not_nonempty_empty, fun J => ?_, fun J => fraction_injective he K J ?_⟩
  · dsimp only
    split_ifs
    · exact hliftce J _
    · rw [Pi.single_zero, map_zero]
  dsimp only
  rw [map_add, map_sum, fraction_sum_restriction he K
    (fun J => if J.Nonempty then lift J (y J) else 0) J]
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp [hu₀]
  refine (congrArg Subtype.val (hxy J hJ)).trans ?_
  refine (map_add (chartSections _ K J).subtype _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine (map_sum (chartSections _ K J).subtype _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
    refine (map_smul (chartSections _ K J).subtype (b a) (c a J)).trans ?_
    rw [if_pos hJ, map_smul, hlift, Algebra.smul_def, Algebra.smul_def,
      algebraMap_diagonalEntries]
    rfl
  · refine (coe_familyBoundary K y J).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine congrArg (fun r => FinsetComplex.sign i J • (supportUnit K J * r)) ?_
    split_ifs with hi
    · exact (hlift _ _).symm
    · rw [map_zero, Finset.not_nonempty_iff_eq_empty.1 hi, hy₀]
      rfl

variable (hd : P.differential = 0)

/-- The projections on weights keep the cochains that vanish on the empty set of charts. -/
theorem apply_empty_weightProjection {x : P.Cochain} (hx : ∀ T, x ∅ T = 0)
    (ψ : StrongGroup Unit n 1 →* ℂ) (T : Finset (Root n 1)) :
    weightProjection P.iSup_weightVectors_cochainTorus ψ x ∅ T = 0 := by
  have hcov : ∀ s (y : P.Cochain),
      P.coverProjection (P.cochainTorus s y) = P.cochainTorus s (P.coverProjection y) :=
    fun s y => by
    funext J U
    by_cases hJ : J = ∅ <;> simp [coverProjection, cochainTorus_apply, hJ]
  have hx' : P.coverProjection x = x := by
    funext J U
    by_cases hJ : J = ∅
    · subst hJ
      simp [coverProjection, hx U]
    · simp [coverProjection, hJ]
  rw [← hx', ← map_weightProjection P.iSup_weightVectors_cochainTorus
    P.iSup_weightVectors_cochainTorus P.coverProjection hcov]
  simp [coverProjection]

variable (n) in
/-- The weight of `μ`. -/
def muWeight : StrongGroup Unit n 1 →* ℂˣ :=
  (muCharacter n).comp (MonoidHom.inl _ ℤˣ)

/-- The total differential lowers the weight by that of `μ`. -/
theorem hyperDifferential_weightProjection (ψ : StrongGroup Unit n 1 →* ℂ) (x : P.Cochain) :
    P.hyperDifferential
        (weightProjection P.iSup_weightVectors_cochainTorus (ψ * toCharacter (muWeight n)) x) =
      weightProjection P.iSup_weightVectors_cochainTorus ψ (P.hyperDifferential x) := by
  have h : IntertwinesUpTo P.cochainTorus P.cochainTorus (muWeight n)⁻¹ P.hyperDifferential :=
    fun s y => by
      rw [hyperDifferential_cochainTorus, smul_smul]
      simp [muWeight, muCharacter]
  rw [h.map_weightProjection P.iSup_weightVectors_cochainTorus P.iSup_weightVectors_cochainTorus]
  congr 2
  exact MonoidHom.ext fun s => by simp [mul_left_comm]

set_option maxHeartbeats 800000 in
include he K hχ hd in
/-- **Finitely many cochains generate the cycles of a weight of the torus modulo boundaries.** -/
theorem exists_fg_weight_cycles (ψ : StrongGroup Unit n 1 →* ℂ) :
    ∃ V : Submodule ℂ P.Cochain, V.FG ∧ ∀ x : P.Cochain, (∀ T, x ∅ T = 0) →
      x ∈ weightVectors P.cochainTorus ψ → P.hyperDifferential x = 0 →
      ∃ y : P.Cochain, (∀ T, y ∅ T = 0) ∧
        y ∈ weightVectors P.cochainTorus (ψ * toCharacter (muWeight n)) ∧
        x - P.hyperDifferential y ∈ V := by
  let ν : (Fin n → ℂˣ) →* StrongGroup Unit n 1 :=
    { toFun := fun d => ((), fun _ => d, 1)
      map_one' := rfl
      map_mul' := fun _ _ => Prod.ext rfl (Prod.ext rfl (one_mul _).symm) }
  let η : borelSubgroup n →* ℂˣ :=
    ψ.toHomUnits.comp (ν.comp (MonoidHom.pi fun i => MatrixFactorization.borelEntry i))
  have hη : ∀ i j h t, η (borelTransvection i j h t) = 1 := fun i j h t => by
    show ψ.toHomUnits (ν fun k => MatrixFactorization.borelEntry k (borelTransvection i j h t)) = 1
    rw [show (fun k => MatrixFactorization.borelEntry k (borelTransvection i j h t)) = 1 from
      funext fun k => Units.ext (by
        have e : ¬(i = k ∧ j = k) := fun e => h.ne (e.1.trans e.2.symm)
        simp [Matrix.transvection, e]), map_one, map_one]
  obtain ⟨κ', _, c, hc⟩ := exists_generators_invariant_cocycles he K hχ hη
  choose V hV hCV using fun a => P.exists_fg_weightProjection_smul ψ (P.zeroForms (c a))
  refine ⟨⨆ a, V a, Submodule.fg_iSup V hV, fun x hx₀ hxψ hdx => ?_⟩
  obtain ⟨y₀, hy₀, hw⟩ := exists_formsPart_zero_eq hx₀ (fun J T _ => by rw [hdx]; rfl)
  let π := weightProjection P.iSup_weightVectors_cochainTorus
  set y₁ := π (ψ * toCharacter (muWeight n)) y₀
  have e : x - P.hyperDifferential y₁ = π ψ (x - P.hyperDifferential y₀) := by
    rw [map_sub, weightProjection_of_mem _ hxψ, hyperDifferential_weightProjection]
  set w := x - P.hyperDifferential y₁ with hwdef
  have hwψ : w ∈ weightVectors P.cochainTorus ψ := e ▸ weightProjection_mem _ _ _
  have hw0 : P.formsPart 0 w = w := by
    rw [e, map_weightProjection _ P.iSup_weightVectors_cochainTorus (P.formsPart 0)
      (fun s v => funext fun J => funext fun T => by
        simp [formsPart_apply, cochainTorus_apply,
          apply_ite (P.localRep J (strongIncl Unit n 1 s))]), hw]
  have hDw : P.hyperDifferential w = 0 := by
    rw [hwdef, map_sub, hdx, hyperDifferential_hyperDifferential, sub_zero]
  have hy₁ : ∀ T, y₁ ∅ T = 0 := apply_empty_weightProjection hy₀ _
  have hw₀ : ∀ T, w ∅ T = 0 := fun T => by
    rw [hwdef, Pi.sub_apply, Pi.sub_apply, hx₀, P.hyperDifferential_empty hy₁, sub_zero]
  have hwz : w = P.zeroForms fun J => w J ∅ := funext fun J => funext fun T => by
    by_cases hT : T = ∅
    · subst hT
      simp [zeroForms]
    · rw [zeroForms, Pi.single_eq_of_ne hT, ← hw0, formsPart_apply, if_neg (by simpa using hT)]
  have hwce : ∀ J, ceMap (P.isRationalRep_localRep J) (Pi.single ∅ (w J ∅)) = 0 := fun J => by
    rw [show (Pi.single ∅ (w J ∅) : Finset (Root n 1) → P.Local J) = w J from
      (congrFun hwz J).symm]
    exact ceMap_eq_zero_of_formsPart_zero hw0 (fun J T _ => by rw [hDw]; rfl) J
  have hwdiag : ∀ J d, P.localRep J (borelElement (borelDiag d)) (w J ∅) =
      (η (borelDiag d) : ℂ) • w J ∅ := fun J d => by
    have hent : (fun i => MatrixFactorization.borelEntry i (borelDiag d)) = d :=
      funext fun i => Units.ext (by simp [MatrixFactorization.borelEntry])
    have h := congrFun (congrFun (hwψ (ν d)) J) ∅
    rw [cochainTorus_apply, monomialWeight_empty, MonoidHom.one_apply, Units.val_one,
      one_smul] at h
    rw [show borelElement (borelDiag d) = strongIncl Unit n 1 (ν d) from rfl]
    refine Eq.trans ?_ (h.trans ?_)
    · simp [ν]
    · show ψ (ν d) • w J ∅ =
        (ψ.toHomUnits (ν fun i => MatrixFactorization.borelEntry i (borelDiag d)) : ℂ) • w J ∅
      rw [hent, MonoidHom.coe_toHomUnits]
  obtain ⟨b, y, hyEmpty, hyce, hwy⟩ := hc (fun J => w J ∅) (hw₀ ∅) hwce hwdiag fun J => by
    have h := congrFun (congrFun hDw J) ∅
    rwa [hwz, hyperDifferential_zeroForms hd hwce, zeroForms, Pi.single_eq_same] at h
  have hwsum : w = (∑ a, (b a : functions n) • P.zeroForms (c a)) +
      P.hyperDifferential (P.zeroForms y) := by
    rw [hyperDifferential_zeroForms hd hyce, hwz]
    funext J T
    rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    by_cases hT : T = ∅
    · subst hT
      simp only [zeroForms, Pi.smul_apply, Pi.single_eq_same]
      exact hwy J
    · simp only [zeroForms, Pi.smul_apply, Pi.single_eq_of_ne hT, smul_zero,
        Finset.sum_const_zero, add_zero]
  refine ⟨y₁ + π (ψ * toCharacter (muWeight n)) (P.zeroForms y), fun T => ?_,
    add_mem (weightProjection_mem _ _ _) (weightProjection_mem _ _ _), ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, hy₁, zero_add]
    exact apply_empty_weightProjection (fun U => by
      rw [zeroForms, hyEmpty, Pi.single_zero, Pi.zero_apply]) _ T
  rw [map_add, ← sub_sub, ← hwdef, hyperDifferential_weightProjection,
    ← weightProjection_of_mem P.iSup_weightVectors_cochainTorus hwψ, ← map_sub, sub_eq_iff_eq_add.2
      hwsum, map_sum]
  exact sum_mem fun a _ => Submodule.mem_iSup_of_mem a (hCV a _ (b a).2)

/-- **Each degree of the hypercohomology of a twist of the functions by a character is
finite-dimensional.** -/
theorem finiteDimensional_hypercohomology_of_character (P : PeriodicComplex n) (e : P.carrier)
    (he : Function.Bijective fun f : functions n => f • e) (χ : EquivGroup Unit n 1 → ℂ)
    (hχ : ∀ h, P.rep h e = χ h • e) (hd : P.differential = 0) (q t : ℤ) (ε : ZMod 2) :
    FiniteDimensional ℂ (P.Hypercohomology q t ε) := by
  obtain ⟨V, hV, hVz⟩ := exists_fg_weight_cycles he (FractionRing (functions n)) hχ hd
    ((degreeCharacter n q t ε).comp (MonoidHom.inl _ ℤˣ))
  refine Submodule.finite_quotient_submoduleOf_iff.2
    ⟨V.map (P.homogeneousProjection q t ε), hV.map _, ?_⟩
  rintro z ⟨hzg, hzd⟩
  have hz₀ : ∀ T, z ∅ T = 0 := fun T => (hzg ∅ T).1 rfl
  obtain ⟨y, hy₀, -, hy⟩ := hVz z hz₀
    (fun s => by
      have h := (mem_gradedCochains_iff_weight.1 hzg).2 (s, 1)
      rwa [signedTorus, signedAction_one_right] at h)
    (by rw [← coverProjection_hyperDifferential hz₀]; exact hzd)
  refine Submodule.mem_sup.2 ⟨_, Submodule.mem_map_of_mem hy,
    P.coverProjection (P.hyperDifferential (P.homogeneousProjection q (t - 1) (ε + 1) y)),
    ⟨_, homogeneousProjection_mem _ _ _ _, rfl⟩, ?_⟩
  have h := hyperDifferential_homogeneousProjection (q := q) (t := t - 1) (ε := ε + 1) hy₀
  rw [sub_add_cancel, add_assoc, show (1 + 1 : ZMod 2) = 0 from rfl, add_zero] at h
  rw [h, map_sub, homogeneousProjection_of_mem hzg,
    (mem_gradedCochains_iff_weight.1 (homogeneousProjection_mem _ _ _ _)).1, sub_add_cancel]

end OblomkovRozansky.PeriodicComplex
