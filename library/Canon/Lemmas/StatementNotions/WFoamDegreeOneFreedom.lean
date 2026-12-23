import Canon.Lemmas.KashiwaraVergne.Symmetry
import Canon.Lemmas.KashiwaraVergne.TauSolution
import Canon.Lemmas.WFoam.Translate.TwistAssociator
import Canon.Lemmas.WFoam.Translate.NormalisedSolution
import Canon.Lemmas.WFoam.SKTG.Normalisation

/-!
# The freedom in degree one of the solutions of (11), (17) and (19)

With `F = exp u` also every `F exp (c t)`, `t = (y, x)`, solves the Kashiwara–Vergne equations,
the twist equation and the associator equation of Bar-Natan–Dancso II, Section 4.8. Its part of
degree one is that of `F` plus `c t`. So for every horizontal chord associator these three
equations have solutions whose second series has a term of degree one, beside the normalised one:
they do not by themselves pick the solutions of the compatible expansions, whose degree one part
the value on the noose fixes.

## Main results

* `WFoamB.IsTwistSolution.bch_smul_tTuple`, `WFoamB.IsAssociatorSolution.bch_smul_tTuple`: the
  two equations are kept by `F ↦ F exp (c t)`.
* `WFoamB.exists_not_normalised_isSolution`: a solution of all three equations that is not
  normalised.
* `WFoamB.not_forall_isCompatible_iff_twist_associator`: a correspondence that attaches to the
  vertex value its automorphism does not match compatibility with the two equations alone.
-/

open GradedCompletion FreeAlgebra

namespace WFoamB

open KV KV.Ass

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The derivation of `c t`, `t = (y, x)`, kills `x + y`. -/
theorem tupleDer_smul_tTuple_sum (c : K) :
    tupleDer (c • tTuple K) (gen 0 + gen 1) = 0 := by
  rw [tupleDer_smul, LinearMap.smul_apply, map_add, tupleDer_gen, tupleDer_gen]
  simp [tTuple]

/-- `F exp (c t)` sends `x + y` where `F` does and has the same Jacobian cocycle, so it solves
the generalized Kashiwara–Vergne problem with `F`. -/
theorem isSolution_bch_smul_tTuple {u : tder K 2} (hu : IsSolution u) (c : K) :
    IsSolution ⟨bch (u : Fin 2 → Ass K (Fin 2)) (c • tTuple K),
      bch_mem_tder u.2 (Submodule.smul_mem _ _ tTuple_mem_tder)⟩ := by
  have ht : c • tTuple K ∈ tder K 2 := Submodule.smul_mem _ _ tTuple_mem_tder
  have hE : tanExp (bch (u : Fin 2 → Ass K (Fin 2)) (c • tTuple K)) =
      tanExp (u : Fin 2 → Ass K (Fin 2)) * tanExp (c • tTuple K) :=
    tanExp_bch (tder_le_tupleDegGE_one 2 u.2) (tder_le_tupleDegGE_one 2 ht)
  refine ⟨?_, ?_⟩
  · rw [hE, Module.End.mul_apply,
      tanExp_apply_of_tupleDer_eq_zero _ (tupleDer_smul_tTuple_sum c)]
    exact hu.1
  · obtain ⟨a, ha0, ha⟩ := hu.2
    refine ⟨a, ha0, ?_⟩
    rw [jac_of_tanExp_eq_mul u.2 ht (bch_mem_tder u.2 ht) hE, jac_smul_tTuple, map_zero, add_zero]
    exact ha

/-- The twist equation is kept by `F ↦ F exp (c t)`. -/
theorem IsTwistSolution.bch_smul_tTuple {u : tder K 2} (hu : IsTwistSolution u) (c : K) :
    IsTwistSolution ⟨bch (u : Fin 2 → Ass K (Fin 2)) (c • tTuple K),
      bch_mem_tder u.2 (Submodule.smul_mem _ _ tTuple_mem_tder)⟩ := by
  have ht : c • tTuple K ∈ tder K 2 := Submodule.smul_mem _ _ tTuple_mem_tder
  rw [isTwistSolution_iff_tau_eq] at hu ⊢
  simp only [tau] at hu ⊢
  rw [tanExp_bch (tder_le_tupleDegGE_one 2 u.2) (tder_le_tupleDegGE_one 2 ht)]
  have hS : (subst ![gen 1, gen 0] : Module.End K (Ass K (Fin 2))) * subst ![gen 1, gen 0] = 1 :=
    LinearMap.ext fun f => subst_swap_subst_swap f
  have hswap : tanExp (c • tTuple K) * subst ![gen 1, gen 0] =
      subst ![gen 1, gen 0] * tanExp (c • tTuple K) := by
    conv_lhs => rw [show tanExp (c • tTuple K) = _ from (subst_swap_mul_tanExp_smul_t c).symm]
    rw [mul_assoc, hS, mul_one]
    rfl
  have hcomm : Commute (tanExp (c • tTuple K)) (tanExp (-(1 / 2 : K) • tTuple K)) := by
    refine commute_tanExp_of_commute ?_
    rw [tupleDer_smul, tupleDer_smul]
    exact ((Commute.refl _).smul_left _).smul_right _
  set F := tanExp (u : Fin 2 → Ass K (Fin 2))
  set E := tanExp (c • tTuple K)
  set E' := tanExp (-(1 / 2 : K) • tTuple K) with hE'
  set S : Module.End K (Ass K (Fin 2)) := subst ![gen 1, gen 0]
  set R := tanExp (![gen 1, 0] : Fin 2 → Ass K (Fin 2))
  change R * (S * (F * E) * S) * E' = F * E
  change R * (S * F * S) * E' = F at hu
  calc R * (S * (F * E) * S) * E' = R * (S * F * S) * (E * E') := by
        simp only [mul_assoc]
        rw [← mul_assoc E S, hswap, mul_assoc]
    _ = R * (S * F * S) * E' * E := by rw [hcomm.eq, ← mul_assoc]
    _ = F * E := by rw [hu]

omit [CharZero K] in
/-- The images of `t` under the four maps of strands of the associator equation. -/
theorem ins_smul_tTuple_values (c : K) :
    ins ![some 1, some 1, some 0] (c • tTuple K) =
        c • (infBraid K 3 0 2 + infBraid K 3 1 2) ∧
      ins ![some 1, some 0, none] (c • tTuple K) = c • infBraid K 3 0 1 ∧
      ins ![none, some 1, some 0] (c • tTuple K) = c • infBraid K 3 1 2 ∧
      ins ![some 1, some 0, some 0] (c • tTuple K) =
        c • (infBraid K 3 0 1 + infBraid K 3 0 2) := by
  have hs : ∀ (s : Fin 3 → Option (Fin 2)) (l : Fin 2), subst (strandSum K s) (gen l) =
      ∑ i, if s i = some l then gen i else 0 := fun s l => by
    rw [subst_gen_of_coeff_nil (coeff_nil_strandSum s l), strandSum, Finset.sum_filter]
  have he : ∀ (s : Fin 3 → Option (Fin 2)) (a : Fin 2 → Ass K (Fin 2)) (i : Fin 3),
      ins s a i = (s i).elim 0 fun j => subst (strandSum K s) (a j) := fun _ _ _ => rfl
  simp only [ins_smul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> funext i <;> fin_cases i <;>
    simp [he, hs, tTuple, Fin.sum_univ_three, infBraid]

/-- The computation in a group: the factors `e₁`, `e₂`, `e₃`, `e₄` of `e^{ct}` drop out of the
product of the associator equation. -/
private theorem associator_aux {G : Type*} [Group G] {e1 e2 e3 e4 A B C D ec P : G}
    (h12 : e2 * e1 = ec) (h34 : e3 * e4 = ec) (hA : Commute e2 A) (hD : Commute e3 D)
    (hP : A⁻¹ * B⁻¹ * C * D = P) (hc : Commute ec P) :
    (A * e1)⁻¹ * (B * e2)⁻¹ * (C * e3) * (D * e4) = P := by
  calc (A * e1)⁻¹ * (B * e2)⁻¹ * (C * e3) * (D * e4)
      = e1⁻¹ * (A⁻¹ * e2⁻¹) * (B⁻¹ * C) * (e3 * D) * e4 := by group
    _ = e1⁻¹ * (e2⁻¹ * A⁻¹) * (B⁻¹ * C) * (D * e3) * e4 := by
        rw [hA.inv_left.inv_right.eq, hD.eq]
    _ = (e2 * e1)⁻¹ * (A⁻¹ * B⁻¹ * C * D) * (e3 * e4) := by group
    _ = P := by rw [h12, h34, hP, hc.inv_left.eq, inv_mul_cancel_right]

/-- The tangential automorphism `exp a`, as a unit of the ring of operators. -/
private noncomputable def expUnit (a : Fin 3 → Ass K (Fin 3)) :
    (Module.End K (Ass K (Fin 3)))ˣ :=
  ⟨tanExp a, tanExp (-a), tanExp_mul_tanExp_neg a, tanExp_neg_mul_tanExp a⟩

/-- The associator equation is kept by `F ↦ F exp (c t)`: its right side is conjugated by
`exp (c (t¹² + t¹³ + t²³))`, which commutes with the special automorphisms. -/
theorem IsAssociatorSolution.bch_smul_tTuple {Φ : Ass K (Fin 3)} {u : tder K 2}
    (hu : IsAssociatorSolution Φ u) (c : K) :
    IsAssociatorSolution Φ ⟨bch (u : Fin 2 → Ass K (Fin 2)) (c • tTuple K),
      bch_mem_tder u.2 (Submodule.smul_mem _ _ tTuple_mem_tder)⟩ := by
  obtain ⟨φ, hφ, D, hD, h1, h2, h3, h4⟩ := hu
  refine ⟨φ, hφ, D, hD, h1, h2, h3, ?_⟩
  have ht : c • tTuple K ∈ tder K 2 := Submodule.smul_mem _ _ tTuple_mem_tder
  let U := expUnit (K := K)
  have hU : ∀ {a b}, Commute (tupleDer a) (tupleDer b) → Commute (U a) (U b) :=
    fun h => Units.ext (commute_tanExp_of_commute h).eq
  have hadd : ∀ {a b}, Commute (tupleDer a) (tupleDer b) → U (a + b) = U a * U b :=
    fun {a b} h => Units.ext (tanExp_add_of_commute a b h)
  have hins : ∀ s : Fin 3 → Option (Fin 2),
      U (ins s (bch (u : Fin 2 → Ass K (Fin 2)) (c • tTuple K))) =
        U (ins s (u : Fin 2 → Ass K (Fin 2))) * U (ins s (c • tTuple K)) := fun s => by
    refine Units.ext ?_
    show tanExp (ins s (bch _ _)) = tanExp _ * tanExp _
    rw [ins_bch, tanExp_bch (tder_le_tupleDegGE_one 3 (ins_mem_tder _ u.2))
      (tder_le_tupleDegGE_one 3 (ins_mem_tder _ ht))]
  obtain ⟨k1, k2, k3, k4⟩ := ins_smul_tTuple_values c
  have hg : tupleDer (c • tTuple K) (∑ l, gen l) = 0 := by
    rw [Fin.sum_univ_two]
    exact tupleDer_smul_tTuple_sum c
  set T := c • (infBraid K 3 0 1 + infBraid K 3 0 2 + infBraid K 3 1 2) with hT
  have h12 : U (ins ![some 1, some 0, none] (c • tTuple K)) *
      U (ins ![some 1, some 1, some 0] (c • tTuple K)) = U T := by
    rw [k1, k2, ← hadd, ← smul_add, ← add_assoc]
    rw [tupleDer_smul, tupleDer_smul]
    exact ((commute_tupleDer_infBraid_add (K := K) (n := 3) (i := 0) (j := 1) (l := 2)
      (by decide) (by decide) (by decide)).smul_left _).smul_right _
  have h34 : U (ins ![none, some 1, some 0] (c • tTuple K)) *
      U (ins ![some 1, some 0, some 0] (c • tTuple K)) = U T := by
    rw [k3, k4, ← hadd, ← smul_add, add_comm]
    rw [tupleDer_smul, tupleDer_smul]
    have hc := commute_tupleDer_infBraid_add (K := K) (n := 3) (i := 1) (j := 2) (l := 0)
      (by decide) (by decide) (by decide)
    rw [infBraid_comm 3 1 0, infBraid_comm 3 2 0] at hc
    exact (hc.smul_left _).smul_right _
  have hA : Commute (U (ins ![some 1, some 0, none] (c • tTuple K)))
      (U (ins ![some 1, some 1, some 0] (u : Fin 2 → Ass K (Fin 2)))) :=
    hU (commute_tupleDer_ins_of_special ![some 1, some 1, some 0] ![some 1, some 0, none] 1
      (fun i => by fin_cases i <;> simp) hg _)
  have hD' : Commute (U (ins ![none, some 1, some 0] (c • tTuple K)))
      (U (ins ![some 1, some 0, some 0] (u : Fin 2 → Ass K (Fin 2)))) :=
    hU (commute_tupleDer_ins_of_special ![some 1, some 0, some 0] ![none, some 1, some 0] 0
      (fun i => by fin_cases i <;> simp) hg _)
  have hc : Commute (U T) (U D) := by
    refine hU ?_
    rw [hT, tupleDer_smul]
    exact (commute_tupleDer_infBraid_sum h2).smul_left _
  have hP : (U (ins ![some 1, some 1, some 0] (u : Fin 2 → Ass K (Fin 2))))⁻¹ *
      (U (ins ![some 1, some 0, none] (u : Fin 2 → Ass K (Fin 2))))⁻¹ *
      U (ins ![none, some 1, some 0] (u : Fin 2 → Ass K (Fin 2))) *
      U (ins ![some 1, some 0, some 0] (u : Fin 2 → Ass K (Fin 2))) = U D := by
    refine Units.ext ?_
    simp only [Units.val_mul]
    exact h4.symm
  have key := associator_aux h12 h34 hA hD' hP hc
  rw [← hins, ← hins, ← hins, ← hins] at key
  have key' := congrArg Units.val key
  simp only [Units.val_mul] at key'
  exact key'.symm

/-- **The three equations do not normalise the degree one part**: for every horizontal chord
associator some solution of the Kashiwara–Vergne equations, the twist equation and the
associator equation has a second series with a term of degree one. -/
theorem exists_not_normalised_isSolution {Φ : Ass K (Fin 3)}
    (hA : IsHorizontalChordAssociator Φ) :
    ∃ u : tder K 2, IsSolution u ∧ IsTwistSolution u ∧ IsAssociatorSolution Φ u ∧
      component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) ≠ 0 := by
  obtain ⟨u, hu, htw, hass, h1⟩ := exists_normalised_isSolution hA
  refine ⟨_, isSolution_bch_smul_tTuple hu 1, htw.bch_smul_tTuple 1, hass.bch_smul_tTuple 1,
    fun h => one_ne_zero (α := K) ?_⟩
  have h' := (component_one_eq_zero_iff _).1 h
  rw [coeff_singleton_bch (tder_le_tupleDegGE_one 2 u.2)
    (tder_le_tupleDegGE_one 2 (Submodule.smul_mem _ _ tTuple_mem_tder)),
    (component_one_eq_zero_iff u).1 h1] at h'
  simp [tTuple, coeff_gen] at h'


/-- **Compatibility is more than the equations (17) and (19)**: let the value of `Zᵘ` on the
noose be the standard one and let `Φ` be a horizontal chord associator. Then no bijection of the
group-like v-small expansions with the solutions, sending an expansion to the automorphism of its
vertex value, makes the compatible expansions correspond to all the solutions of the twist
equation and the associator equation for `Φ`. -/
theorem not_forall_isCompatible_iff_twist_associator
    {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m} (hn : IsNooseValue K Zu)
    {Φ : Ass K (Fin 3)} (hA : IsHorizontalChordAssociator Φ)
    (e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
        IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
          (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
          ArrowSpace.IsVSmall K true Z} ≃ {u : tder K 2 // IsSolution u})
    (he : ∀ Z, ∃ V : GradedCompletion (ArrowAlgebra.degreePart K 2),
      ArrowSpace.IsVertexValue K true Z.1 V ∧ IsVertexTangentialAut V (e Z).1) :
    ¬ ∀ Z, IsCompatible K Zu Z.1 ↔
      IsTwistSolution (e Z).1 ∧ IsAssociatorSolution Φ (e Z).1 := fun h => by
  obtain ⟨u, hu, htw, hass, hne⟩ := exists_not_normalised_isSolution hA
  obtain ⟨Z, hZ⟩ := e.surjective ⟨u, hu⟩
  have hc : IsCompatible K Zu Z.1 := (h Z).2 (by rw [hZ]; exact ⟨htw, hass⟩)
  obtain ⟨b, D, hb⟩ := Z.2.2.2
  obtain ⟨V, hV, hVu⟩ := he Z
  obtain rfl := ArrowSpace.eq_of_isVertexValue hV hb
  rw [hZ] at hVu
  exact hne (hc.component_one_eq_zero hn Z.2.1 Z.2.2.1 hV hu hVu)

end WFoamB
