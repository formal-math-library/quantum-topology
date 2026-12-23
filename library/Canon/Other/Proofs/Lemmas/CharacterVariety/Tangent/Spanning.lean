import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.WordTwist
import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceIdentities

/-!
# Twist derivations span the tangent space at an irreducible character

Derivations at the character of a representation of full span of a surface group with the values
of twists along loops whose traces generate the coordinate ring span all derivations there, as
Goldman's pairing is non-degenerate. So a function in the
maximal ideal that they kill is in its square.

## Main results

* `pointDerivations_eq_span_of_twist`: the span;
* `mem_sq_of_span`: the functions killed by a spanning family.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety.Tangent

universe u

variable {π : Type u} [Group π] {g : ℕ} {ρ : π →* SL(2, ℂ)}

/-- The traces of increasing products of generators generate the coordinate ring. -/
theorem adjoin_traces_sortedProd {n : ℕ} {w : Fin n → π}
    (hw : Subgroup.closure (Set.range w) = ⊤) :
    Algebra.adjoin ℂ (Set.range fun s : Finset (Fin n) =>
      regularTraceFunction π ((s.sort (· ≤ ·)).map w).prod) = ⊤ := by
  set T := Algebra.adjoin ℂ (Set.range fun s : Finset (Fin n) =>
    regularTraceFunction π ((s.sort (· ≤ ·)).map w).prod)
  rw [eq_top_iff, ← adjoin_regularTraceFunction, Algebra.adjoin_le_iff]
  rintro _ ⟨z, rfl⟩
  let M : π →* SL(2, characterVariety π → ℂ) :=
    { toFun := fun z => ⟨Matrix.of fun i j χ => (χ.2.choose z : M₂) i j, by
        funext χ
        rw [Matrix.det_fin_two]
        exact (Matrix.det_fin_two _).symm.trans (χ.2.choose z).2⟩
      map_one' := by
        ext i j χ
        fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun z z' => Subtype.ext <| Matrix.ext fun i j => funext fun χ => by
        show (χ.2.choose (z * z') : M₂) i j =
          ((Matrix.of fun i j (χ : characterVariety π) => (χ.2.choose z : M₂) i j) *
            Matrix.of fun i j (χ : characterVariety π) => (χ.2.choose z' : M₂) i j) i j χ
        simp [Matrix.mul_apply, Fin.sum_univ_two] }
  have hM : ∀ z, (M z : Matrix (Fin 2) (Fin 2) (characterVariety π → ℂ)).trace =
      (regularTraceFunction π z).1 := fun z => funext fun χ => by
    show (M z : Matrix (Fin 2) (Fin 2) (characterVariety π → ℂ)).trace χ = χ.1 z
    rw [← congrFun χ.2.choose_spec z, character, trace_fin_two, trace_fin_two]
    rfl
  have hz := trace_mem_of_sortedProd hw M (T := (T.map (coordinateRing π).val).toSubring)
    (fun s _ => ⟨_, Algebra.subset_adjoin ⟨s, rfl⟩, (hM _).symm⟩) z
  obtain ⟨t, ht, hte⟩ := hz
  rw [hM] at hte
  exact (Subtype.ext hte : t = regularTraceFunction π z) ▸ ht

variable [IsReduced (characterRing π)] {a b : Fin g → π}

/-- At a character of full span, derivations with non-zero multiples of the values of twists along
loops of patterns, each in its own system of standard generators, span all derivations when the
traces of these loops generate the coordinate ring. -/
theorem pointDerivations_eq_span_of_twist (h : IsStandardSurfaceGenerators a b)
    (hρ : Submodule.span ℂ (Set.range fun z => (ρ z : M₂)) = ⊤) {J : Type*}
    {A B : J → Fin g → π} (hsys : ∀ j, IsStandardSurfaceGenerators (A j) (B j))
    {P : J → Fin g → Bool × Bool}
    (hgen : Algebra.adjoin ℂ
      (Set.range fun j => regularTraceFunction π (handleLoop (A j) (B j) (P j))) = ⊤)
    {c : J → ℂ} (hc : ∀ j, c j ≠ 0) {D : J → Module.Dual ℂ (coordinateRing π)}
    (hD : ∀ j, D j ∈ pointDerivations (point ρ))
    (hv : ∀ j z, D j (regularTraceFunction π z) =
      c j * ((twistCocycle (P j) (hsys j) ρ).1 z * (ρ z : M₂)).trace) :
    pointDerivations (point ρ) = Submodule.span ℂ (Set.range D) := by
  refine le_antisymm ?_ (Submodule.span_le.2 (Set.range_subset_iff.2 hD))
  intro E hE
  have : Group.FG π := Group.fg_of_surjective h.surjective_generatorMap
  obtain ⟨u, hu, hEu⟩ := exists_cocycle_of_pointDerivation hρ hE
  let W : Submodule ℂ (cocycles ρ) :=
    LinearMap.range ((coboundary ρ).codRestrict (cocycles ρ) (coboundary_mem ρ)) ⊔
      Submodule.span ℂ (Set.range fun j => twistCocycle (P j) (hsys j) ρ)
  have hW : W = ⊤ := by
    by_contra hne
    obtain ⟨lam, hlam, hker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.2 hne) inferInstance
    have hkill : ∀ x ∈ W, lam x = 0 := fun x hx =>
      (Submodule.mem_bot ℂ).1 (hker ▸ Submodule.mem_map_of_mem (f := lam) hx)
    obtain ⟨v, hv'⟩ := exists_goldmanPairing_eq h lam fun X =>
      hkill _ (le_sup_left (α := Submodule ℂ (cocycles ρ)) ⟨X, rfl⟩)
    have hzero : ∀ j, (v.1 (handleLoop (A j) (B j) (P j)) *
        (ρ (handleLoop (A j) (B j) (P j)) : M₂)).trace = 0 := fun j => by
      obtain ⟨k, hk⟩ := exists_goldmanPairing_eq_smul (ρ := ρ) h (hsys j)
      rw [← neg_eq_zero, ← goldmanPairing_twistCocycle (P j) (hsys j), hk, LinearMap.smul_apply,
        LinearMap.smul_apply, hv', hkill _ (le_sup_right (α := Submodule ℂ (cocycles ρ))
          (Submodule.subset_span ⟨j, rfl⟩)), smul_zero]
    obtain ⟨V, hV, hVv⟩ := exists_mem_pointDerivations v.2
    have hV0 : V = 0 := pointDerivation_ext hV (Submodule.zero_mem _)
      hgen <| by
      rintro _ ⟨j, rfl⟩
      rw [hVv, hzero, LinearMap.zero_apply]
    obtain ⟨X, hX⟩ := exists_eq_coboundary hρ v.2 fun z => by rw [← hVv, hV0, LinearMap.zero_apply]
    refine hlam ?_
    rw [← hv', (goldmanPairing_eq_zero_iff h v).2 ⟨X, hX⟩]
  have hu' : (⟨u, hu⟩ : cocycles ρ) ∈ W := hW ▸ Submodule.mem_top
  obtain ⟨_, ⟨X, rfl⟩, y, hy, hsum⟩ := Submodule.mem_sup.1 hu'
  obtain ⟨r, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  have hmem : r.sum (fun j s => (s / c j) • D j) ∈ Submodule.span ℂ (Set.range D) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  convert hmem using 1
  refine pointDerivation_ext hE
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hD j)) adjoin_regularTraceFunction ?_
  rintro _ ⟨z, rfl⟩
  have hval := congrFun (congrArg Subtype.val hsum) z
  simp only [Finsupp.sum, Submodule.coe_add, Pi.add_apply, LinearMap.codRestrict_apply,
    coboundary_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
    Pi.smul_apply] at hval
  have hcob : ((adjointAction (ρ z) X - X) * (ρ z : M₂)).trace = 0 := by
    rw [sub_mul, trace_sub, adjointAction_mul_coe, trace_mul_comm, sub_self]
  rw [hEu, ← hval, add_mul, trace_add, hcob, zero_add, Finset.sum_mul, trace_sum, Finsupp.sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, hv, smul_mul_assoc, trace_smul, smul_eq_mul, smul_eq_mul]
  field_simp [hc j]

omit [IsReduced (characterRing π)] in
/-- If derivations at a character span all of them, a function vanishing there that they kill lies
in the square of the maximal ideal. -/
theorem mem_sq_of_span {χ : characterVariety π} {J : Type*}
    {D : J → Module.Dual ℂ (coordinateRing π)}
    (hspan : pointDerivations χ = Submodule.span ℂ (Set.range D)) {f : coordinateRing π}
    (hf : f.1 χ = 0) (h : ∀ j, D j f = 0) :
    f ∈ RingHom.ker ((Pi.evalAlgHom ℂ (fun _ => ℂ) χ).comp (coordinateRing π).val) ^ 2 := by
  set m := RingHom.ker ((Pi.evalAlgHom ℂ (fun _ => ℂ) χ).comp (coordinateRing π).val)
  by_contra hne
  let N : Submodule ℂ (coordinateRing π) :=
    (m ^ 2).restrictScalars ℂ ⊔ Submodule.span ℂ {1}
  have hfN : f ∉ N := fun hfN => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hfN
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hym : y.1 χ = 0 := (Ideal.pow_le_self two_ne_zero hy : y ∈ m)
    have hr : r = 0 := by simpa [hym] using hf
    exact hne (by simpa [hr] using hy)
  obtain ⟨φ, hφf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hfN inferInstance
  have hkill : ∀ x ∈ N, φ x = 0 := fun x hx =>
    (Submodule.mem_bot ℂ).1 (hker ▸ Submodule.mem_map_of_mem (f := φ) hx)
  have hφ : φ ∈ pointDerivations χ := fun x y => by
    have h1 : φ 1 = 0 := hkill 1 (Submodule.mem_sup_right (Submodule.subset_span rfl))
    have hsq : (x - x.1 χ • 1) * (y - y.1 χ • 1) ∈ m ^ 2 := by
      rw [pow_two]
      refine Ideal.mul_mem_mul ?_ ?_ <;> simp [m, RingHom.mem_ker]
    have h2 := hkill _ (Submodule.mem_sup_left hsq)
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub,
      map_smul, h1, smul_eq_mul] at h2
    linear_combination h2
  rw [hspan] at hφ
  refine hφf ((Submodule.span_le (p := LinearMap.ker
    (Module.Dual.eval ℂ (coordinateRing π) f))).2 ?_ hφ)
  rintro _ ⟨j, rfl⟩
  exact h j

omit [IsReduced (characterRing π)] in
/-- Evaluating a derivation of the coordinate ring at a character gives a derivation there. -/
theorem evalPoint_comp_derivation_mem (δ : Derivation ℂ (coordinateRing π) (coordinateRing π)) :
    (evalPoint ρ).toLinearMap.comp δ.toLinearMap ∈ pointDerivations (point ρ) := fun f h => by
  simp [evalPoint]

end Canon.CharacterVariety.Tangent
