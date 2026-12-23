import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedPair
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.PlatMembership

/-!
# The commutator of the first two full twists on three legs

The value of `⁅σ₁², σ₂²⁆` on any number of strands is its value on three legs placed in the first
three. Placing in the first legs adds legs of weight `0` on the right of all others, so it respects
the transmuted tensors, the braided core and the powers of the mixed form; so membership of the
value in the completion of the braided core reduces to three legs.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main definitions

* `Canon.FormalQuantumGroup.claspBead`: the bead of a full twist of two legs.
* `Canon.FormalQuantumGroup.borromeanBead`: the value of the commutator on three legs.

## Main results

* `Canon.FormalQuantumGroup.rootPlace_castLE_mem_evenMixedCompletion`: placing.
* `Canon.FormalQuantumGroup.IsStandardData.braidValue_commutator_sq_mem`: the reduction.
-/

noncomputable section

open scoped commutatorElement

namespace Canon.FormalQuantumGroup

open BraidGroup (natGen)

section Value

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {n : ℕ}

/-- The bead of a full twist of two legs. -/
def claspBead (p q : Fin n) : (RootPower D.a d n)ˣ := legBead h q p * legBead h p q

/-- The value of the commutator of the full twists of the first two and of the last two of three
legs. -/
def borromeanBead : (RootPower D.a d 3)ˣ :=
  (claspBead h 1 2)⁻¹ * (claspBead h 0 1)⁻¹ * claspBead h 1 2 * claspBead h 0 1

/-- The value of a squared generator. -/
theorem braidValue_sq_σ (i : Fin (n - 1)) :
    braidValue h (BraidGroup.σ i ^ 2) =
      claspBead h (BraidGroup.left i) (BraidGroup.right i) := by
  rw [sq, braidValue_mul, braidValue_σ, BraidGroup.toPerm_σ, Equiv.swap_inv, legPermute_legBead,
    Equiv.swap_apply_left, Equiv.swap_apply_right, claspBead]

/-- Values of pure braids multiply in the opposite order. -/
theorem braidValue_mul_of_toPerm_eq_one (g : BraidGroup n) {g' : BraidGroup n}
    (hg : BraidGroup.toPerm g' = 1) :
    braidValue h (g * g') = braidValue h g' * braidValue h g := by
  rw [braidValue_mul, hg, inv_one, map_one, MulAut.one_apply]

/-- The value of the inverse of a pure braid is the inverse. -/
theorem braidValue_inv_of_toPerm_eq_one {g : BraidGroup n} (hg : BraidGroup.toPerm g = 1) :
    braidValue h g⁻¹ = (braidValue h g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← braidValue_mul_of_toPerm_eq_one h g⁻¹ hg, inv_mul_cancel, braidValue_one]

/-- The value of `⁅σ₁², σ₂²⁆` is its value on three legs placed in the first three. -/
theorem braidValue_commutator_sq (hn : 3 ≤ n) :
    braidValue h ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆ =
      Units.map (rootPlace D.a d (Fin.castLEEmb hn)).toMonoidHom (borromeanBead h) := by
  have hp := BraidGroup.toPerm_natGen_sq n
  have hi : ∀ i, BraidGroup.toPerm (natGen n i ^ 2)⁻¹ = 1 := fun i ↦ by rw [map_inv, hp, inv_one]
  rw [commutatorElement_def, braidValue_mul_of_toPerm_eq_one h _ (hi 1),
    braidValue_mul_of_toPerm_eq_one h _ (hi 0), braidValue_mul_of_toPerm_eq_one h _ (hp 1),
    braidValue_inv_of_toPerm_eq_one h (hp 0), braidValue_inv_of_toPerm_eq_one h (hp 1),
    BraidGroup.natGen_of_lt (show 0 < n - 1 by omega),
    BraidGroup.natGen_of_lt (show 1 < n - 1 by omega), braidValue_sq_σ, braidValue_sq_σ]
  simp only [borromeanBead, claspBead, map_mul, map_inv, map_rootPlace_legBead, ← mul_assoc]
  rfl

/-- On at most two strands the commutator is trivial. -/
theorem braidValue_commutator_sq_of_lt (hn : n < 3) :
    braidValue h ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆ = 1 := by
  rw [show natGen n 1 = 1 from dif_neg (by omega), one_pow, commutatorElement_one_right,
    braidValue_one]

end Value

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  {m n : ℕ}

omit [Fintype I] [DecidableEq I] in
/-- A tensor placed in other legs is the tensor extended by `1`. -/
theorem rootPlace_legTensor (σ : Fin m ↪ Fin n) (x : Fin m → RootPower D.a d 1) :
    rootPlace D.a d σ (legTensor D.a d m x) = legTensor D.a d n (Function.extend σ x 1) := by
  classical
  have hone : legTensor D.a d n 1 = 1 := by simp [legTensor_apply]
  have hprod : ∀ L : List (Fin m),
      (L.map fun i ↦ rootPlace D.a d (singleLeg (σ i)) (x i)).prod =
        legTensor D.a d n (L.map fun i ↦ Pi.mulSingle (σ i) (x i)).prod := fun L ↦ by
    induction L with
    | nil => simp [hone]
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
        ← legTensor_mulSingle, legTensor_mul]
      rfl
  rw [legTensor_apply, List.ofFn_eq_map, map_list_prod, List.map_map,
    show (rootPlace D.a d σ ∘ fun i ↦ rootPlace D.a d (singleLeg i) (x i)) =
        fun i ↦ rootPlace D.a d (singleLeg (σ i)) (x i) from funext fun i ↦ by
      rw [Function.comp_apply, rootPlace_rootPlace]
      congr 2,
    hprod]
  congr 1
  funext j
  rw [Pi.list_prod_apply, List.map_map]
  by_cases hj : ∃ i, σ i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [σ.injective.extend_apply, List.prod_map_eq_pow_single i _ fun l hl _ ↦
      by simp [Pi.mulSingle_eq_of_ne (σ.injective.ne hl).symm],
      List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange i), pow_one]
    simp
  · rw [Function.extend_apply' _ _ _ hj, Pi.one_apply]
    refine List.prod_eq_one fun y hy ↦ ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
    simp [Pi.mulSingle_eq_of_ne fun e : j = σ l ↦ hj ⟨l, e.symm⟩]

/-- A transmuted basis element placed in the first legs is the one of the index extended by the
empty monomial. -/
theorem rootPlace_castLE_braidedBasis (hn : m ≤ n) (J : Fin m → PBWIndex w) :
    rootPlace D.a d (Fin.castLEEmb hn) (braidedBasis (evenMonomial D d w) (pbwWeight D) J) =
      braidedBasis (evenMonomial D d w) (pbwWeight D)
        (Function.extend (Fin.castLEEmb hn) J fun _ ↦ (0, 0, 0)) := by
  set J' := Function.extend (Fin.castLEEmb hn) J fun _ ↦ ((0, 0, 0) : PBWIndex w) with hJ'
  have hout : ∀ j : Fin n, m ≤ (j : ℕ) → J' j = (0, 0, 0) := fun j hj ↦ by
    rw [hJ', Function.extend_apply']
    rintro ⟨l, rfl⟩
    exact absurd l.2 (not_lt.2 hj)
  rw [braidedBasis, braidedBasis, transmutedTensor_apply, transmutedTensor_apply,
    rootPlace_legTensor]
  congr 1
  funext j
  by_cases hj : (j : ℕ) < m
  · obtain ⟨i, rfl⟩ : ∃ i, Fin.castLEEmb hn i = j := ⟨⟨j, hj⟩, rfl⟩
    have hi : J' (Fin.castLEEmb hn i) = J i :=
      (Fin.castLEEmb hn).injective.extend_apply _ _ _
    rw [(Fin.castLEEmb hn).injective.extend_apply, hi]
    congr 1
    simp only [weightTail, Function.comp_apply]
    congr 2
    refine (Finset.sum_subset (s₁ := (Finset.Ioi i).map (Fin.castLEEmb hn)) ?_ ?_).symm.trans
      ?_ |>.symm
    · intro l hl
      obtain ⟨l, hl', rfl⟩ := Finset.mem_map.1 hl
      simpa using hl'
    · intro l hl hl'
      rw [hout l (not_lt.1 fun hlt ↦ hl' (Finset.mem_map.2
        ⟨⟨l, hlt⟩, by simpa [Fin.lt_def] using hl, rfl⟩)), pbwWeight_zero]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [hJ', (Fin.castLEEmb hn).injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ fun ⟨l, e⟩ ↦ hj (e ▸ l.2), Pi.one_apply]
    simp only [weightTail, Function.comp_apply, hout j (not_lt.1 hj), evenMonomial_zero]
    rw [Finset.sum_eq_zero fun l hl ↦ by
      rw [hout l ((not_lt.1 hj).trans (Fin.lt_def.1 (Finset.mem_Ioi.1 hl)).le), pbwWeight_zero],
      K_zero_eq_one, map_one, one_mul]

/-- Placing in the first legs takes the braided core into the braided core. -/
theorem rootPlace_castLE_mem_braidedCore (hn : m ≤ n) {x : RootPower D.a d m}
    (hx : x ∈ braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) m) :
    rootPlace D.a d (Fin.castLEEmb hn) x ∈
      braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) n := by
  refine map_mem_integralPart (rootPlace D.a d (Fin.castLEEmb hn)).toLinearMap (fun J ↦ ?_)
    (fun J ↦ ?_) hx <;>
    rw [AlgHom.toLinearMap_apply, rootPlace_castLE_braidedBasis]
  · exact Submodule.subset_span ⟨_, rfl⟩
  · refine Submodule.subset_span ⟨Function.extend (Fin.castLEEmb hn) J fun _ ↦ (0, 0, 0), ?_⟩
    dsimp only
    refine congrArg (· • _) ?_
    refine (Finset.prod_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hn)))
      fun j _ hj ↦ ?_).symm.trans ?_
    · rw [Function.extend_apply' _ _ _ fun ⟨l, e⟩ ↦
        hj (Finset.mem_map.2 ⟨l, Finset.mem_univ l, e⟩), pbwScaleRoot_zero]
    · rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [(Fin.castLEEmb hn).injective.extend_apply]

/-- Placing takes the powers of the mixed form into each other. -/
theorem rootPlace_mem_mixedPower (σ : Fin m ↪ Fin n) {x : RootPower D.a d m}
    (hx : x ∈ mixedPower D d w m) : rootPlace D.a d σ x ∈ mixedPower D d w n := by
  refine map_mem_parameterSpan (rootPlace D.a d σ).toLinearMap (fun J ↦ ?_) hx
  rw [AlgHom.toLinearMap_apply, rootPlace_legTensor]
  refine Submodule.subset_span ⟨Function.extend σ J fun _ ↦ (0, 0, 0), ?_⟩
  dsimp only
  congr 1
  funext j
  by_cases hj : ∃ i, σ i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [σ.injective.extend_apply, σ.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]
    simp [mixedMonomial, K_zero_eq_one, pbwMonomial_zero, formalParameterHom_halfScale_zero]

/-- Placing in the first legs respects the completions of the braided core with the mixed form. -/
theorem rootPlace_castLE_mem_evenMixedCompletion (hn : m ≤ n) {x : RootPower D.a d m}
    (hx : x ∈ evenMixedCompletion D d w m) :
    rootPlace D.a d (Fin.castLEEmb hn) x ∈ evenMixedCompletion D d w n :=
  map_mem_mixedCompletion (rootPlace D.a d (Fin.castLEEmb hn)).toLinearMap
    (fun _ hy ↦ rootPlace_castLE_mem_braidedCore hn hy)
    (fun _ hy ↦ rootPlace_mem_mixedPower _ hy) hx

variable (h : IsStandardData D d w)

/-- If the value on three legs and its inverse lie in the completion, so does the value of
`⁅σ₁², σ₂²⁆` on any number of strands, with its inverse. -/
theorem IsStandardData.braidValue_commutator_sq_mem
    (h3 : (borromeanBead h : RootPower D.a d 3) ∈ evenMixedCompletion D d w 3)
    (h3' : ((borromeanBead h)⁻¹ : (RootPower D.a d 3)ˣ).val ∈ evenMixedCompletion D d w 3) :
    (braidValue h ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆ : RootPower D.a d n) ∈
        evenMixedCompletion D d w n ∧
      ((braidValue h ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆)⁻¹ : (RootPower D.a d n)ˣ).val ∈
        evenMixedCompletion D d w n := by
  rcases lt_or_ge n 3 with hn | hn
  · rw [braidValue_commutator_sq_of_lt h hn, inv_one, Units.val_one]
    exact ⟨mem_mixedCompletion_of_mem one_mem_braidedCore_evenMonomial (one_mem_mixedPower n),
      mem_mixedCompletion_of_mem one_mem_braidedCore_evenMonomial (one_mem_mixedPower n)⟩
  · rw [braidValue_commutator_sq h hn, ← map_inv, Units.coe_map, Units.coe_map]
    exact ⟨rootPlace_castLE_mem_evenMixedCompletion hn h3,
      rootPlace_castLE_mem_evenMixedCompletion hn h3'⟩

end Canon.FormalQuantumGroup

end
