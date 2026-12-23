import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.RelativeCohomology.EvalChain

/-!
# The class modulo two of an integral chain

An integral chain whose boundary is the sum of an even chain and a chain in `S` has a class in the
homology of `(X, S)` modulo two.  If the class is zero, then the chain is the sum of a boundary, an
even chain and a chain in `S`, and every relative cocycle modulo two vanishes on it.

## Main definitions

* `AlgebraicTopology.IsModTwoCycle`: the integral chains that are relative cycles modulo two.
* `AlgebraicTopology.modTwoClass`: the class modulo two of an integral chain.

## Main results

* `AlgebraicTopology.map_modTwoClass`: restriction keeps the classes of chains.
* `AlgebraicTopology.linearCombination_eq_zero_of_modTwoClass_eq_zero`: relative cocycles vanish on
  chains with the class zero.
-/

open CategoryTheory Set

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {S T : Set X} {n : ℕ}

/-- The reduction modulo two of an integral chain, as a relative chain. -/
def modTwoChain (S : Set X) (n : ℕ) :
    singularChain X n →+ (relativeChainComplex (ZMod 2) univ S (subset_univ S)).X n :=
  (relativeChainComplex.changeCoeff (Int.castRingHom (ZMod 2)) univ S (subset_univ S) n).comp
    (toRelativeChain S n).toAddMonoidHom

/-- The class modulo two of an integral chain in the homology of `(X, S)`. -/
def modTwoClass (S : Set X) (n : ℕ) (c : singularChain X n) :
    relativeHomology (ZMod 2) (univ : Set X) S (subset_univ S) n :=
  cycleClass (ZMod 2) (relativeChainComplex (ZMod 2) univ S (subset_univ S)) n (modTwoChain S n c)

/-- An integral chain is a relative cycle modulo two if its boundary is the sum of an even chain
and a chain in the subset. -/
def IsModTwoCycle (S : Set X) (c : singularChain X (n + 1)) : Prop :=
  ∃ b : singularChain X n, ∃ s ∈ singularChainsIn X S n,
    singularChainBoundary X (n + 1) c = (2 : ℤ) • b + s

/-- Reduction modulo two commutes with the boundary. -/
theorem modTwoChain_singularChainBoundary (w : singularChain X (n + 1)) :
    modTwoChain S n (singularChainBoundary X (n + 1) w) =
      ((relativeChainComplex (ZMod 2) univ S (subset_univ S)).d (n + 1) n).hom
        (modTwoChain S (n + 1) w) :=
  (congrArg _ (toRelativeChain_singularChainBoundary S n w)).trans
    (relativeChainComplex.changeCoeff_d _ _ _)

/-- Even chains and chains in the subset have the reduction zero. -/
theorem modTwoChain_two_smul_add (b : singularChain X n) {s : singularChain X n}
    (hs : s ∈ singularChainsIn X S n) : modTwoChain S n ((2 : ℤ) • b + s) = 0 := by
  have h : modTwoChain S n s = 0 :=
    (congrArg (relativeChainComplex.changeCoeff (Int.castRingHom (ZMod 2)) univ S _ n)
      (toRelativeChain_eq_zero_of_mem S n hs)).trans (map_zero _)
  have h2 (y : (relativeChainComplex (ZMod 2) univ S (subset_univ S)).X n) : y + y = 0 := by
    rw [← two_nsmul, ZModModule.char_nsmul_eq_zero]
  rw [map_add, h, add_zero, two_zsmul, map_add, h2]

/-- The reduction of a relative cycle modulo two is a cycle. -/
theorem IsModTwoCycle.isCycle {c : singularChain X (n + 1)} (hc : IsModTwoCycle S c) :
    IsCycle (ZMod 2) (relativeChainComplex (ZMod 2) univ S (subset_univ S)) (n + 1)
      (modTwoChain S (n + 1) c) := by
  obtain ⟨b, s, hs, h⟩ := hc
  rw [isCycle_succ_iff, ← modTwoChain_singularChainBoundary]
  exact (congrArg _ h).trans (modTwoChain_two_smul_add b hs)

/-- A cycle modulo two relative to a subset is one relative to every larger subset. -/
theorem IsModTwoCycle.mono {c : singularChain X (n + 1)} (hc : IsModTwoCycle S c) (h : S ⊆ T) :
    IsModTwoCycle T c := by
  obtain ⟨b, s, hs, hb⟩ := hc
  exact ⟨b, s, singularChainsIn_mono h n hs, hb⟩

/-- The class of a difference. -/
theorem modTwoClass_sub {c c' : singularChain X (n + 1)} (hc : IsModTwoCycle S c)
    (hc' : IsModTwoCycle S c') :
    modTwoClass S (n + 1) (c - c') = modTwoClass S (n + 1) c - modTwoClass S (n + 1) c' := by
  unfold modTwoClass
  rw [map_sub]
  exact cycleClass_sub (ZMod 2) (n + 1) _ _ hc.isCycle hc'.isCycle

/-- A chain in the subset has the class zero. -/
theorem modTwoClass_eq_zero_of_mem {c : singularChain X n} (hc : c ∈ singularChainsIn X S n) :
    modTwoClass S n c = 0 := by
  have h := modTwoChain_two_smul_add (S := S) 0 hc
  rw [smul_zero, zero_add] at h
  unfold modTwoClass
  rw [h]
  exact cycleClass_zero (ZMod 2) n

/-- Every relative chain modulo two is the reduction of an integral chain. -/
theorem modTwoChain_surjective : Function.Surjective (modTwoChain S n) := by
  intro y
  obtain ⟨y, rfl⟩ := toRelativeChainComplex_f_surjective univ S (subset_univ S) n (ZMod 2) y
  obtain ⟨c, hc⟩ := Finsupp.mapRange_surjective (Int.castRingHom (ZMod 2)) (map_zero _)
    ZMod.intCast_surjective (singularChainLinearEquivFinsupp (ZMod 2) (univ : Set X) n y)
  obtain ⟨x, hx⟩ := toRelativeChain_surjective S n
    (((toRelativeChainComplex ℤ univ S (subset_univ S)).f n).hom
      ((singularChainLinearEquivFinsupp ℤ (univ : Set X) n).symm c))
  refine ⟨x, (congrArg (relativeChainComplex.changeCoeff (Int.castRingHom (ZMod 2)) univ S _ n)
    hx).trans ((relativeChainComplex.changeCoeff_toRelativeChainComplex _ _ _).trans
      (congrArg _ ?_))⟩
  change (singularChainLinearEquivFinsupp (ZMod 2) (univ : Set X) n).symm
    (Finsupp.mapRange (Int.castRingHom (ZMod 2)) (map_zero _)
      (singularChainLinearEquivFinsupp ℤ (univ : Set X) n
        ((singularChainLinearEquivFinsupp ℤ (univ : Set X) n).symm c))) = y
  rw [LinearEquiv.apply_symm_apply, hc, LinearEquiv.symm_apply_apply]

/-- An integral chain with the reduction zero is the sum of an even chain and a chain in the
subset. -/
theorem exists_of_modTwoChain_eq_zero {c : singularChain X n} (h : modTwoChain S n c = 0) :
    ∃ b : singularChain X n, ∃ s ∈ singularChainsIn X S n, c = (2 : ℤ) • b + s := by
  obtain ⟨u, hu⟩ := relativeChainComplex.exists_basis ℤ (univ : Set X) S (subset_univ S) n
  obtain ⟨v, hv⟩ := relativeChainComplex.exists_basis (ZMod 2) (univ : Set X) S (subset_univ S) n
  let ρ := Int.castRingHom (ZMod 2)
  have key : (relativeChainComplex.changeCoeff ρ univ S (subset_univ S) n).comp
      u.repr.symm.toAddEquiv.toAddMonoidHom = v.repr.symm.toAddEquiv.toAddMonoidHom.comp
        (Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom) := by
    refine Finsupp.addHom_ext fun s r => ?_
    change relativeChainComplex.changeCoeff ρ univ S _ n (u.repr.symm (Finsupp.single s r)) =
      v.repr.symm (Finsupp.mapRange ρ (map_zero ρ) (Finsupp.single s r))
    rw [Finsupp.mapRange_single, Module.Basis.repr_symm_single, Module.Basis.repr_symm_single,
      relativeChainComplex.changeCoeff_smul, hu, hv,
      relativeChainComplex.changeCoeff_toRelativeChainComplex,
      singularChainComplexB.changeCoeff_ofSimplex]
  -- all coefficients are even
  have h0 : Finsupp.mapRange ρ (map_zero ρ) (u.repr (toRelativeChain S n c)) = 0 := by
    refine v.repr.symm.injective (Eq.trans ?_ (map_zero _).symm)
    refine (DFunLike.congr_fun key (u.repr (toRelativeChain S n c))).symm.trans ?_
    exact (congrArg (relativeChainComplex.changeCoeff ρ univ S (subset_univ S) n)
      (u.repr.symm_apply_apply _)).trans h
  obtain ⟨b, hb⟩ := toRelativeChain_surjective S n
    (u.repr.symm ((u.repr (toRelativeChain S n c)).mapRange (· / 2) (Int.zero_ediv 2)))
  refine ⟨b, c - (b + b), (toRelativeChain_eq_zero_iff S n _).1 ?_, by rw [two_zsmul]; abel⟩
  rw [map_sub, map_add, hb, sub_eq_zero]
  refine u.repr.injective (Finsupp.ext fun σ => ?_)
  have h2 : (2 : ℤ) ∣ u.repr (toRelativeChain S n c) σ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (DFunLike.congr_fun h0 σ)
  rw [map_add, LinearEquiv.apply_symm_apply, Finsupp.add_apply, Finsupp.mapRange_apply]
  omega

/-- A chain with the class zero is the sum of a boundary, an even chain and a chain in the
subset. -/
theorem exists_of_modTwoClass_eq_zero {c : singularChain X (n + 1)} (hc : IsModTwoCycle S c)
    (h : modTwoClass S (n + 1) c = 0) :
    ∃ (w : singularChain X (n + 2)) (b : singularChain X (n + 1)),
      ∃ s ∈ singularChainsIn X S (n + 1),
        singularChainBoundary X (n + 2) w = c - ((2 : ℤ) • b + s) := by
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero (ZMod 2) (n + 1) _ hc.isCycle h
  obtain ⟨w, rfl⟩ := modTwoChain_surjective y
  let d : singularChain X (n + 1) := singularChainBoundary X (n + 2) w
  obtain ⟨b, s, hs, h⟩ := exists_of_modTwoChain_eq_zero (S := S) (c := c - d) (by
    rw [map_sub, sub_eq_zero, ← hy]
    exact (modTwoChain_singularChainBoundary w).symm)
  exact ⟨w, b, s, hs, by rw [← h, sub_sub_cancel]⟩

/-- Relative cocycles modulo two vanish on chains with the class zero. -/
theorem linearCombination_eq_zero_of_modTwoClass_eq_zero {c : singularChain X (n + 1)}
    (hc : IsModTwoCycle S c) (h : modTwoClass S (n + 1) c = 0)
    {β : singularCochain X (ZMod 2) (n + 1)}
    (hβ : β ∈ relativeCocycles (ZMod 2) X (ZMod 2) S (n + 1)) :
    Finsupp.linearCombination ℤ β c = 0 := by
  obtain ⟨w, b, s, hs, hw⟩ := exists_of_modTwoClass_eq_zero hc h
  have h2 : Finsupp.linearCombination ℤ β (singularChainBoundary X (n + 2) w) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ZMod 2), hβ.2]
    simp
  rw [hw, map_sub, map_add, linearCombination_eq_zero_of_mem_relativeCochains hβ.1 hs, two_zsmul,
    map_add, add_zero, ← two_nsmul, ZModModule.char_nsmul_eq_zero, sub_zero] at h2
  exact h2

/-- The reduction modulo two as the projection of a chain. -/
theorem modTwoChain_apply (c : singularChain X n) : modTwoChain S n c =
    ((toRelativeChainComplex (ZMod 2) univ S (subset_univ S)).f n).hom
      (singularChainComplexB.changeCoeff (Int.castRingHom (ZMod 2)) (univ : Set X) n
        (((singularChainMap ℤ (toUniv X)).f n).hom
          ((singularChainLinearEquivFinsupp ℤ X n).symm c))) := by
  change relativeChainComplex.changeCoeff (Int.castRingHom (ZMod 2)) univ S (subset_univ S) n
    (toRelativeChain S n c) = _
  rw [toRelativeChain_apply, relativeChainComplex.changeCoeff_toRelativeChainComplex]

/-- The map to the homology relative to a larger subset keeps the classes of chains. -/
theorem map_modTwoClass (h : S ⊆ T) {c : singularChain X (n + 1)} (hc : IsModTwoCycle S c) :
    (relativeHomology.map (ZMod 2) (ContinuousMap.id X) (subset_univ S) (subset_univ T)
      (mapsTo_univ _ _) (fun _ hx => h hx) (n + 1)).hom (modTwoClass S (n + 1) c) =
      modTwoClass T (n + 1) c := by
  have h1 := hc.isCycle
  unfold modTwoClass
  rw [modTwoChain_apply] at h1
  rw [modTwoChain_apply, modTwoChain_apply]
  have h2 := relativeHomology.map_cycleClass (ZMod 2) (subset_univ S) (n + 1) (ContinuousMap.id X)
    (subset_univ T) (mapsTo_univ _ _) (fun _ hx => h hx) _ h1
  rw [restrictPair_id, singularChainMap_id] at h2
  exact h2

end AlgebraicTopology
