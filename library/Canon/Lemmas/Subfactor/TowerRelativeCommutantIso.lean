import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Lemmas.Subfactor.TowerVertical
import Canon.Lemmas.Subfactor.JonesTower
import Canon.Subfactor.RelativeCommutant

/-!
# The higher relative commutants do not depend on the Jones tower

Two Jones towers of one inclusion of factors of type II₁ are isomorphic, and the isomorphism
carries everything that is built from a tower to its counterpart. This file records what the
standard invariant needs.

## Main statements

* `Subfactor.IsJonesTower.exists_starAlgEquiv_iSup`: two Jones towers of one inclusion are
  isomorphic, by an isomorphism of the unions of the levels that matches the levels, the Jones
  projections and the traces.
* `Subfactor.IsJonesTower.exists_starAlgEquiv_iSup_relativeCommutant`: the resulting isomorphism
  of the unions of the relative commutants `(T 0)' ∩ T j` matches the relative commutants
  `(T i)' ∩ T j`, the Jones projections, the traces, the conditional expectations onto the
  levels that preserve the trace, and the vertical expectations `Subfactor.Tower.lexp` of
  `(T i)' ∩ T j` onto `(T (i + 1))' ∩ T j`.
-/

namespace Subfactor

namespace IsJonesTower

open Tower

universe u v

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {B' : Type v} [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {T' : ℕ → StarSubalgebra ℂ B'} {e' : ℕ → B'} {tr' : B' →ₗ[ℂ] ℂ}

/-- **Uniqueness of the Jones tower.** Two Jones towers of one inclusion, in algebras of any two
universes, are isomorphic: some star-isomorphism of the union of the levels of the first onto
the union of the levels of the second carries each level onto the level with the same index,
each Jones projection to the Jones projection with the same index, and the trace to the
trace. -/
theorem exists_starAlgEquiv_iSup (hJ : IsJonesTower N M T e tr)
    (hJ' : IsJonesTower N M T' e' tr') :
    ∃ Ξ : (⨆ k, T k : StarSubalgebra ℂ B) ≃⋆ₐ[ℂ] (⨆ k, T' k : StarSubalgebra ℂ B'),
      (∀ k (x : (⨆ k, T k : StarSubalgebra ℂ B)), (Ξ x : B') ∈ T' k ↔ (x : B) ∈ T k) ∧
      (∀ k (x : (⨆ k, T k : StarSubalgebra ℂ B)), (x : B) = e k → (Ξ x : B') = e' k) ∧
      ∀ x : (⨆ k, T k : StarSubalgebra ℂ B), tr' (Ξ x) = tr x := by
  have hT := hJ.isAlgebraic
  have hT' := hJ'.isAlgebraic
  obtain ⟨ι, hι, hιtr⟩ := hJ.exists_equiv
  obtain ⟨ι', hι', hι'tr⟩ := hJ'.exists_equiv
  obtain ⟨-, -, τ, hτ⟩ := hJ.isIIOneFactor_snd
  have hθ : ∀ x : T 1, ((ι.symm.trans ι') x : B') ∈ T' 0 ↔ (x : B) ∈ T 0 := fun x => by
    rw [StarAlgEquiv.trans_apply, hι' (ι.symm x), ← hι (ι.symm x), StarAlgEquiv.apply_symm_apply]
  have hθtr : ∀ x : T 1, tr' ((ι.symm.trans ι') x : B') = tr (x : B) := fun x => by
    rw [StarAlgEquiv.trans_apply, hι'tr τ hτ, ← hιtr τ hτ, StarAlgEquiv.apply_symm_apply]
  obtain ⟨Ξ, -, hΞe, hΞT, hΞtr⟩ := hT.exists_starAlgEquiv_iSup hT' (ι.symm.trans ι') hθ hθtr
  refine ⟨Ξ, hΞT, fun k x hx => ?_, hΞtr⟩
  cases k with
  | zero =>
    have h0 : x = 0 := Subtype.ext (by rw [hx, hT.e_zero]; rfl)
    rw [h0, map_zero, hT'.e_zero]
    rfl
  | succ k =>
    have h1 : x = ⟨e (k + 1), le_iSup T (k + 2) (hT.e_mem k)⟩ := Subtype.ext hx
    rw [h1]
    exact hΞe k

/-- **The higher relative commutants do not depend on the Jones tower.** For two Jones towers
`T`, `T'` of one inclusion, in algebras of any two universes, some star-isomorphism `Ψ` between
the unions of the relative commutants `(T 0)' ∩ T j` and `(T' 0)' ∩ T' j`

* carries `(T i)' ∩ T j` onto `(T' i)' ∩ T' j`, each Jones projection to the Jones projection
  with the same index, and the trace to the trace;
* commutes with the conditional expectations onto the levels that preserve the trace: if `y` has
  the traces of `x` against `T j`, then `Ψ y` has the traces of `Ψ x` against `T' j`;
* commutes with the vertical expectations of `(T i)' ∩ T j` onto `(T (i + 1))' ∩ T j`: if `x`
  commutes with `T i` and `y` is the vertical expectation `τ • ∑ k, a k * x * b k` of `x`, for
  dual bases `a`, `b` of `T (i + 1)` over `T i`, then `Ψ y` is the vertical expectation of
  `Ψ x` in the second tower. -/
theorem exists_starAlgEquiv_iSup_relativeCommutant (hJ : IsJonesTower N M T e tr)
    (hJ' : IsJonesTower N M T' e' tr') :
    ∃ Ψ : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) ≃⋆ₐ[ℂ]
        (⨆ j, relativeCommutant (T' 0) (T' j) : StarSubalgebra ℂ B'),
      (∀ i j x, (Ψ x : B') ∈ relativeCommutant (T' i) (T' j) ↔
        (x : B) ∈ relativeCommutant (T i) (T j)) ∧
      (∀ j (x : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B)),
        (x : B) = e j → (Ψ x : B') = e' j) ∧
      (∀ x, tr' (Ψ x : B') = tr (x : B)) ∧
      (∀ j (x y : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B)),
        (∀ z ∈ T j, tr (y * z) = tr (x * z)) →
          ∀ z' ∈ T' j, tr' (Ψ y * z') = tr' (Ψ x * z')) ∧
      ∀ (i : ℕ) (x y : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B)),
        (∀ s ∈ T i, s * (x : B) = x * s) → (y : B) = lexp T e tr i x →
          (Ψ y : B') = lexp T' e' tr' i (Ψ x) := by
  have hT := hJ.isAlgebraic
  have hT' := hJ'.isAlgebraic
  obtain ⟨Ξ, hΞT, hΞe, hΞtr⟩ := hJ.exists_starAlgEquiv_iSup hJ'
  -- `Ξ` and its inverse preserve commutation with a level
  have hΞc : ∀ i (x : (⨆ k, T k : StarSubalgebra ℂ B)),
      (∀ s' ∈ T' i, s' * (Ξ x : B') = Ξ x * s') ↔ ∀ s ∈ T i, s * (x : B) = x * s := by
    intro i x
    refine ⟨fun hc s hs => ?_, fun hc s' hs' => ?_⟩
    · have hsU : s ∈ (⨆ k, T k : StarSubalgebra ℂ B) := le_iSup T i hs
      have h1 := hc _ ((hΞT i ⟨s, hsU⟩).2 hs)
      have h2 : Ξ (⟨s, hsU⟩ * x) = Ξ (x * ⟨s, hsU⟩) := by
        rw [map_mul, map_mul]
        exact Subtype.ext h1
      exact congrArg (fun z : (⨆ k, T k : StarSubalgebra ℂ B) => (z : B)) (Ξ.injective h2)
    · have hsU : s' ∈ (⨆ k, T' k : StarSubalgebra ℂ B') := le_iSup T' i hs'
      have hs : ((Ξ.symm ⟨s', hsU⟩ : (⨆ k, T k : StarSubalgebra ℂ B)) : B) ∈ T i := by
        rw [← hΞT i, Ξ.apply_symm_apply]
        exact hs'
      have h1 : Ξ.symm ⟨s', hsU⟩ * x = x * Ξ.symm ⟨s', hsU⟩ := Subtype.ext (hc _ hs)
      have h2 := congrArg Ξ h1
      rw [map_mul, map_mul, Ξ.apply_symm_apply] at h2
      exact congrArg (fun z : (⨆ k, T' k : StarSubalgebra ℂ B') => (z : B')) h2
  have hΞrc : ∀ i j (x : (⨆ k, T k : StarSubalgebra ℂ B)),
      (Ξ x : B') ∈ relativeCommutant (T' i) (T' j) ↔ (x : B) ∈ relativeCommutant (T i) (T j) := by
    intro i j x
    rw [mem_relativeCommutant_iff, mem_relativeCommutant_iff, hΞT j x, hΞc i x]
  -- the unions of the relative commutants correspond
  have hmemV : ∀ x : B, x ∈ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) ↔
      ∃ j, x ∈ relativeCommutant (T 0) (T j) := fun x => by
    have hd : Directed (· ≤ ·) fun j => relativeCommutant (T 0) (T j) :=
      (monotone_nat_of_le_succ fun j _ hx =>
        mem_relativeCommutant_of_le le_rfl (hT.mono j) hx).directed_le
    rw [← SetLike.mem_coe, StarSubalgebra.coe_iSup_of_directed hd, Set.mem_iUnion]
    rfl
  have hmemV' : ∀ x : B', x ∈ (⨆ j, relativeCommutant (T' 0) (T' j) : StarSubalgebra ℂ B') ↔
      ∃ j, x ∈ relativeCommutant (T' 0) (T' j) := fun x => by
    have hd : Directed (· ≤ ·) fun j => relativeCommutant (T' 0) (T' j) :=
      (monotone_nat_of_le_succ fun j _ hx =>
        mem_relativeCommutant_of_le le_rfl (hT'.mono j) hx).directed_le
    rw [← SetLike.mem_coe, StarSubalgebra.coe_iSup_of_directed hd, Set.mem_iUnion]
    rfl
  have hV : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) ≤ ⨆ k, T k :=
    iSup_le fun j _ hx => le_iSup T j (mem_of_mem_relativeCommutant hx)
  have hV' : (⨆ j, relativeCommutant (T' 0) (T' j) : StarSubalgebra ℂ B') ≤ ⨆ k, T' k :=
    iSup_le fun j _ hx => le_iSup T' j (mem_of_mem_relativeCommutant hx)
  have hΞV : ∀ x : (⨆ k, T k : StarSubalgebra ℂ B),
      (Ξ x : B') ∈ (⨆ j, relativeCommutant (T' 0) (T' j) : StarSubalgebra ℂ B') ↔
        (x : B) ∈ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) := fun x => by
    rw [hmemV', hmemV]
    exact exists_congr fun j => hΞrc 0 j x
  obtain ⟨Ψ, hΨ⟩ := BasicConstruction.exists_starAlgEquiv_restrict hV hV' Ξ hΞV
  refine ⟨Ψ, fun i j x => ?_, fun j x hx => ?_, fun x => ?_, fun j x y hxy z' hz' => ?_,
    fun i x y hx hy => ?_⟩
  · rw [hΨ]
    exact hΞrc i j ⟨x, hV x.2⟩
  · rw [hΨ]
    exact hΞe j ⟨x, hV x.2⟩ hx
  · rw [hΨ, hΞtr]
  · -- horizontal expectations
    have hz'U : z' ∈ (⨆ k, T' k : StarSubalgebra ℂ B') := le_iSup T' j hz'
    set z : (⨆ k, T k : StarSubalgebra ℂ B) := Ξ.symm ⟨z', hz'U⟩ with hzdef
    have hz : (z : B) ∈ T j := by
      rw [← hΞT j, hzdef, Ξ.apply_symm_apply]
      exact hz'
    have key : ∀ w : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
        tr' (Ψ w * z') = tr ((w : B) * z) := fun w => by
      have h1 : ((Ξ (⟨w, hV w.2⟩ * z) : (⨆ k, T' k : StarSubalgebra ℂ B')) : B') =
          Ψ w * z' := by
        rw [map_mul, hzdef, Ξ.apply_symm_apply, hΨ]
        rfl
      rw [← h1, hΞtr]
      rfl
    rw [key y, key x, hxy z hz]
  · -- vertical expectations
    have hτ : tr' (e' 1) = tr (e 1) := by
      have h1 := hΞe 1 ⟨e 1, le_iSup T 2 (hT.e_mem 0)⟩ rfl
      rw [← h1, hΞtr]
    obtain ⟨n, a, b, ha, hb, hab⟩ := exists_isBasisPairAt hT i
    let aU : Fin n → (⨆ k, T k : StarSubalgebra ℂ B) := fun k =>
      ⟨a k, le_iSup T (i + 1) (ha k)⟩
    let bU : Fin n → (⨆ k, T k : StarSubalgebra ℂ B) := fun k =>
      ⟨b k, le_iSup T (i + 1) (hb k)⟩
    let eU : (⨆ k, T k : StarSubalgebra ℂ B) := ⟨e (i + 1), le_iSup T (i + 2) (hT.e_mem i)⟩
    let xU : (⨆ k, T k : StarSubalgebra ℂ B) := ⟨x, hV x.2⟩
    -- the images of `a`, `b` are dual bases of `T' (i + 1)` over `T' i`
    have hab' : IsBasisPairAt T' e' i
        (fun k => ((Ξ (aU k) : (⨆ k, T' k : StarSubalgebra ℂ B')) : B'))
        fun k => ((Ξ (bU k) : (⨆ k, T' k : StarSubalgebra ℂ B')) : B') := by
      refine ⟨fun k => (hΞT (i + 1) (aU k)).2 (ha k), fun k => (hΞT (i + 1) (bU k)).2 (hb k), ?_⟩
      have h1 : ∑ k, aU k * eU * bU k = 1 := Subtype.ext (by
        simpa [aU, bU, eU] using hab)
      have h2 := congrArg (fun w => ((Ξ w : (⨆ k, T' k : StarSubalgebra ℂ B')) : B')) h1
      simp only [map_sum, map_mul, map_one] at h2
      have h3 : ((Ξ eU : (⨆ k, T' k : StarSubalgebra ℂ B')) : B') = e' (i + 1) :=
        hΞe (i + 1) eU rfl
      rw [← h3]
      simpa using h2
    have hxc : ∀ s' ∈ T' i, s' * ((Ξ xU : (⨆ k, T' k : StarSubalgebra ℂ B')) : B') =
        Ξ xU * s' := (hΞc i xU).2 hx
    have hyU : (⟨y, hV y.2⟩ : (⨆ k, T k : StarSubalgebra ℂ B)) =
        tr (e 1) • ∑ k, aU k * xU * bU k := Subtype.ext (by
      simpa [aU, bU, xU, lexp_apply hT ⟨ha, hb, hab⟩ hx] using hy)
    have h4 := congrArg (fun w => ((Ξ w : (⨆ k, T' k : StarSubalgebra ℂ B')) : B')) hyU
    simp only [map_smul, map_sum, map_mul] at h4
    rw [hΨ y, hΨ x, lexp_apply hT' hab' hxc, hτ]
    refine h4.trans ?_
    push_cast
    rfl

end IsJonesTower

end Subfactor
