/-
The small quantum group on highest weight vectors.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.TriangularIdempotent

/-!
# The small quantum group on highest weight vectors

By the triangular decomposition the component of degree `x` of `h v`, for a vector `v` of degree `x`
that the `E_i` kill, is a multiple of `v` by a scalar that only depends on `h` and `x`.

* `StatementNotions.SmallHopf.exists_proj_rep_apply`
-/

open QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The vectors of degrees below `y`. -/
private def lower (V : FreeLusztigRep G ℂ q) (y : Λ) : Submodule ℂ V.obj.V :=
  ⨆ d : {d : I →₀ ℤ // 0 < d}, V.obj.weight (y - Finsupp.linearCombination ℤ G.root d)

private theorem mem_lower {V : FreeLusztigRep G ℂ q} {y : Λ} {d : I →₀ ℤ} (hd : 0 < d) {w : V.obj.V}
    (hw : w ∈ V.obj.weight (y - Finsupp.linearCombination ℤ G.root d)) : w ∈ lower V y :=
  Submodule.mem_iSup_of_mem ⟨d, hd⟩ hw

private theorem lower_le {V : FreeLusztigRep G ℂ q} {y : Λ} {d : I →₀ ℤ} (hd : 0 < d) :
    lower V (y - Finsupp.linearCombination ℤ G.root d) ≤ lower V y :=
  iSup_le fun e w hw => mem_lower (add_pos hd e.2) (by rwa [map_add, ← sub_sub])

private theorem proj_eq_zero {V : FreeLusztigRep G ℂ q} {y : Λ} {w : V.obj.V} (hw : w ∈ lower V y) :
    V.obj.proj y w = 0 := by
  induction hw using Submodule.iSup_induction' with
  | mem d w hw =>
    exact V.obj.proj_of_mem_of_ne hw fun h => d.2.ne' (G.linearCombination_root_injective
      ((sub_eq_self.1 h).trans (map_zero _).symm))
  | zero => exact map_zero _
  | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]

/-- Products of lowering operators. -/
private theorem exists_sub_mem_lower {f : SmallHopf G q}
    (hf : f ∈ Algebra.adjoin ℂ (Set.range (F G q))) :
    ∃ c : ℂ, ∀ (V : FreeLusztigRep G ℂ q) (y : Λ), ∀ u ∈ V.obj.weight y,
      rep V f u - c • u ∈ lower V y := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    refine ⟨0, fun V y u hu => ?_⟩
    have h := V.obj.F_mem i 1 y u hu
    rw [one_smul] at h
    rw [zero_smul, sub_zero]
    exact mem_lower (d := Finsupp.single i 1) (lt_of_le_of_ne (Finsupp.single_nonneg.2 zero_le_one)
      (Finsupp.single_ne_zero.2 one_ne_zero).symm) (by
        rwa [Finsupp.linearCombination_single, one_smul])
  | algebraMap r =>
    refine ⟨r, fun V y u hu => ?_⟩
    rw [AlgHom.commutes, Module.algebraMap_end_apply, sub_self]
    exact Submodule.zero_mem _
  | add f f' _ _ hf hf' =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨c', hc'⟩ := hf'
    refine ⟨c + c', fun V y u hu => ?_⟩
    rw [map_add, LinearMap.add_apply, add_smul, add_sub_add_comm]
    exact add_mem (hc V y u hu) (hc' V y u hu)
  | mul f f' _ _ hf hf' =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨c', hc'⟩ := hf'
    have hl (V : FreeLusztigRep G ℂ q) (y : Λ) {w : V.obj.V} (hw : w ∈ lower V y) :
        rep V f w ∈ lower V y := by
      induction hw using Submodule.iSup_induction' with
      | mem d w hw =>
        have h := add_mem (lower_le d.2 (hc V _ w hw)) (Submodule.smul_mem _ c (mem_lower d.2 hw))
        rwa [sub_add_cancel] at h
      | zero => rw [map_zero]; exact zero_mem _
      | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
    refine ⟨c' * c, fun V y u hu => ?_⟩
    have h := add_mem (hl V y (hc' V y u hu)) (Submodule.smul_mem _ c' (hc V y u hu))
    rwa [map_sub, map_smul, smul_sub, smul_smul, sub_add_sub_cancel, ← Module.End.mul_apply,
      ← map_mul] at h

/-- If each generator multiplies the vectors with the property `p` by a scalar, then so does each
element. -/
private theorem exists_apply_eq_smul {S : Set (SmallHopf G q)}
    {p : ∀ V : FreeLusztigRep G ℂ q, V.obj.V → Prop}
    (hS : ∀ s ∈ S, ∃ c : ℂ, ∀ V v, p V v → rep V s v = c • v) {a : SmallHopf G q}
    (ha : a ∈ Algebra.adjoin ℂ S) : ∃ c : ℂ, ∀ V v, p V v → rep V a v = c • v := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hS a ha
  | algebraMap r => exact ⟨r, fun V v _ => by rw [AlgHom.commutes, Module.algebraMap_end_apply]⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, fun V v hv => by
      rw [map_add, LinearMap.add_apply, hc V v hv, hd V v hv, add_smul]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨d * c, fun V v hv => by
      rw [map_mul, Module.End.mul_apply, hd V v hv, map_smul, hc V v hv, smul_smul]⟩

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The small quantum group on highest weight vectors**: the component of degree `x` of `h v` is a
multiple of `v` by a scalar that does not depend on the object. -/
theorem exists_proj_rep_apply (h : SmallHopf G q) (x : Λ) :
    ∃ c : ℂ, ∀ (V : FreeLusztigRep G ℂ q) (v : V.obj.V), v ∈ V.obj.weight x →
      (∀ i, rep V (E G q i) v = 0) → V.obj.proj x (rep V h v) = c • v := by
  induction h using triangular_induction with
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    exact ⟨c + c', fun V v hv hE => by
      rw [map_add, LinearMap.add_apply, map_add, hc V v hv hE, hc' V v hv hE, add_smul]⟩
  | mul f hf k hk g hg =>
    have hE : ∀ s ∈ Set.range (E G q), ∃ c : ℂ, ∀ (V : FreeLusztigRep G ℂ q) (v : V.obj.V),
        (∀ i, rep V (E G q i) v = 0) → rep V s v = c • v := by
      rintro _ ⟨i, rfl⟩
      exact ⟨0, fun V v hv => (hv i).trans (zero_smul _ _).symm⟩
    have hK : ∀ s ∈ Set.range (K G q), ∃ c : ℂ, ∀ (V : FreeLusztigRep G ℂ q) (v : V.obj.V),
        v ∈ V.obj.weight x → rep V s v = c • v := by
      rintro _ ⟨μ, rfl⟩
      exact ⟨_, fun V v hv => rep_K_apply V μ hv⟩
    obtain ⟨c, hc⟩ := exists_apply_eq_smul hE hg
    obtain ⟨c', hc'⟩ := exists_apply_eq_smul hK hk
    obtain ⟨c'', hc''⟩ := exists_sub_mem_lower hf
    refine ⟨c * c' * c'', fun V v hv hE => ?_⟩
    have h := proj_eq_zero (hc'' V x v hv)
    rw [map_sub, map_smul, V.obj.proj_of_mem hv, sub_eq_zero] at h
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hc V v hE, map_smul,
      hc' V v hv, map_smul, map_smul, map_smul, map_smul, h, smul_smul, smul_smul]

end StatementNotions.SmallHopf
