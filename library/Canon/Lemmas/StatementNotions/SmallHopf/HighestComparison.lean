/-
The highest weight vectors of the irreducible representations with a nonzero average.
-/
import Canon.Hopf.Irreducible
import Canon.Lemmas.StatementNotions.SmallHopf.Average
import Canon.Lemmas.StatementNotions.SmallHopf.TopDegree
import Canon.Lemmas.StatementNotions.SmallHopf.TriangularIdempotent

/-!
# Comparison of highest weight vectors

Let `M` be an irreducible representation of the finite-dimensional small quantum group on which some
endomorphism has a nonzero average, so that `M` is projective.  A highest weight vector `n` of any
representation with the weight of the highest weight vector `m` of `M` is a multiple of an image of
`m`.

* `StatementNotions.SmallHopf.le_of_le_sup_map_F`: the nilpotence of the `F_i`, as Nakayama's lemma.
* `StatementNotions.SmallHopf.exists_apply_sub_smul_mem`: the vectors below a highest weight vector.
* `StatementNotions.SmallHopf.apply_eq_zero_of_highest`: the comparison.
-/

open Coalgebra QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

section Generation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : SmallHopf G q →ₐ[ℂ] Module.End ℂ V)
  {N : Submodule ℂ V}

/-- **Nakayama's lemma** for the operators `F_i`: a subspace that generates another one up to the
images of the `F_i` contains it. -/
theorem le_of_le_sup_map_F {N' : Submodule ℂ V} (hN' : ∀ i, ∀ w ∈ N', σ (F G q i) w ∈ N')
    (h : N ≤ N' ⊔ ⨆ i, N.map (σ (F G q i))) : N ≤ N' := by
  classical
  let B : ℕ := ∑ i, ((orderOf q - 1 : ℤ) * G.cartan.twoRho i).toNat
  have key (n : ℕ) : ∀ l : List I, B < l.length + n → ∀ w ∈ N, σ (l.map (F G q)).prod w ∈ N' := by
    induction n with
    | zero =>
      intro l hl w _
      obtain ⟨i, hi⟩ : ∃ i, (orderOf q - 1 : ℤ) * G.cartan.twoRho i < l.count i := by
        by_contra! hc
        refine hl.not_ge ?_
        have h1 : ∑ i, l.count i = l.length := by
          simpa using Multiset.sum_count_eq_card (s := .univ) (m := (l : Multiset I)) (by simp)
        rw [add_zero, ← h1]
        exact Finset.sum_le_sum fun i _ => by
          have := hc i
          omega
      rw [(prod_map_eq_zero hi).2, map_zero]
      exact N'.zero_mem
    | succ n ih =>
      intro l hl
      suffices h1 : N' ⊔ ⨆ i, N.map (σ (F G q i)) ≤ N'.comap (σ (l.map (F G q)).prod) from
        fun w hw => h1 (h hw)
      refine sup_le (fun w hw => ?_) (iSup_le fun i => ?_)
      · rw [Submodule.mem_comap]
        clear hl
        induction l with
        | nil => simpa using hw
        | cons i l ihl =>
          rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
          exact hN' i _ ihl
      · rintro _ ⟨w, hw, rfl⟩
        have h1 := ih (l ++ [i]) (by simpa [add_assoc, add_comm 1] using hl) w hw
        rwa [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, map_mul,
          Module.End.mul_apply] at h1
  intro w hw
  simpa using key (B + 1) [] (by simp) w hw

/-- In a subrepresentation every vector that comes from a highest weight vector is a multiple of it
up to the images of the `F_i`. -/
theorem exists_apply_sub_smul_mem (hN : ∀ h, ∀ w ∈ N, σ h w ∈ N) {v : V} (hv : v ∈ N)
    (hE : ∀ i, σ (E G q i) v = 0) (hK : ∀ μ, ∃ c : ℂ, σ (K G q μ) v = c • v) (h : SmallHopf G q) :
    ∃ c : ℂ, σ h v - c • v ∈ ⨆ i, N.map (σ (F G q i)) := by
  have eig {s : Set (SmallHopf G q)} (hs : ∀ x ∈ s, ∃ c : ℂ, σ x v = c • v) {x : SmallHopf G q}
      (hx : x ∈ Algebra.adjoin ℂ s) : ∃ c : ℂ, σ x v = c • v := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hs x hx
    | algebraMap r => exact ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, by rw [map_add, LinearMap.add_apply, hc, hd, add_smul]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨d * c, by rw [map_mul, Module.End.mul_apply, hd, map_smul, hc, smul_smul]⟩
  have low {x : SmallHopf G q} (hx : x ∈ Algebra.adjoin ℂ (Set.range (F G q))) :
      ∃ c : ℂ, ∀ w ∈ N, σ x w - c • w ∈ ⨆ i, N.map (σ (F G q i)) := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨0, fun w hw => ?_⟩
      rw [zero_smul, sub_zero]
      exact Submodule.mem_iSup_of_mem i ⟨w, hw, rfl⟩
    | algebraMap r => exact ⟨r, fun w _ => by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      refine ⟨c + d, fun w hw => ?_⟩
      rw [map_add, LinearMap.add_apply, add_smul, add_sub_add_comm]
      exact add_mem (hc w hw) (hd w hw)
    | mul x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      refine ⟨c * d, fun w hw => ?_⟩
      rw [map_mul, Module.End.mul_apply, mul_smul, ← sub_add_sub_cancel _ (c • σ y w), ← smul_sub]
      exact add_mem (hc _ (hN y w hw)) (Submodule.smul_mem _ c (hd w hw))
  induction h using triangular_induction with
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    refine ⟨c + d, ?_⟩
    rw [map_add, LinearMap.add_apply, add_smul, add_sub_add_comm]
    exact add_mem hc hd
  | mul f hf k hk g hg =>
    obtain ⟨a, ha⟩ := eig (by rintro _ ⟨i, rfl⟩; exact ⟨0, by rw [hE, zero_smul]⟩) hg
    obtain ⟨b, hb⟩ := eig (by rintro _ ⟨μ, rfl⟩; exact hK μ) hk
    obtain ⟨c, hc⟩ := low hf
    refine ⟨c * (a * b), ?_⟩
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, map_smul, hb, mul_smul,
      mul_smul]
    exact hc _ (N.smul_mem _ (N.smul_mem _ hv))

end Generation

section Comparison

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : SmallHopf G q →ₐ[ℂ] Module.End ℂ M}
  (hρ : Hopf.IsIrreducibleRep ρ) {t : SmallHopf G q} (hr : Hopf.IsRightIntegral ℂ t)
  {f : Module.End ℂ M} (hf : conjMap ρ t f = 1) {m : M} (hm0 : m ≠ 0)
  (hmE : ∀ i, ρ (E G q i) m = 0) {y : Λ} (hmK : ∀ μ, ρ (K G q μ) m = ((q ^ μ y : ℂˣ) : ℂ) • m)
include hρ hr hf hm0 hmE hmK

/-- **An irreducible representation with a nonzero average is the largest one of its highest
weight**: what kills its highest weight vector kills every vector of the same kind. -/
theorem apply_eq_zero_of_highest {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (σ : SmallHopf G q →ₐ[ℂ] Module.End ℂ Q) {n : Q} (hnE : ∀ i, σ (E G q i) n = 0)
    (hnK : ∀ μ, σ (K G q μ) n = ((q ^ μ y : ℂˣ) : ℂ) • n) {h : SmallHopf G q} (hh : ρ h m = 0) :
    σ h n = 0 := by
  -- the representation `N` generated by `(m, n)`
  let τ : SmallHopf G q →ₐ[ℂ] Module.End ℂ (M × Q) :=
    (LinearMap.prodMapAlgHom ℂ M Q).comp (ρ.prod σ)
  have hτ (a : SmallHopf G q) (p : M × Q) : τ a p = (ρ a p.1, σ a p.2) := rfl
  let N : Submodule ℂ (M × Q) := LinearMap.range (LinearMap.applyₗ (m, n) ∘ₗ τ.toLinearMap)
  have hNm (a : SmallHopf G q) : τ a (m, n) ∈ N := ⟨a, rfl⟩
  have hN (a : SmallHopf G q) : ∀ w ∈ N, τ a w ∈ N := by
    rintro _ ⟨b, rfl⟩
    exact ⟨a * b, by simp⟩
  have hτE (i : I) : τ (E G q i) (m, n) = 0 := by rw [hτ, hmE, hnE, Prod.mk_zero_zero]
  have hτK (μ : Λ →+ ℤ) : ∃ c : ℂ, τ (K G q μ) (m, n) = c • (m, n) :=
    ⟨_, by rw [hτ, hmK, hnK, Prod.smul_mk]⟩
  have hlow (a : SmallHopf G q) :=
    exists_apply_sub_smul_mem τ hN (by simpa using hNm 1) hτE hτK a
  -- the projection to `M` has a section that commutes with the action
  obtain ⟨g, hg⟩ : ∃ g : M →ₗ[ℂ] SmallHopf G q, ∀ w, ρ (g w) m = w := by
    have h1 : LinearMap.range (LinearMap.applyₗ m ∘ₗ ρ.toLinearMap) = ⊤ := by
      refine (hρ.2 _ fun a => ?_).resolve_left fun h1 => hm0 ?_
      · rintro _ ⟨b, rfl⟩
        exact ⟨a * b, by simp⟩
      · exact (Submodule.mem_bot ℂ).1 (h1 ▸ ⟨1, by simp⟩)
    obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ h1
    exact ⟨g, fun w => LinearMap.congr_fun hg w⟩
  let z : Module.End ℂ (M × Q) :=
    LinearMap.applyₗ (m, n) ∘ₗ τ.toLinearMap ∘ₗ g ∘ₗ f ∘ₗ LinearMap.fst ℂ M Q
  have hY (a : SmallHopf G q) (p : M × Q) : conjMap τ t z (τ a p) = τ a (conjMap τ t z p) :=
    LinearMap.congr_fun (commute_conjMap τ hr z a) p
  have hY1 (p : M × Q) : (conjMap τ t z p).1 = p.1 := by
    have h1 := comp_conjMap (ρ := τ) (σ := ρ) (p := LinearMap.fst ℂ M Q) (fun _ => rfl) (y := z)
      (z := f) (LinearMap.ext fun p => hg _) t
    rw [hf] at h1
    exact LinearMap.congr_fun h1 p
  have hYN (p : M × Q) : conjMap τ t z p ∈ N := by
    rw [conjMap_apply τ _ _ _ (ℛ ℂ t).eq, LinearMap.sum_apply]
    exact sum_mem fun i _ => hN _ _ (hNm _)
  -- `(m, n)` is a multiple of the image of `m` up to the images of the `F_i`
  obtain ⟨a, ha⟩ := hYN (m, 0)
  obtain ⟨α, hα⟩ := hlow a
  have hα0 : α ≠ 0 := by
    rintro rfl
    have h1 : m ∈ ⨆ i, (⊤ : Submodule ℂ M).map (ρ (F G q i)) := by
      have h1 : ⨆ i, N.map (τ (F G q i)) ≤ (⨆ i, (⊤ : Submodule ℂ M).map (ρ (F G q i))).comap
          (LinearMap.fst ℂ M Q) := iSup_le fun i => by
        rintro _ ⟨w, _, rfl⟩
        exact Submodule.mem_iSup_of_mem i ⟨w.1, trivial, rfl⟩
      have h2 := h1 hα
      rw [zero_smul, sub_zero, Submodule.mem_comap] at h2
      have h3 : (τ a (m, n)).1 = m := (congrArg Prod.fst ha).trans (hY1 _)
      rwa [← h3]
    have h2 : (⊤ : Submodule ℂ M) ≤ ⊥ := by
      refine le_of_le_sup_map_F ρ (by simp) fun w _ => ?_
      obtain ⟨c, hc⟩ := exists_apply_sub_smul_mem ρ (N := ⊤) (fun _ _ _ => trivial)
        Submodule.mem_top hmE (fun μ => ⟨_, hmK μ⟩) (g w)
      rw [hg] at hc
      rw [bot_sup_eq, ← sub_add_cancel w (c • m)]
      exact add_mem hc (Submodule.smul_mem _ c h1)
    exact hm0 ((Submodule.mem_bot ℂ).1 (h2 Submodule.mem_top))
  have hNY : N ≤ LinearMap.range (conjMap τ t z ∘ₗ LinearMap.inl ℂ M Q) := by
    refine le_of_le_sup_map_F τ ?_ ?_
    · rintro i _ ⟨w, rfl⟩
      exact ⟨ρ (F G q i) w, by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hY, hτ]
        simp⟩
    · rintro _ ⟨b, rfl⟩
      obtain ⟨c, hc⟩ := hlow b
      have h1 : τ a (m, n) ∈ LinearMap.range (conjMap τ t z ∘ₗ LinearMap.inl ℂ M Q) := ⟨m, ha.symm⟩
      have h2 := Submodule.smul_mem _ α⁻¹ (sub_mem (Submodule.mem_sup_left h1)
        (Submodule.mem_sup_right hα))
      rw [sub_sub_cancel, inv_smul_smul₀ hα0] at h2
      have h3 := add_mem (Submodule.mem_sup_right hc) (Submodule.smul_mem _ c h2)
      rwa [sub_add_cancel] at h3
  obtain ⟨w, hw⟩ := hNY (hNm h)
  have h1 := (hY1 (w, 0)).symm.trans ((congrArg Prod.fst hw).trans hh)
  rw [show w = 0 from h1, map_zero] at hw
  exact (congrArg Prod.snd hw).symm

end Comparison

end StatementNotions.SmallHopf

end
