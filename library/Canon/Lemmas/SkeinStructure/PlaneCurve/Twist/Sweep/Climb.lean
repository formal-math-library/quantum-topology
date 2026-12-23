/-
Eigenvectors of an operator preserving a flag adapted to a good pattern.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Stabiliser
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Operators preserving an adapted flag

Let the levels `σ content` of a basis filter a space with an operator and a covector which follow
the pattern of a diagram up to higher levels.  An operator `H` which preserves the levels, is
killed by the covector and satisfies `H a = a H - θ σ a` induces on the pieces an operator which,
less `θ` times the level, commutes with the pattern and is killed by its covector.  When every
such operator is nilpotent, an eigenvector of `H` climbs every level at which its value is not
`θ` times the level.

## Main results

* `SkeinStructure.PlaneCurve.mem_levelSpan_of_apply_eq_smul`.
-/

open Set Module

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {V : Type} [AddCommGroup V] [Module ℂ V] {μ : YoungDiagram} {σ : ℤ}

/-- A vector lies in a level when all its coordinates below the level vanish. -/
theorem mem_levelSpan_iff (b : Basis μ.cells ℂ V) {c : ℤ} {v : V} :
    v ∈ levelSpan μ σ b c ↔ ∀ p : μ.cells, b.repr v p ≠ 0 → c ≤ σ * content p.1 := by
  simp [levelSpan, Basis.mem_span_image, Set.subset_def, Finsupp.mem_support_iff]

/-- A basis vector lies in the levels up to its own. -/
theorem mem_levelSpan_self (b : Basis μ.cells ℂ V) {c : ℤ} {p : μ.cells}
    (h : c ≤ σ * content p.1) : b p ∈ levelSpan μ σ b c :=
  Submodule.subset_span ⟨p, h, rfl⟩

/-- The levels decrease. -/
theorem levelSpan_anti (b : μ.cells → V) {c d : ℤ} (h : c ≤ d) :
    levelSpan μ σ b d ≤ levelSpan μ σ b c :=
  Submodule.span_mono (image_mono fun _ hp => h.trans hp)

/-- The pattern sends a cell to the level one step from its own. -/
theorem goodNext_mem_levelSpan (b : Basis μ.cells ℂ V) (p : μ.cells) :
    goodNext μ b p ∈ levelSpan μ σ b (σ * (content p.1 - 1)) := by
  unfold goodNext
  split
  · exact mem_levelSpan_self b (by simp [content_nextCell])
  · exact zero_mem _

/-- The component in one content. -/
def contentPart (b : Basis μ.cells ℂ V) (c : ℤ) : End ℂ V :=
  b.constr ℂ fun p => if content p.1 = c then b p else 0

/-- The part of one content on a basis vector. -/
theorem contentPart_basis (b : Basis μ.cells ℂ V) (c : ℤ) (p : μ.cells) :
    contentPart b c (b p) = if content p.1 = c then b p else 0 :=
  b.constr_basis ℂ _ p

/-- A component of one content vanishes on the higher levels. -/
theorem contentPart_eq_zero (b : Basis μ.cells ℂ V) {c : ℤ} {v : V}
    (h : v ∈ levelSpan μ σ b (σ * c + 1)) : contentPart b c v = 0 := by
  suffices hs : levelSpan μ σ b (σ * c + 1) ≤ LinearMap.ker (contentPart b c) from hs h
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, contentPart_basis, if_neg]
  intro hpc
  have hp' : σ * c + 1 ≤ σ * content p.1 := hp
  rw [hpc] at hp'
  omega

/-- A level is the component of that level plus the higher levels. -/
theorem sub_contentPart_mem (hσ : σ ≠ 0) (b : Basis μ.cells ℂ V) {c : ℤ} {v : V}
    (h : v ∈ levelSpan μ σ b (σ * c)) :
    v - contentPart b c v ∈ levelSpan μ σ b (σ * c + 1) := by
  suffices hs : levelSpan μ σ b (σ * c) ≤
      (levelSpan μ σ b (σ * c + 1)).comap (1 - contentPart b c) from hs h
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, Module.End.one_apply,
    contentPart_basis]
  split_ifs with hpc
  · simp
  · rw [sub_zero]
    refine mem_levelSpan_self b (Int.lt_iff_add_one_le.1 (lt_of_le_of_ne hp ?_))
    exact fun h => hpc (mul_left_cancel₀ hσ h.symm)

variable {a : End ℂ V} {η : Dual ℂ V} {b : Basis μ.cells ℂ V}

/-- The operator lowers no level by more than `σ`. -/
theorem apply_mem_levelSpan (hσ : σ = 1 ∨ σ = -1)
    (ha : ∀ p : μ.cells, a (b p) - goodNext μ b p ∈ levelSpan μ σ b (σ * (content p.1 - 1) + 1))
    {c : ℤ} {v : V} (h : v ∈ levelSpan μ σ b c) : a v ∈ levelSpan μ σ b (c - σ) := by
  suffices hs : levelSpan μ σ b c ≤ (levelSpan μ σ b (c - σ)).comap a from hs h
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  have hp' : c ≤ σ * content p.1 := hp
  have hle : c - σ ≤ σ * (content p.1 - 1) := by rcases hσ with rfl | rfl <;> omega
  show a (b p) ∈ levelSpan μ σ b (c - σ)
  rw [← sub_add_cancel (a (b p)) (goodNext μ b p)]
  exact Submodule.add_mem _ (levelSpan_anti b (hle.trans (by omega)) (ha p))
    (levelSpan_anti b hle (goodNext_mem_levelSpan b p))

/-- An operator that preserves the levels of a basis preserves every level. -/
theorem apply_mem_levelSpan_of_basis {H : End ℂ V}
    (hH : ∀ p : μ.cells, H (b p) ∈ levelSpan μ σ b (σ * content p.1)) {c : ℤ} {v : V}
    (h : v ∈ levelSpan μ σ b c) : H v ∈ levelSpan μ σ b c := by
  suffices hs : levelSpan μ σ b c ≤ (levelSpan μ σ b c).comap H from hs h
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  exact levelSpan_anti b hp (hH p)

/-- The operator on the pieces, less `θ` times the level. -/
def reducedPart (b : Basis μ.cells ℂ V) (σ θ : ℤ) (H : End ℂ V) : End ℂ V :=
  b.constr ℂ fun p => contentPart b (content p.1) (H (b p)) -
    ((θ * (σ * content p.1) : ℤ) : ℂ) • b p

/-- The pattern moves the component of content `c` to that of content `c - 1`. -/
theorem contentPart_patternOp (b : Basis μ.cells ℂ V) (c : ℤ) (v : V) :
    contentPart b (c - 1) (patternOp b v) = patternOp b (contentPart b c v) := by
  refine LinearMap.congr_fun (b.ext fun p => ?_ :
    (contentPart b (c - 1)).comp (patternOp b) = (patternOp b).comp (contentPart b c)) v
  have hnext : patternOp b (b p) = goodNext μ b p := b.constr_basis ℂ _ p
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hnext, contentPart_basis]
  have hc : content p.1 = c ↔ content (nextCell p.1) = c - 1 := by
    rw [content_nextCell]
    omega
  by_cases h : content p.1 = c
  · rw [if_pos h, hnext]
    unfold goodNext
    split
    · rw [contentPart_basis, if_pos (hc.1 h)]
    · rw [map_zero]
  · rw [if_neg h, map_zero]
    unfold goodNext
    split
    · rw [contentPart_basis, if_neg (mt hc.2 h)]
    · rw [map_zero]

/-- The reduced operator commutes with the pattern. -/
theorem reducedPart_commute (hσ : σ = 1 ∨ σ = -1)
    (ha : ∀ p : μ.cells, a (b p) - goodNext μ b p ∈ levelSpan μ σ b (σ * (content p.1 - 1) + 1))
    {H : End ℂ V} {θ : ℤ} (hH : ∀ p : μ.cells, H (b p) ∈ levelSpan μ σ b (σ * content p.1))
    (hcomm : ∀ v, H (a v) = a (H v) - ((θ * σ : ℤ) : ℂ) • a v) :
    Commute (reducedPart b σ θ H) (patternOp b) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> decide
  refine b.ext fun p => ?_
  set c := content p.1
  have hnext : patternOp b (b p) = goodNext μ b p := b.constr_basis ℂ _ p
  -- the image of `H a (b p)` in the content `c - 1`, computed twice
  have hleft : contentPart b (c - 1) (H (a (b p))) =
      contentPart b (c - 1) (H (goodNext μ b p)) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact contentPart_eq_zero b (apply_mem_levelSpan_of_basis hH (ha p))
  have hstep : ∀ v ∈ levelSpan μ σ b (σ * c + 1), contentPart b (c - 1) (a v) = 0 := fun v hv => by
    refine contentPart_eq_zero (σ := σ) b ?_
    convert apply_mem_levelSpan hσ ha hv using 2
    ring
  have hlow : ∀ q : μ.cells, contentPart b (c - 1) (a (b q)) = patternOp b (b q) ∨
      content q.1 ≠ c := fun q => by
    by_cases hq : content q.1 = c
    · left
      rw [← sub_add_cancel (a (b q)) (goodNext μ b q), map_add,
        contentPart_eq_zero (σ := σ) b (by simpa [hq] using ha q), zero_add,
        ← b.constr_basis ℂ (goodNext μ b) q]
      show contentPart b (c - 1) (patternOp b (b q)) = _
      rw [contentPart_patternOp, contentPart_basis, if_pos hq]
    · exact Or.inr hq
  have hright : contentPart b (c - 1) (a (H (b p))) =
      patternOp b (contentPart b c (H (b p))) := by
    conv_lhs => rw [← sub_add_cancel (H (b p)) (contentPart b c (H (b p)))]
    rw [map_add, map_add, hstep _ (sub_contentPart_mem hσ0 b (hH p)), zero_add]
    refine LinearMap.congr_fun (b.ext fun q => ?_ :
      (contentPart b (c - 1)).comp (a.comp (contentPart b c)) =
        (patternOp b).comp (contentPart b c)) (H (b p))
    simp only [LinearMap.comp_apply, contentPart_basis]
    rcases hlow q with h | h
    · split_ifs <;> simp [h]
    · simp [h]
  have hcp : contentPart b (c - 1) (a (b p)) = goodNext μ b p := by
    rcases hlow p with h | h
    · rw [h, hnext]
    · exact absurd rfl h
  -- the pattern after, and before, the reduced operator
  simp only [Module.End.mul_apply, hnext]
  rw [reducedPart, b.constr_basis, map_sub, map_smul, hnext, ← hright]
  have hkey : contentPart b (c - 1) (H (goodNext μ b p)) =
      contentPart b (c - 1) (a (H (b p))) - ((θ * σ : ℤ) : ℂ) • goodNext μ b p := by
    rw [← hleft, hcomm, map_sub, map_smul, hcp]
  rw [eq_add_of_sub_eq' hkey.symm]
  unfold goodNext
  split
  · rw [b.constr_basis]
    simp only [content_nextCell, c]
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_one]
    module
  · simp

/-- The covector of the pattern kills the reduced operator. -/
theorem patternCovector_comp_reducedPart (hσ : σ = 1 ∨ σ = -1)
    (hη : ∀ p : μ.cells, 0 ≤ σ * content p.1 → η (b p) = diagValue p.1)
    {H : End ℂ V} {θ : ℤ} (hH : ∀ p : μ.cells, H (b p) ∈ levelSpan μ σ b (σ * content p.1))
    (hηH : η ∘ₗ H = 0) : patternCovector b ∘ₗ reducedPart b σ θ H = 0 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> decide
  have hdiag : ∀ q : μ.cells, content q.1 ≠ 0 → diagValue q.1 = 0 := fun q hq => if_neg fun h =>
    hq (by simp [content, h])
  have hhigh : ∀ v ∈ levelSpan μ σ b 1, η v = 0 := fun v hv => by
    suffices hs : levelSpan μ σ b 1 ≤ LinearMap.ker η from hs hv
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    have hq' : 1 ≤ σ * content q.1 := hq
    rw [SetLike.mem_coe, LinearMap.mem_ker, hη q (by omega), hdiag q]
    rintro h
    simp [h] at hq'
  refine b.ext fun p => ?_
  simp only [LinearMap.comp_apply, reducedPart, b.constr_basis, map_sub, map_smul,
    LinearMap.zero_apply]
  by_cases hc : content p.1 = 0
  · have hmem := hH p
    rw [hc] at hmem ⊢
    have heq : patternCovector b (contentPart b 0 (H (b p))) =
        η (contentPart b 0 (H (b p))) := by
      refine LinearMap.congr_fun (b.ext fun q => ?_ :
        (patternCovector b).comp (contentPart b 0) = η.comp (contentPart b 0)) (H (b p))
      simp only [LinearMap.comp_apply, contentPart_basis]
      split_ifs with h
      · rw [patternCovector, b.constr_basis, hη q (by simp [h])]
      · simp
    have hzero := hhigh _ (by simpa using sub_contentPart_mem hσ0 b hmem)
    rw [map_sub, show η (H (b p)) = 0 from LinearMap.congr_fun hηH (b p), zero_sub,
      neg_eq_zero] at hzero
    simp [heq, hzero]
  · have hz : patternCovector b ∘ₗ contentPart b (content p.1) = 0 := b.ext fun q => by
      simp only [LinearMap.comp_apply, contentPart_basis, LinearMap.zero_apply]
      split_ifs with h
      · rw [patternCovector, b.constr_basis]
        exact hdiag q (by rwa [h])
      · simp
    rw [show patternCovector b (b p) = diagValue p.1 from b.constr_basis ℂ _ p, hdiag p hc,
      smul_zero, sub_zero]
    exact LinearMap.congr_fun hz (H (b p))

variable {H : End ℂ V} {θ : ℤ}

/-- On the level `σ c` the operator is `θ σ c` plus the reduced operator. -/
theorem sub_smul_sub_reducedPart_mem (hσ0 : σ ≠ 0)
    (hH : ∀ p : μ.cells, H (b p) ∈ levelSpan μ σ b (σ * content p.1)) {c : ℤ} {v : V}
    (hv : v ∈ levelSpan μ σ b (σ * c)) :
    H v - ((θ * (σ * c) : ℤ) : ℂ) • v - reducedPart b σ θ H v ∈ levelSpan μ σ b (σ * c + 1) ∧
      reducedPart b σ θ H v ∈ levelSpan μ σ b (σ * c) := by
  let R : End ℂ V := H - ((θ * (σ * c) : ℤ) : ℂ) • (1 : End ℂ V) - reducedPart b σ θ H
  suffices hs : levelSpan μ σ b (σ * c) ≤
      (levelSpan μ σ b (σ * c + 1)).comap R ⊓
        (levelSpan μ σ b (σ * c)).comap (reducedPart b σ θ H) by
    simpa [R] using hs hv
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  have hp' : σ * c ≤ σ * content p.1 := hp
  have hT : reducedPart b σ θ H (b p) ∈ levelSpan μ σ b (σ * content p.1) := by
    rw [reducedPart, b.constr_basis]
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ (mem_levelSpan_self b le_rfl))
    have := Submodule.sub_mem _ (hH p)
      (levelSpan_anti b (by omega : σ * content p.1 ≤ σ * content p.1 + 1)
        (sub_contentPart_mem hσ0 b (hH p)))
    simpa using this
  refine ⟨?_, levelSpan_anti b hp' hT⟩
  show R (b p) ∈ levelSpan μ σ b (σ * c + 1)
  rcases eq_or_lt_of_le hp' with h | h
  · obtain rfl := mul_left_cancel₀ hσ0 h
    simp only [R, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, reducedPart,
      b.constr_basis]
    convert sub_contentPart_mem hσ0 b (hH p) using 1
    abel
  · exact levelSpan_anti b (Int.lt_iff_add_one_le.1 h) (Submodule.sub_mem _ (Submodule.sub_mem _
      (hH p) (Submodule.smul_mem _ _ (mem_levelSpan_self b le_rfl))) hT)

/-- **Climbing.**  An eigenvector in a level climbs to every higher level, as long as its value
is not `θ` times a level passed. -/
theorem mem_levelSpan_of_apply_eq_smul (hσ : σ = 1 ∨ σ = -1)
    (hH : ∀ p : μ.cells, H (b p) ∈ levelSpan μ σ b (σ * content p.1))
    (hT : IsNilpotent (reducedPart b σ θ H)) {u : V} {w : ℤ} (hu : H u = (w : ℂ) • u) {s : ℤ}
    (hus : u ∈ levelSpan μ σ b s) (m : ℕ) (hw : ∀ i : ℕ, i < m → w ≠ θ * (s + i)) :
    u ∈ levelSpan μ σ b (s + m) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> decide
  induction m with
  | zero => simpa using hus
  | succ m ih =>
    have hu' := ih fun i hi => hw i (by omega)
    obtain ⟨c, hc⟩ : ∃ c, s + (m : ℤ) = σ * c := ⟨σ * (s + m), by
      rcases hσ with rfl | rfl <;> ring⟩
    rw [hc] at hu'
    set z : ℂ := ((w - θ * (σ * c) : ℤ) : ℂ)
    set T := reducedPart b σ θ H
    -- the powers of `z` agree on `u` with the powers of the reduced operator
    have hpow : ∀ k : ℕ, z ^ k • u - (T ^ k) u ∈ levelSpan μ σ b (σ * c + 1) ∧
        (T ^ k) u ∈ levelSpan μ σ b (σ * c) := by
      intro k
      induction k with
      | zero => exact ⟨by simp, by simpa using hu'⟩
      | succ k ihk =>
        obtain ⟨h1, h2⟩ := sub_smul_sub_reducedPart_mem (θ := θ) hσ0 hH ihk.2
        refine ⟨?_, by rw [pow_succ']; exact h2⟩
        -- `R = H - θ σ c` preserves the next level and multiplies `u` by `z`
        let R : End ℂ V := H - ((θ * (σ * c) : ℤ) : ℂ) • (1 : End ℂ V)
        have hR : R (z ^ k • u - (T ^ k) u) ∈ levelSpan μ σ b (σ * c + 1) := by
          simp only [R, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
          exact Submodule.sub_mem _ (apply_mem_levelSpan_of_basis hH ihk.1)
            (Submodule.smul_mem _ _ ihk.1)
        have hRu : R u = z • u := by
          simp only [R, z, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hu,
            Int.cast_sub, sub_smul]
        rw [map_sub, map_smul, hRu, smul_smul, ← pow_succ] at hR
        rw [pow_succ' T, Module.End.mul_apply]
        have h3 := Submodule.add_mem _ hR h1
        convert h3 using 1
        simp only [R, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        abel
    obtain ⟨k, hk⟩ := hT
    have hz : z ≠ 0 := by
      simp only [z, ne_eq, Int.cast_eq_zero, sub_eq_zero, ← hc]
      exact hw m (by omega)
    have h := (hpow k).1
    rw [show T ^ k = 0 from hk, LinearMap.zero_apply, sub_zero] at h
    rw [show s + ((m + 1 : ℕ) : ℤ) = σ * c + 1 by omega]
    simpa [smul_smul, inv_mul_cancel₀ (pow_ne_zero k hz)] using
      Submodule.smul_mem _ ((z ^ k)⁻¹) h

end SkeinStructure.PlaneCurve

end
