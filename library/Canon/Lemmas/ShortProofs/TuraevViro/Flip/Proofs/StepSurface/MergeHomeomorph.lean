/-
The complex of a surface with a vertex of three triangles removed, on the same space.
-/
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.StdSimplexMap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The merged complex on the same space

A complex in which the vertex `x` lies in the three triangles over the sides of `abc` only, and
which has no simplex `abc`, has the realisation of the complex with `x` removed and `abc` added:
the common weight at `a`, `b`, `c` is moved to `x`.

## Main definitions

* `coneShift`: the move of the common weight.

## Main results

* `exists_mergeHomeomorph`: the complex and the homeomorphism.
-/

open Set Function AbstractSimplicialComplex
open scoped Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n : ℕ} (a b c x : Fin n)

/-- The common weight at `a`, `b` and `c` moved to `x`. -/
def coneShift (z : Fin n → ℝ) : Fin n → ℝ :=
  z + min (z a) (min (z b) (z c)) •
    (3 • Pi.single x 1 - Pi.single a 1 - Pi.single b 1 - Pi.single c 1)

/-- The weight at `x` given back to `a`, `b` and `c`. -/
def coneBack (z : Fin n → ℝ) : Fin n → ℝ :=
  z + (z x / 3) • (Pi.single a 1 + Pi.single b 1 + Pi.single c 1 - 3 • Pi.single x 1)

theorem continuous_coneShift : Continuous (coneShift a b c x) :=
  continuous_id.add (((continuous_apply a).min ((continuous_apply b).min (continuous_apply c))).smul
    continuous_const)

theorem continuous_coneBack : Continuous (coneBack a b c x) :=
  continuous_id.add (((continuous_apply x).div_const 3).smul continuous_const)

variable {a b c x}

theorem coneShift_eq_self {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i)
    (h : z a = 0 ∨ z b = 0 ∨ z c = 0) : coneShift a b c x z = z := by
  have : min (z a) (min (z b) (z c)) = 0 := by
    rcases h with h | h | h <;> simp [h, hz]
  simp [coneShift, this]

theorem coneBack_eq_self {z : Fin n → ℝ} (h : z x = 0) : coneBack a b c x z = z := by
  simp [coneBack, h]

variable (hne : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x)
include hne

theorem coneShift_apply (z : Fin n → ℝ) :
    coneShift a b c x z a = z a - min (z a) (min (z b) (z c)) ∧
      coneShift a b c x z b = z b - min (z a) (min (z b) (z c)) ∧
      coneShift a b c x z c = z c - min (z a) (min (z b) (z c)) ∧
      coneShift a b c x z x = z x + 3 * min (z a) (min (z b) (z c)) ∧
      ∀ k, k ≠ a → k ≠ b → k ≠ c → k ≠ x → coneShift a b c x z k = z k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  refine ⟨?_, ?_, ?_, ?_, fun k e1 e2 e3 e4 => ?_⟩ <;>
    simp [coneShift, sub_eq_add_neg, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, *]
  ring

theorem coneBack_apply (z : Fin n → ℝ) :
    coneBack a b c x z a = z a + z x / 3 ∧ coneBack a b c x z b = z b + z x / 3 ∧
      coneBack a b c x z c = z c + z x / 3 ∧ coneBack a b c x z x = 0 ∧
      ∀ k, k ≠ a → k ≠ b → k ≠ c → k ≠ x → coneBack a b c x z k = z k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  refine ⟨?_, ?_, ?_, ?_, fun k e1 e2 e3 e4 => ?_⟩ <;>
    simp [coneBack, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, *]

/-- The move and the move back. -/
theorem coneBack_coneShift {z : Fin n → ℝ} (h : z x = 0) :
    coneBack a b c x (coneShift a b c x z) = z := by
  obtain ⟨-, -, -, hx, -⟩ := coneShift_apply hne z
  rw [coneBack, hx, h, coneShift]
  ext k
  simp [Pi.single_apply]
  ring

/-- The move back and the move. -/
theorem coneShift_coneBack {z : Fin n → ℝ} (h : min (z a) (min (z b) (z c)) = 0) :
    coneShift a b c x (coneBack a b c x z) = z := by
  obtain ⟨ha, hb, hc, -⟩ := coneBack_apply hne z
  rw [coneShift, ha, hb, hc, min_add_add_right, min_add_add_right, h, zero_add, coneBack]
  ext k
  simp [Pi.single_apply]
  ring

variable {n' : ℕ} {φ : Fin n' → Fin n}

/-- **The merged complex and its realisation.** -/
theorem exists_mergeHomeomorph (K : AbstractSimplicialComplex (Fin n)) (hφ : Injective φ)
    (hrange : ∀ i, i ∈ range φ ↔ i ≠ x)
    (htri : {x, b, c} ∈ K.faces ∧ {a, x, c} ∈ K.faces ∧ {a, b, x} ∈ K.faces)
    (habc : {a, b, c} ∉ K.faces) (hstar : ∀ s ∈ K.faces, x ∈ s → s ⊆ {a, b, c, x}) :
    ∃ (K' : AbstractSimplicialComplex (Fin n')) (Ψ : K'.stdRealization ≃ₜ K.stdRealization),
      (∀ s, s ∈ K'.faces ↔ s.image φ ∈ K.faces ∨ s.image φ = {a, b, c}) ∧
      ∀ y, (Ψ y : Fin n → ℝ) = coneShift a b c x (FunOnFinite.linearMap ℝ ℝ φ y) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hne
  have hlow : ∀ w : Finset (Fin n), w.Nonempty → w ⊂ {a, b, c} → w ∈ K.faces := fun w hw hlt => by
    obtain ⟨i, hi, hni⟩ := Finset.exists_of_ssubset hlt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact (K.isRelLowerSet_faces htri.1).2 (fun k hk => by
        have := hlt.subset hk; simp at this ⊢; grind) hw
    · exact (K.isRelLowerSet_faces htri.2.1).2 (fun k hk => by
        have := hlt.subset hk; simp at this ⊢; grind) hw
    · exact (K.isRelLowerSet_faces htri.2.2).2 (fun k hk => by
        have := hlt.subset hk; simp at this ⊢; grind) hw
  let K' : AbstractSimplicialComplex (Fin n') :=
    { faces := {s | s.image φ ∈ K.faces ∨ s.image φ = {a, b, c}}
      isRelLowerSet_faces := fun s hs =>
        ⟨Finset.image_nonempty.1 (hs.elim (fun h => (K.isRelLowerSet_faces h).1)
          fun h => h ▸ Finset.insert_nonempty _ _), fun t hts ht => by
            rcases hs with h | h
            · exact Or.inl ((K.isRelLowerSet_faces h).2 (Finset.image_subset_image hts) (ht.image φ))
            · by_cases he : t.image φ = {a, b, c}
              · exact Or.inr he
              · exact Or.inl (hlow _ (ht.image φ)
                  ((h ▸ Finset.image_subset_image hts).ssubset_of_ne he))⟩
      singleton_mem := fun i => Or.inl (by rw [Finset.image_singleton]; exact K.singleton_mem _) }
  let E : (Fin n' → ℝ) → (Fin n → ℝ) := fun y => FunOnFinite.linearMap ℝ ℝ φ y
  have hEc : Continuous E := (FunOnFinite.linearMap ℝ ℝ φ).continuous_of_finiteDimensional
  have hE : ∀ (y : Fin n' → ℝ) i, E y (φ i) = y i := fun y i => by
    simp only [E]
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single i
      (fun l hl hne => absurd (hφ (Finset.mem_filter.1 hl).2) hne) (by simp)]
  have hEs : ∀ {y : Fin n' → ℝ} {s}, y ∈ closedFace s → E y ∈ closedFace (s.image φ) := by
    intro y s hy
    have h0 : ∀ k, k ∉ s.image φ → E y k = 0 := fun k hk => by
      simp only [E]
      rw [FunOnFinite.linearMap_apply_apply]
      refine Finset.sum_eq_zero fun l hl => hy.2 l fun hls => hk ?_
      exact Finset.mem_image.2 ⟨l, hls, (Finset.mem_filter.1 hl).2⟩
    refine ⟨⟨fun k => ?_, ?_⟩, h0⟩
    · simp only [E]
      rw [FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_nonneg fun l _ => hy.1.1 l
    · rw [← Fintype.sum_of_injective φ hφ y (E y) (fun k hk => h0 k fun h => hk (by
        obtain ⟨l, -, e⟩ := Finset.mem_image.1 h
        exact ⟨l, e⟩)) fun l => (hE y l).symm, hy.1.2]
  have hEx : ∀ y : Fin n' → ℝ, E y x = 0 := fun y => by
    simp only [E]
    rw [FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun l hl =>
      absurd (Finset.mem_filter.1 hl).2 ((hrange _).1 ⟨l, rfl⟩)
  -- in the old complex one of the three weights is zero
  have hold0 : ∀ z ∈ K.stdRealization, z a = 0 ∨ z b = 0 ∨ z c = 0 := fun z hz => by
    obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 hz
    by_contra! h
    refine habc ((K.isRelLowerSet_faces hf).2 ?_ (Finset.insert_nonempty _ _))
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    exacts [by_contra fun hn => h.1 (hzf.2 _ hn), by_contra fun hn => h.2.1 (hzf.2 _ hn),
      by_contra fun hn => h.2.2 (hzf.2 _ hn)]
  have hto : ∀ y : K'.stdRealization, coneShift a b c x (E y) ∈ K.stdRealization := fun y => by
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    have hz := hEs hys
    rcases hs with hs | hs
    · have hzK := closedFace_subset_realization K hs hz
      rwa [coneShift_eq_self hz.1.1 (hold0 _ hzK)]
    rw [hs] at hz
    obtain ⟨ha, hb, hc, hx, ho⟩ := coneShift_apply hne (E y)
    have hμ : 0 ≤ min (E y a) (min (E y b) (E y c)) :=
      le_min (hz.1.1 a) (le_min (hz.1.1 b) (hz.1.1 c))
    have h0 : ∀ k, k ∉ ({a, b, c, x} : Finset (Fin n)) → coneShift a b c x (E y) k = 0 :=
      fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [ho k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2]
        exact hz.2 k (by simp [hk.1, hk.2.1, hk.2.2.1])
    have hstd : coneShift a b c x (E y) ∈ stdSimplex ℝ (Fin n) := by
      refine ⟨fun k => ?_, ?_⟩
      · by_cases hk : k ∈ ({a, b, c, x} : Finset (Fin n))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl | rfl
          · rw [ha]; linarith [min_le_left (E y k) (min (E y b) (E y c))]
          · rw [hb]
            linarith [min_le_right (E y a) (min (E y k) (E y c)), min_le_left (E y k) (E y c)]
          · rw [hc]
            linarith [min_le_right (E y a) (min (E y b) (E y k)), min_le_right (E y b) (E y k)]
          · rw [hx]; linarith [hz.1.1 k]
        · rw [h0 k hk]
      · have := hz.1.2
        simp [coneShift, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, this]
        norm_num
    have hmem : ∀ (u v : Fin n) (f : Finset (Fin n)), f ∈ K.faces →
        coneShift a b c x (E y) u = 0 → ({a, b, c, x} : Finset (Fin n)) ⊆ insert u f →
        coneShift a b c x (E y) ∈ K.stdRealization := fun u _ f hf hu hsub =>
      closedFace_subset_realization K hf ⟨hstd, fun k hk => by
        by_cases hku : k = u
        · rw [hku, hu]
        · exact h0 k fun h => hk ((Finset.mem_insert.1 (hsub h)).resolve_left hku)⟩
    rcases min_choice (E y a) (min (E y b) (E y c)) with e | e
    · exact hmem a a _ htri.1 (by rw [ha, e, sub_self]) (by simp [Finset.subset_iff])
    rcases min_choice (E y b) (E y c) with e' | e'
    · exact hmem b b _ htri.2.1 (by rw [hb, e, e', sub_self]) (by simp [Finset.subset_iff])
    · exact hmem c c _ htri.2.2 (by rw [hc, e, e', sub_self]) (by simp [Finset.subset_iff])
  -- the way back
  have hfrom : ∀ z : K.stdRealization, (fun i => coneBack a b c x z (φ i)) ∈ K'.stdRealization :=
    fun z => by
    obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 z.2
    obtain ⟨ha, hb, hc, hx, ho⟩ := coneBack_apply hne (z : Fin n → ℝ)
    by_cases h0 : (z : Fin n → ℝ) x = 0
    · refine mem_iUnion₂.2
        ⟨Finset.univ.filter fun i => (z : Fin n → ℝ) (φ i) ≠ 0, Or.inl ?_, ⟨⟨fun i => ?_, ?_⟩,
          fun i hi => ?_⟩⟩
      · refine (K.isRelLowerSet_faces hf).2 (fun k hk => ?_) (Finset.Nonempty.image ?_ φ)
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
          exact by_contra fun h => (Finset.mem_filter.1 hi).2 (hzf.2 _ h)
        · by_contra he
          rw [Finset.not_nonempty_iff_eq_empty] at he
          have hsum := hzf.1.2
          rw [Finset.sum_eq_zero fun k _ => ?_] at hsum
          · exact zero_ne_one hsum
          by_cases hk : k = x
          · rw [hk, h0]
          obtain ⟨i, rfl⟩ := (hrange k).2 hk
          by_contra hi
          have : i ∈ (∅ : Finset (Fin n')) := he ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
          exact absurd this (Finset.notMem_empty i)
      · show 0 ≤ coneBack a b c x (z : Fin n → ℝ) (φ i)
        rw [coneBack_eq_self h0]; exact hzf.1.1 _
      · rw [coneBack_eq_self h0, ← hzf.1.2]
        exact Fintype.sum_of_injective φ hφ _ _ (fun k hk => by
          rw [show k = x from not_not.1 (mt (hrange k).2 hk), h0]) fun _ => rfl
      · show coneBack a b c x (z : Fin n → ℝ) (φ i) = 0
        rw [coneBack_eq_self h0]
        simpa using hi
    have hfx : f ⊆ {a, b, c, x} := hstar f hf (by_contra fun h => h0 (hzf.2 x h))
    have hzero : ∀ k, k ∉ ({a, b, c} : Finset (Fin n)) →
        coneBack a b c x (z : Fin n → ℝ) k = 0 := fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      by_cases hkx : k = x
      · rw [hkx, hx]
      rw [ho k hk.1 hk.2.1 hk.2.2 hkx]
      exact hzf.2 k fun h => by simpa [hk.1, hk.2.1, hk.2.2, hkx] using hfx h
    obtain ⟨s, hs⟩ : ∃ s : Finset (Fin n'), s.image φ = {a, b, c} := by
      refine ⟨Finset.univ.filter fun i => φ i ∈ ({a, b, c} : Finset (Fin n)), Finset.ext fun k => ?_⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hk => ?_⟩
      obtain ⟨i, rfl⟩ := (hrange k).2 fun e => by subst e; simp [h3.symm, h5.symm, h6.symm] at hk
      exact ⟨i, hk, rfl⟩
    refine mem_iUnion₂.2 ⟨s, Or.inr hs, ⟨⟨fun i => ?_, ?_⟩, fun i hi => hzero _ ?_⟩⟩
    · show 0 ≤ coneBack a b c x (z : Fin n → ℝ) (φ i)
      by_cases hk : φ i ∈ ({a, b, c} : Finset (Fin n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        have := div_nonneg (hzf.1.1 x) (by norm_num : (0 : ℝ) ≤ 3)
        rcases hk with e | e | e <;> rw [e]
        · rw [ha]; linarith [hzf.1.1 a]
        · rw [hb]; linarith [hzf.1.1 b]
        · rw [hc]; linarith [hzf.1.1 c]
      · rw [hzero _ hk]
    · rw [Fintype.sum_of_injective φ hφ _ (coneBack a b c x (z : Fin n → ℝ))
        (fun k hk => by rw [show k = x from not_not.1 (mt (hrange k).2 hk), hx]) fun _ => rfl]
      have := hzf.1.2
      simp [coneBack, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, this]
      norm_num
    · rw [← hs]
      exact fun h => hi (by
        obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h
        exact hφ e ▸ hl)
  let Ψ : K'.stdRealization ≃ₜ K.stdRealization :=
    { toFun := fun y => ⟨_, hto y⟩
      invFun := fun z => ⟨_, hfrom z⟩
      left_inv := fun y => Subtype.ext (funext fun i => by
        show coneBack a b c x (coneShift a b c x (E y)) (φ i) = (y : Fin n' → ℝ) i
        rw [coneBack_coneShift hne (hEx _), hE])
      right_inv := fun z => Subtype.ext (by
        show coneShift a b c x (E fun i => coneBack a b c x z (φ i)) = z
        have he : E (fun i => coneBack a b c x z (φ i)) = coneBack a b c x z := funext fun k => by
          by_cases hk : k = x
          · rw [hk, hEx, (coneBack_apply hne _).2.2.2.1]
          · obtain ⟨i, rfl⟩ := (hrange k).2 hk
            exact hE _ i
        rw [he]
        refine coneShift_coneBack hne ?_
        have hnn := realization_subset_stdSimplex K z.2
        rcases hold0 _ z.2 with h | h | h <;> simp [h, hnn.1])
      continuous_toFun := ((continuous_coneShift a b c x).comp
        (hEc.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((continuous_pi fun i => (continuous_apply (φ i)).comp
        (continuous_coneBack a b c x)).comp continuous_subtype_val).subtype_mk _ }
  exact ⟨K', Ψ, fun _ => Iff.rfl, fun _ => rfl⟩

end ShortProofs.TuraevViroExtended
