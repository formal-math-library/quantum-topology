import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Contracting a family of cubes

A square-zero matrix over a field is *cubical* for a height `s` valued in finite sets, a key and a
set of directions `M` for each key when its non-zero entries are exactly the edges of disjoint
cubes, one for each key, in the directions of that key. Every cube with at least one direction is
contractible, so the complex is homotopy equivalent to the span of the vertices of the
zero-dimensional cubes. This is the algebra behind Lee's computation of the deformed Khovanov
homology.
-/

namespace Canon.LinkHomology

open Matrix

variable {ι α κ K : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] [DecidableEq κ] [Field K]

/-- The hypotheses that make the square-zero matrix `d` a disjoint union of cubes. -/
structure CubicalMatrix (d : Matrix ι ι K) (s : ι → Finset α) (key : ι → κ)
    (dirs : κ → Finset α) : Prop where
  mul_self : d * d = 0
  injective : ∀ i j, key i = key j → s i = s j → i = j
  entry_ne_zero_iff : ∀ i j, d i j ≠ 0 ↔
    key i = key j ∧ ∃ c ∈ dirs (key i), c ∉ s i ∧ s j = insert c (s i)
  exists_insert : ∀ i, ∀ c ∈ dirs (key i), ∃ j, key j = key i ∧ s j = insert c (s i)
  exists_erase : ∀ i, ∀ c ∈ dirs (key i), ∃ j, key j = key i ∧ s j = (s i).erase c

namespace CubicalMatrix

variable (d : Matrix ι ι K) (s : ι → Finset α) (key : ι → κ) (dirs : κ → Finset α)

/-- The contracting homotopy: it runs backwards along the least direction of each cube. -/
noncomputable def homotopy : Matrix ι ι K := fun i j =>
  if h : (dirs (key i)).Nonempty then
    if key j = key i ∧ (dirs (key i)).min' h ∈ s i ∧ s j = (s i).erase ((dirs (key i)).min' h)
    then (d j i)⁻¹ else 0
  else 0

variable {d s key dirs}

omit [Fintype ι] [DecidableEq ι] in
lemma homotopy_ne_zero {i j : ι} (h : homotopy d s key dirs i j ≠ 0) :
    ∃ hne : (dirs (key i)).Nonempty, key j = key i ∧ (dirs (key i)).min' hne ∈ s i ∧
      s j = (s i).erase ((dirs (key i)).min' hne) := by
  unfold homotopy at h
  split_ifs at h with hne hc
  · exact ⟨hne, hc⟩
  all_goals exact absurd rfl h

omit [Fintype ι] [DecidableEq ι] in
lemma homotopy_eq {i j : ι} (hne : (dirs (key i)).Nonempty) (hk : key j = key i)
    (hm : (dirs (key i)).min' hne ∈ s i)
    (hs : s j = (s i).erase ((dirs (key i)).min' hne)) :
    homotopy d s key dirs i j = (d j i)⁻¹ := by
  simp only [homotopy]
  rw [dif_pos hne, if_pos ⟨hk, hm, hs⟩]

variable (hd : CubicalMatrix d s key dirs)
include hd

omit [DecidableEq ι] [DecidableEq κ] in
lemma entry_eq_zero_of_dirs_empty {i : ι} (hi : dirs (key i) = ∅) (j : ι) : d i j = 0 := by
  by_contra h
  obtain ⟨-, c, hc, -⟩ := (hd.entry_ne_zero_iff i j).1 h
  simp [hi] at hc

omit [DecidableEq ι] [DecidableEq κ] in
lemma entry_eq_zero_of_dirs_empty_right {j : ι} (hj : dirs (key j) = ∅) (i : ι) : d i j = 0 := by
  by_contra h
  obtain ⟨hk, c, hc, -⟩ := (hd.entry_ne_zero_iff i j).1 h
  simp [hk, hj] at hc

/-- A row at a vertex on the far side of the least direction. -/
lemma homotopy_row_mem {i : ι} (hne : (dirs (key i)).Nonempty)
    (hm : (dirs (key i)).min' hne ∈ s i) (k : ι) :
    (homotopy d s key dirs * d + d * homotopy d s key dirs) i k = (1 : Matrix ι ι K) i k := by
  set h := homotopy d s key dirs with hh
  set c₀ := (dirs (key i)).min' hne with hc₀
  have hc₀m : c₀ ∈ dirs (key i) := Finset.min'_mem _ _
  obtain ⟨j₀, hj₀k, hj₀s⟩ := hd.exists_erase i c₀ hc₀m
  have hji : d j₀ i ≠ 0 := (hd.entry_ne_zero_iff j₀ i).2 ⟨hj₀k, c₀, hj₀k ▸ hc₀m, by
    rw [hj₀s]; simp, by rw [hj₀s, Finset.insert_erase hm]⟩
  have h1 : (h * d) i k = (d j₀ i)⁻¹ * d j₀ k := by
    rw [mul_apply, Finset.sum_eq_single j₀]
    · rw [hh, homotopy_eq hne hj₀k hm hj₀s]
    · intro j _ hj
      by_contra hne'
      obtain ⟨_, hk', _, hs'⟩ := homotopy_ne_zero (left_ne_zero_of_mul hne')
      exact hj (hd.injective j j₀ (hk'.trans hj₀k.symm) (hs'.trans hj₀s.symm))
    · simp
  rw [Matrix.add_apply, h1]
  by_cases hik : k = i
  · subst hik
    have h2 : (d * h) k k = 0 := by
      rw [mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_contra hne'
      obtain ⟨hkk, c, -, hcs, hsj⟩ := (hd.entry_ne_zero_iff k j).1 (left_ne_zero_of_mul hne')
      obtain ⟨hne'', _, _, hs'⟩ := homotopy_ne_zero (right_ne_zero_of_mul hne')
      have hh0 : (dirs (key j)).min' hne'' = c₀ := by
        simp only [hc₀, ← hkk]
      rw [hh0] at hs'
      exact Finset.notMem_erase c₀ (s j) (hs' ▸ hm)
    simp [h2, hji]
  rw [one_apply_ne (Ne.symm hik)]
  by_cases hstep : key k = key i ∧
      ∃ c ∈ dirs (key i), c ∉ s j₀ ∧ c ≠ c₀ ∧ s k = insert c (s j₀)
  · obtain ⟨hkk, c, hc, hcj, hcne, hsk⟩ := hstep
    have hci : c ∉ s i := fun h' => hcj (by rw [hj₀s]; exact Finset.mem_erase.2 ⟨hcne, h'⟩)
    obtain ⟨j₁, hj₁k, hj₁s⟩ := hd.exists_insert i c hc
    have hij₁ : d i j₁ ≠ 0 :=
      (hd.entry_ne_zero_iff i j₁).2 ⟨hj₁k.symm, c, hc, hci, hj₁s⟩
    have hkj₁ : d k j₁ ≠ 0 := (hd.entry_ne_zero_iff k j₁).2 ⟨hkk.trans hj₁k.symm, c₀,
      hkk ▸ hc₀m, by rw [hsk, hj₀s]; simp [hcne.symm],
      by rw [hj₁s, hsk, hj₀s, Finset.insert_comm, Finset.insert_erase hm]⟩
    have hne₁ : (dirs (key j₁)).Nonempty := hj₁k ▸ hne
    have hmin : (dirs (key j₁)).min' hne₁ = c₀ := by simp only [hc₀, hj₁k]
    have hh1 : h j₁ k = (d k j₁)⁻¹ := homotopy_eq hne₁ (hkk.trans hj₁k.symm)
      (by rw [hmin, hj₁s]; exact Finset.mem_insert_of_mem hm)
      (by rw [hmin, hsk, hj₁s, hj₀s, Finset.erase_insert_of_ne hcne])
    have h2 : (d * h) i k = d i j₁ * (d k j₁)⁻¹ := by
      rw [mul_apply, Finset.sum_eq_single j₁]
      · rw [hh1]
      · intro j _ hj
        by_contra hne'
        obtain ⟨hkey, c', -, hc's, hsj⟩ :=
          (hd.entry_ne_zero_iff i j).1 (left_ne_zero_of_mul hne')
        obtain ⟨hne'', _, _, hs'⟩ := homotopy_ne_zero (right_ne_zero_of_mul hne')
        have hh0 : (dirs (key j)).min' hne'' = c₀ := by simp only [hc₀, ← hkey]
        have hc'ne : c' ≠ c₀ := fun h' => hc's (h' ▸ hm)
        rw [hh0, hsj, Finset.erase_insert_of_ne hc'ne, ← hj₀s, hsk] at hs'
        have hcc : c = c' := by
          have := hs' ▸ Finset.mem_insert_self c (s j₀)
          simpa [hcj] using this
        subst hcc
        exact hj (hd.injective j j₁ (hkey.symm.trans hj₁k.symm) (hsj.trans hj₁s.symm))
      · simp
    rw [h2]
    have hsq : d j₀ i * d i j₁ + d j₀ k * d k j₁ = 0 := by
      have := congrFun (congrFun hd.mul_self j₀) j₁
      rw [mul_apply, Matrix.zero_apply] at this
      rw [← Finset.sum_pair (f := fun j => d j₀ j * d j j₁) (Ne.symm hik),
        Finset.sum_subset (Finset.subset_univ _), this]
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      by_contra hne'
      obtain ⟨ka, a, -, ha, hsa⟩ := (hd.entry_ne_zero_iff j₀ j).1 (left_ne_zero_of_mul hne')
      obtain ⟨-, b, -, hb, hsb⟩ := (hd.entry_ne_zero_iff j j₁).1 (right_ne_zero_of_mul hne')
      have hmem : a = c₀ ∨ a = c := by
        have h' : a ∈ s j₁ := by rw [hsb, hsa]; simp
        rw [hj₁s, ← Finset.insert_erase hm, ← hj₀s] at h'
        simp only [Finset.mem_insert] at h'
        tauto
      rcases hmem with rfl | rfl
      · exact hj.1 (hd.injective j i (ka.symm.trans hj₀k)
          (by rw [hsa, hj₀s, Finset.insert_erase hm]))
      · exact hj.2 (hd.injective j k (ka.symm.trans (hj₀k.trans hkk.symm)) (hsa.trans hsk.symm))
    field_simp
    linear_combination hsq
  · have hA : d j₀ k = 0 := by
      by_contra hne'
      obtain ⟨hkey, c, hc, hcs, hsk⟩ := (hd.entry_ne_zero_iff j₀ k).1 hne'
      refine hstep ⟨hkey.symm.trans hj₀k, c, hj₀k ▸ hc, hcs, ?_, hsk⟩
      rintro rfl
      exact hik (hd.injective k i (hkey.symm.trans hj₀k)
        (by rw [hsk, hj₀s, Finset.insert_erase hm]))
    have hB : (d * h) i k = 0 := by
      rw [mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_contra hne'
      obtain ⟨hkey, c', hc', hc's, hsj⟩ :=
        (hd.entry_ne_zero_iff i j).1 (left_ne_zero_of_mul hne')
      obtain ⟨hne'', hkk, _, hs'⟩ := homotopy_ne_zero (right_ne_zero_of_mul hne')
      have hh0 : (dirs (key j)).min' hne'' = c₀ := by simp only [hc₀, ← hkey]
      have hc'ne : c' ≠ c₀ := fun h' => hc's (h' ▸ hm)
      rw [hh0, hsj, Finset.erase_insert_of_ne hc'ne, ← hj₀s] at hs'
      exact hstep ⟨hkk.trans hkey.symm, c', hc',
        fun h' => hc's (Finset.mem_of_mem_erase (hj₀s ▸ h')), hc'ne, hs'⟩
    simp [hA, hB]

/-- A row at a vertex on the near side of the least direction. -/
lemma homotopy_row_notMem {i : ι} (hne : (dirs (key i)).Nonempty)
    (hm : (dirs (key i)).min' hne ∉ s i) (k : ι) :
    (homotopy d s key dirs * d + d * homotopy d s key dirs) i k = (1 : Matrix ι ι K) i k := by
  set h := homotopy d s key dirs with hh
  set c₀ := (dirs (key i)).min' hne with hc₀
  have hc₀m : c₀ ∈ dirs (key i) := Finset.min'_mem _ _
  obtain ⟨j₁, hj₁k, hj₁s⟩ := hd.exists_insert i c₀ hc₀m
  have hij₁ : d i j₁ ≠ 0 := (hd.entry_ne_zero_iff i j₁).2 ⟨hj₁k.symm, c₀, hc₀m, hm, hj₁s⟩
  have h1 : (h * d) i k = 0 := by
    rw [mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_contra hne'
    obtain ⟨_, _, hmem, _⟩ := homotopy_ne_zero (left_ne_zero_of_mul hne')
    exact hm hmem
  rw [Matrix.add_apply, h1, zero_add]
  have hne₁ : (dirs (key j₁)).Nonempty := hj₁k ▸ hne
  have hmin : (dirs (key j₁)).min' hne₁ = c₀ := by simp only [hc₀, hj₁k]
  have honly : ∀ j, d i j * h j k ≠ 0 → j = j₁ ∧ k = i := by
    intro j hne'
    obtain ⟨hkey, c, -, hcs, hsj⟩ := (hd.entry_ne_zero_iff i j).1 (left_ne_zero_of_mul hne')
    obtain ⟨hne'', hkk, hmem, hsk⟩ := homotopy_ne_zero (right_ne_zero_of_mul hne')
    have hh0 : (dirs (key j)).min' hne'' = c₀ := by simp only [hc₀, ← hkey]
    rw [hh0] at hmem hsk
    have hc : c = c₀ := by
      rw [hsj] at hmem
      simpa [hm, eq_comm] using hmem
    subst hc
    refine ⟨hd.injective j j₁ (hkey.symm.trans hj₁k.symm) (hsj.trans hj₁s.symm),
      hd.injective k i (hkk.trans hkey.symm) ?_⟩
    rw [hsk, hsj, Finset.erase_insert hcs]
  rw [mul_apply, Finset.sum_eq_single j₁]
  · by_cases hik : k = i
    · subst hik
      rw [hh, homotopy_eq hne₁ hj₁k.symm (by rw [hmin, hj₁s]; exact Finset.mem_insert_self _ _)
        (by rw [hmin, hj₁s, Finset.erase_insert hm])]
      simp [hij₁]
    · rw [one_apply_ne (Ne.symm hik)]
      by_contra hne'
      exact hik (honly j₁ hne').2
  · intro j _ hj
    by_contra hne'
    exact hj (honly j hne').1
  · simp

/-- The homotopy contracts everything but the zero-dimensional cubes. -/
theorem homotopy_mul_add :
    homotopy d s key dirs * d + d * homotopy d s key dirs =
      diagonal fun i => if dirs (key i) = ∅ then (0 : K) else 1 := by
  ext i k
  rcases (dirs (key i)).eq_empty_or_nonempty with he | hne
  · have h0 : (diagonal fun i => if dirs (key i) = ∅ then (0 : K) else 1) i k = 0 := by
      rcases eq_or_ne i k with rfl | hik
      · simp [he]
      · exact diagonal_apply_ne _ hik
    rw [h0, Matrix.add_apply, mul_apply, mul_apply]
    have ha : ∀ j, homotopy d s key dirs i j = 0 := fun j => by
      simp [homotopy, he]
    simp [ha, hd.entry_eq_zero_of_dirs_empty he]
  · have h0 : (diagonal fun i => if dirs (key i) = ∅ then (0 : K) else 1) i k =
        (1 : Matrix ι ι K) i k := by
      rcases eq_or_ne i k with rfl | hik
      · simp [hne.ne_empty]
      · simp [diagonal_apply_ne _ hik, one_apply_ne hik]
    rw [h0]
    by_cases hm : (dirs (key i)).min' hne ∈ s i
    · exact hd.homotopy_row_mem hne hm k
    · exact hd.homotopy_row_notMem hne hm k

end CubicalMatrix

end Canon.LinkHomology
