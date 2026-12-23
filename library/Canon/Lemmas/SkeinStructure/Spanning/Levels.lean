/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Diagram.Angle
import Canon.Lemmas.Goldman.Turaev.MulAbove

/-!
# Components at separate levels

A link over a diagram whose components lie at separate levels, each one above the one before, is
the product of its components in the framed HOMFLYPT skein algebra of the surface.  So a
subalgebra which contains, for every component of a diagram, one lift of this component alone,
contains one lift of the diagram.

## Main results

* `SkeinStructure.Spanning.mk_mem_of_levels`: components at separate levels multiply.
* `SkeinStructure.Spanning.exists_mk_mem_of_components`: one lift of a diagram from lifts of its
  components.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Goldman Skein Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold J ∞ F]
  {o : Manifold.Orientation J F} {R : Type*} [CommRing R] {a z δ : R}

omit [TopologicalSpace F] in
/-- Heights and gaps are inherited by a part of a diagram. -/
theorem heights_comp {n m : ℕ} {γ : Fin n → ℝ → F} {g : Fin n → ℝ → ℝ} {r : ℝ}
    (hg : IsHeights γ g) (hr : IsGap γ g r) {e : Fin m → Fin n} (he : Injective e) :
    IsHeights (γ ∘ e) (g ∘ e) ∧ IsGap (γ ∘ e) (g ∘ e) r := by
  have hs : ∀ {i j : Fin m} {t t' : ℝ}, SameParam (e i) t (e j) t' → SameParam i t j t' :=
    fun hh => ⟨he hh.1, hh.2⟩
  exact ⟨⟨fun i => hg.contDiff (e i), fun i => hg.periodic (e i),
    fun i t j t' heq hne => hg.ne _ _ _ _ heq (mt hs hne)⟩,
    hr.1, fun i t j t' heq hne => hr.2 _ _ _ _ heq (mt hs hne)⟩

variable (S : Subalgebra R (FramedSkein (thickenedOrientation o) a z δ))

/-- **Levels.**  A lift of a diagram with every component above those before it lies in a
subalgebra as soon as the bands of the components do. -/
theorem mk_mem_of_levels {n : ℕ} {γ : Fin n → ℝ → F} (h : IsDiagram J γ) {g : Fin n → ℝ → ℝ}
    {r : ℝ} (hg : IsHeights γ g) (hr : IsGap γ g r)
    (hlev : ∀ i j, i < j → ∀ t t', g i t + (r + r) < g j t')
    (hS : ∀ i, ∀ hb : IsBandFamily (J.prod 𝓘(ℝ, ℝ))
        (liftBands (fun _ : Fin 1 => γ i) (fun _ => g i) r),
      FramedSkein.mk (thickenedOrientation o) a z δ _ hb ∈ S) :
    FramedSkein.mk (thickenedOrientation o) a z δ _
      (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S := by
  induction n with
  | zero =>
    have hone : (1 : FramedSkein (thickenedOrientation o) a z δ) =
        FramedSkein.mk _ a z δ Fin.elim0 (IsBandFamily.of_fin_zero _) := rfl
    have h1 := one_mem S
    rw [hone] at h1
    convert h1 using 2
  | succ n ih =>
    have he : Injective (Fin.castSucc : Fin n → Fin (n + 1)) := Fin.castSucc_injective n
    have hl : Injective fun _ : Fin 1 => Fin.last n := injective_of_subsingleton _
    obtain ⟨hg', hr'⟩ := heights_comp hg hr he
    obtain ⟨hg₁, hr₁⟩ := heights_comp hg hr hl
    have hb := isBandFamily_liftBands (h.comp hl) hg₁.contDiff hg₁.periodic hr₁
    have hb' := isBandFamily_liftBands (h.comp he) hg'.contDiff hg'.periodic hr'
    have habove : ∀ p ∈ bandSet (liftBands (γ ∘ fun _ : Fin 1 => Fin.last n)
          (g ∘ fun _ : Fin 1 => Fin.last n) r),
        ∀ q ∈ bandSet (liftBands (γ ∘ Fin.castSucc) (g ∘ Fin.castSucc) r),
        p.1 = q.1 → q.2 < p.2 := by
      rintro _ ⟨-, s, t, ht, rfl⟩ _ ⟨i, s', t', ht', rfl⟩ -
      simp only [liftBands_apply, comp_apply]
      have h1 := hlev _ _ (Fin.castSucc_lt_last i) s' s
      have h2 := abs_le.1 ht
      have h3 := abs_le.1 ht'
      nlinarith [hr.1]
    have hu := hb.append hb' (Set.disjoint_left.2
      fun p hp hq => lt_irrefl _ (habove p hp p hq rfl))
    have hmul : FramedSkein.mk (thickenedOrientation o) a z δ _ hu ∈ S := by
      rw [← mul_mk_of_above hb hb' habove hu]
      exact mul_mem (hS (Fin.last n) hb) (ih (h.comp he) hg' hr'
        (fun i j hij => hlev _ _ (Fin.castSucc_lt_castSucc_iff.2 hij)) fun i => hS i.castSucc)
    rw [FramedSkein.mk_congr _ a z δ (OrientedLinkClass.mk_eq_of_reindex hu
      (isBandFamily_liftBands h hg.contDiff hg.periodic hr)
      (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin 1) (Fin n)).trans finSumFinEquiv))
      fun i => ?_)] at hmul
    · exact hmul
    · induction i using Fin.addCases with
      | left i => funext p; fin_cases i; simp [liftBands_apply]; exact ⟨rfl, rfl⟩
      | right i => funext p; simp [liftBands_apply]; exact ⟨rfl, rfl⟩

/-- **One lift from the lifts of the components.**  A subalgebra which contains one lift of every
component of a diagram contains one lift of the diagram. -/
theorem exists_mk_mem_of_components {n : ℕ} {γ : Fin n → ℝ → F} (h : IsDiagram J γ)
    (hS : ∀ i, ∃ (g : Fin 1 → ℝ → ℝ) (r : ℝ) (hg : IsHeights (fun _ : Fin 1 => γ i) g)
      (hr : IsGap (fun _ : Fin 1 => γ i) g r),
      FramedSkein.mk (thickenedOrientation o) a z δ _ (isBandFamily_liftBands
        (h.comp (e := fun _ : Fin 1 => i) (injective_of_subsingleton _)) hg.contDiff hg.periodic
        hr) ∈ S) :
    ∃ (g : Fin n → ℝ → ℝ) (r : ℝ) (hg : IsHeights γ g) (hr : IsGap γ g r),
      FramedSkein.mk (thickenedOrientation o) a z δ _
        (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S := by
  choose g₁ r₁ hg₁ hr₁ hmem using hS
  have hper : ∀ i, Periodic (g₁ i 0) 1 := fun i => (hg₁ i).periodic 0
  choose M hM using fun i => isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) ((hg₁ i).contDiff 0).continuous.continuousOn
  set N := ∑ i, |M i| with hN
  have hbd : ∀ i t, |g₁ i 0 t| ≤ N := fun i t => by
    have hf : g₁ i 0 t = g₁ i 0 (Int.fract t) := by
      rw [← Int.self_sub_floor]
      simpa using ((hper i).sub_int_mul_eq (x := t) ⌊t⌋).symm
    calc |g₁ i 0 t| ≤ M i := by
          rw [hf]; exact hM i _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      _ ≤ |M i| := le_abs_self _
      _ ≤ N := Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun j _ => abs_nonneg _
  set g : Fin n → ℝ → ℝ := fun i t => g₁ i 0 t + (2 * N + 3) * (i : ℕ) with hgdef
  have hsep : ∀ i j : Fin n, i < j → ∀ t t', g i t + 3 ≤ g j t' := fun i j hij t t' => by
    have h1 := abs_le.1 (hbd i t)
    have h2 := abs_le.1 (hbd j t')
    have h3 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    simp only [hgdef]
    nlinarith
  have hg : IsHeights γ g := by
    refine ⟨fun i => ((hg₁ i).contDiff 0).add contDiff_const,
      fun i t => congrArg (· + _) (hper i t), fun i t j t' heq hne he => ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · linarith [hsep i j hij t t']
    · exact (hg₁ i).ne 0 t 0 t' heq (fun hs => hne ⟨rfl, hs.2⟩) (add_right_cancel he)
    · linarith [hsep j i hij t' t]
  obtain ⟨r', hr'⟩ := hg.exists_isGap h
  set r := min r' 1
  have hr0 : 0 < r := lt_min hr'.1 one_pos
  have hr := hr'.mono hr0 (min_le_left _ _)
  refine ⟨g, r, hg, hr, mk_mem_of_levels S h hg hr (fun i j hij t t' => ?_) fun i hb => ?_⟩
  · linarith [hsep i j hij t t', min_le_right r' 1]
  · have hinj : Injective fun _ : Fin 1 => i := injective_of_subsingleton _
    obtain ⟨hgi, hri⟩ := heights_comp hg hr hinj
    obtain ⟨B, h1, h2, h3, h4⟩ := exists_liftFamily (h.comp hinj) (hg₁ i) hgi (hr₁ i) hri
      fun k t l t' _ _ hlt => by
        obtain rfl := Subsingleton.elim k 0
        obtain rfl := Subsingleton.elim l 0
        exact (add_lt_add_iff_right _).2 hlt
    have heq : OrientedLinkClass.mk _
          (isBandFamily_liftBands (h.comp hinj) (hg₁ i).contDiff (hg₁ i).periodic (hr₁ i)) =
        OrientedLinkClass.mk _ hb :=
      Quotient.sound (Relation.EqvGen.rel _ _ ⟨B, Equiv.refl _, fun _ => 1, h1, h2,
        fun _ => abs_one, h3, fun k s t => by rw [h4]; simp⟩)
    rw [← FramedSkein.mk_congr _ a z δ heq]
    exact hmem i

end SkeinStructure.Spanning
