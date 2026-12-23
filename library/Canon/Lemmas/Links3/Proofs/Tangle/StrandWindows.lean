/-
Strands of a tangle over a rectangle as windows of parameters.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.CurlChange
import Canon.Lemmas.Tangle.EventBigonChange
import Canon.Lemmas.Tangle.StrandReplacement
import Canon.Topology.Knot.Polynomial.Existence.Disc
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Strands over a rectangle and windows of parameters

A Reidemeister move (`Canon.Tangle.DiagramMoves`) replaces the strands of a tangle over a rectangle
by other strands with the same ends.  A local change (`TangleB.IsLocalChange`) changes a
parametrised tangle in some windows of parameters.

## Main results

* `Published3.Links.StrandWindows.exists_windows`: strands in layers over a rectangle are windows,
  after a change of the parametrisations of the two tangles.
* `Published3.Links.StrandWindows.agreeOutside`, `isStrandIn`: windows that fill a rectangle are
  strands.
-/

open Set Filter TangleB
open scoped ContDiff Topology

namespace Published3.Links.StrandWindows

open CurlChange (SameImage)

variable {k l r : ℕ} {a b : ℝ × ℝ}

/-- Over the rectangle with corners `a` and `b`, inside the strip of the plane, lie just the windows
`[lo j, hi j]` of the components `x j` of the tangle: the ends of the windows lie over the boundary
of the rectangle, their other points over the interior, and no other point of the tangle lies over
the rectangle. -/
structure Fills (S : TangleB k l) (a b : ℝ × ℝ) (x : Fin r → Fin k ⊕ Fin l) (lo hi : Fin r → ℝ) :
    Prop where
  /-- The rectangle lies in the open strip of the plane. -/
  subset : rect a b ⊆ Ioo 0 S.width ×ˢ Ioo 0 S.height
  /-- The inner points of the windows lie over the open rectangle. -/
  inner : ∀ j, ∀ σ ∈ Ioo (lo j) (hi j), proj (S.curve (x j) σ) ∈ openRect a b
  /-- The first ends of the windows lie over the boundary. -/
  lo_mem : ∀ j, proj (S.curve (x j) (lo j)) ∈ rect a b \ openRect a b
  /-- The second ends of the windows lie over the boundary. -/
  hi_mem : ∀ j, proj (S.curve (x j) (hi j)) ∈ rect a b \ openRect a b
  /-- The points over the rectangle are those of the windows. -/
  carrier_inter : S.carrier ∩ proj ⁻¹' rect a b = ⋃ j, S.curve (x j) '' Icc (lo j) (hi j)

/-- The windows `[lo j, hi j]` of the components `x j` of a tangle consist of admitted parameters,
and they have no double points and no common points. -/
structure Apart (S : TangleB k l) (x : Fin r → Fin k ⊕ Fin l) (lo hi : Fin r → ℝ) : Prop where
  /-- The windows are nondegenerate. -/
  lt : ∀ j, lo j < hi j
  /-- The windows consist of admitted parameters. -/
  subset : ∀ j, Icc (lo j) (hi j) ⊆ familyDomain (x j)
  /-- A window has no double points. -/
  injOn : ∀ j, InjOn (S.curve (x j)) (Icc (lo j) (hi j))
  /-- Different windows have no common points. -/
  ne : ∀ i j, i ≠ j → ∀ σ ∈ Icc (lo i) (hi i), ∀ τ ∈ Icc (lo j) (hi j),
    S.curve (x i) σ ≠ S.curve (x j) τ

/-- The strands `α j` have no double points in the projection and lie in layers: where two of them
cross, the one with the smaller index is in front. -/
def Layered (α : Fin r → ℝ → ℝ × ℝ × ℝ) : Prop :=
  (∀ j, InjOn (fun t => proj (α j t)) (Icc 0 1)) ∧
    ∀ i j, i < j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, proj (α i s) = proj (α j t) →
      (α i s).2.1 < (α j t).2.1

/-- Strands in layers have no common points. -/
theorem Layered.disjoint {α : Fin r → ℝ → ℝ × ℝ × ℝ} (h : Layered α) {i j : Fin r} (hij : i ≠ j) :
    Disjoint (α i '' Icc 0 1) (α j '' Icc 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact (h.2 i j hlt s hs t ht (congrArg proj e.symm)).ne (congrArg (fun p => p.2.1) e.symm)
  · exact (h.2 j i hlt t ht s hs (congrArg proj e)).ne (congrArg (fun p => p.2.1) e)

/-- The order of depth at a crossing of strands in layers. -/
theorem Layered.depth_lt_iff {α : Fin r → ℝ → ℝ × ℝ × ℝ} (h : Layered α) (i j : Fin r) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hp : proj (α i s) = proj (α j t))
    (hne : α i s ≠ α j t) : (α i s).2.1 < (α j t).2.1 ↔
      ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) ∨ (i = j ∧ 1 * s < 1 * t) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact iff_of_true (h.2 i j hij s hs t ht hp) (Or.inl (by exact_mod_cast hij))
  · exact absurd (congrArg (α i) (h.1 i hs ht hp)) hne
  · refine iff_of_false (h.2 j i hij t ht s hs hp.symm).not_gt ?_
    rintro (h' | h')
    · exact absurd hij (not_lt.2 (by exact_mod_cast h'.le))
    · exact hij.ne h'.1.symm

/-- **Strands in layers are windows**, if the closed components do not start over the
rectangle. -/
theorem exists_windowing {T : TangleB k l}
    (hab : rect a b ⊆ Ioo 0 T.width ×ˢ Ioo 0 T.height) {α : Fin r → ℝ → ℝ × ℝ × ℝ}
    (hα : ∀ j, IsStrandIn a b (α j)) (hl : Layered α)
    (hT : T.carrier ∩ proj ⁻¹' rect a b = ⋃ j, α j '' Icc 0 1)
    (hb : ∀ i, proj (T.circle i 0) ∉ rect a b) :
    ∃ (x : Fin r → Fin k ⊕ Fin l) (lo hi : Fin r → ℝ), IsWindowing T (rect a b) x lo hi ∧
      (∀ j, T.comp (x j) '' Icc (lo j) (hi j) = α j '' Icc 0 1) ∧
      ∀ j, (T.comp (x j) (lo j) = α j 0 ∧ T.comp (x j) (hi j) = α j 1) ∨
        (T.comp (x j) (lo j) = α j 1 ∧ T.comp (x j) (hi j) = α j 0) := by
  obtain ⟨x, lo, hi, e, hW, hends, -⟩ := exists_isWindowing hab (fun j => (hα j).1)
    (fun j => (hα j).2.1) hT (fun i j hij => hl.disjoint hij) hb (fun j => ((j : ℕ) : ℝ))
    (fun _ => 1) (fun _ => Or.inl rfl) fun i j s hs t ht => hl.depth_lt_iff i j hs ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcar (j : Fin r) {t : ℝ} (ht : t ∈ Icc (lo j) (hi j)) :
      T.comp (x j) t ∈ ⋃ j, α j '' Icc 0 1 := by
    rw [← hT]
    exact ⟨T.mem_carrier_iff_comp.2 ⟨x j, t, Ioo_subset_Icc_self (hW.Icc_subset j ht), rfl⟩,
      hW.proj_mem j ht⟩
  have hsub (j : Fin r) : T.comp (x j) '' Icc (lo j) (hi j) ⊆ α j '' Icc 0 1 := by
    have hlo : lo j ∈ Icc (lo j) (hi j) := left_mem_Icc.2 (hW.lt j).le
    obtain ⟨i, hi'⟩ := exists_subset_of_isPreconnected
      (isPreconnected_Icc.image _ (T.comp_contDiff (x j)).continuous.continuousOn)
      ⟨_, _, hlo, rfl⟩ (C := fun i => α i '' Icc (0 : ℝ) 1)
      (fun i => (isCompact_Icc.image_of_continuousOn (hα i).1).isClosed)
      (fun i i' h => hl.disjoint h) (by rintro _ ⟨t, ht, rfl⟩; exact hcar j ht)
    have hj : T.comp (x j) (lo j) ∈ α j '' Icc 0 1 := by
      rcases hends j with h | h
      exacts [⟨0, h0, h.1.symm⟩, ⟨1, h1, h.1.symm⟩]
    obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hl.disjoint hij) (hi' ⟨_, hlo, rfl⟩) hj
    exact hi'
  refine ⟨x, lo, hi, hW, fun j => (hsub j).antisymm ?_,
    fun j => (hends j).imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩⟩
  intro p hp
  have hp' : p ∈ T.carrier ∩ proj ⁻¹' rect a b := hT ▸ mem_iUnion.2 ⟨j, hp⟩
  obtain ⟨κ, t, ht, rfl⟩ := T.mem_carrier_iff_comp.1 hp'.1
  obtain ⟨i, rfl, ht'⟩ := (hW.mem_iff κ t ht).1 hp'.2
  obtain rfl : i = j := by
    by_contra hij
    exact Set.disjoint_left.1 (hl.disjoint hij) (hsub i ⟨t, ht', rfl⟩) hp
  exact ⟨t, ht', rfl⟩

/-- The windows of a tangle over a set of the plane are apart. -/
theorem apart_of_windowing {T : TangleB k l} {V : Set (ℝ × ℝ)} {x : Fin r → Fin k ⊕ Fin l}
    {lo hi : Fin r → ℝ} (hW : IsWindowing T V x lo hi) : Apart T x lo hi := by
  have hpar {j : Fin r} {σ : ℝ} (hσ : σ ∈ Icc (lo j) (hi j)) : σ ∈ Icc (0 : ℝ) 1 :=
    Ioo_subset_Icc_self (hW.Icc_subset j hσ)
  refine ⟨hW.lt, fun j σ hσ => ?_, fun j σ hσ τ hτ h =>
    (T.comp_injective (hW.Icc_subset j hσ) (hpar hτ) h).2, fun i j hij σ hσ τ hτ h => ?_⟩
  · rcases x j with i | i
    exacts [hpar hσ, mem_univ σ]
  · obtain ⟨hx, rfl⟩ := T.comp_injective (hW.Icc_subset i hσ) (hpar hτ) h
    exact Set.disjoint_left.1 (hW.disjoint i j hij hx) hσ hτ

/-- The windows of a tangle that are strands across a rectangle fill it. -/
theorem fills_of_windowing {T : TangleB k l}
    (hab : rect a b ⊆ Ioo 0 T.width ×ˢ Ioo 0 T.height) {α : Fin r → ℝ → ℝ × ℝ × ℝ}
    (hα : ∀ j, IsStrandIn a b (α j)) {x : Fin r → Fin k ⊕ Fin l} {lo hi : Fin r → ℝ}
    (hW : IsWindowing T (rect a b) x lo hi)
    (himg : ∀ j, T.comp (x j) '' Icc (lo j) (hi j) = α j '' Icc 0 1)
    (hends : ∀ j, (T.comp (x j) (lo j) = α j 0 ∧ T.comp (x j) (hi j) = α j 1) ∨
      (T.comp (x j) (lo j) = α j 1 ∧ T.comp (x j) (hi j) = α j 0)) :
    Fills T a b x lo hi := by
  refine ⟨hab, fun j σ hσ => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · have hσ' := Ioo_subset_Icc_self hσ
    have hlt : lo j < hi j := hW.lt j
    obtain ⟨t, ht, e⟩ := (himg j).subset ⟨σ, hσ', rfl⟩
    have hne (τ : ℝ) (hτ : τ = lo j ∨ τ = hi j) : T.comp (x j) τ ≠ T.comp (x j) σ := by
      intro h
      have hτ' : τ ∈ Icc (lo j) (hi j) := by
        rcases hτ with rfl | rfl
        exacts [left_mem_Icc.2 hlt.le, right_mem_Icc.2 hlt.le]
      have := (T.comp_injective (hW.Icc_subset j hτ')
        (Ioo_subset_Icc_self (hW.Icc_subset j hσ')) h).2
      rcases hτ with rfl | rfl
      exacts [hσ.1.ne this, hσ.2.ne' this]
    have h0 : t ≠ 0 := by
      rintro rfl
      rcases hends j with h | h
      exacts [hne _ (Or.inl rfl) (h.1.trans e), hne _ (Or.inr rfl) (h.2.trans e)]
    have h1 : t ≠ 1 := by
      rintro rfl
      rcases hends j with h | h
      exacts [hne _ (Or.inr rfl) (h.2.trans e), hne _ (Or.inl rfl) (h.1.trans e)]
    change proj (T.comp (x j) σ) ∈ openRect a b
    exact e ▸ (hα j).2.2.1 t ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩
  · change proj (T.comp (x j) (lo j)) ∈ rect a b \ openRect a b
    rcases hends j with h | h
    exacts [h.1 ▸ (hα j).2.2.2.1, h.1 ▸ (hα j).2.2.2.2]
  · change proj (T.comp (x j) (hi j)) ∈ rect a b \ openRect a b
    rcases hends j with h | h
    exacts [h.2 ▸ (hα j).2.2.2.2, h.2 ▸ (hα j).2.2.2.1]
  · ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨hp, hpr⟩
      obtain ⟨κ, t, ht, rfl⟩ := T.mem_carrier_iff_comp.1 hp
      obtain ⟨j, rfl, h⟩ := (hW.mem_iff κ t ht).1 hpr
      exact ⟨j, t, h, rfl⟩
    · rintro ⟨j, σ, hσ, rfl⟩
      exact ⟨T.mem_carrier_iff_comp.2
        ⟨x j, σ, Ioo_subset_Icc_self (hW.Icc_subset j hσ), rfl⟩, hW.proj_mem j hσ⟩

/-- **Two tangles with the same windows over a rectangle**, which are the same parametrised curves
outside the windows and at their ends, differ by a local change in the windows, if the first has no
crossing over the boundary of the rectangle. -/
theorem isLocalChange_of_windowing {S S' : TangleB k l} {x : Fin r → Fin k ⊕ Fin l}
    {lo hi : Fin r → ℝ} (hw : S'.width = S.width) (hh : S'.height = S.height)
    (hG : S.HasGenericProjection) (hG' : S'.HasGenericProjection)
    (hW : IsWindowing S (rect a b) x lo hi) (hW' : IsWindowing S' (rect a b) x lo hi)
    (hS : Fills S a b x lo hi) (hS' : Fills S' a b x lo hi)
    (hcr : S.crossings ∩ rect a b ⊆ openRect a b)
    (hoff : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, (∀ j, y = x j → t ∉ Ioo (lo j) (hi j)) →
      S'.comp y t = S.comp y t) : IsLocalChange S S' x lo hi := by
  have hcar (R : TangleB k l) (hR : IsWindowing R (rect a b) x lo hi) (y : Fin k ⊕ Fin l)
      (τ : ℝ) (hτ : τ ∈ familyDomain y) (h : proj (R.curve y τ) ∈ rect a b) :
      ∃ j, x j = y ∧ ∃ σ ∈ Icc (lo j) (hi j), SameParam y σ τ := by
    obtain ⟨t, ht, hst⟩ := CurlChange.exists_sameParam y hτ
    rw [← R.curve_eq_of_sameParam hst] at h
    obtain ⟨j, rfl, h'⟩ := (hR.mem_iff y t ht).1 h
    exact ⟨j, rfl, t, h', hst⟩
  have hpar {j : Fin r} {σ : ℝ} (hσ : σ ∈ Icc (lo j) (hi j)) : σ ∈ Icc (0 : ℝ) 1 :=
    Ioo_subset_Icc_self (hW.Icc_subset j hσ)
  refine isLocalChange_of_windows (D := rect a b) (U := openRect a b)
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hw hh hG hG' hW.lt (fun j => ?_)
    (fun i j hij hx σ hσ τ hτ h => ?_) (hcar S hW) (hcar S' hW') hS.inner hS'.inner hS.lo_mem
    hS.hi_mem ?_ ?_
  · have h0 : 0 < lo j := hW.pos j
    have h1 : hi j < 1 := hW.lt_one j
    rcases x j with i | i
    · exact ⟨h0, h1⟩
    · show hi j - lo j < 1
      linarith
  · have e : S.comp (x i) σ = S.comp (x i) τ := S.curve_eq_of_sameParam h
    rw [(S.comp_injective (hW.Icc_subset i hσ) (hpar hτ) e).2] at hσ
    exact Set.disjoint_left.1 (hW.disjoint i j hij hx) hσ hτ
  · intro y τ hτ h
    obtain ⟨t, ht, hst⟩ := CurlChange.exists_sameParam y hτ
    rw [← S.curve_eq_of_sameParam hst, ← S'.curve_eq_of_sameParam hst]
    rw [← S.curve_eq_of_sameParam hst] at h
    exact hoff y t ht fun j hy ht' => h (by subst hy; exact hS.inner j t ht')
  · intro i j σ τ hσ hτ hne hpr
    have hmem (i : Fin r) (σ : ℝ) (hσ : σ = lo i ∨ σ = hi i) :
        S.curve (x i) σ ∈ S.carrier ∧ proj (S.curve (x i) σ) ∈ rect a b \ openRect a b := by
      have hσ' : σ ∈ Icc (lo i) (hi i) := by
        rcases hσ with rfl | rfl
        exacts [left_mem_Icc.2 (hW.lt i).le, right_mem_Icc.2 (hW.lt i).le]
      refine ⟨(hS.carrier_inter.superset (mem_iUnion.2 ⟨i, σ, hσ', rfl⟩)).1, ?_⟩
      rcases hσ with rfl | rfl
      exacts [hS.lo_mem i, hS.hi_mem i]
    obtain ⟨h1, h2, h3⟩ := hmem i σ hσ
    exact h3 (hcr ⟨⟨_, h1, _, (hmem j τ hτ).1, hne, rfl, hpr.symm⟩, h2⟩)

/-- The closed components of a tangle can be parametrised so that they do not start over a
rectangle over which the tangle consists of strands in layers. -/
theorem exists_circle_notMem {T : TangleB k l} (hG : T.HasGenericProjection)
    {α : Fin r → ℝ → ℝ × ℝ × ℝ} (hα : ∀ j, IsStrandIn a b (α j)) (hl : Layered α)
    (hT : T.carrier ∩ proj ⁻¹' rect a b = ⋃ j, α j '' Icc 0 1) :
    ∃ T₀ : TangleB k l, SameImage T₀ T ∧ T₀.HasGenericProjection ∧
      ∀ i, proj (T₀.circle i 0) ∉ rect a b := by
  have hτ (i : Fin l) : ∃ τ, ∀ j, T.circle i τ ∉ α j '' Icc 0 1 :=
    exists_notMem_iUnion_image (T.circle_contDiff i).continuous (T.circle_periodic i)
      (fun t ht t' ht' h => (T.circle_injective i i t ht t' ht' h).2) (fun j => (hα j).1)
      (fun j => (hα j).2.1) fun i j hij => hl.disjoint hij
  choose τ hτ using hτ
  obtain ⟨T₀, -, hw, hh, hc, hcar, hG₀⟩ := exists_shift_generic T hG τ
  refine ⟨T₀, ⟨hw, hh, hcar⟩, hG₀, fun i h => ?_⟩
  have hmem : T.circle i (τ i) ∈ T.carrier ∩ proj ⁻¹' rect a b :=
    ⟨Or.inr (mem_iUnion.2 ⟨i, mem_range_self _⟩), by rw [← hc i]; exact h⟩
  rw [hT] at hmem
  obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
  exact hτ i j hj

/-- The tangles `S` and `S'` have the same windows over a rectangle.  The windows of `S` are the
strands `α j`, those of `S'` the strands `α' j`, with the same ends, and the two tangles are the
same elsewhere. -/
structure Replaces (S S' : TangleB k l) (a b : ℝ × ℝ) (α α' : Fin r → ℝ → ℝ × ℝ × ℝ)
    (x : Fin r → Fin k ⊕ Fin l) (lo hi : Fin r → ℝ) : Prop where
  /-- The windows of the first tangle are apart. -/
  apart : Apart S x lo hi
  /-- The windows of the second tangle are apart. -/
  apart' : Apart S' x lo hi
  /-- The windows of the first tangle fill the rectangle. -/
  fills : Fills S a b x lo hi
  /-- The windows of the second tangle fill the rectangle. -/
  fills' : Fills S' a b x lo hi
  /-- The windows of the first tangle are the strands `α j`. -/
  image_eq : ∀ j, S.curve (x j) '' Icc (lo j) (hi j) = α j '' Icc 0 1
  /-- The windows of the second tangle are the strands `α' j`. -/
  image_eq' : ∀ j, S'.curve (x j) '' Icc (lo j) (hi j) = α' j '' Icc 0 1
  /-- The strands run through the windows forwards or backwards. -/
  ends : ∀ j, (S.curve (x j) (lo j) = α j 0 ∧ S.curve (x j) (hi j) = α j 1) ∨
    (S.curve (x j) (lo j) = α j 1 ∧ S.curve (x j) (hi j) = α j 0)
  /-- The windows of the two tangles have the same first ends. -/
  lo_eq : ∀ j, S'.curve (x j) (lo j) = S.curve (x j) (lo j)
  /-- The windows of the two tangles have the same second ends. -/
  hi_eq : ∀ j, S'.curve (x j) (hi j) = S.curve (x j) (hi j)
  /-- The tangles differ by a local change, if no crossing lies over the boundary. -/
  isLocalChange : S.crossings ∩ rect a b ⊆ openRect a b → IsLocalChange S S' x lo hi

/-- **Replacing strands in layers** by others with the same ends is a change in windows that fill
the rectangle, after a change of the parametrisations of the two tangles. -/
theorem exists_windows {T T' : TangleB k l} (hA : AgreeOutside a b T T')
    {α α' : Fin r → ℝ → ℝ × ℝ × ℝ} (hα : ∀ j, IsStrandIn a b (α j))
    (hα' : ∀ j, IsStrandIn a b (α' j)) (h0 : ∀ j, α j 0 = α' j 0) (h1 : ∀ j, α j 1 = α' j 1)
    (hl : Layered α) (hl' : Layered α')
    (hT : T.carrier ∩ proj ⁻¹' rect a b = ⋃ j, α j '' Icc 0 1)
    (hT' : T'.carrier ∩ proj ⁻¹' rect a b = ⋃ j, α' j '' Icc 0 1) :
    ∃ (S S' : TangleB k l) (x : Fin r → Fin k ⊕ Fin l) (lo hi : Fin r → ℝ), SameImage S T ∧
      SameImage S' T' ∧ Replaces S S' a b α α' x lo hi := by
  obtain ⟨hw, hh, hG, hG', hrect, -, hout⟩ := hA
  obtain ⟨S, ⟨hSw, hSh, hSc⟩, hSG, hSb⟩ := exists_circle_notMem hG hα hl hT
  obtain ⟨R, ⟨hRw, hRh, hRc⟩, hRG, hRb⟩ := exists_circle_notMem hG' hα' hl' hT'
  have hrectS : rect a b ⊆ Ioo 0 S.width ×ˢ Ioo 0 S.height := by rwa [hSw, hSh]
  have hrectR : rect a b ⊆ Ioo 0 R.width ×ˢ Ioo 0 R.height := by rwa [hRw, hRh, ← hw, ← hh]
  obtain ⟨x, lo, hi, hW, himg, hends⟩ := exists_windowing hrectS hα hl (hSc ▸ hT) hSb
  obtain ⟨y, lo', hi', hW', himg', hends'⟩ := exists_windowing hrectR hα' hl' (hRc ▸ hT') hRb
  -- the two tangles have the same image off the closed rectangle
  have hout' : S.carrier \ proj ⁻¹' rect a b = R.carrier \ proj ⁻¹' rect a b := by
    have hsub : proj ⁻¹' openRect a b ⊆ proj ⁻¹' rect a b :=
      preimage_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have h (A : Set (ℝ × ℝ × ℝ)) : A \ proj ⁻¹' rect a b =
        (A \ proj ⁻¹' openRect a b) \ proj ⁻¹' rect a b := by
      rw [sdiff_sdiff_left, sup_eq_right.2 hsub]
    rw [hSc, hRc, h, hout, ← h]
  have key (j : Fin r) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
      (htl : ∀ i, x j = x i → t ∉ Icc (lo i) (hi i)) :
      S.comp (x j) t ∈ R.carrier ∧ S.comp (x j) t ∉ R.comp (y j) '' Icc (lo' j) (hi' j) := by
    have h2 : S.comp (x j) t ∈ R.carrier \ proj ⁻¹' rect a b := by
      rw [← hout']
      exact ⟨S.mem_carrier_iff_comp.2 ⟨x j, t, Ioo_subset_Icc_self ht, rfl⟩,
        hW.proj_notMem (Ioo_subset_Icc_self ht) htl⟩
    refine ⟨h2.1, ?_⟩
    rintro ⟨s, hs, hs'⟩
    exact h2.2 (hs' ▸ hW'.proj_mem j hs)
  -- changes of parameter between the windows
  have hφ (j : Fin r) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (((∀ t, 0 < deriv φ t) ∧ φ (lo j) = lo' j ∧ φ (hi j) = hi' j) ∨
        ((∀ t, deriv φ t < 0) ∧ φ (lo j) = hi' j ∧ φ (hi j) = lo' j)) ∧
      (∀ᶠ t in 𝓝[≤] lo j, R.comp (y j) (φ t) = S.comp (x j) t) ∧
      ∀ᶠ t in 𝓝[≥] hi j, R.comp (y j) (φ t) = S.comp (x j) t := by
    have hl : ∀ᶠ t in 𝓝[<] lo j, S.comp (x j) t ∈ R.carrier ∧
        S.comp (x j) t ∉ R.comp (y j) '' Icc (lo' j) (hi' j) := by
      filter_upwards [hW.eventually_left j] with t ht using key j t ht.1 ht.2
    have hr : ∀ᶠ t in 𝓝[>] hi j, S.comp (x j) t ∈ R.carrier ∧
        S.comp (x j) t ∉ R.comp (y j) '' Icc (lo' j) (hi' j) := by
      filter_upwards [hW.eventually_right j] with t ht using key j t ht.1 ht.2
    have hpos := exists_gluing_pos (hW.pos j) (hW.lt j) (hW.lt_one j) (hW'.pos j) (hW'.lt j)
      (hW'.lt_one j) hl hr
    have hneg := exists_gluing_neg (hW.pos j) (hW.lt j) (hW.lt_one j) (hW'.pos j) (hW'.lt j)
      (hW'.lt_one j) hl hr
    rcases hends j with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases hends' j with ⟨b0, b1⟩ | ⟨b0, b1⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5⟩ := hpos (by rw [a0, b0, h0]) (by rw [a1, b1, h1])
      exact ⟨φ, c1, Or.inl ⟨c2, c3, c4⟩, c5⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5⟩ := hneg (by rw [a0, b1, h0]) (by rw [a1, b0, h1])
      exact ⟨φ, c1, Or.inr ⟨c2, c3, c4⟩, c5⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5⟩ := hneg (by rw [a0, b1, h1]) (by rw [a1, b0, h0])
      exact ⟨φ, c1, Or.inr ⟨c2, c3, c4⟩, c5⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5⟩ := hpos (by rw [a0, b0, h1]) (by rw [a1, b1, h0])
      exact ⟨φ, c1, Or.inl ⟨c2, c3, c4⟩, c5⟩
  choose φ hφ hφ' hφl hφr using hφ
  have hSRw : S.width = R.width := by rw [hSw, hRw, hw]
  have hSRh : S.height = R.height := by rw [hSh, hRh, hh]
  obtain ⟨S', hSw', hSh', hSc', hon, hoff⟩ := exists_windowSurgery hSRw hSRh hW hW' hout' hφ hφ'
    hφl hφr
  have hSG' : S'.HasGenericProjection :=
    hasGenericProjection_of_carrier_eq (hSRw ▸ hSw'.symm) (hSRh ▸ hSh'.symm) hSc'.symm hRG
  have hon' (j : Fin r) (t : ℝ) (ht : t ∈ Icc (lo j) (hi j)) :
      S'.comp (x j) t = R.comp (y j) (φ j t) := (hon j t ht).self_of_nhds
  have hlo (j : Fin r) : S'.comp (x j) (lo j) = S.comp (x j) (lo j) :=
    (hon' j _ (left_mem_Icc.2 (hW.lt j).le)).trans ((hφl j).self_of_nhdsWithin self_mem_Iic)
  have hhi (j : Fin r) : S'.comp (x j) (hi j) = S.comp (x j) (hi j) :=
    (hon' j _ (right_mem_Icc.2 (hW.lt j).le)).trans ((hφr j).self_of_nhdsWithin self_mem_Ici)
  have hbij (j : Fin r) := injective_and_surjOn_of_deriv (hφ j) (hW.lt j).le (hφ' j)
  -- the windows of the new tangle
  have hWS' : IsWindowing S' (rect a b) x lo hi := by
    refine ⟨hW.pos, hW.lt, hW.lt_one, fun z t ht => ⟨fun h => ?_, ?_⟩, hW.disjoint⟩
    · by_contra hn
      have hn' (j : Fin r) (hz : z = x j) : t ∉ Icc (lo j) (hi j) := fun ht' => hn ⟨j, hz, ht'⟩
      rw [hoff z t ht hn'] at h
      exact hW.proj_notMem ht hn' h
    · rintro ⟨j, rfl, ht'⟩
      rw [hon' j t ht']
      exact hW'.proj_mem j ((hbij j).2.1 ht')
  have himgS' (j : Fin r) : S'.comp (x j) '' Icc (lo j) (hi j) = α' j '' Icc 0 1 := by
    rw [← himg' j]
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨φ j t, (hbij j).2.1 ht, (hon' j t ht).symm⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨t, ht, rfl⟩ := (hbij j).2.2 hs
      exact ⟨t, ht, hon' j t ht⟩
  have hFS : Fills S a b x lo hi := fills_of_windowing hrectS hα hW himg hends
  have hFS' : Fills S' a b x lo hi :=
    fills_of_windowing (by rwa [hSw', hSh']) hα' hWS' himgS' fun j => by
      rw [hlo, hhi, ← h0, ← h1]
      exact hends j
  refine ⟨S, S', x, lo, hi, ⟨hSw, hSh, hSc⟩, ⟨hSw'.trans (hSRw.trans hRw),
    hSh'.trans (hSRh.trans hRh), hSc'.trans hRc⟩, apart_of_windowing hW, apart_of_windowing hWS',
    hFS, hFS', himg, himgS', hends, hlo, hhi, fun hcr =>
      isLocalChange_of_windowing hSw' hSh' hSG hSG' hW hWS' hFS hFS' hcr fun z t ht hz => ?_⟩
  by_cases h : ∃ j, z = x j ∧ t ∈ Icc (lo j) (hi j)
  · obtain ⟨j, rfl, ht'⟩ := h
    rcases eq_or_lt_of_le ht'.1 with rfl | h1
    · exact hlo j
    · rcases eq_or_lt_of_le ht'.2 with rfl | h2
      · exact hhi j
      · exact absurd ⟨h1, h2⟩ (hz j rfl)
  · exact hoff z t ht fun j hz' ht' => h ⟨j, hz', ht'⟩

/-! ### Windows as strands -/

variable {S S' : TangleB k l} {x : Fin r → Fin k ⊕ Fin l} {lo hi : Fin r → ℝ}

/-- Outside an open rectangle that the windows of two tangles fill, a local change does nothing. -/
theorem carrier_diff_subset (h : IsLocalChange S S' x lo hi) (hS : Fills S a b x lo hi) :
    S.carrier \ proj ⁻¹' openRect a b ⊆ S'.carrier \ proj ⁻¹' openRect a b := by
  rintro p ⟨hp, hpr⟩
  obtain ⟨y, τ, hτ, rfl⟩ := CurlChange.exists_curve_eq hp
  have e : S'.curve y τ = S.curve y τ := by
    refine h.curve_eq y τ hτ fun j hy => ?_
    subst hy
    rintro ⟨σ, hσ, hst⟩
    exact hpr ((S.curve_eq_of_sameParam hst) ▸ hS.inner j σ hσ)
  exact ⟨e ▸ CurlChange.curve_mem_carrier S' hτ, hpr⟩

/-- **A local change in windows that fill a rectangle** changes the tangle over the rectangle
only. -/
theorem agreeOutside (j : Fin r) (h : IsLocalChange S S' x lo hi) (hS : Fills S a b x lo hi)
    (hS' : Fills S' a b x lo hi) : AgreeOutside a b S S' :=
  ⟨h.width_eq.symm, h.height_eq.symm, h.generic, h.generic', hS.subset,
    ⟨_, hS.inner j ((lo j + hi j) / 2) ⟨by linarith [h.lt j], by linarith [h.lt j]⟩⟩,
    (carrier_diff_subset h hS).antisymm (carrier_diff_subset h.symm hS')⟩

/-- The window `j` of a tangle, with parameters in the unit interval. -/
def strand (S : TangleB k l) (x : Fin r → Fin k ⊕ Fin l) (lo hi : Fin r → ℝ) (j : Fin r) (t : ℝ) :
    ℝ × ℝ × ℝ :=
  S.curve (x j) (lo j + t * (hi j - lo j))

/-- The points of the strand of a window. -/
theorem image_strand (hlt : ∀ j, lo j < hi j) (j : Fin r) :
    strand S x lo hi j '' Icc 0 1 = S.curve (x j) '' Icc (lo j) (hi j) :=
  CurlChange.image_strand (hlt j)

/-- The windows of a tangle that fill a rectangle are strands across it. -/
theorem isStrandIn (h : IsLocalChange S S' x lo hi) (hS : Fills S a b x lo hi) (j : Fin r) :
    IsStrandIn a b (strand S x lo hi j) := by
  have hpos : 0 < hi j - lo j := sub_pos.2 (h.lt j)
  have hmaps (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : lo j + t * (hi j - lo j) ∈ Icc (lo j) (hi j) :=
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine ⟨?_, fun s hs t ht e => ?_, fun t ht => ?_, ?_, ?_⟩
  · have hc : Continuous (S.curve (x j)) := (S.comp_contDiff (x j)).continuous
    exact (hc.comp (by fun_prop)).continuousOn
  · have := CurlChange.injOn_window S (h.mem j) (hmaps s hs) (hmaps t ht) e
    exact mul_right_cancel₀ hpos.ne' (add_left_cancel this)
  · exact hS.inner j _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · simpa [strand] using hS.lo_mem j
  · simpa [strand] using hS.hi_mem j

/-- The ends of the windows are the same points of both tangles. -/
theorem curve_end_eq (h : IsLocalChange S S' x lo hi) (j : Fin r) {τ : ℝ}
    (hτ : τ = lo j ∨ τ = hi j) : S'.curve (x j) τ = S.curve (x j) τ := by
  have hτ' : τ ∈ Icc (lo j) (hi j) := by
    rcases hτ with rfl | rfl
    exacts [left_mem_Icc.2 (h.lt j).le, right_mem_Icc.2 (h.lt j).le]
  refine h.curve_eq (x j) τ (CurlChange.Icc_subset_familyDomain (h.mem j) hτ') fun i hi' => ?_
  by_cases hij : i = j
  · subst hij
    exact CurlChange.not_inWindow_end (h.mem i) hτ
  · rintro ⟨σ, hσ, hst⟩
    exact h.disjoint i j hij hi' σ (Ioo_subset_Icc_self hσ) τ hτ' (hi' ▸ hst)

/-- The windows of a local change are apart. -/
theorem apart_of_isLocalChange (h : IsLocalChange S S' x lo hi) : Apart S x lo hi := by
  have hdom (j : Fin r) := CurlChange.Icc_subset_familyDomain (h.mem j)
  refine ⟨h.lt, hdom, fun j => CurlChange.injOn_window S (h.mem j), fun i j hij σ hσ τ hτ e => ?_⟩
  obtain ⟨hx, hst⟩ := EventBigon.sameParam_of_curve_eq S (hdom i hσ) (hdom j hτ) e
  exact h.disjoint i j hij hx σ hσ τ hτ hst

/-! ### The projections of the windows as arcs in a disc -/

/-- The interior of a rectangle. -/
theorem interior_rect : interior (rect a b) = openRect a b := by
  rw [rect, interior_prod_eq, interior_Icc, interior_Icc, openRect]

/-- The boundary of a rectangle. -/
theorem frontier_rect : frontier (rect a b) = rect a b \ openRect a b := by
  have h : IsClosed (rect a b) := isClosed_Icc.prod isClosed_Icc
  rw [h.frontier_eq, interior_rect]

/-- A rectangle with an interior point is a closed disc. -/
theorem isClosedDisc_rect (h : (openRect a b).Nonempty) :
    CurveDiagram.IsClosedDisc (ℝ × ℝ) (rect a b) := by
  let E : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have hc : Convex ℝ (E ⁻¹' rect a b) :=
    (convex_rect a b).linear_preimage E.toLinearEquiv.toLinearMap
  have hK : IsCompact (E ⁻¹' rect a b) :=
    E.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)
  have hi : (interior (E ⁻¹' rect a b)).Nonempty := by
    obtain ⟨p, hp⟩ := h
    refine ⟨E.symm p, ?_⟩
    rw [← interior_rect] at hp
    have h : E.toHomeomorph ⁻¹' interior (rect a b) = interior (E.toHomeomorph ⁻¹' rect a b) :=
      E.toHomeomorph.preimage_interior (rect a b)
    refine h.subset ?_
    change E (E.symm p) ∈ interior (rect a b)
    rwa [E.apply_symm_apply]
  obtain ⟨g, -, hg, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hK.isBounded
  rw [hK.isClosed.closure_eq] at hg
  refine ⟨fun z => E (g.symm z), E.toHomeomorph.isEmbedding.comp
    (g.symm.isEmbedding.comp Topology.IsEmbedding.subtypeVal), ?_⟩
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hg.superset z.2
    change E (g.symm z) ∈ rect a b
    rwa [← hwz, g.symm_apply_apply]
  · intro hp
    have hp' : E (E.symm p) ∈ rect a b := by rwa [E.apply_symm_apply]
    refine ⟨⟨g (E.symm p), hg.subset ⟨_, hp', rfl⟩⟩, ?_⟩
    change E (g.symm (g (E.symm p))) = p
    rw [g.symm_apply_apply, E.apply_symm_apply]

/-- The projection of the window `j` of a tangle, as an arc across the rectangle. -/
def arc (hlt : ∀ j, lo j < hi j) (hS : Fills S a b x lo hi) (j : Fin r) : A3.Arc (rect a b) where
  f t := proj (S.curve (x j) t)
  a := lo j
  b := hi j
  lt := hlt j
  smooth := by
    have h : ContDiff ℝ ∞ (S.curve (x j)) := S.comp_contDiff (x j)
    exact (h.fst.prodMk h.snd.snd).of_le (by simp)
  start := frontier_rect ▸ hS.lo_mem j
  stop := frontier_rect ▸ hS.hi_mem j
  inside t ht := interior_rect ▸ hS.inner j t ht

/-- The velocity of the projection of a component. -/
theorem deriv_arc (hlt : ∀ j, lo j < hi j) (hS : Fills S a b x lo hi) (j : Fin r) (t : ℝ) :
    deriv (arc hlt hS j).f t = proj (deriv (S.curve (x j)) t) :=
  deriv_proj_comp ((S.comp_contDiff (x j)).differentiable (by simp) t)

/-- The crossings of two windows are transversal. -/
theorem transverse_arc (hG : S.HasGenericProjection) (hA : Apart S x lo hi)
    (hS : Fills S a b x lo hi) {i j : Fin r} (hij : i ≠ j) :
    A3.Transverse (arc hA.lt hS i) (arc hA.lt hS j) := by
  have hjet (y : Fin k ⊕ Fin l) (t : ℝ) (ht : t ∈ familyDomain y) :
      (S.curve y t, deriv (S.curve y) t) ∈ S.jets := by
    rcases y with y | y
    exacts [Or.inl ⟨y, t, ht, rfl⟩, Or.inr ⟨y, t, rfl⟩]
  rintro ⟨s, t⟩ ⟨hs, ht, he⟩
  rw [deriv_arc, deriv_arc]
  exact hG.2.1 _ (hjet _ s (hA.subset i hs)) _ (hjet _ t (hA.subset j ht)) (hA.ne i j hij s hs t ht)
    he

/-- The ends of different windows lie over different points. -/
theorem endsApart_arc (h : IsLocalChange S S' x lo hi) (hS : Fills S a b x lo hi) {i j : Fin r}
    (hij : i ≠ j) : A3.EndsApart (arc h.lt hS i) (arc h.lt hS j) := by
  have key {σ τ : ℝ} (hσ : σ = lo i ∨ σ = hi i) (hτ : τ = lo j ∨ τ = hi j) :
      proj (S.curve (x i) σ) ≠ proj (S.curve (x j) τ) := by
    have hI {j : Fin r} {τ : ℝ} (hτ : τ = lo j ∨ τ = hi j) : τ ∈ Icc (lo j) (hi j) := by
      rcases hτ with rfl | rfl
      exacts [left_mem_Icc.2 (h.lt j).le, right_mem_Icc.2 (h.lt j).le]
    refine h.separated i σ (hI hσ) (x j) τ
      (CurlChange.Icc_subset_familyDomain (h.mem j) (hI hτ)) (fun m hm => ?_)
      ((apart_of_isLocalChange h).ne i j hij σ (hI hσ) τ (hI hτ))
    by_cases hmj : m = j
    · subst hmj
      exact CurlChange.not_inWindow_end (h.mem m) hτ
    · rintro ⟨ρ, hρ, hst⟩
      exact h.disjoint m j hmj hm ρ (Ioo_subset_Icc_self hρ) τ (hI hτ) (hm ▸ hst)
  rw [A3.EndsApart, Set.disjoint_left]
  rintro p (rfl | rfl) (e | e)
  exacts [key (Or.inl rfl) (Or.inl rfl) e, key (Or.inl rfl) (Or.inr rfl) e,
    key (Or.inr rfl) (Or.inl rfl) e, key (Or.inr rfl) (Or.inr rfl) e]

/-- The windows of two tangles that differ by a local change have the same ends. -/
theorem sameEnds_arc (h : IsLocalChange S S' x lo hi) (hS : Fills S a b x lo hi)
    (hS' : Fills S' a b x lo hi) (j : Fin r) :
    (arc h.lt hS j).SameEnds (arc h.lt hS' j) :=
  ⟨congrArg proj (curve_end_eq h j (Or.inl rfl)).symm,
    congrArg proj (curve_end_eq h j (Or.inr rfl)).symm⟩

/-- The sign of a crossing of two windows. -/
theorem sgn_arc (hlt : ∀ j, lo j < hi j) (hS : Fills S a b x lo hi) (i j : Fin r) (s t : ℝ) :
    A3.sgn (arc hlt hS i) (arc hlt hS j) (s, t) = (SignType.sign
      (det2 (proj (deriv (S.curve (x i)) s)) (proj (deriv (S.curve (x j)) t))) : ℤ) := by
  rw [A3.sgn, deriv_arc, deriv_arc]
  rfl

/-- Two windows do not cross at their ends. -/
theorem mem_Ioo_of_proj_eq (h : IsLocalChange S S' x lo hi) (hS : Fills S a b x lo hi)
    {i j : Fin r} (hij : i ≠ j) {s t : ℝ} (hs : s ∈ Icc (lo i) (hi i)) (ht : t ∈ Icc (lo j) (hi j))
    (hp : proj (S.curve (x i) s) = proj (S.curve (x j) t)) :
    s ∈ Ioo (lo i) (hi i) ∧ t ∈ Ioo (lo j) (hi j) :=
  A3P.mem_Ioo_of_cross (A := (arc h.lt hS i).toP) (B := (arc h.lt hS j).toP)
    (endsApart_arc h hS hij) (st := (s, t)) ⟨hs, ht, hp⟩

/-! ### Windows in layers -/

/-- Windows that are strands in layers have no double points in the projection. -/
theorem injOn_of_layered (hA : Apart S x lo hi) {α : Fin r → ℝ → ℝ × ℝ × ℝ}
    (hl : Layered α) (himg : ∀ j, S.curve (x j) '' Icc (lo j) (hi j) = α j '' Icc 0 1) (j : Fin r) :
    InjOn (fun t => proj (S.curve (x j) t)) (Icc (lo j) (hi j)) := by
  intro s hs t ht e
  obtain ⟨s', hs', es⟩ := (himg j).subset ⟨s, hs, rfl⟩
  obtain ⟨t', ht', et⟩ := (himg j).subset ⟨t, ht, rfl⟩
  refine hA.injOn j hs ht ?_
  rw [← es, ← et]
  exact congrArg (α j) (hl.1 j hs' ht' (by
    change proj (α j s') = proj (α j t')
    rw [es, et]
    exact e))

/-- Windows that are strands in layers pass over the windows with larger index. -/
theorem front_of_layered {α : Fin r → ℝ → ℝ × ℝ × ℝ} (hl : Layered α)
    (himg : ∀ j, S.curve (x j) '' Icc (lo j) (hi j) = α j '' Icc 0 1) {i j : Fin r} (hij : i < j)
    {s t : ℝ} (hs : s ∈ Icc (lo i) (hi i)) (ht : t ∈ Icc (lo j) (hi j))
    (hp : proj (S.curve (x i) s) = proj (S.curve (x j) t)) :
    (S.curve (x i) s).2.1 < (S.curve (x j) t).2.1 := by
  obtain ⟨s', hs', es⟩ := (himg i).subset ⟨s, hs, rfl⟩
  obtain ⟨t', ht', et⟩ := (himg j).subset ⟨t, ht, rfl⟩
  rw [← es, ← et] at hp ⊢
  exact hl.2 i j hij s' hs' t' ht' hp

end Published3.Links.StrandWindows
