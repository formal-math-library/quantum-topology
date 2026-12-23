/-
The Poincaré lemma with compact supports over four lines.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.LinePrimitive

/-!
# Primitives with compact support along the fibres

A closed three-form on `M × ℝ⁴` with support in `M × (a, b)⁴` has a primitive with support
bounded along the fibres, as `3 < 4`.  It is given by iterating the primitive along one line.

## Main definitions and results

* `Manifold.fourPrimitive T a b`: the primitive, with its smoothness, derivative and support.
* `Manifold.pullback_fourPrimitive`: naturality.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ} {U : Set M}
  {a b : ℝ}

/-- The form vanishes outside `a < t < b` on the lines over `U`. -/
def IsSupportedOnLines {k : ℕ} (U : Set M) (a b : ℝ)
    (T : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ x ∈ U, ∀ t, t ∉ Ioo a b → T (x, t) = 0

/-- A closed form supported on the lines has closed integral. -/
theorem IsSupportedOnLines.extDeriv_timeIntegral {k : ℕ}
    {T : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hs : IsSupportedOnLines U a b T) (hU : IsOpen U)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T)
    (hd : ∀ p ∈ U ×ˢ (univ : Set ℝ), extDeriv (I.prod 𝓘(ℝ)) T p = 0) {x : M} (hx : x ∈ U) :
    extDeriv I (timeIntegral T a b) x = 0 :=
  extDeriv_timeIntegral_eq_zero hU h hd hx (hs x hx a fun h => lt_irrefl a h.1)
    (hs x hx b fun h => lt_irrefl b h.2)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A closed function supported on the lines vanishes. -/
theorem IsSupportedOnLines.eq_zero_of_zero
    {T : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin 0]→L[ℝ] ℝ}
    (hs : IsSupportedOnLines U a b T)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T)
    (hd : ∀ p ∈ U ×ˢ (univ : Set ℝ), extDeriv (I.prod 𝓘(ℝ)) T p = 0) {x : M} (hx : x ∈ U)
    (t : ℝ) : T (x, t) = 0 := by
  have hγ : ∀ r ∈ (univ : Set ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)) ∞ (fun r : ℝ => (x, r)) r :=
    fun r _ => contMDiffAt_const.prodMk contMDiffAt_id
  have hmaps : MapsTo (fun r : ℝ => (x, r)) univ (U ×ˢ (univ : Set ℝ)) :=
    fun r _ => ⟨hx, mem_univ r⟩
  have hc : Manifold.extDeriv 𝓘(ℝ, ℝ)
      (Manifold.pullback 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)) (fun r : ℝ => (x, r)) T) = 0 := funext fun r => by
    rw [h.extDeriv_pullback isOpen_univ hγ hmaps (mem_univ r)]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, hd (x, r) ⟨hx, mem_univ r⟩]
    rfl
  have h1 := eq_of_extDeriv_eq_zero (h.pullback isOpen_univ hγ hmaps).isSmoothForm hc t a
  ext v
  rw [Subsingleton.elim v ![]]
  have h2 : T (x, t) ![] = T (x, a) ![] := by
    have h3 := h1
    simp only [pullback_apply] at h3
    convert h3 using 2
  rw [h2, hs x hx a fun h => lt_irrefl a h.1]
  rfl

section Four

variable {T : (p : (((M × ℝ) × ℝ) × ℝ) × ℝ) →
  TangentSpace ((((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)) p [⋀^Fin 3]→L[ℝ] ℝ}

/-- The form vanishes outside the cube `(a, b)⁴` over `U`. -/
def IsSupportedOnCubes {k : ℕ} (U : Set M) (a b : ℝ) (T : (p : (((M × ℝ) × ℝ) × ℝ) × ℝ) →
    TangentSpace ((((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)) p [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ x ∈ U, ∀ r s t u, r ∉ Ioo a b ∨ s ∉ Ioo a b ∨ t ∉ Ioo a b ∨ u ∉ Ioo a b →
    T ((((x, r), s), t), u) = 0

/-- The primitive of a three-form along four lines. -/
def fourPrimitive (T : (p : (((M × ℝ) × ℝ) × ℝ) × ℝ) →
      TangentSpace ((((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)) p [⋀^Fin 3]→L[ℝ] ℝ)
    (a b : ℝ) : (p : (((M × ℝ) × ℝ) × ℝ) × ℝ) →
      TangentSpace ((((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  boundedPrimitive T (boundedPrimitive (timeIntegral T a b)
    (linePrimitive (timeIntegral (timeIntegral T a b) a b) a) a b) a b

variable (hU : IsOpen U) (hab : a ≤ b)
  (h : IsSmoothFormOn ((((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
    ((((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) T)
  (hd : ∀ p ∈ (((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ),
    Manifold.extDeriv ((((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)) T p = 0)
  (hs : IsSupportedOnCubes U a b T)

include hU h in
/-- The four-line primitive is smooth. -/
theorem IsSmoothFormOn.fourPrimitive :
    IsSmoothFormOn ((((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
      ((((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ))
      (Manifold.fourPrimitive T a b) := by
  have h3 : IsOpen (((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) :=
    ((hU.prod isOpen_univ).prod isOpen_univ).prod isOpen_univ
  have h2 : IsOpen ((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) := (hU.prod isOpen_univ).prod isOpen_univ
  exact h.boundedPrimitive h3 ((h.timeIntegral h3 a b).boundedPrimitive h2
    (((h.timeIntegral h3 a b).timeIntegral h2 a b).linePrimitive (hU.prod isOpen_univ) a) a b) a b

include hU hab h hd hs in
/-- The four-line primitive is a primitive and vanishes outside `[a - 1/2, b + 1/2]⁴`. -/
theorem fourPrimitive_spec {x : M} (hx : x ∈ U) (r s t u : ℝ) :
    extDeriv ((((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)) (fourPrimitive T a b)
        ((((x, r), s), t), u) = T ((((x, r), s), t), u) ∧
      (r ∉ Icc (a - 1 / 2) (b + 1 / 2) ∨ s ∉ Icc (a - 1 / 2) (b + 1 / 2) ∨ t ∉ Icc (a - 1 / 2) (b + 1 / 2) ∨
        u ∉ Icc (a - 1 / 2) (b + 1 / 2) → fourPrimitive T a b ((((x, r), s), t), u) = 0) := by
  have h1 : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have h2 := h1.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have h3 := h2.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  -- the form on three lines and the closed one-form on two
  set T₃ := timeIntegral T a b with hT₃
  set T₂ := timeIntegral T₃ a b with hT₂
  have hl4 : IsSupportedOnLines (((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ))
      a b T := fun y hy w hw => hs y.1.1.1 hy.1.1.1 y.1.1.2 y.1.2 y.2 w (Or.inr (Or.inr (Or.inr hw)))
  have hs3 := h.timeIntegral h3 a b
  have hd3 := fun y hy => hl4.extDeriv_timeIntegral h3 h hd (x := y) hy
  have hz3 : ∀ y ∈ U, ∀ r s t, r ∉ Ioo a b ∨ s ∉ Ioo a b ∨ t ∉ Ioo a b →
      T₃ (((y, r), s), t) = 0 := fun y hy r s t h' => timeIntegral_eq_zero fun w _ =>
    hs y hy r s t w (by tauto)
  have hl3 : IsSupportedOnLines ((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) a b T₃ :=
    fun y hy w hw => hz3 y.1.1 hy.1.1 y.1.2 y.2 w (Or.inr (Or.inr hw))
  have hs2 := hs3.timeIntegral h2 a b
  have hd2 := fun y hy => hl3.extDeriv_timeIntegral h2 hs3 hd3 (x := y) hy
  have hz2 : ∀ y ∈ U, ∀ r s, r ∉ Ioo a b ∨ s ∉ Ioo a b → T₂ ((y, r), s) = 0 :=
    fun y hy r s h' => timeIntegral_eq_zero fun w _ => hz3 y hy r s w (by tauto)
  have hl2 : IsSupportedOnLines (U ×ˢ (univ : Set ℝ)) a b T₂ :=
    fun y hy w hw => hz2 y.1 hy.1 y.2 w (Or.inr hw)
  have hl1 : IsSupportedOnLines U a b (timeIntegral T₂ a b) :=
    fun y hy r hr => timeIntegral_eq_zero fun w _ => hz2 y hy r w (Or.inl hr)
  have hT1 : ∀ y ∈ U ×ˢ (univ : Set ℝ), timeIntegral T₂ a b y = 0 := fun y hy =>
    hl1.eq_zero_of_zero (hs2.timeIntegral h1 a b)
      (fun z hz => hl2.extDeriv_timeIntegral h1 hs2 hd2 hz) hy.1 y.2
  -- the primitives
  set β₂ := linePrimitive T₂ a
  set β₃ := boundedPrimitive T₃ β₂ a b
  have hβ2 := hs2.linePrimitive h1 a
  have hβ3 := hs3.boundedPrimitive h2 hβ2 a b
  have hβ2d : ∀ y ∈ (U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ),
      extDeriv ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) β₂ y = T₂ y := fun y hy => by
    rw [extDeriv_linePrimitive h1 hs2 hd2 hy.1]
    have h0 : Manifold.pullback ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Prod.fst
        (Manifold.pullback (I.prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ))
          (fun z : M × ℝ => (z, a)) T₂) y = 0 := by
      ext v
      show T₂ (y.1, a) _ = 0
      rw [hl2 y.1 hy.1 a fun h => lt_irrefl a h.1]
      rfl
    rw [h0, sub_zero]
  have hβ3d : ∀ y ∈ ((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ),
      extDeriv (((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)) β₃ y = T₃ y := fun y hy =>
    extDeriv_boundedPrimitive h2 hs3 hd3 (fun z hz => hl3 z hz a fun h => lt_irrefl a h.1) hβ2 hy.1
  refine ⟨extDeriv_boundedPrimitive h3 h hd
    (fun z hz => hl4 z hz a fun h => lt_irrefl a h.1) hβ3
    (show (((x, r), s), t) ∈ _ from ⟨⟨⟨hx, mem_univ _⟩, mem_univ _⟩, mem_univ _⟩), fun hout => ?_⟩
  -- the supports
  have hb2 : ∀ y ∈ U, ∀ r s, r ∉ Icc a b ∨ s ∉ Ioo a b → β₂ ((y, r), s) = 0 := by
    intro y hy r s h'
    rcases h' with hr | hsn
    · show (show (E × ℝ) [⋀^Fin 0]→L[ℝ] ℝ from
        timeIntegral T₂ a s (y, r)).compContinuousLinearMap _ = 0
      rw [timeIntegral_eq_zero (x := ((y, r) : M × ℝ)) fun w _ =>
        hz2 y hy r w (Or.inl fun hm => hr (Ioo_subset_Icc_self hm))]
      rfl
    · exact linePrimitive_eq_zero hs2 (x := (y, r)) ⟨hy, mem_univ _⟩ (hl2 (y, r) ⟨hy, mem_univ _⟩)
        (hT1 (y, r) ⟨hy, mem_univ _⟩) hsn
  have hsub : ∀ w : ℝ, w ∉ Icc (a - 1 / 2) (b + 1 / 2) → w ∉ Icc a b := fun w h hm =>
    h ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hb3 : ∀ y ∈ U, ∀ r s t, r ∉ Icc a b ∨ s ∉ Icc a b ∨ t ∉ Icc (a - 1 / 2) (b + 1 / 2) →
      β₃ (((y, r), s), t) = 0 := by
    intro y hy r s t h'
    by_cases ht : t ∈ Icc (a - 1 / 2) (b + 1 / 2)
    · refine boundedPrimitive_eq_zero_of_eventually ?_ t
      have h4 : ∀ᶠ z in 𝓝 ((y, r), s), z.1.1 ∈ U ∧ (z.1.2 ∉ Icc a b ∨ z.2 ∉ Icc a b) := by
        rcases h' with h' | h' | h'
        · filter_upwards [prod_mem_nhds (prod_mem_nhds (hU.mem_nhds hy)
            (isClosed_Icc.isOpen_compl.mem_nhds h')) univ_mem] with z hz
          exact ⟨hz.1.1, Or.inl hz.1.2⟩
        · filter_upwards [prod_mem_nhds (prod_mem_nhds (hU.mem_nhds hy) univ_mem)
            (isClosed_Icc.isOpen_compl.mem_nhds h')] with z hz
          exact ⟨hz.1.1, Or.inr hz.2⟩
        · exact absurd ht h'
      filter_upwards [h4] with z hz
      refine ⟨hb2 z.1.1 hz.1 z.1.2 z.2 (hz.2.imp_right fun h hm => h (Ioo_subset_Icc_self hm)),
        fun w => hz3 z.1.1 hz.1 z.1.2 z.2 w ?_⟩
      exact hz.2.elim (fun h => Or.inl fun hm => h (Ioo_subset_Icc_self hm))
        fun h => Or.inr (Or.inl fun hm => h (Ioo_subset_Icc_self hm))
    · exact boundedPrimitive_eq_zero h2 hab hs3 hβ2
        (show ((y, r), s) ∈ _ from ⟨⟨hy, mem_univ _⟩, mem_univ _⟩)
        (hl3 ((y, r), s) ⟨⟨hy, mem_univ _⟩, mem_univ _⟩)
        (hβ2d ((y, r), s) ⟨⟨hy, mem_univ _⟩, mem_univ _⟩) ht
  by_cases hu : u ∈ Icc (a - 1 / 2) (b + 1 / 2)
  · refine boundedPrimitive_eq_zero_of_eventually ?_ u
    have hcl : IsClosed (Icc (a - 1 / 2) (b + 1 / 2)) := isClosed_Icc
    have h4 : ∀ᶠ z in 𝓝 (((x, r), s), t), z.1.1.1 ∈ U ∧ (z.1.1.2 ∉ Icc a b ∨ z.1.2 ∉ Icc a b ∨
        z.2 ∉ Icc (a - 1 / 2) (b + 1 / 2)) := by
      rcases hout with h' | h' | h' | h'
      · filter_upwards [prod_mem_nhds (prod_mem_nhds (prod_mem_nhds (hU.mem_nhds hx)
          (hcl.isOpen_compl.mem_nhds h')) univ_mem) univ_mem] with z hz
        exact ⟨hz.1.1.1, Or.inl (hsub _ hz.1.1.2)⟩
      · filter_upwards [prod_mem_nhds (prod_mem_nhds (prod_mem_nhds (hU.mem_nhds hx) univ_mem)
          (hcl.isOpen_compl.mem_nhds h')) univ_mem] with z hz
        exact ⟨hz.1.1.1, Or.inr (Or.inl (hsub _ hz.1.2))⟩
      · filter_upwards [prod_mem_nhds (prod_mem_nhds (prod_mem_nhds (hU.mem_nhds hx) univ_mem)
          univ_mem) (hcl.isOpen_compl.mem_nhds h')] with z hz
        exact ⟨hz.1.1.1, Or.inr (Or.inr hz.2)⟩
      · exact absurd hu h'
    filter_upwards [h4] with z hz
    refine ⟨hb3 z.1.1.1 hz.1 z.1.1.2 z.1.2 z.2 hz.2, fun w => hs z.1.1.1 hz.1 z.1.1.2 z.1.2 z.2 w ?_⟩
    rcases hz.2 with h | h | h
    · exact Or.inl fun hm => h (Ioo_subset_Icc_self hm)
    · exact Or.inr (Or.inl fun hm => h (Ioo_subset_Icc_self hm))
    · exact Or.inr (Or.inr (Or.inl fun hm => hsub _ h (Ioo_subset_Icc_self hm)))
  · exact boundedPrimitive_eq_zero h3 hab h hβ3
      (show (((x, r), s), t) ∈ _ from ⟨⟨⟨hx, mem_univ _⟩, mem_univ _⟩, mem_univ _⟩)
      (hl4 (((x, r), s), t) ⟨⟨⟨hx, mem_univ _⟩, mem_univ _⟩, mem_univ _⟩)
      (hβ3d (((x, r), s), t) ⟨⟨⟨hx, mem_univ _⟩, mem_univ _⟩, mem_univ _⟩) hu

end Four

section Naturality

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The bounded primitive depends on the data only over an open set containing the point. -/
theorem boundedPrimitive_congr (hU : IsOpen U)
    {T T' : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 2)]→L[ℝ] ℝ}
    {β β' : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} {a b : ℝ}
    (hT : ∀ x ∈ U, ∀ t, T (x, t) = T' (x, t)) (hβ : ∀ x ∈ U, β x = β' x) {p : M × ℝ}
    (hp : p.1 ∈ U) :
    boundedPrimitive T β a b p = boundedPrimitive T' β' a b p := by
  have hL : linePrimitive T a p = linePrimitive T' a p := by
    show (show E [⋀^Fin (q + 1)]→L[ℝ] ℝ from
      Manifold.timeIntegral T a p.2 p.1).compContinuousLinearMap _ = _
    rw [timeIntegral_congr (σ' := T') fun t _ => hT p.1 hp t]
    rfl
  have hθ : ∀ z ∈ U ×ˢ (univ : Set ℝ), lineStep a b z.2 •
      Manifold.pullback (I.prod 𝓘(ℝ)) I (Prod.fst : M × ℝ → M) β z =
      lineStep a b z.2 • Manifold.pullback (I.prod 𝓘(ℝ)) I (Prod.fst : M × ℝ → M) β' z :=
    fun z hz => by
      ext v
      show lineStep a b z.2 * β z.1 _ = lineStep a b z.2 * β' z.1 _
      rw [hβ z.1 hz.1]
  rw [boundedPrimitive, boundedPrimitive, Pi.sub_apply, Pi.sub_apply, hL,
    extDeriv_congr_of_eqOn (hU.prod isOpen_univ) hθ ⟨hp, mem_univ _⟩]

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {f : N → M} {V : Set N}

omit [FiniteDimensional ℝ E'] in
/-- The four-line primitive commutes with the pull-back along a map of the base. -/
theorem pullback_fourPrimitive (hU : IsOpen U)
    {T : (p : (((M × ℝ) × ℝ) × ℝ) × ℝ) →
      TangentSpace ((((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)) p [⋀^Fin 3]→L[ℝ] ℝ}
    {a b : ℝ}
    (h : IsSmoothFormOn ((((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
      ((((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) T)
    (hV : IsOpen V) (hf : ∀ y ∈ V, ContMDiffAt I' I ∞ f y) (hVU : MapsTo f V U)
    {p : (((N × ℝ) × ℝ) × ℝ) × ℝ} (hp : p.1.1.1.1 ∈ V) :
    Manifold.pullback ((((I'.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
        ((((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
        (fun p : (((N × ℝ) × ℝ) × ℝ) × ℝ => ((((f p.1.1.1.1, p.1.1.1.2), p.1.1.2), p.1.2), p.2))
        (fourPrimitive T a b) p =
      fourPrimitive (Manifold.pullback ((((I'.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
        ((((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
        (fun p : (((N × ℝ) × ℝ) × ℝ) × ℝ => ((((f p.1.1.1.1, p.1.1.1.2), p.1.1.2), p.1.2), p.2))
        T) a b p := by
  set f₁ : N × ℝ → M × ℝ := fun y => (f y.1, y.2)
  set f₂ : (N × ℝ) × ℝ → (M × ℝ) × ℝ := fun y => (f₁ y.1, y.2)
  set f₃ : ((N × ℝ) × ℝ) × ℝ → ((M × ℝ) × ℝ) × ℝ := fun y => (f₂ y.1, y.2)
  have hU1 : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hU2 := hU1.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hU3 := hU2.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hV1 : IsOpen (V ×ˢ (univ : Set ℝ)) := hV.prod isOpen_univ
  have hV2 := hV1.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hV3 := hV2.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hf1 : ∀ y ∈ V ×ˢ (univ : Set ℝ), ContMDiffAt (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ f₁ y :=
    fun y hy => ((hf y.1 hy.1).comp y contMDiffAt_fst).prodMk contMDiffAt_snd
  have hf2 : ∀ y ∈ (V ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ),
      ContMDiffAt ((I'.prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) ∞ f₂ y :=
    fun y hy => ((hf1 y.1 hy.1).comp y contMDiffAt_fst).prodMk contMDiffAt_snd
  have hf3 : ∀ y ∈ ((V ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ),
      ContMDiffAt (((I'.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
        (((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ∞ f₃ y :=
    fun y hy => ((hf2 y.1 hy.1).comp y contMDiffAt_fst).prodMk contMDiffAt_snd
  have hm1 : MapsTo f₁ (V ×ˢ (univ : Set ℝ)) (U ×ˢ (univ : Set ℝ)) :=
    fun y hy => ⟨hVU hy.1, mem_univ _⟩
  have hm2 : MapsTo f₂ ((V ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ))
      ((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) := fun y hy => ⟨hm1 hy.1, mem_univ _⟩
  have hm3 : MapsTo f₃ (((V ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ))
      (((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) :=
    fun y hy => ⟨hm2 hy.1, mem_univ _⟩
  have hS3 := h.timeIntegral hU3 a b
  have hS2 := hS3.timeIntegral hU2 a b
  have hβ2 := hS2.linePrimitive hU1 a
  have hT3 : ∀ x ∈ (V ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ), ∀ t,
      Manifold.pullback (((I'.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
          (((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)) f₃ (Manifold.timeIntegral T a b) (x, t) =
        Manifold.timeIntegral (Manifold.pullback ((((I'.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
          ((((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
          (fun p : (((N × ℝ) × ℝ) × ℝ) × ℝ => (f₃ p.1, p.2)) T) a b (x, t) :=
    fun x hx t => pullback_timeIntegral hV3 h hf3 hm3 (y := (x, t)) ⟨hx, mem_univ _⟩
  refine (pullback_boundedPrimitive hU3 h (hS3.boundedPrimitive hU2 hβ2 a b) hV3 hf3 hm3
    (p := p) ⟨⟨⟨hp, mem_univ _⟩, mem_univ _⟩, mem_univ _⟩).trans ?_
  refine boundedPrimitive_congr hV3 (fun _ _ _ => rfl) (fun y hy => ?_)
    ⟨⟨⟨hp, mem_univ _⟩, mem_univ _⟩, mem_univ _⟩
  refine (pullback_boundedPrimitive hU2 hS3 hβ2 hV2 hf2 hm2 hy.1).trans ?_
  refine boundedPrimitive_congr hV2 hT3 (fun x hx => ?_) hy.1
  refine (pullback_linePrimitive hS2 hV1 hf1 hm1 hx.1).trans ?_
  show (show (E' × ℝ) [⋀^Fin 0]→L[ℝ] ℝ from
    Manifold.timeIntegral _ a x.2 x.1).compContinuousLinearMap _ = _
  rw [timeIntegral_congr fun t _ =>
    (pullback_timeIntegral hV2 hS3 hf2 hm2 (y := (x.1, t)) ⟨hx.1, mem_univ _⟩).trans
      (timeIntegral_congr fun u _ => hT3 (x.1, t) ⟨hx.1, mem_univ _⟩ u)]
  rfl

end Naturality

end Manifold
