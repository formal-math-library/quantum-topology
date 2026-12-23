/-
Short isotopies cut off in the parameters and their inverses.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Translate
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Short isotopies at all times and parameters

A short isotopy over an open set of parameters gives, for a compact set of them, an isotopy
defined at all times and parameters, short, equal at time one near the compact set and the
identity outside a larger one.  The image of such an isotopy contains the points whose closed
ball of the same size lies over the set: along the time they stay in the image, as the possible
preimages lie in a compact block.

## Main definitions

* `Topology.EuclideanFactor.IsGlobalShort`.

## Main results

* `Topology.EuclideanFactor.IsShortIsotopy.exists_isGlobalShort`.
* `Topology.EuclideanFactor.IsGlobalShort.mem_target`.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace Topology.EuclideanFactor

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

variable (P : EuclideanFactor V Y)

/-- An isotopy at all times and parameters over the coordinates in `B`, short there and standing
still from the height `h` on. -/
structure IsGlobalShort (H : PartialFamily (ℝ × E) Y) (B : Set V) (h δ : ℝ) : Prop where
  /-- It is defined over `B`. -/
  source_eq : H.source = univ ×ˢ P.over B
  /-- It starts at the identity. -/
  startsAtId : H.StartsAtId
  /-- It keeps the part. -/
  mem_domain : ∀ z, z.2 ∈ P.over B → H.fn z ∈ P.domain
  /-- It is short. -/
  dist_lt : ∀ z, z.2 ∈ P.over B → dist (P.coord (H.fn z)) (P.coord z.2) < δ
  /-- It stands still from the height `h` on. -/
  eq_of_le_height : ∀ z, z.2 ∈ P.over B → h ≤ P.height z.2 → H.fn z = z.2

variable {P} {H : PartialFamily (ℝ × E) Y} {B : Set V} {h δ : ℝ}

/-- Points whose closed ball of the size of the isotopy lies over `B` are in the image. -/
theorem IsGlobalShort.mem_target [ProperSpace V] (hH : P.IsGlobalShort H B h δ) (hδ : 0 ≤ δ) (σ : ℝ) (e : E)
    {y : Y.carrier} (hy : y ∈ P.domain) (hball : closedBall (P.coord y) δ ⊆ B) :
    ((σ, e), y) ∈ H.target ∧ H.symm.fn ((σ, e), y) ∈ P.over B ∧
      dist (P.coord (H.symm.fn ((σ, e), y))) (P.coord y) ≤ δ := by
  let C := P.block (closedBall (P.coord y) δ) (max h (P.height y))
  have hCB : C ⊆ P.over B := fun x hx => ⟨hx.1, hball hx.2.1⟩
  have hsrc : ∀ (τ : ℝ), ∀ x ∈ P.over B, ((τ, e), x) ∈ H.source := fun τ x hx =>
    hH.source_eq ▸ ⟨trivial, hx⟩
  have hpre : ∀ τ : ℝ, ((τ, e), y) ∈ H.target →
      H.symm.fn ((τ, e), y) ∈ C ∧ H.fn ((τ, e), H.symm.fn ((τ, e), y)) = y := by
    intro τ hτ
    have hx : ((τ, e), H.symm.fn ((τ, e), y)) ∈ H.source := H.mk_symm_fn_mem_source hτ
    rw [hH.source_eq] at hx
    have hfn : H.fn ((τ, e), H.symm.fn ((τ, e), y)) = y := H.fn_symm_fn hτ
    have hd := hH.dist_lt ((τ, e), H.symm.fn ((τ, e), y)) hx.2
    rw [hfn] at hd
    refine ⟨⟨hx.2.1, mem_closedBall.2 (by rw [dist_comm]; exact hd.le), ?_⟩, hfn⟩
    by_cases hhx : h ≤ P.height (H.symm.fn ((τ, e), y))
    · have h1 := hH.eq_of_le_height ((τ, e), H.symm.fn ((τ, e), y)) hx.2 hhx
      rw [hfn] at h1
      exact (congrArg P.height h1.symm).le.trans (le_max_right _ _)
    · exact (le_of_not_ge hhx).trans (le_max_left _ _)
  have hcompact : IsCompact C := P.isCompact_block _ (isCompact_closedBall (P.coord y) δ) _
  have : CompactSpace C := isCompact_iff_compactSpace.1 hcompact
  have hS : {τ : ℝ | ((τ, e), y) ∈ H.target} =
      Prod.fst '' ((fun p : ℝ × C => H.fn ((p.1, e), p.2.1)) ⁻¹' {y}) := by
    ext τ
    refine ⟨fun hτ => ⟨(τ, ⟨_, (hpre τ hτ).1⟩), (hpre τ hτ).2, rfl⟩, ?_⟩
    rintro ⟨⟨t, x⟩, hx, rfl⟩
    have h1 := H.mk_fn_mem_target (hsrc t x.1 (hCB x.2))
    rwa [show H.fn ((t, e), x.1) = y from hx] at h1
  have hclopen : IsClopen {τ : ℝ | ((τ, e), y) ∈ H.target} := by
    refine ⟨?_, H.open_target.preimage (by fun_prop : Continuous fun τ : ℝ => ((τ, e), y))⟩
    rw [hS]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_singleton.preimage
      (H.continuousOn_fn.comp_continuous (f := fun p : ℝ × C => ((p.1, e), p.2.1)) (by fun_prop)
        fun p => hsrc p.1 p.2.1 (hCB p.2.2)))
  have hne : {τ : ℝ | ((τ, e), y) ∈ H.target}.Nonempty := by
    have hyB : y ∈ P.over B := ⟨hy, hball (mem_closedBall_self hδ)⟩
    refine ⟨0, ?_⟩
    have h1 := H.mk_fn_mem_target (hsrc 0 y hyB)
    rwa [hH.startsAtId e y (hsrc 0 y hyB)] at h1
  have hσ : ((σ, e), y) ∈ H.target := (hclopen.eq_univ hne).symm.subset (mem_univ σ)
  exact ⟨hσ, hCB (hpre σ hσ).1, mem_closedBall.1 (hpre σ hσ).1.2.1⟩

/-- **A short isotopy at all times and parameters.** -/
theorem IsShortIsotopy.exists_isGlobalShort [FiniteDimensional ℝ E] {U K : Set E}
    {A₀ : Set (E × V)} {ρ : ℝ} (hs : P.IsShortIsotopy H U B A₀ h ρ δ) (hδ : 0 < δ) (hB : IsOpen B)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (H' : PartialFamily (ℝ × E) Y) (K₂ : Set E), P.IsGlobalShort H' B h δ ∧ IsCompact K₂ ∧
      (∀ e ∉ K₂, H'.TrivialAt e) ∧ (∀ e, H.TrivialAt e → H'.TrivialAt e) ∧
      ∀ e ∈ K, ∀ᶠ e' in 𝓝 e, ∀ y ∈ P.over B,
        ((1, e'), y) ∈ H.source ∧ H'.fn ((1, e'), y) = H.fn ((1, e'), y) := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨K₁, hK₁, hKK₁, hK₁U⟩ := exists_compact_between hK hU hKU
  obtain ⟨K₂, hK₂, hK₁K₂, hK₂U⟩ := exists_compact_between hK₁ hU hK₁U
  obtain ⟨χ, hχ₁, hχ₀, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ E) (n := (⊤ : ℕ∞)) hK₁.isClosed hK₁K₂
  let A : ℝ × E → ℝ × E := fun p => (Real.smoothTransition p.1 * χ p.2, p.2)
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (χ.contMDiff.contDiff.comp contDiff_snd)).prodMk contDiff_snd
  have htime : ∀ p : ℝ × E, (A p).1 ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (hχI _).1,
      mul_le_one₀ (Real.smoothTransition.le_one _) (hχI _).1 (hχI _).2⟩
  let S₁ : Set ((ℝ × E) × Y.carrier) := (univ ×ˢ U) ×ˢ P.over B
  have hS₁ : IsOpen S₁ := (isOpen_univ.prod hU).prod (isOpen_over hB)
  let F := (H.pullback A hA).restr hS₁
  have hFs : F.source = S₁ := inter_eq_right.2 fun z hz =>
    hs.mem_source _ (htime z.1) z.1.2 hz.1.2 z.2 hz.2
  have hFid : ∀ z ∈ S₁, z.1.2 ∉ K₂ → F.fn z = z.2 := by
    intro z hz he
    show H.fn (A z.1, z.2) = z.2
    have hA0 : A z.1 = (0, z.1.2) := by simp [A, hχ₀ _ he]
    rw [hA0]
    exact hs.startsAtId _ _
      (hs.mem_source 0 (left_mem_Icc.2 zero_le_one) z.1.2 hz.1.2 z.2 hz.2)
  let S₀ : Set ((ℝ × E) × Y.carrier) := (univ ×ˢ K₂ᶜ) ×ˢ P.over B
  have hS₀ : IsOpen S₀ := (isOpen_univ.prod hK₂.isClosed.isOpen_compl).prod (isOpen_over hB)
  have hTU : ∀ z ∈ F.target, z.1.2 ∈ U ∧ F.symm.fn z ∈ P.over B := fun z hz => by
    have h1 : (z.1, F.symm.fn z) ∈ F.source := F.mk_symm_fn_mem_source hz
    rw [hFs] at h1
    exact ⟨h1.1.2, h1.2⟩
  let f : (ℝ × E) × Y.carrier → Y.carrier := fun z => if z.1.2 ∈ U then F.fn z else z.2
  let g : (ℝ × E) × Y.carrier → Y.carrier := fun z => if z.1.2 ∈ U then F.symm.fn z else z.2
  have hfS₁ : EqOn f F.fn S₁ := fun z hz => if_pos hz.1.2
  have hfS₀ : EqOn f Prod.snd S₀ := fun z hz => by
    by_cases he : z.1.2 ∈ U
    · exact (if_pos he).trans (hFid z ⟨⟨trivial, he⟩, hz.2⟩ hz.1.2)
    · exact if_neg he
  have hgT : EqOn g F.symm.fn F.target := fun z hz => if_pos (hTU z hz).1
  have hgS₀ : EqOn g Prod.snd S₀ := fun z hz => by
    by_cases he : z.1.2 ∈ U
    · have hz₁ : z ∈ S₁ := ⟨⟨trivial, he⟩, hz.2⟩
      have h1 := F.symm_fn_fn (hFs.symm ▸ hz₁ : z ∈ F.source)
      rw [hFid z hz₁ hz.1.2] at h1
      exact (if_pos he).trans h1
    · exact if_neg he
  have hsplit : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.over B → z ∈ S₁ ∨ z ∈ S₀ := fun z hz => by
    by_cases he : z.1.2 ∈ U
    · exact Or.inl ⟨⟨trivial, he⟩, hz⟩
    · exact Or.inr ⟨⟨trivial, fun hK => he (hK₂U hK)⟩, hz⟩
  have hfg : ∀ z ∈ (univ : Set (ℝ × E)) ×ˢ P.over B,
      (z.1, f z) ∈ F.target ∪ S₀ ∧ g (z.1, f z) = z.2 := by
    intro z hz
    rcases hsplit z hz.2 with h1 | h1
    · rw [hfS₁ h1]
      have h2 : (z.1, F.fn z) ∈ F.target := F.mk_fn_mem_target (hFs.symm ▸ h1)
      exact ⟨Or.inl h2, (hgT h2).trans (F.symm_fn_fn (hFs.symm ▸ h1))⟩
    · rw [hfS₀ h1]
      exact ⟨Or.inr h1, hgS₀ h1⟩
  have hgf : ∀ z ∈ F.target ∪ S₀,
      (z.1, g z) ∈ (univ : Set (ℝ × E)) ×ˢ P.over B ∧ f (z.1, g z) = z.2 := by
    rintro z (hz | hz)
    · rw [hgT hz]
      refine ⟨⟨trivial, (hTU z hz).2⟩, ?_⟩
      rw [hfS₁ (show (z.1, F.symm.fn z) ∈ S₁ from ⟨⟨trivial, (hTU z hz).1⟩, (hTU z hz).2⟩)]
      exact F.fn_symm_fn hz
    · rw [hgS₀ hz]
      exact ⟨⟨trivial, hz.2⟩, hfS₀ hz⟩
  have hloc : ∀ z ∈ (univ : Set (ℝ × E)) ×ˢ P.over B, S₁ ∈ 𝓝 z ∨ S₀ ∈ 𝓝 z := fun z hz =>
    (hsplit z hz.2).imp hS₁.mem_nhds hS₀.mem_nhds
  let H' : PartialFamily (ℝ × E) Y := PartialFamily.ofMaps f g (univ ×ˢ P.over B) (F.target ∪ S₀)
    (isOpen_univ.prod (isOpen_over hB)) (F.open_target.union hS₀) hfg hgf
    (fun z hz => ((hloc z hz).elim
      (fun hn => ((F.continuousOn_fn.mono hFs.ge).continuousAt hn).congr
        (hfS₁.eventuallyEq_of_mem hn).symm)
      fun hn => continuousAt_snd.congr (hfS₀.eventuallyEq_of_mem hn).symm).continuousWithinAt)
    ((F.symm.continuousOn_fn.congr hgT).union_of_isOpen (continuousOn_snd.congr hgS₀)
      F.open_target hS₀)
    (.of_eventuallyEq fun z hz => (hloc z hz).elim
      (fun hn => ⟨_, _, hn, hfS₁, F.smooth.mono hFs.ge⟩)
      fun hn => ⟨_, _, hn, hfS₀, isConicallySmoothFamilyOn_snd _⟩)
    (.of_eventuallyEq fun z hz => hz.elim
      (fun h1 => ⟨_, _, F.open_target.mem_nhds h1, hgT, F.symm.smooth⟩)
      fun h1 => ⟨_, _, hS₀.mem_nhds h1, hgS₀, isConicallySmoothFamilyOn_snd _⟩)
  refine ⟨H', K₂, ⟨rfl, fun e y hy => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hh => ?_⟩, hK₂,
    fun e he τ y hy => hfS₀ ⟨⟨trivial, he⟩, hy.2⟩, fun e he τ y hy => ?_, fun e he => ?_⟩
  · show f ((0, e), y) = y
    rcases hsplit ((0, e), y) hy.2 with h1 | h1
    · rw [hfS₁ h1]
      show H.fn (A (0, e), y) = y
      have hA0 : A (0, e) = (0, e) := by simp [A]
      rw [hA0]
      exact hs.startsAtId e y (hs.mem_source 0 (left_mem_Icc.2 zero_le_one) e h1.1.2 y hy.2)
    · exact hfS₀ h1
  · show f z ∈ P.domain
    rcases hsplit z hz with h1 | h1
    · rw [hfS₁ h1]
      exact hs.mem_domain _ (htime z.1) z.1.2 h1.1.2 z.2 hz
    · rw [hfS₀ h1]
      exact hz.1
  · show dist (P.coord (f z)) (P.coord z.2) < δ
    rcases hsplit z hz with h1 | h1
    · rw [hfS₁ h1]
      exact hs.dist_lt _ (htime z.1) z.1.2 h1.1.2 z.2 hz
    · rw [hfS₀ h1, dist_self]
      exact hδ
  · show f z = z.2
    rcases hsplit z hz with h1 | h1
    · rw [hfS₁ h1]
      exact hs.eq_of_le_height _ (htime z.1) z.1.2 h1.1.2 z.2 hz hh
    · exact hfS₀ h1
  · show f ((τ, e), y) = y
    rcases hsplit ((τ, e), y) hy.2 with h1 | h1
    · rw [hfS₁ h1]
      exact he _ y (hs.mem_source _ (htime (τ, e)) e h1.1.2 y hy.2)
    · exact hfS₀ h1
  · filter_upwards [isOpen_interior.mem_nhds (hKK₁ he)] with e' he' y hy
    have heU : e' ∈ U := hK₁U (interior_subset he')
    refine ⟨hs.mem_source 1 (right_mem_Icc.2 zero_le_one) e' heU y hy, ?_⟩
    show f ((1, e'), y) = H.fn ((1, e'), y)
    rw [hfS₁ (show ((1, e'), y) ∈ S₁ from ⟨⟨trivial, heU⟩, hy⟩)]
    show H.fn (A (1, e'), y) = _
    simp [A, hχ₁.self_of_nhdsSet e' (interior_subset he')]

end Topology.EuclideanFactor
