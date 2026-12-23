import Canon.Lemmas.Skein.MullerBasisProof.Class.Heights
import Canon.Lemmas.SurfaceDiagram.SmoothRelMulticurve
import Canon.Skein.MultiCurve.DehnThurston

/-!
# Simple curve systems and smooth systems of closed curves and arcs

A `SimpleCurveSystem` of a marked surface `(S, B)` consists of disjoint topologically embedded
closed curves and arcs; the ends of the arcs are unmarked points of boundary components which
contain a marked point. `Skein.IsLoopArcSystem` asks for the same curves to be smooth and regular
and does not speak of marked points.

## Main results

* `Published3.Links.isLoopArcSystem_iff`: for arcs whose ends have the position with respect to `B`
  that a simple curve system asks for, the two notions differ by smoothness and regularity alone.
* `Published3.Links.isLoopArcSystem_iff_exists`: smooth regular closed curves and arcs form a
  system exactly if they are the components of a simple curve system for some finite set `B`.
-/

open scoped Manifold ContDiff
open Set Skein

namespace Published3.Links

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n m : ℕ}
  {δ : Fin n → ℝ → S} {α : Fin m → ℝ → S}

/-- **Systems of curves agree**: smooth regular closed curves `δ` and arcs `α`, the arcs with their
ends off the marked points `B` on boundary components which meet `B`, satisfy
`Skein.IsLoopArcSystem` exactly if they are the components of a `SimpleCurveSystem` of `(S, B)`. -/
theorem isLoopArcSystem_iff {B : Finset S} (hδ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (δ i))
    (hδ' : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (δ i) t ≠ 0)
    (hα : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α j) (Icc 0 1))
    (hα' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (α j) (Icc 0 1) t ≠ 0)
    (hB : ∀ j, ∀ e ∈ ({0, 1} : Set ℝ), α j e ∉ B ∧
      ∃ b ∈ B, α j e ∈ connectedComponentIn ((𝓡∂ 2).boundary S) b) :
    IsLoopArcSystem δ α ↔
      ∃ (D : SimpleCurveSystem (𝓡∂ 2) S B) (hA : m = D.nA) (hL : n = D.nL),
        (∀ j, D.path (.inl (Fin.cast hA j)) = α j) ∧ ∀ i, D.path (.inr (Fin.cast hL i)) = δ i := by
  constructor
  · intro h
    have hc := h.isCurveSystem
    refine ⟨⟨m, n, Sum.elim α δ, ?_, hc.periodic, ?_, ?_, ?_⟩, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    · rintro (j | i)
      · exact (hα j).continuousOn
      · exact (hδ i).continuous.continuousOn
    · rintro ⟨j | i, t⟩ ⟨j' | i', t'⟩ ht ht' he
      · obtain ⟨rfl, e⟩ := h.eq_imp j j' t ht t' ht' he
        exact congrArg (Prod.mk _) e
      · exact (h.ne_curve j i' t' t ht he).elim
      · exact (h.ne_curve j' i t t' ht' he.symm).elim
      · obtain ⟨rfl, k, hk⟩ := hc.eq_imp i i' t t' he
        have h0 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
        have h1 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
        have hk0 : k = 0 := by
          have h0' : k < 1 := by exact_mod_cast h0
          have h1' : -1 < k := by exact_mod_cast h1
          omega
        exact congrArg (Prod.mk _) (by simpa [hk0] using hk.symm)
    · rintro (j | i) t ht hb
      · rcases (h.mem_boundary_iff j t (Ioo_subset_Icc_self ht)).1 hb with rfl | rfl
        · exact lt_irrefl _ ht.1
        · exact lt_irrefl _ ht.2
      · exact (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hc.isInteriorPoint i t, hb⟩
    · intro j e he
      have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
      exact ⟨⟨(h.mem_boundary_iff j e he').2 he, (hB j e he).1⟩, (hB j e he).2⟩
  · rintro ⟨D, rfl, rfl, hA, hL⟩
    obtain rfl : (fun j => D.path (.inl j)) = α := funext hA
    obtain rfl : (fun i => D.path (.inr i)) = δ := funext hL
    have hfract : ∀ i t, D.path (.inr i) (Int.fract t) = D.path (.inr i) t := fun i t => by
      have := (D.periodic i).sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at this
    have hmem : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    refine ⟨⟨hδ, D.periodic, hδ', fun i i' t t' he => ?_, fun i t => ?_⟩, hα, hα', fun j t ht => ?_,
      fun j j' t ht t' ht' he => ?_, fun j i s t ht he => ?_⟩
    · have e := D.injective (.inr i, Int.fract t) (.inr i', Int.fract t') (hmem t) (hmem t')
        (by simpa only [hfract] using he)
      refine ⟨Sum.inr_injective (congrArg Prod.fst e), ⌊t'⌋ - ⌊t⌋, ?_⟩
      have e' : Int.fract t = Int.fract t' := congrArg Prod.snd e
      rw [Int.fract, Int.fract] at e'
      push_cast
      linarith
    · have := D.notMem_boundary (.inr i) (Int.fract t) (hmem t)
      rw [hfract] at this
      exact ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right this
    · constructor
      · intro hb
        by_contra hne
        rw [not_or] at hne
        exact D.notMem_boundary (.inl j) t
          ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩ hb
      · exact fun he => (D.end_mem j t he).1.1
    · have e := D.injective (.inl j, t) (.inl j', t') ht ht' he
      exact ⟨Sum.inl_injective (congrArg Prod.fst e), congrArg Prod.snd e⟩
    · have e := D.injective (.inl j, t) (.inr i, Int.fract s) ht (hmem s) (by rwa [hfract])
      exact Sum.inl_ne_inr (congrArg Prod.fst e)

/-- **Systems of curves agree**: smooth regular closed curves `δ` and arcs `α` satisfy
`Skein.IsLoopArcSystem` exactly if they are the components of a `SimpleCurveSystem` for some finite
set `B` of marked points. -/
theorem isLoopArcSystem_iff_exists [IsManifold (𝓡∂ 2) ∞ S]
    (hδ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (δ i))
    (hδ' : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (δ i) t ≠ 0)
    (hα : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α j) (Icc 0 1))
    (hα' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (α j) (Icc 0 1) t ≠ 0) :
    IsLoopArcSystem δ α ↔
      ∃ (B : Finset S) (D : SimpleCurveSystem (𝓡∂ 2) S B) (hA : m = D.nA) (hL : n = D.nL),
        (∀ j, D.path (.inl (Fin.cast hA j)) = α j) ∧
          ∀ i, D.path (.inr (Fin.cast hL i)) = δ i := by
  classical
  constructor
  · intro h
    have hP : (range fun p : Fin m × Bool => α p.1 (endParam p.2)).Finite := finite_range _
    choose b hb hbc using fun p : Fin m × Bool =>
      SurfaceDiagram.exists_mem_connectedComponentIn_boundary_diff hP (h.end_mem p)
    refine ⟨Finset.univ.image b, (isLoopArcSystem_iff hδ hδ' hα hα' fun j e he => ?_).1 h⟩
    obtain ⟨c, rfl⟩ : ∃ c : Bool, endParam c = e := by
      rcases he with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    refine ⟨fun hmem => ?_, b (j, c), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hmem
      exact (hb p).2 ⟨(j, c), hp.symm⟩
    · rw [← connectedComponentIn_eq (hbc (j, c))]
      exact mem_connectedComponentIn (h.end_mem (j, c))
  · rintro ⟨B, D, hA, hL, hα₀, hδ₀⟩
    refine (isLoopArcSystem_iff (B := B) hδ hδ' hα hα' fun j e he => ?_).2 ⟨D, hA, hL, hα₀, hδ₀⟩
    rw [← hα₀]
    exact ⟨(D.end_mem _ e he).1.2, (D.end_mem _ e he).2⟩

end Published3.Links
