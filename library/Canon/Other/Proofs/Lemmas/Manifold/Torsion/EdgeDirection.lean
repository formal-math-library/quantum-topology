import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CircleComplex
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplicialCells
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.EdgeDifferential
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RelativeVanishing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The direction of a simplicial edge along a circle

A one-cocycle has the same value on congruent chains of edges, as vertices carry only constant
simplices. So when an edge of a simplicial cell structure runs along a circle its affine simplex
follows the circle, forwards or backwards as the sign of the congruence and the end at which the
edge starts say.

## Main results

* `Canon.evalChain_eq_of_cellCongr_one`
* `Canon.IsSimplicialCells.exists_circleParameter`
-/

noncomputable section

open Metric Set Topology
open scoped Real

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)]

/-- A cocycle has one value on congruent chains of edges. -/
theorem evalChain_eq_of_cellCongr_one {f : SingularSimplex X 1 → ℤ}
    (hf : ∀ w, evalChain f (singularBoundary X 1 w) = 0) {z z' : singularChains X 1}
    (h : CellCongr z z') : evalChain f z = evalChain f z' := by
  obtain ⟨w, -, hw⟩ := h
  have := finite_cell (X := X) 0
  have hS : ((RelCWComplex.skeletonLT (univ : Set X) (1 : ℕ)) : Set X).Finite := by
    show (RelCWComplex.skeletonLT (univ : Set X) ((0 + 1 : ℕ) : ℕ∞) : Set X).Finite
    rw [Nat.cast_succ, ← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ,
      Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, empty_union]
    exact finite_iUnion fun a ↦ by
      rw [RelCWComplex.closedCell_zero_eq_singleton]
      exact finite_singleton _
  -- edges among the vertices are constant
  have hzero : ∀ s : SingularSimplex X 1,
      range s ⊆ (RelCWComplex.skeletonLT (univ : Set X) (1 : ℕ) : Set X) → f s = 0 := fun s hs => by
    have : PreconnectedSpace (ClosedSimplex 1) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
    have hsub : (range s).Subsingleton := (isPreconnected_range
      s.continuous).isDiscrete_iff_subsingleton.1 (hS.subset hs).isDiscrete
    let p := s (simplexVertex 0)
    have hconst : s = ContinuousMap.const _ p :=
      ContinuousMap.ext fun u => hsub ⟨u, rfl⟩ ⟨_, rfl⟩
    rw [hconst]
    have h2 := hf (SingularSimplex.toChain (ContinuousMap.const (ClosedSimplex 2) p))
    rw [singularBoundary_toChain, Fin.sum_univ_three] at h2
    simp only [map_add, map_zsmul, evalChain_toChain] at h2
    change (-1 : ℤ) ^ (0 : ℕ) • f (ContinuousMap.const _ p) +
      (-1 : ℤ) ^ (1 : ℕ) • f (ContinuousMap.const _ p) +
      (-1 : ℤ) ^ (2 : ℕ) • f (ContinuousMap.const _ p) = 0 at h2
    simpa using h2
  have h0 : evalChain f _ = 0 := AddSubgroup.mem_bot.1 <|
    map_mem_of_mem_chainsOf (evalChain f) (H := ⊥)
      (fun σ hσ ↦ by rw [AddSubgroup.mem_bot, evalChain_toChain, hzero σ hσ]) hw
  rw [map_sub, map_sub, hf, sub_zero, sub_eq_zero] at h0
  exact h0

namespace IsSimplicialCells

variable {V : Type} [Fintype V] [LinearOrder V] {h : X → V → ℝ}
  {face : ∀ n, Cell X n → Finset V} (hs : IsSimplicialCells h face)
include hs

omit [RelCWComplex.Finite (univ : Set X)] in
/-- The affine simplex of an edge is injective. -/
theorem injective_simplexOf_one (e : Cell X 1) : Function.Injective (hs.simplexOf e) := by
  intro P Q hPQ
  have hcoord : ∀ (R : ClosedSimplex 1) (i : Fin 2),
      (stdSimplex.map ((face 1 e).orderEmbOfFin (hs.card_face 1 e)) R : V → ℝ)
        ((face 1 e).orderEmbOfFin (hs.card_face 1 e) i) = R i := fun R i => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single_of_mem i (by simp)]
    intro l hl hli
    exact absurd (((face 1 e).orderEmbOfFin _).injective (Finset.mem_filter.1 hl).2) hli
  refine DFunLike.coe_injective (funext fun i => ?_)
  rw [← hcoord P i, ← hcoord Q i, ← hs.simplexOf_apply, ← hs.simplexOf_apply, hPQ]

/-- An edge that is an arc of a circle, starting at one of its ends: the affine simplex follows
the circle with a parameter whose direction is the product of the sign of the congruence and of
the sign of the end at which the arc ends. -/
theorem exists_circleParameter {δ : C(Circle, X)} (hδ : Function.Injective δ) {e : Cell X 1}
    {a b : ℝ} (hab : a < b) (hb : b ≤ a + 1)
    (hopen : RelCWComplex.openCell (C := (univ : Set X)) 1 e =
      (fun t => δ (Circle.exp (2 * π * t))) '' Ioo a b)
    {u : ℤˣ} (hstart : δ (Circle.exp (2 * π * a)) = cellMap 1 e (cubeEnd (-u))) {m : ℤˣ}
    (hm : CellCongr (hs.simplexOf e).toChain
      ((m : ℤ) • SingularSimplex.toChain ((cellMap 1 e).comp (simplexToCube 1)))) :
    ∃ θ : C(ClosedSimplex 1, ℝ), Function.Injective θ ∧
      (∀ P, δ (Circle.exp (2 * π * θ P)) = hs.simplexOf e P) ∧
      (if θ (simplexVertex 0) < θ (simplexVertex 1) then (1 : ℤ) else -1) = u * m := by
  classical
  set γ : ℝ → X := fun t => δ (Circle.exp (2 * π * t)) with hγdef
  have hγ : Continuous γ := by fun_prop
  have hper : ∀ s t, γ s = γ t ↔ ∃ k : ℤ, s = t + k := fun s t => by
    rw [hγdef, hδ.eq_iff, Circle.exp_eq_exp]
    refine exists_congr fun k => ⟨fun h' => ?_, fun h' => by rw [h']; ring⟩
    have hπ : (0 : ℝ) < 2 * π := by positivity
    nlinarith
  -- the closed edge is the closed arc
  have hclosed : RelCWComplex.closedCell (C := (univ : Set X)) 1 e = γ '' Icc a b := by
    rw [← RelCWComplex.closure_openCell_eq_closedCell, hopen]
    refine subset_antisymm (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image hγ).isClosed) ?_
    rw [← closure_Ioo hab.ne]
    exact image_closure_subset_closure_image hγ
  have hrange : range (hs.simplexOf e) = γ '' Icc a b := by
    rw [← hclosed]
    refine subset_antisymm (hs.range_simplexOf_subset e) fun p hp => ?_
    obtain ⟨P, hP⟩ : h p ∈ range fun P : ClosedSimplex 1 =>
        (stdSimplex.map ((face 1 e).orderEmbOfFin (hs.card_face 1 e)) P : V → ℝ) := by
      have hy := (hs.image_closedCell e).le (mem_image_of_mem h hp)
      set v := (face 1 e).orderEmbOfFin (hs.card_face 1 e)
      refine ⟨⟨fun i => h p (v i), fun i => hy.1.1 _, ?_⟩, funext fun x => ?_⟩
      · rw [← hy.1.2, ← Finset.sum_subset (Finset.subset_univ (face 1 e)) fun x _ hx => hy.2 x hx,
          ← (face 1 e).map_orderEmbOfFin_univ (hs.card_face 1 e), Finset.sum_map]
        rfl
      · by_cases hx : x ∈ face 1 e
        · obtain ⟨i, rfl⟩ : x ∈ range v := by rw [(face 1 e).range_orderEmbOfFin]; exact hx
          beta_reduce
          rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
            Finset.sum_eq_single_of_mem i (by simp) fun l hl hli =>
              absurd (v.injective (Finset.mem_filter.1 hl).2) hli]
          rfl
        · beta_reduce
          rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, hy.2 x hx]
          exact Finset.sum_eq_zero fun l hl => absurd
            ((Finset.mem_filter.1 hl).2 ▸ Finset.orderEmbOfFin_mem _ _ l) hx
    exact ⟨P, hs.injective ((hs.simplexOf_apply e P).trans hP)⟩
  -- the ends of the segment are the ends of the arc
  have hvertex : ∀ k : Fin 2, hs.simplexOf e (simplexVertex k) = γ a ∨
      hs.simplexOf e (simplexVertex k) = γ b := fun k => by
    obtain ⟨t, ht, hte⟩ := hrange.le (mem_range_self (simplexVertex k))
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · exact .inl hte.symm
    · exact .inr hte.symm
    · exfalso
      have hin : h (hs.simplexOf e (simplexVertex k)) ∈ openSimplex (face 1 e) := by
        rw [← hs.image_openCell, hopen, ← hte]
        exact mem_image_of_mem h ⟨t, ht', rfl⟩
      have h0 := hin.2 ((face 1 e).orderEmbOfFin (hs.card_face 1 e) (Fin.rev k))
        (Finset.orderEmbOfFin_mem _ _ _)
      rw [hs.simplexOf_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
        Finset.sum_eq_single_of_mem (Fin.rev k) (by simp) fun l hl hli =>
          absurd (((face 1 e).orderEmbOfFin _).injective (Finset.mem_filter.1 hl).2) hli] at h0
      fin_cases k <;> simp [simplexVertex] at h0
  have hne01 : hs.simplexOf e (simplexVertex 0) ≠ hs.simplexOf e (simplexVertex 1) := fun h' => by
    simpa [simplexVertex] using
      congrArg (fun Q : ClosedSimplex 1 => Q 1) (hs.injective_simplexOf_one e h')
  have hab' : γ a ≠ γ b := fun hgab => by
    rcases hvertex 0 with h0 | h0 <;> rcases hvertex 1 with h1 | h1 <;>
      simp_all
  have hinj : InjOn γ (Icc a b) := by
    intro s hs' t ht hst
    obtain ⟨k, hk⟩ := (hper s t).1 hst
    by_contra hne
    have hk0 : k ≠ 0 := fun h0 => hne (by simp [hk, h0])
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    refine hab' ((hper a b).2 ⟨-1, ?_⟩)
    push_cast
    rcases le_or_gt (0 : ℝ) k with h' | h'
    · rw [abs_of_nonneg h'] at h1; linarith [hs'.2, ht.1]
    · rw [abs_of_neg h'] at h1; linarith [hs'.1, ht.2]
  have hcpt : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  let G : Icc a b ≃ₜ range (hs.simplexOf e) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun t => ⟨γ t, hrange ▸ mem_image_of_mem γ t.2⟩)
      ⟨fun s t h' => Subtype.ext (hinj s.2 t.2 (congrArg Subtype.val h')), fun q => by
        obtain ⟨t, ht, he⟩ := hrange.le q.2
        exact ⟨⟨t, ht⟩, Subtype.ext he⟩⟩)
    ((hγ.comp continuous_subtype_val).subtype_mk _)
  let θ : C(ClosedSimplex 1, ℝ) := ⟨fun P => (G.symm ⟨hs.simplexOf e P, mem_range_self P⟩ : ℝ),
    continuous_subtype_val.comp (G.symm.continuous.comp
      ((hs.simplexOf e).continuous.subtype_mk _))⟩
  have hθmem : ∀ P, θ P ∈ Icc a b := fun P => (G.symm _).2
  have hθ : ∀ P, γ (θ P) = hs.simplexOf e P := fun P =>
    congrArg Subtype.val (G.apply_symm_apply ⟨hs.simplexOf e P, mem_range_self P⟩)
  refine ⟨θ, fun P Q hPQ =>
    hs.injective_simplexOf_one e ((hθ P).symm.trans ((congrArg γ hPQ).trans (hθ Q))), hθ, ?_⟩
  have hθend : ∀ P, ∀ t ∈ Icc a b, hs.simplexOf e P = γ t → θ P = t := fun P t ht hP =>
    hinj (hθmem P) ht ((hθ P).trans hP)
  -- evaluate a coboundary
  let g : X → ℤ := fun p => if p = γ a then 1 else 0
  let f : SingularSimplex X 1 → ℤ := fun s => g (s (simplexVertex 1)) - g (s (simplexVertex 0))
  have hf : ∀ w, evalChain f (singularBoundary X 1 w) = 0 := DFunLike.congr_fun
    (singularChains_addHom_ext (f := (evalChain f).comp (singularBoundary X 1)) (g := 0) fun s => by
      have hface : ∀ (i : Fin 3) (j : Fin 2),
          s.face i (simplexVertex j) = s (simplexVertex (i.succAbove j)) := fun i j => congrArg s
        (by simp [simplexVertex])
      simp [singularBoundary_toChain, Fin.sum_univ_three, f, hface,
        show (2 : Fin 3).succAbove (1 : Fin 2) = 1 by decide])
  have hval := evalChain_eq_of_cellCongr_one hf hm
  rw [map_zsmul, evalChain_toChain, evalChain_toChain, smul_eq_mul] at hval
  have hcube : ∀ k : Fin 2, simplexToCube 1 (simplexVertex k) =
      cubeEnd (if k = 0 then -1 else 1) := fun k => by
    refine Subtype.ext (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [TorsionExample.simplexToCube_one]
    fin_cases k <;> simp [simplexVertex, cubeEnd]
    norm_num
  simp only [f, ContinuousMap.comp_apply, hcube, if_pos, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
    at hval
  have hstart' : g (cellMap 1 e (cubeEnd (-u))) = 1 := if_pos hstart.symm
  have hflag : g (cellMap 1 e (cubeEnd u)) = 0 ∨ g (cellMap 1 e (cubeEnd u)) = 1 := by
    simp only [g]
    split_ifs <;> simp
  rcases hvertex 0 with h0 | h0 <;> rcases hvertex 1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne01
  · rw [hθend _ _ (left_mem_Icc.2 hab.le) h0, hθend _ _ (right_mem_Icc.2 hab.le) h1, if_pos hab]
    rw [show g (hs.simplexOf e (simplexVertex 1)) = 0 from if_neg (h1 ▸ hab'.symm),
      show g (hs.simplexOf e (simplexVertex 0)) = 1 from if_pos h0] at hval
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or m with rfl | rfl <;>
      rcases hflag with hf | hf <;> simp_all
  · rw [hθend _ _ (right_mem_Icc.2 hab.le) h0, hθend _ _ (left_mem_Icc.2 hab.le) h1,
      if_neg hab.not_gt]
    rw [show g (hs.simplexOf e (simplexVertex 0)) = 0 from if_neg (h0 ▸ hab'.symm),
      show g (hs.simplexOf e (simplexVertex 1)) = 1 from if_pos h1] at hval
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or m with rfl | rfl <;>
      rcases hflag with hf | hf <;> simp_all
  · exact absurd (h0.trans h1.symm) hne01

end IsSimplicialCells

end Canon

end
