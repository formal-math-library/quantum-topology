import Canon.Topology.SpecialCubeComplex
import Canon.Lemmas.Topology.CubeComplex.Edge
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Graphs and the line

A complex without squares is nonpositively curved, and the real line is such a complex with the
integers as vertices.
-/

noncomputable section

universe u

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- The end of an edge at a corner of that edge is the end named by the corner. -/
theorem isEdgeAt_edge_iff (e : K.cell 1) (c : Fin 1 → Bool) (i : Fin 1) (a : K.End) :
    K.IsEdgeAt e c i a ↔ a = (e, c 0) := by
  have h : K.IsEdgeAt e c i (e, c 0) := fun t => congrArg (K.map e) (funext fun j => by
    simp [Subsingleton.elim i j, Fin.fin_one_eq_zero j])
  exact ⟨fun ha => IsEdgeAt.unique K ha h, fun ha => ha ▸ h⟩

/-- A complex without squares, a graph, is nonpositively curved. -/
theorem isNonpositivelyCurved_of_isEmpty (h : ∀ n, IsEmpty (K.cell (n + 2))) :
    K.IsNonpositivelyCurved := by
  have hends : ∀ (e : K.cell 1) (c : Fin 1 → Bool), K.endsAt e c = {(e, c 0)} := fun e c => by
    ext a
    exact ⟨fun ⟨i, hi⟩ => (K.isEdgeAt_edge_iff e c i a).1 hi,
      fun ha => ⟨0, (K.isEdgeAt_edge_iff e c 0 a).2 ha⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | _ | n) e c i j a - -
    · exact i.elim0
    · exact Subsingleton.elim (α := Fin 1) i j
    · exact ((h n).false e).elim
  · rintro (_ | n) e e' c c' heq
    · rw [hends, hends, Set.singleton_eq_singleton_iff] at heq
      exact ⟨congrArg Prod.fst heq, funext fun j => by
        rw [Fin.fin_one_eq_zero j]; exact congrArg Prod.snd heq⟩
    · exact ((h n).false e).elim
  · intro s hs hpair
    obtain ⟨a, ha⟩ := hs
    refine ⟨1, a.1, fun _ => a.2, (hends _ _).trans ?_⟩
    refine Set.eq_of_subset_of_subset (by simpa using ha) fun b hb => ?_
    by_contra hne
    obtain ⟨-, e, -⟩ := hpair ha hb (Ne.symm hne)
    exact (h 0).false e

end CubeComplex

namespace CubeComplex.Line

/-- The cubes of the line: a vertex at each integer and an edge from each integer to the next. -/
abbrev Cell : ℕ → Type
  | 0 => ℤ
  | 1 => ℤ
  | _ + 2 => Empty

/-- The characteristic maps of the line. -/
def point : (n : ℕ) → Cell n → Cube n → ℝ
  | 0, k, _ => (k : ℤ)
  | 1, k, x => ((k : ℤ) : ℝ) + x 0
  | _ + 2, e, _ => Empty.elim e

/-- The characteristic maps are continuous. -/
theorem continuous_point : ∀ (n : ℕ) (e : Cell n), Continuous (point n e)
  | 0, _ => continuous_const
  | 1, _ => continuous_const.add (continuous_subtype_val.comp (continuous_apply 0))
  | _ + 2, e => Empty.elim e

/-- The cube complex of the real line with the integers as vertices. -/
def complex : CubeComplex ℝ where
  cell := Cell
  map {n} e := ⟨point n e, continuous_point n e⟩
  exists_face {n} e i b := by
    match n, e with
    | 0, k =>
      refine ⟨(k + if b then 1 else 0 : ℤ), ⟨1, fun _ => false⟩, fun x => ?_⟩
      cases b <;> simp [point, faceInclusion, endPoint, Fin.fin_one_eq_zero i]
    | m + 1, e => exact Empty.elim e
  existsUnique_interior x := by
    have hfl := Int.floor_le x
    have hlt := Int.lt_floor_add_one x
    have huniq : ∀ k : ℤ, ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → (k : ℝ) + t = x →
        k = ⌊x⌋ := fun k t h0 h1 h => (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm
    by_cases hx : (⌊x⌋ : ℝ) = x
    · refine ⟨⟨0, ⌊x⌋, fun i => i.elim0⟩, ⟨fun i => i.elim0, hx⟩, ?_⟩
      rintro ⟨_ | _ | n, k, y⟩ ⟨hy, hyx⟩
      · change ((k : ℤ) : ℝ) = x at hyx
        rw [← hx, Int.cast_inj] at hyx
        subst hyx
        rw [Subsingleton.elim y fun i => i.elim0]
      · have hk := huniq k (y 0) (hy 0).1 (hy 0).2 hyx
        change ((k : ℤ) : ℝ) + y 0 = x at hyx
        rw [hk] at hyx
        linarith [(hy 0).1]
      · exact Empty.elim k
    · have hfl' : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne hfl hx
      refine ⟨⟨1, ⌊x⌋, fun _ => ⟨x - ⌊x⌋, by linarith, by linarith⟩⟩,
        ⟨fun _ => ⟨by simp only; linarith, by simp only; linarith⟩,
          show (⌊x⌋ : ℝ) + (x - ⌊x⌋) = x by ring⟩, ?_⟩
      rintro ⟨_ | _ | n, k, y⟩ ⟨hy, hyx⟩
      · change ((k : ℤ) : ℝ) = x at hyx
        exact absurd (by rw [← hyx, Int.floor_intCast]) hx
      · have hk := huniq k (y 0) (hy 0).1 (hy 0).2 hyx
        change ((k : ℤ) : ℝ) + y 0 = x at hyx
        subst hk
        congr 2
        funext i
        refine Subtype.ext ?_
        change (y i : ℝ) = x - ⌊x⌋
        rw [Fin.fin_one_eq_zero i]
        linarith
      · exact Empty.elim k
  isClosed_of_preimage s hs := by
    have himage : ∀ k : ℤ, IsClosed (s ∩ Set.Icc (k : ℝ) (k + 1)) := fun k => by
      have heq : s ∩ Set.Icc (k : ℝ) (k + 1) = point 1 k '' (point 1 k ⁻¹' s) := by
        rw [Set.image_preimage_eq_inter_range]
        congr 1
        ext t
        refine ⟨fun ht => ⟨fun _ => ⟨t - k, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩, ?_⟩
        · change ((k : ℤ) : ℝ) + (t - k) = t
          ring
        · rintro ⟨y, rfl⟩
          exact ⟨le_add_of_nonneg_right (y 0).2.1, add_le_add le_rfl (y 0).2.2⟩
      rw [heq]
      exact ((hs 1 k).isCompact.image (continuous_point 1 k)).isClosed
    refine isClosed_of_closure_subset fun x hx => ?_
    set f := ⌊x⌋
    have hnhds : Set.Icc ((f : ℝ) - 1) (f + 1) ∈ nhds x :=
      Icc_mem_nhds (by linarith [Int.floor_le x]) (by linarith [Int.lt_floor_add_one x])
    have hcl : IsClosed (s ∩ Set.Icc ((f : ℝ) - 1) (f + 1)) := by
      have h1 := himage (f - 1)
      push_cast at h1
      rw [sub_add_cancel] at h1
      rw [← Set.Icc_union_Icc_eq_Icc (sub_le_self (f : ℝ) zero_le_one) (le_add_of_nonneg_right
        zero_le_one), Set.inter_union_distrib_left]
      exact h1.union (himage f)
    have hmem : x ∈ closure (s ∩ Set.Icc ((f : ℝ) - 1) (f + 1)) :=
      mem_closure_iff_nhds.2 fun t ht => by
        obtain ⟨y, hy, hys⟩ := mem_closure_iff_nhds.1 hx _ (Filter.inter_mem ht hnhds)
        exact ⟨y, hy.1, hys, hy.2⟩
    rw [hcl.closure_eq] at hmem
    exact hmem.1
  finiteDimensional := ⟨1, fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact ⟨fun e => Empty.elim e⟩⟩

end CubeComplex.Line

end
