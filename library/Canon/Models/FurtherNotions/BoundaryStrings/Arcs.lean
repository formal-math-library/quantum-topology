/-
Arcs of regular curves as paths of strings.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathTensor
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.OpenString
import Canon.FurtherNotions.BoundaryStrings.StringPath

/-!
# Arcs of regular curves as paths of strings

The strings `FurtherNotions.WalkerWang.SurfaceString` run along a curve that passes no edge twice. So
they are laid along paths, with the same operators.

## Main definitions

* `FurtherNotions.BoundaryStrings.arc`: the path of such a string.

## Main results

* `FurtherNotions.BoundaryStrings.op_arc`: its operators.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.BoundaryStrings

open CombinatorialMapB LatticeConjectures FurtherNotions.WalkerWang Function

universe u

/-- The iterates of a function up to the first one that is `y`. -/
theorem takeWhile_iterate_append {α : Type*} [DecidableEq α] (f : α → α) {y : α} :
    ∀ (n : ℕ) (x : α), y ∈ List.iterate f x n →
      ((List.iterate f x n).takeWhile fun z => z ≠ y) ++ [y] = List.iterate f x
        (((List.iterate f x n).takeWhile fun z => z ≠ y).length + 1)
  | 0, _, h => absurd h List.not_mem_nil
  | n + 1, x, h => by
    by_cases hx : x = y
    · simp [List.iterate, hx]
    · have h' := takeWhile_iterate_append f n (f x)
        ((List.mem_cons.1 h).resolve_left (Ne.symm hx))
      rw [List.iterate, List.takeWhile_cons_of_pos (by simpa using hx), List.cons_append, h',
        List.length_cons]
      rfl

/-- The points of a closed curve after the first one up to the first that is `y`. -/
theorem takeWhile_tail_append {α : Type*} [DecidableEq α] {f : α → α} {x y : α}
    (h : y ∈ List.iterate f x (minimalPeriod f x)) :
    ((List.iterate f x (minimalPeriod f x)).tail.takeWhile fun z => z ≠ y) ++ [y] =
      List.iterate f (f x) (((List.iterate f x (minimalPeriod f x)).tail.takeWhile
        fun z => z ≠ y).length + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, minimalPeriod f x = n + 1 := by
    rcases h' : minimalPeriod f x with _ | n
    · rw [h'] at h
      exact absurd h List.not_mem_nil
    · exact ⟨n, rfl⟩
  have hper : f^[n] (f x) = x := by
    rw [← iterate_succ_apply, Nat.succ_eq_add_one, ← hn]
    exact iterate_minimalPeriod
  rw [hn] at h ⊢
  rw [List.iterate, List.tail_cons]
  by_cases hy : y ∈ List.iterate f (f x) n
  · exact takeWhile_iterate_append f n _ hy
  · obtain rfl : y = x := (List.mem_cons.1 h).resolve_right hy
    rw [List.takeWhile_eq_self_iff.2 fun z hz => by
      simpa using fun e : z = y => hy (e ▸ hz), List.length_iterate, List.iterate_add, hper]
    rfl

/-- Sums over junctions outside or inside the sums over states. -/
theorem sum_junctions_comm {J X R : Type*} [Fintype J] [DecidableEq J] [Fintype X]
    [AddCommMonoid R] (closed p : Prop) [Decidable closed] [Decidable p] (q : X → X → Prop)
    [∀ x y, Decidable (q x y)] (t : J → J → X → X → R) :
    (if closed then ∑ j, (if p then ∑ x, ∑ y, if q x y then t j j x y else 0 else 0)
      else ∑ j', ∑ j, if p then ∑ x, ∑ y, if q x y then t j' j x y else 0 else 0) =
      if p then ∑ x, ∑ y, if q x y then ∑ j', ∑ j, if closed → j' = j then t j' j x y else 0 else 0
      else 0 := by
  by_cases hp : p
  · simp only [hp, if_true]
    by_cases hc : closed
    · simp only [hc, if_true, forall_const, Finset.sum_ite_eq, Finset.mem_univ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      exacts [rfl, Finset.sum_const_zero]
    · simp only [hc, if_false, false_imp_iff, if_true]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset J)) (t := (Finset.univ : Finset X))]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      exacts [rfl, by simp]
  · simp [hp]

/-- Sums of operators given by matrices. -/
theorem toEuclideanCLM_ite {J N : Type*} [Fintype J] [Fintype N] [DecidableEq N] (closed : Prop)
    [Decidable closed] (O : J → J → EuclideanSpace ℂ N →L[ℂ] EuclideanSpace ℂ N)
    (A : J → J → N → N → ℂ)
    (h : ∀ j' j, O j' j = Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of (A j' j))) :
    (if closed then ∑ j, O j j else ∑ j', ∑ j, O j' j) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c' c =>
        if closed then ∑ j, A j j c' c else ∑ j', ∑ j, A j' j c' c) := by
  simp_rw [h, ← map_sum]
  split_ifs with h <;> refine congrArg _ (Matrix.ext fun c' c => ?_) <;> simp [Matrix.sum_apply]

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P}

/-- The points of a string are on its curve. -/
theorem mem_loop_of_mem_points {C : SurfaceString L} {x : Γ.SidePoint C.curves.mid C.curves.corner}
    (hx : x ∈ C.points) : x ∈ C.curves.loop none := by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact C.curves.mem_loop_iff_iterate.2 ⟨0, rfl⟩
  · exact List.mem_of_mem_tail ((List.takeWhile_sublist _).subset hx)

/-- A string passes no point twice. -/
theorem nodup_points (C : SurfaceString L) : C.points.Nodup := by
  have hn := C.curves.nodup_loop none
  obtain ⟨l, hl⟩ : ∃ l, C.curves.loop none = C.curves.start none :: l := by
    have h := C.stop_mem
    rw [PlaquetteCurves.loop] at h ⊢
    generalize minimalPeriod C.curves.next (C.curves.start none) = n at h
    rcases n with _ | n
    · exact absurd h List.not_mem_nil
    · exact ⟨_, rfl⟩
  rw [SurfaceString.points]
  rw [hl] at hn ⊢
  exact hn.sublist ((List.takeWhile_sublist _).cons_cons _)

/-- An open string passes neither its source nor its target. -/
theorem notMem_vertices {C : SurfaceString L} (hC : C.stop ≠ C.curves.start none) :
    C.source ∉ C.vertices ∧ C.target ∉ C.vertices := by
  obtain ⟨m, hm0, hm, h⟩ := C.exists_entryPoint_eq_stop hC
  rw [SurfaceString.vertices_eq hC hm h, C.source_eq, C.target_eq, ← h]
  exact ⟨vert_flip_start_notMem hm, vert_entryPoint_notMem hm⟩

/-- The points of a string and the point after them are successive points of its curve. -/
theorem cons_takeWhile_append (C : SurfaceString L) :
    C.curves.start none :: ((C.curves.loop none).tail.takeWhile (fun x => x ≠ C.stop) ++ [C.stop]) =
      List.iterate C.curves.next (C.curves.start none)
        (((C.curves.loop none).tail.takeWhile fun x => x ≠ C.stop).length + 2) :=
  congrArg _ (takeWhile_tail_append C.stop_mem)

/-- The path of a string that is an arc of a regular curve. -/
noncomputable def arc (C : SurfaceString L) : StringPath C.curves where
  start := C.curves.start none
  inner := (C.curves.loop none).tail.takeWhile fun x => x ≠ C.stop
  stop := C.stop
  source := C.source
  target := C.target
  ends_mid := ⟨C.curves.start_mid none, C.stop_mid⟩
  source_eq := C.source_eq
  target_eq := C.target_eq
  isChain := by
    rw [cons_takeWhile_append, List.isChain_iff_getElem]
    intro i hi
    left
    rw [List.getElem_iterate, List.getElem_iterate, iterate_succ_apply']
  once := (nodup_points C).pairwise_of_forall_ne fun x hx y hy hne hx0 hy0 he =>
    hne (C.once none x (mem_loop_of_mem_points hx) y (mem_loop_of_mem_points hy) hx0 hy0 he)
  closed_or_open := by
    refine or_iff_not_imp_left.2 fun hC x hx => ⟨fun hx0 he => ?_, fun hv => ?_, fun hv => ?_⟩
    · obtain rfl := C.once none x (mem_loop_of_mem_points hx) _ C.stop_mem hx0 C.stop_mid he
      rcases List.mem_cons.1 hx with h | h
      · exact hC h
      · simpa using List.mem_takeWhile_imp h
    · exact (notMem_vertices hC).1 (List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, hv⟩))
    · exact (notMem_vertices hC).2 (List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, hv⟩))

/-- The operators of the path are those of the string. -/
theorem op_arc {M : Type u} [Fintype M] [DecidableEq M] [Fintype V] [Fintype E] [DecidableEq E]
    (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})
    (C : SurfaceString L) (s : M) : (arc C).op T B b s = C.op T B b s := by
  let A (ψ' ψ : Σ a b c, T.V a b c) (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) : ℂ :=
    if (∀ e, (∀ x ∈ C.stop :: C.points, x.2.1 = false → Γ.edge x.1 ≠ e) →
          T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
        ∀ v, v ∉ C.vertices → c' (Sum.inr v) = c (Sum.inr v) then
      ∑ X' : C.vertices → Σ a b c, T.V a b c, ∑ X : C.vertices → Σ a b c, T.V a b c,
        if ∀ (w : C.vertices) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
            T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w) then
          (((C.points.flatMap fun x => C.curves.chordSteps b x (C.curves.chord x)).map
            (C.stepMatrix T B b s)).reverse).prod (X', ψ') (X, ψ)
        else 0
    else 0
  have h1 : ∀ ψ' ψ, (arc C).layOp T B b s ψ' ψ =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of (A ψ' ψ)) := fun _ _ => rfl
  rw [StringPath.op_eq_sum_layOp, toEuclideanCLM_ite _ _ _ h1]
  refine congrArg _ (Matrix.ext fun c' c => ?_)
  exact sum_junctions_comm (C.stop = C.curves.start none) _ _ _

end FurtherNotions.BoundaryStrings
