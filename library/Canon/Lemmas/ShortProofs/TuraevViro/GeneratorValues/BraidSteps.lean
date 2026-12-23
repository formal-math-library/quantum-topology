/-
The steps of the paths in the configuration of a braiding.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidPaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainExists

/-!
# Paths of the braiding step by step

Six paths of `N + 1` steps, three circles read from their marked points and three arcs read from
the outer one, make up a decomposition when every dart is a step or a reversed step, each inner
point has the two darts of its path alone, and the darts at the marked points have the orders of
the arcs of the braiding.  The vertices inside the paths then have chains of erasures.

## Main definitions

* `IsBraidSteps`: the six paths; `pathVertices`: the steps of a path from its inner points,
  from its far end on.

## Main results

* `IsBraidSteps.isBraidPaths`: the first and last darts have the configuration of the braiding.
* `IsBraidSteps.mem_ends_iff`: they are the darts off the inner points.
* `IsBraidSteps.exists_vertexChain`: the chain inside some of the paths.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StringNet

variable {D V E F : Type t} [Finite D] {N : ℕ}

/-- The six paths: `0`, `1`, `2` are the outer, the left and the right circle, `3`, `4`, `5` the
arcs.  The first dart of each and the reverse of the last are at marked points. -/
structure IsBraidSteps (M : CombinatorialMapB D V E F) (p : Fin 6 → Fin (N + 1) → D) : Prop where
  bijective : Function.Bijective fun x : Fin 6 × Fin (N + 1) × Bool =>
    cond x.2.2 (p x.1 x.2.1) (M.flip (p x.1 x.2.1))
  inner : ∀ i (a : Fin N), M.rot (M.flip (p i a.castSucc)) = p i a.succ ∧
    M.rot (p i a.succ) = M.flip (p i a.castSucc)
  rot_outer : M.rot (p 0 0) = p 3 0 ∧ M.rot (p 3 0) = p 4 0 ∧ M.rot (p 4 0) = p 5 0 ∧
    M.rot (p 5 0) = M.flip (p 0 (Fin.last N)) ∧ M.rot (M.flip (p 0 (Fin.last N))) = p 0 0
  rot_left : M.rot (p 1 0) = M.flip (p 4 (Fin.last N)) ∧
    M.rot (M.flip (p 4 (Fin.last N))) = M.flip (p 1 (Fin.last N)) ∧
    M.rot (M.flip (p 1 (Fin.last N))) = p 1 0
  rot_right : M.rot (p 2 0) = M.flip (p 5 (Fin.last N)) ∧
    M.rot (M.flip (p 5 (Fin.last N))) = M.flip (p 3 (Fin.last N)) ∧
    M.rot (M.flip (p 3 (Fin.last N))) = M.flip (p 2 (Fin.last N)) ∧
    M.rot (M.flip (p 2 (Fin.last N))) = p 2 0

/-- The steps of the path `i` that start at its inner points, the last one first. -/
def pathVertices (p : Fin 6 → Fin (N + 1) → D) (i : Fin 6) : List D :=
  (List.finRange N).reverse.map fun a => p i a.succ

namespace IsBraidSteps

variable {M : CombinatorialMapB D V E F} {p : Fin 6 → Fin (N + 1) → D}

/-- The first dart of a path and the reverse of the last are those at marked points. -/
theorem mem_ends_iff (h : IsBraidSteps M p) (x : D) :
    x ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0, M.flip (p 4 (Fin.last N)),
      M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)), M.flip (p 3 (Fin.last N)),
      M.flip (p 2 (Fin.last N))] ↔
    ∀ i, ∀ v ∈ pathVertices p i, x ≠ v ∧ x ≠ M.rot v := by
  have hne : ∀ {i j : Fin 6} {a b : Fin (N + 1)}, p i a ≠ M.flip (p j b) := fun {i j a b} e => by
    have := congrArg (fun z => z.2.2) (h.bijective.1 (a₁ := (i, a, true)) (a₂ := (j, b, false)) e)
    simp at this
  have hp : ∀ {i j : Fin 6} {a b : Fin (N + 1)}, p i a = p j b → a = b := fun {i j a b} e =>
    congrArg (fun z => z.2.1) (h.bijective.1 (a₁ := (i, a, true)) (a₂ := (j, b, true)) e)
  have key : (∀ i, ∀ v ∈ pathVertices p i, x ≠ v ∧ x ≠ M.rot v) ↔
      ∀ i (a : Fin N), x ≠ M.flip (p i a.castSucc) ∧ x ≠ p i a.succ := by
    simp only [pathVertices, List.mem_map, List.mem_reverse, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, (h.inner _ _).2]
    exact forall_congr' fun i => forall_congr' fun a => and_comm
  rw [key]
  constructor
  · intro hx i a
    have h₀ : ∀ j, p j 0 ≠ M.flip (p i a.castSucc) ∧ p j 0 ≠ p i a.succ := fun j =>
      ⟨hne, fun e => Fin.succ_ne_zero a (hp e).symm⟩
    have h₁ : ∀ j, M.flip (p j (Fin.last N)) ≠ M.flip (p i a.castSucc) ∧
        M.flip (p j (Fin.last N)) ≠ p i a.succ := fun j =>
      ⟨fun e => (Fin.castSucc_lt_last a).ne' (hp (M.flip.injective e)), hne.symm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact h₀ _ | exact h₁ _
  · intro hx
    obtain ⟨⟨i, a, s⟩, rfl⟩ := h.bijective.2 x
    cases s with
    | false =>
      rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
      · exact absurd rfl (hx i b).1
      · fin_cases i <;> simp
    | true =>
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
      · fin_cases i <;> simp
      · exact absurd rfl (hx i b).2

/-- The path `i` leads from its first dart to the reverse of its last one, through darts at its
inner points. -/
theorem iterate_flip_rot (h : IsBraidSteps M p) (i : Fin 6) (a : Fin (N + 1)) :
    (⇑(M.flip * M.rot))^[(a : ℕ)] (M.flip (p i 0)) = M.flip (p i a) := by
  induction a using Fin.induction with
  | zero => rfl
  | succ a ih =>
    rw [Fin.val_succ, ← Fin.val_castSucc, Function.iterate_succ_apply', ih,
      Equiv.Perm.mul_apply, (h.inner i a).1]

/-- **The first and last darts have the configuration of the braiding.** -/
theorem isBraidPaths (h : IsBraidSteps M p) :
    IsBraidPaths M (p 0 0) (p 3 0) (p 4 0) (p 5 0) (M.flip (p 0 (Fin.last N))) (p 1 0)
      (M.flip (p 4 (Fin.last N))) (M.flip (p 1 (Fin.last N))) (p 2 0)
      (M.flip (p 5 (Fin.last N))) (M.flip (p 3 (Fin.last N))) (M.flip (p 2 (Fin.last N))) := by
  have hend : ∀ i, IsPathEnd M [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0,
      M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)),
      M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))] (p i 0)
      (M.flip (p i (Fin.last N))) := fun i => by
    refine ⟨N, h.iterate_flip_rot i (Fin.last N), fun m hm hmem => ?_⟩
    have hit := h.iterate_flip_rot i (Fin.castSucc ⟨m, hm⟩)
    rw [Fin.val_castSucc, Fin.val_mk] at hit
    rw [hit] at hmem
    refine ((h.mem_ends_iff _).1 hmem i (p i (⟨m, hm⟩ : Fin N).succ) ?_).2 (h.inner i _).2.symm
    exact List.mem_map_of_mem (List.mem_reverse.2 (List.mem_finRange _))
  refine ⟨h.rot_outer, h.rot_left, h.rot_right, ?_, ⟨hend 0, hend 1, hend 2⟩,
    hend 3, hend 4, hend 5⟩
  have hmap : [((0 : Fin 6), (0 : Fin (N + 1)), true), (3, 0, true), (4, 0, true), (5, 0, true),
      (0, Fin.last N, false), (1, 0, true), (4, Fin.last N, false), (1, Fin.last N, false),
      (2, 0, true), (5, Fin.last N, false), (3, Fin.last N, false), (2, Fin.last N, false)].Nodup :=
    by simp
  exact hmap.map h.bijective.1

/-- Each inner point has valency two. -/
theorem rot_pathVertices (h : IsBraidSteps M p) {i : Fin 6} {v : D}
    (hv : v ∈ pathVertices p i) : M.rot (M.rot v) = v ∧ M.rot v ≠ v := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
  rw [(h.inner i a).2, (h.inner i a).1]
  refine ⟨rfl, fun e => ?_⟩
  have := congrArg (fun z => z.2.2)
    (h.bijective.1 (a₁ := (i, a.castSucc, false)) (a₂ := (i, a.succ, true)) e)
  simp at this

/-- An orientation constant along the paths runs through the inner points. -/
theorem orientation_pathVertices (h : IsBraidSteps M p) {o : Orientation M}
    (ho : ∀ i (a : Fin N), o.1 (p i a.succ) = o.1 (p i a.castSucc)) {i : Fin 6} {v : D}
    (hv : v ∈ pathVertices p i) : o.1 (M.rot v) = !o.1 v := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
  rw [(h.inner i a).2, o.2, ho]

/-- The inner points of some of the paths are different. -/
theorem nodup_vertices (h : IsBraidSteps M p) {is : List (Fin 6)} (his : is.Nodup) :
    ((is.flatMap (pathVertices p)).map M.vert).Nodup := by
  have hne : ∀ i (a : Fin N) j (b : Fin (N + 1)), M.flip (p i a.castSucc) ≠ p j b :=
    fun i a j b e => by
      have := congrArg (fun z => z.2.2)
        (h.bijective.1 (a₁ := (i, a.castSucc, false)) (a₂ := (j, b, true)) e)
      simp at this
  have hL : is.flatMap (pathVertices p) = (is.flatMap fun i => (List.finRange N).reverse.map
      fun a => (i, a)).map fun x => p x.1 x.2.succ := by
    simp only [List.map_flatMap, List.map_map, Function.comp_def]
    rfl
  rw [hL, List.map_map]
  refine List.Nodup.map_on (fun x _ y _ e => ?_) ?_
  · obtain ⟨n, hn⟩ := ((M.vert_eq_iff _ _).1 e).exists_nat_pow_eq
    have hcl := mem_of_sameCycle (π := M.rot)
      (S := ({M.flip (p x.1 x.2.castSucc), p x.1 x.2.succ} : Set D))
      (by rintro z (rfl | rfl) <;> simp [(h.inner x.1 x.2).1, (h.inner x.1 x.2).2])
      (y := p y.1 y.2.succ) ⟨(n : ℤ), by rw [zpow_natCast]; exact hn⟩ (by simp)
    rcases hcl with e | e
    · exact absurd e.symm (hne _ _ _ _)
    · have := h.bijective.1 (a₁ := (y.1, y.2.succ, true)) (a₂ := (x.1, x.2.succ, true)) e
      simp only [Prod.mk.injEq, Fin.succ_inj, and_true] at this
      exact Prod.ext this.1.symm this.2.symm
  · refine List.nodup_flatMap.2 ⟨fun i _ => (List.nodup_reverse.2 (List.nodup_finRange N)).map
      fun a b e => (Prod.ext_iff.1 e).2, his.imp fun {i j} hij => ?_⟩
    intro x hx hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, -, e⟩ := List.mem_map.1 hy
    exact hij (congrArg Prod.fst e).symm

/-- Reversing a step from an inner point leads to an end or to the inner point before it. -/
theorem pathVertices_reached (h : IsBraidSteps M p) {is : List (Fin 6)}
    {l : List D} {v : D} {r : List D} (e : is.flatMap (pathVertices p) = l ++ v :: r) :
    M.flip v ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0,
      M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)),
      M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))] ∨
        ∃ w ∈ l, M.flip v = M.rot w := by
  induction is generalizing l v r with
  | nil => simp at e
  | cons i is ih =>
    rw [List.flatMap_cons] at e
    rcases List.append_eq_append_iff.1 e with ⟨c, rfl, hc⟩ | ⟨c, he, hc⟩
    · exact (ih hc).imp_right fun ⟨w, hw, e⟩ => ⟨w, List.mem_append_right _ hw, e⟩
    rcases c with _ | ⟨x, c⟩
    · rw [List.append_nil] at he
      exact (ih (l := []) (List.nil_append _ ▸ hc.symm)).imp_right fun ⟨w, hw, _⟩ =>
        absurd hw List.not_mem_nil
    obtain ⟨rfl, rfl⟩ := List.cons.inj hc
    obtain ⟨a₀, r₀, hl, rfl, hr⟩ := List.map_eq_append_iff.1 he
    obtain ⟨z, b₀, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr
    rcases Fin.eq_castSucc_or_eq_last z.succ with ⟨y, hy⟩ | hy
    · refine Or.inr ⟨p i y.succ, List.mem_map_of_mem ?_, by rw [(h.inner i y).2, hy]⟩
      have hzy : z < y := by
        have := congrArg Fin.val hy
        simp only [Fin.val_succ, Fin.val_castSucc] at this
        exact Fin.lt_def.2 (by omega)
      have hs : (List.finRange N).reverse.Pairwise (· > ·) :=
        List.pairwise_reverse.2 (List.pairwise_lt_finRange N)
      have hy' : y ∈ a₀ ++ z :: b₀ := hl ▸ List.mem_reverse.2 (List.mem_finRange y)
      rw [hl, List.pairwise_append] at hs
      rcases List.mem_append.1 hy' with h' | h'
      · exact h'
      · rcases List.mem_cons.1 h' with rfl | h'
        · exact absurd hzy (lt_irrefl _)
        · exact absurd hzy ((List.pairwise_cons.1 hs.2.1).1 _ h').not_gt
    · left
      rw [hy]
      fin_cases i <;> simp

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- **The chain inside some of the paths.** -/
theorem exists_vertexChain (h : IsBraidSteps M p) {o : Orientation M} {base : F → D}
    (ho : ∀ i (a : Fin N), o.1 (p i a.succ) = o.1 (p i a.castSucc))
    (hb : ∀ f, M.face (base f) = f)
    (hbS : ∀ f, base f ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0,
      M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)),
      M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))])
    (Z : F → Option (Center C)) {is : List (Fin 6)} (his : is.Nodup) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (o' : Orientation M') (base' : F' → D') (Z' : F' → Option (Center C)) (ι : D' → D)
      (T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'),
      VertexChain k M o base Z M' o' base' Z' ι (is.flatMap (pathVertices p)) T :=
  ShortProofs.TuraevViroExtended.exists_vertexChain k M o base hb Z _
    (fun v hv => by
      obtain ⟨i, -, hv⟩ := List.mem_flatMap.1 hv
      exact ⟨(h.rot_pathVertices hv).1, (h.rot_pathVertices hv).2,
        h.orientation_pathVertices ho hv⟩)
    (h.nodup_vertices his)
    (fun f v hv => by
      obtain ⟨i, -, hv⟩ := List.mem_flatMap.1 hv
      exact (h.mem_ends_iff _).1 (hbS f) i v hv)
    fun _ _ _ e => (h.pathVertices_reached e).imp_left fun hS w hw => by
      obtain ⟨i, -, hw⟩ := List.mem_flatMap.1 hw
      exact (h.mem_ends_iff _).1 hS i w hw

end IsBraidSteps

end ShortProofs.TuraevViroExtended
