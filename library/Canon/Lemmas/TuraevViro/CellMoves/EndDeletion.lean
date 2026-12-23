/-
The surfaces outside of a complex of 3-cells when a cell on the boundary is removed.
-/
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.StringNet.Mirror
import Canon.Lemmas.TuraevViro.CellMoves.Deletion

/-!
# Removing cells on the boundary

When an edge or a vertex on the boundary of a complex of 3-cells is removed, then it is removed from
the surface outside, and the other way round.

## Main definitions

* `TuraevViro.DartComplex.IsEnd`: a combinatorial map is a part of the surface outside.
-/

namespace TuraevViro.DartComplex

open Function Equiv CombinatorialMapB

variable {X X' D V E F D' V' E' F' : Type} [Finite D] [Finite D']

/-- The map `N` is a part of the surface outside of the complex `A`, and its darts are those outside
by `q`. -/
structure IsEnd (A : DartComplex X) (N : CombinatorialMapB D V E F) (q : D → X) : Prop where
  injective : Injective q
  mem_outer : ∀ y, q y ∈ A.outer
  flip_apply : ∀ y, q (N.flip y) = A.flip (q y)
  rot_apply : ∀ y, q (N.rot y) = A.rot (q y)

variable {A : DartComplex X} {A' : DartComplex X'} {ι : X' → X} {d : X}
  {N : CombinatorialMapB D V E F} {N' : CombinatorialMapB D' V' E' F'} {q : D → X} {q' : D' → X'}

/-- A closed part of the surface outside is a map. -/
theorem exists_isEnd [Finite X] {R : Set X} (hR : R ⊆ A.outer) (hf : ∀ x ∈ R, A.flip x ∈ R)
    (hr : ∀ x ∈ R, A.rot x ∈ R) :
    ∃ (V E F : Type) (N : CombinatorialMapB R V E F), A.IsEnd N Subtype.val := by
  have hf' : ∀ x, A.flip x ∈ R ↔ x ∈ R := fun x =>
    ⟨fun hx => A.flip_flip x ▸ hf _ hx, hf x⟩
  have hr' : ∀ x, A.rot x ∈ R ↔ x ∈ R := fun x =>
    ⟨fun hx => A.rot.symm_apply_apply x ▸ Perm.perm_symm_on_of_perm_on_finite hr hx, hr x⟩
  obtain ⟨V, E, F, N, h₁, h₂⟩ := exists_map_of_perms (A.rot.subtypePerm hr')
    (A.flip.subtypePerm hf') (fun x => Subtype.ext (A.flip_flip x.1))
    fun x hx => A.flip_ne x.1 (congrArg Subtype.val hx)
  exact ⟨V, E, F, N, Subtype.val_injective, fun y => hR y.2, fun y => by rw [h₂]; rfl,
    fun y => by rw [h₁]; rfl⟩

namespace IsEnd

variable (h : A.IsEnd N q)
include h

theorem vertex_eq {y z : D} (hyz : N.vert y = N.vert z) : A.vertex (q y) = A.vertex (q z) :=
  apply_eq_of_sameCycle (g := fun y => A.vertex (q y)) (fun y => by rw [h.rot_apply, A.vertex_rot])
    ((N.vert_eq_iff y z).1 hyz)

theorem step_apply (y : D) : q ((N.rot⁻¹ * N.flip) y) = A.step (q y) :=
  A.rot.injective (by rw [← h.rot_apply, Perm.mul_apply, Perm.inv_def, N.rot.apply_symm_apply,
    h.flip_apply, A.rot_step])

theorem sameCycle_of_face_eq {y z : D} (hyz : N.face y = N.face z) :
    A.step.SameCycle (q y) (q z) :=
  sameCycle_map (p := fun _ => True) (fun _ => .rfl) (fun y _ => by
    rw [h.step_apply, Perm.sameCycle_apply_right]) ((N.face_eq_iff y z).1 hyz) trivial

theorem flip_mem_range_iff (x : X) : A.flip x ∈ Set.range q ↔ x ∈ Set.range q :=
  apply_mem_range_iff h.flip_apply x

theorem rot_mem_range_iff (x : X) : A.rot x ∈ Set.range q ↔ x ∈ Set.range q :=
  apply_mem_range_iff h.rot_apply x

theorem step_mem_range_iff (x : X) : A.step x ∈ Set.range q ↔ x ∈ Set.range q := by
  rw [← h.rot_mem_range_iff, A.rot_step, h.flip_mem_range_iff]

end IsEnd

namespace IsEdgeDeletion

variable (h : A.IsEdgeDeletion A' ι d) (hd : d ∈ A.outer)
include h hd

theorem eq_or_eq_of_mem_outer {x : X} (hx : x ∈ A.outer) (hx' : x ∉ Set.range ι) :
    x = d ∨ x = A.flip d := by
  have h₁ := A.glue_notMem d hd
  rcases (h.notMem_range_iff x).1 hx' with rfl | rfl | rfl | rfl
  exacts [.inl rfl, .inr rfl, absurd hx h₁, absurd ((A.flip_mem_iff _).1 hx) h₁]

/-- An edge that is removed on the boundary is removed from the surface outside. -/
theorem isEdgeErasure (hN : A.IsEnd N q) (hN' : A'.IsEnd N' q') {κ : D' → D}
    (hκ : ∀ y, q (κ y) = ι (q' y)) {e : D} (he : q e = d)
    (hr : ∀ y, q y ∈ Set.range ι → y ∈ Set.range κ) : N.IsEdgeErasure N' κ e := by
  have hd' : d ∉ Set.range ι := (h.notMem_range_iff d).2 (.inl rfl)
  have hfd : A.flip d ∉ Set.range ι := (h.notMem_range_iff _).2 (.inr (.inl rfl))
  have key : ∀ y, q y ∉ Set.range ι → y = e ∨ y = N.flip e := fun y hy =>
    (h.eq_or_eq_of_mem_outer hd (hN.mem_outer y) hy).imp (fun hy => hN.injective (hy.trans he.symm))
      fun hy => hN.injective (by rw [hy, hN.flip_apply, he])
  refine ⟨fun hv => h.vertex_ne ?_, fun hf => h.not_sameCycle_flip ?_, fun y z hyz => ?_, ?_,
    fun y => ?_, fun y => ?_⟩
  · rw [← he, ← hN.flip_apply, hN.vertex_eq hv]
  · rw [← he, ← hN.flip_apply]
    exact hN.sameCycle_of_face_eq hf
  · exact hN'.injective (h.injective (by rw [← hκ, ← hκ, hyz]))
  · ext y
    constructor
    · rintro ⟨y, rfl⟩ (hy | hy)
      · exact hd' ⟨q' y, by rw [← hκ, hy, he]⟩
      · exact hfd ⟨q' y, by rw [← hκ, Set.mem_singleton_iff.1 hy, hN.flip_apply, he]⟩
    · exact fun hy => hr y (by_contra fun hy' => hy (key y hy'))
  · exact hN.injective (by rw [hκ, hN'.flip_apply, h.flip_apply, hN.flip_apply, hκ])
  · by_cases hy : A.rot (ι (q' y)) ∈ Set.range ι
    · exact ⟨0, hN.injective (by rw [hκ, hN'.rot_apply, h.rot_apply _ hy, iterate_one, hN.rot_apply,
        hκ]), fun m hm => absurd hm m.not_lt_zero⟩
    · refine ⟨1, hN.injective (by rw [hκ, hN'.rot_apply, h.rot_apply_of_notMem _ hy,
        iterate_succ_apply', iterate_one, hN.rot_apply, hN.rot_apply, hκ]), fun m hm => ?_⟩
      obtain rfl : m = 0 := by omega
      exact key _ (by rwa [iterate_one, hN.rot_apply, hκ])

omit hd in
/-- The 2-cells on both sides of the removed edge become one. -/
theorem rot_flip_mem [Finite X] (hN' : A'.IsEnd N' q') (h₁ : A.rot d ∈ Set.range (ι ∘ q')) :
    A.rot (A.flip d) ∈ Set.range (ι ∘ q') := by
  have hrot {z : X'} (hz : z ∈ Set.range q') : A.flip (ι z) ∈ Set.range (ι ∘ q') := by
    obtain ⟨y, rfl⟩ := hz
    exact ⟨N'.flip y, (congrArg ι (hN'.flip_apply y)).trans (h.flip_apply _)⟩
  have hd' : d ∉ Set.range ι := (h.notMem_range_iff d).2 (.inl rfl)
  -- the sides before `d` and before `A.flip d`
  obtain ⟨y₁, h₁⟩ := h₁
  have h₁' : A.step (ι (q' (N'.flip y₁))) = d := A.rot.injective (by
    rw [A.rot_step, hN'.flip_apply, h.flip_apply, A.flip_flip]
    exact h₁)
  have key : ∀ n : ℕ, (A.step ^ n) (A.flip d) = A.flip d ∨
      (A.step ^ n) (A.flip d) ∈ Set.range (ι ∘ q') := fun n => by
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with ih | ⟨z, ih⟩
      · rw [ih]
        refine .inr ⟨(N'.rot⁻¹ * N'.flip) (N'.flip y₁), (congrArg ι (hN'.step_apply _)).trans ?_⟩
        rw [h.step_apply_of_notMem _ (by rwa [h₁']), h₁']
      · rw [← ih]
        by_cases hs : A.step (ι (q' z)) ∈ Set.range ι
        · exact .inr ⟨(N'.rot⁻¹ * N'.flip) z, (congrArg ι (hN'.step_apply z)).trans
            (h.step_apply _ hs)⟩
        · refine .inl (h.eq_of_sameCycle (.inr (.inl rfl)) ((h.notMem_range_iff _).1 hs) ?_)
          rw [comp_apply] at ih
          rw [comp_apply, Perm.sameCycle_apply_right, ih]
          exact ⟨n, by rw [zpow_natCast]⟩
  obtain ⟨x, hx⟩ := A.step.surjective (A.flip d)
  obtain ⟨n, -, hn⟩ := (Perm.sameCycle_apply_right.1 (hx.symm ▸ Perm.SameCycle.refl A.step _) :
    A.step.SameCycle (A.flip d) x).exists_pow_eq'
  rcases hn ▸ key n with hn | ⟨y, hn⟩
  · rw [hn] at hx
    exact absurd hx (h.step_ne (.inr (.inl rfl))).2.1
  · rw [← hx, A.rot_step, ← hn]
    exact hrot ⟨y, rfl⟩

/-- An edge that is added on the boundary is added to the surface outside. -/
theorem exists_finer [Finite X] (hN' : A'.IsEnd N' q') (h₁ : A.rot d ∈ Set.range (ι ∘ q')) :
    ∃ (D V E F : Type) (_ : Finite D) (N : CombinatorialMapB D V E F) (κ : D' → D) (e : D)
      (q : D → X), N.IsEdgeErasure N' κ e ∧ A.IsEnd N q ∧ q e = d ∧ (∀ y, q (κ y) = ι (q' y)) ∧
        ∀ y, q y ∈ Set.range ι → y ∈ Set.range κ := by
  let R : Set X := {x | x ∈ Set.range (ι ∘ q') ∨ x = d ∨ x = A.flip d}
  have hR : R ⊆ A.outer := by
    rintro x (⟨y, rfl⟩ | rfl | rfl)
    exacts [(h.mem_outer_iff _).2 (hN'.mem_outer y), hd, (A.flip_mem_iff d).2 hd]
  have hf : ∀ x ∈ R, A.flip x ∈ R := by
    rintro x (⟨y, rfl⟩ | rfl | rfl)
    exacts [.inl ⟨N'.flip y, (congrArg ι (hN'.flip_apply y)).trans (h.flip_apply _)⟩,
      .inr (.inr rfl), .inr (.inl (A.flip_flip d))]
  have hr : ∀ x ∈ R, A.rot x ∈ R := by
    rintro x (⟨y, rfl⟩ | rfl | rfl)
    · by_cases hx : A.rot (ι (q' y)) ∈ Set.range ι
      · exact .inl ⟨N'.rot y, (congrArg ι (hN'.rot_apply y)).trans (h.rot_apply _ hx)⟩
      · exact .inr (h.eq_or_eq_of_mem_outer hd ((A.rot_mem_outer_iff _).2
          ((h.mem_outer_iff _).2 (hN'.mem_outer y))) hx)
    exacts [.inl h₁, .inl (h.rot_flip_mem hN' h₁)]
  obtain ⟨V, E, F, N, hN⟩ := A.exists_isEnd hR hf hr
  let κ : D' → R := fun y => ⟨ι (q' y), .inl ⟨y, rfl⟩⟩
  have hκ : ∀ x : R, x.1 ∈ Set.range ι → x ∈ Set.range κ := by
    rintro ⟨x, ⟨y, rfl⟩ | rfl | rfl⟩ hx
    exacts [⟨y, rfl⟩, absurd hx ((h.notMem_range_iff _).2 (.inl rfl)),
      absurd hx ((h.notMem_range_iff _).2 (.inr (.inl rfl)))]
  exact ⟨R, V, E, F, inferInstance, N, κ, ⟨d, .inr (.inl rfl)⟩, Subtype.val,
    h.isEdgeErasure hd hN hN' (fun _ => rfl) rfl hκ, hN, rfl, fun _ => rfl, hκ⟩

/-- An edge that is removed on the boundary can be removed from the surface outside. -/
theorem exists_coarser [Finite X'] (hN : A.IsEnd N q) {e : D} (he : q e = d) :
    ∃ (D' V' E' F' : Type) (_ : Finite D') (N' : CombinatorialMapB D' V' E' F') (κ : D' → D)
      (q' : D' → X'), N.IsEdgeErasure N' κ e ∧ A'.IsEnd N' q' ∧ (∀ y, q (κ y) = ι (q' y)) ∧
        ∀ y, q y ∈ Set.range ι → y ∈ Set.range κ := by
  have hr : ∀ x, ι x ∈ Set.range q → ι (A'.rot x) ∈ Set.range q := fun x hx => by
    by_cases hx' : A.rot (ι x) ∈ Set.range ι
    · rwa [h.rot_apply x hx', hN.rot_mem_range_iff]
    · rwa [h.rot_apply_of_notMem x hx', hN.rot_mem_range_iff, hN.rot_mem_range_iff]
  obtain ⟨V, E, F, N', hN'⟩ := A'.exists_isEnd (R := ι ⁻¹' Set.range q) (fun x ⟨y, hy⟩ =>
    (h.mem_outer_iff x).1 (hy ▸ hN.mem_outer y)) (fun x hx => by
      rwa [Set.mem_preimage, h.flip_apply, hN.flip_mem_range_iff]) hr
  choose κ hκ using fun y : ι ⁻¹' Set.range q => y.2
  have hκ' : ∀ y, q y ∈ Set.range ι → y ∈ Set.range κ := fun y ⟨x, hx⟩ =>
    ⟨⟨x, y, hx.symm⟩, hN.injective ((hκ _).trans hx)⟩
  exact ⟨_, V, E, F, inferInstance, N', κ, Subtype.val, h.isEdgeErasure hd hN hN' hκ he hκ', hN',
    hκ, hκ'⟩

/-- The other part of the surface outside stays. -/
theorem isEnd_comp (hN' : A'.IsEnd N' q') (h₁ : A.rot d ∉ Set.range (ι ∘ q'))
    (h₂ : A.rot (A.flip d) ∉ Set.range (ι ∘ q')) : A.IsEnd N' (ι ∘ q') where
  injective := h.injective.comp hN'.injective
  mem_outer y := (h.mem_outer_iff _).2 (hN'.mem_outer y)
  flip_apply y := (congrArg ι (hN'.flip_apply y)).trans (h.flip_apply _)
  rot_apply y := by
    refine (congrArg ι (hN'.rot_apply y)).trans (h.rot_apply _ (by_contra fun hy => ?_))
    have hy' : A.rot (A.rot (ι (q' y))) ∈ Set.range (ι ∘ q') :=
      ⟨N'.rot y, (congrArg ι (hN'.rot_apply y)).trans (h.rot_apply_of_notMem _ hy)⟩
    rcases h.eq_or_eq_of_mem_outer hd ((A.rot_mem_outer_iff _).2
      ((h.mem_outer_iff _).2 (hN'.mem_outer y))) hy with e | e <;> rw [e] at hy'
    exacts [h₁ hy', h₂ hy']

theorem exists_isEnd (hN : A.IsEnd N q) (hd' : d ∉ Set.range q) :
    ∃ q' : D → X', A'.IsEnd N q' ∧ ι ∘ q' = q := by
  have hq : ∀ y, ∃ x, ι x = q y := fun y => by_contra fun hy => by
    rcases h.eq_or_eq_of_mem_outer hd (hN.mem_outer y) hy with e | e
    · exact hd' ⟨y, e⟩
    · exact hd' ((hN.flip_mem_range_iff d).1 ⟨y, e⟩)
  choose q' hq' using hq
  refine ⟨q', ⟨fun y z hyz => hN.injective (by rw [← hq', ← hq', hyz]),
    fun y => (h.mem_outer_iff _).1 (hq' y ▸ hN.mem_outer y), fun y => h.injective ?_,
    fun y => h.injective ?_⟩, funext hq'⟩
  · rw [hq', hN.flip_apply, h.flip_apply, hq']
  · rw [hq', hN.rot_apply, h.rot_apply _ (by rw [hq', ← hN.rot_apply, ← hq']; exact ⟨_, rfl⟩), hq']

end IsEdgeDeletion

namespace IsVertexDeletion

variable [Finite X] (h : A.IsVertexDeletion A' ι d) (hA : A.IsManifold) (hd : d ∈ A.outer)
include h hA hd

theorem eq_or_eq_of_mem_outer {x : X} (hx : x ∈ A.outer) (hx' : x ∉ Set.range ι) :
    x = d ∨ x = A.rot d := by
  rw [h.mem_range_iff, not_not] at hx'
  have hd' : d ∉ Set.range ι := fun hd' => (h.mem_range_iff d).1 hd' rfl
  refine (eq_of_sameCycle (o := fun x => x = d ∨ x = A.rot d) (fun x => propext ⟨?_, ?_⟩)
    (hA.sameCycle d hd x hx hx'.symm)).mp (.inl rfl)
  · rintro (hx | hx)
    · exact .inr (A.rot.injective (hx.trans (h.rot_rot d hd').symm))
    · exact .inl (A.rot.injective hx)
  · rintro (rfl | rfl)
    exacts [.inr rfl, .inl (h.rot_rot _ hd')]

/-- A vertex that is removed on the boundary is removed from the surface outside. -/
theorem isVertexErasure (hN : A.IsEnd N q) (hN' : A'.IsEnd N' q') {κ : D' → D}
    (hκ : ∀ y, q (κ y) = ι (q' y)) {e : D} (he : q e = d)
    (hr : ∀ y, q y ∈ Set.range ι → y ∈ Set.range κ) : N.IsVertexErasure N' κ e := by
  have hd' : d ∉ Set.range ι := fun hd' => (h.mem_range_iff d).1 hd' rfl
  have hrd : A.rot d ∉ Set.range ι := fun hd' => (h.mem_range_iff _).1 hd' (A.vertex_rot d)
  have key : ∀ y, q y ∉ Set.range ι → y = e ∨ y = N.rot e := fun y hy =>
    (h.eq_or_eq_of_mem_outer hA hd (hN.mem_outer y) hy).imp
      (fun hy => hN.injective (hy.trans he.symm))
      fun hy => hN.injective (by rw [hy, hN.rot_apply, he])
  refine ⟨hN.injective ?_, fun e' => h.rot_ne hd' ?_, fun e' => hrd ?_, fun y z hyz => ?_, ?_,
    fun y => ?_, fun y hy hy' => ?_, fun y hy => ?_⟩
  · rw [hN.rot_apply, hN.rot_apply, he, h.rot_rot d hd']
  · rw [← he, ← hN.rot_apply, e']
  · rw [← he, ← hN.rot_apply, e', hN.flip_apply, he]
    exact h.flip_mem d hd'
  · exact hN'.injective (h.injective (by rw [← hκ, ← hκ, hyz]))
  · ext y
    constructor
    · rintro ⟨y, rfl⟩ (hy | hy)
      · exact hd' ⟨q' y, by rw [← hκ, hy, he]⟩
      · exact hrd ⟨q' y, by rw [← hκ, Set.mem_singleton_iff.1 hy, hN.rot_apply, he]⟩
    · exact fun hy => hr y (by_contra fun hy' => hy (key y hy'))
  · exact hN.injective (by rw [hκ, hN'.rot_apply, h.rot_apply, hN.rot_apply, hκ])
  · refine hN.injective ?_
    rw [hκ, hN'.flip_apply, hN.flip_apply, hκ, h.flip_apply]
    by_contra hy₁
    rw [← hκ, ← hN.flip_apply] at hy₁
    rcases key _ hy₁ with e' | e'
    · exact hy (by rw [← e', N.flip_flip])
    · exact hy' (by rw [← e', N.flip_flip])
  · have hy' : A.flip (ι (q' y)) = d := by rw [← hκ, hy, hN.flip_apply, A.flip_flip, he]
    refine hN.injective ?_
    rw [hκ, hN'.flip_apply, h.flip_apply_eq (hy'.symm ▸ hd'), hy', hN.flip_apply, hN.rot_apply, he]

omit [Finite X] hA hd in
/-- The removed vertex lies on one edge. -/
theorem flip_rot_mem (hN' : A'.IsEnd N' q') (h₁ : A.flip d ∈ Set.range (ι ∘ q')) :
    A.flip (A.rot d) ∈ Set.range (ι ∘ q') := by
  obtain ⟨y, hy⟩ := h₁
  have hy' : A.flip (ι (q' y)) = d := (congrArg A.flip hy).trans (A.flip_flip d)
  refine ⟨N'.flip y, (congrArg ι (hN'.flip_apply y)).trans ?_⟩
  rw [h.flip_apply_eq (hy'.symm ▸ fun hd' => (h.mem_range_iff d).1 hd' rfl), hy']

/-- A vertex that is added on the boundary is added to the surface outside. -/
theorem exists_finer (hN' : A'.IsEnd N' q') (h₁ : A.flip d ∈ Set.range (ι ∘ q')) :
    ∃ (D V E F : Type) (_ : Finite D) (N : CombinatorialMapB D V E F) (κ : D' → D) (e : D)
      (q : D → X), N.IsVertexErasure N' κ e ∧ A.IsEnd N q ∧ q e = d ∧
        (∀ y, q (κ y) = ι (q' y)) ∧ ∀ y, q y ∈ Set.range ι → y ∈ Set.range κ := by
  have hd' : d ∉ Set.range ι := fun hd' => (h.mem_range_iff d).1 hd' rfl
  let R : Set X := {x | x ∈ Set.range (ι ∘ q') ∨ x = d ∨ x = A.rot d}
  have hR : R ⊆ A.outer := by
    rintro x (⟨y, rfl⟩ | rfl | rfl)
    exacts [(h.mem_outer_iff _).2 (hN'.mem_outer y), hd, (A.rot_mem_outer_iff d).2 hd]
  have hr : ∀ x ∈ R, A.rot x ∈ R := by
    rintro x (⟨y, rfl⟩ | rfl | rfl)
    exacts [.inl ⟨N'.rot y, (congrArg ι (hN'.rot_apply y)).trans (h.rot_apply _)⟩,
      .inr (.inr rfl), .inr (.inl (h.rot_rot d hd'))]
  have hf : ∀ x ∈ R, A.flip x ∈ R := by
    rintro x (⟨y, rfl⟩ | rfl | rfl)
    · by_cases hx : A.flip (ι (q' y)) ∈ Set.range ι
      · exact .inl ⟨N'.flip y, (congrArg ι (hN'.flip_apply y)).trans (h.flip_apply _ hx)⟩
      · exact .inr (h.eq_or_eq_of_mem_outer hA hd ((A.flip_mem_iff _).2
          ((h.mem_outer_iff _).2 (hN'.mem_outer y))) hx)
    exacts [.inl h₁, .inl (h.flip_rot_mem hN' h₁)]
  obtain ⟨V, E, F, N, hN⟩ := A.exists_isEnd hR hf hr
  let κ : D' → R := fun y => ⟨ι (q' y), .inl ⟨y, rfl⟩⟩
  have hκ : ∀ x : R, x.1 ∈ Set.range ι → x ∈ Set.range κ := by
    rintro ⟨x, ⟨y, rfl⟩ | rfl | rfl⟩ hx
    exacts [⟨y, rfl⟩, absurd hx hd',
      absurd hx fun hd' => (h.mem_range_iff _).1 hd' (A.vertex_rot d)]
  exact ⟨R, V, E, F, inferInstance, N, κ, ⟨d, .inr (.inl rfl)⟩, Subtype.val,
    h.isVertexErasure hA hd hN hN' (fun _ => rfl) rfl hκ, hN, rfl, fun _ => rfl, hκ⟩

/-- A vertex that is removed on the boundary can be removed from the surface outside. -/
theorem exists_coarser [Finite X'] (hN : A.IsEnd N q) {e : D} (he : q e = d) :
    ∃ (D' V' E' F' : Type) (_ : Finite D') (N' : CombinatorialMapB D' V' E' F') (κ : D' → D)
      (q' : D' → X'), N.IsVertexErasure N' κ e ∧ A'.IsEnd N' q' ∧ (∀ y, q (κ y) = ι (q' y)) ∧
        ∀ y, q y ∈ Set.range ι → y ∈ Set.range κ := by
  have hf : ∀ x, ι x ∈ Set.range q → ι (A'.flip x) ∈ Set.range q := fun x hx => by
    by_cases hx' : A.flip (ι x) ∈ Set.range ι
    · rwa [h.flip_apply x hx', hN.flip_mem_range_iff]
    · rwa [h.flip_apply_eq hx', hN.flip_mem_range_iff, hN.rot_mem_range_iff, hN.flip_mem_range_iff]
  obtain ⟨V, E, F, N', hN'⟩ := A'.exists_isEnd (R := ι ⁻¹' Set.range q) (fun x ⟨y, hy⟩ =>
    (h.mem_outer_iff x).1 (hy ▸ hN.mem_outer y)) hf fun x hx => by
      rwa [Set.mem_preimage, h.rot_apply, hN.rot_mem_range_iff]
  choose κ hκ using fun y : ι ⁻¹' Set.range q => y.2
  have hκ' : ∀ y, q y ∈ Set.range ι → y ∈ Set.range κ := fun y ⟨x, hx⟩ =>
    ⟨⟨x, y, hx.symm⟩, hN.injective ((hκ _).trans hx)⟩
  exact ⟨_, V, E, F, inferInstance, N', κ, Subtype.val,
    h.isVertexErasure hA hd hN hN' hκ he hκ', hN', hκ, hκ'⟩

/-- The other part of the surface outside stays. -/
theorem isEnd_comp (hN' : A'.IsEnd N' q') (h₁ : A.flip d ∉ Set.range (ι ∘ q'))
    (h₂ : A.flip (A.rot d) ∉ Set.range (ι ∘ q')) : A.IsEnd N' (ι ∘ q') where
  injective := h.injective.comp hN'.injective
  mem_outer y := (h.mem_outer_iff _).2 (hN'.mem_outer y)
  flip_apply y := by
    refine (congrArg ι (hN'.flip_apply y)).trans (h.flip_apply _ (by_contra fun hy => ?_))
    rcases h.eq_or_eq_of_mem_outer hA hd ((A.flip_mem_iff _).2
      ((h.mem_outer_iff _).2 (hN'.mem_outer y))) hy with e | e
    exacts [h₁ ⟨y, by rw [← e, A.flip_flip]; rfl⟩, h₂ ⟨y, by rw [← e, A.flip_flip]; rfl⟩]
  rot_apply y := (congrArg ι (hN'.rot_apply y)).trans (h.rot_apply _)

theorem exists_isEnd (hN : A.IsEnd N q) (hd' : d ∉ Set.range q) :
    ∃ q' : D → X', A'.IsEnd N q' ∧ ι ∘ q' = q := by
  have hq : ∀ y, ∃ x, ι x = q y := fun y => by_contra fun hy => by
    rcases h.eq_or_eq_of_mem_outer hA hd (hN.mem_outer y) hy with e | e
    · exact hd' ⟨y, e⟩
    · exact hd' ((hN.rot_mem_range_iff d).1 ⟨y, e⟩)
  choose q' hq' using hq
  refine ⟨q', ⟨fun y z hyz => hN.injective (by rw [← hq', ← hq', hyz]),
    fun y => (h.mem_outer_iff _).1 (hq' y ▸ hN.mem_outer y), fun y => h.injective ?_,
    fun y => h.injective ?_⟩, funext hq'⟩
  · rw [hq', hN.flip_apply, h.flip_apply _ (by rw [hq', ← hN.flip_apply, ← hq']; exact ⟨_, rfl⟩),
      hq']
  · rw [hq', hN.rot_apply, h.rot_apply, hq']

end IsVertexDeletion

end TuraevViro.DartComplex
