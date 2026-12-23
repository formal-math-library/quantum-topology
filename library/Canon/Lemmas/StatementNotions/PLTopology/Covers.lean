import Canon.Lemmas.StatementNotions.PLTopology.GluingOfCover

/-!
# Maps on covered manifolds

A map on a compact piecewise-linear manifold that is covered by finitely many embedded manifolds is
piecewise linear if it is so on each of them.

## Main results

* `PLTopology.isPL_of_cover`: maps on covered manifolds.
* `PLTopology.IsCover.exists_desc`: maps on the pieces that agree on the seam combine.
-/

open Set Function PLBlob

namespace PLTopology

variable {k : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A map that is piecewise linear on finitely many closed sets is so on their union. -/
theorem isPLOn_iUnion {ι V : Type*} [Finite ι] [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → W}
    {s : ι → Set V} (hs : ∀ a, IsClosed (s a)) (hf : ∀ a, IsPLOn f (s a)) :
    IsPLOn f (⋃ a, s a) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ t : Finset ι, IsPLOn f (⋃ a ∈ t, s a) by simpa using h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨by simp, ∅, by simp⟩
  | insert a t _ ih =>
    rw [Finset.set_biUnion_insert]
    exact .union (hs a) (t.finite_toSet.isClosed_biUnion fun a _ ↦ hs a) (hf a) ih

/-- A map on a manifold that is covered by finitely many embedded ones is piecewise linear if it is
so on each of them. -/
theorem isPL_of_cover {ι : Type*} [Finite ι] {l : ι → ℕ} {X : ∀ a, Manifold (l a)} {Z : Manifold k}
    {i : ∀ a, X a → Z} (hi : ∀ a, IsPL (i a)) (hinj : ∀ a, Injective (i a))
    (hcov : ∀ z, ∃ a x, i a x = z) {Q : Set W} {u : Z → Q} (hu : ∀ a, IsPL (u ∘ i a)) : IsPL u := by
  obtain ⟨U, hU⟩ := exists_extension u
  have hc (a) := (isCompact_range (hi a).continuous).image continuous_subtype_val
  have hZ : Z.carrier ⊆ ⋃ a, Subtype.val '' range (i a) := fun z hz ↦ by
    obtain ⟨a, x, hx⟩ := hcov ⟨z, hz⟩
    exact mem_iUnion.2 ⟨a, _, ⟨x, rfl⟩, congrArg Subtype.val hx⟩
  refine (isPL_iff_isPLOn hU).2 fun z _ ↦ ⟨_, self_mem_nhdsWithin,
    (isPLOn_iUnion (fun a ↦ (hc a).isClosed) fun a ↦ ?_).mono hZ⟩
  obtain ⟨e, he⟩ := exists_plHomeo_range (hi a) (hinj a)
  obtain ⟨F, hF⟩ := exists_extension (u ∘ i a ∘ e.symm)
  refine (isPLOn_of_isCompact (hc a) ((isPL_iff_isPLOn hF).1 ((hu a).comp e.symm.isPL))).congr ?_
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  rw [hU, ← he x, hF, comp_apply, comp_apply, e.symm_apply_apply]

/-- Piecewise-linear maps on the two pieces that agree on the seam combine. -/
theorem IsCover.exists_desc {X M M' : Manifold (k + 1)} {N : Manifold k} {a : M → X} {b : M' → X}
    {c : N → M.boundary} {c' : N → M'.boundary} (h : IsCover a b c c') {Q : Set W} {f : M → Q}
    {g : M' → Q} (hf : IsPL f) (hg : IsPL g)
    (hfg : ∀ p, f (M.incl (c p)) = g (M'.incl (c' p))) :
    ∃ u : X → Q, IsPL u ∧ (∀ x, u (a x) = f x) ∧ ∀ y, u (b y) = g y := by
  classical
  have hex (x : X) : ∃ q, (∀ m, a m = x → q = f m) ∧ ∀ m, b m = x → q = g m := by
    by_cases hx : x ∈ range a
    · obtain ⟨m, rfl⟩ := hx
      refine ⟨f m, fun m' hm' ↦ congrArg f (h.injective_left hm'.symm), fun m' hm' ↦ ?_⟩
      obtain ⟨p, rfl, rfl⟩ := (h.eq_iff m m').1 hm'.symm
      exact hfg p
    · obtain ⟨m, rfl⟩ := (h.mem_or_mem x).resolve_left hx
      exact ⟨g m, fun m' hm' ↦ absurd ⟨m', hm'⟩ hx,
        fun m' hm' ↦ congrArg g (h.injective_right hm'.symm)⟩
  choose u hu hu' using hex
  refine ⟨u, isPL_of_cover (X := fun s ↦ cond s M M') (i := Bool.rec b a)
    (Bool.rec h.isPL_right h.isPL_left) (Bool.rec h.injective_right h.injective_left) (fun x ↦ ?_)
    (Bool.rec ?_ ?_), fun x ↦ hu _ x rfl, fun y ↦ hu' _ y rfl⟩
  · exact (h.mem_or_mem x).elim (fun ⟨m, hm⟩ ↦ ⟨true, m, hm⟩) fun ⟨m, hm⟩ ↦ ⟨false, m, hm⟩
  · exact (funext fun y ↦ hu' _ y rfl : u ∘ b = g) ▸ hg
  · exact (funext fun y ↦ hu _ y rfl : u ∘ a = f) ▸ hf

end PLTopology
