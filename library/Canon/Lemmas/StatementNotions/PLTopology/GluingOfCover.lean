import Canon.Lemmas.StatementNotions.PLTopology.Sums

/-!
# Gluings from covers by two pieces

Let a compact piecewise-linear manifold be covered by two embedded ones of the same dimension whose
intersection is a manifold in the boundaries of both.  Then it is glued from their disjoint union.

## Main definitions

* `PLTopology.gluingOfCover`: the gluing.
-/

open Set Filter Topology PLBlob

noncomputable section

namespace PLTopology

variable {k : ℕ}

namespace IsSum

variable {X Y Z : Manifold (k + 1)} {i : X → Z} {j : Y → Z}

/-- Boundary points of a summand are boundary points of the disjoint union. -/
theorem left_mem_boundary (h : Manifold.IsSum i j) (x : X.boundary) :
    (i (X.incl x) : Fin Z.ambientDim → ℝ) ∈ Z.boundary.carrier :=
  (mem_boundarySet_iff_of_sameGerm (sameGerm_left h (X.incl x))).1 x.2

/-- The boundary of a summand in the boundary of the disjoint union. -/
def boundaryLeft (h : Manifold.IsSum i j) (x : X.boundary) : Z.boundary :=
  ⟨(i (X.incl x)).1, left_mem_boundary h x⟩

theorem isPL_boundaryLeft (h : Manifold.IsSum i j) : IsPL (boundaryLeft h) :=
  (isPL_iff_val fun _ => rfl).1 (h.isPL_left.comp X.isPL_incl)

theorem incl_boundaryLeft (h : Manifold.IsSum i j) (x : X.boundary) :
    Z.incl (boundaryLeft h x) = i (X.incl x) :=
  rfl

theorem boundaryLeft_injective (h : Manifold.IsSum i j) : Function.Injective (boundaryLeft h) :=
  fun _ _ hxy => X.incl_injective (h.injective_left (congrArg Z.incl hxy))

end IsSum

variable {X M M' Z : Manifold (k + 1)} {N : Manifold k} {i : M → Z} {j : M' → Z}

/-- Two embedded manifolds that cover a manifold and meet along a manifold in their boundaries. -/
structure IsCover (a : M → X) (b : M' → X) (c : N → M.boundary) (c' : N → M'.boundary) : Prop where
  isPL_left : IsPL a
  isPL_right : IsPL b
  injective_left : Function.Injective a
  injective_right : Function.Injective b
  mem_or_mem : ∀ x, x ∈ range a ∨ x ∈ range b
  isPL_seam_left : IsPL c
  isPL_seam_right : IsPL c'
  seam_left_injective : Function.Injective c
  seam_right_injective : Function.Injective c'
  eq_iff : ∀ x y, a x = b y ↔ ∃ p, x = M.incl (c p) ∧ y = M'.incl (c' p)

variable {a : M → X} {b : M' → X} {c : N → M.boundary} {c' : N → M'.boundary}

/-- The two embeddings agree on the seam. -/
theorem IsCover.apply_eq (h : IsCover a b c c') (p : N) : a (M.incl (c p)) = b (M'.incl (c' p)) :=
  (h.eq_iff _ _).2 ⟨p, rfl, rfl⟩

/-- A covering manifold may be replaced by a homeomorphic one. -/
theorem IsCover.comp_homeo {M'' : Manifold (k + 1)} (h : IsCover a b c c') (e : M''.Homeo M) :
    IsCover (a ∘ e) b ((Manifold.Homeo.boundary e).symm ∘ c) c' where
  isPL_left := h.isPL_left.comp e.isPL
  isPL_right := h.isPL_right
  injective_left := h.injective_left.comp (EquivLike.injective e)
  injective_right := h.injective_right
  mem_or_mem x := (h.mem_or_mem x).imp_left fun hx => (EquivLike.surjective e).range_comp a ▸ hx
  isPL_seam_left := (Manifold.Homeo.boundary e).symm.isPL.comp h.isPL_seam_left
  isPL_seam_right := h.isPL_seam_right
  seam_left_injective := (EquivLike.injective (Manifold.Homeo.boundary e).symm).comp
    h.seam_left_injective
  seam_right_injective := h.seam_right_injective
  eq_iff x y := (h.eq_iff (e x) y).trans <| exists_congr fun p => and_congr_left fun _ => by
    rw [Function.comp_apply, ← (EquivLike.injective e).eq_iff, ← Manifold.incl_boundary,
      PLHomeo.apply_symm_apply]

/-- The map from the disjoint union of the two pieces. -/
theorem IsCover.exists_proj (h : IsCover a b c c') (hij : Manifold.IsSum i j) :
    ∃ u : Z → X, IsPL u ∧ (∀ x, u (i x) = a x) ∧ ∀ y, u (j y) = b y :=
  IsSum.exists_desc hij h.isPL_left h.isPL_right

/-- A manifold covered by two embedded ones which meet in their boundaries is glued from their
disjoint union. -/
def gluingOfCover (hij : Manifold.IsSum i j) (h : IsCover a b c c') : Gluing Z X where
  seam := N
  fst := IsSum.boundaryLeft hij ∘ c
  snd := IsSum.boundaryLeft (IsSum.symm hij) ∘ c'
  isPL_fst := (IsSum.isPL_boundaryLeft hij).comp h.isPL_seam_left
  isPL_snd := (IsSum.isPL_boundaryLeft (IsSum.symm hij)).comp h.isPL_seam_right
  fst_injective := (IsSum.boundaryLeft_injective hij).comp h.seam_left_injective
  snd_injective := (IsSum.boundaryLeft_injective (IsSum.symm hij)).comp h.seam_right_injective
  disjoint_range := disjoint_left.2 <| by
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact IsSum.left_ne_right hij _ _ (congrArg Z.incl hq).symm
  proj := (h.exists_proj hij).choose
  isPL_proj := (h.exists_proj hij).choose_spec.1
  proj_surjective x := by
    obtain ⟨-, ha, hb⟩ := (h.exists_proj hij).choose_spec
    rcases h.mem_or_mem x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [⟨i y, ha y⟩, ⟨j y, hb y⟩]
  proj_eq_iff x y := by
    obtain ⟨-, ha, hb⟩ := (h.exists_proj hij).choose_spec
    have hne := IsSum.left_ne_right hij
    rcases IsSum.exists_left_or_right hij x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases IsSum.exists_left_or_right hij y with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [ha, ha, h.injective_left.eq_iff, hij.injective_left.eq_iff]
      refine ⟨.inl, fun h' => h'.resolve_right ?_⟩
      rintro ⟨p, ⟨-, h2⟩ | ⟨h1, -⟩⟩
      exacts [hne _ _ h2, hne _ _ h1]
    · rw [ha, hb, h.eq_iff]
      constructor
      · rintro ⟨p, rfl, rfl⟩
        exact .inr ⟨p, .inl ⟨rfl, rfl⟩⟩
      · rintro (h' | ⟨p, ⟨h1, h2⟩ | ⟨h1, -⟩⟩)
        · exact absurd h' (hne _ _)
        · exact ⟨p, hij.injective_left h1, hij.injective_right h2⟩
        · exact absurd h1 (hne _ _)
    · rw [ha, hb, eq_comm, h.eq_iff]
      constructor
      · rintro ⟨p, rfl, rfl⟩
        exact .inr ⟨p, .inr ⟨rfl, rfl⟩⟩
      · rintro (h' | ⟨p, ⟨h1, -⟩ | ⟨h1, h2⟩⟩)
        · exact absurd h'.symm (hne _ _)
        · exact absurd h1.symm (hne _ _)
        · exact ⟨p, hij.injective_left h2, hij.injective_right h1⟩
    · rw [hb, hb, h.injective_right.eq_iff, hij.injective_right.eq_iff]
      refine ⟨.inl, fun h' => h'.resolve_right ?_⟩
      rintro ⟨p, ⟨h1, -⟩ | ⟨-, h2⟩⟩
      exacts [hne _ _ h1.symm, hne _ _ h2.symm]

theorem gluingOfCover_proj_left (hij : Manifold.IsSum i j) (h : IsCover a b c c') (x : M) :
    (gluingOfCover hij h).proj (i x) = a x :=
  (h.exists_proj hij).choose_spec.2.1 x

theorem gluingOfCover_proj_right (hij : Manifold.IsSum i j) (h : IsCover a b c c') (y : M') :
    (gluingOfCover hij h).proj (j y) = b y :=
  (h.exists_proj hij).choose_spec.2.2 y

end PLTopology
