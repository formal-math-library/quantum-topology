/-
Tests for the attaching sphere and the belt sphere of a surgery.
-/
import Canon.Manifold.AttachingSphere
import Canon.Lemmas.Surgery.CircleFraming
import Canon.Lemmas.Surgery.RadialExchange

/-!
# Tests for `Surgery.attachingSphere` and `Surgery.beltSphere`

For a framed sphere `S : S^k × D^m → M` the attaching sphere is the image of `u ↦ S (u, 0)`.  It
lies in the part of `M` which the surgery removes, it meets every fibre `S ({u} × D^m)` of an
injective `S` in the one point `S (u, 0)`, and for an embedding it is a copy of `S^k`.

The surgery removes the image of `S^k × int D^m`; this is the interior of the image of `S` when
`S` extends to an open embedding of `S^k × ℝ^m`.  The result `M(S)` is covered by the remainder
of `M` and by the new piece `D^(k+1) × S^(m-1)`; the remainder is not folded, and for a
continuous injective `S` it is a closed subspace of `M(S)`; a point `x` of it is the point
`(u, v)` of the new piece exactly when `u` is a unit vector and `x = S (u, v)`, and the part of
the new piece over the open ball is an open subset which the gluing does not touch.  The belt
sphere is the image of `v ↦ (0, v)`: a point `(u, v)` of the new piece lies on it exactly when
`u = 0`, it is a copy of `S^(m-1)`, it does not meet the remainder, and it meets every disc
`D^(k+1) × {v}` in one point.  When `m = 0` nothing is glued in and the belt sphere is empty.

Off the two spheres `M` and `M(S)` are the same: for an injective `S`, the inclusion of the
remainder and the radial exchange `S (u, t v) ↦ (t u, v)`, `0 < t ≤ 1`, make up a bijection of
the complement of the attaching sphere in `M` with the complement of the belt sphere in `M(S)`.

Examples.  The standard framing of the unit circle of the plane, `(u, t) ↦ (1 + t / 2) u`: the
attaching sphere is the unit circle, the surgery keeps the disc of radius `1 / 2` and the outside
of the open disc of radius `3 / 2`, and the belt sphere has two points, one on each side of a
separation of `M(S)`.
-/

namespace Surgery

open Set Metric Topology

/-! ### The attaching sphere -/

/-- Property. The attaching sphere is the set of the points `S (u, 0)`, `u` in `S^k`. -/
theorem attachingSphere_eq_range {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) :
    attachingSphere S = range fun u => S (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
  ext x
  constructor
  · rintro ⟨⟨u, w⟩, hw, rfl⟩
    refine ⟨u, ?_⟩
    have hw' : w = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hw
    rw [hw']
  · rintro ⟨u, rfl⟩
    exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, rfl⟩

/-- Property. The attaching sphere lies in the part of `M` which the surgery removes. -/
theorem attachingSphere_subset_compl_remainder {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) :
    attachingSphere S ⊆ (remainder S)ᶜ := by
  rintro _ ⟨p, hp, rfl⟩
  rw [remainder, compl_compl]
  refine ⟨p, ?_, rfl⟩
  have h0 : (p.2 : EuclideanSpace ℝ (Fin m)) = 0 := hp
  show ‖(p.2 : EuclideanSpace ℝ (Fin m))‖ < 1
  rw [h0, norm_zero]
  exact one_pos

/-- Property. For an injective `S`, the point `S (u, w)` lies on the attaching sphere exactly
when `w = 0`: the points over the rest of the ball are not on it. -/
theorem apply_mem_attachingSphere_iff {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) (hS : Function.Injective S)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :
    S p ∈ attachingSphere S ↔ (p.2 : EuclideanSpace ℝ (Fin m)) = 0 := by
  constructor
  · rintro ⟨q, hq, hqp⟩
    exact hS hqp ▸ hq
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- Property. For an injective `S`, the attaching sphere meets the fibre `S ({u} × D^m)` in the
single point `S (u, 0)`. -/
theorem attachingSphere_inter_fibre {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) (hS : Function.Injective S)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    attachingSphere S ∩ S '' {p | p.1 = u} =
      {S (u, ⟨0, mem_closedBall_self zero_le_one⟩)} := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
    have hpq : q = p := hS hqp
    have h1 : p.1 = u := hpq ▸ hq
    have h2 : p.2 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hp
    rw [mem_singleton_iff, ← h1, ← h2]
  · rintro rfl
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- Property. For an embedding `S`, the attaching sphere is homeomorphic to the sphere `S^k`. -/
theorem attachingSphere_homeomorph {M : Type*} [TopologicalSpace M] {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) (hS : IsEmbedding S) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ attachingSphere S) := by
  have h1 : IsEmbedding fun u : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 =>
      ((u, ⟨0, mem_closedBall_self zero_le_one⟩) :
        sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
          closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    Function.LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst
      (continuous_id.prodMk continuous_const)
  have h2 := hS.comp h1
  rw [attachingSphere_eq_range]
  exact ⟨h2.toHomeomorph⟩

/-- Property. The attaching sphere of a composite `f ∘ S` is the image under `f` of the
attaching sphere of `S`. -/
theorem attachingSphere_comp {M N : Type*} {k m : ℕ} (f : M → N)
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) :
    attachingSphere (f ∘ S) = f '' attachingSphere S :=
  image_comp f S _

/-- Property. When `m = 0`, the case `k = n` of the source, the ball `D^0` is a point and the
attaching sphere is the whole image of `S`. -/
theorem attachingSphere_eq_range_of_codim_zero {M : Type*} {k : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 → M) :
    attachingSphere S = range S := by
  refine Subset.antisymm (image_subset_range _ _) ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨p, Subsingleton.elim _ _, rfl⟩

/-! ### The result of the surgery -/

/-- Property. When the framed sphere `S` is the restriction of an open embedding `T` of
`S^k × ℝ^m`, a tubular neighbourhood of the sphere as the embeddings of the source have, the
surgery removes the interior of the image of `S`, as in the source. -/
theorem remainder_eq_compl_interior {M : Type*} [TopologicalSpace M] {k m : ℕ}
    (T : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin m) → M)
    (hT : IsOpenEmbedding T)
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M)
    (hS : ∀ p, S p = T (p.1, (p.2 : EuclideanSpace ℝ (Fin m)))) :
    remainder S = (interior (range S))ᶜ := by
  have h1 : range S = T '' (univ ×ˢ closedBall 0 1) := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(p.1, p.2), ⟨mem_univ _, p.2.2⟩, (hS p).symm⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨(q.1, ⟨q.2, hq⟩), hS _⟩
  have h2 : S '' {p | ‖(p.2 : EuclideanSpace ℝ (Fin m))‖ < 1} = T '' (univ ×ˢ ball 0 1) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2), ⟨mem_univ _, mem_ball_zero_iff.2 hp⟩, (hS p).symm⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨(q.1, ⟨q.2, ball_subset_closedBall hq⟩), mem_ball_zero_iff.1 hq, hS _⟩
  have h3 : interior (T '' (univ ×ˢ closedBall 0 1)) = T '' (univ ×ˢ ball 0 1) := by
    refine Subset.antisymm ?_ ?_
    · intro y hy
      obtain ⟨a, -, rfl⟩ := interior_subset hy
      have ha : a ∈ interior (univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :
          Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin m))) := by
        refine interior_maximal ?_ (isOpen_interior.preimage hT.continuous) hy
        intro b hb
        obtain ⟨c, hc, hcb⟩ := interior_subset hb
        exact hT.injective hcb ▸ hc
      rw [interior_prod_eq, interior_univ, interior_closedBall _ one_ne_zero] at ha
      exact ⟨a, ha, rfl⟩
    · have h4 : (univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin m)) 1 :
          Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin m))) =
          interior (univ ×ˢ closedBall 0 1) := by
        rw [interior_prod_eq, interior_univ, interior_closedBall _ one_ne_zero]
      rw [h4]
      exact hT.isOpenMap.image_interior_subset _
  rw [remainder, h2, h1, h3]

/-- Property. A point `x` of the remainder and a point `q = (u, v)` of the new piece are the
same point of `M(S)` exactly when `u` is a unit vector and `x = S (u, v)`: the gluing is along
`S` on `S^k × S^(m-1)`, and nothing else is identified between the two pieces. -/
theorem ofRemainder_eq_handle_iff {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) (x : remainder S)
    (q : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    Result.ofRemainder S x = Result.handle S q ↔
      ∃ h : (q.1 : EuclideanSpace ℝ (Fin (k + 1))) ∈
          sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        (x : M) = S (⟨q.1, h⟩, ⟨q.2, sphere_subset_closedBall q.2.2⟩) := by
  constructor
  · intro hxq
    let f : remainder S ⊕ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → Set M :=
      Sum.elim (fun y => {(y : M)}) fun r => {y | ∃ h : (r.1 : EuclideanSpace ℝ (Fin (k + 1))) ∈
        sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
          y = S (⟨r.1, h⟩, ⟨r.2, sphere_subset_closedBall r.2.2⟩)}
    have hf : ∀ a b, Glue S a b → f a = f b := by
      rintro _ _ ⟨u, v, h, rfl, rfl⟩
      ext y
      constructor
      · intro hy
        exact ⟨u.2, hy⟩
      · rintro ⟨_, hy⟩
        exact hy
    have h1 : Quot.lift f hf (Result.ofRemainder S x) = Quot.lift f hf (Result.handle S q) :=
      congrArg _ hxq
    have h3 : f (Sum.inl x) = f (Sum.inr q) := h1
    have h2 : (x : M) ∈ f (Sum.inr q) := by
      rw [← h3]
      exact mem_singleton _
    exact h2
  · rintro ⟨h, hx⟩
    exact Quot.sound ⟨⟨q.1, h⟩, q.2, hx ▸ x.2, congrArg Sum.inl (Subtype.ext hx), rfl⟩

/-- Property. The remainder of `M` is not folded in `M(S)`: its map into `M(S)` is injective. -/
theorem ofRemainder_injective {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) :
    Function.Injective (Result.ofRemainder S) := by
  intro x y hxy
  let f : remainder S ⊕ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → Set M :=
    Sum.elim (fun y => {(y : M)}) fun r => {y | ∃ h : (r.1 : EuclideanSpace ℝ (Fin (k + 1))) ∈
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        y = S (⟨r.1, h⟩, ⟨r.2, sphere_subset_closedBall r.2.2⟩)}
  have hf : ∀ a b, Glue S a b → f a = f b := by
    rintro _ _ ⟨u, v, h, rfl, rfl⟩
    ext y
    constructor
    · intro hy
      exact ⟨u.2, hy⟩
    · rintro ⟨_, hy⟩
      exact hy
  have h1 : Quot.lift f hf (Result.ofRemainder S x) = Quot.lift f hf (Result.ofRemainder S y) :=
    congrArg _ hxy
  have h2 : ({(x : M)} : Set M) = {(y : M)} := h1
  exact Subtype.ext (singleton_eq_singleton_iff.1 h2)

/-- Property. A point `q = (u, v)` of the new piece with `‖u‖ < 1` is identified with no other
point: the gluing only touches the part `S^k × S^(m-1)` of the new piece. -/
theorem mk_eq_handle_iff_of_norm_lt {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M)
    (q : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    (hq : ‖(q.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1)
    (z : remainder S ⊕ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    (Quot.mk (Glue S) z : Result S) = Result.handle S q ↔ z = Sum.inr q := by
  constructor
  · intro hz
    let g : remainder S ⊕ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → Prop := fun a => a = Sum.inr q
    have hg : ∀ a b, Glue S a b → g a = g b := by
      rintro _ _ ⟨u, v, h, rfl, rfl⟩
      refine propext ⟨fun h1 => absurd h1 Sum.inl_ne_inr, fun h1 => ?_⟩
      have h2 : (⟨(u : EuclideanSpace ℝ (Fin (k + 1))), sphere_subset_closedBall u.2⟩ :
          closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) = q.1 :=
        congrArg Prod.fst (Sum.inr_injective h1)
      have h3 : ‖(u : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
      rw [← h2] at hq
      exact absurd h3 hq.ne
    have h1 : Quot.lift g hg (Quot.mk (Glue S) z) = Quot.lift g hg (Result.handle S q) :=
      congrArg _ hz
    have h2 : g z = g (Sum.inr q) := h1
    exact h2.mpr rfl
  · rintro rfl
    rfl

/-- Property. The remainder of `M` and the new piece cover `M(S)`. -/
theorem range_ofRemainder_union_range_handle {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) :
    range (Result.ofRemainder S) ∪ range (Result.handle S) = univ := by
  refine eq_univ_of_forall fun z => ?_
  induction z using Quot.ind with
  | mk a =>
    rcases a with x | q
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨q, rfl⟩

/-- Property. For an injective `S`, every point `(u, v)` of `S^k × S^(m-1)` is glued: `S (u, v)`
lies in the remainder, and `(u, v)` is that point of `M(S)`. -/
theorem handle_mem_range_ofRemainder {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) (hS : Function.Injective S)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    Result.handle S (⟨u, sphere_subset_closedBall u.2⟩, v) ∈ range (Result.ofRemainder S) := by
  have hmem : S (u, ⟨v, sphere_subset_closedBall v.2⟩) ∈ remainder S := by
    rintro ⟨p, hp, hpv⟩
    have hp1 : ‖(p.2 : EuclideanSpace ℝ (Fin m))‖ < 1 := hp
    rw [hS hpv, mem_sphere_zero_iff_norm.1 v.2] at hp1
    exact lt_irrefl 1 hp1
  exact ⟨⟨_, hmem⟩, Quot.sound ⟨u, v, hmem, rfl, rfl⟩⟩

/-- Property. The maps of the remainder and of the new piece into `M(S)` are continuous. -/
theorem continuous_ofRemainder_handle {M : Type*} [TopologicalSpace M] {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) :
    Continuous (Result.ofRemainder S) ∧ Continuous (Result.handle S) :=
  ⟨continuous_quot_mk.comp continuous_inl, continuous_quot_mk.comp continuous_inr⟩

/-- Property. The part `int D^(k+1) × S^(m-1)` of the new piece is embedded in `M(S)` as an
open subset. -/
theorem isOpenEmbedding_handle_restrict {M : Type*} [TopologicalSpace M] {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) :
    IsOpenEmbedding fun q : {q : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin m)) 1 //
          ‖(q.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1} => Result.handle S q := by
  have hopen : IsOpen {q : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1 | ‖(q.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1} :=
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuous_ofRemainder_handle S).2.comp continuous_subtype_val) ?_ ?_
  · intro q r hqr
    exact Subtype.ext (Sum.inr_injective
      ((mk_eq_handle_iff_of_norm_lt S q.1 q.2 (Sum.inr r.1)).1 hqr.symm)).symm
  · intro U hU
    have hpre : (Quot.mk (Glue S) : _ → Result S) ⁻¹'
        ((fun q : {q : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin m)) 1 //
            ‖(q.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1} => Result.handle S q) '' U) =
        Sum.inr '' (Subtype.val '' U) := by
      ext z
      constructor
      · rintro ⟨q, hq, hz⟩
        exact ⟨q.1, ⟨q, hq, rfl⟩, ((mk_eq_handle_iff_of_norm_lt S q.1 q.2 z).1 hz.symm).symm⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨q, hq, rfl⟩
    rw [← isQuotientMap_quot_mk.isOpen_preimage, hpre]
    exact isOpenMap_inr _ (hopen.isOpenMap_subtype_val _ hU)

/-- Property. For a continuous injective `S`, the remainder of `M` is embedded in `M(S)` as a
closed subset. -/
theorem isClosedEmbedding_ofRemainder {M : Type*} [TopologicalSpace M] {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) (hS : Continuous S)
    (hinj : Function.Injective S) : IsClosedEmbedding (Result.ofRemainder S) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_ofRemainder_handle S).1 (ofRemainder_injective S) ?_
  intro C hC
  obtain ⟨C', hC', rfl⟩ := isClosed_induced_iff.1 hC
  rw [← isQuotientMap_quot_mk.isClosed_preimage, isClosed_sum_iff]
  constructor
  · have h1 : Sum.inl ⁻¹' ((Quot.mk (Glue S) : _ → Result S) ⁻¹'
        (Result.ofRemainder S '' (Subtype.val ⁻¹' C'))) = Subtype.val ⁻¹' C' := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact ofRemainder_injective S hyx ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    rw [h1]
    exact hC'.preimage continuous_subtype_val
  · have hj : IsClosedEmbedding fun p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin m)) 1 =>
        ((⟨p.1, sphere_subset_closedBall p.1.2⟩, p.2) :
          closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
            sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
      have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
      refine (Continuous.prodMk ?_ continuous_snd).isClosedEmbedding ?_
      · exact (continuous_subtype_val.comp continuous_fst).subtype_mk _
      · intro p q hpq
        have h' : ((⟨p.1, sphere_subset_closedBall p.1.2⟩, p.2) :
            closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
              sphere (0 : EuclideanSpace ℝ (Fin m)) 1) =
            (⟨q.1, sphere_subset_closedBall q.1.2⟩, q.2) := hpq
        exact Prod.ext (Subtype.ext (Subtype.mk.inj (Prod.mk.inj h').1)) (Prod.mk.inj h').2
    have h1 : Sum.inr ⁻¹' ((Quot.mk (Glue S) : _ → Result S) ⁻¹'
        (Result.ofRemainder S '' (Subtype.val ⁻¹' C'))) =
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin m)) 1 =>
          ((⟨p.1, sphere_subset_closedBall p.1.2⟩, p.2) :
            closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
              sphere (0 : EuclideanSpace ℝ (Fin m)) 1)) ''
          ((fun p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
            sphere (0 : EuclideanSpace ℝ (Fin m)) 1 =>
            S (p.1, ⟨p.2, sphere_subset_closedBall p.2.2⟩)) ⁻¹' C') := by
      ext q
      constructor
      · rintro ⟨x, hx, hxq⟩
        obtain ⟨h, hxS⟩ := (ofRemainder_eq_handle_iff S x q).1 hxq
        refine ⟨(⟨q.1, h⟩, q.2), ?_, rfl⟩
        show S (⟨q.1, h⟩, ⟨q.2, sphere_subset_closedBall q.2.2⟩) ∈ C'
        rw [← hxS]
        exact hx
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨x, hx⟩ := handle_mem_range_ofRemainder S hinj p.1 p.2
        refine ⟨x, ?_, hx⟩
        obtain ⟨h, hxS⟩ := (ofRemainder_eq_handle_iff S x _).1 hx
        show (x : M) ∈ C'
        rw [hxS]
        exact hp
    rw [h1]
    refine hj.isClosedMap _ (hC'.preimage ?_)
    exact hS.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

/-! ### The belt sphere -/

/-- Property. The belt sphere is the set of the points `(0, v)` of the new piece, `v` in
`S^(m-1)`. -/
theorem beltSphere_eq_range {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) :
    beltSphere S =
      range fun v => Result.handle S (⟨0, mem_closedBall_self zero_le_one⟩, v) := by
  ext x
  constructor
  · rintro ⟨⟨u, v⟩, hu, rfl⟩
    refine ⟨v, ?_⟩
    have hu' : u = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hu
    rw [hu']
  · rintro ⟨v, rfl⟩
    exact ⟨(⟨0, mem_closedBall_self zero_le_one⟩, v), rfl, rfl⟩

/-- Property. A point `(u, v)` of the new piece lies on the belt sphere exactly when `u = 0`:
the other points of the new piece are not on it. -/
theorem handle_mem_beltSphere_iff {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M)
    (q : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    Result.handle S q ∈ beltSphere S ↔ (q.1 : EuclideanSpace ℝ (Fin (k + 1))) = 0 := by
  constructor
  · rintro ⟨r, hr, hrq⟩
    have hr0 : (r.1 : EuclideanSpace ℝ (Fin (k + 1))) = 0 := hr
    have h1 : q = r := Sum.inr_injective ((mk_eq_handle_iff_of_norm_lt S r
      (by rw [hr0, norm_zero]; exact one_pos) (Sum.inr q)).1 hrq.symm)
    rw [h1]
    exact hr0
  · intro hq
    exact ⟨q, hq, rfl⟩

/-- Property. The belt sphere does not meet the remainder of `M` in `M(S)`. -/
theorem disjoint_beltSphere_range_ofRemainder {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) :
    Disjoint (beltSphere S) (range (Result.ofRemainder S)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨x, hx⟩
  have hq0 : (q.1 : EuclideanSpace ℝ (Fin (k + 1))) = 0 := hq
  have h1 := (mk_eq_handle_iff_of_norm_lt S q (by rw [hq0, norm_zero]; exact one_pos)
    (Sum.inl x)).1 hx
  exact Sum.inl_ne_inr h1

/-- Property. The belt sphere meets the disc `D^(k+1) × {v}` of the new piece in the single
point `(0, v)`, its centre. -/
theorem beltSphere_inter_core {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M)
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    beltSphere S ∩ Result.handle S '' {q | q.2 = v} =
      {Result.handle S (⟨0, mem_closedBall_self zero_le_one⟩, v)} := by
  ext x
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, ⟨r, hr, hrq⟩⟩
    have hq0 : (q.1 : EuclideanSpace ℝ (Fin (k + 1))) = 0 := hq
    have h1 : r = q := Sum.inr_injective ((mk_eq_handle_iff_of_norm_lt S q
      (by rw [hq0, norm_zero]; exact one_pos) (Sum.inr r)).1 hrq)
    have h2 : q.2 = v := h1 ▸ hr
    have h3 : q.1 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hq
    rw [mem_singleton_iff, ← h2, ← h3]
  · rintro rfl
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- Property. The belt sphere is homeomorphic to the sphere `S^(m-1)`, whatever the map `S`. -/
theorem beltSphere_homeomorph {M : Type*} [TopologicalSpace M] {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ≃ₜ beltSphere S) := by
  have h1 : IsEmbedding fun v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 =>
      (⟨(⟨0, mem_closedBall_self zero_le_one⟩, v), by
        show ‖(0 : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1
        rw [norm_zero]
        exact one_pos⟩ :
        {q : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin m)) 1 //
            ‖(q.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1}) :=
    Function.LeftInverse.isEmbedding (f := fun q => q.1.2) (fun _ => rfl)
      (continuous_snd.comp continuous_subtype_val)
      ((continuous_const.prodMk continuous_id).subtype_mk _)
  have h2 := (isOpenEmbedding_handle_restrict S).isEmbedding.comp h1
  rw [beltSphere_eq_range]
  exact ⟨h2.toHomeomorph⟩

/-- Property. The belt sphere has as many points as the sphere `S^(m-1)`. -/
theorem ncard_beltSphere {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) :
    (beltSphere S).ncard = (sphere (0 : EuclideanSpace ℝ (Fin m)) 1).ncard := by
  have hinj : Function.Injective fun v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 =>
      Result.handle S (⟨0, mem_closedBall_self zero_le_one⟩, v) := by
    intro v w hvw
    exact congrArg Prod.snd (Sum.inr_injective ((mk_eq_handle_iff_of_norm_lt S
      (⟨0, mem_closedBall_self zero_le_one⟩, w) (by
        show ‖(0 : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1
        rw [norm_zero]
        exact one_pos) (Sum.inr (⟨0, mem_closedBall_self zero_le_one⟩, v))).1 hvw))
  rw [beltSphere_eq_range, ncard_range_of_injective hinj, ← Nat.card_coe_set_eq]

/-- Property. When `m = 0`, the case `k = n` of the source, the sphere `S^(-1)` is empty:
nothing is glued in, and the belt sphere is empty. -/
theorem beltSphere_eq_empty {M : Type*} {k : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 → M) : beltSphere S = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨q, -, -⟩
  exact isEmpty_sphere_zero.false q.2

/-- Property. When `m = 0` the surgery removes the whole image of `S` and `M(S)` is the
remainder: its map into `M(S)` is bijective. -/
theorem ofRemainder_bijective_of_codim_zero {M : Type*} {k : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 → M) :
    remainder S = (range S)ᶜ ∧ Function.Bijective (Result.ofRemainder S) := by
  refine ⟨?_, ofRemainder_injective S, ?_⟩
  · rw [remainder]
    congr 1
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨p, ?_, rfl⟩
    show ‖(p.2 : EuclideanSpace ℝ (Fin 0))‖ < 1
    rw [Subsingleton.elim (p.2 : EuclideanSpace ℝ (Fin 0)) 0, norm_zero]
    exact one_pos
  · intro z
    induction z using Quot.ind with
    | mk a =>
      rcases a with x | q
      · exact ⟨x, rfl⟩
      · exact (isEmpty_sphere_zero.false q.2).elim

/-! ### The complements of the two spheres -/

/-- Property. Off the two spheres `M` and `M(S)` are the same set: for an injective `S` there
is a bijection of the complement of the attaching sphere in `M` with the complement of the belt
sphere in `M(S)` which is the inclusion of the remainder at every point lying on no open fibre
`S ({u} × int D^m)`, such a point being kept by the surgery, and which sends the point
`S (u, t v)` of the tube, `0 < t ≤ 1`, to the point `(t u, v)` of the new piece. -/
theorem exists_equiv_compl_attachingSphere_compl_beltSphere {M : Type*} {k m : ℕ}
    (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) (hS : Function.Injective S) :
    ∃ φ : ↥(attachingSphere S)ᶜ ≃ ↥(beltSphere S)ᶜ,
      (∀ x : ↥(attachingSphere S)ᶜ,
        (∀ p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
          closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
            ‖(p.2 : EuclideanSpace ℝ (Fin m))‖ < 1 → S p ≠ x) →
          ∃ hx : (x : M) ∈ remainder S, (φ x : Result S) = Result.ofRemainder S ⟨x, hx⟩) ∧
      ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
          closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
        (q : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (hp : S p ∈ (attachingSphere S)ᶜ),
        (p.2 : EuclideanSpace ℝ (Fin m)) =
            ‖(q.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ • (q.2 : EuclideanSpace ℝ (Fin m)) →
          (q.1 : EuclideanSpace ℝ (Fin (k + 1))) =
            ‖(p.2 : EuclideanSpace ℝ (Fin m))‖ • (p.1 : EuclideanSpace ℝ (Fin (k + 1))) →
          (φ ⟨S p, hp⟩ : Result S) = Result.handle S q := by
  classical
  -- a point of `S^k`, for the direction at the centre of the new piece
  let e : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  -- the map of `M(S)` back to `M`: the identity on the remainder, `(t u, v) ↦ S (u, t v)` on
  -- the new piece
  let c : Result S → M :=
    Quot.lift (Sum.elim (fun x => (x : M)) fun q => S (radialExchangeBack e q)) (by
      rintro _ _ ⟨u, v, h, rfl, rfl⟩
      exact congrArg S (radialExchangeBack_of_norm_eq_one e
        (⟨u, sphere_subset_closedBall u.2⟩, v) (mem_sphere_zero_iff_norm.1 u.2)).symm)
  -- off the belt sphere its values are off the attaching sphere
  have hc : ∀ z : Result S, z ∉ beltSphere S → c z ∉ attachingSphere S := by
    intro z hz
    induction z using Quot.ind with
    | mk a =>
      rcases a with x | q
      · exact fun h => attachingSphere_subset_compl_remainder S h x.2
      · have hq0 : (q.1 : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 := fun h =>
          hz ((handle_mem_beltSphere_iff S q).2 h)
        show S (radialExchangeBack e q) ∉ attachingSphere S
        rw [apply_mem_attachingSphere_iff S hS, ← norm_eq_zero, norm_radialExchangeBack_snd,
          norm_eq_zero]
        exact hq0
  -- a point of the remainder and a point of the new piece with the same image are glued
  have hmixed : ∀ (x : remainder S) (q : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1),
      (x : M) = S (radialExchangeBack e q) → Result.ofRemainder S x = Result.handle S q := by
    intro x q h
    have h1 : ¬ ‖((radialExchangeBack e q).2 : EuclideanSpace ℝ (Fin m))‖ < 1 := fun hlt =>
      x.2 ⟨radialExchangeBack e q, hlt, h.symm⟩
    rw [norm_radialExchangeBack_snd, not_lt] at h1
    have hq1 : ‖(q.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 q.1.2) h1
    refine (ofRemainder_eq_handle_iff S x q).2 ⟨mem_sphere_zero_iff_norm.2 hq1, ?_⟩
    rw [h, radialExchangeBack_of_norm_eq_one e q hq1]
  let c' : ↥(beltSphere S)ᶜ → ↥(attachingSphere S)ᶜ := fun z => ⟨c z, hc z z.2⟩
  have hinj : Function.Injective c' := by
    rintro ⟨z, hz⟩ ⟨z', hz'⟩ h
    have h' : c z = c z' := congrArg Subtype.val h
    refine Subtype.ext ?_
    show z = z'
    induction z using Quot.ind with
    | mk a =>
      induction z' using Quot.ind with
      | mk a' =>
        rcases a with x | q <;> rcases a' with x' | q'
        · exact congrArg (Result.ofRemainder S) (Subtype.ext h')
        · exact hmixed x q' h'
        · exact (hmixed x' q h'.symm).symm
        · exact congrArg (Result.handle S) (radialExchangeBack_inj e
            (fun h0 => hz ((handle_mem_beltSphere_iff S q).2 h0))
            (fun h0 => hz' ((handle_mem_beltSphere_iff S q').2 h0)) (hS h'))
  have hsurj : Function.Surjective c' := by
    intro x
    by_cases hx : (x : M) ∈ remainder S
    · exact ⟨⟨Result.ofRemainder S ⟨x, hx⟩, fun h =>
        Set.disjoint_left.1 (disjoint_beltSphere_range_ofRemainder S) h ⟨_, rfl⟩⟩, Subtype.ext rfl⟩
    · rw [remainder, notMem_compl_iff] at hx
      obtain ⟨p, -, hpx⟩ := hx
      have hp0 : (p.2 : EuclideanSpace ℝ (Fin m)) ≠ 0 := fun h =>
        x.2 (hpx ▸ (apply_mem_attachingSphere_iff S hS p).2 h)
      refine ⟨⟨Result.handle S (radialExchange p hp0), fun h => ?_⟩, Subtype.ext ?_⟩
      · have h0 := (handle_mem_beltSphere_iff S _).1 h
        rw [← norm_eq_zero, norm_radialExchange_fst, norm_eq_zero] at h0
        exact hp0 h0
      · show S (radialExchangeBack e (radialExchange p hp0)) = x
        rw [radialExchangeBack_radialExchange, hpx]
  refine ⟨(Equiv.ofBijective c' ⟨hinj, hsurj⟩).symm, ?_, ?_⟩
  · intro x hx
    have hxr : (x : M) ∈ remainder S := by
      rintro ⟨p, hp, hpx⟩
      exact hx p hp hpx
    have hz : Result.ofRemainder S ⟨x, hxr⟩ ∉ beltSphere S := fun h =>
      Set.disjoint_left.1 (disjoint_beltSphere_range_ofRemainder S) h ⟨_, rfl⟩
    have h : (Equiv.ofBijective c' ⟨hinj, hsurj⟩).symm x = ⟨Result.ofRemainder S ⟨x, hxr⟩, hz⟩ :=
      (Equiv.symm_apply_eq _).2 (Subtype.ext rfl)
    exact ⟨hxr, congrArg Subtype.val h⟩
  · intro p q hp h1 h2
    have hp0 : (p.2 : EuclideanSpace ℝ (Fin m)) ≠ 0 := fun h =>
      hp ((apply_mem_attachingSphere_iff S hS p).2 h)
    have hb : radialExchangeBack e q = p := radialExchangeBack_eq e hp0 h1 h2
    have hz : Result.handle S q ∉ beltSphere S := by
      intro h
      have h0 := (handle_mem_beltSphere_iff S q).1 h
      rw [h0, norm_zero, zero_smul] at h1
      exact hp0 h1
    have h : (Equiv.ofBijective c' ⟨hinj, hsurj⟩).symm ⟨S p, hp⟩ = ⟨Result.handle S q, hz⟩ :=
      (Equiv.symm_apply_eq _).2 (Subtype.ext (show S p = S (radialExchangeBack e q) by rw [hb]))
    exact congrArg Subtype.val h

/-! ### The standard framing of the unit circle of the plane -/

/-- Example. The attaching sphere of the standard framing `(u, t) ↦ (1 + t / 2) u` of the unit
circle of the plane is the unit circle. -/
theorem attachingSphere_circleFraming :
    attachingSphere circleFraming = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  image_circleFraming_eq_zero

/-- Example. The surgery along the standard framing of the unit circle keeps the disc of radius
`1 / 2` and the outside of the open disc of radius `3 / 2`. -/
theorem remainder_circleFraming :
    remainder circleFraming = {x | ‖x‖ ≤ 1 / 2 ∨ 3 / 2 ≤ ‖x‖} := by
  rw [remainder, image_circleFraming_norm_lt]
  ext x
  simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_lt]

/-- Example. For the standard framing of the unit circle, what the surgery removes is the
interior of the image of the framing, as in the source. -/
theorem remainder_circleFraming_eq_compl_interior :
    remainder circleFraming = (interior (range circleFraming))ᶜ := by
  rw [remainder, interior_range_circleFraming]

/-- Example. The belt sphere of the standard framing of the unit circle is a `0`-sphere: it has
two points. -/
theorem ncard_beltSphere_circleFraming : (beltSphere circleFraming).ncard = 2 :=
  (ncard_beltSphere circleFraming).trans ncard_sphere_line

/-- Example. The surgery along the standard framing of the unit circle cuts the plane in two:
the result has a closed and open subset, made of the disc of radius `1 / 2` and of the disc
glued to it, which contains one point of the belt sphere and not the other. -/
theorem exists_isClopen_beltSphere_circleFraming :
    ∃ A : Set (Result circleFraming), IsClopen A ∧
      (beltSphere circleFraming ∩ A).Nonempty ∧ (beltSphere circleFraming ∩ Aᶜ).Nonempty := by
  let f : remainder circleFraming ⊕ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → Prop :=
    Sum.elim (fun x => ‖(x : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2)
      fun q => (q.2 : EuclideanSpace ℝ (Fin 1)) 0 < 0
  have hcoord : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (v : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨ (v : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
    intro v
    have h1 : |(v : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
      rw [← norm_eq_abs_coord]
      exact mem_sphere_zero_iff_norm.1 v.2
    exact (abs_eq (zero_le_one' ℝ)).1 h1
  have hf : ∀ a b, Glue circleFraming a b → f a = f b := by
    rintro _ _ ⟨u, v, h, rfl, rfl⟩
    refine propext ?_
    show ‖circleFraming (u, ⟨v, sphere_subset_closedBall v.2⟩)‖ ≤ 1 / 2 ↔
      (v : EuclideanSpace ℝ (Fin 1)) 0 < 0
    rw [norm_circleFraming]
    show 1 + (v : EuclideanSpace ℝ (Fin 1)) 0 / 2 ≤ 1 / 2 ↔ _
    rcases hcoord v with h1 | h1 <;> rw [h1] <;> norm_num
  have hpre : (Quot.mk (Glue circleFraming) : _ → Result circleFraming) ⁻¹'
      {z | Quot.lift f hf z} = {a | f a} := rfl
  refine ⟨{z | Quot.lift f hf z}, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← isQuotientMap_quot_mk.isClosed_preimage, hpre, isClosed_sum_iff]
    constructor
    · exact isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
    · have h1 : Sum.inr ⁻¹' {a | f a} =
          {q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
            sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
              (q.2 : EuclideanSpace ℝ (Fin 1)) 0 ≤ 0} := by
        ext q
        show (q.2 : EuclideanSpace ℝ (Fin 1)) 0 < 0 ↔ (q.2 : EuclideanSpace ℝ (Fin 1)) 0 ≤ 0
        rcases hcoord q.2 with h1 | h1 <;> rw [h1] <;> norm_num
      rw [h1]
      exact isClosed_le ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp continuous_snd))) continuous_const
  · rw [← isQuotientMap_quot_mk.isOpen_preimage, hpre, isOpen_sum_iff]
    constructor
    · have h1 : Sum.inl ⁻¹' {a | f a} =
          {x : remainder circleFraming | ‖(x : EuclideanSpace ℝ (Fin 2))‖ < 3 / 2} := by
        ext x
        show ‖(x : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2 ↔ ‖(x : EuclideanSpace ℝ (Fin 2))‖ < 3 / 2
        have hx : (x : EuclideanSpace ℝ (Fin 2)) ∈
            {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1 / 2 ∨ 3 / 2 ≤ ‖x‖} := by
          rw [← remainder_circleFraming]
          exact x.2
        rcases hx with h2 | h2
        · exact iff_of_true h2 (by linarith)
        · exact iff_of_false (by linarith) (by linarith)
      rw [h1]
      exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
    · exact isOpen_lt ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp continuous_snd))) continuous_const
  · refine ⟨Result.handle circleFraming (⟨0, mem_closedBall_self zero_le_one⟩,
      ⟨EuclideanSpace.single 0 (-1), by simp⟩), ⟨_, rfl, rfl⟩, ?_⟩
    show (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 < 0
    simp
  · refine ⟨Result.handle circleFraming (⟨0, mem_closedBall_self zero_le_one⟩,
      ⟨EuclideanSpace.single 0 1, by simp⟩), ⟨_, rfl, rfl⟩, ?_⟩
    show ¬ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 < 0
    simp

end Surgery
