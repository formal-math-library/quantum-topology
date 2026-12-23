/-
Disjoint unions of compact piecewise-linear manifolds.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Embeddings

/-!
# Disjoint unions of compact piecewise-linear manifolds

Finitely many compact piecewise-linear manifolds of the same dimension have a disjoint union.  The
summands have in it the germs they have by themselves, and piecewise-linear maps on the summands
combine.

## Main definitions

* `PLTopology.IsDisjointUnion i`: the maps `i a` embed a family of manifolds as the parts of a
  disjoint union.

## Main results

* `PLTopology.exists_isDisjointUnion`, `PLTopology.exists_isSum`: disjoint unions exist.
* `PLTopology.IsDisjointUnion.sameGerm`: germs in a disjoint union.
* `PLTopology.IsDisjointUnion.exists_desc`: maps out of a disjoint union.
-/

open Set Filter Function Topology PLBlob

namespace PLTopology

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {k : ℕ}

/-- The manifold `Z` is the disjoint union of the manifolds `X a`, embedded by the maps `i a`. -/
structure IsDisjointUnion {ι : Type*} {X : ι → Manifold k} {Z : Manifold k} (i : ∀ a, X a → Z) :
    Prop where
  isPL : ∀ a, IsPL (i a)
  bijective : Bijective fun p : Σ a, X a => i p.1 p.2

namespace IsDisjointUnion

variable {ι : Type*} {X : ι → Manifold k} {Z : Manifold k} {i : ∀ a, X a → Z}

theorem exists_eq (h : IsDisjointUnion i) (z : Z) : ∃ a x, i a x = z := by
  obtain ⟨⟨a, x⟩, hz⟩ := h.bijective.2 z
  exact ⟨a, x, hz⟩

theorem eq_of_apply_eq (h : IsDisjointUnion i) {a b : ι} {x : X a} {y : X b}
    (hxy : i a x = i b y) : (⟨a, x⟩ : Σ a, X a) = ⟨b, y⟩ :=
  h.bijective.1 hxy

theorem injective (h : IsDisjointUnion i) (a : ι) : Injective (i a) := fun _ _ hxy =>
  eq_of_heq (Sigma.mk.inj_iff.1 (h.eq_of_apply_eq hxy)).2

/-- A map of disjoint unions that is bijective on every summand is bijective. -/
theorem bijective_of_comp (h : IsDisjointUnion i) {Y : ι → Manifold k} {Z' : Manifold k}
    {i' : ∀ a, Y a → Z'} (h' : IsDisjointUnion i') {u : ∀ a, X a → Y a} (hu : ∀ a, Bijective (u a))
    {w : Z → Z'} (hw : ∀ a x, w (i a x) = i' a (u a x)) : Bijective w := by
  have hw' : (w ∘ fun p : Σ a, X a => i p.1 p.2) =
      (fun p : Σ a, Y a => i' p.1 p.2) ∘ Sigma.map id u :=
    funext fun p => hw p.1 p.2
  exact (Bijective.of_comp_iff w h.bijective).1 (hw' ▸ h'.bijective.comp
    ⟨injective_id.sigma_map fun a => (hu a).1, surjective_id.sigma_map fun a => (hu a).2⟩)

variable [Finite ι]

/-- A summand is open. -/
theorem isOpen_range (h : IsDisjointUnion i) (a : ι) : IsOpen (range (i a)) := by
  have : range (i a) = (⋃ b : {b // b ≠ a}, range (i b))ᶜ := by
    ext z
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · rintro ⟨x, rfl⟩ ⟨b, hb⟩ ⟨y, hy⟩
      exact hb (congrArg Sigma.fst (h.eq_of_apply_eq hy))
    · obtain ⟨b, y, rfl⟩ := h.exists_eq z
      intro hz
      by_cases hb : b = a
      · exact hb ▸ mem_range_self y
      · exact absurd (mem_range_self y) (hz ⟨b, hb⟩)
  rw [this]
  exact (isClosed_iUnion_of_finite fun b : {b // b ≠ a} =>
    (isCompact_range (h.isPL b).continuous).isClosed).isOpen_compl

/-- A summand has in the disjoint union the germs it has by itself. -/
theorem sameGerm (h : IsDisjointUnion i) {a : ι} (x : X a) :
    SameGerm (X a).carrier (x : Fin (X a).ambientDim → ℝ) Z.carrier
      (i a x : Fin Z.ambientDim → ℝ) := by
  obtain ⟨e, he⟩ := exists_plHomeo_range (h.isPL a) (h.injective a)
  exact sameGerm_iff.2 ⟨_, subset_rfl, _, Subtype.coe_image_subset _ _, self_mem_nhdsWithin,
    mem_nhds_subtype_iff_nhdsWithin.1 ((h.isOpen_range a).mem_nhds (mem_range_self x)), e, x.2,
      he x⟩

omit [FiniteDimensional ℝ W] in
/-- A map on the disjoint union is piecewise linear if it is so on every summand. -/
theorem isPL_of_comp (h : IsDisjointUnion i) {Q : Set W} {u : Z → Q} (hu : ∀ a, IsPL (u ∘ i a)) :
    IsPL u := by
  obtain ⟨U, hU⟩ := exists_extension u
  refine (isPL_iff_isPLOn hU).2 fun z hz => ?_
  obtain ⟨a, x, hx⟩ := h.exists_eq ⟨z, hz⟩
  obtain ⟨e, he⟩ := exists_plHomeo_range (h.isPL a) (h.injective a)
  have hn : Subtype.val '' range (i a) ∈ 𝓝[Z.carrier] z :=
    mem_nhds_subtype_iff_nhdsWithin.1 ((h.isOpen_range a).mem_nhds ⟨x, hx⟩)
  obtain ⟨F, hF⟩ := exists_extension (u ∘ i a ∘ e.symm)
  obtain ⟨N, hN, hFN⟩ := (isPL_iff_isPLOn hF).1 ((hu a).comp e.symm.isPL) z
    ⟨_, mem_range_self x, congrArg Subtype.val hx⟩
  rw [← nhdsWithin_eq_of_subset (Subtype.coe_image_subset _ _) hn] at hN
  refine ⟨_, inter_mem hN hn, (hFN.mono inter_subset_left).congr ?_⟩
  rintro _ ⟨-, _, ⟨x, rfl⟩, rfl⟩
  rw [hU, ← he x, hF, comp_apply, comp_apply, e.symm_apply_apply]

omit [FiniteDimensional ℝ W] in
/-- Piecewise-linear maps on the summands combine to one on the disjoint union. -/
theorem exists_desc (h : IsDisjointUnion i) {Q : Set W} {f : ∀ a, X a → Q} (hf : ∀ a, IsPL (f a)) :
    ∃ u : Z → Q, IsPL u ∧ ∀ a x, u (i a x) = f a x := by
  let φ := Equiv.ofBijective _ h.bijective
  let u (z : Z) : Q := f (φ.symm z).1 (φ.symm z).2
  have hu (a) : u ∘ i a = f a := funext fun x =>
    congrArg (fun p : Σ a, X a => f p.1 p.2) (φ.symm_apply_apply ⟨a, x⟩)
  exact ⟨u, h.isPL_of_comp fun a => hu a ▸ hf a, fun a => congrFun (hu a)⟩

end IsDisjointUnion

/-- Finitely many compact manifolds of the same dimension have a disjoint union. -/
theorem exists_isDisjointUnion {ι : Type*} [Finite ι] (X : ι → Manifold k) :
    ∃ (Z : Manifold k) (i : ∀ a, X a → Z), IsDisjointUnion i := by
  classical
  have := Fintype.ofFinite ι
  let F (a : ι) : (Fin (X a).ambientDim → ℝ) →ᴬ[ℝ] (∀ a, Fin (X a).ambientDim → ℝ) × (ι → ℝ) :=
    (ContinuousLinearMap.single ℝ (fun a => Fin (X a).ambientDim → ℝ) a).toContinuousAffineMap.prod
      (ContinuousAffineMap.const ℝ _ (Pi.single a 1))
  choose e he using fun a => exists_plHomeo_image (F := F a) (isPLOn_continuousAffineMap (F a) _)
    fun _ _ _ _ h => Pi.single_injective a (congrArg Prod.fst h)
  have hFa : ∀ a, ∀ p ∈ F a '' (X a).carrier, p.2 = Pi.single a 1 := by rintro a _ ⟨x, -, rfl⟩; rfl
  have hne : ∀ a b, ∀ p ∈ F a '' (X a).carrier, p ∈ F b '' (X b).carrier → a = b :=
    fun a b p ha hb => by
      by_contra hab
      have := congrFun ((hFa a p ha).symm.trans (hFa b p hb)) a
      simp [hab] at this
  have hc : ∀ a, IsCompact (F a '' (X a).carrier) := fun a => (X a).isCompact.image (F a).continuous
  have hcube : ∀ p ∈ ⋃ a, F a '' (X a).carrier, IsLocallyCube k (⋃ a, F a '' (X a).carrier) p := by
    intro p hp
    obtain ⟨a, ha⟩ := mem_iUnion.1 hp
    refine isLocallyCube_of_sameGerm (sameGerm_iff.2 ⟨_, subset_iUnion _ a, _, subset_rfl, ?_,
      self_mem_nhdsWithin, (e a).symm, ha, rfl⟩) ((X a).isLocallyCube _ ((e a).symm ⟨p, ha⟩).2)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isClosed_iUnion_of_finite
      fun b : {b // b ≠ a} => (hc b).isClosed).isOpen_compl.mem_nhds (x := p) fun hp => by
        obtain ⟨b, hb⟩ := mem_iUnion.1 hp
        exact b.2 (hne _ _ p hb ha))] with z hz hza
    obtain ⟨b, hb⟩ := mem_iUnion.1 hz
    by_cases hba : b = a
    · exact hba ▸ hb
    · exact absurd (mem_iUnion.2 ⟨⟨b, hba⟩, hb⟩) hza
  let u := Manifold.ofSetHomeo _ (isCompact_iUnion hc) hcube
  refine ⟨Manifold.ofSet _ (isCompact_iUnion hc) hcube,
    fun a => u ∘ inclusion (subset_iUnion _ a) ∘ e a,
    fun a => u.isPL.comp ((isPL_inclusion _).comp (e a).isPL), ?_, fun z => ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ hxy
    have hxy := congrArg Subtype.val (EquivLike.injective u hxy)
    obtain rfl := hne a b _ (e a x).2 (hxy ▸ (e b y).2)
    exact congrArg (Sigma.mk a) (EquivLike.injective (e a) (Subtype.ext hxy))
  · obtain ⟨⟨p, hp⟩, rfl⟩ := EquivLike.surjective u z
    obtain ⟨a, ha⟩ := mem_iUnion.1 hp
    exact ⟨⟨a, (e a).symm ⟨p, ha⟩⟩, by simp⟩

namespace IsSum

variable {X Y Z : Manifold k} {i : X → Z} {j : Y → Z}

/-- The summands may be exchanged. -/
theorem symm (h : Manifold.IsSum i j) : Manifold.IsSum j i :=
  ⟨h.isPL_right, h.isPL_left, h.injective_right, h.injective_left, h.isCompl_range.symm⟩

/-- The summands are disjoint. -/
theorem left_ne_right (h : Manifold.IsSum i j) (x : X) (y : Y) : i x ≠ j y := fun hxy =>
  disjoint_left.1 h.isCompl_range.disjoint (mem_range_self x) (hxy ▸ mem_range_self y)

/-- The summands fill the disjoint union. -/
theorem exists_left_or_right (h : Manifold.IsSum i j) (z : Z) : (∃ x, i x = z) ∨ ∃ y, j y = z := by
  have : z ∈ range i ⊔ range j := by rw [h.isCompl_range.sup_eq_top]; trivial
  exact this

/-- The disjoint union of two manifolds as the disjoint union of a family. -/
theorem isDisjointUnion (h : Manifold.IsSum i j) :
    IsDisjointUnion (X := fun b => cond b X Y) (Bool.rec j i) where
  isPL := Bool.rec h.isPL_right h.isPL_left
  bijective := by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨_ | _, x⟩ ⟨_ | _, y⟩ hxy
      · exact congrArg (Sigma.mk false) (h.injective_right hxy)
      · exact absurd hxy.symm (left_ne_right h _ _)
      · exact absurd hxy (left_ne_right h _ _)
      · exact congrArg (Sigma.mk true) (h.injective_left hxy)
    · rcases exists_left_or_right h z with ⟨x, hx⟩ | ⟨y, hy⟩
      exacts [⟨⟨true, x⟩, hx⟩, ⟨⟨false, y⟩, hy⟩]

/-- A summand has in the disjoint union the germs it has by itself. -/
theorem sameGerm_left (h : Manifold.IsSum i j) (x : X) :
    SameGerm X.carrier (x : Fin X.ambientDim → ℝ) Z.carrier (i x : Fin Z.ambientDim → ℝ) :=
  (isDisjointUnion h).sameGerm (a := true) x

omit [FiniteDimensional ℝ W] in
/-- A map on the disjoint union is piecewise linear if it is so on the summands. -/
theorem isPL_of_comp (h : Manifold.IsSum i j) {Q : Set W} {u : Z → Q} (hi : IsPL (u ∘ i))
    (hj : IsPL (u ∘ j)) : IsPL u :=
  (isDisjointUnion h).isPL_of_comp (Bool.rec hj hi)

omit [FiniteDimensional ℝ W] in
/-- Piecewise-linear maps on the summands combine to one on the disjoint union. -/
theorem exists_desc (h : Manifold.IsSum i j) {Q : Set W} {f : X → Q} {g : Y → Q} (hf : IsPL f)
    (hg : IsPL g) : ∃ u : Z → Q, IsPL u ∧ (∀ x, u (i x) = f x) ∧ ∀ y, u (j y) = g y := by
  obtain ⟨u, hu, huf⟩ := (isDisjointUnion h).exists_desc (f := Bool.rec g f) (Bool.rec hg hf)
  exact ⟨u, hu, huf true, huf false⟩

end IsSum

/-- Two compact manifolds of the same dimension have a disjoint union. -/
theorem exists_isSum (X Y : Manifold k) :
    ∃ (Z : Manifold k) (i : X → Z) (j : Y → Z), Manifold.IsSum i j := by
  obtain ⟨Z, i, h⟩ := exists_isDisjointUnion fun b => cond b X Y
  refine ⟨Z, i true, i false, h.isPL true, h.isPL false, h.injective true, h.injective false,
    disjoint_left.2 ?_, codisjoint_iff.2 (eq_univ_of_forall fun z => ?_)⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    cases congrArg Sigma.fst (h.eq_of_apply_eq hy)
  · obtain ⟨_ | _, x, rfl⟩ := h.exists_eq z
    exacts [.inr ⟨x, rfl⟩, .inl ⟨x, rfl⟩]

end PLTopology
