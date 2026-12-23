import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BoxDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscLocalInverse

/-!
# Unions of boxes in embedded discs

The images in a manifold of finite disjoint families of open boxes in embedded discs are images of
embeddings of discs, are closed under intersection, and contain every finite set of points in the
image of the discs, inside any given neighbourhood.

## Main definitions

* `Canon.FramedEmbeddingFamily.IsBoxUnion`

## Main results

* `Canon.FramedEmbeddingFamily.isOpen_range_toFun`
* `Canon.FramedEmbeddingFamily.IsBoxUnion.inter`
* `Canon.FramedEmbeddingFamily.exists_isBoxUnion_of_finite`
-/

open Set Metric

namespace Canon.FramedEmbeddingFamily

variable {n c : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E}

/-- The images of the discs of a framed embedding form an open subset. -/
theorem isOpen_range_toFun (j : FramedEmbeddingFamily M c 0) :
    IsOpen (range fun p : Fin c × Disc n ↦ j.toFun p.1 p.2 base) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨⟨i, x⟩, rfl⟩
  obtain ⟨W, ψ, hW, hmem, -, hψ⟩ := exists_localInverse j i x base
  refine ⟨Subtype.val ⁻¹' W, fun p hp ↦ ?_, hW.preimage continuous_subtype_val, hmem⟩
  obtain ⟨h, e⟩ := hψ p hp
  exact ⟨(i, ⟨ψ p, h⟩), e⟩

/-- The image of a box in one of the discs. -/
def boxImage (j : FramedEmbeddingFamily M c 0) (a : Fin c × (Fin n → ℝ) × (Fin n → ℝ)) :
    Set M.carrier :=
  (fun y ↦ j.toFun a.1 y base) '' {y | y.1 ∈ BallDiscs.box a.2.1 a.2.2}

/-- A subset is the image of finitely many disjoint open boxes in the discs. -/
def IsBoxUnion (j : FramedEmbeddingFamily M c 0) (W : Set M.carrier) : Prop :=
  ∃ S : Finset (Fin c × (Fin n → ℝ) × (Fin n → ℝ)),
    (∀ a ∈ S, (∀ v, a.2.1 v < a.2.2 v) ∧ BallDiscs.box a.2.1 a.2.2 ⊆ ball 0 1) ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.1 = b.1 →
      Disjoint (BallDiscs.box a.2.1 a.2.2) (BallDiscs.box b.2.1 b.2.2)) ∧
    W = ⋃ a ∈ S, boxImage j a

variable {j : FramedEmbeddingFamily M c 0} {W W' : Set M.carrier}

/-- A union of boxes is the image of a framed embedding of discs. -/
theorem IsBoxUnion.exists_range_eq (h : IsBoxUnion j W) :
    ∃ (m : ℕ) (j' : FramedEmbeddingFamily M m 0),
      range (fun p : Fin m × Disc n ↦ j'.toFun p.1 p.2 base) = W := by
  obtain ⟨S, hS, hdis, rfl⟩ := h
  let e : Fin S.card ≃ S := S.equivFin.symm
  obtain ⟨j', hj'⟩ := exists_range_eq_boxes j (fun a ↦ (e a).1.1) (fun a ↦ (e a).1.2.1)
    (fun a ↦ (e a).1.2.2) (fun a ↦ (hS _ (e a).2).1) (fun a ↦ (hS _ (e a).2).2)
    fun a a' hne ht ↦ hdis _ (e a).2 _ (e a').2 (fun h ↦ hne (e.injective (Subtype.ext h))) ht
  refine ⟨S.card, j', hj'.trans (subset_antisymm (iUnion_subset fun a p hp ↦
    mem_iUnion₂.2 ⟨_, (e a).2, hp⟩) fun p hp ↦ ?_)⟩
  obtain ⟨a, ha, hp⟩ := mem_iUnion₂.1 hp
  exact mem_iUnion.2 ⟨e.symm ⟨a, ha⟩, by rw [e.apply_symm_apply]; exact hp⟩

theorem IsBoxUnion.isOpen (h : IsBoxUnion j W) : IsOpen W := by
  obtain ⟨m, j', rfl⟩ := h.exists_range_eq
  exact isOpen_range_toFun j'

theorem box_inter_box (lo lo' hi hi' : Fin n → ℝ) :
    BallDiscs.box lo hi ∩ BallDiscs.box lo' hi' =
      BallDiscs.box (fun v ↦ max (lo v) (lo' v)) fun v ↦ min (hi v) (hi' v) :=
  Set.ext fun _ ↦ ⟨fun h v ↦ ⟨max_lt (h.1 v).1 (h.2 v).1, lt_min (h.1 v).2 (h.2 v).2⟩,
    fun h ↦ ⟨fun v ↦ ⟨(max_lt_iff.1 (h v).1).1, (lt_min_iff.1 (h v).2).1⟩,
      fun v ↦ ⟨(max_lt_iff.1 (h v).1).2, (lt_min_iff.1 (h v).2).2⟩⟩⟩

open Classical in
/-- Two unions of boxes in the same discs meet in one. -/
theorem IsBoxUnion.inter (h : IsBoxUnion j W) (h' : IsBoxUnion j W') : IsBoxUnion j (W ∩ W') := by
  obtain ⟨S, hS, hdis, rfl⟩ := h
  obtain ⟨S', hS', hdis', rfl⟩ := h'
  let f : (Fin c × (Fin n → ℝ) × (Fin n → ℝ)) × (Fin c × (Fin n → ℝ) × (Fin n → ℝ)) →
      Fin c × (Fin n → ℝ) × (Fin n → ℝ) := fun q ↦
    (q.1.1, fun v ↦ max (q.1.2.1 v) (q.2.2.1 v), fun v ↦ min (q.1.2.2 v) (q.2.2.2 v))
  let R := (S ×ˢ S').filter fun q ↦ q.1.1 = q.2.1 ∧ ∀ v, (f q).2.1 v < (f q).2.2 v
  have hbox : ∀ q, BallDiscs.box (f q).2.1 (f q).2.2 =
      BallDiscs.box q.1.2.1 q.1.2.2 ∩ BallDiscs.box q.2.2.1 q.2.2.2 :=
    fun q ↦ (box_inter_box _ _ _ _).symm
  refine ⟨R.image f, ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ q hq rfl
    obtain ⟨hq, -, hlt⟩ := Finset.mem_filter.1 hq
    exact ⟨hlt, (hbox q).le.trans (inter_subset_left.trans (hS _ (Finset.mem_product.1 hq).1).2)⟩
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ q hq rfl _ q' hq' rfl hne (ht : q.1.1 = q'.1.1)
    obtain ⟨hq, hqt, -⟩ := Finset.mem_filter.1 hq
    obtain ⟨hq', hqt', -⟩ := Finset.mem_filter.1 hq'
    rw [hbox, hbox]
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hq
    obtain ⟨h₁', h₂'⟩ := Finset.mem_product.1 hq'
    by_cases he : q.1 = q'.1
    · have he' : q.2 ≠ q'.2 := fun e ↦ hne (congrArg f (Prod.ext he e))
      exact (hdis' _ h₂ _ h₂' he' (hqt.symm.trans (ht.trans hqt'))).mono inter_subset_right
        inter_subset_right
    · exact (hdis _ h₁ _ h₁' he ht).mono inter_subset_left inter_subset_left
  · refine subset_antisymm ?_ (iUnion₂_subset fun a ha ↦ ?_)
    · rintro p ⟨hp, hp'⟩
      obtain ⟨a, ha, y, hy, rfl⟩ := mem_iUnion₂.1 hp
      obtain ⟨b, hb, y', hy', e⟩ := mem_iUnion₂.1 hp'
      obtain ⟨ht, hy₂⟩ := Prod.ext_iff.1 (j.injective base (a₁ := (b.1, y')) (a₂ := (a.1, y)) e)
      obtain rfl : y' = y := hy₂
      have hmem : y'.1 ∈ BallDiscs.box (f (a, b)).2.1 (f (a, b)).2.2 := by
        rw [hbox]; exact ⟨hy, hy'⟩
      exact mem_iUnion₂.2 ⟨f (a, b), Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2
        ⟨Finset.mk_mem_product ha hb, ht.symm, fun v ↦ (hmem v).1.trans (hmem v).2⟩, rfl⟩,
        y', hmem, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨hq, hqt, -⟩ := Finset.mem_filter.1 hq
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hq
      rintro _ ⟨y, hy, rfl⟩
      have hy' := (hbox q).le hy
      exact ⟨mem_iUnion₂.2 ⟨q.1, h₁, y, hy'.1, rfl⟩,
        mem_iUnion₂.2 ⟨q.2, h₂, y, hy'.2, congrArg (fun t ↦ j.toFun t y base) hqt.symm⟩⟩

/-- A neighbourhood of a point of a disc contains a box round it. -/
theorem exists_box_subset {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ O) :
    ∃ r : ℝ, 0 < r ∧ BallDiscs.box (fun v ↦ y v - r) (fun v ↦ y v + r) ⊆ O := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (hO.preimage (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ)) y.ofLp hy
  refine ⟨r, hr, fun z hz ↦ hball (a := z.ofLp) ((dist_pi_lt_iff hr).2 fun v ↦ ?_)⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [(hz v).1, (hz v).2]

open Classical in
/-- Finitely many points in the discs lie in a union of boxes inside any open subset round
them. -/
theorem exists_isBoxUnion_of_finite (j : FramedEmbeddingFamily M c 0) {U : Set M.carrier}
    (hU : IsOpen U) {P : Set M.carrier} (hP : P.Finite) (hPU : P ⊆ U)
    (hPj : P ⊆ range fun p : Fin c × Disc n ↦ j.toFun p.1 p.2 base) :
    ∃ W, IsBoxUnion j W ∧ W ⊆ U ∧ P ⊆ W := by
  let g := fun p : Fin c × Disc n ↦ j.toFun p.1 p.2 base
  have hg : Continuous g := continuous_prod_of_discrete_left.2 fun i ↦
    (continuous_toFun j i).comp (continuous_id.prodMk continuous_const)
  obtain ⟨V, hV, hdisj⟩ := (hP.preimage (f := g) (j.injective base).injOn).t2_separation
  have key : ∀ q : g ⁻¹' P, ∃ r : ℝ, 0 < r ∧
      BallDiscs.box (fun v ↦ q.1.2.1 v - r) (fun v ↦ q.1.2.1 v + r) ⊆
        Subtype.val '' {y : Disc n | (q.1.1, y) ∈ V q.1 ∩ g ⁻¹' U} := fun q ↦
    exists_box_subset (isOpen_ball.isOpenMap_subtype_val _
      (((hV q.1).2.inter (hU.preimage hg)).preimage (Continuous.prodMk_right q.1.1)))
      ⟨q.1.2, ⟨(hV q.1).1, hPU q.2⟩, rfl⟩
  choose r hr hbox using key
  have : Fintype (g ⁻¹' P) := (hP.preimage (f := g) (j.injective base).injOn).fintype
  let f : g ⁻¹' P → Fin c × (Fin n → ℝ) × (Fin n → ℝ) := fun q ↦
    (q.1.1, fun v ↦ q.1.2.1 v - r q, fun v ↦ q.1.2.1 v + r q)
  refine ⟨⋃ a ∈ Finset.univ.image f, boxImage j a,
    ⟨Finset.univ.image f, ?_, ?_, rfl⟩, iUnion₂_subset ?_, fun p hp ↦ ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ q rfl
    exact ⟨fun v ↦ by show q.1.2.1 v - r q < q.1.2.1 v + r q; linarith [hr q],
      (hbox q).trans (image_subset_iff.2 fun y _ ↦ y.2)⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ q rfl _ q' rfl hne (ht : q.1.1 = q'.1.1)
    refine Set.disjoint_left.2 fun z hz hz' ↦ ?_
    obtain ⟨y, hy, rfl⟩ := hbox q hz
    obtain ⟨y', hy', e⟩ := hbox q' hz'
    obtain rfl : y' = y := Subtype.ext e
    exact Set.disjoint_left.1 (hdisj q.2 q'.2 fun h ↦ hne (congrArg f (Subtype.ext h))) hy.1
      (ht ▸ hy'.1)
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ q rfl _ ⟨y, hy, rfl⟩
    obtain ⟨y', hy', e⟩ := hbox q hy
    obtain rfl : y' = y := Subtype.ext e
    exact hy'.2
  · obtain ⟨q, rfl⟩ := hPj hp
    exact mem_iUnion₂.2 ⟨f ⟨q, hp⟩, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, q.2,
      fun v ↦ ⟨sub_lt_self _ (hr _), lt_add_of_pos_right _ (hr _)⟩, rfl⟩

end Canon.FramedEmbeddingFamily
