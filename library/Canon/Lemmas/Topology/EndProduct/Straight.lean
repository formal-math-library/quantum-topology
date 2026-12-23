/-
Embeddings of half-open cylinders that are straight near finitely many lines.
-/
import Canon.Lemmas.Topology.EndProduct.Boundary
import Canon.Lemmas.Topology.EndProduct.Holes

/-!
# Embeddings of half-open cylinders that are straight near some lines

An embedding of half-open cylinders may keep finitely many lines and have an image of constant
height near them.  Then there are discs around these lines over which what it leaves is a product
along the vertical lines.

## Main definitions

* `EndProduct.IsStraightNear`: such an embedding, with the discs in both surfaces.

## Main results

* `EndProduct.IsEndEmbedding.exists_isStraightNear`: the discs in the smaller surface exist.
* `EndProduct.IsStraightNear.isProductAbove`: the vertical product.
* `EndProduct.IsProductAbove.union`: products over two closed sets fit together.
-/

open Set Function Topology TopManifold Metric
open scoped unitInterval

/-- A retract of a homotopy equivalence is a homotopy equivalence. -/
theorem ContinuousMap.HomotopyEquiv.exists_of_retract {A B X Y : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (i : C(A, B)) {a : C(A, X)} {a' : C(X, A)} {b : C(B, Y)}
    {b' : C(Y, B)}
    (h₁ : e.toFun.comp a = b.comp i) (h₂ : i.comp a' = b'.comp e.toFun) (ha : a'.comp a = .id A)
    (hb : b'.comp b = .id B) : ∃ e' : ContinuousMap.HomotopyEquiv A B, e'.toFun = i := by
  refine ⟨⟨i, (a'.comp e.invFun).comp b, ?_, ?_⟩, rfl⟩
  · have h := (Homotopic.refl a').comp (e.left_inv.comp (.refl a))
    rw [comp_assoc, comp_assoc, ← h₁]
    rwa [comp_assoc, id_comp, ha] at h
  · have h := (Homotopic.refl b').comp (e.right_inv.comp (.refl b))
    rw [comp_assoc, ← comp_assoc, h₂]
    rwa [comp_assoc, id_comp, hb] at h

namespace EndProduct

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1}

/-- An embedding of half-open cylinders restricts to parts that it keeps. -/
theorem IsEndEmbedding.restrict (hj : IsEndEmbedding j) {A : Set X} {C : Set Y}
    (h : ∀ q, (j q).1 ∈ A ↔ q.1 ∈ C) : IsEndEmbedding fun q : C × Ioc (0 : ℝ) 1 =>
      ((⟨(j (q.1, q.2)).1, (h (q.1, q.2)).2 q.1.2⟩ : A), (j (q.1, q.2)).2) := by
  have hjc := hj.isClosedEmbedding.continuous
  have hA : IsEmbedding (Prod.map Subtype.val id : A × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1) :=
    IsEmbedding.subtypeVal.prodMap .id
  have hC : IsEmbedding (Prod.map Subtype.val id : C × Ioc (0 : ℝ) 1 → Y × Ioc (0 : ℝ) 1) :=
    IsEmbedding.subtypeVal.prodMap .id
  have himage : ∀ T : Set ℝ, (fun q : C × Ioc (0 : ℝ) 1 =>
      ((⟨(j (q.1, q.2)).1, (h (q.1, q.2)).2 q.1.2⟩ : A), (j (q.1, q.2)).2)) '' {q | (q.2 : ℝ) ∈ T} =
        Prod.map Subtype.val id ⁻¹' (j '' {q | (q.2 : ℝ) ∈ T}) := fun T => by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, q.2), hq, rfl⟩
    · rintro ⟨q, hq, e⟩
      have hqC : q.1 ∈ C := (h q).1 (by rw [e]; exact p.1.2)
      exact ⟨(⟨q.1, hqC⟩, q.2), hq, hA.injective e⟩
  refine ⟨⟨.of_comp (by fun_prop) hA.continuous (hj.isClosedEmbedding.isEmbedding.comp hC), ?_⟩, ?_,
    fun q => hj.lt_one _, ?_⟩
  · have := himage univ
    simp only [mem_univ, Set.ofPred_true, image_univ] at this
    rw [this]
    exact hj.isClosedEmbedding.isClosed_range.preimage hA.continuous
  · exact himage (Iio 1) ▸ hj.isOpen_image.preimage hA.continuous
  · obtain ⟨ε, hε, hε'⟩ := hj.exists_mem_range
    refine ⟨ε, hε, fun p hp => ?_⟩
    have := himage univ
    simp only [mem_univ, Set.ofPred_true, image_univ] at this
    rw [this]
    exact hε' _ hp

/-- Over an open set where the image of the smaller cylinder lies below a fixed height, the image of
its top lies at this height. -/
theorem IsEndEmbedding.mem_range_iff_le (hj : IsEndEmbedding j) {U : Set X} (hU : IsOpen U)
    {r : Ioo (0 : ℝ) 1} (h : ∀ x ∈ U, ∀ t, (x, t) ∈ j '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < r) {x : X}
    (hx : x ∈ U) (t : Ioc (0 : ℝ) 1) : (x, t) ∈ range j ↔ (t : ℝ) ≤ r := by
  have hcl : ∀ u : Ioc (0 : ℝ) 1, closure (Iio u) = Iic u := fun u => closure_Iio'
    ⟨⟨u / 2, half_pos u.2.1, (half_le_self u.2.1.le).trans u.2.2⟩, half_lt_self u.2.1⟩
  constructor
  · rintro ⟨q, hq⟩
    by_contra ht
    have hcl' : q ∈ closure {q : Y × Ioc (0 : ℝ) 1 | (q.2 : ℝ) < 1} := by
      rw [show {q : Y × Ioc (0 : ℝ) 1 | (q.2 : ℝ) < 1} = univ ×ˢ Iio ⟨1, one_pos, le_rfl⟩ by
        ext; simp [← Subtype.coe_lt_coe], closure_prod_eq, hcl]
      exact ⟨subset_closure trivial, q.2.2.2⟩
    have h1 := image_closure_subset_closure_image hj.isClosedEmbedding.continuous
      (mem_image_of_mem j hcl')
    have hW : IsOpen {p : X × Ioc (0 : ℝ) 1 | p.1 ∈ U ∧ (r : ℝ) < p.2} :=
      (hU.preimage continuous_fst).inter (isOpen_lt continuous_const
        (continuous_subtype_val.comp continuous_snd))
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 h1 _ hW (by rw [hq]; exact ⟨hx, not_le.1 ht⟩)
    exact hp.2.not_gt ((h p.1 hp.1 p.2).1 hp')
  · intro ht
    have hc : IsClosed {s : Ioc (0 : ℝ) 1 | (x, s) ∈ range j} :=
      hj.isClosedEmbedding.isClosed_range.preimage (by fun_prop)
    have hs : Iio (⟨r, r.2.1, r.2.2.le⟩ : Ioc (0 : ℝ) 1) ⊆ {s | (x, s) ∈ range j} :=
      fun s hs => image_subset_range _ _ ((h x hx s).2 hs)
    exact hc.closure_subset_iff.2 hs (by rw [hcl]; exact ht)

section Union

variable {A B : Set X} {Φ Φ' : X × I → X × Ioc (0 : ℝ) 1}

omit [TopologicalSpace Y] in
/-- A product structure over a set only depends on the values there. -/
theorem IsProductAbove.congr (h : IsProductAbove j A Φ) (e : EqOn Φ Φ' (A ×ˢ univ)) :
    IsProductAbove j A Φ' := by
  refine ⟨h.continuousOn.congr e.symm, h.injOn.congr e, ?_, fun x hx => ?_, ?_⟩
  · rw [← e.image_eq, h.image_eq]
  · rw [← e ⟨hx, trivial⟩, h.apply_one x hx]
  · rw [← (e.mono (prod_mono_right (subset_univ _))).image_eq, h.image_zero]

omit [TopologicalSpace Y] in
/-- Product structures over two closed sets make one over the union, when the lines over the first
set stay off the second one, or lie over it. -/
theorem IsProductAbove.union (h : IsProductAbove j A Φ) (h' : IsProductAbove j B Φ)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : ∀ x ∈ A, ∀ t, (Φ (x, t)).1 ∈ B → x ∈ B) :
    IsProductAbove j (A ∪ B) Φ := by
  have key : ∀ p ∈ A ×ˢ univ, ∀ q ∈ B ×ˢ univ, Φ p = Φ q → p = q := fun p hp q hq e => by
    have hq' := (h'.image_eq.le (mem_image_of_mem Φ hq)).1.1
    exact h'.injOn ⟨hAB p.1 hp.1 p.2 (by rwa [← e] at hq'), trivial⟩ hq e
  refine ⟨?_, ?_, ?_, fun x hx => hx.elim (h.apply_one x) (h'.apply_one x), ?_⟩
  · rw [union_prod]
    exact h.continuousOn.union_of_isClosed h'.continuousOn (hA.prod isClosed_univ)
      (hB.prod isClosed_univ)
  · rw [union_prod]
    rintro p (hp | hp) q (hq | hq) e
    · exact h.injOn hp hq e
    · exact key p hp q hq e
    · exact (key q hq p hp e.symm).symm
    · exact h'.injOn hp hq e
  · rw [union_prod, image_union, h.image_eq, h'.image_eq, union_prod, union_sdiff_distrib]
  · rw [union_prod, image_union, h.image_zero, h'.image_zero, union_prod, union_inter_distrib_right]

end Union

/-- The embedding `j` is straight near the centres of the discs `φ`: over these discs the image of
the smaller cylinder lies below the height `r`, so that the discs `ψ` lie below them, and the lines
over the centres are kept. -/
structure IsStraightNear {ι E : Type*} [TopologicalSpace ι] [NormedAddCommGroup E]
    (j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1) (φ : ι × E → X) (ψ : ι × E → Y)
    (r : Ioo (0 : ℝ) 1) : Prop where
  isOpenEmbedding : IsOpenEmbedding φ
  isOpenEmbedding_below : IsOpenEmbedding ψ
  mem_image_iff : ∀ p t, (φ p, t) ∈ j '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < r
  apply_one : ∀ p, j (ψ p, ⟨1, one_pos, le_rfl⟩) = (φ p, ⟨r, r.2.1, r.2.2.le⟩)
  mem_centre_iff : ∀ q, (j q).1 ∈ φ '' {p | p.2 = 0} ↔ q.1 ∈ ψ '' {p | p.2 = 0}

variable {ι E : Type*} [TopologicalSpace ι] [NormedAddCommGroup E] {φ : ι × E → X} {ψ : ι × E → Y}
  {r : Ioo (0 : ℝ) 1}

/-- Over the discs the image of the top lies at the height `r`. -/
theorem IsStraightNear.mem_range_iff (h : IsStraightNear j φ ψ r) (hj : IsEndEmbedding j)
    (p : ι × E) (t : Ioc (0 : ℝ) 1) : (φ p, t) ∈ range j ↔ (t : ℝ) ≤ r :=
  hj.mem_range_iff_le h.isOpenEmbedding.isOpen_range (forall_mem_range.2 h.mem_image_iff)
    (mem_range_self p) t

/-- The image of the top meets the parts of the discs above the same parts of the discs below. -/
theorem IsEndEmbedding.fst_apply_one_mem_iff (hj : IsEndEmbedding j) (hφ : IsOpenEmbedding φ)
    (h : ∀ p t, (φ p, t) ∈ j '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < r)
    (hψ : ∀ p, j (ψ p, ⟨1, one_pos, le_rfl⟩) = (φ p, ⟨r, r.2.1, r.2.2.le⟩)) (S : Set (ι × E))
    (y : Y) :
    (j (y, ⟨1, one_pos, le_rfl⟩)).1 ∈ φ '' S ↔ y ∈ ψ '' S := by
  constructor
  · rintro ⟨p, hp, e⟩
    have h1 : j (y, ⟨1, one_pos, le_rfl⟩) = (φ p, (j (y, ⟨1, one_pos, le_rfl⟩)).2) :=
      Prod.ext e.symm rfl
    have h2 : ((j (y, ⟨1, one_pos, le_rfl⟩)).2 : ℝ) = r :=
      le_antisymm ((hj.mem_range_iff_le hφ.isOpen_range (forall_mem_range.2 h) (mem_range_self p)
        _).1 (h1 ▸ mem_range_self _))
        (not_lt.1 fun h' => hj.apply_one_mem y (by rw [h1]; exact (h p _).2 h'))
    have h3 : (ψ p, (⟨1, one_pos, le_rfl⟩ : Ioc (0 : ℝ) 1)) = (y, ⟨1, one_pos, le_rfl⟩) :=
      hj.isClosedEmbedding.injective ((hψ p).trans (Prod.ext e (Subtype.ext h2.symm)))
    exact ⟨p, hp, congrArg Prod.fst h3⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, by rw [hψ]⟩

/-- Over the discs what is left is a product along the vertical lines. -/
theorem IsStraightNear.isProductAbove (h : IsStraightNear j φ ψ r) (hj : IsEndEmbedding j)
    {S : Set X} (hS : S ⊆ range φ) {Φ : X × I → X × Ioc (0 : ℝ) 1}
    (hΦ : ∀ x ∈ S, ∀ t, Φ (x, t) =
      (x, heightBetween ⟨r, r.2.1, r.2.2.le⟩ ⟨1, one_pos, le_rfl⟩ t)) : IsProductAbove j S Φ := by
  refine isProductAbove_of_height continuousOn_const (fun _ _ => r.2.2) (fun x hx t => ?_)
    (fun x hx t => ?_) hΦ
  · obtain ⟨q, rfl⟩ := hS hx
    exact h.mem_image_iff q t
  · obtain ⟨q, rfl⟩ := hS hx
    constructor
    · rintro ⟨⟨y, s⟩, hs, e⟩
      obtain rfl : s = ⟨1, one_pos, le_rfl⟩ := Subtype.ext hs
      refine Subtype.ext (le_antisymm ((h.mem_range_iff hj q t).1 ⟨_, e⟩) (not_lt.1 fun h' => ?_))
      exact hj.apply_one_mem y (by rw [e]; exact (h.mem_image_iff q t).2 h')
    · rintro rfl
      exact ⟨_, rfl, h.apply_one q⟩

/-- The discs below exist. -/
theorem IsEndEmbedding.exists_isStraightNear (hj : IsEndEmbedding j) (hφ : IsOpenEmbedding φ)
    (h : ∀ p t, (φ p, t) ∈ j '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < r) {C : Set Y}
    (hC : ∀ q, (j q).1 ∈ φ '' {p | p.2 = 0} ↔ q.1 ∈ C) :
    ∃ ψ : ι × E → Y, IsStraightNear j φ ψ r := by
  have h1 : ∀ p, ∃ y, j (y, ⟨1, one_pos, le_rfl⟩) = (φ p, ⟨r, r.2.1, r.2.2.le⟩) := fun p =>
    exists_apply_one_eq (fun h' => lt_irrefl _ ((h p _).1 h')) ((hj.mem_range_iff_le
      hφ.isOpen_range (forall_mem_range.2 h) (mem_range_self p) _).2 le_rfl)
  choose ψ hψ using h1
  have hψr := hj.fst_apply_one_mem_iff hφ h hψ
  have he : IsEmbedding fun y => j (y, ⟨1, one_pos, le_rfl⟩) :=
    hj.isClosedEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft _)
  have hψ' : (fun y => j (y, ⟨1, one_pos, le_rfl⟩)) ∘ ψ = fun p => (φ p, ⟨r, r.2.1, r.2.2.le⟩) :=
    funext hψ
  have hψc : Continuous ψ := he.isInducing.continuous_iff.2 (by
    rw [hψ']
    have := hφ.continuous
    fun_prop)
  refine ⟨ψ, hφ, ⟨.of_comp hψc he.continuous ?_, ?_⟩, h, hψ, fun q => ?_⟩
  · rw [hψ']
    exact (isEmbedding_prodMkLeft _).comp hφ.isEmbedding
  · convert hφ.isOpen_range.preimage (continuous_fst.comp he.continuous) using 1
    exact Set.ext fun y => by simpa using (hψr univ y).symm
  · exact (hC q).trans ((hC (q.1, ⟨1, one_pos, le_rfl⟩)).symm.trans (hψr _ _))

end EndProduct
