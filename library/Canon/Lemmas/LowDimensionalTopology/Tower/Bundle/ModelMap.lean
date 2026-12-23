/-
The map of a complex with a product part onto the complex over a model.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.LabelList
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ProductMap

/-!
# The map onto the complex over a model

The simplices with a label outside the product keep their labels, and over each triangle of the
model stand the six simplices of the staircase.  A point inside the product goes to its image over
the model, another to the same weights.  This is one to one onto.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.BaseModel.modelSimplices`, `modelMap`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.BaseModel.bijOn_modelMap`, `modelMap_eq_push`,
  `card_modelSimplices`.
-/

open Set Function Manifold3
open NormalSurfaces.Haken (memberFace)

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

namespace ProductLabels

variable {Φ : Type} {B : FlagSurface Φ} {n : ℕ} (L : ProductLabels B n)

/-- A point all of whose labels are of the product. -/
def IsInside (x : Fin n → ℝ) : Prop :=
  ∀ i, x i ≠ 0 → i ∈ L.range

/-- A label outside the product or over a special cell. -/
def IsFixed (Ml : List (List ℕ)) (i : Fin n) : Prop :=
  i ∉ L.range ∨ ∃ φ k l, L.IsSpecial Ml k φ ∧ L.lab φ k l = i

open scoped Classical in
/-- The simplices with a label outside the product. -/
def outsideMembers (Ml : List (List ℕ)) : Finset (List ℕ) :=
  Ml.toFinset.filter fun m => ∃ j ∈ m, ∀ i ∈ L.range, (i : ℕ) ≠ j

theorem card_outsideMembers_le (Ml : List (List ℕ)) :
    (L.outsideMembers Ml).card ≤ {m | m ∈ Ml ∧ ∃ j ∈ m, ∀ i ∈ L.range, (i : ℕ) ≠ j}.ncard := by
  classical
  rw [← ncard_coe_finset]
  exact ncard_le_ncard (fun m hm => by simpa [outsideMembers] using hm)
    (Ml.toFinset.finite_toSet.subset fun m hm => List.mem_toFinset.2 hm.1)

end ProductLabels

variable {Φ : Type} {B : FlagSurface Φ} [Fintype B.CellPoint] [DecidableEq B.CellPoint]
  {d : ℕ × List (List ℕ)} {L : ProductLabels B (d.1 + 1)} {s K : ℕ}

namespace ProductLabels

omit [Fintype B.CellPoint] [DecidableEq B.CellPoint] in
theorem exists_outside {x : Fin (d.1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace d)
    (hI : ¬ L.IsInside x) :
    ∃ m ∈ L.outsideMembers d.2, x ∈ weightsOn (memberFace d m) := by
  obtain ⟨i, hi, hout⟩ := by simpa [IsInside] using hI
  obtain ⟨m, hm, hxm⟩ := mem_tetrahedraSpace_iff.1 hx
  refine ⟨m, ?_, hxm⟩
  simp only [outsideMembers, Finset.mem_filter, List.mem_toFinset]
  exact ⟨hm, i, mem_memberFace.1 (by_contra fun h => hi (hxm.2.2 i h)),
    fun j hj e => hout (Fin.ext e ▸ hj)⟩

omit [Fintype B.CellPoint] [DecidableEq B.CellPoint] in
/-- The labels in a simplex with a label outside are fixed. -/
theorem isFixed_of_mem_outside {m : List ℕ} (hm : m ∈ L.outsideMembers d.2)
    {i : Fin (d.1 + 1)} (hi : (i : ℕ) ∈ m) : L.IsFixed d.2 i := by
  simp only [outsideMembers, Finset.mem_filter, List.mem_toFinset] at hm
  by_cases h : i ∈ L.range
  · obtain ⟨φ, k, l, rfl⟩ := h
    exact .inr ⟨φ, k, l, ⟨m, hm.1, hm.2, l, hi⟩, rfl⟩
  · exact .inl h

/-- **A point inside is over a flag.** -/
theorem exists_flagPoint (hL : L.IsSeparatedPart d.2) {x : Fin (d.1 + 1) → ℝ}
    (hx : x ∈ tetrahedraSpace d) (hI : L.IsInside x) :
    ∃ φ y z, y ∈ weightsOn (B.flagCells φ) ∧ |z| ≤ 1 ∧ x = L.flagPoint φ y z := by
  classical
  obtain ⟨m, hm, hxm⟩ := mem_tetrahedraSpace_iff.1 hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    simpa [h] using hxm.2.1
  have hmem : ∀ i, x i ≠ 0 → (i : ℕ) ∈ m := fun i hi =>
    mem_memberFace.1 (by_contra fun h => hi (hxm.2.2 i h))
  obtain ⟨φ, c, hc, hset⟩ := hL.mem_chain m hm ⟨i, hI i hi, hmem i hi⟩
  have hsupp : ∀ i, x i ≠ 0 → ∃ p ∈ c, L.flagLabel φ p = i := fun i hi => by
    simpa [flagLabel] using hset.le ⟨hI i hi, hmem i hi⟩
  set W := x ∘ L.flagLabel φ
  have hW : ∀ p q, W p ≠ 0 → W q ≠ 0 → IsBelow p q ∨ IsBelow q p := fun p q hp hq => by
    obtain ⟨p', hp', ep⟩ := hsupp _ hp
    obtain ⟨q', hq', eq⟩ := hsupp _ hq
    obtain rfl := L.flagLabel_injective φ ep
    obtain rfl := L.flagLabel_injective φ eq
    refine (hc.imp fun h => Or.inl h).forall_of_forall_of_flip (fun a _ => ?_)
      (hc.imp fun h => Or.inr h) hp' hq'
    exact .inl ⟨le_rfl, .inr rfl⟩
  obtain ⟨b, j, hbj⟩ := exists_stairCells hW
  obtain ⟨Y, z, hY, hsum, hz, he⟩ := exists_eq_stairPoint (L.flagLabel_injective φ)
    (b := b) (j := j) (x := x) ⟨hxm.1, hxm.2.1, fun i hi => by
      by_contra h
      obtain ⟨p, -, rfl⟩ := hsupp i h
      exact hi (Finset.mem_image_of_mem _ (hbj p h))⟩
  refine ⟨φ, pushWeights (B.cellPoint φ) Y, z, ?_, hz, ?_⟩
  · have hsub : Finset.univ.image (B.cellPoint φ) = B.flagCells φ := Finset.ext fun p => by
      simp [B.mem_flagCells]
    rw [← hsub, ← image_pushWeights (B.cellPoint_injective φ).injOn]
    exact mem_image_of_mem _ ⟨hY, hsum, fun k hk => absurd (Finset.mem_univ k) hk⟩
  · rw [he, flagPoint, show pushWeights (B.cellPoint φ) Y ∘ B.cellPoint φ = Y from
      funext fun k => pushWeights_apply_of_injective (B.cellPoint_injective φ) Y k]

/-- Points over flags lie in the space, inside. -/
theorem flagPoint_mem (hP : L.IsPartOf d.2) {φ : Φ} {y : B.CellPoint → ℝ}
    (hy : y ∈ weightsOn (B.flagCells φ)) (z : ℝ) :
    L.flagPoint φ y z ∈ tetrahedraSpace d ∧ L.IsInside (L.flagPoint φ y z) := by
  classical
  obtain ⟨c, hc, hmem⟩ := exists_chainList
    (s := Finset.univ.filter fun p => stair (y ∘ B.cellPoint φ) z p ≠ 0) fun p hp q hq =>
      isBelow_of_stair_ne_zero (fun k => hy.1 _) (Finset.mem_filter.1 hp).2
        (Finset.mem_filter.1 hq).2
  obtain ⟨m, hm, hlab⟩ := hP.chain_mem φ c hc
  refine ⟨mem_tetrahedraSpace_iff.2 ⟨m, hm, ?_⟩, fun i hi => ?_⟩
  · obtain ⟨h0, h1, hz⟩ := stairPoint_mem (lam := L.flagLabel φ) (z := z) (fun k => hy.1 _)
      (sum_comp hy (B.cellPoint_injective φ) (flagCells_subset_range φ))
      (s := Finset.univ.filter fun p => stair (y ∘ B.cellPoint φ) z p ≠ 0)
      fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩
    refine ⟨h0, h1, fun i hi => hz i fun g => hi ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 g
    exact mem_memberFace.2 (hlab p ((hmem p).2 hp))
  · obtain ⟨k, l, rfl, -, -⟩ := exists_of_stairPoint_ne_zero hi
    exact ⟨φ, k, l, rfl⟩

end ProductLabels

namespace BaseModel

variable (M : BaseModel L (L.IsSpecialCell d.2) s K)

open scoped Classical in
/-- **The simplices over the model.** -/
def modelSimplices : Finset (Finset (Fin (d.1 + 1) ⊕ M.Vertex × Level)) :=
  (L.outsideMembers d.2).image (fun m => (memberFace d m).image Sum.inl) ∪
    (Finset.univ : Finset (M.tri × Bool × Fin 3)).image fun x =>
      (stairCells x.2.1 x.2.2).image (M.triLabel x.1)

open scoped Classical in
/-- **The map onto the complex over the model.** -/
def modelMap (x : Fin (d.1 + 1) → ℝ) : Fin (d.1 + 1) ⊕ M.Vertex × Level → ℝ :=
  if h : ∃ a, M.IsImage x a then h.choose else pushWeights Sum.inl x

theorem card_modelSimplices : M.modelSimplices.card ≤
    {m | m ∈ d.2 ∧ ∃ j ∈ m, ∀ i ∈ L.range, (i : ℕ) ≠ j}.ncard + 6 * s := by
  classical
  refine (Finset.card_union_le _ _).trans (add_le_add
    (Finset.card_image_le.trans (L.card_outsideMembers_le _)) (Finset.card_image_le.trans ?_))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
    Fintype.card_fin]
  have := M.card_tri
  omega

variable {M} (hd : IsTetrahedronList d) (hL : L.IsSeparatedPart d.2) (hM : M.HasLoneVertices)

include hd hL hM in
theorem card_of_mem_modelSimplices {t : Finset (Fin (d.1 + 1) ⊕ M.Vertex × Level)}
    (ht : t ∈ M.modelSimplices) : t.card = 4 := by
  classical
  rw [modelSimplices, Finset.mem_union, Finset.mem_image, Finset.mem_image] at ht
  rcases ht with ⟨m, hm, rfl⟩ | ⟨⟨μ, b, j⟩, -, rfl⟩
  · have hm' : m ∈ d.2 := List.mem_toFinset.1 (Finset.mem_filter.1 hm).1
    obtain ⟨hlen, hnd, hle⟩ := hd m hm'
    rw [Finset.card_image_of_injective _ Sum.inl_injective, ← hlen,
      ← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun i _ => (i : ℕ)) (fun i hi => List.mem_toFinset.2
      (mem_memberFace.1 hi)) (fun i _ j _ e => Fin.ext e) fun v hv => ?_
    have hv' := List.mem_toFinset.1 hv
    exact ⟨⟨v, Nat.lt_succ_of_le (hle v hv').2⟩, mem_memberFace.2 hv', rfl⟩
  · rw [Finset.card_image_of_injective _ (M.triLabel_injective hL hM μ), card_stairCells]

/-- An image has no label outside the product. -/
theorem IsImage.inside {x : Fin (d.1 + 1) → ℝ} {a : Fin (d.1 + 1) ⊕ M.Vertex × Level → ℝ}
    (h : M.IsImage x a) : L.IsInside x ∧ ∀ i, a (.inl i) ≠ 0 → i ∈ L.range := by
  obtain ⟨φ, μ, y, z, -, -, rfl, rfl⟩ := h
  constructor <;> intro i hi <;> obtain ⟨k, l, e, -, -⟩ := exists_of_stairPoint_ne_zero hi
  · exact ⟨φ, k, l, e⟩
  · simp only [triLabel, endLabel] at e
    split_ifs at e
    exact ⟨_, _, _, Sum.inl.inj e⟩

include hL in
theorem modelMap_eq {x : Fin (d.1 + 1) → ℝ} {a : Fin (d.1 + 1) ⊕ M.Vertex × Level → ℝ}
    (h : M.IsImage x a) : M.modelMap x = a := by
  have hex : ∃ a, M.IsImage x a := ⟨a, h⟩
  rw [modelMap, dif_pos hex]
  exact hex.choose_spec.unique hL h

include hL in
theorem isImage_modelMap {x : Fin (d.1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace d)
    (hI : L.IsInside x) : M.IsImage x (M.modelMap x) := by
  obtain ⟨φ, y, z, hy, hz, rfl⟩ := ProductLabels.exists_flagPoint hL hx hI
  obtain ⟨a, ha⟩ := exists_isImage (M := M) hL hy hz
  rwa [modelMap_eq hL ha]

theorem modelMap_of_not_inside {x : Fin (d.1 + 1) → ℝ} (hI : ¬ L.IsInside x) :
    M.modelMap x = pushWeights Sum.inl x :=
  dif_neg fun ⟨_, h⟩ => hI h.inside.1

include hL in
/-- **Fixed labels keep their weights.** -/
theorem modelMap_eq_push {x : Fin (d.1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace d)
    (hfix : ∀ i, x i ≠ 0 → L.IsFixed d.2 i) : M.modelMap x = pushWeights Sum.inl x := by
  by_cases hI : L.IsInside x
  swap
  · exact modelMap_of_not_inside hI
  obtain ⟨φ, μ, y, z, hy, hz, rfl, ha⟩ := isImage_modelMap (M := M) hL hx hI
  rw [ha, triPoint_eq_push hL hy (fun p hp => ?_)]
  obtain ⟨k, rfl⟩ := exists_of_ne_zero (M.reg_subset φ μ y hy).1 hp
  obtain ⟨l, hl⟩ := exists_stair_ne_zero (Z := y ∘ B.cellPoint φ) hp z
  rcases hfix (L.flagLabel φ (k, l))
    (by rwa [ProductLabels.flagPoint, stairPoint_apply (L.flagLabel_injective φ)]) with
    h | ⟨ψ, k', l', hsp, e⟩
  · exact absurd ⟨φ, k, l, rfl⟩ h
  · obtain ⟨rfl, hc | ⟨rfl, -, h⟩⟩ := hL.cell_eq_or (show L.lab ψ k' l' = L.lab φ k l from e)
    · exact B.cellPoint_eq_iff.2 ⟨rfl, hc⟩ ▸ ProductLabels.isSpecialCell_cellPoint.2 hsp
    · exact ProductLabels.isSpecialCell_cellPoint.2 h

/-- A point over a triangle of the model is in a simplex over it. -/
theorem triPoint_mem {μ : M.tri} {u : M.Vertex → ℝ} (hu : u ∈ weightsOn μ.1) (z : ℝ) :
    M.triPoint μ u z ∈ trianglesSpace (↑M.modelSimplices : Set (Finset _)) := by
  classical
  obtain ⟨b, j, hbj⟩ := exists_stairCells (W := stair (u ∘ M.corner μ) z)
    fun p q => isBelow_of_stair_ne_zero fun k => hu.1 _
  exact mem_biUnion (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ (μ, b, j))))
    (stairPoint_mem (fun k => hu.1 _) (sum_comp hu (M.corner_injective μ) (M.range_corner μ).ge)
      hbj)

include hL hM in
/-- **The map is one to one onto the complex over the model.** -/
theorem bijOn_modelMap :
    BijOn M.modelMap (tetrahedraSpace d) (trianglesSpace ↑M.modelSimplices) := by
  classical
  refine ⟨fun x hx => ?_, fun x hx x' hx' e => ?_, fun a ha => ?_⟩
  · by_cases hI : L.IsInside x
    · obtain ⟨φ, μ, y, z, hy, -, -, ha⟩ := isImage_modelMap (M := M) hL hx hI
      exact ha ▸ triPoint_mem (M.reg_subset φ μ y hy).2 _
    · obtain ⟨m, hm, hxm⟩ := ProductLabels.exists_outside hx hI
      rw [modelMap_of_not_inside hI]
      exact mem_biUnion (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
        ((image_pushWeights (ρ := (Sum.inl : Fin (d.1 + 1) → Fin (d.1 + 1) ⊕ M.Vertex × Level))
          Sum.inl_injective.injOn).subset (mem_image_of_mem _ hxm))
  · have hmix : ∀ {u v}, u ∈ tetrahedraSpace d → L.IsInside u → ¬ L.IsInside v →
        M.modelMap u ≠ M.modelMap v := fun {u v} hu hI hI' e => by
      obtain ⟨i, hi, hout⟩ := by simpa [ProductLabels.IsInside] using hI'
      rw [modelMap_of_not_inside hI'] at e
      refine hout ((isImage_modelMap (M := M) hL hu hI).inside.2 i ?_)
      rw [e, pushWeights_apply_of_injective Sum.inl_injective]
      exact hi
    by_cases hI : L.IsInside x <;> by_cases hI' : L.IsInside x'
    · exact (isImage_modelMap hL hx hI).unique_source hL hM
        (e ▸ isImage_modelMap hL hx' hI')
    · exact absurd e (hmix hx hI hI')
    · exact absurd e.symm (hmix hx' hI' hI)
    · rw [modelMap_of_not_inside hI, modelMap_of_not_inside hI'] at e
      funext i
      simpa [pushWeights_apply_of_injective Sum.inl_injective] using congrFun e (Sum.inl i)
  · obtain ⟨t, ht, hat⟩ := mem_iUnion₂.1 ha
    rw [Finset.mem_coe, modelSimplices, Finset.mem_union, Finset.mem_image, Finset.mem_image] at ht
    rcases ht with ⟨m, hm, rfl⟩ | ⟨⟨μ, b, j⟩, -, rfl⟩
    · rw [← image_pushWeights Sum.inl_injective.injOn] at hat
      obtain ⟨x, hxm, rfl⟩ := hat
      have hmd : m ∈ d.2 := List.mem_toFinset.1 (Finset.mem_filter.1 hm).1
      have hxs : x ∈ tetrahedraSpace d := mem_tetrahedraSpace_iff.2 ⟨m, hmd, hxm⟩
      exact ⟨x, hxs, modelMap_eq_push hL hxs fun i hi => ProductLabels.isFixed_of_mem_outside hm
        (mem_memberFace.1 (by_contra fun h => hi (hxm.2.2 i h)))⟩
    · obtain ⟨Y, z, hY, hsum, hz, rfl⟩ :=
        exists_eq_stairPoint (M.triLabel_injective hL hM μ) hat
      have hu : pushWeights (M.corner μ) Y ∈ weightsOn μ.1 := by
        rw [show μ.1 = Finset.univ.image (M.corner μ) from Finset.coe_injective
          (by rw [Finset.coe_image, Finset.coe_univ, image_univ, M.range_corner]),
          ← image_pushWeights (M.corner_injective μ).injOn]
        exact mem_image_of_mem _ ⟨hY, hsum, fun k hk => absurd (Finset.mem_univ k) hk⟩
      obtain ⟨φ, hφ, hsrc⟩ := M.exists_isImage_source μ hu hz
      refine ⟨_, (ProductLabels.flagPoint_mem hL.toIsPartOf (M.reg_subset _ _ _ hφ).1
        (sideSign (!M.side φ μ) z)).1, ?_⟩
      rw [modelMap_eq hL hsrc, triPoint, show pushWeights (M.corner μ) Y ∘ M.corner μ = Y from
        funext fun k => pushWeights_apply_of_injective (M.corner_injective μ) Y k]

end BaseModel

end LowDimensionalTopology.Tower.Bundle
