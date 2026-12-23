import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.CubeBoxes
import Canon.Lemmas.PointedMorita.Proofs.StratifiedDiscs

/-!
# Several copies of Euclidean space as disjoint cubes

For `n ≥ 1` the disjoint union of `r` copies of `ℝⁿ` embeds in `ℝⁿ`: the copy `i` becomes the cube
with sides `(2 i, 2 i + 1)`.  The sides of the cubes and the hyperplanes in them are the hyperplanes
of a stratification.  A box that is basic for it meets at most one of the cubes.

## Main definitions

* `FactorizationHomology.Stratification.toCubes`: the embedding.
* `FactorizationHomology.Stratification.cubes`, `FactorizationHomology.Stratification.inCubes`:
  images and preimages of open subsets.
* `FactorizationHomology.Stratification.cubePart`: the part of a box in a cube.

## Main results

* `FactorizationHomology.Stratification.inCubes_eq`: a basic box meets at most one cube.
* `FactorizationHomology.Stratification.exists_mem_cubePart`: a basic box in a larger one that
  contains the same marks meets the same cubes.
-/

universe u

open CategoryTheory HigherCat SSet Simplicial Opposite TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology.Stratification

variable {n m r : ℕ} {X : Stratification n m}

/-! ### Marks -/

/-- There is a stratification with the same given hyperplanes in all directions. -/
theorem exists_forall_marks_eq (n : ℕ) (S : Finset ℝ) :
    ∃ Y : Stratification n 0, ∀ d, Y.marks d = S :=
  ⟨⟨fun _ => ⦋S.card⦌, fun _ => S.orderEmbOfFin rfl, fun _ => (S.orderEmbOfFin rfl).strictMono⟩,
    fun d => Finset.coe_injective (by simp [marks])⟩

theorem subsingleton_marks_inter_Ioo {b : RnBox n} (hb : b ∈ X.basicBoxes) (d : Fin n) :
    (X.marks d ∩ Set.Ioo (b.lo d) (b.hi d) : Set ℝ).Subsingleton := by
  rintro _ ⟨hs, hs'⟩ _ ⟨ht, ht'⟩
  obtain ⟨i, rfl⟩ := mem_marks.1 hs
  obtain ⟨j, rfl⟩ := mem_marks.1 ht
  rw [RnBox.isBasic_iff.1 hb d i j hs' ht']

/-! ### Disjoint intervals in the line -/

theorem isOpenEmbedding_slab (i : ℕ) : Topology.IsOpenEmbedding (slab i) :=
  ⟨(strictMono_slab i).isEmbedding_of_ordConnected (range_slab i ▸ Set.ordConnected_Ioo),
    range_slab i ▸ isOpen_Ioo⟩

/-- A smaller interval that contains the same marks as a larger one meets the same intervals
`(2 i, 2 i + 1)`. -/
theorem exists_slab_mem_Ioo {S M : Set ℝ} {i : ℕ} (h₀ : (2 * i : ℝ) ∈ S) (h₁ : (2 * i + 1 : ℝ) ∈ S)
    (hM : ∀ t ∈ M, slab i t ∈ S) {a b a' b' : ℝ} (hab : a < b) (ha : a' ≤ a) (hb : b ≤ b')
    (honce : (S ∩ Set.Ioo a' b').Subsingleton) (hS : S ∩ Set.Ioo a' b' ⊆ Set.Ioo a b) {t : ℝ}
    (ht : slab i t ∈ Set.Ioo a' b') :
    ∃ p, slab i p ∈ Set.Ioo a b ∧ ∀ t ∈ M, slab i t ∈ Set.Ioo a' b' → t = p := by
  by_cases h : ∃ p ∈ M, slab i p ∈ Set.Ioo a' b'
  · obtain ⟨p, hp, hpi⟩ := h
    exact ⟨p, hS ⟨hM p hp, hpi⟩, fun t ht hti => (strictMono_slab i).injective
      (honce ⟨hM t ht, hti⟩ ⟨hM p hp, hpi⟩)⟩
  · have ha₁ : a < 2 * i + 1 := by
      by_contra! h'
      exact (h'.trans_lt (hS ⟨h₁, ht.1.trans (slab_lt i t), h'.trans_lt (hab.trans_le hb)⟩).1).false
    have hb₀ : 2 * i < b := by
      by_contra! h'
      exact ((hS ⟨h₀, ha.trans_lt (hab.trans_le h'), (lt_slab i t).trans ht.2⟩).2.trans_le h').false
    obtain ⟨s, hs, hs'⟩ := exists_between (max_lt (lt_min hab ha₁) (lt_min hb₀ (lt_add_one _)))
    obtain ⟨p, rfl⟩ : s ∈ Set.range (slab i) := range_slab i ▸
      ⟨(le_max_right _ _).trans_lt hs, hs'.trans_le (min_le_right _ _)⟩
    exact ⟨p, ⟨(le_max_left _ _).trans_lt hs, hs'.trans_le (min_le_left _ _)⟩,
      fun t ht hti => absurd ⟨t, ht, hti⟩ h⟩

/-! ### Disjoint cubes -/

/-- Several copies of `ℝⁿ` as disjoint cubes in `ℝⁿ`. -/
def toCubes (p : Copies.{u} n r) : ULift.{u} (Fin n → ℝ) :=
  ⟨fun d => slab p.1 (p.2.down d)⟩

theorem isOpenEmbedding_toCubes (hn : 1 ≤ n) :
    Topology.IsOpenEmbedding (toCubes.{u} (n := n) (r := r)) := by
  have h (i : Fin r) : Topology.IsOpenEmbedding fun y : ULift.{u} (Fin n → ℝ) => toCubes (i, y) :=
    Homeomorph.ulift.symm.isOpenEmbedding.comp
      ((Topology.IsOpenEmbedding.piMap fun _ => isOpenEmbedding_slab i).comp
        Homeomorph.ulift.isOpenEmbedding)
  refine .of_continuous_injective_isOpenMap (continuous_prod_of_discrete_left.2 fun i =>
    (h i).continuous) ?_ (isOpenMap_prod_of_discrete_left.2 fun i => (h i).isOpenMap)
  rintro ⟨i, x⟩ ⟨j, y⟩ e
  obtain rfl : i = j := by
    have e' : slab i (x.down ⟨0, hn⟩) = slab j (y.down ⟨0, hn⟩) :=
      congrFun (congrArg ULift.down e) _
    have h₁ := (lt_slab i _).trans (e' ▸ slab_lt j (y.down ⟨0, hn⟩))
    have h₂ := (lt_slab j _).trans (e' ▸ slab_lt i (x.down ⟨0, hn⟩))
    norm_cast at h₁ h₂
    exact Fin.ext (by omega)
  exact congrArg (Prod.mk i) ((h i).injective e)

/-- The image of an open subset of the copies in the cubes. -/
def cubes (hn : 1 ≤ n) : Opens (Copies.{u} n r) →o Opens (ULift.{u} (Fin n → ℝ)) where
  toFun W := ⟨toCubes '' (W : Set (Copies.{u} n r)),
    (isOpenEmbedding_toCubes hn).isOpenMap _ W.isOpen⟩
  monotone' _ _ h := Set.image_mono (SetLike.coe_subset_coe.2 h)

theorem isPreimageMap_cubes (hn : 1 ≤ n) : IsPreimageMap (cubes.{u} (r := r) hn) :=
  .of_rel (R := fun x p => toCubes p = x)
    (fun _ _ _ h h' => (isOpenEmbedding_toCubes hn).injective (h.trans h'.symm))
    fun _ _ => Set.mem_image _ _ _

/-- The part of an open subset of `ℝⁿ` in the cubes, in the coordinates of the copies. -/
def inCubes (hn : 1 ≤ n) : Opens (ULift.{u} (Fin n → ℝ)) →o Opens (Copies.{u} n r) :=
  OrderHomClass.toOrderHom
    (Opens.comap ⟨toCubes (r := r), (isOpenEmbedding_toCubes hn).continuous⟩)

theorem disjoint_inCubes (hn : 1 ≤ n) (U V : Opens (ULift.{u} (Fin n → ℝ)))
    (h : Disjoint (U : Set (ULift.{u} (Fin n → ℝ))) V) :
    Disjoint (inCubes (r := r) hn U : Set (Copies.{u} n r)) (inCubes (r := r) hn V) :=
  Disjoint.preimage toCubes h

theorem inCubes_cubes (hn : 1 ≤ n) (W : Opens (Copies.{u} n r)) : inCubes hn (cubes hn W) = W :=
  Opens.ext (Set.preimage_image_eq _ (isOpenEmbedding_toCubes hn).injective)

/-! ### Boxes that meet a cube -/

/-- The part of a box in the cube `i`, in the coordinates of the copy `i`. -/
def cubePart (i : ℕ) (b : RnBox n) : Opens (Fin n → ℝ) :=
  ⟨Set.univ.pi fun d => slab i ⁻¹' Set.Ioo (b.lo d) (b.hi d), isOpen_set_pi Set.finite_univ
    fun _ _ => isOpen_Ioo.preimage (isOpenEmbedding_slab i).continuous⟩

theorem Ioo_subset_of_le {b c : RnBox n} (h : b ≤ c) (d : Fin n) :
    Set.Ioo (b.lo d) (b.hi d) ⊆ Set.Ioo (c.lo d) (c.hi d) :=
  Set.Ioo_subset_Ioo (h d).1 (h d).2

theorem cubePart_mono (i : ℕ) {b c : RnBox n} (h : b ≤ c) : cubePart i b ≤ cubePart i c :=
  fun _ hx d _ => Ioo_subset_of_le h d (hx d trivial)

/-- The part of a box in a cube can be scaled towards a point that lies on all hyperplanes which the
part meets. -/
def cubeScaling {𝒯 : Set (Set (Fin n))} {i : ℕ} {b : RnBox n} {p : Fin n → ℝ}
    (hp : p ∈ cubePart i b)
    (h : ∀ d, ∀ t ∈ X.marks d, slab i t ∈ Set.Ioo (b.lo d) (b.hi d) → t = p d) :
    ConicalScaling X.marks 𝒯 (cubePart i b) p :=
  .ofConvex (Homeomorph.refl _) (convex_pi fun d _ => (Set.ordConnected_Ioo.preimage_mono
    (strictMono_slab i).monotone).convex) hp fun t ht x y hy T _ => forall₂_congr fun d _ => by
      replace hy : y.1 d = p d + t * (x.1 d - p d) := congrFun hy d
      constructor
      · intro hyd
        have e := h d _ hyd (y.2 d trivial)
        rw [e, left_eq_add, mul_eq_zero, or_iff_right ht.ne', sub_eq_zero] at hy
        exact hy.trans e.symm ▸ hyd
      · intro hxd
        rwa [hy, h d _ hxd (x.2 d trivial), sub_self, mul_zero, add_zero,
          ← h d _ hxd (x.2 d trivial)]

section Marks

variable {k : ℕ} {Y : Stratification n k} (hY : ∀ i : Fin r, ∀ d, (2 * i : ℝ) ∈ Y.marks d ∧
  (2 * i + 1 : ℝ) ∈ Y.marks d)

include hY

/-- If the sides of the cubes are marked, a basic box meets at most one cube. -/
theorem inCubes_eq (hn : 1 ≤ n) {b : RnBox n} (hb : b ∈ Y.basicBoxes) {i : Fin r} {x : Fin n → ℝ}
    (hx : x ∈ cubePart i b) :
    inCubes.{u} hn b.openSet = copies {i} (BoxesIn.liftOpens n (cubePart i b)) := by
  have key {i j : Fin r} {x y : Fin n → ℝ} (hx : x ∈ cubePart i b) (hy : y ∈ cubePart j b) :
      ¬ i < j := fun h => by
    let d : Fin n := ⟨0, hn⟩
    have h' : (2 * i + 1 : ℝ) < 2 * j := by
      norm_cast
      omega
    have := subsingleton_marks_inter_Ioo hb d ⟨(hY i d).2, (hx d trivial).1.trans (slab_lt i _),
      h'.trans ((lt_slab j _).trans (hy d trivial).2)⟩ ⟨(hY j d).1,
        (hx d trivial).1.trans ((slab_lt i _).trans h'), (lt_slab j _).trans (hy d trivial).2⟩
    exact h'.ne this
  ext ⟨j, y⟩
  constructor
  · intro hy
    obtain rfl := le_antisymm (not_lt.1 (key hx hy)) (not_lt.1 (key hy hx))
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hy⟩
    exact hy

/-- If the sides of the cubes and the hyperplanes in them are marked, a basic box in a larger one
that contains the same marks meets the same cubes. -/
theorem exists_mem_cubePart (hX : ∀ i : Fin r, ∀ d, ∀ t ∈ X.marks d, slab i t ∈ Y.marks d)
    {b c : RnBox n} (hc : c ∈ Y.basicBoxes) (h : b ≤ c)
    (hbc : ∀ T, c.Meets Y.marks T → b.Meets Y.marks T) {i : Fin r} {x : Fin n → ℝ}
    (hx : x ∈ cubePart i c) : ∃ p ∈ cubePart i b,
      ∀ d, ∀ t ∈ X.marks d, slab i t ∈ Set.Ioo (c.lo d) (c.hi d) → t = p d := by
  have hb (d : Fin n) : (Y.marks d ∩ Set.Ioo (c.lo d) (c.hi d) : Set ℝ) ⊆
      Set.Ioo (b.lo d) (b.hi d) := fun s hs => by
    obtain ⟨s', hs', hsb⟩ := hbc {d} (by rintro _ rfl; exact ⟨s, hs⟩) d rfl
    exact subsingleton_marks_inter_Ioo hc d ⟨hs', Ioo_subset_of_le h d hsb⟩ hs ▸ hsb
  choose p hp hpc using fun d => exists_slab_mem_Ioo (hY i d).1 (hY i d).2 (hX i d) (b.lo_lt_hi d)
    (h d).1 (h d).2 (subsingleton_marks_inter_Ioo hc d) (hb d) (hx d trivial)
  exact ⟨p, fun d _ => hp d, hpc⟩

end Marks

/-! ### Boxes in a copy -/

theorem cubes_copies (hn : 1 ≤ n) (i : Fin r) (b : RnBox n) :
    cubes.{u} hn (copies {i} b.openSet) = (cubeBox i b).openSet := by
  refine Opens.ext (Set.ext fun x => Iff.trans ?_ (Set.ext_iff.1 (set_cubeBox i b) x.down).symm)
  constructor
  · rintro ⟨⟨j, y⟩, ⟨rfl, hy⟩, rfl⟩
    exact ⟨y.down, hy, rfl⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨(i, ⟨y⟩), ⟨rfl, hy⟩, ULift.ext _ _ e⟩

/-- The boxes in a copy that are boxes of a basis in the cube form a basis. -/
theorem isBoxBasis_cubeBox {L : Set (RnBox n)} (hL : IsBoxBasis L) (i : ℕ) :
    IsBoxBasis {b | cubeBox i b ∈ L} where
  lower b c h hb := hL.lower (RnBox.set_subset_iff.1 (by
    rw [set_cubeBox, set_cubeBox]
    exact Set.image_mono (RnBox.set_mono h))) hb
  exists_mem x := by
    obtain ⟨c, hc, hx⟩ := hL.exists_mem fun d => slab i (x d)
    obtain ⟨b, hb, hbc⟩ := RnBox.exists_mem_subset (cubePart i c).isOpen
      (show x ∈ cubePart i c from hx)
    refine ⟨b, hL.lower (RnBox.set_subset_iff.1 ?_) hc, hb ▸ b.center_mem⟩
    rw [set_cubeBox]
    exact Set.image_subset_iff.2 hbc

end FactorizationHomology.Stratification
