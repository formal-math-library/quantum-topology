/-
Fillings of a ball over a division of its sphere into two sides.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.Extension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Clopen

/-!
# Fillings of a ball over two sides of its sphere

The sphere `R` of a ball is divided into two sides, each the union of finitely many disjoint
closed connected parts.  A filling puts a ball on each part, so that two balls over touching parts
meet in a disc, a cap, spanned on the touching set, and the others are disjoint.  Any two fillings
of one division differ by a homeomorphism of the ball fixed on the sphere.

## Main definitions

* `NormalSurfaces.BallFilling`: the balls over the parts.
* `NormalSurfaces.BallFilling.solid`: the union of the balls over one side.

## Main results

* `NormalSurfaces.BallFilling.exists_homeomorph`: fillings of one division are unique.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology BallCut

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X]

/-- A connected set in a finite union of disjoint closed sets lies in one of them. -/
theorem exists_subset_of_isConnected_of_subset_iUnion {ι : Type*} [Finite ι] {F : ι → Set X}
    (hF : ∀ i, IsClosed (F i)) (hd : Pairwise fun i j => Disjoint (F i) (F j)) {S : Set X}
    (hS : IsConnected S) (hsub : S ⊆ ⋃ i, F i) : ∃ i, S ⊆ F i := by
  classical
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨i, fun y hy => ?_⟩
  by_contra hyi
  have hrest : IsClosed (⋃ j : {j // j ≠ i}, F j) := isClosed_iUnion_of_finite fun j => hF j
  obtain ⟨z, -, hzi, hz⟩ := (isPreconnected_closed_iff.1 hS.isPreconnected) (F i)
    (⋃ j : {j // j ≠ i}, F j) (hF i) hrest (fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hz)
      by_cases h : j = i
      exacts [Or.inl (h ▸ hj), Or.inr (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)])
    ⟨x, hx, hi⟩ (by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
      exact ⟨y, hy, mem_iUnion.2 ⟨⟨j, fun h => hyi (h ▸ hj)⟩, hj⟩⟩)
  obtain ⟨j, hj⟩ := mem_iUnion.1 hz
  exact Set.disjoint_left.1 (hd j.2) hj hzi

/-- Balls over the parts of a division of the sphere `R` into two sides, meeting in caps. -/
structure BallFilling (R : Set X) (side : Bool → Set X) where
  /-- The parts of both sides. -/
  index : Type
  /-- There are finitely many parts. -/
  finite : Finite index
  /-- The side of a part. -/
  colour : index → Bool
  /-- The parts. -/
  part : index → Set X
  /-- The balls. -/
  block : index → Set X
  /-- Parts are closed. -/
  isClosed_part : ∀ i, IsClosed (part i)
  /-- Parts are connected. -/
  isConnected_part : ∀ i, IsConnected (part i)
  /-- Parts of one side are disjoint. -/
  disjoint_part : ∀ i j, i ≠ j → colour i = colour j → Disjoint (part i) (part j)
  /-- The parts of a side cover it. -/
  iUnion_part : ∀ b, ⋃ i : {i // colour i = b}, part i = side b
  /-- A ball meets the sphere in its part. -/
  block_inter : ∀ i, block i ∩ R = part i
  /-- Each ball is bounded by its part and its caps. -/
  isBallPair_block : ∀ i, IsBallPair (EuclideanSpace ℝ (Fin 3)) (block i)
    (part i ∪ ⋃ j : {j // j ≠ i}, block i ∩ block j)
  /-- Balls over touching parts meet in a disc spanned on the touching set. -/
  isBallPair_cap : ∀ i j, i ≠ j → (part i ∩ part j).Nonempty →
    IsBallPair (EuclideanSpace ℝ (Fin 2)) (block i ∩ block j) (part i ∩ part j)
  /-- Balls over parts that do not touch are disjoint. -/
  disjoint_block : ∀ i j, i ≠ j → Disjoint (part i) (part j) → Disjoint (block i) (block j)
  /-- The balls cover. -/
  iUnion_block : ⋃ i, block i = univ

namespace BallFilling

variable {R : Set X} {side : Bool → Set X} (F : BallFilling R side)

/-- The union of the balls over one side. -/
def solid (b : Bool) : Set X :=
  ⋃ i : {i // F.colour i = b}, F.block i

/-- A part lies in its ball. -/
theorem part_subset_block (i : F.index) : F.part i ⊆ F.block i :=
  F.block_inter i ▸ inter_subset_left

/-- A part lies in the sphere. -/
theorem part_subset (i : F.index) : F.part i ⊆ R :=
  F.block_inter i ▸ inter_subset_right

/-- The parts cover the sphere. -/
theorem iUnion_part_eq : ⋃ i, F.part i = R := by
  refine Subset.antisymm (iUnion_subset F.part_subset) fun x hx => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (F.iUnion_block.symm.subset (mem_univ x))
  exact mem_iUnion.2 ⟨i, (F.block_inter i).subset ⟨hi, hx⟩⟩

/-- The sphere is closed. -/
theorem isClosed_sphere (F : BallFilling R side) : IsClosed R := by
  have := F.finite
  exact F.iUnion_part_eq ▸ isClosed_iUnion_of_finite F.isClosed_part

/-- Balls of one side are disjoint. -/
theorem disjoint_block_of_colour {i j : F.index} (h : i ≠ j) (hc : F.colour i = F.colour j) :
    Disjoint (F.block i) (F.block j) :=
  F.disjoint_block i j h (F.disjoint_part i j h hc)

/-- Balls that meet lie over touching parts. -/
theorem part_inter_nonempty {i j : F.index} (h : i ≠ j)
    (hij : (F.block i ∩ F.block j).Nonempty) : (F.part i ∩ F.part j).Nonempty := by
  rw [← not_disjoint_iff_nonempty_inter]
  exact fun hd => not_disjoint_iff_nonempty_inter.2 hij (F.disjoint_block i j h hd)

/-- Balls that meet are of different sides. -/
theorem colour_ne {i j : F.index} (h : i ≠ j) (hij : (F.block i ∩ F.block j).Nonempty) :
    F.colour i ≠ F.colour j :=
  fun hc => not_disjoint_iff_nonempty_inter.2 hij (F.disjoint_block_of_colour h hc)

/-- A pair of touching parts, the first on the side `true`. -/
def Cap : Type :=
  {q : F.index × F.index //
    F.colour q.1 = true ∧ F.colour q.2 = false ∧ (F.part q.1 ∩ F.part q.2).Nonempty}

/-- Balls that meet are the sides of a cap. -/
theorem exists_cap {i j : F.index} (h : i ≠ j) (hij : (F.block i ∩ F.block j).Nonempty) :
    ∃ q : F.Cap, (q.1.1 = i ∧ q.1.2 = j) ∨ (q.1.1 = j ∧ q.1.2 = i) := by
  have hne := F.colour_ne h hij
  have hp := F.part_inter_nonempty h hij
  cases hi : F.colour i
  · have hj : F.colour j = true := by cases hj : F.colour j <;> simp_all
    exact ⟨⟨(j, i), hj, hi, inter_comm (F.part i) _ ▸ hp⟩, Or.inr ⟨rfl, rfl⟩⟩
  · have hj : F.colour j = false := by cases hj : F.colour j <;> simp_all
    exact ⟨⟨(i, j), hi, hj, hp⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- The sphere with all caps. -/
def skeleton : Set X :=
  R ∪ ⋃ q : F.Cap, F.block q.1.1 ∩ F.block q.1.2

/-- Two different balls meet in the skeleton. -/
theorem block_inter_block_subset {i j : F.index} (h : i ≠ j) :
    F.block i ∩ F.block j ⊆ F.skeleton := by
  intro x hx
  obtain ⟨q, hq | hq⟩ := F.exists_cap h ⟨x, hx⟩
  · exact Or.inr (mem_iUnion.2 ⟨q, hq.1 ▸ hx.1, hq.2 ▸ hx.2⟩)
  · exact Or.inr (mem_iUnion.2 ⟨q, hq.1 ▸ hx.2, hq.2 ▸ hx.1⟩)

/-- A ball meets the skeleton in its bounding set. -/
theorem block_inter_skeleton (i : F.index) :
    F.block i ∩ F.skeleton =
      F.block i ∩ (F.part i ∪ ⋃ j : {j // j ≠ i}, F.block i ∩ F.block j) := by
  ext x
  constructor
  · rintro ⟨hxi, hx | hx⟩
    · exact ⟨hxi, Or.inl ((F.block_inter i).subset ⟨hxi, hx⟩)⟩
    obtain ⟨q, h1, h2⟩ := mem_iUnion.1 hx
    have hne : q.1.1 ≠ q.1.2 := fun e => by simpa [e, q.2.2.1] using q.2.1
    refine ⟨hxi, Or.inr (mem_iUnion.2 ?_)⟩
    by_cases e : q.1.1 = i
    · exact ⟨⟨q.1.2, fun e' => hne (e.trans e'.symm)⟩, hxi, h2⟩
    · exact ⟨⟨q.1.1, e⟩, hxi, h1⟩
  · rintro ⟨hxi, hx | hx⟩
    · exact ⟨hxi, Or.inl (F.part_subset i hx)⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact ⟨hxi, F.block_inter_block_subset (Ne.symm j.2) hj⟩

/-- The parts of two fillings of one division correspond. -/
theorem exists_part_eq (G : BallFilling R side) (i : F.index) :
    ∃ j, G.part j = F.part i ∧ G.colour j = F.colour i := by
  have := G.finite
  have := F.finite
  have hside : ∀ (A : BallFilling R side) (k : A.index), A.part k ⊆ side (A.colour k) :=
    fun A k => A.iUnion_part (A.colour k) ▸
      subset_iUnion_of_subset ⟨k, rfl⟩ subset_rfl
  have key : ∀ (A B : BallFilling R side), Finite B.index → ∀ k,
      ∃ l, B.colour l = A.colour k ∧ A.part k ⊆ B.part l := by
    intro A B _ k
    obtain ⟨l, hl⟩ := exists_subset_of_isConnected_of_subset_iUnion
      (F := fun l : {l // B.colour l = A.colour k} => B.part l) (fun l => B.isClosed_part l)
      (fun l m h => B.disjoint_part l m (fun e => h (Subtype.ext e)) (l.2.trans m.2.symm))
      (A.isConnected_part k) ((B.iUnion_part _).symm ▸ hside A k)
    exact ⟨l, l.2, hl⟩
  obtain ⟨j, hjc, hij⟩ := key F G G.finite i
  obtain ⟨k, hkc, hjk⟩ := key G F F.finite j
  obtain rfl : k = i := by
    by_contra hne
    obtain ⟨x, hx⟩ := (F.isConnected_part i).nonempty
    exact Set.disjoint_left.1 (F.disjoint_part k i hne (hkc.trans hjc)) (hjk (hij hx)) hx
  exact ⟨j, Subset.antisymm hjk hij, hjc⟩

/-- A cap of a filling comes from a cap over the corresponding parts of another. -/
theorem exists_cap_eq (G : BallFilling R side) (σ : F.index ≃ G.index)
    (hσ : ∀ i, G.part (σ i) = F.part i ∧ G.colour (σ i) = F.colour i) (q : G.Cap) :
    ∃ p : F.Cap, σ p.1.1 = q.1.1 ∧ σ p.1.2 = q.1.2 := by
  obtain ⟨a, ha⟩ := σ.surjective q.1.1
  obtain ⟨c, hc⟩ := σ.surjective q.1.2
  refine ⟨⟨(a, c), ?_, ?_, ?_⟩, ha, hc⟩
  · rw [← (hσ a).2, ha]; exact q.2.1
  · rw [← (hσ c).2, hc]; exact q.2.2.1
  · rw [← (hσ a).1, ← (hσ c).1, ha, hc]; exact q.2.2.2

/-- A map fixed on the sphere which carries caps to caps carries the bounding set of each ball
to that of the corresponding ball. -/
theorem image_rim_eq (G : BallFilling R side) (σ : F.index ≃ G.index)
    (hσ : ∀ i, G.part (σ i) = F.part i ∧ G.colour (σ i) = F.colour i) {f : X → X}
    (hf0 : EqOn f id R) (hfB' : ∀ q : F.Cap, f '' (F.block q.1.1 ∩ F.block q.1.2) =
      G.block (σ q.1.1) ∩ G.block (σ q.1.2)) (i : F.index) :
    f '' (F.block i ∩ (F.part i ∪ ⋃ j : {j // j ≠ i}, F.block i ∩ F.block j)) =
      G.block (σ i) ∩ (G.part (σ i) ∪ ⋃ j : {j // j ≠ σ i}, G.block (σ i) ∩ G.block j) := by
  have hcap : ∀ (A : BallFilling R side) (k : A.index),
      A.block k ∩ (A.part k ∪ ⋃ j : {j // j ≠ k}, A.block k ∩ A.block j) =
        A.part k ∪ ⋃ j : {j // j ≠ k}, A.block k ∩ A.block j := fun A k =>
    inter_eq_right.2 (union_subset (A.part_subset_block k)
      (iUnion_subset fun j => inter_subset_left))
  rw [hcap, hcap, image_union, image_iUnion, (hσ i).1]
  congr 1
  · exact (EqOn.mono (F.part_subset i) hf0).image_eq.trans (image_id _)
  · ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, x, hx, rfl⟩
      refine ⟨⟨σ j, σ.injective.ne j.2⟩, ?_⟩
      obtain ⟨q, ⟨ha, hc⟩ | ⟨ha, hc⟩⟩ := F.exists_cap (Ne.symm j.2) ⟨x, hx⟩
      · have := (hfB' q).subset (mem_image_of_mem f (by rw [ha, hc]; exact hx))
        rwa [ha, hc] at this
      · have := (hfB' q).subset (mem_image_of_mem f (by rw [ha, hc]; exact ⟨hx.2, hx.1⟩))
        rw [ha, hc] at this
        exact ⟨this.2, this.1⟩
    · rintro ⟨j, hj⟩
      obtain ⟨j', hj'⟩ := σ.surjective j
      obtain ⟨q, hq⟩ := G.exists_cap (Ne.symm j.2) ⟨y, hj⟩
      obtain ⟨p, hp₁, hp₂⟩ := F.exists_cap_eq G σ hσ q
      refine ⟨⟨j', fun e => j.2 (by rw [← hj', e])⟩, ?_⟩
      obtain ⟨ha, hc⟩ | ⟨ha, hc⟩ := hq
      · obtain rfl := σ.injective (hp₁.trans ha)
        obtain rfl := σ.injective (hp₂.trans (hc.trans hj'.symm))
        exact (hfB' p).superset (by rw [hj']; exact hj)
      · obtain rfl := σ.injective (hp₂.trans hc)
        obtain rfl := σ.injective (hp₁.trans (ha.trans hj'.symm))
        rw [inter_comm]
        exact (hfB' p).superset (by rw [hj']; exact ⟨hj.2, hj.1⟩)

/-- **Any two fillings of one division differ by a homeomorphism fixed on the sphere**, which
carries balls over a part to the ball over that part. -/
theorem exists_homeomorph [T2Space X] [CompactSpace X] (G : BallFilling R side) :
    ∃ (σ : F.index ≃ G.index) (e : X ≃ₜ X), (∀ x ∈ R, e x = x) ∧
      (∀ i, G.part (σ i) = F.part i ∧ G.colour (σ i) = F.colour i) ∧
      (∀ i, e '' F.block i = G.block (σ i)) ∧
      ∀ b, e '' F.solid b = G.solid b := by
  classical
  have := F.finite
  have := G.finite
  -- the parts correspond
  choose φ hφ using F.exists_part_eq G
  choose ψ hψ using G.exists_part_eq F
  have hinj : ∀ (A : BallFilling R side) {i j : A.index}, A.part i = A.part j →
      A.colour i = A.colour j → i = j := fun A i j h hc => by
    by_contra hne
    obtain ⟨x, hx⟩ := (A.isConnected_part i).nonempty
    exact Set.disjoint_left.1 (A.disjoint_part i j hne hc) hx (h ▸ hx)
  let σ : F.index ≃ G.index :=
    ⟨φ, ψ, fun i => hinj F ((hψ _).1.trans (hφ i).1) ((hψ _).2.trans (hφ i).2),
      fun j => hinj G ((hφ _).1.trans (hψ j).1) ((hφ _).2.trans (hψ j).2)⟩
  have hσ : ∀ i, G.part (σ i) = F.part i ∧ G.colour (σ i) = F.colour i := hφ
  -- the caps
  let κ : F.Cap → G.Cap := fun q => ⟨(σ q.1.1, σ q.1.2), (hσ _).2.trans q.2.1,
    (hσ _).2.trans q.2.2.1, by
    rw [(hσ _).1, (hσ _).1]
    exact q.2.2.2⟩
  have hκ : Function.Surjective κ := fun q => by
    obtain ⟨p, h₁, h₂⟩ := F.exists_cap_eq G σ hσ q
    exact ⟨p, Subtype.ext (Prod.ext h₁ h₂)⟩
  have : Finite F.Cap := Subtype.finite
  have hne : ∀ (A : BallFilling R side) (q : A.Cap), q.1.1 ≠ q.1.2 := fun A q e => by
    simpa [e, q.2.2.1] using q.2.1
  have hcapR : ∀ (A : BallFilling R side) (q : A.Cap), (A.block q.1.1 ∩ A.block q.1.2) ∩ R =
      (A.block q.1.1 ∩ A.block q.1.2) ∩ (A.part q.1.1 ∩ A.part q.1.2) := fun A q => by
    ext x
    simp only [← A.block_inter, mem_inter_iff]
    tauto
  have hcapd : ∀ (A : BallFilling R side), Pairwise fun q q' : A.Cap =>
      (A.block q.1.1 ∩ A.block q.1.2) ∩ (A.block q'.1.1 ∩ A.block q'.1.2) ⊆ R := by
    intro A q q' hqq x hx
    exfalso
    by_cases h1 : q.1.1 = q'.1.1
    · have h2 : q.1.2 ≠ q'.1.2 := fun e => hqq (Subtype.ext (Prod.ext h1 e))
      exact Set.disjoint_left.1
        (A.disjoint_block_of_colour h2 (q.2.2.1.trans q'.2.2.1.symm)) hx.1.2 hx.2.2
    · exact Set.disjoint_left.1
        (A.disjoint_block_of_colour h1 (q.2.1.trans q'.2.1.symm)) hx.1.1 hx.2.1
  have hfR : ∀ q : F.Cap, id '' ((F.block q.1.1 ∩ F.block q.1.2) ∩ (F.part q.1.1 ∩ F.part q.1.2)) =
      (G.block (κ q).1.1 ∩ G.block (κ q).1.2) ∩ (G.part (κ q).1.1 ∩ G.part (κ q).1.2) := by
    intro q
    have hsub : ∀ (A : BallFilling R side) (i j : A.index), (A.block i ∩ A.block j) ∩
        (A.part i ∩ A.part j) = A.part i ∩ A.part j := fun A i j =>
      inter_eq_right.2 (inter_subset_inter (A.part_subset_block i) (A.part_subset_block j))
    rw [image_id, hsub, hsub, (hσ _).1, (hσ _).1]
  obtain ⟨f, hfc, hfb, hf0, hfB⟩ := exists_extend_cells (E := EuclideanSpace ℝ (Fin 2))
    F.isClosed_sphere (fun q : F.Cap => F.isBallPair_cap _ _ (hne F q) q.2.2.2)
    (fun q : F.Cap => G.isBallPair_cap _ _ (hne G (κ q)) (κ q).2.2.2)
    (fun q => hcapR F q) (fun q => hcapR G (κ q)) (hcapd F)
    (fun q q' h => hcapd G (fun e => h (by
      have e' := congrArg Subtype.val e
      exact Subtype.ext (Prod.ext (σ.injective (congrArg Prod.fst e'))
        (σ.injective (congrArg Prod.snd e'))))))
    continuousOn_id (bijOn_id R) hfR
  rw [show R ∪ ⋃ q : F.Cap, (G.block (κ q).1.1 ∩ G.block (κ q).1.2) = G.skeleton by
    rw [skeleton, ← hκ.iUnion_comp fun q : G.Cap => G.block q.1.1 ∩ G.block q.1.2]] at hfb
  -- the balls
  have hfB' : ∀ q : F.Cap, f '' (F.block q.1.1 ∩ F.block q.1.2) =
      G.block (σ q.1.1) ∩ G.block (σ q.1.2) := hfB
  have hclosed : IsClosed F.skeleton :=
    F.isClosed_sphere.union (isClosed_iUnion_of_finite fun q =>
      (F.isBallPair_block _).isClosed.inter (F.isBallPair_block _).isClosed)
  have hrim := F.image_rim_eq G σ hσ hf0 hfB'
  have hcov : ∀ A : BallFilling R side, A.skeleton ∪ ⋃ i, A.block i = univ := fun A => by
    rw [A.iUnion_block, union_univ]
  obtain ⟨e, he0, heB⟩ := exists_homeomorph_of_cells (E := EuclideanSpace ℝ (Fin 3)) hclosed
    F.isBallPair_block (fun i => G.isBallPair_block (σ i)) F.block_inter_skeleton
    (fun i => G.block_inter_skeleton (σ i)) (fun i j h => F.block_inter_block_subset h)
    (fun i j h => G.block_inter_block_subset (σ.injective.ne h)) (hcov F)
    (by rw [σ.surjective.iUnion_comp G.block]; exact hcov G)
    hfc hfb hrim
  refine ⟨σ, e, fun x hx => (he0 (Or.inl hx)).trans (hf0 hx), hσ, heB, fun b => ?_⟩
  rw [solid, solid, image_iUnion]
  ext y
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨σ i, (hσ i).2.trans i.2⟩, heB i ▸ hi⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := σ.surjective j
    refine ⟨⟨i, ?_⟩, ?_⟩
    · rw [← (hσ i).2, hi]; exact j.2
    · rw [heB, hi]; exact hj

end BallFilling

end NormalSurfaces
