/-
Fillings of a ball over two sides of its sphere exist.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.Filling
import Canon.NormalSurfaces.BallJoins.Proofs.Partition

/-!
# Existence of fillings over two sides

The sphere of a ball is divided into two sides by finitely many disjoint circles, each side being
given as the union of its finitely many connected parts.  Then the division has a filling.

## Main results

* `NormalSurfaces.exists_ballFilling_of_parts`: the filling.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces

variable {X : Type*} {ι κ : Type} {R : Set X} {side : Bool → Set X}
  {colour : ι → Bool} {U : ι → Set X} {Γ : κ → Set X}

/-- A circle between the two sides lies in one part of each side. -/
private theorem exists_part_of_circle [TopologicalSpace X] [Finite ι]
    (hclosed : ∀ i, IsClosed (U i))
    (hsame : ∀ i j, i ≠ j → colour i = colour j → Disjoint (U i) (U j))
    (hside : ∀ b, ⋃ i : {i // colour i = b}, U i = side b)
    (hcircle : ∀ k, ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧ range γ = Γ k)
    (hΓ : ⋃ k, Γ k = side true ∩ side false) (k : κ) (b : Bool) :
    ∃ i, colour i = b ∧ Γ k ⊆ U i := by
  obtain ⟨γ, hγ, -, hγr⟩ := hcircle k
  obtain ⟨i, hi⟩ := exists_subset_of_isConnected_of_subset_iUnion
    (F := fun i : {i // colour i = b} => U i) (fun i => hclosed i)
    (fun i j hij => hsame i j (fun e => hij (Subtype.ext e)) (i.2.trans j.2.symm))
    (hγr ▸ isConnected_range hγ) (fun x hx => (hside b).superset (by
      have := hΓ.subset (mem_iUnion.2 ⟨k, hx⟩)
      cases b
      exacts [this.2, this.1]))
  exact ⟨i, i.2, hi⟩

/-- Two parts meet only where the two sides meet. -/
private theorem inter_subset_circles
    (hsame : ∀ i j, i ≠ j → colour i = colour j → Disjoint (U i) (U j))
    (hside : ∀ b, ⋃ i : {i // colour i = b}, U i = side b)
    (hΓ : ⋃ k, Γ k = side true ∩ side false) {i j : ι} (hij : i ≠ j) :
    U i ∩ U j ⊆ ⋃ k, Γ k := fun x hx => by
  have hc : colour i ≠ colour j := fun hc => disjoint_left.1 (hsame i j hij hc) hx.1 hx.2
  have hsub : ∀ l, U l ⊆ side (colour l) := fun l =>
    hside (colour l) ▸ subset_iUnion_of_subset ⟨l, rfl⟩ subset_rfl
  rw [hΓ]
  have h1 := hsub i hx.1
  have h2 := hsub j hx.2
  cases hi : colour i <;> cases hj : colour j <;> rw [hi] at h1 <;> rw [hj] at h2
  exacts [absurd (hi.trans hj.symm) hc, ⟨h2, h1⟩, ⟨h1, h2⟩, absurd (hi.trans hj.symm) hc]

/-- The parts and circles form a circle partition of the sphere. -/
private theorem circlePartition_of_parts [TopologicalSpace X] [Fintype ι] [Fintype κ]
    (hclosed : ∀ i, IsClosed (U i)) (hconn : ∀ i, IsConnected (U i))
    (hsame : ∀ i j, i ≠ j → colour i = colour j → Disjoint (U i) (U j))
    (hside : ∀ b, ⋃ i : {i // colour i = b}, U i = side b) (hR : side true ∪ side false = R)
    (hcircle : ∀ k, ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧ range γ = Γ k)
    (hdisj : Pairwise fun k l => Disjoint (Γ k) (Γ l))
    (hΓ : ⋃ k, Γ k = side true ∩ side false) (hdense : ∀ i, U i ⊆ closure (U i \ ⋃ k, Γ k)) :
    CirclePartition univ R Finset.univ U Finset.univ Γ := by
  have hsub : ∀ i, U i ⊆ side (colour i) := fun i =>
    hside (colour i) ▸ subset_iUnion_of_subset ⟨i, rfl⟩ subset_rfl
  have hat := exists_part_of_circle hclosed hsame hside hcircle hΓ
  have huniq : ∀ {i j x}, x ∈ U i → x ∈ U j → colour i = colour j → i = j := fun hi hj hc =>
    by_contra fun h => disjoint_left.1 (hsame _ _ h hc) hi hj
  have hinter : ∀ i j, i ≠ j → U i ∩ U j ⊆ ⋃ k, Γ k := fun i j =>
    inter_subset_circles hsame hside hΓ
  refine ⟨fun i _ => hclosed i, fun i _ x hx => ⟨mem_univ x, hR.subset ?_⟩, fun i _ => hconn i,
    fun x hx => ?_, fun k _ => hcircle k, fun k _ l _ hkl => hdisj hkl, fun k _ => ?_,
    fun i _ j _ hij => by simpa using hinter i j hij, fun i _ => by simpa using hdense i⟩
  · have := hsub i hx
    cases hi : colour i <;> rw [hi] at this
    exacts [.inr this, .inl this]
  · rcases hR.superset hx.2 with h | h <;>
      obtain ⟨i, hi⟩ := mem_iUnion.1 ((hside _).superset h) <;>
      exact mem_iUnion₂.2 ⟨i, Finset.mem_univ _, hi⟩
  · obtain ⟨i, hi, hki⟩ := hat k true
    obtain ⟨j, hj, hkj⟩ := hat k false
    refine ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, fun e => by simp [e, hj] at hi, hki, hkj,
      fun l _ ⟨x, hxk, hxl⟩ => ?_⟩
    cases hl : colour l
    exacts [.inr (huniq hxl (hkj hxk) (hl.trans hj.symm)),
      .inl (huniq hxl (hki hxk) (hl.trans hi.symm))]

/-- A division of the sphere of a ball into two sides along disjoint circles has a filling. -/
theorem exists_ballFilling_of_parts {X : Type*} [TopologicalSpace X] [T2Space X] {ι κ : Type}
    [Finite ι] [Finite κ] {R : Set X} {side : Bool → Set X}
    (hW : IsBallPair (EuclideanSpace ℝ (Fin 3)) univ R)
    (colour : ι → Bool) (U : ι → Set X) (Γ : κ → Set X) (hclosed : ∀ i, IsClosed (U i))
    (hconn : ∀ i, IsConnected (U i))
    (hsame : ∀ i j, i ≠ j → colour i = colour j → Disjoint (U i) (U j))
    (hside : ∀ b, ⋃ i : {i // colour i = b}, U i = side b) (hR : side true ∪ side false = R)
    (hcircle : ∀ k, ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧ range γ = Γ k)
    (hdisj : Pairwise fun k l => Disjoint (Γ k) (Γ l))
    (hΓ : ⋃ k, Γ k = side true ∩ side false) (hdense : ∀ i, U i ⊆ closure (U i \ ⋃ k, Γ k)) :
    ∃ (F : BallFilling R side) (e : ι ≃ F.index),
      ∀ i, F.part (e i) = U i ∧ F.colour (e i) = colour i := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hne : ∀ k, (Γ k).Nonempty := fun k => by
    obtain ⟨γ, -, -, hγ⟩ := hcircle k
    exact hγ ▸ range_nonempty γ
  -- a circle lies in one part of each side
  have hat := exists_part_of_circle hclosed hsame hside hcircle hΓ
  have huniq : ∀ {i j x}, x ∈ U i → x ∈ U j → colour i = colour j → i = j := fun hi hj hc =>
    by_contra fun h => disjoint_left.1 (hsame _ _ h hc) hi hj
  -- two parts meet only where the two sides meet
  have hinter : ∀ i j, i ≠ j → U i ∩ U j ⊆ ⋃ k, Γ k := fun i j =>
    inter_subset_circles hsame hside hΓ
  have P := circlePartition_of_parts hclosed hconn hsame hside hR hcircle hdisj hΓ hdense
  obtain ⟨Δ, B, F⟩ := P.exists_filling hW
  have hmem : ∀ {i : ι}, i ∈ (Finset.univ : Finset ι) := fun {i} => Finset.mem_univ i
  have hpair : ∀ {i j}, i ≠ j → (U i ∩ U j).Nonempty → ∃ k, U i ∩ U j = Γ k ∧
      B i ∩ B j = Δ k := by
    intro i j hij ⟨x, hx⟩
    have key : ∀ {y}, y ∈ U i ∩ U j → ∃ k, y ∈ Γ k ∧ Γ k ⊆ U i ∧ Γ k ⊆ U j := fun {y} hy => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hinter i j hij hy)
      have hone : ∀ l, (Γ k ∩ U l).Nonempty → Γ k ⊆ U l := fun l ⟨z, hzk, hzl⟩ => by
        obtain ⟨m, hm, hkm⟩ := hat k (colour l)
        rwa [huniq hzl (hkm hzk) hm.symm]
      exact ⟨k, hk, hone i ⟨y, hk, hy.1⟩, hone j ⟨y, hk, hy.2⟩⟩
    obtain ⟨k, hk, hki, hkj⟩ := key hx
    have hone : ∀ l, Γ l ⊆ U i → Γ l ⊆ U j → l = k := fun l h1 h2 =>
      F.single i hmem j hmem hij l (Finset.mem_univ _) k (Finset.mem_univ _) h1 h2 hki hkj
    refine ⟨k, subset_antisymm (fun y hy => ?_) (subset_inter hki hkj),
      (F.inter hmem hmem hij).trans (subset_antisymm (fun y hy => ?_) fun y hy => ?_)⟩
    · obtain ⟨l, hl, h1, h2⟩ := key hy
      exact hone l h1 h2 ▸ hl
    · simp only [mem_iUnion] at hy
      obtain ⟨l, -, h1, h2, hy⟩ := hy
      exact hone l h1 h2 ▸ hy
    · simp only [mem_iUnion]
      exact ⟨k, Finset.mem_univ _, hki, hkj, hy⟩
  have hrim : ∀ i, (⋃ j : {j // j ≠ i}, B i ∩ B j) =
      ⋃ k ∈ (Finset.univ : Finset κ), ⋃ (_ : Γ k ⊆ U i), Δ k := fun i => by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨j, hj⟩, hy⟩
      have := (F.inter hmem hmem (Ne.symm hj)).subset hy
      simp only [mem_iUnion] at this
      obtain ⟨k, hk, h1, -, hy⟩ := this
      exact ⟨k, hk, h1, hy⟩
    · rintro ⟨k, hk, hki, hy⟩
      obtain ⟨j, hj, hkj⟩ := hat k (!colour i)
      have hji : j ≠ i := fun e => by simp [e] at hj
      refine ⟨⟨j, hji⟩, (F.inter hmem hmem hji.symm).superset ?_⟩
      simp only [mem_iUnion]
      exact ⟨k, hk, hki, hkj, hy⟩
  exact ⟨{
    index := ι
    finite := inferInstance
    colour := colour
    part := U
    block := B
    isClosed_part := hclosed
    isConnected_part := hconn
    disjoint_part := hsame
    iUnion_part := hside
    block_inter := fun i => F.ball_inter i hmem
    isBallPair_block := fun i => (hrim i).symm ▸ F.ball i hmem
    isBallPair_cap := fun i j hij hne' => by
      obtain ⟨k, h1, h2⟩ := hpair hij hne'
      exact h2.symm ▸ h1.symm ▸ F.disc k (Finset.mem_univ _)
    disjoint_block := fun i j hij hd => by
      rw [disjoint_iff_inter_eq_empty, F.inter hmem hmem hij]
      refine eq_empty_of_forall_notMem fun y hy => ?_
      simp only [mem_iUnion] at hy
      obtain ⟨k, -, h1, h2, -⟩ := hy
      obtain ⟨z, hz⟩ := hne k
      exact disjoint_left.1 hd (h1 hz) (h2 hz)
    iUnion_block := eq_univ_of_forall fun x => by
      obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 (F.cover (mem_univ x))
      exact mem_iUnion.2 ⟨i, hi⟩ }, Equiv.refl ι, fun i => ⟨rfl, rfl⟩⟩

end NormalSurfaces
