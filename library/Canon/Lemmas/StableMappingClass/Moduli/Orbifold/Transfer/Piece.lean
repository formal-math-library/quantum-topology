/-
Small convex pieces for a finite group acting linearly.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Transfer.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Convex pieces and their images in the quotient

A finite group `G` acts on `Y`, and `ι` is an open embedding of `Y` in a real normed space under
which every group element acts as the restriction of a continuous linear map.  A *piece* is an
open subset whose image is convex and each translate of which is equal to it or disjoint from it.
The elements preserving a piece fix one of its points, pieces are stable under intersection with
translates of pieces, and every point has arbitrarily small pieces around it.

For a map `q` whose fibres are the orbits the intersection of the images of two pieces is a finite
disjoint union of images of pieces, so the finite disjoint unions of such images form a family
stable under intersection, `IsPieceUnion`.

## Main results

* `IsPiece.exists_fixed`, `IsPiece.inter_translate`, `exists_isPiece_mem`;
* `IsPieceUnion.inter`.
-/

open Set

noncomputable section

namespace StableMappingClass.Moduli

variable {G : Type*} [Group G] {Y X E : Type*} [TopologicalSpace Y] [MulAction G Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (G) in
/-- An open subset whose image under `ι` is convex and which every group element either maps into
itself or maps off itself. -/
structure IsPiece (ι : Y → E) (B : Set Y) : Prop where
  /-- A piece is open. -/
  isOpen : IsOpen B
  /-- Its image is convex. -/
  convex : Convex ℝ (ι '' B)
  /-- A group element sending a point of the piece to the piece maps the piece into itself. -/
  smul_mem : ∀ g : G, ∀ y ∈ B, g • y ∈ B → ∀ y' ∈ B, g • y' ∈ B

variable (G) in
/-- The set of the elements which map a set into itself. -/
def preservers [Fintype G] (B : Set Y) : Finset G := by
  classical exact Finset.univ.filter fun g => ∀ y ∈ B, g • y ∈ B

omit [TopologicalSpace Y] in
/-- Membership in the set of the elements which preserve a set. -/
theorem mem_preservers [Fintype G] {B : Set Y} {g : G} :
    g ∈ preservers G B ↔ ∀ y ∈ B, g • y ∈ B := by
  classical simp [preservers]

/-- The elements preserving a piece are stable under left translation by one of them. -/
theorem IsPiece.mul_mem_preservers [Fintype G] {ι : Y → E} {B : Set Y} (hB : IsPiece G ι B)
    {y : Y} (hy : y ∈ B) {g h : G} (hg : g ∈ preservers G B) :
    g * h ∈ preservers G B ↔ h ∈ preservers G B := by
  rw [mem_preservers] at hg
  simp only [mem_preservers]
  constructor
  · intro hgh z hz
    have hinv : g⁻¹ • (g • y) ∈ B := by rwa [inv_smul_smul]
    have hgB := hB.smul_mem g⁻¹ (g • y) (hg y hy) hinv
    have := hgB _ (hgh z hz)
    rwa [smul_smul, inv_mul_cancel_left] at this
  · intro hh z hz
    rw [mul_smul]
    exact hg _ (hh z hz)

omit [TopologicalSpace Y] in
/-- The identity preserves every set. -/
theorem one_mem_preservers [Fintype G] (B : Set Y) : (1 : G) ∈ preservers G B :=
  mem_preservers.2 fun y hy => by rwa [one_smul]

/-- A sum over the elements preserving a piece may be translated by one of them. -/
theorem IsPiece.sum_preservers_mul [Fintype G] {ι : Y → E} {B : Set Y} (hB : IsPiece G ι B)
    {y : Y} (hy : y ∈ B) {g : G} (hg : g ∈ preservers G B) {M : Type*} [AddCommMonoid M]
    (f : G → M) : ∑ h ∈ preservers G B, f (g * h) = ∑ h ∈ preservers G B, f h :=
  Finset.sum_equiv (Equiv.mulLeft g) (fun _ => (hB.mul_mem_preservers hy hg).symm) fun _ _ => rfl

variable {ι : Y → E} {L : G → E →L[ℝ] E}

/-- The elements preserving a non-empty piece have a common fixed point in it. -/
theorem IsPiece.exists_fixed [Finite G] (hι : Topology.IsOpenEmbedding ι)
    (hL : ∀ (g : G) y, ι (g • y) = L g (ι y)) {B : Set Y} (hB : IsPiece G ι B)
    (hne : B.Nonempty) : ∃ b ∈ B, ∀ g : G, ∀ y ∈ B, g • y ∈ B → g • b = b := by
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨y, hy⟩ := hne
  set H := preservers G B
  have hcard : (H.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (one_mem_preservers B))
  set x : E := ∑ h ∈ H, (H.card : ℝ)⁻¹ • ι (h • y)
  have hx : x ∈ ι '' B := hB.convex.sum_mem (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard])
    fun h hh => mem_image_of_mem ι (mem_preservers.1 hh y hy)
  obtain ⟨b, hb, hbx⟩ := hx
  refine ⟨b, hb, fun g z hz hgz => hι.injective ?_⟩
  have hg : g ∈ H := mem_preservers.2 (hB.smul_mem g z hz hgz)
  rw [hL, hbx, map_sum]
  simp only [map_smul, ← hL, smul_smul]
  exact hB.sum_preservers_mul hy hg fun h => (H.card : ℝ)⁻¹ • ι (h • y)

/-- The intersection of a piece with a translate of a piece is a piece. -/
theorem IsPiece.inter_translate [ContinuousConstSMul G Y] (hι : Function.Injective ι)
    (hL : ∀ (g : G) y, ι (g • y) = L g (ι y)) {B B' : Set Y} (hB : IsPiece G ι B)
    (hB' : IsPiece G ι B') (g : G) : IsPiece G ι (B ∩ (g⁻¹ • ·) ⁻¹' B') where
  isOpen := hB.isOpen.inter (hB'.isOpen.preimage (continuous_const_smul g⁻¹))
  convex := by
    rw [image_inter hι]
    refine hB.convex.inter ?_
    have h : ι '' ((g⁻¹ • ·) ⁻¹' B') = L g '' (ι '' B') := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨ι (g⁻¹ • y), mem_image_of_mem ι hy, by rw [← hL, smul_inv_smul]⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨g • y, by rwa [mem_preimage, inv_smul_smul], hL g y⟩
    rw [h]
    exact hB'.convex.linear_image (L g).toLinearMap
  smul_mem := by
    rintro k y ⟨hy, hy'⟩ ⟨hky, hky'⟩ z ⟨hz, hz'⟩
    refine ⟨hB.smul_mem k y hy hky z hz, ?_⟩
    rw [mem_preimage] at hy' hky' hz' ⊢
    have := hB'.smul_mem (g⁻¹ * k * g) (g⁻¹ • y) hy'
      (by simpa [mul_smul] using hky') (g⁻¹ • z) hz'
    simpa [mul_smul] using this

/-- Every point has a piece around it inside any given open set. -/
theorem exists_isPiece_mem [Finite G] [ContinuousConstSMul G Y] (hι : Topology.IsOpenEmbedding ι)
    (hL : ∀ (g : G) y, ι (g • y) = L g (ι y)) {O : Set Y} (hO : IsOpen O) {y₀ : Y}
    (hy₀ : y₀ ∈ O) : ∃ B, IsPiece G ι B ∧ y₀ ∈ B ∧ B ⊆ O := by
  classical
  have : Fintype G := Fintype.ofFinite G
  set x₀ := ι y₀
  -- the elements moving the point take a neighbourhood off itself
  have hsep : ∀ g : G, g • y₀ ≠ y₀ → ∃ C : Set E, IsOpen C ∧ x₀ ∈ C ∧
      ∀ x ∈ C, L g x ∉ C := by
    intro g hg
    obtain ⟨A, C, hA, hC, hgA, hC₀, hAC⟩ :=
      t2_separation (show L g x₀ ≠ x₀ from fun h => hg (hι.injective (by rw [hL]; exact h)))
    exact ⟨C ∩ L g ⁻¹' A, hC.inter (hA.preimage (L g).continuous), ⟨hC₀, hgA⟩,
      fun x hx hx' => Set.disjoint_left.1 hAC hx.2 hx'.1⟩
  choose C hC hxC hgC using hsep
  set O' : Set E := ι '' O ∩ ⋂ g : G, ⋂ hg : g • y₀ ≠ y₀, C g hg
  have hO' : IsOpen O' := (hι.isOpenMap O hO).inter
    (isOpen_iInter_of_finite fun g => isOpen_iInter_of_finite fun hg => hC g hg)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO' x₀
    ⟨mem_image_of_mem ι hy₀, mem_iInter₂.2 hxC⟩
  set B : Set Y := ⋂ g : G, ⋂ (_ : g • y₀ = y₀), (fun y => ι (g • y)) ⁻¹' Metric.ball x₀ r
  have hmemB : ∀ y, y ∈ B ↔ ∀ g : G, g • y₀ = y₀ → ι (g • y) ∈ Metric.ball x₀ r := fun y => by
    simp [B]
  have hBball : ∀ y ∈ B, ι y ∈ Metric.ball x₀ r := fun y hy => by
    simpa using (hmemB y).1 hy 1 (one_smul G y₀)
  refine ⟨B, ⟨?_, ?_, ?_⟩, (hmemB y₀).2 fun g hg => by rw [hg]; exact Metric.mem_ball_self hr,
    fun y hy => hι.injective.mem_set_image.1 (hball (hBball y hy)).1⟩
  · exact isOpen_iInter_of_finite fun g => isOpen_iInter_of_finite fun _ =>
      Metric.isOpen_ball.preimage (hι.continuous.comp (continuous_const_smul g))
  · have h : ι '' B = Metric.ball x₀ r ∩
        ⋂ g : G, ⋂ (_ : g • y₀ = y₀), L g ⁻¹' Metric.ball x₀ r := by
      ext x
      simp only [mem_image, hmemB, mem_inter_iff, mem_iInter, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hBball y ((hmemB y).2 hy), fun g hg => hL g y ▸ hy g hg⟩
      · rintro ⟨hx, hx'⟩
        obtain ⟨y, -, rfl⟩ := (hball hx).1
        exact ⟨y, fun g hg => (hL g y).symm ▸ hx' g hg, rfl⟩
    rw [h]
    exact (convex_ball _ _).inter
      (convex_iInter fun g => convex_iInter fun _ => (convex_ball _ _).linear_preimage _)
  · intro k y hy hky z hz
    have hk : k • y₀ = y₀ := by
      by_contra hk
      have h₁ := mem_iInter₂.1 (hball (hBball y hy)).2 k hk
      have h₂ := mem_iInter₂.1 (hball (hBball _ hky)).2 k hk
      exact hgC k hk _ h₁ (hL k y ▸ h₂)
    refine (hmemB _).2 fun g hg => ?_
    rw [smul_smul]
    exact (hmemB z).1 hz (g * k) (by rw [mul_smul, hk, hg])

variable (G) in
/-- A finite disjoint union of images of pieces. -/
def IsPieceUnion (ι : Y → E) (q : Y → X) (W : Set X) : Prop :=
  ∃ F : Set (Set X), F.Finite ∧ F.PairwiseDisjoint id ∧
    (∀ A ∈ F, ∃ B, IsPiece G ι B ∧ A = q '' B) ∧ W = ⋃₀ F

/-- The intersection of the images of two pieces is a finite disjoint union of images of
pieces. -/
theorem IsPieceUnion.inter_image [Finite G] [ContinuousConstSMul G Y] (hι : Function.Injective ι)
    (hL : ∀ (g : G) y, ι (g • y) = L g (ι y)) {q : Y → X}
    (hfib : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) {B B' : Set Y} (hB : IsPiece G ι B)
    (hB' : IsPiece G ι B') : IsPieceUnion G ι q (q '' B ∩ q '' B') := by
  refine ⟨range fun g : G => q '' (B ∩ (g⁻¹ • ·) ⁻¹' B'), finite_range _, ?_,
    forall_mem_range.2 fun g => ⟨_, hB.inter_translate hι hL hB' g, rfl⟩, ?_⟩
  · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ hne
    rw [Function.onFun, id, id, Set.disjoint_left]
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩ ⟨z, ⟨hz, hz'⟩, hzy⟩
    obtain ⟨k, rfl⟩ := (hfib y z).1 hzy.symm
    refine hne ?_
    -- `k` carries the first piece onto the second
    have hkB : ∀ a ∈ B, k • a ∈ B := hB.smul_mem k y hy hz
    have hkB' : ∀ a ∈ B, k⁻¹ • a ∈ B := hB.smul_mem k⁻¹ _ hz (by rwa [inv_smul_smul])
    have hm : ∀ a ∈ B', (h⁻¹ * k * g) • a ∈ B' := hB'.smul_mem _ (g⁻¹ • y) hy'
      (by simpa [mul_smul] using hz')
    have hm' : ∀ a ∈ B', (h⁻¹ * k * g)⁻¹ • a ∈ B' := hB'.smul_mem _ (h⁻¹ • (k • y)) hz'
      (by simpa [mul_smul, mul_inv_rev] using hy')
    ext x
    constructor
    · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
      exact ⟨k • a, ⟨hkB a ha, by simpa [mul_smul] using hm _ ha'⟩,
        ((hfib a _).2 ⟨k, rfl⟩).symm⟩
    · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
      exact ⟨k⁻¹ • a, ⟨hkB' a ha, by simpa [mul_smul, mul_inv_rev] using hm' _ ha'⟩,
        (hfib _ a).2 ⟨k, smul_inv_smul k a⟩⟩
  · refine subset_antisymm ?_ (sUnion_subset (forall_mem_range.2 fun g => ?_))
    · rintro x ⟨⟨y, hy, rfl⟩, ⟨z, hz, hzy⟩⟩
      obtain ⟨g, rfl⟩ := (hfib z y).1 hzy
      exact ⟨_, ⟨g, rfl⟩, g • z, ⟨hy, by rwa [mem_preimage, inv_smul_smul]⟩, rfl⟩
    · rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨mem_image_of_mem q hy, g⁻¹ • y, hy', (hfib _ y).2 ⟨g, smul_inv_smul g y⟩⟩

/-- The finite disjoint unions of images of pieces are stable under intersection. -/
theorem IsPieceUnion.inter [Finite G] [ContinuousConstSMul G Y] (hι : Function.Injective ι)
    (hL : ∀ (g : G) y, ι (g • y) = L g (ι y)) {q : Y → X}
    (hfib : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) {W W' : Set X}
    (hW : IsPieceUnion G ι q W) (hW' : IsPieceUnion G ι q W') :
    IsPieceUnion G ι q (W ∩ W') := by
  obtain ⟨F, hFfin, hFd, hF, rfl⟩ := hW
  obtain ⟨F', hF'fin, hF'd, hF', rfl⟩ := hW'
  have h : ∀ p : F ×ˢ F', IsPieceUnion G ι q (p.1.1 ∩ p.1.2) := by
    rintro ⟨⟨A, A'⟩, hA, hA'⟩
    obtain ⟨B, hB, rfl⟩ := hF A hA
    obtain ⟨B', hB', rfl⟩ := hF' A' hA'
    exact IsPieceUnion.inter_image hι hL hfib hB hB'
  choose P hPfin hPd hP hPeq using h
  have : Finite ↥(F ×ˢ F') := (hFfin.prod hF'fin).to_subtype
  have hsub : ∀ p, ∀ A ∈ P p, A ⊆ p.1.1 ∩ p.1.2 := fun p A hA =>
    (hPeq p).symm ▸ subset_sUnion_of_mem hA
  refine ⟨⋃ p, P p, finite_iUnion hPfin, ?_, fun A hA => ?_, ?_⟩
  · intro A hA A' hA' hne
    obtain ⟨p, hp⟩ := mem_iUnion.1 hA
    obtain ⟨p', hp'⟩ := mem_iUnion.1 hA'
    by_cases hpp : p = p'
    · subst hpp
      exact hPd p hp hp' hne
    refine Disjoint.mono (hsub p A hp) (hsub p' A' hp') ?_
    by_cases h₁ : p.1.1 = p'.1.1
    · have h₂ : p.1.2 ≠ p'.1.2 := fun h₂ => hpp (Subtype.ext (Prod.ext h₁ h₂))
      exact (hF'd p.2.2 p'.2.2 h₂).mono inter_subset_right inter_subset_right
    · exact (hFd p.2.1 p'.2.1 h₁).mono inter_subset_left inter_subset_left
  · obtain ⟨p, hp⟩ := mem_iUnion.1 hA
    exact hP p A hp
  · rw [sUnion_iUnion, sUnion_inter_sUnion, biUnion_eq_iUnion]
    exact iUnion_congr hPeq

end StableMappingClass.Moduli
