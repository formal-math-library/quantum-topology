/-
Balls joined along discs.
-/
import Canon.Lemmas.Manifold3.IrreduciblePrime
import Canon.Lemmas.Topology.BallCuts
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.BallUnion

/-!
# Balls joined along discs

Two balls that meet in a disc of both spheres form a ball, whose sphere is known exactly, and two
balls with a common sphere and nothing else in common form a 3-sphere.  A ball with its sphere is
a `BallCut.IsBallPair`.

## Main results

* `NormalSurfaces.isBallPair_union`: the join along a disc.
* `NormalSurfaces.nonempty_homeomorph_sphere_of_isBallPair`: two balls with one sphere make `S³`.
-/

open Set Metric Topology

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X]

/-- A ball pair is parametrised by an embedding of the closed unit ball. -/
theorem exists_isEmbedding_of_isBallPair {E : Type*} [NormedAddCommGroup E] {A T : Set X}
    (h : BallCut.IsBallPair E A T) :
    ∃ φ : closedBall (0 : E) 1 → X,
      IsEmbedding φ ∧ range φ = A ∧ φ '' {p | ‖(p : E)‖ = 1} = A ∩ T := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun p => (a.symm p : X), IsEmbedding.subtypeVal.comp a.symm.isEmbedding, ?_, ?_⟩
  · rw [range_comp', a.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(a.symm p).2, (ha _).2 (by rw [a.apply_symm_apply]; exact hp)⟩
    · rintro ⟨hx, hxT⟩
      exact ⟨a ⟨x, hx⟩, (ha ⟨x, hx⟩).1 hxT, by simp⟩

/-- The rim of the closed unit ball is the sphere in it. -/
private theorem closedBall_rim_eq_range {E : Type*} [NormedAddCommGroup E] :
    {p : closedBall (0 : E) 1 | ‖(p : E)‖ = 1} =
      range (inclusion (sphere_subset_closedBall (x := (0 : E)) (ε := 1))) :=
  Set.ext fun p => ⟨fun hp => ⟨⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, rfl⟩,
    fun ⟨u, hu⟩ => hu ▸ mem_sphere_zero_iff_norm.1 u.2⟩

/-- An embedded closed ball has a sphere as rim. -/
theorem nonempty_image_rim_homeomorph {E : Type*} [NormedAddCommGroup E]
    {φ : closedBall (0 : E) 1 → X} (hφ : IsEmbedding φ) :
    Nonempty ((φ '' {p | ‖(p : E)‖ = 1} : Set X) ≃ₜ sphere (0 : E) 1) :=
  ⟨((hφ.comp (IsEmbedding.inclusion sphere_subset_closedBall)).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_comp, ← closedBall_rim_eq_range]))).symm⟩

/-- The sphere of a ball pair is a sphere. -/
theorem nonempty_rim_homeomorph {E : Type*} [NormedAddCommGroup E] {A T : Set X}
    (h : BallCut.IsBallPair E A T) : Nonempty ((A ∩ T : Set X) ≃ₜ sphere (0 : E) 1) := by
  obtain ⟨φ, hφ, -, hφR⟩ := exists_isEmbedding_of_isBallPair h
  exact hφR ▸ nonempty_image_rim_homeomorph hφ

/-- The sphere of a ball pair of dimension at least two is connected. -/
theorem isConnected_rim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.rank ℝ E) {A T : Set X} (h : BallCut.IsBallPair E A T) :
    IsConnected (A ∩ T) := by
  obtain ⟨e⟩ := nonempty_rim_homeomorph h
  have : ConnectedSpace (sphere (0 : E) 1) :=
    Subtype.connectedSpace (isConnected_sphere hE 0 zero_le_one)
  exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)

/-- The image of an embedding of the closed unit ball is a ball, with the image of the unit sphere
as its sphere. -/
theorem isBallPair_of_isEmbedding {E : Type*} [NormedAddCommGroup E]
    {φ : closedBall (0 : E) 1 → X} (hφ : IsEmbedding φ) {A T : Set X} (hA : range φ = A)
    (hT : φ '' {p | ‖(p : E)‖ = 1} = T) : BallCut.IsBallPair E A T := by
  subst hA hT
  refine ⟨hφ.toHomeomorph.symm, ?_⟩
  rintro ⟨_, p, rfl⟩
  rw [hφ.toHomeomorph_symm_apply]
  exact ⟨fun ⟨q, hq, e⟩ => hφ.injective e ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩

/-- The model of a ball may be changed along a linear isometry. -/
theorem isBallPair_congr_model {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (l : E ≃ₗᵢ[ℝ] F) {A T : Set X}
    (h : BallCut.IsBallPair E A T) : BallCut.IsBallPair F A T := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a.trans (l.toHomeomorph.subtype fun v => ?_), fun x => (ha x).trans ?_⟩
  · simp
  · simp

/-- The inside of a disc is dense in it. -/
theorem subset_closure_diff_of_isEmbedding {f : Canon.planeDisc → X} (hf : IsEmbedding f) :
    range f ⊆ closure (range f \ f '' {p | ‖p.1‖ = 1}) := by
  have hd : Dense {p : Canon.planeDisc | ‖p.1‖ < 1} := by
    intro p
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
    refine closure_mono ?_ ((closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).symm.subset
      p.2)
    exact fun v hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩
  rintro _ ⟨p, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hf.continuous
    ⟨p, hd p, rfl⟩)
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨mem_range_self q, fun ⟨r, hr, e⟩ => (hq : ‖q.1‖ < 1).ne (hf.injective e ▸ hr)⟩

variable {B B' R R' D C : Set X}

variable [T2Space X]

/-- Two balls which meet just in a disc of both spheres form a ball; its sphere consists of the
two spheres without the inside of the disc. -/
theorem isBallPair_union (hB : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) B R)
    (hB' : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) B' R')
    (hD : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) D C) (hint : B ∩ B' = D) (hDR : D ⊆ R)
    (hDR' : D ⊆ R') :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (B ∪ B')
      ((B ∩ R ∪ B' ∩ R') \ (D \ C)) := by
  obtain ⟨φ, hφ, rfl, hφR⟩ := exists_isEmbedding_of_isBallPair hB
  obtain ⟨ψ, hψ, rfl, hψR⟩ := exists_isEmbedding_of_isBallPair hB'
  obtain ⟨f, hf, rfl, hfC⟩ := exists_isEmbedding_of_isBallPair hD
  replace hDR : range f ⊆ φ '' {p | ‖p.1‖ = 1} :=
    hφR ▸ subset_inter (hint ▸ inter_subset_left) hDR
  replace hDR' : range f ⊆ ψ '' {p | ‖p.1‖ = 1} :=
    hψR ▸ subset_inter (hint ▸ inter_subset_right) hDR'
  replace hint := hint.subset
  have hBR := image_subset_range φ {p | ‖p.1‖ = 1}
  have hBR' := image_subset_range ψ {p | ‖p.1‖ = 1}
  rw [← hφR, ← hψR, ← sdiff_self_inter (s := range f) (t := C), ← hfC]
  obtain ⟨χ, hχ, hχr, hsub⟩ := Canon.exists_isEmbedding_union_of_disc hφ hψ hf hDR hDR' hint
  refine isBallPair_of_isEmbedding hχ hχr ?_
  obtain ⟨g, hg, hgC, hfg, hgun⟩ := Canon.exists_disc_complement hφ hf hDR
  obtain ⟨g', hg', hgC', hfg', hgun'⟩ := Canon.exists_disc_complement hψ hf hDR'
  set C := f '' {p | ‖p.1‖ = 1}
  set Z := χ '' {p | ‖p.1‖ = 1}
  have hZc : IsClosed Z :=
    ((isClosed_eq (by fun_prop) continuous_const).isCompact.image hχ.continuous).isClosed
  -- each complementary disc lies in the sphere of the union
  have hCg : C ⊆ range g := hgC.subset.trans (image_subset_range _ _)
  have hCg' : C ⊆ range g' := hgC'.subset.trans (image_subset_range _ _)
  have hgZ : range g ⊆ Z := by
    refine (hgC ▸ subset_closure_diff_of_isEmbedding hg).trans
      (closure_minimal (fun x hx => hsub ⟨.inl (hgun.subset (.inr hx.1)), fun hf' => ?_⟩) hZc)
    exact hx.2 (hfg ⟨hf', hx.1⟩)
  have hgZ' : range g' ⊆ Z := by
    refine (hgC' ▸ subset_closure_diff_of_isEmbedding hg').trans
      (closure_minimal (fun x hx => hsub ⟨.inr (hgun'.subset (.inr hx.1)), fun hf' => ?_⟩) hZc)
    exact hx.2 (hfg' ⟨hf', hx.1⟩)
  have hgg : range g ∩ range g' ⊆ g '' {p | ‖p.1‖ = 1} := fun x hx => hgC ▸ hfg
    ⟨hint ⟨hBR (hgun.subset (.inr hx.1)), hBR' (hgun'.subset (.inr hx.2))⟩, hx.1⟩
  obtain ⟨s⟩ := Canon.nonempty_homeomorph_sphere_of_discs hg hg' (hgC.symm.trans hgC') hgg
  -- an embedded sphere in a sphere is all of it
  obtain ⟨e⟩ := nonempty_image_rim_homeomorph hχ
  have hgs : range g ∪ range g' ⊆ Z := union_subset hgZ hgZ'
  have hZeq : Z = range g ∪ range g' := by
    refine Subset.antisymm (fun y hy => ?_) hgs
    obtain ⟨x, hx⟩ := Canon.surjective_of_injective_sphere2
      (j := e ∘ inclusion hgs ∘ s.symm)
      (e.continuous.comp ((continuous_inclusion hgs).comp s.symm.continuous))
      (e.injective.comp ((inclusion_injective hgs).comp s.symm.injective)) (e ⟨y, hy⟩)
    have hxy : (s.symm x : X) = y := congrArg Subtype.val (e.injective hx :)
    exact hxy ▸ (s.symm x).2
  rw [hZeq]
  ext x
  constructor
  · rintro (hx | hx)
    · exact ⟨.inl (hgun.subset (.inr hx)), fun h => h.2 (hfg ⟨h.1, hx⟩)⟩
    · exact ⟨.inr (hgun'.subset (.inr hx)), fun h => h.2 (hfg' ⟨h.1, hx⟩)⟩
  · rintro ⟨hx | hx, hn⟩
    · exact (hgun.superset hx).elim (fun h => .inl (hCg (by_contra fun h' => hn ⟨h, h'⟩))) .inl
    · exact (hgun'.superset hx).elim (fun h => .inr (hCg' (by_contra fun h' => hn ⟨h, h'⟩))) .inr

/-- Two balls which cover the space and meet exactly in their common sphere make a 3-sphere. -/
theorem nonempty_homeomorph_sphere_of_isBallPair
    (hB : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) B R)
    (hB' : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) B' R)
    (hcover : B ∪ B' = univ) (hint : B ∩ B' ⊆ R) (hrim : B ∩ R = B' ∩ R) :
    Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨φ, hφ, rfl, hφR⟩ := exists_isEmbedding_of_isBallPair hB
  obtain ⟨ψ, hψ, rfl, hψR⟩ := exists_isEmbedding_of_isBallPair hB'
  refine Manifold3.nonempty_homeomorph_sphere_of_isEmbedding_closedBall hφ hψ hcover
    (fun y => ⟨fun hy => ?_, fun hy => (hrim.subset (hφR.subset (mem_image_of_mem φ hy))).1⟩)
    (fun y => ⟨fun hy => ?_, fun hy => (hrim.superset (hψR.subset (mem_image_of_mem ψ hy))).1⟩)
  · obtain ⟨z, hz, e⟩ := hφR.superset
      ⟨mem_range_self y, hint ⟨mem_range_self y, hy⟩⟩
    exact hφ.injective e ▸ hz
  · obtain ⟨z, hz, e⟩ := hψR.superset
      ⟨mem_range_self y, hint ⟨hy, mem_range_self y⟩⟩
    exact hψ.injective e ▸ hz

end NormalSurfaces
