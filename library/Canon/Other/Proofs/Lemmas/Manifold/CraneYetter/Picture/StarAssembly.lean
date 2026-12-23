import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Stars
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.StarPicture

/-!
# The star picture of a space in blocks

A space is made of regions, each pictured in the model of its block, that meet in faces seen by
the two blocks through one chart and its mirror image, and of solid tori seen along the arcs. The
blocks moved and pushed picture the space in stars along the arch system of the pictured tubes.

## Main definitions

* `Canon.CraneYetter.IsPicturedSpace`: such a space;
* `Canon.CraneYetter.faceChart`: the chart of a face as a finger sees it.

## Main results

* `Canon.CraneYetter.IsPicturedSpace.exists_starPicture`: its star picture.
-/

open Set Real Metric Function Topology

noncomputable section

namespace Canon.CraneYetter

open ChainMail Link Link.IsOpenTubeFamily

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The chart of a face in the coordinates at the end of a finger: as it is at a positive side, its
mirror image at a negative one. -/
def faceChart {σ Y : Type*} (H : σ → Y → ℂ × ℝ) (x : σ × Bool) (y : Y) : ℂ × ℝ :=
  if x.2 then H x.1 y else fingerMirror (H x.1 y)

/-- What a pushed finger does to the coordinates at its end, by the sign of its side. -/
def endMap (up : Bool) (x : ℂ × ℝ) : ℂ × ℝ :=
  if up then ((starRingEnd ℂ) x.1, x.2) else (-x.1, -x.2)

theorem endMap_involutive (up : Bool) : Involutive (endMap up) := fun x => by
  cases up <;> simp [endMap]

theorem endMap_mem_openConeModel {up : Bool} {x : ℂ × ℝ} :
    endMap up x ∈ openConeModel (!up) ↔ x ∈ openConeModel false := by
  cases up <;> simp [endMap, openConeModel, sideSign]

theorem endMap_mem_coneBoundaryModel {up : Bool} {x : ℂ × ℝ} :
    endMap up x ∈ coneBoundaryModel (!up) ↔ x ∈ coneBoundaryModel false := by
  cases up <;> simp [endMap, coneBoundaryModel, sideSign]

theorem fingerPoint_injective (k : Fin 5) : Injective (fingerPoint k) := fun x y e => by
  have e0 := congrArg (fun a : E => a 0) e
  have e1 := congrArg (fun a : E => a 1) e
  have e2 := congrArg (fun a : E => a 2) e
  simp [fingerPoint] at e0 e1 e2
  exact Prod.ext (Complex.ext (by linarith) (by linarith)) (by linarith)

/-- The points of a cone lie well inside the star, where a push is rigid. -/
theorem coneModel_bounds {x : ℂ × ℝ}
    (hx : x ∈ openConeModel false ∪ coneBoundaryModel false) :
    ‖x.1‖ ≤ 1 / 2 ∧ x.2 ∈ Icc (-1 : ℝ) (-1 / 2) := by
  have := norm_nonneg x.1
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ <;>
    · simp only [sideSign, cond_false] at h1 h2
      exact ⟨by linarith, by linarith, by linarith⟩

theorem fingerPoint_mem_starInner (k : Fin 5) {x : ℂ × ℝ}
    (hx : x ∈ openConeModel false ∪ coneBoundaryModel false) :
    fingerPoint k x ∈ starInner := by
  obtain ⟨h1, h2, h3⟩ := coneModel_bounds hx
  have hr := (Complex.abs_re_le_norm x.1).trans h1
  have hi := (Complex.abs_im_le_norm x.1).trans h1
  refine .inr ⟨k, ?_, ?_, ?_, ?_⟩ <;> simp [fingerPoint, abs_mul] <;> linarith

variable {σ : Type} [DecidableEq σ] {L L' : List (σ × Bool)} {dir : Fin 4 → Bool} {ν : Type}
  {place : ν → ℕ} {B : ν → BlockArcs} {side : ν → Fin 5 → σ × Bool} {K : Link}
  {tube : Fin K.numComponents → ℝ × ℂ → E} {ring : σ → Fin K.numComponents}
  {comp : (σ × Bool) × Fin 4 → Fin K.numComponents}

/-- A pushed finger in the coordinates of the arch of its pair. -/
theorem IsBlockPush.apply_endMap {n : ℕ} {sd : Fin 5 → σ × Bool} {G : E ≃ₜ E}
    (hG : IsBlockPush L L' n sd G) (k : Fin 5) {x : ℂ × ℝ}
    (hx : x ∈ openConeModel false ∪ coneBoundaryModel false) :
    G (fingerPoint k x) = archCoord L' (L'.idxOf ((sd k).1, true)) (endMap (sd k).2 x) := by
  obtain ⟨h1, h2, h3⟩ := coneModel_bounds hx
  rw [hG.apply_fingerPoint k x.1 x.2 (by linarith) ⟨by linarith, by linarith⟩, endMap]
  split_ifs <;> rfl

/-- A space in blocks: regions with faces at the fingers and solid tori along the arcs, which have
the meridional angle as first coordinate. -/
structure IsPicturedSpace {Y τ : Type} [TopologicalSpace Y] (side : ν → Fin 5 → σ × Bool)
    (region : ν → Set Y) (face : σ → Set Y) (rim : ν → Fin 10 → Set Y)
    (angle : ν → Fin 10 → Y → Circle) (torus : τ → Circle × ℂ → Y) (tri : ν → Fin 10 → τ) :
    Prop where
  isCompact_region : ∀ ξ, IsCompact (region ξ)
  face_subset : ∀ ξ k, face (side ξ k).1 ⊆ region ξ
  mem_face_of_mem_inter : ∀ ξ η, ξ ≠ η → ∀ y ∈ region ξ ∩ region η,
    ∃ c, y ∈ face c ∧ (∃ k, (side ξ k).1 = c) ∧ ∃ k, (side η k).1 = c
  continuousOn_torus : ∀ Δ, ContinuousOn (torus Δ) {p | ‖p.2‖ ≤ 1}
  torus_eq_imp : ∀ Δ Δ', ∀ p ∈ {p : Circle × ℂ | ‖p.2‖ ≤ 1}, ∀ p' ∈ {p : Circle × ℂ | ‖p.2‖ ≤ 1},
    torus Δ p = torus Δ' p' → Δ = Δ' ∧ p = p'
  exists_region : ∀ Δ p, ‖(p : Circle × ℂ).2‖ = 1 → ∃ ξ, torus Δ p ∈ region ξ
  torus_region : ∀ ξ Δ p, ‖(p : Circle × ℂ).2‖ ≤ 1 → torus Δ p ∈ region ξ →
    ‖p.2‖ = 1 ∧ ∃ a, tri ξ a = Δ ∧ torus Δ p ∈ rim ξ a ∧ angle ξ a (torus Δ p) = p.1
  cover : ∀ y, (∃ ξ, y ∈ region ξ) ∨ ∃ Δ p, ‖(p : Circle × ℂ).2‖ ≤ 1 ∧ torus Δ p = y

variable {Y τ : Type} [TopologicalSpace Y] {region : ν → Set Y} {face : σ → Set Y}
  {H : σ → Y → ℂ × ℝ} {rim : ν → Fin 10 → Set Y} {angle : ν → Fin 10 → Y → Circle}
  {torus : τ → Circle × ℂ → Y} {tri : ν → Fin 10 → τ}

/-- **The star picture.** A space in blocks with the block pictures is pictured in stars along the
arch system of the pictured tubes, with the same regions, faces and tori. -/
theorem IsPicturedSpace.exists_starPicture
    (S : IsPicturedSpace side region face rim angle torus tri)
    (R : IsBlockRow L L' dir place B side)
    (T : IsPicturedTubes L L' dir place B side K tube ring comp)
    (P : ∀ ξ, BlockPicture (B ξ) (region ξ) (fun k => face (side ξ k).1)
      (fun k => faceChart H (side ξ k)) (rim ξ) (angle ξ))
    {strand : τ → Fin K.numComponents} (hinj : Injective strand)
    (hrange : range strand = (range ring)ᶜ)
    (htri : ∀ ξ a, strand (tri ξ a) =
      comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2)) :
    ∃ Q : StarPicture (T.archSystem R.paired) ν τ Y,
      Q.region = region ∧ Q.face = face ∧ Q.torus = torus ∧ Q.strand = strand := by
  have h := R.paired
  choose G hG using R.exists_push
  obtain ⟨σ₀, hin, hout⟩ := exists_starModel
  choose Ĝ hĜ using fun ξ => exists_sphereHomeomorph (G ξ)
  choose Ĥ hĤ using fun ξ => exists_sphereHomeomorph (σ₀.trans (G ξ))
  choose outer ho₁ ho₂ ho₃ ho₄ using fun ξ =>
    exists_outerChart (Ĥ ξ) (b := 5000 / 5001) (by norm_num) (by norm_num)
  choose sideOf fingerOf hside using fun (c : σ) (b : Bool) => R.exists_side (c, !b)
  set A := T.archSystem h with hA
  let star : ν → E → SphereThree := fun ξ v => toSphereThree (G ξ (σ₀ v))
  have hstar : ∀ ξ, (fun v => Ĥ ξ (toSphereThree v)) = star ξ := fun ξ => funext fun v => by
    rw [hĤ]; rfl
  have inner : ∀ ξ x, x ∈ starInner →
      toSphereThree (G ξ x) ∈ star ξ '' closedBall 0 (5000 / 5001) := by
    intro ξ x hx
    obtain ⟨v, hv, rfl⟩ := hin hx
    exact ⟨v, hv, rfl⟩
  have inner' : ∀ ξ x, x ∈ starInner → toSphereThree (G ξ x) ∈ star ξ '' closedBall 0 1 :=
    fun ξ x hx => image_mono (closedBall_subset_closedBall (by norm_num)) (inner ξ x hx)
  have notOuter : ∀ ξ x, x ∈ starInner → toSphereThree (G ξ x) ∉ range (outer ξ) := fun ξ x hx =>
    disjoint_right.1 (ho₄ ξ) (hstar ξ ▸ inner ξ x hx)
  have apart : Pairwise fun ξ η =>
      Disjoint (star ξ '' closedBall 0 1) (star η '' closedBall 0 1) := by
    intro ξ η hne
    have key : ∀ ζ, star ζ '' closedBall 0 1 ⊆ toSphereThree '' (G ζ '' starOuter) := by
      rintro ζ _ ⟨v, hv, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (hout (mem_image_of_mem _ hv)))
    exact ((R.disjoint_push hne (hG ξ) (hG η)).image (injOn_univ.2 toSphereThree_injective)
      (subset_univ _) (subset_univ _)).mono (key ξ) (key η)
  have cone : ∀ ξ k x, x ∈ openConeModel false ∪ coneBoundaryModel false →
      Ĝ ξ (toSphereThree (fingerPoint k x)) = A.archMap (side ξ k).1 (endMap (side ξ k).2 x) :=
    fun ξ k x hx => by
      rw [hĜ, (hG ξ).apply_endMap k hx]
      rfl
  have openImage : ∀ ξ k, Ĝ ξ '' (toSphereThree '' modelCone k) =
      A.openCone (side ξ k).1 (!(side ξ k).2) := by
    intro ξ k
    rw [modelCone, image_image, image_image, ArchSystem.openCone]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, endMap_mem_openConeModel.2 hx, (cone ξ k x (.inl hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : endMap (side ξ k).2 x ∈ openConeModel false :=
        endMap_mem_openConeModel.1 (by rwa [endMap_involutive])
      exact ⟨_, hx', by simp only; rw [cone ξ k _ (.inl hx'), endMap_involutive]⟩
  have boundaryImage : ∀ ξ k, Ĝ ξ '' (toSphereThree '' modelConeBoundary k) =
      A.coneBoundary (side ξ k).1 (!(side ξ k).2) := by
    intro ξ k
    rw [modelConeBoundary, image_image, image_image, ArchSystem.coneBoundary]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, endMap_mem_coneBoundaryModel.2 hx, (cone ξ k x (.inr hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : endMap (side ξ k).2 x ∈ coneBoundaryModel false :=
        endMap_mem_coneBoundaryModel.1 (by rwa [endMap_involutive])
      exact ⟨_, hx', by simp only; rw [cone ξ k _ (.inr hx'), endMap_involutive]⟩
  have tubeImage : ∀ ξ, Ĝ ξ '' (toSphereThree '' (B ξ).cutTubes) =
      A.cutTubes ∩ star ξ '' closedBall 0 1 := by
    intro ξ
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨_, ⟨hy, a, ⟨s, e⟩, he, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨⟨b, hb⟩, hmid, hmem⟩ := R.push_ribbonTube T (hG ξ) a he.le hy
      rw [hĜ]
      exact ⟨⟨⟨_, T.comp_notMem _, (b, e), he, hb⟩, hmid⟩, inner' ξ _ hmem⟩
    · rintro q ⟨⟨⟨j, hj, ⟨b, e⟩, he, rfl⟩, hmid⟩, hq⟩
      obtain ⟨η, a, s, hy, hp, -⟩ :=
        R.exists_ribbonTube_of_tube T hG hj (show ‖e‖ ≤ 1 from he.le) hmid
      obtain rfl : ξ = η := by
        by_contra hne
        refine disjoint_left.1 (apart hne) hq ?_
        show sphereTube tube j (b, e) ∈ _
        rw [← hp]
        exact inner' η _ (R.push_ribbonTube T (hG η) a he.le hy).2.2
      exact ⟨_, mem_image_of_mem _ ⟨hy, a, (s, e), he, rfl⟩, by rw [hĜ, hp]; rfl⟩
  have conesOf : ∀ ξ, (⋃ k, A.openCone (side ξ k).1 (!(side ξ k).2)) =
      ⋃ (t) (b) (_ : sideOf t b = ξ), A.openCone t b := by
    intro ξ
    refine Subset.antisymm (iUnion_subset fun k => ?_)
      (iUnion_subset fun t => iUnion_subset fun b => iUnion_subset fun hb => ?_)
    · have hs : sideOf (side ξ k).1 (!(side ξ k).2) = ξ :=
        (R.injective_side (l := k) ((hside _ _).trans (by simp))).1
      exact fun q hq => mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨hs, hq⟩⟩⟩
    · subst hb
      refine Subset.trans (le_of_eq ?_) (subset_iUnion _ (fingerOf t b))
      rw [hside t b]
      simp
  refine ⟨{
      region := region
      isCompact_region := S.isCompact_region
      face := face
      side := sideOf
      face_subset := fun t b => ?_
      mem_face_of_mem_inter := fun ξ η hne y hy => ?_
      picture := fun ξ y => Ĝ ξ ((P ξ).picture y)
      continuousOn_picture := fun ξ =>
        (Ĝ ξ).continuous.comp_continuousOn (P ξ).continuousOn_picture
      injOn_picture := fun ξ => (Ĝ ξ).injective.comp_injOn (P ξ).injOn_picture
      star := star
      isOpenEmbedding_star := fun ξ => isOpenEmbedding_toSphereThree.comp
        ((G ξ).isOpenEmbedding.comp σ₀.isOpenEmbedding)
      outer := outer
      isOpenEmbedding_outer := ho₁
      outer_eq_star := fun ξ v hv => (ho₂ ξ v hv).trans (congrFun (hstar ξ) v)
      image_outer := fun ξ => by rw [ho₃, hstar]
      disjoint_star := apart
      cutTubes_subset := ?_
      cone_subset := fun t b => ?_
      image_picture := fun ξ => ?_
      disjoint_outer_cone := fun t b => ?_
      disjoint_outer_cutTubes := fun ξ => ?_
      mem_face_iff := fun t b y hy => ?_
      face_match := fun t y hy => ?_
      strand := strand
      injective_strand := hinj
      range_strand := hrange
      torus := torus
      continuousOn_torus := S.continuousOn_torus
      torus_eq_imp := S.torus_eq_imp
      exists_region := S.exists_region
      picture_torus := fun ξ Δ p hp hmem => ?_
      cover := S.cover }, rfl, rfl, rfl, rfl⟩
  · have := S.face_subset (sideOf t b) (fingerOf t b)
    rwa [hside t b] at this
  · obtain ⟨c, hc, ⟨k, hk⟩, l, hl⟩ := S.mem_face_of_mem_inter ξ η hne y hy
    have : ∀ ζ m, (side ζ m).1 = c → ζ ∈ range (sideOf c) := fun ζ m hm =>
      ⟨!(side ζ m).2, (R.injective_side (k := fingerOf c (!(side ζ m).2)) (l := m)
        ((hside _ _).trans (by subst hm; simp))).1⟩
    exact ⟨c, hc, pair_subset (this ξ k hk) (this η l hl)⟩
  · rintro q ⟨⟨j, hj, ⟨b, e⟩, he, rfl⟩, hmid⟩
    obtain ⟨η, a, s, hy, hp, -⟩ :=
      R.exists_ribbonTube_of_tube T hG hj (show ‖e‖ ≤ 1 from he.le) hmid
    refine mem_iUnion.2 ⟨η, ?_⟩
    show sphereTube tube j (b, e) ∈ _
    rw [← hp]
    exact inner' η _ (R.push_ribbonTube T (hG η) a he.le hy).2.2
  · rintro q (hq | hq)
    · have := openImage (sideOf t b) (fingerOf t b)
      rw [hside t b, Bool.not_not] at this
      rw [← this] at hq
      obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := hq
      rw [hĜ]
      exact inner' _ _ (fingerPoint_mem_starInner _ (.inl hx))
    · have := boundaryImage (sideOf t b) (fingerOf t b)
      rw [hside t b, Bool.not_not] at this
      rw [← this] at hq
      obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := hq
      rw [hĜ]
      exact inner' _ _ (fingerPoint_mem_starInner _ (.inr hx))
  · rw [← image_image, (P ξ).image_picture, image_compl_eq (Ĝ ξ).bijective, image_union,
      image_union, tubeImage, image_iUnion, image_iUnion]
    simp only [openImage]
    rw [conesOf]
  · rw [disjoint_right]
    rintro q (hq | hq)
    · have := openImage (sideOf t b) (fingerOf t b)
      rw [hside t b, Bool.not_not] at this
      rw [← this] at hq
      obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := hq
      rw [hĜ]
      exact notOuter _ _ (fingerPoint_mem_starInner _ (.inl hx))
    · have := boundaryImage (sideOf t b) (fingerOf t b)
      rw [hside t b, Bool.not_not] at this
      rw [← this] at hq
      obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := hq
      rw [hĜ]
      exact notOuter _ _ (fingerPoint_mem_starInner _ (.inr hx))
  · rw [disjoint_right, ← tubeImage]
    rintro _ ⟨_, ⟨_, ⟨hy, a, ⟨s, e⟩, he, rfl⟩, rfl⟩, rfl⟩
    rw [hĜ]
    exact notOuter ξ _ (R.push_ribbonTube T (hG ξ) a he.le hy).2.2
  · have h1 := (P (sideOf t b)).mem_face_iff (fingerOf t b) y hy
    have h2 := boundaryImage (sideOf t b) (fingerOf t b)
    simp only [hside t b, Bool.not_not] at h1 h2
    rw [h1, ← h2, (Ĝ _).injective.mem_set_image]
  · have at_side : ∀ b, ∃ x ∈ coneBoundaryModel false,
        x = faceChart H (t, !b) y ∧
          Ĝ (sideOf t b) ((P (sideOf t b)).picture y) = A.archMap t (endMap (!b) x) := by
      intro b
      have hy' : y ∈ face (side (sideOf t b) (fingerOf t b)).1 := by rw [hside]; exact hy
      have hreg := S.face_subset _ _ hy'
      have hpf := (P (sideOf t b)).picture_face (fingerOf t b) y ⟨hreg, hy'⟩
      have hmem := ((P (sideOf t b)).mem_face_iff (fingerOf t b) y hreg).1 hy'
      rw [hpf, toSphereThree_injective.mem_set_image, modelConeBoundary,
        (fingerPoint_injective _).mem_set_image] at hmem
      refine ⟨_, hmem, by rw [hside], ?_⟩
      rw [hpf, cone _ _ _ (.inr hmem), hside]
    obtain ⟨x, hx, hxe, ht⟩ := at_side true
    obtain ⟨x', hx', hxe', hf⟩ := at_side false
    refine ⟨endMap false x, endMap_mem_coneBoundaryModel (up := false) |>.2 hx, ht, ?_⟩
    rw [hf, hxe, hxe']
    congr 1
    simp [faceChart, endMap, fingerMirror, archReflection]
  · obtain ⟨hnorm, a, rfl, hrim, hang⟩ := S.torus_region ξ Δ p hp hmem
    obtain ⟨⟨s', e⟩, he, hy, hpic⟩ := ((P ξ).mem_rim_iff a _ hmem).1 hrim
    obtain ⟨s, hs⟩ := (P ξ).picture_rim a _ ⟨hmem, hrim⟩
    obtain ⟨-, rfl, rfl⟩ : a = a ∧ s' = s ∧ e = (angle ξ a (torus (tri ξ a) p) : ℂ) := by
      obtain ⟨h1, h2⟩ := (B ξ).ribbonTube_inj a a (s', e) (s, _) (by linarith [he.le])
        (by rw [Circle.norm_coe]; norm_num) (toSphereThree_injective (hpic.symm.trans hs))
      exact ⟨h1, Prod.mk.inj h2⟩
    obtain ⟨⟨b, hb⟩, hmid, hin'⟩ := R.push_ribbonTube T (hG ξ) a he.le hy
    refine ⟨hnorm, ?_, ?_, b, ?_⟩
    · simp only [hpic, hĜ]
      exact notOuter ξ _ hin'
    · simp only [hpic, hĜ]
      exact hmid
    · simp only [hpic, hĜ]
      rw [htri, ← hb, hang]
      rfl

end Canon.CraneYetter

end
