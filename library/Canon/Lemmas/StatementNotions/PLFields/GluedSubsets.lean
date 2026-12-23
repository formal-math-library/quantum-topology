import Canon.Lemmas.StatementNotions.BallRefinement.Fibres
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Covers
import Canon.Lemmas.StatementNotions.PLManifold.CubeManifold
import Canon.Lemmas.StatementNotions.PLManifold.Maps

/-!
# Subsets of a manifold glued to itself

Let `W` be the manifold `X`, glued to itself along a seam.  Away from the seam, subsets of `X` have
the same germs as their images in `W`.  At the seam, the two halves of a submanifold that meet along
the seam are glued to a submanifold.

## Main results

* `PLBlob.Manifold.range_mem_nhds_iff`: invariance of domain.
* `PLBlob.Gluing.sameGerm_image_proj`: germs of subsets away from the seam.
* `PLBlob.Gluing.isLocallyCube_image_proj`: submanifolds that are cut by the seam.
-/

open Set Function Filter Topology PLTopology

noncomputable section

namespace PLBlob

variable {k j : ℕ}

/-- Every point of a manifold has small neighbourhoods that are cubes. -/
theorem Manifold.exists_cube_nhds (X : Manifold k) {x : X} {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ i : cubeManifold k → X, IsPL i ∧ Injective i ∧ range i ∈ 𝓝 x ∧ range i ⊆ N := by
  obtain ⟨B, hB, hBx, ⟨e⟩⟩ :=
    (X.isLocallyCube x x.2).exists_subset x.2 (mem_nhds_subtype_iff_nhdsWithin.1 hN)
  have hBX : B ⊆ X.carrier := fun z hz => (hB hz).1
  have hr : range (inclusion hBX ∘ e.symm) = Subtype.val ⁻¹' B := by
    rw [(EquivLike.surjective e.symm).range_comp, range_inclusion]
    rfl
  refine ⟨inclusion hBX ∘ e.symm, (isPL_inclusion hBX).comp e.symm.isPL,
    (inclusion_injective hBX).comp (EquivLike.injective e.symm), ?_, ?_⟩
  · rw [hr]
    exact preimage_coe_mem_nhds_subtype.2 hBx
  · rw [hr]
    intro z hz
    obtain ⟨y, hy, hyz⟩ := (hB hz).2
    exact Subtype.ext hyz ▸ hy

/-- **Invariance of domain**: a manifold that is embedded in a boundary, of the same dimension, is a
neighbourhood of its interior points. -/
theorem Manifold.range_mem_nhds_iff {X : Manifold (k + 1)} {L : Manifold k} {i : L → X.boundary}
    (hi : IsPL i) (hinj : Injective i) {l : L} : range i ∈ 𝓝 (i l) ↔ l ∉ L.rim := by
  obtain ⟨z, hz⟩ := exists_sameGerm_boundarySet (X.isLocallyCube _ (X.boundary_subset (i l).2))
    (i l).2
  have h := mem_nhdsWithin_iff_notMem_rimSet (k := k) (P := Subtype.val '' range i)
    (Subtype.coe_image_subset _ _) ⟨_, mem_range_self l, rfl⟩
    (isLocallyCube_image hi hinj ⟨_, mem_range_self l, rfl⟩) hz
  rw [mem_rimSet_image hi hinj, ← L.mem_bdry_carrier] at h
  refine mem_nhds_subtype_iff_nhdsWithin.trans (h.trans (not_congr ?_))
  exact ⟨fun ⟨y, hy, hyl⟩ => Subtype.ext hyl ▸ hy, fun hl => ⟨l, hl, rfl⟩⟩

/-- Being a boundary point is a property of the germ, in every dimension. -/
theorem mem_rimSet_iff_rimSet_of_sameGerm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Set E} {x : E} {Q : Set F} {y : F}
    (h : SameGerm P x Q y) : x ∈ rimSet j P ↔ y ∈ rimSet j Q := by
  cases j with
  | zero => exact Iff.rfl
  | succ j => exact mem_boundarySet_iff_of_sameGerm h

/-- An embedding preserves the germs of subsets. -/
theorem sameGerm_image {m : ℕ} {L : Manifold k} {W : Manifold m} {i : L → W} (hi : IsPL i)
    (hinj : Injective i) {P : Set L} {l : L} (hl : l ∈ P) :
    SameGerm (Subtype.val '' P) l.1 (Subtype.val '' (i '' P)) (i l).1 := by
  obtain ⟨e, he⟩ := exists_plHomeo_range hi hinj
  refine sameGerm_iff.2 ⟨_, subset_rfl, _, subset_rfl, self_mem_nhdsWithin, self_mem_nhdsWithin,
    e.restrict (Subtype.coe_image_subset _ _) (image_mono (image_subset_range _ _)) fun x => ?_,
    mem_image_of_mem _ hl, he l⟩
  rw [he, Subtype.val_injective.mem_set_image, Subtype.val_injective.mem_set_image,
    hinj.mem_set_image]

/-- Subsets that agree near a point have the same germ there. -/
theorem sameGerm_of_eventuallyEq {W : Manifold k} {P Q : Set W} {w : W} (hw : w ∈ P)
    (h : ∀ᶠ z in 𝓝 w, z ∈ Q ↔ z ∈ P) :
    SameGerm (Subtype.val '' P) w.1 (Subtype.val '' Q) w.1 := by
  refine sameGerm_of_eventually (mem_image_of_mem _ hw) ?_
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  filter_upwards [h] with z hz
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact mem_image_of_mem _ ((hz a rfl).1 ha)
  · rintro ⟨a, ha, rfl⟩
    exact mem_image_of_mem _ ((hz a rfl).2 ha)

/-- The preimage of a subset under an embedding has the same germs where the image is a
neighbourhood. -/
theorem sameGerm_preimage {L X : Manifold k} {i : L → X} (hi : IsPL i) (hinj : Injective i)
    {K : Set X} {l : L} (hl : i l ∈ K) (h : range i ∈ 𝓝 (i l)) :
    SameGerm (Subtype.val '' (i ⁻¹' K)) l.1 (Subtype.val '' K) (i l).1 := by
  refine (sameGerm_image hi hinj (mem_preimage.2 hl)).trans
    (sameGerm_of_eventuallyEq (mem_image_of_mem _ hl) ?_)
  filter_upwards [h] with y hy
  rw [image_preimage_eq_inter_range]
  exact (and_iff_left hy).symm

namespace Gluing

variable {X W : Manifold (k + 1)} (g : Gluing X W)

/-- The same gluing with the two copies of the seam exchanged. -/
def symm : Gluing X W where
  seam := g.seam
  fst := g.snd
  snd := g.fst
  isPL_fst := g.isPL_snd
  isPL_snd := g.isPL_fst
  fst_injective := g.snd_injective
  snd_injective := g.fst_injective
  disjoint_range := g.disjoint_range.symm
  proj := g.proj
  isPL_proj := g.isPL_proj
  proj_surjective := g.proj_surjective
  proj_eq_iff x y := (g.proj_eq_iff x y).trans
    (or_congr_right (exists_congr fun _ => or_comm))

theorem incl_fst_ne (p q : g.seam) : X.incl (g.fst p) ≠ X.incl (g.snd q) := fun h =>
  disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨q, (X.incl_injective h).symm⟩

theorem proj_fst (p : g.seam) : g.proj (X.incl (g.fst p)) = g.proj (X.incl (g.snd p)) :=
  (g.proj_eq_iff _ _).2 (.inr ⟨p, .inl ⟨rfl, rfl⟩⟩)

/-- The two sides of a point of the seam. -/
structure Sides (s : g.seam) where
  /-- The first side. -/
  left : cubeManifold (k + 1) → X
  /-- The second side. -/
  right : cubeManifold (k + 1) → X
  isPL_left : IsPL left
  isPL_right : IsPL right
  left_injective : Injective left
  right_injective : Injective right
  left_mem_nhds : range left ∈ 𝓝 (X.incl (g.fst s))
  right_mem_nhds : range right ∈ 𝓝 (X.incl (g.snd s))
  disjoint : Disjoint (range left) (range right)
  snd_notMem : ∀ q, X.incl (g.snd q) ∉ range left
  fst_notMem : ∀ q, X.incl (g.fst q) ∉ range right

theorem nonempty_sides (s : g.seam) : Nonempty (g.Sides s) := by
  have hc {f : g.seam → X.boundary} (hf : IsPL f) : IsClosed (range (X.incl ∘ f)) :=
    (isCompact_range (X.isPL_incl.comp hf).continuous).isClosed
  obtain ⟨U, U', hU, hU', hUU'⟩ := t2_separation_nhds (g.incl_fst_ne s s)
  obtain ⟨i, hi, hi', hip, hiU⟩ := X.exists_cube_nhds (inter_mem hU
    ((hc g.isPL_snd).isOpen_compl.mem_nhds fun ⟨q, hq⟩ => g.incl_fst_ne s q hq.symm))
  obtain ⟨j, hj, hj', hjp, hjU⟩ := X.exists_cube_nhds (inter_mem hU'
    ((hc g.isPL_fst).isOpen_compl.mem_nhds fun ⟨q, hq⟩ => g.incl_fst_ne q s hq))
  exact ⟨i, j, hi, hj, hi', hj', hip, hjp,
    hUU'.mono (fun x hx => (hiU hx).1) fun x hx => (hjU hx).1,
    fun q hq => (hiU hq).2 ⟨q, rfl⟩, fun q hq => (hjU hq).2 ⟨q, rfl⟩⟩

namespace Sides

variable {g} {s : g.seam} (S : g.Sides s) {K : Set X}

/-- The sides in the other order. -/
def symm : g.symm.Sides s where
  left := S.right
  right := S.left
  isPL_left := S.isPL_right
  isPL_right := S.isPL_left
  left_injective := S.right_injective
  right_injective := S.left_injective
  left_mem_nhds := S.right_mem_nhds
  right_mem_nhds := S.left_mem_nhds
  disjoint := S.disjoint.symm
  snd_notMem := S.fst_notMem
  fst_notMem := S.snd_notMem

theorem proj_left_injective : Injective (g.proj ∘ S.left) := fun x y hxy => by
  rcases (g.proj_eq_iff _ _).1 hxy with h | ⟨q, ⟨-, h⟩ | ⟨h, -⟩⟩
  exacts [S.left_injective h, (S.snd_notMem q ⟨y, h⟩).elim, (S.snd_notMem q ⟨x, h⟩).elim]

/-- The image of a subset on the first side has the same germs. -/
theorem sameGerm_left {x : cubeManifold (k + 1)} (hx : S.left x ∈ K)
    (h : range S.left ∈ 𝓝 (S.left x)) :
    SameGerm (Subtype.val '' ((g.proj ∘ S.left) '' (S.left ⁻¹' K))) (g.proj (S.left x)).1
      (Subtype.val '' K) (S.left x).1 :=
  .trans (.symm (sameGerm_image (g.isPL_proj.comp S.isPL_left) S.proj_left_injective
    (mem_preimage.2 hx))) (sameGerm_preimage S.isPL_left S.left_injective hx h)

/-- The boundary of a subset on the first side. -/
theorem eventually_mem_boundarySet (hY : ∀ q, X.incl (g.fst q) ∈ K ↔ X.incl (g.snd q) ∈ K)
    (hb : ∀ᶠ x in 𝓝 (X.incl (g.fst s)), x ∈ K →
      (x.1 ∈ boundarySet (j + 1) (Subtype.val '' K) ↔ x ∈ range (X.incl ∘ g.fst))) :
    ∀ᶠ z in 𝓝 (g.proj (X.incl (g.fst s)) : Fin W.ambientDim → ℝ),
      z ∈ boundarySet (j + 1) (Subtype.val '' ((g.proj ∘ S.left) '' (S.left ⁻¹' K))) ↔
        z ∈ Subtype.val '' ((g.proj ∘ S.left) '' (S.left ⁻¹' K)) ∩
          Subtype.val '' ((g.proj ∘ S.right) '' (S.right ⁻¹' K)) := by
  obtain ⟨l, hl⟩ := mem_of_mem_nhds S.left_mem_nhds
  have he : IsEmbedding fun x => (g.proj (S.left x) : Fin W.ambientDim → ℝ) := .comp .subtypeVal
    ((g.isPL_proj.comp S.isPL_left).continuous.isClosedEmbedding S.proj_left_injective).isEmbedding
  have ha : IsClosedEmbedding (X.incl ∘ g.fst) :=
    (X.isPL_incl.comp g.isPL_fst).continuous.isClosedEmbedding
      (X.incl_injective.comp g.fst_injective)
  have hc := S.isPL_left.continuous.continuousAt (x := l)
  have h2 : ∀ᶠ y in 𝓝 (X.incl (g.fst s)), ∀ q, X.incl (g.fst q) = y →
      X.incl (g.snd q) ∈ range S.right := by
    refine eventually_comap.1 (.filter_mono (ha.isEmbedding.nhds_eq_comap s).ge ?_)
    exact (X.isPL_incl.comp g.isPL_snd).continuous.continuousAt.eventually S.right_mem_nhds
  have key : ∀ᶠ x in 𝓝 l, S.left x ∈ K → ((g.proj (S.left x)).1 ∈
      boundarySet (j + 1) (Subtype.val '' ((g.proj ∘ S.left) '' (S.left ⁻¹' K))) ↔
        g.proj (S.left x) ∈ (g.proj ∘ S.right) '' (S.right ⁻¹' K)) := by
    filter_upwards [hc.eventually (hl ▸ hb), hc.eventually (hl ▸ h2),
      hc.eventually (eventually_eventually_nhds.2 (hl ▸ S.left_mem_nhds))] with x h1 h2 h3 hx
    rw [mem_boundarySet_iff_of_sameGerm (S.sameGerm_left hx h3), h1 hx]
    constructor
    · rintro ⟨q, hq : X.incl (g.fst q) = S.left x⟩
      obtain ⟨y, hy⟩ := h2 q hq
      exact ⟨y, mem_preimage.2 (hy ▸ (hY q).1 (hq ▸ hx)),
        (congrArg g.proj hy).trans ((g.proj_fst q).symm.trans (congrArg g.proj hq))⟩
    · rintro ⟨y, -, hy⟩
      rcases (g.proj_eq_iff _ _).1 hy with h | ⟨q, ⟨h, -⟩ | ⟨-, h⟩⟩
      exacts [(disjoint_left.1 S.disjoint (mem_range_self x) ⟨y, h⟩).elim,
        (S.fst_notMem q ⟨y, h⟩).elim, ⟨q, h.symm⟩]
  rw [he.nhds_eq_comap, eventually_comap] at key
  rw [← hl]
  filter_upwards [key] with z hz
  constructor
  · intro h
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := boundarySet_subset _ h
    exact ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, mem_image_of_mem _ ((hz x rfl hx).1 h)⟩
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, h⟩
    exact (hz x rfl hx).2 (Subtype.val_injective.mem_set_image.1 h)

theorem isClosed_left (hK : IsClosed K) :
    IsClosed (Subtype.val '' ((g.proj ∘ S.left) '' (S.left ⁻¹' K))) :=
  (((hK.preimage S.isPL_left.continuous).isCompact.image
    (g.isPL_proj.comp S.isPL_left).continuous).image continuous_subtype_val).isClosed

end Sides

/-- The halves of a submanifold that meet along the seam are a submanifold near the seam, which
becomes a part of the interior. -/
theorem isLocallyCube_image_proj {K : Set X} (hK : IsClosed K)
    (hY : ∀ q, X.incl (g.fst q) ∈ K ↔ X.incl (g.snd q) ∈ K) {s : g.seam}
    (hs : X.incl (g.fst s) ∈ K)
    (h : IsLocallyCube (j + 1) (Subtype.val '' K) (X.incl (g.fst s)).1)
    (h' : IsLocallyCube (j + 1) (Subtype.val '' K) (X.incl (g.snd s)).1)
    (hb : ∀ᶠ x in 𝓝 (X.incl (g.fst s)), x ∈ K →
      (x.1 ∈ boundarySet (j + 1) (Subtype.val '' K) ↔ x ∈ range (X.incl ∘ g.fst)))
    (hb' : ∀ᶠ x in 𝓝 (X.incl (g.snd s)), x ∈ K →
      (x.1 ∈ boundarySet (j + 1) (Subtype.val '' K) ↔ x ∈ range (X.incl ∘ g.snd))) :
    IsLocallyCube (j + 1) (Subtype.val '' (g.proj '' K)) (g.proj (X.incl (g.fst s))).1 ∧
      (g.proj (X.incl (g.fst s))).1 ∉ boundarySet (j + 1) (Subtype.val '' (g.proj '' K)) := by
  obtain ⟨S⟩ := g.nonempty_sides s
  obtain ⟨l, hl⟩ := mem_of_mem_nhds S.left_mem_nhds
  obtain ⟨r, hr⟩ := mem_of_mem_nhds S.right_mem_nhds
  have hA := S.sameGerm_left (hl ▸ hs) (hl ▸ S.left_mem_nhds)
  rw [hl] at hA
  have hB : SameGerm (Subtype.val '' ((g.proj ∘ S.right) '' (S.right ⁻¹' K)))
      (g.proj (X.incl (g.fst s))).1 (Subtype.val '' K) (X.incl (g.snd s)).1 := by
    have h1 := (hY s).1 hs
    have h2 := S.right_mem_nhds
    rw [← hr] at h1 h2
    rw [g.proj_fst, ← hr]
    exact S.symm.sameGerm_left h1 h2
  have hu := isLocallyCube_union (S.isClosed_left hK) (S.symm.isClosed_left hK) ⟨hA.mem, hB.mem⟩
    (isLocallyCube_of_sameGerm hA h) (isLocallyCube_of_sameGerm hB h')
    (S.eventually_mem_boundarySet hY hb) (by
      rw [inter_comm, g.proj_fst]
      exact S.symm.eventually_mem_boundarySet (fun q => (hY q).symm) hb')
  have hc := g.isPL_proj.continuous.isClosedMap.eventually_nhds_fiber
    (p := fun x => x ∈ range S.left ∪ range S.right) (g.proj (X.incl (g.fst s))) fun x hx => by
      rcases (g.proj_eq_iff _ _).1 hx with rfl | ⟨q, ⟨-, h⟩ | ⟨rfl, h⟩⟩
      · exact mem_of_superset S.left_mem_nhds subset_union_left
      · exact (g.incl_fst_ne _ _ h).elim
      · rw [← g.fst_injective (X.incl_injective h)]
        exact mem_of_superset S.right_mem_nhds subset_union_right
  have hg := sameGerm_of_eventuallyEq (P := g.proj '' K)
    (Q := (g.proj ∘ S.left) '' (S.left ⁻¹' K) ∪ (g.proj ∘ S.right) '' (S.right ⁻¹' K))
    (mem_image_of_mem _ hs) <| by
      filter_upwards [hc] with z hz
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact mem_image_of_mem _ hx
      · rintro ⟨x, hx, rfl⟩
        rcases hz x rfl with ⟨x, rfl⟩ | ⟨x, rfl⟩
        exacts [.inl (mem_image_of_mem _ hx), .inr (mem_image_of_mem _ hx)]
  rw [image_union] at hg
  exact ⟨isLocallyCube_of_sameGerm hg hu.1, (mem_boundarySet_iff_of_sameGerm hg).not.2 hu.2⟩

/-- A gluing is injective near every point. -/
theorem exists_injOn_proj (x : X) : ∃ N ∈ 𝓝 x, InjOn g.proj N := by
  have hc {f : g.seam → X.boundary} (hf : IsPL f) : IsClosed (range (X.incl ∘ f)) :=
    (isCompact_range (X.isPL_incl.comp hf).continuous).isClosed
  by_cases hx : x ∈ range (X.incl ∘ g.fst)
  · refine ⟨_, (hc g.isPL_snd).isOpen_compl.mem_nhds fun ⟨q, hq⟩ => ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨p, rfl⟩ := hx
      exact g.incl_fst_ne p q hq.symm
    · rcases (g.proj_eq_iff a b).1 hab with h | ⟨p, ⟨-, h⟩ | ⟨h, -⟩⟩
      exacts [h, (hb ⟨p, h.symm⟩).elim, (ha ⟨p, h.symm⟩).elim]
  · refine ⟨_, (hc g.isPL_fst).isOpen_compl.mem_nhds hx, fun a ha b hb hab => ?_⟩
    rcases (g.proj_eq_iff a b).1 hab with h | ⟨p, ⟨h, -⟩ | ⟨-, h⟩⟩
    exacts [h, (ha ⟨p, h.symm⟩).elim, (hb ⟨p, h.symm⟩).elim]

/-- Away from the seam, the germs of subsets are not changed. -/
theorem sameGerm_image_proj {K : Set X} {x : X} (hx : x ∈ K)
    (h : ∀ y, g.proj x = g.proj y → x = y) :
    SameGerm (Subtype.val '' K) x.1 (Subtype.val '' (g.proj '' K)) (g.proj x).1 := by
  obtain ⟨N, hN, hinj⟩ := g.exists_injOn_proj x
  obtain ⟨i, hi, hi', hix, hiN⟩ := X.exists_cube_nhds hN
  obtain ⟨l, rfl⟩ := mem_of_mem_nhds hix
  refine (sameGerm_preimage hi hi' hx hix).symm.trans ((sameGerm_image (g.isPL_proj.comp hi)
    (fun y z hyz => hi' (hinj (hiN ⟨y, rfl⟩) (hiN ⟨z, rfl⟩) hyz)) (mem_preimage.2 hx)).trans
      (sameGerm_of_eventuallyEq (mem_image_of_mem _ hx) ?_))
  filter_upwards [g.isPL_proj.continuous.isClosedMap.eventually_nhds_fiber
    (p := fun x => x ∈ range i) _ fun y hy => h y hy.symm ▸ hix] with z hz
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ := hz y rfl
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨i y, hy, rfl⟩

/-- The boundary of a hypersurface near an interior point of the seam. -/
theorem eventually_mem_boundarySet_iff_range {K : Set X} {s : g.seam} (hs : s ∉ g.seam.rim)
    (hK : ∀ x ∈ K, x.1 ∈ boundarySet (j + 1) (Subtype.val '' K) ↔ x ∈ X.rim) :
    ∀ᶠ x in 𝓝 (X.incl (g.fst s)), x ∈ K →
      (x.1 ∈ boundarySet (j + 1) (Subtype.val '' K) ↔ x ∈ range (X.incl ∘ g.fst)) := by
  have ha : IsClosedEmbedding X.incl := X.isPL_incl.continuous.isClosedEmbedding X.incl_injective
  have h1 : ∀ᶠ y in 𝓝 (X.incl (g.fst s)), ∀ b, X.incl b = y → b ∈ range g.fst := by
    rw [← eventually_comap, ← ha.isEmbedding.nhds_eq_comap]
    exact (Manifold.range_mem_nhds_iff g.isPL_fst g.fst_injective).2 hs
  filter_upwards [h1] with x h1 hx
  rw [hK x hx]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨q, rfl⟩ := h1 b hb
    exact ⟨q, hb⟩
  · rintro ⟨q, hq⟩
    exact ⟨_, hq⟩

end Gluing

end PLBlob

end
