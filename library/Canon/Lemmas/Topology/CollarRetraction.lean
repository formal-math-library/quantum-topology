/-
Retracting a collar onto the boundary.
-/
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Topology.Homotopy.Basic

/-!
# Retracting a collar

For an open collar `c : [0, ∞) × B → X` of a compact space the retraction `Manifold.collarRetract c`
carries the part of depth at most one to the bottom and is the identity beyond depth three; it is
homotopic to the identity. Together with the depth it embeds the space into its product with the
interval, and so the embedded products of two collared spaces can be pushed off their bottoms
(`Manifold.exists_collarPush`).

## Main definitions

* `Manifold.collarRetract c`, `Manifold.collarDepth c`

## Main results

* `Manifold.exists_collarPush`, `Manifold.exists_homeomorph_collarPush`
-/

open Set Filter
open Topology

namespace Manifold

variable {B X : Type*} {c : EuclideanHalfSpace 1 × B → X}

/-- The height of a point of the collar after retracting the unit collar onto the bottom. -/
noncomputable def collarSlide (r : ℝ) : ℝ := max 0 (min r (3 / 2 * (r - 1)))

/-- The slide is not negative. -/
theorem collarSlide_nonneg (r : ℝ) : 0 ≤ collarSlide r := le_max_left _ _

/-- Up to height one the slide is zero. -/
theorem collarSlide_of_le_one {r : ℝ} (hr : r ≤ 1) : collarSlide r = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- From height three the slide is the identity. -/
theorem collarSlide_of_three_le {r : ℝ} (hr : 3 ≤ r) : collarSlide r = r := by
  rw [collarSlide, min_eq_left (by linarith), max_eq_right (by linarith)]

/-- The slide is injective from height one on. -/
theorem collarSlide_injOn : InjOn collarSlide (Ici 1) := by
  refine StrictMonoOn.injOn fun a ha b hb hab => ?_
  have hval : ∀ r ∈ Ici (1 : ℝ), collarSlide r = min r (3 / 2 * (r - 1)) :=
    fun r (hr : 1 ≤ r) => max_eq_right (le_min (by linarith) (by linarith))
  rw [hval a ha, hval b hb]
  exact min_lt_min hab (by linarith)

/-- Every height is a slide of a height at least one. -/
theorem exists_collarSlide_eq {s : ℝ} (hs : 0 ≤ s) : ∃ r, 1 ≤ r ∧ collarSlide r = s := by
  rcases le_or_gt 3 s with h | h
  · exact ⟨s, by linarith, collarSlide_of_three_le h⟩
  · refine ⟨1 + 2 / 3 * s, by linarith, ?_⟩
    rw [collarSlide, show 3 / 2 * (1 + 2 / 3 * s - 1) = s by ring, min_eq_right (by linarith),
      max_eq_right hs]

/-- The slide of the collar is continuous. -/
theorem continuous_collarSlide : Continuous collarSlide :=
  continuous_const.max
    (continuous_id.min (continuous_const.mul (continuous_id.sub continuous_const)))

/-- The collar with its unit part retracted onto the bottom, extended by the identity. -/
noncomputable def collarRetract (c : EuclideanHalfSpace 1 × B → X) : X → X :=
  Function.extend c (fun p => c (halfLineMk (collarSlide (halfLineCoord p.1)), p.2)) id

/-- The depth in the collar, cut off at one. -/
noncomputable def collarDepth (c : EuclideanHalfSpace 1 × B → X) : X → ℝ :=
  Function.extend c (fun p => min (halfLineCoord p.1) 1) fun _ => 1

/-- The retraction on the collar. -/
theorem collarRetract_apply (hc : Function.Injective c) (p : EuclideanHalfSpace 1 × B) :
    collarRetract c (c p) = c (halfLineMk (collarSlide (halfLineCoord p.1)), p.2) :=
  hc.extend_apply _ _ p

/-- The depth on the collar. -/
theorem collarDepth_apply (hc : Function.Injective c) (p : EuclideanHalfSpace 1 × B) :
    collarDepth c (c p) = min (halfLineCoord p.1) 1 :=
  hc.extend_apply _ _ p

/-- The retraction off the collar is the identity. -/
theorem collarRetract_of_notMem {x : X} (hx : x ∉ range c) : collarRetract c x = x :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p, hp⟩

/-- The depth off the collar is one. -/
theorem collarDepth_of_notMem {x : X} (hx : x ∉ range c) : collarDepth c x = 1 :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p, hp⟩

/-- The retraction carries the unit collar to the bottom. -/
theorem collarRetract_of_le_one (hc : Function.Injective c) {r : EuclideanHalfSpace 1} (b : B)
    (hr : halfLineCoord r ≤ 1) : collarRetract c (c (r, b)) = c (halfLineMk 0, b) := by
  rw [collarRetract_apply hc, collarSlide_of_le_one hr]

/-- The retraction and the depth separate points. -/
theorem eq_of_collarRetract_eq (hc : Function.Injective c) {x y : X}
    (h1 : collarRetract c x = collarRetract c y) (h2 : collarDepth c x = collarDepth c y) :
    x = y := by
  have key : ∀ p : EuclideanHalfSpace 1 × B, ∀ z, z ∉ range c →
      collarRetract c (c p) ≠ collarRetract c z := fun p z hz h => by
    rw [collarRetract_of_notMem hz, collarRetract_apply hc] at h
    exact hz ⟨_, h⟩
  by_cases hx : x ∈ range c <;> by_cases hy : y ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    rw [collarRetract_apply hc, collarRetract_apply hc] at h1
    rw [collarDepth_apply hc, collarDepth_apply hc] at h2
    have h := hc h1
    simp only [Prod.mk.injEq] at h
    refine congrArg c (Prod.ext (halfLine_ext ?_) h.2)
    have hs : collarSlide (halfLineCoord p.1) = collarSlide (halfLineCoord q.1) := by
      have h0 := congrArg halfLineCoord h.1
      rwa [halfLineCoord_mk_of_nonneg (collarSlide_nonneg _),
        halfLineCoord_mk_of_nonneg (collarSlide_nonneg _)] at h0
    rcases lt_or_ge (halfLineCoord p.1) 1 with hp | hp
    · rw [min_eq_left hp.le] at h2
      rcases le_total (halfLineCoord q.1) 1 with hq | hq
      · rwa [min_eq_left hq] at h2
      · rw [min_eq_right hq] at h2
        linarith
    · rw [min_eq_right hp] at h2
      refine collarSlide_injOn hp ?_ hs
      show (1 : ℝ) ≤ _
      rw [h2]
      exact min_le_left _ _
  · obtain ⟨p, rfl⟩ := hx
    exact absurd h1 (key p y hy)
  · obtain ⟨q, rfl⟩ := hy
    exact absurd h1.symm (key q x hx)
  · rwa [collarRetract_of_notMem hx, collarRetract_of_notMem hy] at h1

/-- A pair of a point and a depth comes from a point when the depth is one or the point is on the
bottom. -/
theorem exists_collarRetract_eq (hc : Function.Injective c) {y : X} {d : ℝ} (hd : d ∈ Icc 0 1)
    (h : d = 1 ∨ ∃ b, y = c (halfLineMk 0, b)) :
    ∃ x, collarRetract c x = y ∧ collarDepth c x = d := by
  rcases h with rfl | ⟨b, rfl⟩
  · by_cases hy : y ∈ range c
    · obtain ⟨⟨s, b⟩, rfl⟩ := hy
      obtain ⟨r, hr, hrs⟩ := exists_collarSlide_eq (halfLineCoord_nonneg s)
      refine ⟨c (halfLineMk r, b), ?_, ?_⟩
      · rw [collarRetract_apply hc, halfLineCoord_mk_of_nonneg (by linarith), hrs,
          halfLineMk_coord]
      · rw [collarDepth_apply hc, halfLineCoord_mk_of_nonneg (by linarith), min_eq_right hr]
    · exact ⟨y, collarRetract_of_notMem hy, collarDepth_of_notMem hy⟩
  · refine ⟨c (halfLineMk d, b), ?_, ?_⟩
    · exact collarRetract_of_le_one hc b (by rw [halfLineCoord_mk_of_nonneg hd.1]; exact hd.2)
    · rw [collarDepth_apply hc, halfLineCoord_mk_of_nonneg hd.1, min_eq_left hd.2]

/-- Every depth is in the unit interval, and below one the retraction is on the bottom. -/
theorem collarDepth_mem (hc : Function.Injective c) (x : X) :
    collarDepth c x ∈ Icc (0 : ℝ) 1 ∧
      (collarDepth c x = 1 ∨ ∃ b, collarRetract c x = c (halfLineMk 0, b)) := by
  by_cases hx : x ∈ range c
  · obtain ⟨⟨r, b⟩, rfl⟩ := hx
    rw [collarDepth_apply hc]
    refine ⟨⟨le_min (halfLineCoord_nonneg r) zero_le_one, min_le_right _ _⟩, ?_⟩
    rcases le_or_gt 1 (halfLineCoord r) with h | h
    · exact .inl (min_eq_right h)
    · exact .inr ⟨b, collarRetract_of_le_one hc b h.le⟩
  · rw [collarDepth_of_notMem hx]
    exact ⟨⟨zero_le_one, le_rfl⟩, .inl rfl⟩

variable [TopologicalSpace B] [TopologicalSpace X]

/-- A map given on an open collar and constant off a compact part of it is continuous. -/
private theorem continuous_of_collar [CompactSpace B] [T2Space X] {Y : Type*} [TopologicalSpace Y]
    (hc : IsOpenEmbedding c) {f g : X → Y} (hg : Continuous g) (hfc : Continuous (f ∘ c))
    (hout : ∀ x, x ∉ range c → f x = g x)
    (hfar : ∀ p, 3 ≤ halfLineCoord p.1 → f (c p) = g (c p)) : Continuous f := by
  have hK : IsClosed (c '' ({r | halfLineCoord r ≤ 3} ×ˢ univ)) := by
    refine ((IsCompact.prod ?_ isCompact_univ).image hc.continuous).isClosed
    have : {r : EuclideanHalfSpace 1 | halfLineCoord r ≤ 3} = halfLineMk '' Icc 0 3 := by
      ext r
      refine ⟨fun hr => ⟨_, ⟨halfLineCoord_nonneg r, hr⟩, halfLineMk_coord r⟩, ?_⟩
      rintro ⟨t, ht, rfl⟩
      show halfLineCoord _ ≤ 3
      rw [halfLineCoord_mk_of_nonneg ht.1]
      exact ht.2
    rw [this]
    exact isCompact_Icc.image continuous_halfLineMk
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    exact hc.continuousAt_iff.1 hfc.continuousAt
  · refine hg.continuousAt.congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with z hz
    by_cases hzc : z ∈ range c
    · obtain ⟨p, rfl⟩ := hzc
      exact (hfar p (le_of_not_ge fun h => hz ⟨p, ⟨h, trivial⟩, rfl⟩)).symm
    · exact (hout z hzc).symm

variable [CompactSpace B] [T2Space X]

/-- The depth is continuous. -/
theorem continuous_collarDepth (hc : IsOpenEmbedding c) : Continuous (collarDepth c) :=
  continuous_of_collar hc continuous_const
    (((continuous_halfLineCoord.comp continuous_fst).min continuous_const).congr
      fun p => (collarDepth_apply hc.injective p).symm)
    (fun _ h => collarDepth_of_notMem h)
    fun p hp => by rw [collarDepth_apply hc.injective, min_eq_right (by linarith)]

/-- The retraction is continuous and homotopic to the identity. -/
theorem exists_collarRetract_homotopy (hc : IsOpenEmbedding c) :
    ∃ Q : C(X, X), ⇑Q = collarRetract c ∧ (ContinuousMap.id X).Homotopic Q := by
  let H : unitInterval × X → X := fun q =>
    Function.extend c (fun p => c (halfLineMk ((1 - (q.1 : ℝ)) * halfLineCoord p.1 +
      q.1 * collarSlide (halfLineCoord p.1)), p.2)) id q.2
  have happly : ∀ s p, H (s, c p) = c (halfLineMk ((1 - (s : ℝ)) * halfLineCoord p.1 +
      s * collarSlide (halfLineCoord p.1)), p.2) := fun s p => hc.injective.extend_apply _ _ p
  have hout : ∀ s x, x ∉ range c → H (s, x) = x := fun s x hx =>
    Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p, hp⟩
  have hH : Continuous H := by
    let c' : EuclideanHalfSpace 1 × (unitInterval × B) → unitInterval × X :=
      fun p => (p.2.1, c (p.1, p.2.2))
    have hc' : IsOpenEmbedding c' := by
      let e : EuclideanHalfSpace 1 × (unitInterval × B) ≃ₜ
          unitInterval × (EuclideanHalfSpace 1 × B) :=
        { toFun := fun p => (p.2.1, p.1, p.2.2)
          invFun := fun p => (p.2.1, p.1, p.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact (IsOpenEmbedding.id.prodMap hc).comp e.isOpenEmbedding
    refine continuous_of_collar hc' continuous_snd ?_ (fun q hq => ?_) fun p hp => ?_
    · refine (hc.continuous.comp (((continuous_halfLineMk.comp ?_)).prodMk
        (continuous_snd.comp continuous_snd))).congr fun p => (happly _ (p.1, p.2.2)).symm
      exact ((continuous_const.sub (continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd))).mul
          (continuous_halfLineCoord.comp continuous_fst)).add
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
          (continuous_collarSlide.comp (continuous_halfLineCoord.comp continuous_fst)))
    · exact hout q.1 q.2 fun ⟨p, hp⟩ => hq ⟨(p.1, q.1, p.2), Prod.ext rfl hp⟩
    · show H (p.2.1, c (p.1, p.2.2)) = c (p.1, p.2.2)
      rw [happly, collarSlide_of_three_le hp,
        show (1 - (p.2.1 : ℝ)) * halfLineCoord p.1 + p.2.1 * halfLineCoord p.1 =
          halfLineCoord p.1 by ring, halfLineMk_coord]
  have h1 : ∀ x, H (1, x) = collarRetract c x := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [happly, collarRetract_apply hc.injective]
      simp
    · rw [hout 1 x hx, collarRetract_of_notMem hx]
  refine ⟨⟨collarRetract c, (hH.comp (Continuous.prodMk_right 1)).congr h1⟩, rfl,
    ⟨⟨⟨H, hH⟩, fun x => ?_, fun x => h1 x⟩⟩⟩
  show H (0, x) = x
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    rw [happly]
    simp
  · exact hout 0 x hx

/-- The retraction is continuous. -/
theorem continuous_collarRetract (hc : IsOpenEmbedding c) : Continuous (collarRetract c) := by
  obtain ⟨Q, hQ, -⟩ := exists_collarRetract_homotopy hc
  exact hQ ▸ Q.continuous

/-- **Pushing an embedded product off the bottom.** An open embedding `e` of the product of a
collared compact space `F` with the line into a collared compact space `X` that respects the
bottoms gives one that is a product in the unit collars and is `e` after retracting. -/
theorem exists_collarPush [CompactSpace X] {B' F : Type*} [TopologicalSpace B'] [CompactSpace B']
    [TopologicalSpace F] [CompactSpace F] [T2Space F] {cF : EuclideanHalfSpace 1 × B' → F}
    (hc : IsOpenEmbedding c) (hcF : IsOpenEmbedding cF) {e : F × ℝ → X} (he : IsOpenEmbedding e)
    (e' : B' × ℝ → B) (hbot : ∀ b t, e (cF (halfLineMk 0, b), t) = c (halfLineMk 0, e' (b, t)))
    (hbot' : ∀ x t b, e (x, t) = c (halfLineMk 0, b) → ∃ b', x = cF (halfLineMk 0, b')) :
    ∃ e₁ : F × ℝ → X, IsOpenEmbedding e₁ ∧ range e₁ = collarRetract c ⁻¹' range e ∧
      (∀ x t, collarRetract c (e₁ (x, t)) = e (collarRetract cF x, t)) ∧
      ∀ r b t, halfLineCoord r ≤ 1 → e₁ (cF (r, b), t) = c (r, e' (b, t)) := by
  let Θ : X → X × ℝ := fun x => (collarRetract c x, collarDepth c x)
  let ΘF : F → F × ℝ := fun x => (collarRetract cF x, collarDepth cF x)
  have hΘ : IsClosedEmbedding Θ :=
    ((continuous_collarRetract hc).prodMk (continuous_collarDepth hc)).isClosedEmbedding
      fun x y h => eq_of_collarRetract_eq hc.injective (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hΘF : IsClosedEmbedding ΘF :=
    ((continuous_collarRetract hcF).prodMk (continuous_collarDepth hcF)).isClosedEmbedding
      fun x y h => eq_of_collarRetract_eq hcF.injective (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hex : ∀ p : F × ℝ, ∃ y, Θ y = (e (collarRetract cF p.1, p.2), collarDepth cF p.1) := by
    intro p
    obtain ⟨hmem, hor⟩ := collarDepth_mem hcF.injective p.1
    obtain ⟨y, hy1, hy2⟩ := exists_collarRetract_eq (y := e (collarRetract cF p.1, p.2))
      hc.injective hmem (hor.imp id fun ⟨b, hb⟩ => ⟨e' (b, p.2), by rw [hb, hbot]⟩)
    exact ⟨y, Prod.ext hy1 hy2⟩
  choose e₁ he₁ using hex
  have hrange : range e₁ = collarRetract c ⁻¹' range e := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(collarRetract cF p.1, p.2), (congrArg Prod.fst (he₁ p)).symm⟩
    · rintro ⟨⟨x', t⟩, hx'⟩
      obtain ⟨hmem, hor⟩ := collarDepth_mem hc.injective y
      obtain ⟨x, hx1, hx2⟩ := exists_collarRetract_eq (y := x') hcF.injective hmem
        (hor.imp id fun ⟨b, hb⟩ => hbot' x' t b (hx'.trans hb))
      exact ⟨(x, t), hΘ.injective (by rw [he₁]; exact Prod.ext (hx1.symm ▸ hx') hx2)⟩
  have hcont : Continuous e₁ :=
    hΘ.toIsEmbedding.continuous_iff.2 (((he.continuous.comp
      (((continuous_collarRetract hcF).comp continuous_fst).prodMk continuous_snd)).prodMk
        ((continuous_collarDepth hcF).comp continuous_fst)).congr fun p => (he₁ p).symm)
  have hinj : Function.Injective e₁ := fun p q h => by
    have hp := (he₁ p).symm.trans ((congrArg Θ h).trans (he₁ q))
    simp only [Prod.mk.injEq] at hp
    have h1 := he.injective hp.1
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext (eq_of_collarRetract_eq hcF.injective h1.1 hp.2) h1.2
  have hopen : IsOpenMap e₁ := by
    have hr : IsOpen (range e₁) := hrange ▸ he.isOpen_range.preimage (continuous_collarRetract hc)
    -- the inverse is continuous on the range
    have hinv : Continuous fun y : range e₁ => ((Equiv.ofInjective e₁ hinj).symm y : F × ℝ) := by
      have hval : ∀ y : range e₁, e₁ ((Equiv.ofInjective e₁ hinj).symm y) = y.1 := fun y =>
        Equiv.apply_ofInjective_symm hinj y
      have hemb : IsEmbedding fun p : F × ℝ => (ΘF p.1, p.2) :=
        hΘF.toIsEmbedding.prodMap IsEmbedding.id
      refine hemb.continuous_iff.2 ?_
      have hmem : ∀ y : range e₁, collarRetract c y.1 ∈ range e := fun y => hrange.subset y.2
      let pre : range e₁ → F × ℝ := fun y =>
        he.isEmbedding.toHomeomorph.symm ⟨collarRetract c y.1, hmem y⟩
      have hpre : Continuous pre :=
        he.isEmbedding.toHomeomorph.symm.continuous.comp
          (Continuous.subtype_mk ((continuous_collarRetract hc).comp continuous_subtype_val) hmem)
      have hpre' : ∀ y, e (pre y) = collarRetract c y.1 := fun y =>
        congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply _)
      refine ((((continuous_fst.comp hpre).prodMk
        ((continuous_collarDepth hc).comp continuous_subtype_val))).prodMk
          (continuous_snd.comp hpre)).congr fun y => ?_
      have h := he₁ ((Equiv.ofInjective e₁ hinj).symm y)
      rw [hval] at h
      simp only [Θ, Prod.mk.injEq] at h
      have hp : pre y = (collarRetract cF ((Equiv.ofInjective e₁ hinj).symm y).1,
          ((Equiv.ofInjective e₁ hinj).symm y).2) :=
        he.injective ((hpre' y).trans h.1)
      simp only [Function.comp_apply, hp, ΘF, h.2]
    intro U hU
    have : e₁ '' U =
        Subtype.val ''
          ((fun y : range e₁ => ((Equiv.ofInjective e₁ hinj).symm y : F × ℝ)) ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨e₁ p, mem_range_self p⟩, by simpa [Equiv.ofInjective_symm_apply] using hp, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, hy, Equiv.apply_ofInjective_symm hinj y⟩
    rw [this]
    exact hr.isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage hinv)
  refine ⟨e₁, IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen, hrange,
    fun x t => congrArg Prod.fst (he₁ (x, t)), fun r b t hr => hΘ.injective ?_⟩
  rw [he₁]
  show (e (collarRetract cF (cF (r, b)), t), collarDepth cF (cF (r, b))) =
    (collarRetract c (c (r, e' (b, t))), collarDepth c (c (r, e' (b, t))))
  rw [collarRetract_of_le_one hcF.injective b hr, collarRetract_of_le_one hc.injective _ hr,
    collarDepth_apply hcF.injective, collarDepth_apply hc.injective, hbot]

/-- **Straightening a homeomorphism in collars.** A homeomorphism of collared compact spaces that
carries bottom onto bottom gives one that is a product in the unit collars and agrees with it
after retracting. -/
theorem exists_homeomorph_collarPush [CompactSpace X] {B' Y : Type*}
    [TopologicalSpace B'] [CompactSpace B'] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {cY : EuclideanHalfSpace 1 × B' → Y} (hc : IsOpenEmbedding c) (hcY : IsOpenEmbedding cY)
    (e : X ≃ₜ Y) (e' : B ≃ B') (hbot : ∀ b, e (c (halfLineMk 0, b)) = cY (halfLineMk 0, e' b)) :
    ∃ e₁ : X ≃ₜ Y, (∀ x, collarRetract cY (e₁ x) = e (collarRetract c x)) ∧
      ∀ r b, halfLineCoord r ≤ 1 → e₁ (c (r, b)) = cY (r, e' b) := by
  let Θ : Y → Y × ℝ := fun y => (collarRetract cY y, collarDepth cY y)
  have hΘi : Function.Injective Θ := fun x y h =>
    eq_of_collarRetract_eq hcY.injective (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hΘ : IsClosedEmbedding Θ :=
    ((continuous_collarRetract hcY).prodMk (continuous_collarDepth hcY)).isClosedEmbedding hΘi
  have hex : ∀ x, ∃ y, Θ y = (e (collarRetract c x), collarDepth c x) := by
    intro x
    obtain ⟨hmem, hor⟩ := collarDepth_mem hc.injective x
    obtain ⟨y, hy1, hy2⟩ := exists_collarRetract_eq (y := e (collarRetract c x)) hcY.injective hmem
      (hor.imp id fun ⟨b, hb⟩ => ⟨e' b, by rw [hb, hbot]⟩)
    exact ⟨y, Prod.ext hy1 hy2⟩
  choose e₁ he₁ using hex
  have hcont : Continuous e₁ :=
    hΘ.toIsEmbedding.continuous_iff.2 (((e.continuous.comp (continuous_collarRetract hc)).prodMk
      (continuous_collarDepth hc)).congr fun x => (he₁ x).symm)
  have hbij : Function.Bijective e₁ := by
    refine ⟨fun x x' h => ?_, fun y => ?_⟩
    · have h' := (he₁ x).symm.trans ((congrArg Θ h).trans (he₁ x'))
      simp only [Prod.mk.injEq] at h'
      exact eq_of_collarRetract_eq hc.injective (e.injective h'.1) h'.2
    · obtain ⟨hmem, hor⟩ := collarDepth_mem hcY.injective y
      obtain ⟨x, hx1, hx2⟩ := exists_collarRetract_eq (y := e.symm (collarRetract cY y))
        hc.injective hmem (hor.imp id fun ⟨b, hb⟩ => ⟨e'.symm b, e.injective (by
          rw [e.apply_symm_apply, hbot, e'.apply_symm_apply, hb])⟩)
      exact ⟨x, hΘi (by rw [he₁, hx1, hx2, e.apply_symm_apply])⟩
  refine ⟨(show Continuous (Equiv.ofBijective e₁ hbij) from hcont).homeoOfEquivCompactToT2,
    fun x => congrArg Prod.fst (he₁ x), fun r b hr => hΘi ((he₁ _).trans ?_)⟩
  show (e (collarRetract c (c (r, b))), collarDepth c (c (r, b))) =
    (collarRetract cY (cY (r, e' b)), collarDepth cY (cY (r, e' b)))
  rw [collarRetract_of_le_one hc.injective b hr, collarRetract_of_le_one hcY.injective _ hr,
    collarDepth_apply hc.injective, collarDepth_apply hcY.injective, hbot]

end Manifold
