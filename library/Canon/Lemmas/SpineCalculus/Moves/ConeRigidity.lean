/-
Changes inside a cone that fix its base.
-/
import Canon.Lemmas.SpineCalculus.Moves.ChartRigidity
import Canon.Lemmas.SpineCalculus.Moves.LinkedIsotopy

/-!
# Rigidity of a cone

A compact space with a scaling towards an apex carries every homeomorphism that fixes its base
isotopically to the identity, by Alexander's trick. The star of a vertex is such a cone, whatever
the link of the vertex and whatever is identified on the faces opposite it: a point of the cone is
kept as the path along which it is scaled to the vertex. So two ways of filling the star that agree
on these faces and have the same pattern of identifications differ by an isotopy.

## Main definitions

* `SpineCalculus.towardsVertex`: scaling of a tetrahedron towards a vertex.
* `SpineCalculus.CornerAt`, `SpineCalculus.ray`: the star of a point as a cone of paths.
* `SpineCalculus.openStar`: the points with a positive coordinate at the point.

## Main results

* `SpineCalculus.exists_isotopy_of_cone`: a change of a cone rel base, carried to the space.
* `SpineCalculus.exists_isotopy_of_starLift`: two fillings of a star.
-/

noncomputable section

open Set Topology TuraevViro
open scoped unitInterval

namespace SpineCalculus

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- A homeomorphism `k` of a cone that fixes the points off a set `V` stable under scaling and
apart from the base, read through a map `φ` that is injective and open on `V`, is the end of an
isotopy of the space that moves no point off the image of `V`. The cone is a compact space with a
scaling `scale` and a height `r`, one on the base. -/
theorem exists_isotopy_of_cone [T2Space M] [CompactSpace X] [T2Space X] {φ : X → M}
    (hφ : Continuous φ) (scale : C(I × X, X)) (r : C(X, I))
    (hzero : ∀ x y, scale (0, x) = scale (0, y))
    (hone : ∀ x, scale (1, x) = x) (hr : ∀ s x, r (scale (s, x)) = s * r x)
    (hinjScale : ∀ s, 0 < s → Function.Injective fun x => scale (s, x))
    (hsurj : ∀ s x, r x ≤ s → ∃ w, scale (s, w) = x)
    {V : Set X} (hVscale : ∀ s x, 0 < s → x ∈ V → scale (s, x) ∈ V) (hVlt : ∀ x ∈ V, r x < 1)
    (hinj : ∀ x y, x ∈ V → φ y = φ x → y = x) (hopen : IsOpen (φ '' V))
    (k : X ≃ₜ X) (hkV : ∀ x ∉ V, k x = x) :
    ∃ H : I → M ≃ₜ M, Continuous (fun p : I × M => H p.1 p.2) ∧ H 0 = Homeomorph.refl M ∧
      (∀ x, H 1 (φ x) = φ (k x)) ∧ ∀ s p, p ∉ φ '' V → H s p = p := by
  classical
  let G : (X ≃ₜ X) → I × X → X := fun h p =>
    if hp : r p.2 ≤ p.1 then scale (p.1, h (hsurj p.1 p.2 hp).choose) else p.2
  have hle : ∀ s w, r (scale (s, w)) ≤ s := fun s w => by
    rw [hr]
    exact unitInterval.mul_le_left
  have hGscale : ∀ h s w, G h (s, scale (s, w)) = scale (s, h w) := fun h s w => by
    simp only [G, dif_pos (hle s w)]
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := s)) with rfl | hs
    · exact hzero _ _
    · exact congrArg (fun z => scale (s, h z)) (hinjScale s hs (hsurj s _ (hle s w)).choose_spec)
  have hk : ∀ x, r x = 1 → k x = x := fun x hx => hkV x fun h => (hVlt x h).ne hx
  have hk' : ∀ x, r x = 1 → k.symm x = x := fun x hx => by
    rw [Homeomorph.symm_apply_eq, hk x hx]
  have hfix : ∀ (h : X ≃ₜ X), (∀ x, r x = 1 → h x = x) → ∀ s x, s ≤ r x → G h (s, x) = x := by
    intro h hh s x hsx
    by_cases hp : r x ≤ s
    · obtain ⟨w, rfl⟩ := hsurj s x hp
      rw [hGscale]
      rcases eq_or_lt_of_le (unitInterval.nonneg' (t := s)) with rfl | hs
      · exact hzero _ _
      · have hw : (r w : ℝ) = 1 := by
          have e : (s : ℝ) ≤ (r (scale (s, w)) : ℝ) := hsx
          rw [hr, Set.Icc.coe_mul] at e
          have h1 : (r w : ℝ) ≤ 1 := unitInterval.le_one _
          have hs' : (0 : ℝ) < s := hs
          nlinarith
        rw [hh w (Subtype.ext hw)]
    · simp only [G, dif_neg hp]
  have hinv : ∀ (h h' : X ≃ₜ X), (∀ w, h (h' w) = w) → (∀ x, r x = 1 → h' x = x) →
      (∀ x, r x = 1 → h x = x) → ∀ s x, G h (s, G h' (s, x)) = x := by
    intro h h' hhh hh' hh s x
    by_cases hp : r x ≤ s
    · obtain ⟨w, rfl⟩ := hsurj s x hp
      rw [hGscale, hGscale, hhh]
    · rw [hfix h' hh' s x (not_le.1 hp).le, hfix h hh s x (not_le.1 hp).le]
  have hGc : Continuous (G k) := by
    have hcov : (univ : Set (I × X)) = {p | r p.2 ≤ p.1} ∪ {p | p.1 ≤ r p.2} := by
      ext p
      simp [le_total]
    rw [← continuousOn_univ, hcov]
    refine ContinuousOn.union_of_isClosed ?_ (continuous_snd.continuousOn.congr
      fun p hp => hfix k hk p.1 p.2 hp) (isClosed_le (r.continuous.comp continuous_snd)
      continuous_fst) (isClosed_le continuous_fst (r.continuous.comp continuous_snd))
    let π : I × X → {p : I × X | r p.2 ≤ p.1} := fun p => ⟨(p.1, scale p), hle p.1 p.2⟩
    have hπ : Continuous π := (continuous_fst.prodMk scale.continuous).subtype_mk _
    have hπs : Function.Surjective π := fun ⟨⟨s, x⟩, hp⟩ =>
      let ⟨w, hw⟩ := hsurj s x hp
      ⟨(s, w), Subtype.ext (Prod.ext rfl hw)⟩
    rw [continuousOn_iff_continuous_domRestrict,
      (hπ.isClosedMap.isQuotientMap hπ hπs).continuous_iff]
    exact (scale.continuous.comp (continuous_fst.prodMk (k.continuous.comp continuous_snd))).congr
      fun p => (hGscale k p.1 p.2).symm
  obtain ⟨H, hH, hH0, hH1, hHfix⟩ := exists_isotopy_of_family hφ hinj hopen
    hGc (fun x => hfix k hk 0 x unitInterval.nonneg')
    (fun s => Function.bijective_iff_has_inverse.2 ⟨fun x => G k.symm (s, x),
      hinv k.symm k k.symm_apply_apply hk hk' s, hinv k k.symm k.apply_symm_apply hk' hk s⟩)
    fun s x hx => by
      by_cases hp : r x ≤ s
      · obtain ⟨w, rfl⟩ := hsurj s x hp
        rw [hGscale]
        rcases eq_or_lt_of_le (unitInterval.nonneg' (t := s)) with rfl | hs
        · exact hzero _ _
        · rw [hkV w fun h => hx (hVscale s w hs h)]
      · exact hfix k hk s x (not_le.1 hp).le
  refine ⟨H, hH, hH0, fun x => (hH1 1 x).trans (congrArg φ ?_), hHfix⟩
  have := hGscale k 1 x
  rwa [hone, hone] at this

/-- A point of a tetrahedron scaled towards a vertex by a factor. -/
def towardsVertex (a : Fin 4) (s : I) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => (s : ℝ) * x.1 c + (1 - s) * (Pi.single a 1 : Fin 4 → ℝ) c,
    (convex_stdSimplex ℝ (Fin 4)) x.2 (single_mem_stdSimplex ℝ a) s.2.1
      (sub_nonneg.2 s.2.2) (add_sub_cancel _ _)⟩

/-- The coordinate at the vertex after scaling towards it. -/
theorem towardsVertex_apply_self (a : Fin 4) (s : I) (x : stdSimplex ℝ (Fin 4)) :
    (towardsVertex a s x).1 a = s * x.1 a + (1 - s) := by
  simp [towardsVertex]

/-- The other coordinates after scaling towards a vertex. -/
theorem towardsVertex_apply_of_ne {a c : Fin 4} (h : c ≠ a) (s : I) (x : stdSimplex ℝ (Fin 4)) :
    (towardsVertex a s x).1 c = s * x.1 c := by
  simp [towardsVertex, h]

/-- Scaling by one changes nothing. -/
@[simp] theorem towardsVertex_one (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    towardsVertex a 1 x = x :=
  Subtype.ext (funext fun c => by simp [towardsVertex])

/-- Scaling by zero gives the vertex. -/
@[simp] theorem towardsVertex_zero (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    towardsVertex a 0 x = ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ :=
  Subtype.ext (funext fun c => by simp [towardsVertex])

/-- Scaling twice is scaling by the product. -/
theorem towardsVertex_towardsVertex (a : Fin 4) (s c : I) (x : stdSimplex ℝ (Fin 4)) :
    towardsVertex a s (towardsVertex a c x) = towardsVertex a (s * c) x :=
  Subtype.ext (funext fun b => by simp only [towardsVertex, Set.Icc.coe_mul]; ring)

/-- Scaling commutes with renaming. -/
theorem renamePoint_towardsVertex (π : Equiv.Perm (Fin 4)) (a : Fin 4) (s : I)
    (x : stdSimplex ℝ (Fin 4)) :
    renamePoint π (towardsVertex a s x) = towardsVertex (π a) s (renamePoint π x) :=
  Subtype.ext (funext fun b => by
    simp [renamePoint, towardsVertex, Pi.single_apply, Equiv.symm_apply_eq])

/-- A positive scaling is injective. -/
theorem towardsVertex_injective (a : Fin 4) {s : I} (hs : 0 < s) :
    Function.Injective (towardsVertex a s) := fun x y h => Subtype.ext (funext fun c => by
  have e := congrFun (congrArg Subtype.val h) c
  simpa [towardsVertex, (show (0 : ℝ) < s from hs).ne'] using e)

/-- Scaling towards a vertex is continuous. -/
theorem continuous_towardsVertex (a : Fin 4) :
    Continuous fun p : I × stdSimplex ℝ (Fin 4) => towardsVertex a p.1 p.2 :=
  Continuous.subtype_mk (continuous_pi fun c =>
    ((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_apply c).comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const)) _

/-- A point close enough to the vertex is a scaled point. -/
theorem exists_towardsVertex_eq (a : Fin 4) {s : I} (hs : 0 < s) (x : stdSimplex ℝ (Fin 4))
    (h : 1 - x.1 a ≤ s) : ∃ y, towardsVertex a s y = x := by
  have hs' : (0 : ℝ) < s := hs
  let d : Fin 4 → ℝ := fun c => (Pi.single a 1 : Fin 4 → ℝ) c
  refine ⟨⟨fun c => x.1 c / s - (1 - s) / s * d c, fun c => ?_, ?_⟩,
    Subtype.ext (funext fun c => ?_)⟩
  · dsimp only
    rw [div_mul_eq_mul_div, ← sub_div]
    refine div_nonneg ?_ hs'.le
    rcases eq_or_ne c a with rfl | hc
    · simp [d]
      linarith
    · simpa [d, hc] using x.2.1 c
  · rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, x.2.2]
    simp only [d, Fintype.sum_pi_single']
    field_simp
    ring
  · simp only [towardsVertex, d]
    field_simp
    ring

variable {T : GluedTetrahedra M} (hT : T.IsQuasiRegular) {p : M}

/-- The corners at a point. -/
abbrev CornerAt (p : M) : Type :=
  {c : T.Tet × Fin 4 // cornerPoint hT c.1 c.2 = p}

/-- The points with a positive coordinate at a vertex. -/
def openStar (p : M) : Set M :=
  {q | ∃ t a x, cornerPoint hT t a = p ∧ 0 < x.1 a ∧ tetMap hT t x = q}

/-- A property of points with coordinates that corresponding points of glued sides share is shared
by all points with the same image. -/
theorem iff_of_tetMap_eq {S : T.Tet → stdSimplex ℝ (Fin 4) → Prop}
    (hS : ∀ (f : T.Face) (x : stdSimplex ℝ (Fin 4)), x.1 (T.side (f, false)).2 = 0 →
      (S (T.side (f, false)).1 x ↔ S (T.side (f, true)).1 (renamePoint (T.perm f) x)))
    {t u : T.Tet} {x y : stdSimplex ℝ (Fin 4)} (h : tetMap hT t x = tetMap hT u y) :
    S t x ↔ S u y := by
  refine QuotInvariant.iff_of_mk_eq (r := GlueStep T.side T.perm T.ideal)
    (S := fun q => S q.1 ⟨q.2.1, q.2.2.1⟩) ?_
    (a := ⟨t, simplexPoint hT t x⟩) (b := ⟨u, simplexPoint hT u y⟩) (T.homeo.injective h)
  rintro ⟨t, x⟩ ⟨u, y⟩ ⟨f, h1, h0, h2, hy⟩
  dsimp only at h1 h0 h2 hy
  subst h1 h2
  rw [show (⟨y.1, y.2.1⟩ : stdSimplex ℝ (Fin 4)) = renamePoint (T.perm f) ⟨x.1, x.2.1⟩ from
    Subtype.ext hy]
  exact hS f _ h0

/-- Glued points with a positive coordinate at a vertex stay glued when scaled towards it, and
have the same coordinate there. -/
theorem exists_tetMap_towardsVertex_eq {t u : T.Tet} {a : Fin 4} {x y : stdSimplex ℝ (Fin 4)}
    (ha : cornerPoint hT t a = p) (hx : 0 < x.1 a) (h : tetMap hT t x = tetMap hT u y) (s : I) :
    ∃ b, cornerPoint hT u b = p ∧ y.1 b = x.1 a ∧
      tetMap hT u (towardsVertex b s y) = tetMap hT t (towardsVertex a s x) := by
  let S : T.Tet → stdSimplex ℝ (Fin 4) → Prop := fun w z => ∃ b, cornerPoint hT w b = p ∧
    z.1 b = x.1 a ∧ tetMap hT w (towardsVertex b s z) = tetMap hT t (towardsVertex a s x)
  refine (iff_of_tetMap_eq hT (S := S) ?_ h).1 ⟨a, ha, rfl, rfl⟩
  intro f z hz
  have hne : ∀ b, z.1 b = x.1 a → b ≠ (T.side (f, false)).2 := fun b hb e => by
    rw [e, hz] at hb
    exact hx.ne hb
  have key : ∀ b, z.1 b = x.1 a → tetMap hT (T.side (f, true)).1
      (towardsVertex (T.perm f b) s (renamePoint (T.perm f) z)) =
        tetMap hT (T.side (f, false)).1 (towardsVertex b s z) := fun b hb => by
    rw [← renamePoint_towardsVertex]
    exact tetMap_perm hT f ((towardsVertex_apply_of_ne (hne b hb).symm s z).trans
      (mul_eq_zero_of_right _ hz)) rfl
  constructor
  · rintro ⟨b, hb, hzb, he⟩
    exact ⟨T.perm f b, (cornerPoint_perm hT f (hne b hzb)).trans hb, by simp [renamePoint, hzb],
      (key b hzb).trans he⟩
  · rintro ⟨b, hb, hzb, he⟩
    obtain ⟨b, rfl⟩ := (T.perm f).surjective b
    have hzb' : z.1 b = x.1 a := by simpa [renamePoint] using hzb
    exact ⟨b, (cornerPoint_perm hT f (hne b hzb')).symm.trans hb, hzb',
      (key b hzb').symm.trans he⟩

/-- Scaled points that are glued come from glued points. -/
theorem tetMap_eq_of_towardsVertex_eq {t u : T.Tet} {a b : Fin 4} {x y : stdSimplex ℝ (Fin 4)}
    (ha : cornerPoint hT t a = p) (hb : cornerPoint hT u b = p) {s : I} (hs : 0 < s)
    (h : tetMap hT t (towardsVertex a s x) = tetMap hT u (towardsVertex b s y)) :
    tetMap hT t x = tetMap hT u y := by
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := s)) with rfl | hs1
  · simpa using h
  let S : T.Tet → stdSimplex ℝ (Fin 4) → Prop := fun w z => ∃ b x', cornerPoint hT w b = p ∧
    towardsVertex b s x' = z ∧ tetMap hT w x' = tetMap hT t x
  suffices hS : ∀ (f : T.Face) (z : stdSimplex ℝ (Fin 4)), z.1 (T.side (f, false)).2 = 0 →
      (S (T.side (f, false)).1 z ↔ S (T.side (f, true)).1 (renamePoint (T.perm f) z)) by
    obtain ⟨b', y', hb', he, hy⟩ := (iff_of_tetMap_eq hT hS h).1 ⟨a, x, ha, rfl, rfl⟩
    obtain rfl := cornerPoint_injective hT u (hb'.trans hb.symm)
    rw [← hy, towardsVertex_injective b' hs he]
  have hne : ∀ b x', (towardsVertex b s x').1 b ≠ 0 := fun b x' => by
    rw [towardsVertex_apply_self]
    exact (add_pos_of_nonneg_of_pos (mul_nonneg s.2.1 (x'.2.1 b))
      (sub_pos.2 (show (s : ℝ) < 1 from hs1))).ne'
  intro f z hz
  constructor
  · rintro ⟨b, x', hb, rfl, he⟩
    have hbf : b ≠ (T.side (f, false)).2 := fun e => hne b x' (e.symm ▸ hz)
    refine ⟨T.perm f b, renamePoint (T.perm f) x', (cornerPoint_perm hT f hbf).trans hb,
      (renamePoint_towardsVertex ..).symm, (tetMap_perm hT f ?_ rfl).trans he⟩
    rw [towardsVertex_apply_of_ne hbf.symm] at hz
    exact (mul_eq_zero.1 hz).resolve_left (show (0 : ℝ) < s from hs).ne'
  · rintro ⟨b, x', hb, he, hq⟩
    obtain ⟨b, rfl⟩ := (T.perm f).surjective b
    obtain ⟨x', rfl⟩ : ∃ w, renamePoint (T.perm f) w = x' :=
      ⟨renamePoint (T.perm f)⁻¹ x', by
        rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]⟩
    rw [← renamePoint_towardsVertex] at he
    have hz' : towardsVertex b s x' = z := Subtype.ext (funext fun c => by
      simpa [renamePoint] using congrFun (congrArg Subtype.val he) (T.perm f c))
    have hbf : b ≠ (T.side (f, false)).2 := fun e => hne b x' (by rw [hz', e, hz])
    refine ⟨b, x', (cornerPoint_perm hT f hbf).symm.trans hb, hz',
      (tetMap_perm hT f ?_ rfl).symm.trans hq⟩
    rw [← hz', towardsVertex_apply_of_ne hbf.symm] at hz
    exact (mul_eq_zero.1 hz).resolve_left (show (0 : ℝ) < s from hs).ne'

/-- A point in the star of `p`, with coordinates, as its path towards `p`. -/
def ray (p : M) (q : Σ _ : CornerAt hT p, stdSimplex ℝ (Fin 4)) : C(I, M) :=
  ⟨fun s => tetMap hT q.1.1.1 (towardsVertex q.1.1.2 s q.2),
    (continuous_tetMap hT _).comp
      ((continuous_towardsVertex _).comp (continuous_id.prodMk continuous_const))⟩

/-- The path at time one ends at the point. -/
@[simp] theorem ray_one (p : M) (q : Σ _ : CornerAt hT p, stdSimplex ℝ (Fin 4)) :
    ray hT p q 1 = tetMap hT q.1.1.1 q.2 := by
  simp [ray]

/-- The paths depend continuously on the point. -/
theorem continuous_ray (p : M) : Continuous (ray hT p) :=
  continuous_sigma fun c => ContinuousMap.continuous_of_continuous_uncurry _ <|
    show Continuous ((fun x => tetMap hT c.1.1 x) ∘
        (fun q : I × stdSimplex ℝ (Fin 4) => towardsVertex c.1.2 q.1 q.2) ∘ Prod.swap) from
      (continuous_tetMap hT _).comp ((continuous_towardsVertex _).comp continuous_swap)

/-- Equal paths have equal coordinates at the vertex. -/
theorem coord_eq_of_ray_eq {q q' : Σ _ : CornerAt hT p, stdSimplex ℝ (Fin 4)}
    (h : ray hT p q = ray hT p q') : q.2.1 q.1.1.2 = q'.2.1 q'.1.1.2 := by
  let half : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have hpos : 0 < (towardsVertex q.1.1.2 half q.2).1 q.1.1.2 := by
    have := q.2.2.1 q.1.1.2
    rw [towardsVertex_apply_self, show (half : ℝ) = 1 / 2 from rfl]
    linarith
  obtain ⟨b, hb, he, -⟩ := exists_tetMap_towardsVertex_eq hT q.1.2 hpos
    (DFunLike.congr_fun h half) 1
  obtain rfl := cornerPoint_injective hT _ (hb.trans q'.1.2.symm)
  rw [towardsVertex_apply_self, towardsVertex_apply_self] at he
  exact mul_left_cancel₀ (show (half : ℝ) ≠ 0 by simp [half]) (add_right_cancel he.symm)

/-- The open star is open. -/
theorem isOpen_openStar [T2Space M] (p : M) : IsOpen (openStar hT p) := by
  have h : (openStar hT p)ᶜ =
      ⋃ t, tetMap hT t '' {x | ∀ a, cornerPoint hT t a = p → x.1 a = 0} := by
    ext q
    simp only [mem_compl_iff, mem_iUnion, mem_image]
    constructor
    · intro hq
      obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT q
      refine ⟨t, x, fun a ha => ?_, rfl⟩
      by_contra h0
      exact hq ⟨t, a, x, ha, (x.2.1 a).lt_of_ne (Ne.symm h0), rfl⟩
    · rintro ⟨t, x, hx, rfl⟩ ⟨u, a, y, ha, hy, he⟩
      obtain ⟨b, hb, hxb, -⟩ := exists_tetMap_towardsVertex_eq hT ha hy he 1
      exact hy.ne' (hxb ▸ hx b hb)
  rw [← isClosed_compl_iff, h]
  refine isClosed_iUnion_of_finite fun t => (IsCompact.image (IsClosed.isCompact ?_)
    (continuous_tetMap hT t)).isClosed
  rw [show {x : stdSimplex ℝ (Fin 4) | ∀ a, cornerPoint hT t a = p → x.1 a = 0} =
    ⋂ a, ⋂ (_ : cornerPoint hT t a = p), {x | x.1 a = 0} by ext x; simp]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const

/-- **Two fillings of a star.** If `g` fills the cone over the star of `p` with the pattern of
identifications of the given coordinates and agrees with them on the faces opposite `p`, then an
isotopy of the space, moving no point off the open star, ends in a map that carries each point
with given coordinates to the point that `g` gives them. -/
theorem exists_isotopy_of_starLift [T2Space M] (p : M)
    {g : (Σ _ : CornerAt hT p, stdSimplex ℝ (Fin 4)) → C(I, M)} (hg : Continuous g)
    (hrange : range g = range (ray hT p))
    (hiff : ∀ y z, g y = g z ↔ ray hT p y = ray hT p z)
    (hbase : ∀ y, y.2.1 y.1.1.2 = 0 → g y = ray hT p y) :
    ∃ H : I → M ≃ₜ M, Continuous (fun q : I × M => H q.1 q.2) ∧ H 0 = Homeomorph.refl M ∧
      (∀ y, H 1 (tetMap hT y.1.1.1 y.2) = g y 1) ∧
      ∀ s q, q ∉ openStar hT p → H s q = q := by
  let Z := Σ _ : CornerAt hT p, stdSimplex ℝ (Fin 4)
  let ρ : Z → ↥(range (ray hT p)) := fun y => ⟨ray hT p y, mem_range_self y⟩
  have hρ : Continuous ρ := (continuous_ray hT p).subtype_mk _
  have hρs : Function.Surjective ρ := fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩
  have : CompactSpace ↥(range (ray hT p)) :=
    isCompact_iff_compactSpace.1 (isCompact_range (continuous_ray hT p))
  let γ : Z → ↥(range (ray hT p)) := fun y => ⟨g y, hrange.subset (mem_range_self y)⟩
  obtain ⟨k, hk⟩ := exists_homeomorph_comp_eq hρ (hg.subtype_mk _) hρs
    (g' := γ) (fun ⟨F, hF⟩ => let ⟨y, hy⟩ := hrange.symm.subset hF; ⟨y, Subtype.ext hy⟩)
    fun y z => by simp only [ρ, γ, Subtype.mk.injEq, hiff y z]
  have hscaleRay : ∀ (c : I) (y : Z), (ray hT p y).comp ⟨fun t => c * t, by fun_prop⟩ =
      ray hT p ⟨y.1, towardsVertex y.1.1.2 c y.2⟩ := fun c y => ContinuousMap.ext fun t => by
    simp [ray, towardsVertex_towardsVertex, mul_comm c t]
  have hcomp : Continuous fun q : I × ↥(range (ray hT p)) =>
      q.2.1.comp (⟨fun t => q.1 * t, by fun_prop⟩ : C(I, I)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ <|
      show Continuous fun q : (I × ↥(range (ray hT p))) × I => q.1.2.1 (q.1.1 * q.2) from
        continuous_eval.comp ((continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst)).prodMk
            ((continuous_fst.comp continuous_fst).mul continuous_snd))
  have hmem : ∀ q : I × ↥(range (ray hT p)),
      q.2.1.comp (⟨fun t => q.1 * t, by fun_prop⟩ : C(I, I)) ∈ range (ray hT p) := fun q => by
    obtain ⟨y, hy⟩ := q.2.2
    exact ⟨⟨y.1, towardsVertex y.1.1.2 q.1 y.2⟩, by rw [← hscaleRay, hy]⟩
  let scale : C(I × ↥(range (ray hT p)), ↥(range (ray hT p))) :=
    ⟨fun q => ⟨_, hmem q⟩, hcomp.subtype_mk hmem⟩
  have hscaleρ : ∀ c y, scale (c, ρ y) = ρ ⟨y.1, towardsVertex y.1.1.2 c y.2⟩ := fun c y =>
    Subtype.ext (hscaleRay c y)
  let height : Z → I := fun y => unitInterval.symm ⟨y.2.1 y.1.1.2, y.2.2.1 _,
    (Finset.single_le_sum (fun i _ => y.2.2.1 i) (Finset.mem_univ _)).trans y.2.2.2.le⟩
  let r₀ : ↥(range (ray hT p)) → I := fun F => height (hρs F).choose
  have hrρ : ∀ y, r₀ (ρ y) = height y := fun y => congrArg unitInterval.symm (Subtype.ext
    (coord_eq_of_ray_eq hT (congrArg Subtype.val (hρs (ρ y)).choose_spec)))
  let r : C(↥(range (ray hT p)), I) := ⟨r₀, by
    rw [(hρ.isClosedMap.isQuotientMap hρ hρs).continuous_iff]
    refine Continuous.congr ?_ fun y => (hrρ y).symm
    exact continuous_sigma fun c => unitInterval.continuous_symm.comp
      (((continuous_apply c.1.2).comp continuous_subtype_val).subtype_mk _)⟩
  have hpos : ∀ y, r (ρ y) < 1 → 0 < y.2.1 y.1.1.2 := fun y hy => by
    have e : (height y : ℝ) < 1 := hrρ y ▸ hy
    rw [unitInterval.coe_symm_eq] at e
    simpa using e
  have himg : (fun F : ↥(range (ray hT p)) => F.1 1) '' {F | r F < 1} = openStar hT p := by
    ext q
    constructor
    · rintro ⟨F, hF, rfl⟩
      obtain ⟨y, rfl⟩ := hρs F
      exact ⟨_, _, _, y.1.2, hpos y hF, (ray_one hT p y).symm⟩
    · rintro ⟨t, a, x, ha, hx, rfl⟩
      refine ⟨ρ ⟨⟨(t, a), ha⟩, x⟩, ?_, ray_one hT p _⟩
      show (r₀ _ : ℝ) < 1
      rw [hrρ, unitInterval.coe_symm_eq]
      simpa using hx
  have h₀ : ∀ F G, scale (0, F) = scale (0, G) := by
    intro F G
    obtain ⟨y, rfl⟩ := hρs F
    obtain ⟨z, rfl⟩ := hρs G
    refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    show ray hT p y (0 * t) = ray hT p z (0 * t)
    rw [zero_mul]
    simp only [ray, ContinuousMap.coe_mk, towardsVertex_zero]
    exact y.1.2.trans z.1.2.symm
  have h₁ : ∀ F, scale (1, F) = F := by
    intro F
    exact Subtype.ext (ContinuousMap.ext fun t => congrArg F.1 (one_mul t))
  have h₂ : ∀ c F, r (scale (c, F)) = c * r F := by
    intro c F
    obtain ⟨y, rfl⟩ := hρs F
    show r₀ _ = c * r₀ (ρ y)
    rw [hscaleρ, hrρ, hrρ]
    refine Subtype.ext ?_
    simp only [height, unitInterval.coe_symm_eq, Set.Icc.coe_mul, towardsVertex_apply_self]
    ring
  have h₃ : ∀ c, 0 < c → Function.Injective fun F => scale (c, F) := by
    intro c hc F G h
    obtain ⟨y, rfl⟩ := hρs F
    obtain ⟨z, rfl⟩ := hρs G
    refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    have e : ray hT p y (c * t) = ray hT p z (c * t) :=
      DFunLike.congr_fun (congrArg Subtype.val h) t
    simp only [ray, ContinuousMap.coe_mk, ← towardsVertex_towardsVertex] at e
    exact tetMap_eq_of_towardsVertex_eq hT y.1.2 z.1.2 hc e
  have h₄ : ∀ c F, r F ≤ c → ∃ G, scale (c, G) = F := by
    intro c F h
    obtain ⟨y, rfl⟩ := hρs F
    have h' : 1 - y.2.1 y.1.1.2 ≤ c := by
      have e : (height y : ℝ) ≤ c := hrρ y ▸ h
      rwa [unitInterval.coe_symm_eq] at e
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := c)) with rfl | hc
    · refine ⟨ρ y, (hscaleρ 0 y).trans (congrArg ρ ?_)⟩
      refine Sigma.ext rfl (heq_of_eq ?_)
      show towardsVertex y.1.1.2 0 y.2 = y.2
      rw [towardsVertex_zero]
      refine Subtype.ext (funext fun b => ?_)
      have h1 : y.2.1 y.1.1.2 = 1 := le_antisymm
        ((Finset.single_le_sum (fun i _ => y.2.2.1 i) (Finset.mem_univ _)).trans y.2.2.2.le)
        (by simpa using h')
      rcases eq_or_ne b y.1.1.2 with rfl | hb
      · simp [h1]
      · have h3 := y.2.2.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y.1.1.2), h1, add_eq_left,
          Finset.sum_eq_zero_iff_of_nonneg fun i _ => y.2.2.1 i] at h3
        simpa [hb] using (h3 b (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩)).symm
    · obtain ⟨w, hw⟩ := exists_towardsVertex_eq y.1.1.2 hc y.2 h'
      refine ⟨ρ ⟨y.1, w⟩, (hscaleρ c ⟨y.1, w⟩).trans (congrArg ρ (Sigma.ext rfl (heq_of_eq hw)))⟩
  have h₅ : ∀ F G : ↥(range (ray hT p)), r F < 1 → G.1 1 = F.1 1 → G = F := by
    intro F G hF h
    obtain ⟨y, rfl⟩ := hρs F
    obtain ⟨z, rfl⟩ := hρs G
    refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    simp only [ρ, ray_one] at h
    obtain ⟨b, hb, -, he⟩ := exists_tetMap_towardsVertex_eq hT y.1.2 (hpos y hF) h.symm t
    obtain rfl := cornerPoint_injective hT _ (hb.trans z.1.2.symm)
    exact he
  have h₆ : ∀ F, r F = 1 → k F = F := by
    intro F hF
    obtain ⟨y, rfl⟩ := hρs F
    refine (hk y).trans (Subtype.ext (hbase y ?_))
    have e : (height y : ℝ) = 1 := by rw [← hrρ]; exact congrArg Subtype.val hF
    rw [unitInterval.coe_symm_eq] at e
    simpa using e
  obtain ⟨H, hH, hH0, hH1, hHfix⟩ := exists_isotopy_of_cone
    (φ := fun F : ↥(range (ray hT p)) => F.1 1)
    ((continuous_eval_const 1).comp continuous_subtype_val) scale r h₀ h₁ h₂ h₃ h₄
    (V := {F | r F < 1}) (fun c F _ hF => (h₂ c F).trans_lt (unitInterval.mul_le_right.trans_lt hF))
    (fun _ hF => hF) h₅ (himg ▸ isOpen_openStar hT p) k
    fun F hF => h₆ F (le_antisymm unitInterval.le_one' (not_lt.1 hF))
  refine ⟨H, hH, hH0, fun y => ?_, fun s q hq => hHfix s q (himg.symm ▸ hq)⟩
  have := hH1 (ρ y)
  rwa [hk, ray_one] at this

end SpineCalculus

end
