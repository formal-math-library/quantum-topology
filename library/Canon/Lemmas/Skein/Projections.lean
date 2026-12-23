/-
Skein pictures under maps which are embeddings on a piece of the manifold.
-/
import Canon.Skein.Kauffman
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.BallCompress

/-!
# Projections of a 3-manifold and the pictures of the skein relations

The pictures defining the relations of skein modules (a Kauffman quadruple, a twist of the
framing, a union with a trivial framed knot) live in a coordinate ball.  A smooth map `g` which
is injective and orientation preserving on a set containing the links of such a picture and the
ball carries the picture to a picture of the same kind.  The coordinate ball is first compressed,
so that its whole image, and not only the image of the standard ball, lies in a compact set.

## Main definitions and results

* `Skein.IsOrientedBall.exists_compress`: an oriented coordinate ball can be compressed into a
  compact set which, together with any closed set without interior, is not the whole manifold.
* `Skein.IsFramingTwist.exists_isCompact`: a twist of the framing is carried along by every map
  that is an orientation-preserving embedding of a certain compact proper subset.
* `Skein.HasProjections`: the manifold `M` has projections to `M'` inverse to `j : M' → M`.
* `Skein.HasProjections.exists_isotopic_map`: then every framed link of `M` is isotopic to the
  image under `j` of a framed link of `M'`.
* `Skein.HasProjections.exists_isTrivialUnion`, `exists_isFramingTwist`,
  `exists_isKauffmanQuadruple`: the pictures of `M` are, up to isotopy of their links, images
  under `j` of pictures of `M'`.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

section Sets

variable {α β γ : Type*} {g : β → γ} {V : Set β} {φ ψ : α → β} {B : Set α}

/-- The image of a piece of `B` under `g ∘ ψ`, for a map `ψ` which agrees with `φ` on `B`. -/
theorem image_comp_eq_of_eqOn (g : β → γ) (hψ : EqOn ψ φ B) {P : Set α} (hP : P ⊆ B) :
    (fun x => g (ψ x)) '' P = g '' (φ '' P) := by
  rw [image_image]
  exact image_congr fun x hx => by rw [hψ (hP hx)]

/-- A picture `L ∩ φ '' B = φ '' (P ∩ B)` is carried by a map `g` which is injective on a set
containing `L` and `φ '' B` to the same picture for `g '' L` and `g ∘ ψ`, where `ψ` agrees with
`φ` on `B`. -/
theorem image_inter_image_comp_of_injOn (hV : InjOn g V) (hψ : EqOn ψ φ B) {P : Set α}
    {L : Set β} (hL : L ⊆ V) (hB : φ '' B ⊆ V) (h : L ∩ φ '' B = φ '' (P ∩ B)) :
    g '' L ∩ (fun x => g (ψ x)) '' B = (fun x => g (ψ x)) '' (P ∩ B) := by
  rw [image_comp_eq_of_eqOn g hψ subset_rfl, image_comp_eq_of_eqOn g hψ inter_subset_right,
    ← hV.image_inter hL hB, h]

/-- Sets which agree outside `φ '' B` have images under `g` which agree outside
`(g ∘ ψ) '' B`, when `g` is injective on a set containing them and `φ '' B`, and `ψ` agrees with
`φ` on `B`. -/
theorem image_diff_image_comp_of_injOn (hV : InjOn g V) (hψ : EqOn ψ φ B) {L L' : Set β}
    (hL : L ⊆ V) (hL' : L' ⊆ V) (hB : φ '' B ⊆ V) (h : L \ φ '' B = L' \ φ '' B) :
    g '' L \ (fun x => g (ψ x)) '' B = g '' L' \ (fun x => g (ψ x)) '' B := by
  have key : ∀ S : Set β, S ⊆ V → g '' S \ g '' (φ '' B) = g '' (S \ φ '' B) := by
    intro S hS
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, fun hxB => hy ⟨x, hxB, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hxS, hxB⟩, rfl⟩
      refine ⟨⟨x, hxS, rfl⟩, ?_⟩
      rintro ⟨z, hzB, hz⟩
      exact hxB (hV (hB hzB) (hS hxS) hz ▸ hzB)
  rw [image_comp_eq_of_eqOn g hψ subset_rfl, key L hL, key L' hL', h]

end Sets

/-- A piece of a band seen through a coordinate ball `φ` stays such a piece when the bands are
composed with a map `g` and the ball is replaced by `g ∘ ψ`, for a map `ψ` which agrees with `φ`
on the standard ball, provided the rectangle `[-3, 3] × [-1, 1]` of the strip lies in the standard
ball. -/
theorem IsCrossStrip.comp_of_eqOn {M N : Type*} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    {φ ψ : EuclideanSpace ℝ (Fin 3) → M} {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : IsCrossStrip b φ σ) (hψ : EqOn ψ φ standardBall)
    (hmem : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, σ (t, s) ∈ standardBall) (g : M → N) :
    IsCrossStrip (fun i p => g (b i p)) (fun q => g (ψ q)) σ := by
  obtain ⟨i, t₀, c, e, hc, he, hst⟩ := hσ
  refine ⟨i, t₀, c, e, hc, he, fun t ht s hs => ?_⟩
  show g (b i (t₀ + c * t, e * s)) = g (ψ (σ (t, s)))
  rw [hst t ht s hs, hψ (hmem t ht s hs)]

/-- The rectangle `[-3, 3] × [-1, 1]` of the upper band of the crossing with the other strand on
top lies in the standard ball. -/
theorem oppositeOverStrip_mem_standardBall {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) : oppositeOverStrip (t, s) ∈ standardBall := by
  rw [mem_standardBall_iff]
  simp only [oppositeOverStrip, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨abs_le.2 ⟨by linarith [hs.1], (div_le_iff₀ zero_lt_four).2 (hs.2.trans (by norm_num))⟩,
      abs_le.2 ⟨ht.1, ht.2⟩,
    abs_le.2 ⟨le_trans (by norm_num) (hill_nonneg t), (hill_le_one t).trans (by norm_num)⟩⟩

/-- The rectangle `[-3, 3] × [-1, 1]` of the lower band of the crossing with the other strand on
top lies in the standard ball. -/
theorem oppositeUnderStrip_mem_standardBall {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) : oppositeUnderStrip (t, s) ∈ standardBall := by
  rw [mem_standardBall_iff]
  simp only [oppositeUnderStrip, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨abs_le.2 ⟨ht.1, ht.2⟩, abs_le.2
      ⟨(le_div_iff₀ zero_lt_four).2 (le_trans (by norm_num) hs.1), (div_le_iff₀ zero_lt_four).2
      (hs.2.trans (by norm_num))⟩,
    abs_le.2 ⟨by linarith [hill_le_one t], neg_le.2 (le_trans (by norm_num) (hill_nonneg t))⟩⟩

/-- The rectangle `[-3, 3] × [-1, 1]` of the flat strip lies in the standard ball. -/
theorem flatStrip_mem_standardBall {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) : flatStrip (t, s) ∈ standardBall := by
  rw [mem_standardBall_iff]
  simp only [flatStrip, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨abs_le.2 ⟨ht.1, ht.2⟩, abs_le.2
      ⟨(le_div_iff₀ zero_lt_four).2 (le_trans (by norm_num) hs.1), (div_le_iff₀ zero_lt_four).2
      (hs.2.trans (by norm_num))⟩, by norm_num⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The differential of a map at a point where it preserves orientation is injective. -/
theorem injective_mfderiv_of_preservesAt {g : M → M'} {y : M} (h : o.PreservesAt o' g y) :
    Injective (mfderiv I I' g y) := by
  obtain ⟨B, hB, -⟩ := h
  intro v w hvw
  exact B.injective ((hB v).trans (hvw.trans (hB w).symm))

/-- The differential of a map at a point where it preserves orientation is surjective. -/
theorem surjective_mfderiv_of_preservesAt {g : M → M'} {y : M} (h : o.PreservesAt o' g y) :
    Surjective (mfderiv I I' g y) := by
  obtain ⟨B, hB, -⟩ := h
  intro w
  obtain ⟨v, hv⟩ := B.surjective w
  exact ⟨v, (hB v).symm.trans hv⟩

/-- A smooth map which is injective and preserves orientation on a set containing a family of
bands carries the family to a family of bands. -/
theorem IsBandFamily.comp_of_preservesAt {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {g : M → M'} (hg : ContMDiff I I' ∞ g) {V : Set M} (hV : InjOn g V)
    (hgo : ∀ y ∈ V, o.PreservesAt o' g y) (hbV : bandSet b ⊆ V) :
    IsBandFamily I' (fun i p => g (b i p)) :=
  hb.comp_of_injOn hg (hV.mono hbV) (fun x hx => injective_mfderiv_of_preservesAt (hgo x (hbV hx)))
    fun x hx => (hg.mdifferentiable (by simp) x).isInteriorPoint_of_surjective_mfderiv
      (surjective_mfderiv_of_preservesAt (hgo x (hbV hx)))
      (by
        obtain ⟨i, s, t, ht, rfl⟩ := hx
        exact hb.2.2.2.2 i s t ht)

/-- The image of a framed link under a smooth map which is injective and preserves orientation
on a set containing the link is the underlying set of a framed link. -/
theorem FramedLink.exists_coe_eq_image_of_preservesAt [T2Space M'] (L : FramedLink I M) {g : M → M'}
    (hg : ContMDiff I I' ∞ g) {V : Set M} (hV : InjOn g V)
    (hgo : ∀ y ∈ V, o.PreservesAt o' g y) (hLV : (L : Set M) ⊆ V) :
    ∃ K : FramedLink I' M', (K : Set M') = g '' (L : Set M) := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  refine ⟨⟨g '' (L : Set M), n, fun i p => g (b i p),
    hb.comp_of_preservesAt hg hV hgo (hLb ▸ hLV), ?_⟩, rfl⟩
  rw [hLb, bandSet_comp]

/-- An oriented coordinate ball, compressed by a map `c` of `ℝ³` which is the identity on the
standard ball and then composed with a smooth map `g` which is injective and preserves
orientation on a set containing the image of the compressed ball, is an oriented coordinate
ball. -/
theorem IsOrientedBall.comp_of_preservesAt {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsOrientedBall o φ) {c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ c)
    (hco : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) c)
    (hcid : ∀ x ∈ standardBall, c x = x) {g : M → M'} (hg : ContMDiff I I' ∞ g) {V : Set M}
    (hV : InjOn g V) (hgo : ∀ y ∈ V, o.PreservesAt o' g y) (hrange : ∀ x, φ (c x) ∈ V) :
    IsOrientedBall o' (fun x => g (φ (c x))) := by
  obtain ⟨hφs, hφo, hφi⟩ := hφ
  have hcs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ c :=
    hc.contMDiff
  refine ⟨hg.comp (hφs.comp hcs), fun x => ?_, fun x hx y hy hxy => ?_⟩
  · have h1 : (Manifold.Orientation.euclidean 3).PreservesAt o (φ ∘ c) x :=
      (hφo (c x)).comp (hco x) (hφs.mdifferentiable (by simp) _) (hcs.mdifferentiable (by simp) _)
    exact (hgo _ (hrange x)).comp (f := φ ∘ c) h1 (hg.mdifferentiable (by simp) _)
      ((hφs.comp hcs).mdifferentiable (by simp) _)
  · have h1 := hV (hrange x) (hrange y) hxy
    rw [hcid x hx, hcid y hy] at h1
    exact hφi hx hy h1

/-! ### Cubes -/

/-- The closed cube of the points of `ℝ³` all of whose coordinates lie in `[-r, r]`; the standard
ball is the cube `centredCube 3`. -/
def centredCube (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ k, |x k| ≤ r}

/-- A point lies in a cube exactly when its coordinate vector has maximum norm at most the
half-width. -/
theorem mem_centredCube_iff_norm_le {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ centredCube r ↔ ‖EuclideanSpace.equiv (Fin 3) ℝ x‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  rfl

/-- Cubes are compact. -/
theorem isCompact_centredCube {r : ℝ} (hr : 0 ≤ r) : IsCompact (centredCube r) := by
  have h : centredCube r =
      (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' Metric.closedBall (0 : Fin 3 → ℝ) r := by
    ext x
    rw [mem_centredCube_iff_norm_le hr, mem_preimage, mem_closedBall_zero_iff]
  rw [h]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_closedBall _ _)

/-- An open set containing the standard ball contains a larger cube. -/
theorem exists_centredCube_subset {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsOpen T)
    (h : standardBall ⊆ T) : ∃ δ : ℝ, 0 < δ ∧ centredCube (3 + δ) ⊆ T := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  have hT' : IsOpen (e '' T) := e.isOpenMap _ hT
  have hsub : Metric.closedBall (0 : Fin 3 → ℝ) 3 ⊆ e '' T := by
    intro y hy
    refine ⟨e.symm y, h ?_, e.apply_symm_apply y⟩
    have h1 : e.symm y ∈ centredCube 3 := by
      rw [mem_centredCube_iff_norm_le (by norm_num)]
      have h2 : EuclideanSpace.equiv (Fin 3) ℝ (e.symm y) = y := e.apply_symm_apply y
      rw [h2]
      exact mem_closedBall_zero_iff.1 hy
    exact h1
  obtain ⟨δ, hδ, hδT⟩ :=
    (isCompact_closedBall (0 : Fin 3 → ℝ) 3).exists_cthickening_subset_open hT' hsub
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hx' : e x ∈ Metric.cthickening δ (Metric.closedBall (0 : Fin 3 → ℝ) 3) := by
    rw [cthickening_closedBall hδ.le (by norm_num), mem_closedBall_zero_iff, add_comm]
    exact (mem_centredCube_iff_norm_le (by positivity) x).1 hx
  obtain ⟨x', hx'T, hxe⟩ := hδT hx'
  rwa [e.injective hxe] at hx'T

/-! ### Framed links are nowhere dense -/

/-- A framed link in a 3-manifold has empty interior. -/
theorem FramedLink.interior_coe (hE : Module.finrank ℝ E = 3) (L : FramedLink I M) :
    interior (L : Set M) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hxL : x ∈ (L : Set M) := interior_subset hx
  have hxi : I.IsInteriorPoint x := by
    obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
    have hLb : (L : Set M) = bandSet b := hLb
    rw [hLb] at hxL
    obtain ⟨i, s, t, ht, rfl⟩ := hxL
    exact hb.2.2.2.2 i s t ht
  obtain ⟨y, hy, -, hyL⟩ := L.exists_isInteriorPoint_notMem hE hxi (isOpen_interior.mem_nhds hx)
  exact hyL (interior_subset hy)

/-! ### Compressing a coordinate ball -/

/-- **Compression of a coordinate ball.**  For an oriented coordinate ball `φ` of a Hausdorff
manifold there are a compression `c` of `ℝ³`, smooth, orientation preserving and equal to the
identity on the standard ball, and a compact set `Q` containing all values of `c`, such that the
image `φ '' Q` together with any closed set without interior points is not the whole manifold. -/
theorem IsOrientedBall.exists_compress [T2Space M] [CompleteSpace E]
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) :
    ∃ (c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Q : Set (EuclideanSpace ℝ (Fin 3))), ContDiff ℝ ∞ c ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) c ∧
      (∀ x ∈ standardBall, c x = x) ∧ IsCompact Q ∧ (∀ x, c x ∈ Q) ∧
      ∀ D : Set M, IsClosed D → interior D = ∅ → φ '' Q ∪ D ≠ univ := by
  obtain ⟨hφs, hφo, hφi⟩ := hφ
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hφs y)
      ⟨injective_mfderiv_of_preservesAt (hφo x), surjective_mfderiv_of_preservesAt (hφo x)⟩
  have hinjloc : ∀ x, ∃ u ∈ nhds x, InjOn φ u := by
    intro x
    obtain ⟨Φ, hx, hΦ⟩ := hloc x
    exact ⟨Φ.source, Φ.open_source.mem_nhds hx, fun a ha b hb hab =>
      Φ.injOn ha hb (by rw [← hΦ ha, ← hΦ hb, hab])⟩
  have hcomp : IsCompact standardBall := isCompact_centredCube (r := 3) (by norm_num)
  obtain ⟨T, hT, hBT, hTinj⟩ := hφi.exists_isOpen_superset hcomp
    (fun x _ => hφs.continuous.continuousAt) (fun x _ => hinjloc x)
  obtain ⟨δ, hδ, hδT⟩ := exists_centredCube_subset hT hBT
  have hmono : centredCube (3 + δ / 2) ⊆ centredCube (3 + δ) := fun x hx k =>
    (hx k).trans (add_le_add (by norm_num) (half_le_self hδ.le))
  refine ⟨ballCompress (δ / 2), centredCube (3 + δ / 2), contDiff_ballCompress _,
    preserves_ballCompress (half_pos hδ),
    fun x hx => ballCompress_of_mem_standardBall (half_pos hδ) hx,
    isCompact_centredCube (by positivity), fun x k => (abs_ballCompress_lt (half_pos hδ) x k).le,
    fun D hD hDint hcon => ?_⟩
  have hOopen : IsOpen (φ '' (T \ centredCube (3 + δ / 2))) :=
    hloc.isOpenMap _ (hT.sdiff (isCompact_centredCube (by positivity)).isClosed)
  have hq : (EuclideanSpace.single 0 (3 + δ) : EuclideanSpace ℝ (Fin 3)) ∈
      T \ centredCube (3 + δ / 2) := by
    refine ⟨hδT fun k => ?_, fun hmem => ?_⟩
    · by_cases hk : k = 0
      · subst hk
        simp [abs_of_pos (show (0 : ℝ) < 3 + δ by positivity)]
      · simp [hk]
        positivity
    · have := hmem 0
      simp [abs_of_pos (show (0 : ℝ) < 3 + δ by positivity)] at this
      exact this.not_gt (half_lt_self hδ)
  have hOD : φ '' (T \ centredCube (3 + δ / 2)) ⊆ D := by
    rintro y ⟨a, ⟨haT, haQ⟩, rfl⟩
    have hmem : φ a ∈ φ '' centredCube (3 + δ / 2) ∪ D := hcon ▸ mem_univ _
    rcases hmem with ⟨b, hb, hab⟩ | h
    · exact absurd (hTinj (hδT (hmono hb)) haT hab ▸ hb) haQ
    · exact h
  have hsub : φ '' (T \ centredCube (3 + δ / 2)) ⊆ interior D := interior_maximal hOD hOopen
  rw [hDint] at hsub
  exact hsub ⟨_, hq, rfl⟩

/-! ### Projections -/

/-- The oriented manifold `M` has projections to `M'` inverse to the map `j : M' → M`: for every
compact proper subset `C` of `M` there are a smooth map `g : M → M'` and a set `V` containing `C`
on which `g` is injective and preserves orientation, such that every framed link `L` of `M`
inside `V` is isotopic to the image under `j` of the framed link `g '' L` of `M'`.  The example
is the 3-sphere with the stereographic projections from its points, for `j` the inverse of the
stereographic projection from one point. -/
def HasProjections [T2Space M] (o : Manifold.Orientation I M) (o' : Manifold.Orientation I' M')
    (j : M' → M) : Prop :=
  ∀ C : Set M, IsCompact C → C ≠ univ →
    ∃ (g : M → M') (V : Set M), ContMDiff I I' ∞ g ∧ C ⊆ V ∧ InjOn g V ∧
      (∀ y ∈ V, o.PreservesAt o' g y) ∧
      ∀ (L : FramedLink I M) (K : FramedLink I' M'), (L : Set M) ⊆ V →
        (K : Set M') = g '' (L : Set M) → L.IsotopicB (K.map j)

variable {j : M' → M}

/-- If `M` has projections to `M'` inverse to `j`, every framed link of the 3-manifold `M` is
isotopic to the image under `j` of a framed link of `M'`. -/
theorem HasProjections.exists_isotopic_map [T2Space M] [T2Space M'] (hp : HasProjections o o' j)
    (hE : Module.finrank ℝ E = 3) (L : FramedLink I M) :
    ∃ K : FramedLink I' M', L.IsotopicB (K.map j) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · refine ⟨∅, ?_⟩
    have hL : L = ∅ := FramedLink.ext (Set.eq_empty_of_isEmpty _)
    rw [FramedLink.map_empty, hL]
    exact Relation.EqvGen.refl _
  · have hne : (L : Set M) ≠ univ := by
      intro h
      have h1 := FramedLink.interior_coe hE L
      rw [h, interior_univ] at h1
      exact (h1 ▸ mem_univ x : x ∈ (∅ : Set M))
    obtain ⟨g, V, hg, hCV, hV, hgo, hiso⟩ := hp L L.isCompact_coe hne
    obtain ⟨K, hK⟩ := L.exists_coe_eq_image_of_preservesAt hg hV hgo hCV
    exact ⟨K, hiso L K hCV hK⟩

/-- The union of two framed links of a Hausdorff 3-manifold is closed and has no interior
points. -/
theorem FramedLink.isClosed_union_interior_union [T2Space M] (hE : Module.finrank ℝ E = 3)
    (L L' : FramedLink I M) :
    IsClosed ((L : Set M) ∪ L') ∧ interior ((L : Set M) ∪ L') = ∅ :=
  ⟨L.isClosed_coe.union L'.isClosed_coe, by
    rw [interior_union_isClosed_of_interior_empty L.isClosed_coe (FramedLink.interior_coe hE L'),
      FramedLink.interior_coe hE L]⟩

/-- If `M` has projections to `M'` inverse to `j`, the union of a framed link of `M` with a
trivial framed knot is, up to isotopy of both links, the image under `j` of such a union in
`M'`. -/
theorem HasProjections.exists_isTrivialUnion [T2Space M'] [T2Space M] [CompleteSpace E]
    (hp : HasProjections o o' j) (hE : Module.finrank ℝ E = 3) {L L₁ : FramedLink I M}
    (h : IsTrivialUnion o L L₁) :
    ∃ K K₁ : FramedLink I' M', IsTrivialUnion o' K K₁ ∧ L.IsotopicB (K.map j) ∧
      L₁.IsotopicB (K₁.map j) := by
  obtain ⟨φ, hφ, hd, e⟩ := h
  obtain ⟨c, Q, hc, hco, hcid, hQ, hcQ, hQD⟩ := hφ.exists_compress
  obtain ⟨hDc, hDi⟩ := FramedLink.isClosed_union_interior_union hE L L₁
  have hCc : IsCompact (φ '' Q ∪ ((L : Set M) ∪ L₁)) :=
    (hQ.image hφ.1.continuous).union (L.isCompact_coe.union L₁.isCompact_coe)
  obtain ⟨g, V, hg, hCV, hV, hgo, hiso⟩ := hp _ hCc (hQD _ hDc hDi)
  have hLV : (L : Set M) ⊆ V := fun y hy => hCV (Or.inr (Or.inl hy))
  have hL₁V : (L₁ : Set M) ⊆ V := fun y hy => hCV (Or.inr (Or.inr hy))
  have hBQ : standardBall ⊆ Q := fun x hx => hcid x hx ▸ hcQ x
  have hBV : φ '' standardBall ⊆ V := fun y hy => hCV (Or.inl (image_mono hBQ hy))
  have hψ : EqOn (fun x => φ (c x)) φ standardBall := fun x hx => by
    show φ (c x) = φ x
    rw [hcid x hx]
  obtain ⟨K, hK⟩ := L.exists_coe_eq_image_of_preservesAt hg hV hgo hLV
  obtain ⟨K₁, hK₁⟩ := L₁.exists_coe_eq_image_of_preservesAt hg hV hgo hL₁V
  refine ⟨K, K₁, ⟨fun x => g (φ (c x)), hφ.comp_of_preservesAt hc hco hcid hg hV hgo
    (fun x => hCV (Or.inl ⟨c x, hcQ x, rfl⟩)), ?_, ?_⟩, hiso L K hLV hK, hiso L₁ K₁ hL₁V hK₁⟩
  · rw [hK, image_comp_eq_of_eqOn g hψ subset_rfl]
    exact hd.image hV hBV hLV
  · rw [hK₁, hK, e, image_union, image_comp_eq_of_eqOn g hψ standardAnnulus_subset_standardBall]

/-- A positive twist of the framing takes place in a compact proper subset `C` of the 3-manifold:
smooth maps that are injective and preserve orientation on a set containing `C` carry it to a
positive twist of the framing. -/
theorem IsFramingTwist.exists_isCompact [T2Space M] [CompleteSpace E]
    (hE : Module.finrank ℝ E = 3) {L L₁ : FramedLink I M} (h : IsFramingTwist o L L₁) :
    ∃ C : Set M, IsCompact C ∧ C ≠ univ ∧ (L : Set M) ⊆ C ∧ (L₁ : Set M) ⊆ C ∧
      ∀ {g : M → M'} {V : Set M}, ContMDiff I I' ∞ g → C ⊆ V → InjOn g V →
        (∀ y ∈ V, o.PreservesAt o' g y) → ∀ K K₁ : FramedLink I' M', (K : Set M') = g '' L →
          (K₁ : Set M') = g '' L₁ → IsFramingTwist o' K K₁ := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLb, hstrip⟩, e1, e2, e3⟩ := h
  obtain ⟨c, Q, hc, hco, hcid, hQ, hcQ, hQD⟩ := hφ.exists_compress
  obtain ⟨hDc, hDi⟩ := FramedLink.isClosed_union_interior_union hE L L₁
  refine ⟨φ '' Q ∪ ((L : Set M) ∪ L₁),
    (hQ.image hφ.1.continuous).union (L.isCompact_coe.union L₁.isCompact_coe), hQD _ hDc hDi,
    fun y hy => Or.inr (Or.inl hy), fun y hy => Or.inr (Or.inr hy),
    fun {g V} hg hCV hV hgo K K₁ hK hK₁ => ?_⟩
  have hLV : (L : Set M) ⊆ V := fun y hy => hCV (Or.inr (Or.inl hy))
  have hL₁V : (L₁ : Set M) ⊆ V := fun y hy => hCV (Or.inr (Or.inr hy))
  have hBQ : standardBall ⊆ Q := fun x hx => hcid x hx ▸ hcQ x
  have hBV : φ '' standardBall ⊆ V := fun y hy => hCV (Or.inl (image_mono hBQ hy))
  have hψ : EqOn (fun x => φ (c x)) φ standardBall := fun x hx => by
    show φ (c x) = φ x
    rw [hcid x hx]
  refine ⟨fun x => g (φ (c x)), hφ.comp_of_preservesAt hc hco hcid hg hV hgo
    (fun x => hCV (Or.inl ⟨c x, hcQ x, rfl⟩)),
    ⟨n, fun i p => g (b i p), hb.comp_of_preservesAt hg hV hgo (hLb ▸ hLV), ?_,
      hstrip.comp_of_eqOn hψ (fun t ht s hs => flatStrip_mem_standardBall ht hs) g⟩, ?_, ?_, ?_⟩
  · rw [hK, hLb, bandSet_comp]
  · rw [hK]
    exact image_inter_image_comp_of_injOn hV hψ hLV hBV e1
  · rw [hK₁]
    exact image_inter_image_comp_of_injOn hV hψ hL₁V hBV e2
  · rw [hK, hK₁]
    exact image_diff_image_comp_of_injOn hV hψ hLV hL₁V hBV e3

/-- If `M` has projections to `M'` inverse to `j`, a positive twist of the framing in `M` is, up
to isotopy of both links, the image under `j` of a positive twist of the framing in `M'`. -/
theorem HasProjections.exists_isFramingTwist [T2Space M'] [T2Space M] [CompleteSpace E]
    (hp : HasProjections o o' j) (hE : Module.finrank ℝ E = 3) {L L₁ : FramedLink I M}
    (h : IsFramingTwist o L L₁) :
    ∃ K K₁ : FramedLink I' M', IsFramingTwist o' K K₁ ∧ L.IsotopicB (K.map j) ∧
      L₁.IsotopicB (K₁.map j) := by
  obtain ⟨C, hC, hCne, hL, hL₁, h⟩ := h.exists_isCompact (o' := o') hE
  obtain ⟨g, V, hg, hCV, hV, hgo, hiso⟩ := hp C hC hCne
  obtain ⟨K, hK⟩ := L.exists_coe_eq_image_of_preservesAt hg hV hgo (hL.trans hCV)
  obtain ⟨K₁, hK₁⟩ := L₁.exists_coe_eq_image_of_preservesAt hg hV hgo (hL₁.trans hCV)
  exact ⟨K, K₁, h hg hCV hV hgo K K₁ hK hK₁, hiso L K (hL.trans hCV) hK,
    hiso L₁ K₁ (hL₁.trans hCV) hK₁⟩

/-- If `M` has projections to `M'` inverse to `j`, a Kauffman quadruple of `M` is, up to isotopy
of each of its four links, the image under `j` of a Kauffman quadruple of `M'`. -/
theorem HasProjections.exists_isKauffmanQuadruple [T2Space M'] [T2Space M] [CompleteSpace E]
    (hp : HasProjections o o' j) (hE : Module.finrank ℝ E = 3) {Lp Lm L0 Li : FramedLink I M}
    (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    ∃ Kp Km K0 Ki : FramedLink I' M', IsKauffmanQuadruple o' Kp Km K0 Ki ∧
      Lp.IsotopicB (Kp.map j) ∧ Lm.IsotopicB (Km.map j) ∧ L0.IsotopicB (K0.map j) ∧
      Li.IsotopicB (Ki.map j) := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLb, hov, hun⟩, ⟨n', b', hb', hLb', hov', hun'⟩, e1, e2, e3, e4, d1,
    d2, d3⟩ := h
  obtain ⟨c, Q, hc, hco, hcid, hQ, hcQ, hQD⟩ := hφ.exists_compress
  obtain ⟨hDc₁, hDi₁⟩ := FramedLink.isClosed_union_interior_union hE Lp Lm
  obtain ⟨hDc₂, hDi₂⟩ := FramedLink.isClosed_union_interior_union hE L0 Li
  have hDc : IsClosed (((Lp : Set M) ∪ Lm) ∪ ((L0 : Set M) ∪ Li)) := hDc₁.union hDc₂
  have hDi : interior (((Lp : Set M) ∪ Lm) ∪ ((L0 : Set M) ∪ Li)) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty hDc₁ hDi₂, hDi₁]
  have hCc : IsCompact (φ '' Q ∪ (((Lp : Set M) ∪ Lm) ∪ ((L0 : Set M) ∪ Li))) :=
    (hQ.image hφ.1.continuous).union
      ((Lp.isCompact_coe.union Lm.isCompact_coe).union (L0.isCompact_coe.union Li.isCompact_coe))
  obtain ⟨g, V, hg, hCV, hV, hgo, hiso⟩ := hp _ hCc (hQD _ hDc hDi)
  have hpV : (Lp : Set M) ⊆ V := fun y hy => hCV (Or.inr (Or.inl (Or.inl hy)))
  have hmV : (Lm : Set M) ⊆ V := fun y hy => hCV (Or.inr (Or.inl (Or.inr hy)))
  have h0V : (L0 : Set M) ⊆ V := fun y hy => hCV (Or.inr (Or.inr (Or.inl hy)))
  have hiV : (Li : Set M) ⊆ V := fun y hy => hCV (Or.inr (Or.inr (Or.inr hy)))
  have hBQ : standardBall ⊆ Q := fun x hx => hcid x hx ▸ hcQ x
  have hBV : φ '' standardBall ⊆ V := fun y hy => hCV (Or.inl (image_mono hBQ hy))
  have hψ : EqOn (fun x => φ (c x)) φ standardBall := fun x hx => by
    show φ (c x) = φ x
    rw [hcid x hx]
  obtain ⟨Kp, hKp⟩ := Lp.exists_coe_eq_image_of_preservesAt hg hV hgo hpV
  obtain ⟨Km, hKm⟩ := Lm.exists_coe_eq_image_of_preservesAt hg hV hgo hmV
  obtain ⟨K0, hK0⟩ := L0.exists_coe_eq_image_of_preservesAt hg hV hgo h0V
  obtain ⟨Ki, hKi⟩ := Li.exists_coe_eq_image_of_preservesAt hg hV hgo hiV
  refine ⟨Kp, Km, K0, Ki, ⟨fun x => g (φ (c x)), hφ.comp_of_preservesAt hc hco hcid hg hV hgo
    (fun x => hCV (Or.inl ⟨c x, hcQ x, rfl⟩)),
    ⟨n, fun i p => g (b i p), hb.comp_of_preservesAt hg hV hgo (hLb ▸ hpV), ?_,
      hov.comp_of_eqOn hψ (fun t ht s hs => overStrip_mem_standardBall ⟨ht, hs⟩) g,
      hun.comp_of_eqOn hψ (fun t ht s hs => underStrip_mem_standardBall ⟨ht, hs⟩) g⟩,
    ⟨n', fun i p => g (b' i p), hb'.comp_of_preservesAt hg hV hgo (hLb' ▸ hmV), ?_,
      hov'.comp_of_eqOn hψ (fun t ht s hs => oppositeOverStrip_mem_standardBall ht hs) g,
      hun'.comp_of_eqOn hψ (fun t ht s hs => oppositeUnderStrip_mem_standardBall ht hs) g⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hiso Lp Kp hpV hKp, hiso Lm Km hmV hKm, hiso L0 K0 h0V hK0, hiso Li Ki hiV hKi⟩
  · rw [hKp, hLb, bandSet_comp]
  · rw [hKm, hLb', bandSet_comp]
  · rw [hKp]
    exact image_inter_image_comp_of_injOn hV hψ hpV hBV e1
  · rw [hKm]
    exact image_inter_image_comp_of_injOn hV hψ hmV hBV e2
  · rw [hK0]
    exact image_inter_image_comp_of_injOn hV hψ h0V hBV e3
  · rw [hKi]
    exact image_inter_image_comp_of_injOn hV hψ hiV hBV e4
  · rw [hKp, hKm]
    exact image_diff_image_comp_of_injOn hV hψ hpV hmV hBV d1
  · rw [hKp, hK0]
    exact image_diff_image_comp_of_injOn hV hψ hpV h0V hBV d2
  · rw [hKp, hKi]
    exact image_diff_image_comp_of_injOn hV hψ hpV hiV hBV d3

end Skein
