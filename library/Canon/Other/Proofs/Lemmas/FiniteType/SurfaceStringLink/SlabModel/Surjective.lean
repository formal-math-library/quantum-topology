import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Lift
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Squeeze
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Joining
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Segment

/-!
# Every string link is isotopic to an image

A string link is compressed over the half plane and the bands of a compressible band surface, and
then squeezed by shifts into a region that follows them, so it is isotopic to the image of a
tangle of the slab.

## Main results

* `Canon.BandSurface.exists_isImage_isotopic`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function
open Real (smoothTransition)

namespace Canon

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S}

namespace SurfaceStringLink

variable [IsManifold I ∞ S] [T2Space S]

/-- A string link straight near its ends is moved by a path of shifts that rest over the points and
start at the identity to an isotopic one that is straight near its ends. -/
theorem exists_shifted (g₀ : SurfaceStringLink I x) (hg₀ : g₀.IsStraightNearEnds) {W N : Set S}
    {g : ℝ → S → S} {c d : ℝ → S → ℝ} (h : ∀ u, IsShift I W N (g u) (c u) (d u))
    (hg : ContMDiffOn (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × S => g q.1 q.2) (univ ×ˢ W))
    (hc : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × S => c q.1 q.2) (univ ×ˢ W))
    (hd : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × S => d q.1 q.2) (univ ×ˢ W))
    (h0 : ∀ p ∈ W, g 0 p = p ∧ c 0 p = 0 ∧ d 0 p = 1)
    (hW : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (g₀.arcs i t).1 ∈ W) (hN : ∀ i, x i ∈ N) :
    ∃ g₁ : SurfaceStringLink I x, g₀.IsIsotopic g₁ ∧ g₁.IsStraightNearEnds ∧
      ∀ i t, g₁.arcs i t = heightShift (g 1) (c 1) (d 1) (g₀.arcs i t) := by
  set Φ : Fin n → ℝ × ℝ → S × unitInterval := fun i q =>
    heightShift (g (smoothTransition q.1)) (c (smoothTransition q.1)) (d (smoothTransition q.1))
      (g₀.arcs i q.2)
  have hΦ : IsLinkFamily I x Φ := (isLinkFamily_const g₀).heightShift h hg hc hd
    smoothTransition.contDiff (fun i q hq => hW i q.2 hq.2) hN
  refine ⟨⟨⟨fun i => i.elim0, fun i t => Φ i (1, t), hΦ.link 1⟩, fun i => hΦ.start i 1,
    fun i => hΦ.finish i 1⟩, isIsotopic_of_joined ⟨Φ, hΦ, fun i t ht => ⟨?_, rfl⟩⟩, fun i => ?_,
    fun i t => by
      show heightShift (g (smoothTransition 1)) _ _ _ = _
      rw [smoothTransition.one]⟩
  · obtain ⟨e₁, e₂, e₃⟩ := h0 _ (hW i t ht)
    simp [Φ, heightShift, smoothTransition.zero, e₁, e₂, e₃, cylinderPoint_coe]
  · have key : ∀ t, g₀.toProperLink.arc i t = (x i, projIcc 0 1 zero_le_one t) →
        Φ i (1, t) = (x i, projIcc 0 1 zero_le_one t) := fun t e => by
      show heightShift _ _ _ (g₀.arcs i t) = _
      rw [(h _).apply_eq (by rw [arcs, e]; exact hN i), arcs, e]
    exact ⟨(hg₀ i).1.mono key, (hg₀ i).2.mono key⟩

/-- The shadows of a string link cover a compact set of interior points without inner points. -/
theorem interior_iUnion_shadow_eq_empty (hx : ∀ i, I.IsInteriorPoint (x i))
    (g : SurfaceStringLink I x) : interior (⋃ i, (fun t => (g.arcs i t).1) '' Icc 0 1) = ∅ := by
  have P := isProfile_of_isProperLinkFamily hx g.toProperLink.isProperLinkFamily g.arc_zero
    g.arc_one
  obtain ⟨X, _, _, _, _, ι, hι, he, hr⟩ := exists_interiorManifold I S
  set K := ⋃ i, (fun t => (g.arcs i t).1) '' Icc 0 1
  have hK : K ⊆ range ι := by
    rw [hr]
    exact iUnion_subset fun i => image_subset_iff.2 fun t ht => P.shadow_interior i t ht
  rcases isEmpty_or_nonempty X with hX | hX
  · exact subset_empty_iff.1 (interior_subset.trans (hK.trans (range_eq_empty ι).subset))
  set γ : Fin n ⊕ Fin n → ℝ → X := Sum.elim (fun i t => invFun ι (g.arcs i t).1)
    fun i _ => invFun ι (x i)
  set s : Fin n ⊕ Fin n → Set ℝ := Sum.elim (fun _ => Ioo 0 1) fun _ => {0}
  have hinv := contMDiffOn_invFun_of_isLocalDiffeomorph hι he.injective
  have hempty : interior (ι ⁻¹' K) = ∅ := by
    refine interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := γ) (s := s) (by simp)
      (fun j t ht => ?_) fun z hz => ?_
    · rcases j with i | i
      · exact ((hinv.contMDiffAt (he.isOpen_range.mem_nhds
          (hK (mem_iUnion.2 ⟨i, t, Ioo_subset_Icc_self ht, rfl⟩)))).comp t
            ((P.shadow_smooth i).contMDiffAt (Icc_mem_nhds ht.1 ht.2))).of_le (by simp)
      · exact contMDiffAt_const
    · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hz
      have e' : invFun ι (g.arcs i t).1 = z := by
        rw [show (g.arcs i t).1 = ι z from e, leftInverse_invFun he.injective z]
      rcases eq_or_lt_of_le ht.1 with rfl | h₀
      · exact mem_iUnion.2 ⟨.inr i, 0, rfl, by simpa [γ, arcs, g.arc_zero] using e'⟩
      rcases eq_or_lt_of_le ht.2 with rfl | h₁
      · exact mem_iUnion.2 ⟨.inr i, 0, rfl, by simpa [γ, arcs, g.arc_one] using e'⟩
      exact mem_iUnion.2 ⟨.inl i, t, ⟨h₀, h₁⟩, e'⟩
  rw [← he.isOpenMap.preimage_interior_eq_interior_preimage he.continuous, preimage_eq_empty_iff]
    at hempty
  exact eq_empty_of_forall_notMem fun z hz =>
    disjoint_left.1 hempty hz (hK (interior_subset hz))

end SurfaceStringLink

namespace BandSurface

variable [IsManifold I ∞ S] [T2Space S] {B : BandSurface I x}
  {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)}

/-- Every string link is isotopic to the image of a tangle in the slab. -/
theorem exists_isImage_isotopic (hB : B.IsCompressible) (R : B.Squeeze)
    (F : SlabMap o x B.numBands) (hT : B.IsBandImage (F.toFun '' slabDomain n B.numBands))
    (L : SurfaceStringLink I x) : ∃ γ L', F.IsImage γ L' ∧ L.IsIsotopic L' := by
  have hx : ∀ i, I.IsInteriorPoint (x i) := fun i => B.disc_point i ▸ B.disc_interior _
  have hxi : Injective x := fun i j h => by
    have := B.disc_injective (((B.disc_point i).trans h).trans (B.disc_point j).symm)
    exact Fin.ext (by exact_mod_cast add_right_cancel this)
  obtain ⟨g, hLg, hg⟩ := SurfaceStringLink.exists_isStraightNearEnds hx hxi L
  have P := SurfaceStringLink.isProfile_of_isProperLinkFamily hx g.toProperLink.isProperLinkFamily
    g.arc_zero g.arc_one
  set K := ⋃ i, (fun t => (g.arcs i t).1) '' Icc 0 1
  have hKi : ∀ z ∈ K, I.IsInteriorPoint z := fun z hz => by
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hz
    exact P.shadow_interior i t ht
  obtain ⟨φ, hφs, hφ0, hφ, hφx, hφK⟩ := hB K
    (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
      (P.shadow_smooth i).continuousOn) hKi
    (SurfaceStringLink.interior_iUnion_shadow_eq_empty hx g)
  obtain ⟨N, hNfix, hNo, hNx⟩ : ∃ N, (∀ p ∈ N, p ∈ I.interior S ∧ ∀ u, φ (u, p) = p) ∧
      IsOpen N ∧ ∀ i, x i ∈ N := by
    refine ⟨interior {p | p ∈ I.interior S ∧ ∀ u, φ (u, p) = p},
      fun p hp => (interior_subset hp : _), isOpen_interior, fun i => ?_⟩
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hφx i, (I.isOpen_interior (n := ∞) (by simp)).mem_nhds (hx i)] with p hp hpi
    exact ⟨hpi, hp⟩
  obtain ⟨g₁, hg₁, hg₁s, hg₁a⟩ := SurfaceStringLink.exists_shifted g hg
    (W := I.interior S) (N := N) (g := fun u p => φ (u, p)) (c := fun _ _ => 0)
    (d := fun _ _ => 1)
    (fun u =>
      { isOpen := I.isOpen_interior (n := ∞) (by simp)
        isOpen_fixed := hNo
        fixed_subset := fun p hp => (hNfix p hp).1
        interior := fun p hp => ⟨hp, (hφ u).1 hp⟩
        smooth := hφs.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
          fun p hp => ⟨trivial, hp⟩
        smooth_start := contMDiffOn_const
        smooth_factor := contMDiffOn_const
        injOn := (hφ u).2.1
        differential := (hφ u).2.2
        start_nonneg := fun _ _ => le_rfl
        factor_pos := fun _ _ => one_pos
        add_le_one := fun _ _ => by norm_num
        fixed := fun p hp => ⟨(hNfix p hp).2 u, rfl, rfl⟩ })
    hφs contMDiffOn_const contMDiffOn_const (fun p hp => ⟨hφ0 p hp, rfl, rfl⟩)
    (fun i t ht => P.shadow_interior i t ht) hNx
  -- the shadows are now over the core
  have hcore : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (g₁.arcs i t).1 ∈ B.domain := fun i t ht =>
    B.core_subset_domain (hφK ⟨_, mem_iUnion.2 ⟨i, t, ht, rfl⟩, by rw [hg₁a]; rfl⟩)
  obtain ⟨g₂, hg₂, hg₂s, hg₂a⟩ := SurfaceStringLink.exists_shifted g₁ hg₁s R.isShift R.smooth
    R.smooth_start R.smooth_factor R.zero hcore R.mem_fixed
  have P₁ := SurfaceStringLink.isProfile_of_isProperLinkFamily hx
    g₁.toProperLink.isProperLinkFamily g₁.arc_zero g₁.arc_one
  obtain ⟨γ, hγ⟩ := F.exists_tangle g₂ hg₂s fun i t ht => by
    rw [hg₂a]
    exact R.finish hT ⟨hcore i t (Ioo_subset_Icc_self ht), P₁.height_mem i t ht⟩
  exact ⟨γ, g₂, hγ, hLg.trans _ _ _ (hg₁.trans _ _ _ hg₂)⟩

end BandSurface

end Canon
