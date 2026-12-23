import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.ArchWindow
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling

/-!
# Surgery on the meridians of arches cuts the arches

An arch is a solid cylinder in space crossed lengthwise by straight strands of a link and carrying
round its middle the tube of a meridian. In the result of surgery along the tubes the meridian
disc closes up to a sphere, so the exterior of the tubes and the new tori of the meridians
together are the sphere less two cones in each arch and the strands cut between them, the
boundaries of the two cones of an arch being identified by the reflection of the arch.

## Main definitions

* `Canon.CraneYetter.ArchSystem`: arches along the tubes of a link;
* `Canon.CraneYetter.ArchSystem.cutExterior`: the sphere less cones and cut strands.

## Main results

* `Canon.CraneYetter.ArchSystem.exists_cutMap`
-/

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Canon.CraneYetter

open Link Link.IsOpenTubeFamily
open Canon.Manifold.CollaredDisc (direction coe_direction contMDiffOn_direction)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Arches along the tubes of a link: the tubes of the components `ring` are round their middles,
those of the others cross them lengthwise. -/
structure ArchSystem (L : Link) (κ : Type) where
  /-- The tubes. -/
  tube : Fin L.numComponents → ℝ × ℂ → E
  /-- The component round the middle of an arch. -/
  ring : κ → Fin L.numComponents
  injective_ring : Injective ring
  /-- The coordinates of an arch. -/
  arch : κ → ℂ × ℝ → E
  isOpenEmbedding_arch : ∀ t, IsOpenEmbedding (arch t)
  injOn_arch : ∀ t t', ∀ x ∈ archWindow, ∀ x' ∈ archWindow, arch t x = arch t' x' → t = t' ∧ x = x'
  ring_tube : ∀ t (b : Circle) (e : ℂ), ‖e‖ ≤ 1 → sphereTube tube (ring t) (b, e) =
    toSphereThree (arch t (((1 + e.re / 3 : ℝ) : ℂ) * b, e.im / 3))
  /-- The cross sections of the strands of an arch. -/
  holes : κ → Set ℂ
  holes_subset : ∀ t, holes t ⊆ ball 0 (1 / 2)
  mem_strand_iff : ∀ t, ∀ x ∈ archWindow,
    (∃ j ∉ range ring, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧
      sphereTube tube j p = toSphereThree (arch t x)) ↔ x.1 ∈ holes t
  mem_strandBoundary : ∀ t, ∀ x ∈ archWindow, ∀ j ∉ range ring, ∀ b a : Circle,
    sphereTube tube j (b, (a : ℂ)) = toSphereThree (arch t x) →
      ‖x.1‖ ≤ 1 / 2 ∧ ∀ u : ℝ, |u| ≤ 2 →
        ∃ b' : Circle, sphereTube tube j (b', (a : ℂ)) = toSphereThree (arch t (x.1, u))

namespace ArchSystem

variable {L : Link} {κ : Type} (A : ArchSystem L κ)

/-- An arch in the sphere. -/
def archMap (t : κ) (x : ℂ × ℝ) : SphereThree := toSphereThree (A.arch t x)

/-- An open cone in the sphere. -/
def openCone (t : κ) (b : Bool) : Set SphereThree := A.archMap t '' openConeModel b

/-- The boundary of a cone in the sphere. -/
def coneBoundary (t : κ) (b : Bool) : Set SphereThree := A.archMap t '' coneBoundaryModel b

/-- The middle of the arches, between the tops of the cones. -/
def middle : Set SphereThree :=
  ⋃ t, A.archMap t '' {x | ‖x.1‖ ≤ 2 ∧ |x.2| < 1}

/-- The open tubes of the strands, cut at the middles. -/
def cutTubes : Set SphereThree :=
  {q | ∃ j ∉ range A.ring, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube j p = q} \ A.middle

/-- The sphere less the open cones and the cut tubes. -/
def cutExterior : Set SphereThree := (⋃ (t) (b), A.openCone t b)ᶜ \ A.cutTubes

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The open tubes in an arch are the strands and the tube round its middle. -/
theorem archMap_mem_openTubes_iff {t : κ} {y : ℂ × ℝ} (hy : y ∈ archWindow) :
    (∃ i, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube i p = A.archMap t y) ↔
      y.1 ∈ A.holes t ∨ ‖(⟨‖y.1‖ - 1, y.2⟩ : ℂ)‖ < 1 / 3 := by
  constructor
  · rintro ⟨i, ⟨b, e⟩, he, eq⟩
    by_cases hi : i ∈ range A.ring
    · obtain ⟨t', rfl⟩ := hi
      have he1 := Complex.abs_re_le_norm e
      have he2 := Complex.abs_im_le_norm e
      have hre := abs_le.1 (he1.trans he.le)
      have hw : (((1 + e.re / 3 : ℝ) : ℂ) * b, e.im / 3) ∈ archWindow := by
        refine ⟨?_, ?_⟩
        · rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        · rw [abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]
          linarith [he2.trans he.le]
      rw [A.ring_tube t' b e he.le] at eq
      obtain ⟨-, rfl⟩ := A.injOn_arch t' t _ hw y hy (toSphereThree_injective eq)
      refine .inr ?_
      have : (⟨‖(((1 + e.re / 3 : ℝ) : ℂ) * b)‖ - 1, e.im / 3⟩ : ℂ) = e / 3 := by
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        apply Complex.ext <;> simp
      rw [this, norm_div, RCLike.norm_ofNat]
      linarith
    · exact .inl ((A.mem_strand_iff t y hy).1 ⟨i, hi, ⟨b, e⟩, he, eq⟩)
  · rintro (h | h)
    · obtain ⟨i, -, p, hp, e⟩ := (A.mem_strand_iff t y hy).2 h
      exact ⟨i, p, hp, e⟩
    · set c : ℂ := ⟨‖y.1‖ - 1, y.2⟩
      have h1 := abs_lt.1 ((Complex.abs_re_le_norm c).trans_lt h)
      have hy0 : y.1 ≠ 0 := fun h0 => by
        simp only [c, h0, norm_zero] at h1
        linarith
      have he : ‖3 * c‖ < 1 := by
        rw [norm_mul, RCLike.norm_ofNat]; linarith
      refine ⟨A.ring t, (direction y.1, 3 * c), he, ?_⟩
      rw [A.ring_tube t _ _ he.le, archMap]
      congr
      · rw [coe_direction_eq_div hy0]
        simp only [c, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
        push_cast
        field_simp [show (‖y.1‖ : ℂ) ≠ 0 by simpa using hy0]
        ring
      · simp [c]

/-- A point off the open tubes is off the link. -/
theorem notMem_sphereImage {τ : Fin L.numComponents → ℝ × ℂ → E} (hτ : L.IsOpenTubeFamily τ)
    {q : SphereThree} (hq : ¬∃ i, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube τ i p = q) :
    q ∉ L.sphereImage := fun hm => by
  obtain ⟨j, b, e⟩ := hτ.mem_sphereImage_iff.1 hm
  exact hq ⟨j, (b, 0), by simp, e⟩

/-- A point of a new solid torus inside its unit tube is not one of the exterior. -/
theorem onSolidTorus_ne {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o A.tube ψ σ)
    {i : Fin L.numComponents} {p : Circle × ℂ} (hp : ‖p.2‖ < 1) {q : SphereThree}
    (hq : ¬∃ i, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube i p = q) :
    onSolidTorus (σ i) p ≠ ψ q := fun e => by
  obtain ⟨a, z⟩ := p
  have hqL := notMem_sphereImage g.tubes hq
  rcases eq_or_ne z 0 with rfl | hz
  · exact g.core_notMem i _ ⟨q, hqL, e.symm⟩
  obtain ⟨r, b, hr, rfl⟩ := Link.IsSurgeryGluing.exists_polar hz
  rw [g.onSolidTorus_eq i a b hr] at e
  have hne : ((r : ℂ) * a) ≠ 0 := mul_ne_zero (by simpa using hr.ne') (Circle.coe_ne_zero a)
  refine hq ⟨i, (b, (r : ℂ) * a), ?_, g.exterior_injective (g.tubes.sphereTube_notMem hne) hqL e⟩
  simpa [abs_of_pos hr, Circle.norm_coe] using hp

open Classical in
/-- The cut of an arch in the result of surgery. -/
def windowMap (ψ : SphereThree → M) (σ : Fin L.numComponents → ℝ × ℂ → M) (t : κ) (x : ℂ × ℝ) : M :=
  if 1 / 3 ≤ ‖cutOffset x‖ then ψ (A.archMap t (cutPoint x))
  else onSolidTorus (σ (A.ring t))
    (direction (cutOffset x), ((6 * ‖cutOffset x‖ - 1 : ℝ) : ℂ) * (x.1 / (‖x.1‖ : ℂ)))

variable {A}

/-- On the unit tube of the meridian both descriptions agree. -/
theorem windowMap_of_le (g : L.IsSurgeryGluing o A.tube ψ σ) {t : κ} {x : ℂ × ℝ}
    (hx : x ∈ windowOutside) (h : ‖cutOffset x‖ ≤ 1 / 3) :
    A.windowMap ψ σ t x = onSolidTorus (σ (A.ring t))
      (direction (cutOffset x), ((6 * ‖cutOffset x‖ - 1 : ℝ) : ℂ) * (x.1 / (‖x.1‖ : ℂ))) := by
  rcases h.lt_or_eq with hlt | heq
  · rw [windowMap, if_neg hlt.not_ge]
  rw [windowMap, if_pos heq.ge]
  have hz : x.1 ≠ 0 := fun h0 => by
    rcases cutPlane_of_fst_eq_zero hx h0 with e | e
    · have := Complex.abs_re_le_norm (cutOffset x)
      rw [heq, cutOffset] at this
      simp only [e, zero_sub, abs_neg, abs_one] at this
      norm_num at this
    · rw [heq] at e; norm_num at e
  set a := direction (cutOffset x) with ha
  have hc : cutOffset x ≠ 0 := fun h0 => by rw [h0, norm_zero] at heq; norm_num at heq
  have hac : (a : ℂ) = 3 * cutOffset x := by
    rw [ha, coe_direction_eq_div hc, heq]; push_cast; field_simp
  have key := g.onSolidTorus_eq (A.ring t) a (direction x.1) one_pos
  rw [show ((6 * ‖cutOffset x‖ - 1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) by rw [heq]; norm_num,
    ← coe_direction_eq_div hz, key]
  refine congrArg ψ ?_
  simp only [Complex.ofReal_one, one_mul]
  rw [A.ring_tube t _ _ (Circle.norm_coe a).le, hac]
  refine congrArg toSphereThree (congrArg (A.arch t) (Prod.ext ?_ ?_))
  · rw [coe_direction_eq_div hz]
    simp [cutPoint, cutOffset]
  · simp [cutPoint, cutOffset]

/-- A point of an arch off the cones and cut strands goes to the exterior or into the new torus. -/
theorem cutPoint_notMem_openTubes {t : κ} {x : ℂ × ℝ} (hx : x ∈ windowOutside)
    (hh : ¬(x.1 ∈ A.holes t ∧ 1 ≤ |x.2|)) (hd : 1 / 3 ≤ ‖cutOffset x‖) :
    ¬∃ i, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube i p = A.archMap t (cutPoint x) := by
  rw [A.archMap_mem_openTubes_iff (cutPoint_mem_archWindow hx)]
  rcases norm_fst_cutPoint hx with hn | hn
  swap
  · rw [hn] at hd; norm_num at hd
  rintro (h | h)
  · rcases le_or_gt 1 |x.2| with hu | hu
    · exact hh ⟨fst_cutPoint_of_one_le hu ▸ h, hu⟩
    · have h1 := ArchModel.half_lt_cut_fst (mem_outside_of_mem_windowOutside hx) hu
      rw [← cutPlane, ← hn] at h1
      exact h1.not_ge (mem_ball_zero_iff.1 (A.holes_subset t h)).le
  · rw [hn] at h
    exact h.not_ge hd

variable (A)

/-- The points of an arch that lie in the cut exterior. -/
theorem archMap_mem_cutExterior_iff {t : κ} {x : ℂ × ℝ} (hx : x ∈ archWindow) :
    A.archMap t x ∈ A.cutExterior ↔
      x ∈ windowOutside ∧ ¬(x.1 ∈ A.holes t ∧ 1 ≤ |x.2|) := by
  have hmid : A.archMap t x ∈ A.middle ↔ |x.2| < 1 := by
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨t, x, ⟨hx.1, h⟩, rfl⟩⟩
    obtain ⟨t', y, hy, e⟩ := mem_iUnion.1 h
    obtain ⟨-, rfl⟩ := A.injOn_arch t' t y ⟨hy.1, hy.2.le.trans one_le_two⟩ x hx
      (toSphereThree_injective e)
    exact hy.2
  have hcone : (A.archMap t x ∈ ⋃ (t') (b), A.openCone t' b) ↔ ∃ b, x ∈ openConeModel b := by
    refine ⟨fun h => ?_, fun ⟨b, h⟩ => mem_iUnion₂.2 ⟨t, b, x, h, rfl⟩⟩
    obtain ⟨t', b, y, hy, e⟩ := mem_iUnion₂.1 h
    obtain ⟨h1, h2⟩ := mem_openConeModel_iff.1 ⟨b, hy⟩
    obtain ⟨rfl, rfl⟩ := A.injOn_arch t' t y ⟨by linarith, by linarith⟩ x hx
      (toSphereThree_injective e)
    exact ⟨b, hy⟩
  rw [cutExterior, Set.mem_sdiff, mem_compl_iff, hcone, mem_openConeModel_iff, cutTubes,
      Set.mem_sdiff, hmid]
  refine and_congr ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩ (not_congr (and_congr ?_ not_lt))
  exact A.mem_strand_iff t x hx

variable {A}

/-- Off the open arches the cut exterior lies in the exterior of all tubes. -/
theorem notMem_openTubes_of_mem_cutExterior {q : SphereThree} (hq : q ∈ A.cutExterior)
    (hw : ∀ t, q ∉ A.archMap t '' {x | ‖x.1‖ < 2 ∧ |x.2| < 2}) :
    ¬∃ i, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube i p = q := by
  rintro ⟨i, ⟨b, e⟩, he, rfl⟩
  by_cases hi : i ∈ range A.ring
  · obtain ⟨t, rfl⟩ := hi
    refine hw t ⟨_, ⟨?_, ?_⟩, (A.ring_tube t b e he.le).symm⟩
    · have hre := abs_le.1 ((Complex.abs_re_le_norm e).trans he.le)
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    · rw [abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]
      linarith [(Complex.abs_im_le_norm e).trans he.le]
  · refine hq.2 ⟨⟨i, hi, (b, e), he, rfl⟩, fun hm => ?_⟩
    obtain ⟨t, x, hx, ex⟩ := mem_iUnion.1 hm
    refine hw t ⟨x, ⟨?_, hx.2.trans one_lt_two⟩, ex⟩
    have := (A.mem_strand_iff t x ⟨hx.1, hx.2.le.trans one_le_two⟩).1 ⟨i, hi, (b, e), he, ex.symm⟩
    linarith [mem_ball_zero_iff.1 (A.holes_subset t this)]

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] in
/-- At the edge of an arch the cut does nothing. -/
theorem windowMap_of_notMem_interior {t : κ} {x : ℂ × ℝ} (hx : x ∈ archWindow)
    (hb : ¬(‖x.1‖ < 2 ∧ |x.2| < 2)) : A.windowMap ψ σ t x = ψ (A.archMap t x) := by
  have hcut : cutPlane x = (‖x.1‖, x.2) := by
    rcases hx.1.lt_or_eq with h | h
    · exact ArchModel.cut_of_height_eq_two (le_antisymm hx.2 (not_lt.1 fun h' => hb ⟨h, h'⟩))
    · rw [cutPlane, h, ArchModel.cut_of_radius_eq_two]
  have hd : 1 / 3 ≤ ‖cutOffset x‖ := by
    rcases hx.1.lt_or_eq with h | h
    · have h2 : |x.2| = 2 := le_antisymm hx.2 (not_lt.1 fun h' => hb ⟨h, h'⟩)
      have := Complex.abs_im_le_norm (cutOffset x)
      simp only [cutOffset, hcut, h2] at this ⊢
      linarith
    · have := Complex.abs_re_le_norm (cutOffset x)
      simp only [cutOffset, hcut, h] at this ⊢
      norm_num at this
      linarith
  rw [windowMap, if_pos hd]
  refine congrArg (fun y => ψ (A.archMap t y))
    (Prod.ext ?_ (show (cutPlane x).2 = x.2 from congrArg Prod.snd hcut))
  show ((cutPlane x).1 : ℂ) * _ = _
  rw [hcut]
  by_cases h : x.1 = 0
  · simp [h]
  · field_simp [show (‖x.1‖ : ℂ) ≠ 0 by simpa using h]

open Classical in
/-- The cut map: the identity off the arches, the cut in each arch. -/
def cutMap (A : ArchSystem L κ) (ψ : SphereThree → M) (σ : Fin L.numComponents → ℝ × ℂ → M)
    (q : SphereThree) : M :=
  if h : ∃ t, ∃ x ∈ archWindow, A.archMap t x = q then
    A.windowMap ψ σ h.choose h.choose_spec.choose
  else ψ q

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] in
theorem cutMap_archMap {t : κ} {x : ℂ × ℝ} (hx : x ∈ archWindow) :
    A.cutMap ψ σ (A.archMap t x) = A.windowMap ψ σ t x := by
  have h : ∃ t', ∃ y ∈ archWindow, A.archMap t' y = A.archMap t x := ⟨t, x, hx, rfl⟩
  rw [cutMap, dif_pos h]
  obtain ⟨hy, e⟩ := h.choose_spec.choose_spec
  obtain ⟨e₁, e₂⟩ := A.injOn_arch _ t _ hy x hx (toSphereThree_injective e)
  rw [e₂]
  congr

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] in
theorem cutMap_of_notMem {q : SphereThree}
    (h : ∀ t, q ∉ A.archMap t '' {x | ‖x.1‖ < 2 ∧ |x.2| < 2}) : A.cutMap ψ σ q = ψ q := by
  by_cases hq : ∃ t, ∃ x ∈ archWindow, A.archMap t x = q
  · obtain ⟨t, x, hx, rfl⟩ := hq
    rw [cutMap_archMap hx, windowMap_of_notMem_interior hx fun hb => h t ⟨x, hb, rfl⟩]
  · rw [cutMap, dif_neg hq]

/-- The cut is continuous on an arch less cones and cut strands. -/
theorem continuousOn_windowMap (g : L.IsSurgeryGluing o A.tube ψ σ) (t : κ) :
    ContinuousOn (A.windowMap ψ σ t)
      {x | x ∈ windowOutside ∧ ¬(x.1 ∈ A.holes t ∧ 1 ≤ |x.2|)} := by
  set S := {x : ℂ × ℝ | x ∈ windowOutside ∧ ¬(x.1 ∈ A.holes t ∧ 1 ≤ |x.2|)}
  have hSsub : S ⊆ windowOutside := fun x hx => hx.1
  have hoff : ContinuousOn cutOffset S := continuousOn_cutOffset.mono hSsub
  have hnorm : ContinuousOn (fun x => ‖cutOffset x‖) S := hoff.norm
  have hP : ContinuousOn cutPoint (S ∩ {x | 1 / 3 ≤ ‖cutOffset x‖}) := by
    refine ContinuousOn.prodMk (continuousOn_mul_direction ?_ fun x hx h0 => ?_) ?_
    · exact (continuous_fst.comp_continuousOn continuousOn_cutPlane).mono fun x hx => hSsub hx.1
    · refine (cutPlane_of_fst_eq_zero (hSsub hx.1) h0).resolve_right fun e => ?_
      have := hx.2
      simp only [mem_ofPred_eq, e] at this
      norm_num at this
    · exact (continuous_snd.comp_continuousOn continuousOn_cutPlane).mono fun x hx => hSsub hx.1
  have h1 : ContinuousOn (fun x => ψ (A.archMap t (cutPoint x)))
      (S ∩ {x | 1 / 3 ≤ ‖cutOffset x‖}) := by
    intro x hx
    have hq : A.archMap t (cutPoint x) ∉ L.sphereImage :=
      notMem_sphereImage g.tubes (cutPoint_notMem_openTubes (hSsub hx.1) hx.1.2 hx.2)
    have hc : Continuous (A.archMap t) :=
      continuous_toSphereThree.comp (A.isOpenEmbedding_arch t).continuous
    exact ContinuousAt.comp_continuousWithinAt (f := fun y => A.archMap t (cutPoint y))
      (g.exterior_localDiffeomorph _ hq).contMDiffAt.continuousAt
      (hc.continuousAt.comp_continuousWithinAt (hP x hx))
  have h2 : ContinuousOn (fun x => onSolidTorus (σ (A.ring t))
      (direction (cutOffset x), ((6 * ‖cutOffset x‖ - 1 : ℝ) : ℂ) * (x.1 / (‖x.1‖ : ℂ))))
      (S ∩ {x | ‖cutOffset x‖ ≤ 1 / 3}) := by
    refine (continuous_onSolidTorus (g.solid_periodic _) (continuous_iff_continuousAt.2 fun p =>
      (g.solid_localDiffeomorph _ p).contMDiffAt.continuousAt)).comp_continuousOn
          (ContinuousOn.prodMk
      (continuousOn_direction.comp (hoff.mono inter_subset_left) fun x hx => ?_)
      (continuousOn_mul_direction
        (((hnorm.mono inter_subset_left).const_mul 6).sub continuousOn_const) fun x hx h0 => ?_))
    · exact norm_ne_zero_iff.1 (by linarith [one_sixth_le_norm_cutOffset (hSsub hx.1)])
    · rcases cutPlane_of_fst_eq_zero (hSsub hx.1) h0 with e | e
      · have := Complex.abs_re_le_norm (cutOffset x)
        have h3 : ‖cutOffset x‖ ≤ 1 / 3 := hx.2
        simp only [cutOffset, e, zero_sub, abs_neg, abs_one] at this h3
        linarith
      · rw [e]; norm_num
  rw [continuousOn_iff_continuous_domRestrict] at hnorm ⊢
  refine continuous_if_le continuous_const hnorm ?_ ?_ fun x hx => ?_
  · exact h1.comp continuous_subtype_val.continuousOn fun x hx => ⟨x.2, hx⟩
  · exact h2.comp continuous_subtype_val.continuousOn fun x hx => ⟨x.2, hx⟩
  · exact ((if_pos hx.le).symm.trans (windowMap_of_le g (hSsub x.2) hx.ge) :)

/-- In an arch the cut meets the exterior only in the part carried by the cut point. -/
theorem windowMap_eq_exterior_iff (g : L.IsSurgeryGluing o A.tube ψ σ) {t : κ} {x : ℂ × ℝ}
    (hx : x ∈ windowOutside) (hh : ¬(x.1 ∈ A.holes t ∧ 1 ≤ |x.2|)) {q : SphereThree}
    (hq : ¬∃ i, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube i p = q) :
    A.windowMap ψ σ t x = ψ q ↔ 1 / 3 ≤ ‖cutOffset x‖ ∧ A.archMap t (cutPoint x) = q := by
  have hL : ∀ {q}, (¬∃ i, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube i p = q) →
      q ∉ L.sphereImage := fun hn => notMem_sphereImage g.tubes hn
  by_cases hd : 1 / 3 ≤ ‖cutOffset x‖
  · rw [windowMap, if_pos hd]
    exact ⟨fun e => ⟨hd, g.exterior_injective (hL (cutPoint_notMem_openTubes hx hh hd)) (hL hq) e⟩,
      fun e => by rw [e.2]⟩
  · rw [windowMap, if_neg hd]
    refine ⟨fun e => absurd e (A.onSolidTorus_ne g ?_ hq), fun e => absurd e.1 hd⟩
    show ‖_ * _‖ < 1
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [one_sixth_le_norm_cutOffset hx])]
    nlinarith [div_self_le_one ‖x.1‖, norm_nonneg x.1, one_sixth_le_norm_cutOffset hx]

/-- Points of one arch with one image are equal or reflected points of its cones. -/
theorem eq_or_reflection {x x' : ℂ × ℝ} (hx : x ∈ windowOutside) (hx' : x' ∈ windowOutside)
    (e : cutPlane x = cutPlane x') {f : ℂ × ℝ → ℝ} (hf : f x = f x') (hf0 : x.1 ≠ 0 → f x ≠ 0)
    (hw : (f x : ℂ) * (x.1 / (‖x.1‖ : ℂ)) = (f x' : ℂ) * (x'.1 / (‖x'.1‖ : ℂ))) :
    x = x' ∨ ∃ b, x ∈ coneBoundaryModel b ∧ x' = archReflection x := by
  have h := (ArchModel.cut_eq_iff (mem_outside_of_mem_windowOutside hx)
    (mem_outside_of_mem_windowOutside hx')).1 e
  have hr : ‖x'.1‖ = ‖x.1‖ := by
    rcases h with h | ⟨h, -⟩
    · exact (congrArg Prod.fst h).symm
    · exact congrArg Prod.fst h
  have hz : x.1 = x'.1 := by
    by_cases h0 : x.1 = 0
    · rw [h0, norm_zero, norm_eq_zero] at hr
      rw [h0, hr]
    · rw [← hf, hr] at hw
      have := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hf0 h0)) hw
      rwa [div_left_inj' (by simpa using h0)] at this
  rcases h with h | ⟨h, hu, hcone, hbd⟩
  · exact .inl (Prod.ext hz (congrArg Prod.snd h :))
  · refine .inr ⟨decide (0 ≤ x.2), ?_, Prod.ext hz.symm (congrArg Prod.snd h :)⟩
    have hs : sideSign (decide (0 ≤ x.2)) * x.2 = |x.2| := by
      rcases le_or_gt 0 x.2 with h0 | h0
      · simp [sideSign, h0, abs_of_nonneg h0]
      · simp [sideSign, h0.not_ge, abs_of_neg h0]
    show _ ∧ _ ∧ _
    rw [hs]
    exact ⟨hcone, hu.2, hbd⟩

/-- Points of two arches with one image are equal or reflected points of the cones of one. -/
theorem windowMap_eq_iff (g : L.IsSurgeryGluing o A.tube ψ σ) {t t' : κ} {x x' : ℂ × ℝ}
    (hx : x ∈ windowOutside) (hh : ¬(x.1 ∈ A.holes t ∧ 1 ≤ |x.2|)) (hx' : x' ∈ windowOutside)
    (hh' : ¬(x'.1 ∈ A.holes t' ∧ 1 ≤ |x'.2|)) :
    A.windowMap ψ σ t x = A.windowMap ψ σ t' x' ↔
      t = t' ∧ (x = x' ∨ ∃ b, x ∈ coneBoundaryModel b ∧ x' = archReflection x) := by
  constructor
  · intro e
    by_cases hd : 1 / 3 ≤ ‖cutOffset x'‖
    · rw [show A.windowMap ψ σ t' x' = ψ (A.archMap t' (cutPoint x')) from if_pos hd,
        windowMap_eq_exterior_iff g hx hh (cutPoint_notMem_openTubes hx' hh' hd)] at e
      obtain ⟨rfl, he⟩ := A.injOn_arch t t' _ (cutPoint_mem_archWindow hx) _
        (cutPoint_mem_archWindow hx') (toSphereThree_injective e.2)
      refine ⟨rfl, eq_or_reflection hx hx' ?_ (f := fun y => (cutPlane y).1) ?_ (fun h0 h => ?_)
        (congrArg Prod.fst he)⟩
      all_goals
        have h1 := (norm_fst_cutPoint hx).resolve_right fun h1 => by
          have := e.1
          rw [h1] at this
          norm_num at this
        have h2 := (norm_fst_cutPoint hx').resolve_right fun h2 => by
          rw [h2] at hd
          norm_num at hd
      · exact Prod.ext (by rw [← h1, ← h2, he]) (congrArg Prod.snd he :)
      · show (cutPlane x).1 = (cutPlane x').1
        rw [← h1, ← h2, he]
      · rcases le_or_gt 1 |x.2| with hu | hu
        · rw [cutPlane, ArchModel.cut_fst hu, norm_eq_zero] at h
          exact h0 h
        · have := ArchModel.half_lt_cut_fst (mem_outside_of_mem_windowOutside hx) hu
          rw [← cutPlane, h] at this
          norm_num at this
    · have hd0 : ¬1 / 3 ≤ ‖cutOffset x‖ := fun h => by
        rw [show A.windowMap ψ σ t x = ψ (A.archMap t (cutPoint x)) from if_pos h, eq_comm,
          windowMap_eq_exterior_iff g hx' hh' (cutPoint_notMem_openTubes hx hh h)] at e
        exact hd e.1
      rw [windowMap, if_neg hd0, windowMap, if_neg hd] at e
      obtain ⟨hi, ha, hz⟩ := g.onSolidTorus_injective e
      obtain rfl := A.injective_ring hi
      have hnorm : ∀ y ∈ windowOutside, ¬1 / 3 ≤ ‖cutOffset y‖ →
          ‖((6 * ‖cutOffset y‖ - 1 : ℝ) : ℂ) * (y.1 / (‖y.1‖ : ℂ))‖ = 6 * ‖cutOffset y‖ - 1 := by
        intro y hy hyd
        have h6 := one_sixth_le_norm_cutOffset hy
        by_cases h0 : y.1 = 0
        · rcases cutPlane_of_fst_eq_zero hy h0 with h | h
          · have := Complex.abs_re_le_norm (cutOffset y)
            simp only [cutOffset, h, zero_sub, abs_neg, abs_one] at this hyd ⊢
            linarith
          · rw [h]; norm_num
        · rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
            div_self (norm_ne_zero_iff.2 h0), mul_one, Real.norm_eq_abs,
            abs_of_nonneg (by linarith)]
      have hdd := congrArg norm hz
      rw [hnorm x hx hd0, hnorm x' hx' hd] at hdd
      have hne : ∀ {y}, y ∈ windowOutside → cutOffset y ≠ 0 := fun {y} hy =>
        norm_ne_zero_iff.1 (by linarith [one_sixth_le_norm_cutOffset hy])
      have hoff : cutOffset x = cutOffset x' := by
        have h1 := congrArg (fun a : Circle => (a : ℂ)) ha
        simp only [coe_direction_eq_div (hne hx), coe_direction_eq_div (hne hx')] at h1
        rw [show ‖cutOffset x‖ = ‖cutOffset x'‖ by linarith] at h1
        rwa [div_left_inj' (by simpa using hne hx')] at h1
      refine ⟨rfl, eq_or_reflection hx hx' ?_ (f := fun y => 6 * ‖cutOffset y‖ - 1) hdd
        (fun h0 h => ?_) hz⟩
      · have h1 := congrArg Complex.re hoff
        have h2 := congrArg Complex.im hoff
        simp only [cutOffset] at h1 h2
        exact Prod.ext (by linarith) h2
      · exact h0 (eq_zero_of_norm_cutOffset hx (by linarith))
  · rintro ⟨rfl, rfl | ⟨b, hb, rfl⟩⟩
    · rfl
    obtain ⟨-, hu, hr, hc⟩ := coneBoundaryModel_subset hb
    have hcut : cutPlane (archReflection x) = cutPlane x :=
      ((ArchModel.cut_eq_iff (mem_outside_of_mem_windowOutside hx)
        (mem_outside_of_mem_windowOutside hx')).2 (.inr ⟨rfl, hu, hr, hc⟩)).symm
    have hoff : cutOffset (archReflection x) = cutOffset x := by rw [cutOffset, hcut]; rfl
    have hpt : cutPoint (archReflection x) = cutPoint x := by
      rw [cutPoint, hcut]; rfl
    simp only [windowMap, hoff, hpt]
    rfl

/-- A point of the cut exterior is one of an arch, or one off the arches where nothing changes. -/
theorem cases_of_mem_cutExterior (A : ArchSystem L κ) {q : SphereThree} (hq : q ∈ A.cutExterior) :
    (∃ t, ∃ x, x ∈ windowOutside ∧ ¬(x.1 ∈ A.holes t ∧ 1 ≤ |x.2|) ∧ A.archMap t x = q) ∨
      ((∀ t, q ∉ A.archMap t '' archWindow) ∧
        ¬∃ i, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube i p = q) := by
  by_cases h : ∃ t, q ∈ A.archMap t '' archWindow
  · obtain ⟨t, x, hx, rfl⟩ := h
    exact .inl ⟨t, x, ((A.archMap_mem_cutExterior_iff hx).1 hq).1,
      ((A.archMap_mem_cutExterior_iff hx).1 hq).2, rfl⟩
  · push Not at h
    exact .inr ⟨h, notMem_openTubes_of_mem_cutExterior hq fun t ⟨x, hx, e⟩ =>
      h t ⟨x, ⟨hx.1.le, hx.2.le⟩, e⟩⟩

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] in
theorem cutMap_of_notMem_window (A : ArchSystem L κ) {q : SphereThree}
    (h : ∀ t, q ∉ A.archMap t '' archWindow) : A.cutMap ψ σ q = ψ q :=
  cutMap_of_notMem fun t ⟨x, hx, e⟩ => h t ⟨x, ⟨hx.1.le, hx.2.le⟩, e⟩

/-- The cut map is continuous on the cut exterior. -/
theorem continuousOn_cutMap [T2Space M] [Finite κ] (g : L.IsSurgeryGluing o A.tube ψ σ) :
    ContinuousOn (A.cutMap ψ σ) A.cutExterior := by
  have hopen : ∀ t, IsOpen (A.archMap t '' {x | ‖x.1‖ < 2 ∧ |x.2| < 2}) := fun t =>
    ((isOpenEmbedding_toSphereThree.comp (A.isOpenEmbedding_arch t)).isOpenMap _
      ((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)))
  have hemb : ∀ t, IsEmbedding (A.archMap t) := fun t =>
    (isOpenEmbedding_toSphereThree.comp (A.isOpenEmbedding_arch t)).isEmbedding
  have hclosed : ∀ t, IsClosed (A.archMap t '' archWindow) := fun t => by
    refine ((IsCompact.image ?_ (hemb t).continuous)).isClosed
    exact (((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
      ).of_isClosed_subset ((isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const))
      fun x hx => ⟨mem_closedBall_zero_iff.2 hx.1, abs_le.1 hx.2⟩)
  let S : Option κ → Set SphereThree := fun i =>
    i.elim (⋃ t, A.archMap t '' {x | ‖x.1‖ < 2 ∧ |x.2| < 2})ᶜ fun t => A.archMap t '' archWindow
  have hS : ∀ i, IsClosed (S i) := fun
    | none => (isOpen_iUnion hopen).isClosed_compl
    | some t => hclosed t
  have hcont : ∀ i, ContinuousOn (A.cutMap ψ σ) (A.cutExterior ∩ S i) := fun
    | none => fun q ⟨hq, hw⟩ => by
      simp only [S, Option.elim_none, mem_compl_iff, mem_iUnion, not_exists] at hw
      have hL : q ∉ L.sphereImage :=
        notMem_sphereImage g.tubes (notMem_openTubes_of_mem_cutExterior hq hw)
      refine ((g.exterior_localDiffeomorph q hL).contMDiffAt.continuousAt.continuousWithinAt).congr
        (fun p hp => cutMap_of_notMem ?_) (cutMap_of_notMem hw)
      simpa [S] using hp.2
    | some t => by
      have hsub : A.cutExterior ∩ S (some t) ⊆ A.archMap t '' {x | x ∈ windowOutside ∧
          ¬(x.1 ∈ A.holes t ∧ 1 ≤ |x.2|)} := by
        rintro _ ⟨hq, x, hx, rfl⟩
        exact ⟨x, (A.archMap_mem_cutExterior_iff hx).1 hq, rfl⟩
      refine ContinuousOn.mono ?_ hsub
      intro q hq
      obtain ⟨x, hx, rfl⟩ := hq
      rw [ContinuousWithinAt, ← (hemb t).map_nhdsWithin_eq, Filter.tendsto_map'_iff,
        cutMap_archMap hx.1.1]
      exact ((continuousOn_windowMap g t x hx).congr (fun y hy => cutMap_archMap hy.1.1)
        (cutMap_archMap hx.1.1) :).tendsto.trans (by rw [cutMap_archMap hx.1.1])
  have hcov : A.cutExterior ⊆ ⋃ i, A.cutExterior ∩ S i := fun q hq => by
    by_cases h : ∃ t, q ∈ A.archMap t '' archWindow
    · obtain ⟨t, h⟩ := h
      exact mem_iUnion.2 ⟨some t, hq, h⟩
    · refine mem_iUnion.2 ⟨none, hq, ?_⟩
      simp only [S, Option.elim_none, mem_compl_iff, mem_iUnion, not_exists]
      exact fun t ⟨x, hx, e⟩ => h ⟨t, x, ⟨hx.1.le, hx.2.le⟩, e⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (locallyFinite_of_finite fun i => (Subtype.val : A.cutExterior → _) ⁻¹' S i).continuous
    (iUnion_eq_univ_iff.2 fun q => ?_) (fun i => (hS i).preimage continuous_subtype_val) fun i => ?_
  · obtain ⟨i, -, h⟩ := mem_iUnion.1 (hcov q.2)
    exact ⟨i, h⟩
  · exact (hcont i).comp continuous_subtype_val.continuousOn fun q hq => ⟨q.2, hq⟩

/-- **Surgery on the meridians cuts the arches.** The sphere less cones and cut strands maps onto
the exterior of the tubes and the new tori of the meridians, identifying only reflected points of
the cones. Boundary points of the cut strands keep their meridional angle. -/
theorem exists_cutMap [T2Space M] [Finite κ] (g : L.IsSurgeryGluing o A.tube ψ σ) :
    ∃ χ : SphereThree → M, ContinuousOn χ A.cutExterior ∧
      χ '' A.cutExterior =
        ψ '' (⋃ i, sphereTube A.tube i '' {p | ‖p.2‖ < 1})ᶜ ∪
          ⋃ t, onSolidTorus (σ (A.ring t)) '' {p | ‖p.2‖ ≤ 1} ∧
      (∀ q ∈ A.cutExterior, ∀ q' ∈ A.cutExterior, χ q = χ q' ↔ q = q' ∨
        ∃ t b, ∃ x ∈ coneBoundaryModel b, q = A.archMap t x ∧
          q' = A.archMap t (archReflection x)) ∧
      ∀ j ∉ range A.ring, ∀ q ∈ A.cutExterior, ∀ b a : Circle,
        q = sphereTube A.tube j (b, (a : ℂ)) → q ∉ A.middle →
          ∃ b' : Circle, χ q = ψ (sphereTube A.tube j (b', (a : ℂ))) := by
  have hout : ∀ q, q ∈ (⋃ i, sphereTube A.tube i '' {p | ‖p.2‖ < 1})ᶜ ↔
      ¬∃ i, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube i p = q := fun q => by
    simp only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq]
  have hcase := fun q hq => cases_of_mem_cutExterior A (q := q) hq
  have hwin : ∀ {t x}, x ∈ windowOutside → A.cutMap ψ σ (A.archMap t x) = A.windowMap ψ σ t x :=
    fun hx => cutMap_archMap hx.1
  refine ⟨A.cutMap ψ σ, continuousOn_cutMap g, Subset.antisymm ?_ ?_, fun q hq q' hq' => ?_,
    fun j hj q hq => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rcases hcase q hq with ⟨t, x, hx, hh, rfl⟩ | ⟨hw, hn⟩
    · rw [hwin hx, windowMap]
      split_ifs with hd
      · exact .inl ⟨_, (hout _).2 (cutPoint_notMem_openTubes hx hh hd), rfl⟩
      · refine .inr (mem_iUnion.2 ⟨t, _, ?_, rfl⟩)
        show ‖_ * _‖ ≤ 1
        rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [one_sixth_le_norm_cutOffset hx])]
        nlinarith [div_self_le_one ‖x.1‖, norm_nonneg x.1, one_sixth_le_norm_cutOffset hx]
    · exact .inl ⟨q, (hout q).2 hn, (cutMap_of_notMem_window A hw).symm⟩
  · rintro _ (⟨q, hq, rfl⟩ | h)
    · rw [hout] at hq
      by_cases hw : ∃ t, q ∈ A.archMap t '' archWindow
      · obtain ⟨t, y, hy, rfl⟩ := hw
        rw [A.archMap_mem_openTubes_iff hy] at hq
        push Not at hq
        obtain ⟨hyh, hyd⟩ := hq
        have hy6 : (1 / 6 : ℝ) ^ 2 ≤ (‖y.1‖ - 1) ^ 2 + y.2 ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num) hyd 2
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
          nlinarith
        obtain ⟨⟨r, u⟩, hp, hpe⟩ := ArchModel.exists_cut_eq (q := (‖y.1‖, y.2))
          ⟨norm_nonneg _, hy.1⟩ hy.2 hy6
        have hr0 : 0 ≤ r := hp.1.1
        set x : ℂ × ℝ := ((r : ℂ) * (direction y.1 : ℂ), u) with hxdef
        have hxn : ‖x.1‖ = r := by simp [x, Circle.norm_coe, abs_of_nonneg hr0]
        have hxw : x ∈ windowOutside := by
          refine ⟨⟨hxn.trans_le hp.1.2, hp.2.1⟩, ?_⟩
          rw [hxn]; exact hp.2.2
        have hplane : cutPlane x = (‖y.1‖, y.2) := by rw [cutPlane, hxn]; exact hpe
        have hd : 1 / 3 ≤ ‖cutOffset x‖ := by rw [cutOffset, hplane]; exact hyd
        have hpoint : cutPoint x = y := by
          refine Prod.ext ?_ (show (cutPlane x).2 = _ by rw [hplane])
          show ((cutPlane x).1 : ℂ) * _ = _
          rw [hplane]
          by_cases h0 : y.1 = 0
          · simp [h0]
          have hr : r ≠ 0 := fun h => by
            rcases cutPlane_of_fst_eq_zero hxw (by simp [x, h]) with e | e
            · rw [hplane] at e; exact h0 (norm_eq_zero.1 e)
            · rw [e] at hd; norm_num at hd
          have hc : x.1 / (‖x.1‖ : ℂ) = direction y.1 := by
            rw [hxn]; simp [x, hr]
          rw [hc, coe_direction_eq_div h0]
          field_simp [show (‖y.1‖ : ℂ) ≠ 0 by simpa using h0]
        have hh : ¬(x.1 ∈ A.holes t ∧ 1 ≤ |x.2|) := fun h =>
          hyh (by rw [← hpoint, fst_cutPoint_of_one_le h.2]; exact h.1)
        refine ⟨A.archMap t x, (A.archMap_mem_cutExterior_iff hxw.1).2 ⟨hxw, hh⟩, ?_⟩
        rw [hwin hxw, windowMap, if_pos hd, hpoint]
      · push Not at hw
        refine ⟨q, ⟨fun h => ?_, fun h => ?_⟩, cutMap_of_notMem_window A hw⟩
        · obtain ⟨t, b, x, hx, e⟩ := mem_iUnion₂.1 h
          obtain ⟨h1, h2⟩ := mem_openConeModel_iff.1 ⟨b, hx⟩
          exact hw t ⟨x, ⟨by linarith, by linarith⟩, e⟩
        · obtain ⟨i, -, p, hp, e⟩ := h.1
          exact hq ⟨i, p, hp, e⟩
    · obtain ⟨t, ⟨a, z⟩, hz, rfl⟩ := mem_iUnion.1 h
      replace hz : ‖z‖ ≤ 1 := hz
      set d := (‖z‖ + 1) / 6 with hd
      have hd6 : 1 / 6 ≤ d := by linarith [norm_nonneg z]
      have hd3 : d ≤ 1 / 3 := by linarith
      have hre := abs_le.1 (((Complex.abs_re_le_norm (a : ℂ))).trans (Circle.norm_coe a).le)
      have him := (Complex.abs_im_le_norm (a : ℂ)).trans (Circle.norm_coe a).le
      have hsq : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq (a : ℂ)
        rw [Circle.norm_coe, Complex.normSq_apply] at this
        linarith
      obtain ⟨⟨r, u⟩, hp, hpe⟩ := ArchModel.exists_cut_eq
        (q := (1 + d * (a : ℂ).re, d * (a : ℂ).im))
        ⟨by nlinarith, by nlinarith⟩
            (by rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ d)]; nlinarith)
        (by
          have : (d * (a : ℂ).re) ^ 2 + (d * (a : ℂ).im) ^ 2 = d ^ 2 := by
            linear_combination d ^ 2 * hsq
          have h36 := pow_le_pow_left₀ (by norm_num) hd6 2
          simp only [add_sub_cancel_left]
          linarith)
      have hr0 : 0 ≤ r := hp.1.1
      set x : ℂ × ℝ := ((r : ℂ) * (direction z : ℂ), u) with hxdef
      have hxn : ‖x.1‖ = r := by simp [x, Circle.norm_coe, abs_of_nonneg hr0]
      have hxw : x ∈ windowOutside := by
        refine ⟨⟨hxn.trans_le hp.1.2, hp.2.1⟩, ?_⟩
        rw [hxn]; exact hp.2.2
      have hplane : cutPlane x = (1 + d * (a : ℂ).re, d * (a : ℂ).im) := by
        rw [cutPlane, hxn]; exact hpe
      have hoff : cutOffset x = (d : ℂ) * a := by
        rw [cutOffset, hplane]; apply Complex.ext <;> simp
      have hdx : ‖cutOffset x‖ = d := by
        rw [hoff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (by linarith)]
      have hh : ¬(x.1 ∈ A.holes t ∧ 1 ≤ |x.2|) := fun h => by
        have h1 := congrArg Prod.fst hplane
        rw [cutPlane, ArchModel.cut_fst h.2] at h1
        have h2 := mem_ball_zero_iff.1 (A.holes_subset t h.1)
        simp only at h1
        nlinarith
      refine ⟨A.archMap t x, (A.archMap_mem_cutExterior_iff hxw.1).2 ⟨hxw, hh⟩, ?_⟩
      rw [hwin hxw, windowMap_of_le g hxw (hdx.trans_le hd3), hdx, hoff,
        direction_mul (by linarith) a]
      refine congrArg (fun w => onSolidTorus (σ (A.ring t)) (a, w)) ?_
      rw [show 6 * d - 1 = ‖z‖ by rw [hd]; ring]
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      have hr : r ≠ 0 := fun h => by
        rcases cutPlane_of_fst_eq_zero hxw (by simp [x, h]) with e | e
        · rw [hplane] at e; simp only at e; nlinarith
        · rw [hdx, hd] at e
          exact hz0 (norm_eq_zero.1 (by linarith))
      rw [show x.1 / (‖x.1‖ : ℂ) = direction z by rw [hxn]; simp [x, hr], coe_direction_eq_div hz0]
      field_simp [show (‖z‖ : ℂ) ≠ 0 by simpa using hz0]
  · rcases hcase q hq with ⟨t, x, hx, hh, rfl⟩ | ⟨hw, hn⟩
    · rcases hcase q' hq' with ⟨t', x', hx', hh', rfl⟩ | ⟨hw', hn'⟩
      · rw [hwin hx, hwin hx', windowMap_eq_iff g hx hh hx' hh']
        constructor
        · rintro ⟨rfl, rfl | ⟨b, hb, rfl⟩⟩
          · exact .inl rfl
          · exact .inr ⟨t, b, x, hb, rfl, rfl⟩
        · rintro (e | ⟨t₁, b, y, hy, e, e'⟩)
          · obtain ⟨rfl, rfl⟩ := A.injOn_arch _ _ _ hx.1 _ hx'.1 (toSphereThree_injective e)
            exact ⟨rfl, .inl rfl⟩
          · have hyw := (coneBoundaryModel_subset hy).1
            obtain ⟨rfl, rfl⟩ := A.injOn_arch _ _ _ hx.1 _ hyw.1 (toSphereThree_injective e)
            obtain ⟨rfl, rfl⟩ := A.injOn_arch _ _ _ hx'.1 _
              (archReflection_mem_windowOutside hyw).1 (toSphereThree_injective e')
            exact ⟨rfl, .inr ⟨b, hy, rfl⟩⟩
      · rw [hwin hx, cutMap_of_notMem_window A hw', windowMap_eq_exterior_iff g hx hh hn']
        refine ⟨fun e => absurd ⟨_, cutPoint_mem_archWindow hx, e.2⟩ (hw' t), ?_⟩
        rintro (e | ⟨t₁, b, y, hy, -, e'⟩)
        · exact absurd ⟨x, hx.1, e⟩ (hw' t)
        · exact absurd ⟨_, (archReflection_mem_windowOutside (coneBoundaryModel_subset hy).1).1,
            e'.symm⟩ (hw' t₁)
    · rw [cutMap_of_notMem_window A hw]
      rcases hcase q' hq' with ⟨t', x', hx', hh', rfl⟩ | ⟨hw', hn'⟩
      · rw [hwin hx', eq_comm, windowMap_eq_exterior_iff g hx' hh' hn]
        refine ⟨fun e => absurd ⟨_, cutPoint_mem_archWindow hx', e.2⟩ (hw t'), ?_⟩
        rintro (e | ⟨t₁, b, y, hy, e, -⟩)
        · exact absurd ⟨x', hx'.1, e.symm⟩ (hw t')
        · exact absurd ⟨y, (coneBoundaryModel_subset hy).1.1, e.symm⟩ (hw t₁)
      · rw [cutMap_of_notMem_window A hw']
        refine ⟨fun e => .inl (g.exterior_injective (notMem_sphereImage g.tubes hn)
          (notMem_sphereImage g.tubes hn') e), ?_⟩
        rintro (rfl | ⟨t₁, b, y, hy, e, -⟩)
        · rfl
        · exact absurd ⟨y, (coneBoundaryModel_subset hy).1.1, e.symm⟩ (hw t₁)
  · intro b a e hm
    rcases hcase q hq with ⟨t, x, hx, hh, rfl⟩ | ⟨hw, -⟩
    · have hu : 1 ≤ |x.2| := not_lt.1 fun h => hm (mem_iUnion.2 ⟨t, x, ⟨hx.1.1, h⟩, rfl⟩)
      obtain ⟨hz, hvert⟩ := A.mem_strandBoundary t x hx.1 j hj b a e.symm
      obtain ⟨b', hb'⟩ := hvert (cutPlane x).2
        (ArchModel.cut_mem (mem_outside_of_mem_windowOutside hx)).2.1
      refine ⟨b', ?_⟩
      have h1 : (cutPlane x).1 = ‖x.1‖ := ArchModel.cut_fst hu
      have hd : 1 / 3 ≤ ‖cutOffset x‖ := by
        have := Complex.abs_re_le_norm (cutOffset x)
        simp only [cutOffset, h1] at this ⊢
        linarith [neg_le_abs (‖x.1‖ - 1)]
      rw [hwin hx, windowMap, if_pos hd, hb']
      exact congrArg (fun y => ψ (A.archMap t y)) (Prod.ext (fst_cutPoint_of_one_le hu) rfl)
    · exact ⟨b, by rw [cutMap_of_notMem_window A hw, e]⟩

end ArchSystem

end Canon.CraneYetter

end
