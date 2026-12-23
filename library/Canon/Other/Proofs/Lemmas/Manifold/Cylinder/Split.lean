import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.CollarComplementGroup
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Shear
import Canon.Other.Proofs.Lemmas.Topology.Plane.BandStraightening

/-!
# Essential circles in the cylinder are levels

An embedded circle in a band of the cylinder that is not null-homotopic is the image of a level
under a shear of the band: in polar coordinates the band is a round annulus, the circle bounds an
annulus with either edge by `Canon.exists_jordan_disc_or_annulus`, and the two annuli fill the
band by the uniqueness of the disc that a Jordan curve bounds.
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon

/-- Polar coordinates undo the direction and the logarithm of the modulus. -/
lemma expPolarPoint_circleDir {z : ℂ} (hz : z ≠ 0) :
    expPolarPoint (circleDir z, Real.log ‖z‖) = z := by
  rw [expPolarPoint, Real.exp_log (norm_pos_iff.2 hz), Complex.real_smul, norm_mul_circleDir]

/-- The direction of a point in polar coordinates. -/
lemma circleDir_expPolarPoint (x : Circle × ℝ) : circleDir (expPolarPoint x) = x.1 := by
  rw [expPolarPoint, Complex.real_smul, circleDir_mul (Real.exp_pos _)]

lemma continuousOn_circleDir : ContinuousOn circleDir {z : ℂ | z ≠ 0} :=
  fun _ hz => (continuousAt_circleDir hz).continuousWithinAt

lemma continuousOn_ringFlip : ContinuousOn ringFlip {z : ℂ | z ≠ 0} := fun z hz => by
  have := norm_pos_iff.2 hz
  unfold ringFlip
  exact ((continuousAt_const.div (continuous_norm.continuousAt.pow 2)
    (pow_ne_zero 2 this.ne')).smul continuousAt_id).continuousWithinAt

/-- A Jordan curve in the open annulus `1 < ‖z‖ < 2` that bounds no disc avoiding the origin
bounds, with either edge, an annulus inside. -/
theorem exists_two_annuli {γ : Circle → ℂ} (hγc : Continuous γ) (hγi : Injective γ)
    (hγR : ∀ u, 1 < ‖γ u‖ ∧ ‖γ u‖ < 2)
    (hdisc : ∀ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) → InjOn F (closedBall 0 1) →
      F '' sphere 0 1 = range γ → (∀ x ∈ closedBall (0 : ℂ) 1, F x ≠ 0) → False) :
    ∃ A B : Circle × I → ℂ, (Continuous A ∧ Injective A ∧ (∀ u : Circle, A (u, 0) = u) ∧
        (range fun u => A (u, 1)) = range γ ∧ ∀ x, 1 ≤ ‖A x‖ ∧ ‖A x‖ < 2) ∧
      Continuous B ∧ Injective B ∧ (∀ u : Circle, B (u, 0) = (2 : ℝ) • (u : ℂ)) ∧
        (range fun u => B (u, 1)) = range γ ∧ ∀ x, 1 < ‖B x‖ ∧ ‖B x‖ ≤ 2 := by
  obtain ⟨F, hFc, hFi, hFs, hF⟩ | ⟨A, hAc, hAi, hA0, hA1, hAn⟩ :=
    exists_jordan_disc_or_annulus hγc hγi hγR
  · exact (hdisc F hFc hFi hFs fun x hx h => by
      have := (hF x hx).1
      rw [h, norm_zero] at this
      linarith).elim
  have hγ0 : ∀ u, γ u ≠ 0 := fun u h => by
    have := (hγR u).1
    rw [h, norm_zero] at this
    linarith
  have hflip : ∀ {z : ℂ}, z ≠ 0 → ringFlip z ≠ 0 := fun {z} hz h => by
    have := norm_ringFlip hz
    rw [h, norm_zero] at this
    exact (div_pos two_pos (norm_pos_iff.2 hz)).ne this
  have hγR' : ∀ u, 1 < ‖(ringFlip ∘ γ) u‖ ∧ ‖(ringFlip ∘ γ) u‖ < 2 := fun u => by
    have := hγR u
    rw [comp_apply, norm_ringFlip (hγ0 u), one_lt_div (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith
  have hflip_range : ∀ S : Set ℂ, (∀ z ∈ S, z ≠ 0) → S = range (ringFlip ∘ γ) →
      ringFlip '' S = range γ := fun S _ hS => by
    rw [hS, ← range_comp]
    exact congrArg range (funext fun u => ringFlip_ringFlip (hγ0 u))
  obtain ⟨F, hFc, hFi, hFs, hF⟩ | ⟨B', hB'c, hB'i, hB'0, hB'1, hB'n⟩ :=
    exists_jordan_disc_or_annulus (continuousOn_ringFlip.comp_continuous hγc hγ0)
      (fun u v h => hγi (by
        rw [← ringFlip_ringFlip (hγ0 u), ← ringFlip_ringFlip (hγ0 v)]; exact congrArg ringFlip h))
      hγR'
  · have hne : ∀ x ∈ closedBall (0 : ℂ) 1, F x ≠ 0 := fun x hx h => by
      have := (hF x hx).1
      rw [h, norm_zero] at this
      linarith
    refine (hdisc (ringFlip ∘ F) (continuousOn_ringFlip.comp hFc hne)
      (fun x hx y hy h => hFi hx hy ?_) ?_ fun x hx => hflip (hne x hx)).elim
    · rw [← ringFlip_ringFlip (hne x hx), ← ringFlip_ringFlip (hne y hy)]
      exact congrArg ringFlip h
    · rw [image_comp]
      exact hflip_range _ (by rintro _ ⟨x, hx, rfl⟩; exact hne x (sphere_subset_closedBall hx)) hFs
  -- the outer annulus
  have hB'ne : ∀ x, B' x ≠ 0 := fun x h => by
    have := (hB'n x).1
    rw [h, norm_zero] at this
    linarith
  set B : Circle × I → ℂ := ringFlip ∘ B' with hB
  have hBc : Continuous B := continuousOn_ringFlip.comp_continuous hB'c hB'ne
  have hBi : Injective B := fun x y h => hB'i (by
    rw [← ringFlip_ringFlip (hB'ne x), ← ringFlip_ringFlip (hB'ne y)]; exact congrArg ringFlip h)
  have hB0 : ∀ u : Circle, B (u, 0) = (2 : ℝ) • (u : ℂ) := fun u => by
    simp [hB, hB'0, ringFlip, Circle.norm_coe]
  have hB1 : (range fun u => B (u, 1)) = range γ := by
    rw [← hflip_range _ (by rintro _ ⟨u, rfl⟩; exact hB'ne _) hB'1, ← range_comp]
    rfl
  have hBn : ∀ x, 1 < ‖B x‖ ∧ ‖B x‖ ≤ 2 := fun x => by
    obtain ⟨h₁, h₂⟩ := hB'n x
    rw [hB, comp_apply, norm_ringFlip (hB'ne x), one_lt_div (by linarith),
      div_le_iff₀ (by linarith)]
    constructor <;> linarith
  exact ⟨A, B, ⟨hAc, hAi, hA0, hA1, hAn⟩, hBc, hBi, hB0, hB1, hBn⟩

/-- The two annuli fill the disc of radius two. -/
theorem exists_annuli_filling {γ : Circle → ℂ} {A B : Circle × I → ℂ}
    (hA : Continuous A ∧ Injective A ∧ (∀ u : Circle, A (u, 0) = u) ∧
      (range fun u => A (u, 1)) = range γ ∧ ∀ x, 1 ≤ ‖A x‖ ∧ ‖A x‖ < 2)
    (hB : Continuous B ∧ Injective B ∧ (∀ u : Circle, B (u, 0) = (2 : ℝ) • (u : ℂ)) ∧
      (range fun u => B (u, 1)) = range γ ∧ ∀ x, 1 < ‖B x‖ ∧ ‖B x‖ ≤ 2) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 2) ∧ InjOn g (closedBall 0 2) ∧
      (∀ z, ‖z‖ ≤ 1 → g z = z) ∧ g '' sphere 0 (3 / 2) = range γ ∧
      g '' closedBall 0 2 = closedBall 0 2 ∧ g '' sphere 0 2 = sphere 0 2 ∧
      ∀ z ∈ closedBall (0 : ℂ) 2, 1 ≤ ‖z‖ → 1 ≤ ‖g z‖ := by
  obtain ⟨hAc, hAi, hA0, hA1, hAn⟩ := hA
  obtain ⟨hBc, hBi, hB0, hB1, hBn⟩ := hB
  have hemb : ∀ {A : Circle × I → ℂ}, Continuous A → Injective A →
      (range fun u => A (u, 1)) = range γ →
      ∃ e : Circle ≃ₜ range γ, ∀ u, (e u : ℂ) = A (u, 1) := fun {A} hc hi hr => by
    have hc' : Continuous fun u => A (u, 1) := hc.comp (by fun_prop)
    have hi' : Injective fun u => A (u, 1) := fun u v h => congrArg Prod.fst (hi h)
    exact ⟨(hc'.isClosedEmbedding hi').isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr),
      fun _ => rfl⟩
  obtain ⟨e, he⟩ := hemb hAc hAi hA1
  obtain ⟨e', he'⟩ := hemb hBc hBi hB1
  set ω : Circle ≃ₜ Circle := e.trans e'.symm with hω
  have hωB : ∀ u, B (ω u, 1) = A (u, 1) := fun u => by
    rw [← he', hω, Homeomorph.trans_apply, e'.apply_symm_apply, he]
  -- the map of the disc of radius two
  let r : ℂ → I := fun z => projIcc 0 1 zero_le_one (2 * (‖z‖ - 1))
  let r' : ℂ → I := fun z => projIcc 0 1 zero_le_one (2 * (2 - ‖z‖))
  let g : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then z else if ‖z‖ ≤ 3 / 2 then A (circleDir z, r z)
    else B (ω (circleDir z), r' z)
  set R₁ : Set ℂ := closedBall 0 (3 / 2) ∩ {z | 1 ≤ ‖z‖} with hR₁
  set R₂ : Set ℂ := closedBall 0 2 ∩ {z | 3 / 2 ≤ ‖z‖} with hR₂
  have hrv : ∀ {z}, 1 ≤ ‖z‖ → ‖z‖ ≤ 3 / 2 → (r z : ℝ) = 2 * (‖z‖ - 1) := fun {z} h₁ h₂ => by
    simp [r, projIcc_of_mem _ (⟨by linarith, by linarith⟩ : 2 * (‖z‖ - 1) ∈ Icc (0 : ℝ) 1)]
  have hrv' : ∀ {z}, 3 / 2 ≤ ‖z‖ → ‖z‖ ≤ 2 → (r' z : ℝ) = 2 * (2 - ‖z‖) := fun {z} h₁ h₂ => by
    simp [r', projIcc_of_mem _ (⟨by linarith, by linarith⟩ : 2 * (2 - ‖z‖) ∈ Icc (0 : ℝ) 1)]
  have hg0 : ∀ {z}, ‖z‖ ≤ 1 → g z = z := fun {z} h => if_pos h
  have hgA : EqOn g (fun z => A (circleDir z, r z)) R₁ := fun z ⟨h₂, h₁⟩ => by
    rw [mem_closedBall_zero_iff] at h₂
    simp only [g]
    rw [if_pos h₂]
    split
    · rename_i h
      have h' : ‖z‖ = 1 := le_antisymm h h₁
      rw [show r z = 0 from Subtype.ext (by rw [hrv h₁ h₂, h']; simp), hA0]
      simpa [h'] using (norm_mul_circleDir z).symm
    · rfl
  have hgB : EqOn g (fun z => B (ω (circleDir z), r' z)) R₂ := fun z ⟨h₂, h₁⟩ => by
    rw [mem_closedBall_zero_iff] at h₂
    have h₁' : 3 / 2 ≤ ‖z‖ := h₁
    simp only [g]
    rw [if_neg (by linarith)]
    split
    · rename_i h
      have h' : ‖z‖ = 3 / 2 := le_antisymm h h₁'
      rw [show r' z = 1 from Subtype.ext (by rw [hrv' h₁' h₂, h']; norm_num), hωB,
        show r z = 1 from Subtype.ext (by rw [hrv (by linarith) h, h']; norm_num)]
    · rfl
  have hne₁ : ∀ z ∈ R₁, z ≠ 0 := fun z hz h => by
    have : (1 : ℝ) ≤ ‖z‖ := hz.2
    rw [h, norm_zero] at this; linarith
  have hne₂ : ∀ z ∈ R₂, z ≠ 0 := fun z hz h => by
    have : (3 / 2 : ℝ) ≤ ‖z‖ := hz.2
    rw [h, norm_zero] at this; linarith
  have hsplit : closedBall (0 : ℂ) (3 / 2) = closedBall 0 1 ∪ R₁ :=
    Subset.antisymm (fun z hz => (le_total ‖z‖ 1).imp mem_closedBall_zero_iff.2 fun h => ⟨hz, h⟩)
      (union_subset (closedBall_subset_closedBall (by norm_num)) inter_subset_left)
  have hsplit' : closedBall (0 : ℂ) 2 = closedBall 0 (3 / 2) ∪ R₂ :=
    Subset.antisymm
      (fun z hz => (le_total ‖z‖ (3 / 2)).imp mem_closedBall_zero_iff.2 fun h => ⟨hz, h⟩)
      (union_subset (closedBall_subset_closedBall (by norm_num)) inter_subset_left)
  have hgc₁ : ContinuousOn g (closedBall 0 (3 / 2)) := by
    rw [hsplit]
    refine (continuousOn_id.congr fun z hz => hg0 (mem_closedBall_zero_iff.1 hz)).union_of_isClosed
      (ContinuousOn.congr ?_ hgA) isClosed_closedBall
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    exact hAc.comp_continuousOn ((continuousOn_circleDir.mono hne₁).prodMk
      (continuous_projIcc.comp (by fun_prop)).continuousOn)
  have hgc : ContinuousOn g (closedBall 0 2) := by
    rw [hsplit']
    refine hgc₁.union_of_isClosed (ContinuousOn.congr ?_ hgB) isClosed_closedBall
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    exact hBc.comp_continuousOn ((ω.continuous.comp_continuousOn
      (continuousOn_circleDir.mono hne₂)).prodMk
      (continuous_projIcc.comp (by fun_prop)).continuousOn)
  -- equal directions and moduli
  have hext : ∀ {z w : ℂ}, circleDir z = circleDir w → ‖z‖ = ‖w‖ → z = w := fun {z w} h h' => by
    rw [← norm_mul_circleDir z, ← norm_mul_circleDir w, h, h']
  have hgn : ∀ {z}, 1 < ‖z‖ → ‖z‖ ≤ 3 / 2 → 1 < ‖g z‖ := fun {z} h₁ h₂ => by
    rw [hgA ⟨mem_closedBall_zero_iff.2 h₂, h₁.le⟩]
    refine (hAn _).1.lt_of_ne fun h => ?_
    have hA : A (circleDir z, r z) =
        (⟨A (circleDir z, r z), mem_sphere_zero_iff_norm.2 h.symm⟩ : Circle) := rfl
    have := congrArg (fun x : Circle × I => (x.2 : ℝ)) (hAi (hA.trans (hA0 _).symm))
    simp only [hrv h₁.le h₂, Set.Icc.coe_zero] at this
    linarith
  have hgi₁ : InjOn g (closedBall 0 (3 / 2)) := by
    intro z hz w hw h
    rw [mem_closedBall_zero_iff] at hz hw
    rcases le_or_gt ‖z‖ 1 with hz₁ | hz₁ <;> rcases le_or_gt ‖w‖ 1 with hw₁ | hw₁
    · rwa [hg0 hz₁, hg0 hw₁] at h
    · rw [hg0 hz₁] at h
      exact absurd (h ▸ hgn hw₁ hw) hz₁.not_gt
    · rw [hg0 hw₁] at h
      exact absurd (h ▸ hgn hz₁ hz) hw₁.not_gt
    · rw [hgA ⟨mem_closedBall_zero_iff.2 hz, hz₁.le⟩,
        hgA ⟨mem_closedBall_zero_iff.2 hw, hw₁.le⟩] at h
      have h' := hAi h
      have := congrArg (fun x : Circle × I => (x.2 : ℝ)) h'
      simp only [hrv hz₁.le hz, hrv hw₁.le hw] at this
      exact hext (congrArg Prod.fst h') (by linarith)
  have hgγ : g '' sphere 0 (3 / 2) = range γ := by
    rw [← hA1]
    have heq : ∀ z ∈ sphere (0 : ℂ) (3 / 2), g z = A (circleDir z, 1) := fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      rw [hgA ⟨mem_closedBall_zero_iff.2 hz.le, show 1 ≤ ‖z‖ by linarith⟩]
      show A (circleDir z, r z) = _
      rw [show r z = 1 from Subtype.ext (by rw [hrv (by linarith) hz.le, hz]; norm_num)]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨circleDir z, (heq z hz).symm⟩
    · rintro ⟨u, rfl⟩
      have hu : ((3 / 2 : ℝ) : ℂ) * u ∈ sphere (0 : ℂ) (3 / 2) := by
        simp [Circle.norm_coe]
      exact ⟨_, hu, by rw [heq _ hu, circleDir_mul (by norm_num)]⟩
  have hgK : ∀ z ∈ closedBall (0 : ℂ) (3 / 2), ‖g z‖ < 2 := fun z hz => by
    rcases le_total ‖z‖ 1 with h | h
    · rw [hg0 h]; linarith
    · rw [hgA ⟨hz, h⟩]; exact (hAn _).2
  have hout : ∀ (v : Circle) (t : I), t < 1 → B (v, t) ∉ g '' closedBall 0 (3 / 2) := by
    set K := g '' closedBall (0 : ℂ) (3 / 2)
    set S := B '' (univ ×ˢ Iio 1)
    have hS : S ⊆ Kᶜ := by
      refine (IsPreconnected.image (isPreconnected_univ.prod isPreconnected_Iio) _
        hBc.continuousOn).subset_left_of_subset_union
        ((isCompact_closedBall _ _).image_of_continuousOn hgc₁).isClosed.isOpen_compl
        (isOpen_image_of_continuousOn_injOn isOpen_ball (hgc₁.mono ball_subset_closedBall)
          (hgi₁.mono ball_subset_closedBall))
        (disjoint_compl_left.mono_right (image_mono ball_subset_closedBall)) ?_ ?_
      · rintro _ ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩
        refine (em (B (v, t) ∈ K)).symm.imp id fun h => ?_
        change B (v, t) ∈ g '' closedBall 0 (3 / 2) at h
        rw [← ball_union_sphere, image_union, hgγ, ← hB1] at h
        exact h.resolve_right fun ⟨u, hu⟩ =>
          (ne_of_lt ht) (congrArg Prod.snd (hBi hu)).symm
      · refine ⟨B (1, 0), mem_image_of_mem B
          ⟨trivial, (Subtype.mk_lt_mk.2 zero_lt_one : (0 : I) < 1)⟩, fun ⟨z, hz, h⟩ => ?_⟩
        have := hgK z hz
        rw [h, hB0] at this
        simp at this
    exact fun v t ht => hS (mem_image_of_mem B ⟨trivial, ht⟩)
  have hgi : InjOn g (closedBall 0 2) := by
    have hcase : ∀ z ∈ closedBall (0 : ℂ) 2, ‖z‖ ≤ 3 / 2 ∨
        (z ∈ R₂ ∧ r' z < 1 ∧ g z = B (ω (circleDir z), r' z)) := fun z hz =>
      (le_or_gt ‖z‖ (3 / 2)).imp id fun h =>
        ⟨⟨hz, h.le⟩, Subtype.mk_lt_mk.2 (by
          show (r' z : ℝ) < 1
          rw [hrv' h.le (mem_closedBall_zero_iff.1 hz)]; linarith), hgB ⟨hz, h.le⟩⟩
    intro z hz w hw h
    rcases hcase z hz with hz₁ | ⟨hz₁, hzr, hzg⟩ <;>
      rcases hcase w hw with hw₁ | ⟨hw₁, hwr, hwg⟩
    · exact hgi₁ (mem_closedBall_zero_iff.2 hz₁) (mem_closedBall_zero_iff.2 hw₁) h
    · exact absurd ⟨z, mem_closedBall_zero_iff.2 hz₁, h.trans hwg⟩ (hout _ _ hwr)
    · exact absurd ⟨w, mem_closedBall_zero_iff.2 hw₁, h.symm.trans hzg⟩ (hout _ _ hzr)
    · rw [hzg, hwg] at h
      have h' := hBi h
      have := congrArg (fun x : Circle × I => (x.2 : ℝ)) h'
      simp only [hrv' hz₁.2 (mem_closedBall_zero_iff.1 hz₁.1),
        hrv' hw₁.2 (mem_closedBall_zero_iff.1 hw₁.1)] at this
      exact hext (ω.injective (congrArg Prod.fst h')) (by linarith)
  have hg2 : ∀ z ∈ sphere (0 : ℂ) 2, g z = (2 : ℝ) • (ω (circleDir z) : ℂ) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    rw [hgB ⟨mem_closedBall_zero_iff.2 hz.le, show 3 / 2 ≤ ‖z‖ by linarith⟩, ← hB0]
    show B (ω (circleDir z), r' z) = _
    rw [show r' z = 0 from Subtype.ext (by rw [hrv' (by linarith) hz.le, hz]; norm_num)]
  have hgs : g '' sphere 0 2 = id '' sphere (0 : ℂ) 2 := by
    rw [image_id]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [hg2 z hz, mem_sphere_zero_iff_norm, norm_smul, Circle.norm_coe]
      norm_num
    · have hy' := mem_sphere_zero_iff_norm.1 hy
      have hw : ((2 : ℝ) : ℂ) * ω.symm (circleDir y) ∈ sphere (0 : ℂ) 2 := by
        simp [Circle.norm_coe]
      refine ⟨_, hw, ?_⟩
      rw [hg2 _ hw, circleDir_mul two_pos, ω.apply_symm_apply, Complex.real_smul, ← hy',
        norm_mul_circleDir]
  have hgim : g '' closedBall 0 2 = closedBall 0 2 := by
    rw [← ball_union_sphere, image_union,
      image_ball_eq_of_image_sphere hgc hgi continuousOn_id (injOn_id _) hgs, hgs, image_id,
      image_id]
  refine ⟨g, hgc, hgi, fun z hz => hg0 hz, hgγ, hgim, hgs.trans (image_id _), fun z hz h₁ => ?_⟩
  rcases le_or_gt ‖z‖ (3 / 2) with h | h
  · rcases h₁.eq_or_lt with h' | h'
    · rw [hg0 h'.ge]; exact h₁
    · exact (hgn h' h).le
  · rw [hgB ⟨hz, h.le⟩]; exact (hBn _).1.le

/-- An essential embedded circle in the open band is the image of a level under a shear. -/
theorem exists_isBandShear_image_level {lo hi : ℝ} (hlh : lo < hi) (J : C(Circle, Circle × ℝ))
    (hJi : Injective J) (hJ : ∀ u, (J u).2 ∈ Ioo lo hi) (hn : ¬ J.Nullhomotopic) :
    ∃ m ∈ Ioo lo hi, ∃ g : Circle × ℝ ≃ₜ Circle × ℝ, IsBandShear lo hi g ∧
      g '' (univ ×ˢ {m}) = range J := by
  set k : ℝ := Real.log 2 / (hi - lo) with hkdef
  have hk : 0 < k := div_pos (Real.log_pos one_lt_two) (sub_pos.2 hlh)
  let T : Circle × ℝ → ℂ := fun x => expPolarPoint (x.1, k * (x.2 - lo))
  let Ti : ℂ → Circle × ℝ := fun z => (circleDir z, lo + Real.log ‖z‖ / k)
  have hTn : ∀ x, ‖T x‖ = Real.exp (k * (x.2 - lo)) := fun x => norm_expPolarPoint _
  have hT0 : ∀ x, T x ≠ 0 := fun x h => (Real.exp_pos _).ne' (by rw [← hTn x, h, norm_zero])
  have hTiT : ∀ x, Ti (T x) = x := fun x => by
    refine Prod.ext (circleDir_expPolarPoint _) ?_
    show lo + Real.log ‖T x‖ / k = x.2
    rw [hTn, Real.log_exp, mul_div_cancel_left₀ _ hk.ne']
    ring
  have hTTi : ∀ z, z ≠ 0 → T (Ti z) = z := fun z hz => by
    show expPolarPoint (circleDir z, k * (lo + Real.log ‖z‖ / k - lo)) = z
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hk.ne', expPolarPoint_circleDir hz]
  have hTc : Continuous T :=
    isOpenEmbedding_expPolarPoint.continuous.comp (by fun_prop)
  have hTic : ContinuousOn Ti {z | z ≠ 0} :=
    continuousOn_circleDir.prodMk (continuousOn_const.add
      ((continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz).div_const _))
  have hk2 : k * (hi - lo) = Real.log 2 := div_mul_cancel₀ _ (sub_pos.2 hlh).ne'
  set m : ℝ := lo + Real.log (3 / 2) / k with hm
  have hTlo : ∀ x, x.2 = lo → ‖T x‖ = 1 := fun x hx => by simp [hTn, hx]
  have hTm : ∀ x, x.2 = m → ‖T x‖ = 3 / 2 := fun x hx => by
    rw [hTn, hx, hm, add_sub_cancel_left, mul_div_cancel₀ _ hk.ne', Real.exp_log (by norm_num)]
  have hThi : ∀ x, x.2 = hi → ‖T x‖ = 2 := fun x hx => by
    rw [hTn, hx, hk2, Real.exp_log two_pos]
  have hTlt : ∀ x y : Circle × ℝ, ‖T x‖ < ‖T y‖ ↔ x.2 < y.2 := fun x y => by
    rw [hTn, hTn, Real.exp_lt_exp, mul_lt_mul_iff_right₀ hk, sub_lt_sub_iff_right]
  have hTle : ∀ x y : Circle × ℝ, ‖T x‖ ≤ ‖T y‖ ↔ x.2 ≤ y.2 := fun x y => by
    rw [← not_lt, hTlt, not_lt]
  have hTband : ∀ x, x ∈ cylinderBand lo hi ↔ 1 ≤ ‖T x‖ ∧ ‖T x‖ ≤ 2 := fun x => by
    rw [mem_cylinderBand, ← hTlo (x.1, lo) rfl, ← hThi (x.1, hi) rfl, hTle, hTle]
  have hm' : m ∈ Ioo lo hi := by
    constructor
    · refine (hTlt (1, lo) (1, m)).1 ?_
      rw [hTlo (1, lo) rfl, hTm (1, m) rfl]
      norm_num
    · refine (hTlt (1, m) (1, hi)).1 ?_
      rw [hThi (1, hi) rfl, hTm (1, m) rfl]
      norm_num
  -- the circle in the annulus
  let γ : Circle → ℂ := T ∘ J
  have hγc : Continuous γ := hTc.comp J.continuous
  have hγi : Injective γ := fun u v h =>
    hJi (by rw [← hTiT (J u), ← hTiT (J v)]; exact congrArg Ti h)
  have hγR : ∀ u, 1 < ‖γ u‖ ∧ ‖γ u‖ < 2 := fun u => by
    rw [← hTlo ((J u).1, lo) rfl, ← hThi ((J u).1, hi) rfl]
    exact ⟨(hTlt _ _).2 (hJ u).1, (hTlt _ _).2 (hJ u).2⟩
  have hdisc : ∀ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) → InjOn F (closedBall 0 1) →
      F '' sphere 0 1 = range γ → (∀ x ∈ closedBall (0 : ℂ) 1, F x ≠ 0) → False := by
    intro F hFc hFi hFs hF0
    set h : Circle → ℂ := fun u => invFunOn F (sphere 0 1) (γ u) with hh
    have hmem : ∀ u, γ u ∈ F '' sphere 0 1 := fun u => hFs.symm ▸ mem_range_self u
    have hhc : Continuous h :=
      (continuousOn_invFunOn (isCompact_sphere _ _) (hFc.mono sphere_subset_closedBall)
        (hFi.mono sphere_subset_closedBall)).comp_continuous hγc hmem
    have hball : ∀ p : I × Circle, (1 - (p.1 : ℝ)) • h p.2 ∈ closedBall (0 : ℂ) 1 := fun p => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2),
        mem_sphere_zero_iff_norm.1 (invFunOn_mem (hmem p.2)), mul_one]
      linarith [p.1.2.1]
    have hH : Continuous fun p : I × Circle => Ti (F ((1 - (p.1 : ℝ)) • h p.2)) :=
      hTic.comp_continuous (hFc.comp_continuous (by fun_prop) hball) fun p => hF0 _ (hball p)
    refine hn ⟨Ti (F 0), ⟨⟨⟨_, hH⟩, fun u => ?_, fun u => ?_⟩⟩⟩
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul]
      rw [hh, invFunOn_eq (hmem u)]
      exact hTiT _
    · simp
  obtain ⟨A, B, hA, hB⟩ := exists_two_annuli hγc hγi hγR hdisc
  obtain ⟨g, hgc, hgi, hg0, hgγ, hgim, hgs, hg1⟩ := exists_annuli_filling hA hB
  -- back to the band
  have hTm' : MapsTo T (cylinderBand lo hi) (closedBall 0 2) := fun x hx =>
    mem_closedBall_zero_iff.2 ((hTband x).1 hx).2
  have hgT : ∀ x ∈ cylinderBand lo hi, 1 ≤ ‖g (T x)‖ ∧ ‖g (T x)‖ ≤ 2 := fun x hx =>
    ⟨hg1 _ (hTm' hx) ((hTband x).1 hx).1,
      mem_closedBall_zero_iff.1 (hgim ▸ mem_image_of_mem g (hTm' hx))⟩
  have hgT0 : ∀ x ∈ cylinderBand lo hi, g (T x) ≠ 0 := fun x hx h => by
    have := (hgT x hx).1
    rw [h, norm_zero] at this
    linarith
  let F : Circle × ℝ → Circle × ℝ := fun x => Ti (g (T x))
  obtain ⟨h, hh, hhF⟩ : ∃ h, IsBandShear lo hi h ∧ EqOn h F (cylinderBand lo hi) := by
    refine exists_isBandShear_of_image_eq hlh
      (hTic.comp (hgc.comp hTc.continuousOn hTm') hgT0) (fun x hx y hy hxy => ?_)
      (Subset.antisymm ?_ fun y hy => ?_) (fun u => ?_) fun u => ?_
    · have := congrArg T hxy
      rw [hTTi _ (hgT0 x hx), hTTi _ (hgT0 y hy)] at this
      rw [← hTiT x, ← hTiT y, hgi (hTm' hx) (hTm' hy) this]
    · rintro _ ⟨x, hx, rfl⟩
      exact (hTband _).2 ((hTTi _ (hgT0 x hx)).symm ▸ hgT x hx)
    · obtain ⟨w, hw, hwy⟩ := hgim.symm ▸ hTm' hy
      have hw1 : 1 ≤ ‖w‖ := by
        by_contra hlt
        rw [not_le] at hlt
        rw [hg0 _ hlt.le] at hwy
        exact absurd ((hTband y).1 hy).1 (hwy ▸ hlt.not_ge)
      have hw0 : w ≠ 0 := fun h' => by rw [h', norm_zero] at hw1; linarith
      refine ⟨Ti w, (hTband _).2 ((hTTi w hw0).symm ▸ ⟨hw1, mem_closedBall_zero_iff.1 hw⟩), ?_⟩
      simp only [F, hTTi w hw0, hwy, hTiT]
    · simp only [F]
      rw [hg0 _ (hTlo (u, lo) rfl).le, hTiT]
    · simp only [F]
      show lo + Real.log ‖g (T (u, hi))‖ / k = hi
      rw [mem_sphere_zero_iff_norm.1 (hgs ▸ mem_image_of_mem g
        (mem_sphere_zero_iff_norm.2 (hThi (u, hi) rfl))), ← hk2,
        mul_div_cancel_left₀ _ hk.ne']
      ring
  refine ⟨m, hm', h, hh, ?_⟩
  have hmb : ∀ u, (u, m) ∈ cylinderBand lo hi := fun u => mem_cylinderBand.2 ⟨hm'.1.le, hm'.2.le⟩
  rw [show (univ : Set Circle) ×ˢ ({m} : Set ℝ) = range fun u => (u, m) by
    ext ⟨u, s⟩; simp [eq_comm], ← range_comp]
  have hTsphere : ∀ u, T (u, m) ∈ sphere (0 : ℂ) (3 / 2) := fun u =>
    mem_sphere_zero_iff_norm.2 (hTm (u, m) rfl)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    obtain ⟨v, hv⟩ : g (T (u, m)) ∈ range γ := hgγ ▸ mem_image_of_mem g (hTsphere u)
    exact ⟨v, by rw [comp_apply, hhF (hmb u)]; simp only [F, ← hv, γ, comp_apply, hTiT]⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨z, hz, hzv⟩ := hgγ.symm ▸ mem_range_self (f := γ) v
    have hz0 : z ≠ 0 := fun h' => by norm_num [h', eq_comm] at hz
    refine ⟨(Ti z).1, ?_⟩
    have hlev : Ti z = ((Ti z).1, m) := Prod.ext rfl (by
      show lo + Real.log ‖z‖ / k = m
      rw [mem_sphere_zero_iff_norm.1 hz])
    rw [comp_apply, hhF (hmb _)]
    simp only [F, ← hlev, hTTi z hz0, hzv, γ, comp_apply, hTiT]

end Canon

end
