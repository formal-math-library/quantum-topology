/-
A least bottom circle has no segment that is null at a spot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.NullBigon
import Canon.Lemmas.Surface.BigonPush
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Position

/-!
# Null segments of a least bottom circle

If a segment of a circle of the level lifts to a loop at a spot, an innermost such segment cuts
off a bigon with the bottom circle. The push across the bigon extends to the manifold and leaves
two crossings fewer, so a bottom circle with fewest crossings has no such segment.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.ne_of_segment_of_least`
-/

open Set Function Topology Metric MarkedSurface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' : Set M}

namespace LevelBlocks

/-- **No segment of a least bottom circle is null at a spot.** The lift of a segment between two
crossings does not come back to the spot at which it starts. -/
theorem ne_of_segment_of_least (X : LevelBlocks o L A A') {D F E : Set M}
    (Φ : LevelFrame L A A' D F X.α X.β) (hD : IsEssentialDiscRel L D)
    (hE : IsEssentialDiscRel L E)
    (hleast : ∀ k : M ≃ₜ M, k '' L = L → (∀ H : Set M × Set M, X.IsFramed H.1 H.2 →
      X.IsFramed (k '' H.1) (k '' H.2)) → (D ∩ E ∩ L).encard ≤ (k '' D ∩ E ∩ L).encard)
    {e : C(ℝ, M)} (hper : Periodic e 1) (hinj : InjOn e (Ico 0 1)) (hrange : range e = E ∩ L)
    {a b : ℝ} (hab : a < b) (ha : e a ∈ D) (hb : e b ∈ D) (hmid : ∀ t ∈ Ioo a b, e t ∉ D)
    {c : ℝ → ℂ} (hc : ContinuousOn c (Icc a b)) (hca : c a ∈ spots)
    (hlift : ∀ t ∈ Ioo a b, c t ∉ spots ∧ Φ.chart (c t) = e t) : c a ≠ c b := by
  intro heq
  obtain ⟨hfin, htr⟩ := X.transverse_of_least hD hE hleast
  have hS := X.hasPlaneCharts
  let γ : C(ℝ, L) := ⟨fun t => ⟨e t, (hrange.le (mem_range_self t)).2⟩,
    e.continuous.subtype_mk _⟩
  have hK : range γ = Subtype.val ⁻¹' E := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (hrange.le (mem_range_self t)).1
    · intro hx
      obtain ⟨t, ht⟩ := hrange.ge (⟨hx, x.2⟩ : (x : M) ∈ E ∩ L)
      exact ⟨t, Subtype.ext ht⟩
  have himg : Subtype.val '' ((Subtype.val ⁻¹' D : Set L) ∩ Subtype.val ⁻¹' E) = D ∩ E ∩ L := by
    rw [← preimage_inter, Subtype.image_preimage_coe, inter_comm]
  have hfin' : ((Subtype.val ⁻¹' D : Set L) ∩ Subtype.val ⁻¹' E).Finite :=
    Finite.of_finite_image (himg.symm ▸ hfin) Subtype.val_injective.injOn
  have hγ : LevelFrame.IsCrossingCircle (D := D) γ :=
    { planeCharts := hS
      isClosed_disc := hD.1.isCompact.isClosed
      periodic := fun t => Subtype.ext (hper t)
      injOn := fun x hx y hy h => hinj hx hy (congrArg Subtype.val h)
      finite := by rw [hK, inter_comm]; exact hfin'
      cross := fun t ht => by
        rw [hK]
        exact htr.1 (γ t) ⟨(hrange.le (mem_range_self t)).1, ht⟩ (notMem_empty _) }
  have hnull : Φ.IsNullSegment (fun t => (γ t : M)) a b c :=
    ⟨⟨hab, hc, hca, by rw [heq], hlift⟩, ha, hb, hmid, heq⟩
  obtain ⟨φ, Γ₁, Γ₂, arc₀, u, v, hcut, hcell, hX, hKarc⟩ :=
    LevelFrame.exists_bigon_of_nullSegment hγ hnull
  rw [hK] at hKarc
  obtain ⟨eE, heEe, heE⟩ := hE.1.isSimpleClosedCurve_preimage
  have hmem : ∀ w ∈ ({u, v} : Set ℂ), φ.symm w ∈ Subtype.val ⁻¹' D ∧
      φ.symm w ∈ Subtype.val ⁻¹' E ∧ w ∈ φ.target := by
    intro w hw
    have hwarc : w ∈ arc₀ := by
      rcases hw with rfl | rfl
      exacts [hcut.arc.left_mem, hcut.arc.right_mem]
    have hwC : w ∈ Jordan.cell (Γ₁ ∪ arc₀) := Or.inr (Or.inr hwarc)
    refine ⟨(hX _ (φ.map_target (hcell hwC))).2 ?_, (hKarc w hwC).2 hwarc, hcell hwC⟩
    rw [φ.right_inv (hcell hwC)]
    rcases hw with rfl | rfl
    exacts [hcut.left_mem, hcut.right_mem]
  -- at the corners the charts have the bottom circle as the real axis
  have hcross : ∀ w ∈ ({u, v} : Set ℂ), ∃ d : OpenPartialHomeomorph L ℂ, φ.symm w ∈ d.source ∧
      d (φ.symm w) = 0 ∧ d '' (Subtype.val ⁻¹' D ∩ d.source) = {z | z.im = 0} ∩ d.target ∧
      d '' (Subtype.val ⁻¹' E ∩ d.source) = {z | z.re = 0} ∩ d.target := by
    intro w hw
    obtain ⟨d, hd, hd0, hdE, hdD⟩ := htr.1 _ ⟨(hmem w hw).2.1, (hmem w hw).1⟩ (notMem_empty _)
    rw [image_inter_source_eq_iff] at hdE hdD
    let R : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero
    have hR : ∀ z, R z = Complex.I * z := fun z => rfl
    refine ⟨d.transHomeomorph R, hd, by simp [hR, hd0], ?_, ?_⟩ <;>
      rw [image_inter_source_eq_iff] <;> intro x hx
    · rw [hdD x hx]; simp [hR]
    · rw [hdE x hx]; simp [hR]
  obtain ⟨H, hHc, hH0, hH1⟩ := Surface.exists_push_bigon φ hcut hcell hX
    (hE.1.isCompact.isClosed.preimage continuous_subtype_val) (fun x hx => heE ▸ (by
      obtain ⟨z, rfl⟩ := heE.ge hx
      exact Surface.planarAt_range_circle hS heEe.continuous heEe.injective z)) hKarc hcross
  obtain ⟨k, -, hk, hkL, -, -, hkF⟩ := X.exists_move H hHc hH0
  have hcount : k '' D ∩ E ∩ L =
      Subtype.val '' (H 1 '' (Subtype.val ⁻¹' D) ∩ Subtype.val ⁻¹' E) := by
    ext x
    constructor
    · rintro ⟨⟨⟨y, hyD, hyx⟩, hxE⟩, hxL⟩
      have hy : y ∈ L := by
        obtain ⟨z, hz, hzx⟩ := hkL.ge hxL
        rwa [k.injective (hyx.trans hzx.symm)]
      exact ⟨⟨x, hxL⟩, ⟨⟨⟨y, hy⟩, hyD, Subtype.ext (by rw [← hk, hyx])⟩, hxE⟩, rfl⟩
    · rintro ⟨_, ⟨⟨y, hyD, rfl⟩, hxE⟩, rfl⟩
      exact ⟨⟨⟨y, hyD, hk y⟩, hxE⟩, (H 1 y).2⟩
  have hu := hmem u (mem_insert _ _)
  have hlt : (H 1 '' (Subtype.val ⁻¹' D) ∩ Subtype.val ⁻¹' E).encard <
      ((Subtype.val ⁻¹' D : Set L) ∩ Subtype.val ⁻¹' E).encard := by
    rw [hH1]
    exact Finite.encard_lt_encard hfin'.sdiff
      ⟨sdiff_subset, fun h => (h ⟨hu.1, hu.2.1⟩).2 (mem_insert _ _)⟩
  have hle := hleast k hkL fun Y => hkF _ _
  rw [hcount, ← himg, Subtype.val_injective.injOn.encard_image,
    Subtype.val_injective.injOn.encard_image] at hle
  exact absurd hle (not_le.2 hlt)

end LevelBlocks

end Manifold3.SeifertIsotopy
