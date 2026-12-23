/-
The frame sign of a framed link does not depend on the parametrisation of its bands.
-/
import Canon.Lemmas.Skein.FrameSign.Band
import Canon.Lemmas.Skein.SameBands.EdgeReparam

/-!
# The frame sign of a framed link

In a parallelized three-manifold every band has a sign, read off from the closed curve of frames
along its core (`Skein.FrameSign.bandSign`), and a family of bands has the product of the signs
of its bands (`Skein.FrameSign.linkSignOf`).  This file shows that the sign of a family depends
only on the set swept out by the family, and so defines the sign of a framed link.

Two families of annuli with the same underlying set have the same bands up to a bijection of the
indices, and the lower edge of a band of the first family is an edge of the matching band of the
second, run in one of its two directions; along it the derivative of the first band along the
strip is a positive multiple of that of the second, up to a sign, and the derivative across the
strip is a combination with a positive coefficient, up to a sign, on the derivative across
(`Skein.IsBandFamily.exists_edge_eq`).  So the frames of the first band along its lower edge are
the frames of the second along an edge, multiplied on the right by a fixed frame: the sign of the
closed curve of frames is the same, and it is the sign of the core of either band.

## Main definitions and results

* `Skein.FrameSign.bandLoop_eq_of_bandSet_eq`: the bands of two families with the same
  underlying set have the same signs, up to a bijection of the indices.
* `Skein.FrameSign.linkSignOf_eq_of_bandSet_eq`: two families with the same underlying set have
  the same sign.
* `Skein.FramedLink.frameSign J τ L`: the sign of the framed link `L`.
* `Skein.FramedLink.frameSign_eq`: it is the sign of any family of bands that sweeps out `L`.
-/

open Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Skein

namespace FrameSign

/-- Turning a frame in the plane of two of its vectors is multiplying it on the right by the
identity frame turned in the same way. -/
theorem rot_eq_mul (F : Frame) (i j : Fin 3) (h : i ≠ j) (θ : ℝ) :
    rot F i j h θ = F * rot 1 i j h θ := by
  apply Subtype.ext
  rw [Matrix.DetPos.coe_mul, coe_rot, coe_rot, Matrix.DetPos.coe_one, one_mul]

/-- Changing the signs of the two vectors of a flag multiplies its frame on the right by a fixed
frame. -/
theorem exists_flagFrame_smul_smul {κ e : ℝ} (hκ : κ = 1 ∨ κ = -1) (he : e = 1 ∨ e = -1) :
    ∃ C : Frame, ∀ u v : Fin 3 → ℝ, u ⨯₃ v ≠ 0 →
      flagFrame (κ • u) (e • v) = flagFrame u v * C := by
  rcases hκ with rfl | rfl <;> rcases he with rfl | rfl
  · exact ⟨1, fun u v _ => by rw [one_smul, one_smul, mul_one]⟩
  · exact ⟨rot 1 1 2 (by decide) Real.pi, fun u v h => by
      rw [one_smul, neg_one_smul, flagFrame_neg_right h, rot_eq_mul]⟩
  · exact ⟨rot 1 0 2 (by decide) Real.pi, fun u v h => by
      rw [one_smul, neg_one_smul, flagFrame_neg_left h, rot_eq_mul]⟩
  · exact ⟨rot 1 0 1 (by decide) Real.pi, fun u v h => by
      rw [neg_one_smul, neg_one_smul, flagFrame_neg_neg h, rot_eq_mul]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {τ : TangentBundle J M → Fin 3 → ℝ} [T2Space M]

/-- **The bands of two families with the same underlying set have the same signs.**  If two
families of pairwise disjoint embedded annuli of a parallelized manifold sweep out the same set,
there is a bijection of the indices under which matching bands have closed curves of frames of
the same sign. -/
theorem bandLoop_eq_of_bandSet_eq (hτ : IsParallelization J τ) {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily J b)
    (hb' : IsBandFamily J b') (h : bandSet b = bandSet b') :
    ∃ σ : Fin n ≃ Fin n', ∀ i, bandLoop J τ (b i) = bandLoop J τ (b' (σ i)) := by
  obtain ⟨σ, hσ⟩ := hb.exists_edge_eq hb' h
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨κ, e, φ, a, c, d, hκ, he, hφc, hφ1, ha, hd, hedge⟩ := hσ i
  have he1 : |(-e)| ≤ 1 := by
    rcases he with rfl | rfl <;> simp
  -- the frames of the second band along its edge
  set G : ℝ → Frame := fun x => bandFrame J τ (b' (σ i)) (x, -e) with hG
  have hGc : Continuous G := continuous_bandFrame_level hτ hb' (σ i) he1
  have hGper : ∀ x, G (x + 1) = G x := fun x =>
    bandFrame_add_one (hb'.1 (σ i)) (hb'.2.1 (σ i)) x (-e)
  -- the frames of the first band along its lower edge
  obtain ⟨C, hC⟩ := exists_flagFrame_smul_smul hκ he
  have hframe : ∀ t, bandFrame J τ (b i) (t, -1) = G (κ * φ t) * C := by
    intro t
    obtain ⟨h0, h1, h2⟩ := hedge t
    set D := mfderiv 𝓘(ℝ, ℝ × ℝ) J (b' (σ i)) (κ * φ t, -e) with hD
    have hD1 : (D (κ, 0) : E) = κ • (D (1, 0) : E) := by
      have h3 : ((κ, 0) : ℝ × ℝ) = κ • ((1, 0) : ℝ × ℝ) := by
        ext <;> simp
      rw [h3]
      exact D.map_smul _ _
    have hD2 : (D (0, e) : E) = e • (D (0, 1) : E) := by
      have h3 : ((0, e) : ℝ × ℝ) = e • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp
      rw [h3]
      exact D.map_smul _ _
    have e1 : (⟨b i (t, -1), mfderiv 𝓘(ℝ, ℝ × ℝ) J (b i) (t, -1) (1, 0)⟩ : TangentBundle J M) =
        ⟨b' (σ i) (κ * φ t, -e), a t • κ • D (1, 0)⟩ :=
      Bundle.TotalSpace.ext h0 (heq_of_eq (h1.trans (congrArg (fun w : E => a t • w) hD1)))
    have e2 : (⟨b i (t, -1), mfderiv 𝓘(ℝ, ℝ × ℝ) J (b i) (t, -1) (0, 1)⟩ : TangentBundle J M) =
        ⟨b' (σ i) (κ * φ t, -e), c t • κ • D (1, 0) + d t • e • D (0, 1)⟩ :=
      Bundle.TotalSpace.ext h0 (heq_of_eq (h2.trans (congrArg₂ (fun w w' : E => c t • w + d t • w')
        hD1 hD2)))
    have hcross := hτ.cross_mfderiv_ne_zero (hb'.2.2.1 (σ i) (κ * φ t) (-e) he1)
    show flagFrame (τ ⟨b i (t, -1), mfderiv 𝓘(ℝ, ℝ × ℝ) J (b i) (t, -1) (1, 0)⟩)
      (τ ⟨b i (t, -1), mfderiv 𝓘(ℝ, ℝ × ℝ) J (b i) (t, -1) (0, 1)⟩) =
      flagFrame (τ ⟨b' (σ i) (κ * φ t, -e), D (1, 0)⟩)
        (τ ⟨b' (σ i) (κ * φ t, -e), D (0, 1)⟩) * C
    rw [e1, e2, hτ.map_add, hτ.map_smul, hτ.map_smul, hτ.map_smul, hτ.map_smul, hτ.map_smul,
      hτ.map_smul, flagFrame_smul_add _ _ (ha t) _ (hd t), hC _ _ hcross]
  have hφ01 : φ 1 = φ 0 + 1 := by
    have h1 := hφ1 0
    rwa [zero_add] at h1
  have hcont : Continuous fun t => G (κ * φ t) := hGc.comp (continuous_const.mul hφc)
  have hclose : G (κ * φ 0) = G (κ * φ 1) := by
    rw [hφ01]
    rcases hκ with rfl | rfl
    · rw [one_mul, one_mul, hGper]
    · have h1 := hGper (-1 * (φ 0 + 1))
      rw [show -1 * (φ 0 + 1) + 1 = -1 * φ 0 by ring] at h1
      exact h1
  calc bandLoop J τ (b i) = seg (fun t => bandFrame J τ (b i) (t, -1)) 0 1 :=
        (seg_bandFrame_level hτ hb i (by simp)).symm
    _ = seg (fun t => G (κ * φ t) * C) 0 1 := by
        rw [funext hframe]
    _ = seg (fun t => G (κ * φ t)) 0 1 := seg_mul_right_of_eq hcont.continuousOn hclose C
    _ = seg G (κ * φ 0) (κ * φ 1) :=
        FundamentalGroup.segValue_comp (s := univ) ordConnected_univ hGc.continuousOn
          (continuous_const.mul hφc).continuousOn (mapsTo_univ _ _)
    _ = seg G 0 1 := by
        rw [hφ01]
        rcases hκ with rfl | rfl
        · rw [one_mul, one_mul]
          exact FundamentalGroup.segValue_add_period_eq hGc hGper _
        · rw [seg_symm]
          have h1 := FundamentalGroup.segValue_add_period_eq (φ := spin) (η := spider) hGc hGper
            (-1 * (φ 0 + 1))
          rw [show -1 * (φ 0 + 1) + 1 = -1 * φ 0 by ring] at h1
          exact h1
    _ = bandLoop J τ (b' (σ i)) := seg_bandFrame_level hτ hb' (σ i) he1

/-- **The sign of a family of bands depends only on the set it sweeps out.** -/
theorem linkSignOf_eq_of_bandSet_eq (hτ : IsParallelization J τ) {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily J b)
    (hb' : IsBandFamily J b') (h : bandSet b = bandSet b') :
    linkSignOf J τ b = linkSignOf J τ b' := by
  obtain ⟨σ, hσ⟩ := bandLoop_eq_of_bandSet_eq hτ hb hb' h
  unfold linkSignOf bandSign
  exact Fintype.prod_equiv σ _ _ fun i => by rw [hσ i]

end FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M]

/-- The frame sign of a framed link of a parallelized three-manifold: the product, over the bands
of a family of bands that sweeps out the link, of the signs of the bands, where the sign of a band
is minus the sign of the closed curve of frames along its core
(`Skein.FrameSign.linkSignOf`).  It does not depend on the family
(`Skein.FramedLink.frameSign_eq`). -/
def FramedLink.frameSign (τ : TangentBundle J M → Fin 3 → ℝ) (L : FramedLink J M) : ℤˣ :=
  FrameSign.linkSignOf J τ L.exists_bands.choose_spec.choose

variable {J}

/-- The frame sign of a framed link is the sign of any family of bands that sweeps it out. -/
theorem FramedLink.frameSign_eq [T2Space M] {τ : TangentBundle J M → Fin 3 → ℝ}
    (hτ : FrameSign.IsParallelization J τ) {L : FramedLink J M} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily J b) (h : (L : Set M) = bandSet b) :
    L.frameSign J τ = FrameSign.linkSignOf J τ b :=
  FrameSign.linkSignOf_eq_of_bandSet_eq hτ L.exists_bands.choose_spec.choose_spec.1 hb
    (L.exists_bands.choose_spec.choose_spec.2.symm.trans h)

end Skein
