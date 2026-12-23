/-
Germs of bands in the coordinates of a thickening, and smooth families of them.
-/
import Canon.Lemmas.Skein.RelTwist.Thickening
import Canon.Lemmas.Skein.IsotopyExtension.ThinCarries
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Analysis.PlanePartials

/-!
# Germs of bands in the coordinates of a thickening

A thickening `N` of a band along its core is a system of coordinates near the core.  A band
with the same core and the same type is, near the core, the image under `N` of a map of the
plane into `ℝ³` which is the inclusion on the first axis, has the symmetry of the band, and
leaves the axis transversally: a *germ in the coordinates of the thickening*
(`Skein.RelTwist.IsLiftGerm`).

* `Skein.RelTwist.IsLiftGerm.isTwistedBandGerm`: the images under thickenings of the bands of a
  germ `b` of germs in their coordinates form a germ of a family of annuli and Möbius bands,
  with the cores and the types of `b`.
* `Skein.RelTwist.thinCarries_of_isLiftGerm_family`: the thin bands of the two ends of a smooth
  family of germs in the coordinates of thickenings are carried one to the other by ambient
  isotopies.
* `Skein.RelTwist.IsCoreThickening.mfderiv_eq_of_lift`: the differential along the core of a
  band which is the image of a map into the coordinates of a thickening.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelTwist

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-! ### The differential of a thickening on the axis -/

section Thickening

variable {o : Manifold.Orientation I M} {g : ℝ × ℝ → M} {ε : ℝ} {N : E3 → M}

/-- The differential of a thickening at a point of the first axis is bijective. -/
theorem IsCoreThickening.bijective_mfderiv (h : IsCoreThickening o g ε N) (s : ℝ) :
    Bijective (mfderiv (𝓡 3) I N (planeIncl (s, 0))) := by
  obtain ⟨A, hA, -⟩ := h.preservesAt s
  have e : ⇑(mfderiv (𝓡 3) I N (planeIncl (s, 0))) = A := funext fun v => (hA v).symm
  rw [e]
  exact A.bijective

/-- A thickening is a local diffeomorphism at the points of the first axis. -/
theorem IsCoreThickening.isLocalDiffeomorphAt (h : IsCoreThickening o g ε N)
    (s : ℝ) : IsLocalDiffeomorphAt (𝓡 3) I ∞ N (planeIncl (s, 0)) := by
  have hbij := h.bijective_mfderiv s
  obtain ⟨L, hL⟩ : ∃ L : E3 →L[ℝ] E, L = mfderiv (𝓡 3) I N (planeIncl (s, 0)) := ⟨_, rfl⟩
  have hfin : FiniteDimensional ℝ E :=
    Module.Finite.of_surjective (L : E3 →ₗ[ℝ] E) (by rw [hL]; exact hbij.2)
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => h.contMDiff y)
    hbij

/-- The differential along the core of a map of the plane which near the core is a thickening
composed with a map `ℓ` into `ℝ³`. -/
theorem IsCoreThickening.mfderiv_eq_of_lift (h : IsCoreThickening o g ε N) {G : ℝ × ℝ → M}
    {ℓ : ℝ × ℝ → E3} (hℓ : ContDiff ℝ ∞ ℓ) (hℓ0 : ∀ s, ℓ (s, 0) = planeIncl (s, 0)) {δ : ℝ}
    (hδ : 0 < δ) (hlift : ∀ s u, |u| ≤ δ → N (ℓ (s, u)) = G (s, u)) (s : ℝ) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I G (s, 0) v : E) =
      mfderiv (𝓡 3) I N (planeIncl (s, 0)) (fderiv ℝ ℓ (s, 0) v) := by
  have hev : G =ᶠ[𝓝 (s, 0)] fun q => N (ℓ q) := by
    have hopen : IsOpen {q : ℝ × ℝ | |q.2| < δ} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have hmem : ((s, 0) : ℝ × ℝ) ∈ {q : ℝ × ℝ | |q.2| < δ} := by
      simpa using hδ
    filter_upwards [hopen.mem_nhds hmem] with q hq
    exact (hlift q.1 q.2 (le_of_lt hq)).symm
  have hℓd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ℓ (s, 0) :=
    (hℓ.differentiable (by simp) _).mdifferentiableAt
  have hNd : MDifferentiableAt (𝓡 3) I N (ℓ (s, 0)) := h.contMDiff.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => N (ℓ q)) (s, 0) =
      (mfderiv (𝓡 3) I N (ℓ (s, 0))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ℓ (s, 0)) :=
    mfderiv_comp (s, 0) hNd hℓd
  have hpt : ∀ x y : E3, x = y → ∀ w : E3,
      (mfderiv (𝓡 3) I N x w : E) = mfderiv (𝓡 3) I N y w := by
    rintro x _ rfl w
    rfl
  rw [hev.mfderiv_eq, hcomp, mfderiv_eq_fderiv]
  exact hpt _ _ (hℓ0 s) _

/-- The differential of a band along its core, read in a thickening of the band: it is the
differential of the thickening on the plane of the first two coordinates. -/
theorem IsCoreThickening.mfderiv_eq (h : IsCoreThickening o g ε N) (s : ℝ) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) v : E) =
      mfderiv (𝓡 3) I N (planeIncl (s, 0)) (planeIncl v) := by
  have h1 := h.mfderiv_eq_of_lift (G := g) planeIncl.contDiff (fun _ => rfl) one_pos
    (fun s u _ => h.apply_planeIncl (s, u)) s v
  rwa [planeIncl.fderiv] at h1

end Thickening

/-! ### Germs in the coordinates of a thickening -/

/-- A **germ of a band in the coordinates of a thickening**, for the sign `ε`: a smooth map `ℓ`
of the plane into `ℝ³` which is the inclusion on the first axis, has the symmetry
`ℓ (s + 2π, u) = turn ε (ℓ (s, ε u))` of an annulus (`ε = 1`) or a Möbius band (`ε = -1`), and
whose derivative across the axis is not tangent to the axis. -/
structure IsLiftGerm (ε : ℝ) (ℓ : ℝ × ℝ → E3) : Prop where
  /-- The germ is smooth. -/
  contDiff : ContDiff ℝ ∞ ℓ
  /-- On the first axis the germ is the inclusion. -/
  apply_axis : ∀ s, ℓ (s, 0) = planeIncl (s, 0)
  /-- The germ has the symmetry of the band. -/
  apply_turn : ∀ s u, ℓ (s + 2 * Real.pi, u) = turn ε (ℓ (s, ε * u))
  /-- The derivative across the axis is not tangent to the axis. -/
  normal_ne : ∀ s, fderiv ℝ ℓ (s, 0) (0, 1) 1 ≠ 0 ∨ fderiv ℝ ℓ (s, 0) (0, 1) 2 ≠ 0

namespace IsLiftGerm

variable {ε : ℝ} {ℓ : ℝ × ℝ → E3}

/-- Along the axis the derivative of a germ in the coordinates of a thickening sends `(1, 0)` to
the direction of the axis. -/
theorem fderiv_apply_one_zero (h : IsLiftGerm ε ℓ) (s : ℝ) :
    fderiv ℝ ℓ (s, 0) (1, 0) = planeIncl (1, 0) := by
  refine _root_.fderiv_apply_one_zero (h.contDiff.differentiable (by simp) _) ?_
  have e1 : (fun t : ℝ => ℓ (t, 0)) = fun t => planeIncl (t, 0) := funext h.apply_axis
  rw [e1]
  have h2 : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  exact (planeIncl.hasFDerivAt.comp_hasDerivAt s h2)

/-- The derivative of a germ in the coordinates of a thickening along the axis. -/
theorem fderiv_apply (h : IsLiftGerm ε ℓ) (s : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ ℓ (s, 0) v = planeIncl (v.1, 0) + v.2 • fderiv ℝ ℓ (s, 0) (0, 1) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, h.fderiv_apply_one_zero, ← map_smul]
  congr 2
  ext <;> simp

/-- The derivative of a germ in the coordinates of a thickening is injective along the axis. -/
theorem injective_fderiv (h : IsLiftGerm ε ℓ) (s : ℝ) : Injective (fderiv ℝ ℓ (s, 0)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [h.fderiv_apply] at hv
  have h1 : v.2 * fderiv ℝ ℓ (s, 0) (0, 1) 1 = 0 := by
    have := congrArg (fun x : E3 => x 1) hv
    simpa using this
  have h2 : v.2 * fderiv ℝ ℓ (s, 0) (0, 1) 2 = 0 := by
    have := congrArg (fun x : E3 => x 2) hv
    simpa using this
  have hv2 : v.2 = 0 := by
    rcases h.normal_ne s with hn | hn
    · exact (mul_eq_zero.1 h1).resolve_right hn
    · exact (mul_eq_zero.1 h2).resolve_right hn
  have hv1 : v.1 = 0 := by
    have := congrArg (fun x : E3 => x 0) hv
    simpa [hv2] using this
  exact Prod.ext hv1 hv2

end IsLiftGerm

/-- **Bands in the coordinates of thickenings.**  Let `N i` be thickenings of the bands of a
germ `b` of a family of annuli and Möbius bands, and `ℓ i` germs in their coordinates.  Then the
maps `N i ∘ ℓ i` form a germ of a family of annuli and Möbius bands. -/
theorem IsLiftGerm.isTwistedBandGerm {o : Manifold.Orientation I M} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandGerm I b) {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    {N : Fin n → E3 → M} (hN : ∀ i, IsCoreThickening o (b i) (ε i) (N i))
    {ℓ : Fin n → ℝ × ℝ → E3} (hℓ : ∀ i, IsLiftGerm (ε i) (ℓ i)) :
    IsTwistedBandGerm I fun i q => N i (ℓ i q) := by
  have hcore : ∀ i s, N i (ℓ i (s, 0)) = b i (s, 0) := fun i s => by
    rw [(hℓ i).apply_axis, (hN i).apply_planeIncl]
  refine ⟨fun i => (hN i).contMDiff.comp (hℓ i).contDiff.contMDiff, fun i => ?_, fun i s => ?_,
    ?_, fun i s => ?_⟩
  · rcases hε i with h1 | h1
    · left
      intro s u
      simp only
      rw [(hℓ i).apply_turn s u, (hN i).apply_turn, h1, one_mul]
    · right
      intro s u
      simp only
      rw [(hℓ i).apply_turn s u, (hN i).apply_turn, h1, neg_one_mul]
  · have hℓd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (ℓ i) (s, 0) :=
      ((hℓ i).contDiff.differentiable (by simp) _).mdifferentiableAt
    have hNd : MDifferentiableAt (𝓡 3) I (N i) (ℓ i (s, 0)) :=
      (hN i).contMDiff.mdifferentiableAt (by simp)
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => N i (ℓ i q)) (s, 0) =
        (mfderiv (𝓡 3) I (N i) (ℓ i (s, 0))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (ℓ i) (s, 0)) := mfderiv_comp (s, 0) hNd hℓd
    rw [hcomp, mfderiv_eq_fderiv]
    have hinj : Injective (mfderiv (𝓡 3) I (N i) (ℓ i (s, 0))) := by
      rw [(hℓ i).apply_axis]
      exact ((hN i).bijective_mfderiv s).1
    exact hinj.comp ((hℓ i).injective_fderiv s)
  · have e1 : (fun x : Fin n × ℝ => N x.1 (ℓ x.1 (x.2, 0))) = fun x => b x.1 (x.2, 0) :=
      funext fun x => hcore x.1 x.2
    rw [e1]
    exact hb.2.2.2.1
  · show I.IsInteriorPoint (N i (ℓ i (s, 0)))
    rw [hcore]
    exact hb.2.2.2.2 i s

/-- **Families of germs in the coordinates of thickenings.**  Let `N i` be thickenings of the
bands of a germ `b` of a family of annuli and Möbius bands in a Hausdorff three-manifold, and let
`Γ i (l, ·)` be germs in their coordinates for `l ∈ [0, 1]`, jointly smooth in `l` and the
parameters.  Then the thin bands of the germs `N i ∘ Γ i (0, ·)` are carried to the thin bands
of the germs `N i ∘ Γ i (1, ·)` by ambient isotopies. -/
theorem thinCarries_of_isLiftGerm_family [T2Space M]
    (hE : Module.finrank ℝ E = 3) {o : Manifold.Orientation I M} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandGerm I b) {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    {N : Fin n → E3 → M} (hN : ∀ i, IsCoreThickening o (b i) (ε i) (N i))
    {Γ : Fin n → ℝ × ℝ × ℝ → E3} (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i))
    (hgerm : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1, IsLiftGerm (ε i) fun q => Γ i (l, q)) :
    ThinCarries I (fun i q => N i (Γ i (0, q))) (fun i q => N i (Γ i (1, q))) :=
  thinCarries_of_germ_family hE (G := fun l i q => N i (Γ i (l, q)))
    (fun i => (hN i).contMDiff.comp (hΓ i).contMDiff)
    (fun l hl => IsLiftGerm.isTwistedBandGerm hb hε hN fun i => hgerm i l hl)

end Skein.RelTwist
