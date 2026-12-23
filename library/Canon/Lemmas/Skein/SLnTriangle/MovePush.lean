/-
Band maps carry moves to moves.
-/
import Canon.Lemmas.Skein.SLnTriangle.BandMap
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Skein.SLn.Relations

/-!
# Moves carried by band maps

A band map carries a move in a ball to a move in a ball.  For a move at a wall there is a band
height that is constant near the half-ball, and its band map carries the move to a move at the
wall of the half-plane: the other ends are outside the band or outside the heights of the move.

## Main results

* `Skein.SLnTriangle.IsBandModel.isBallMove_pushWeb`.
* `Skein.SLnTriangle.IsBandModel.exists_isBandedWallMove_pushWeb`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.SLnTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ι : S → EuclideanHalfSpace 2}
  {g : S → ℝ} {n : ℕ}

/-- Heights in two different bands are more than the width of a band apart. -/
theorem bandValue_eq_of_abs_sub_lt {s t : ℝ} (h : |bandValue s - bandValue t| < Real.pi) :
    bandValue s = bandValue t := by
  have := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  revert h1 h2
  unfold bandValue
  split_ifs <;> intro h1 h2 <;> first | rfl | linarith

/-- The points of the standard half-disc on the line. -/
theorem isPreconnected_halfDisc_wall :
    IsPreconnected {z ∈ standardHalfDisc | z.1 0 = 0} := by
  have h : {z ∈ standardHalfDisc | z.1 0 = 0} =
      (fun t : ℝ => (⟨!₂[0, t], le_refl _⟩ : EuclideanHalfSpace 2)) '' Icc (-3) 3 := by
    ext z
    constructor
    · rintro ⟨hz, h0⟩
      refine ⟨z.1 1, abs_le.1 (hz 1), Subtype.ext ?_⟩
      ext i
      fin_cases i <;> simp [h0]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun k => ?_, rfl⟩
      fin_cases k
      · simp
      · simpa using abs_le.2 ht
  rw [h]
  exact isPreconnected_Icc.image _ (Continuous.subtype_mk (by fun_prop) _).continuousOn

/-- A move at the wall of the half-plane whose boundary segment lies in the band of the point
`t₀` and whose heights lie in the interval of this band. -/
def IsBandedWallMove {κ : Type*} (W : κ → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)
    (A : κ → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)))
    (V : κ → Set (EuclideanHalfSpace 2 × ℝ)) (T : κ → Fin n → Set (EuclideanHalfSpace 2 × ℝ)) :
    Prop :=
  ∃ (ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (f : ℝ → ℝ) (t₀ : ℝ),
    IsOrientedHalfDisc halfPlaneOrientation ψ ∧ IsHeightChange f ∧
    (∀ i, (W i).HasPicture (Prod.map ψ f) standardHalfBall (A i) (V i) (T i)) ∧
    (∀ i j, FramedWeb.AgreeOutside (Prod.map ψ f '' standardHalfBall) (W i) (W j)) ∧
    (∀ i, NoEndBetween (𝓡∂ 2) ((W i).carrier \ Prod.map ψ f '' standardHalfBall) (ψ 0)
      {(ψ 0, f (-1))} {(ψ 0, f 1)}) ∧
    (∀ z ∈ standardHalfDisc, z.1 0 = 0 → bandValue ((ψ z).1 1) = bandValue t₀) ∧
    ∀ s, |f s - bandValue t₀| < Real.pi / 2

namespace IsBandModel

/-- The band is constant along a connected part of the boundary. -/
theorem bandValue_eq (hι : IsBandModel o ι) {X : Set S} (hX : IsPreconnected X)
    (hb : X ⊆ (𝓡∂ 2).boundary S) {x y : S} (hx : x ∈ X) (hy : y ∈ X) :
    bandValue ((ι x).1 1) = bandValue ((ι y).1 1) := by
  have hc : ContinuousOn (fun x => (ι x).1 1) X := ((PiLp.continuous_apply 2 _ (1 : Fin 2)).comp
    (continuous_subtype_val.comp hι.contMDiff.continuous)).continuousOn
  have key : ∀ a : ℝ, a = 0 ∨ a = -1 → ((ι x).1 1 < a ↔ (ι y).1 1 < a) := by
    intro a ha
    by_contra hne
    have hmem : a ∈ (fun x => (ι x).1 1) '' X := by
      refine (hX.image _ hc).ordConnected.uIcc_subset (mem_image_of_mem _ hx)
        (mem_image_of_mem _ hy) (mem_uIcc.2 ?_)
      by_cases h : (ι x).1 1 < a
      · exact Or.inl ⟨h.le, not_lt.1 fun h' => hne (iff_of_true h h')⟩
      · exact Or.inr ⟨(lt_of_not_ge fun h' => hne (iff_of_false h (not_lt.2 h'))).le,
          not_lt.1 h⟩
    obtain ⟨z, hz, hza⟩ := hmem
    obtain ⟨h1, h2⟩ := hι.ne_puncture z ((hι.boundary_iff z).1 (hb hz))
    rcases ha with rfl | rfl
    · exact h1 hza
    · exact h2 hza
  simp only [bandValue, key (-1) (.inr rfl), key 0 (.inl rfl)]

/-- A band map carries a move in a ball to one. -/
theorem isBallMove_pushWeb (hι : IsBandModel o ι) (hg : IsBandHeight (𝓡∂ 2) ι g) {κ : Type*}
    {W : κ → FramedWeb (𝓡∂ 2) S n}
    {A : κ → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {V : κ → Set (EuclideanSpace ℝ (Fin 3))} (h : FramedWeb.IsBallMove o W A V) :
    FramedWeb.IsBallMove halfPlaneOrientation (fun i => (hι.isPushMap hg).pushWeb (W i)) A V := by
  obtain ⟨φ, ⟨hφ, hpres, hinj⟩, hpic, hag⟩ := h
  have hΓ := hι.isPushMap hg
  refine ⟨bandMap ι g ∘ φ, ⟨hΓ.contMDiff.comp hφ, fun q => ?_, hΓ.injective.comp_injOn hinj⟩,
    fun i => hΓ.hasPicture (hφ.mdifferentiable (by simp)) (fun _ _ => Filter.EventuallyEq.rfl)
      (hpic i),
    fun i j => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (f := φ) (g := bandMap ι g)
      (hι.preserves_bandMap hg (φ q)) (hpres q) (hΓ.mdifferentiableAt _)
      ((hφ q).mdifferentiableAt (by simp))
  · rw [image_comp]
    exact hΓ.agreeOutside (hag i j)

/-- **For a move at a wall some band map carries it to one within a band.** -/
theorem exists_isBandedWallMove_pushWeb (hι : IsBandModel o ι) {κ : Type*}
    {W : κ → FramedWeb (𝓡∂ 2) S n}
    {A : κ → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : κ → Set (EuclideanHalfSpace 2 × ℝ)} {T : κ → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (h : FramedWeb.IsWallMove o W A V T) :
    ∃ (g : S → ℝ) (hg : IsBandHeight (𝓡∂ 2) ι g),
      IsBandedWallMove (fun i => (hι.isPushMap hg).pushWeb (W i)) A V T := by
  obtain ⟨ψ, f, ⟨hψ, hpres, hinj, hbd⟩, ⟨hf, hf'⟩, hpic, hag, hno⟩ := h
  let p₀ : EuclideanHalfSpace 2 := 0
  have hp₀ : p₀ ∈ {z ∈ standardHalfDisc | z.1 0 = 0} :=
    ⟨fun k => by show |(0 : ℝ)| ≤ 3; norm_num, rfl⟩
  set c := bandValue ((ι (ψ 0)).1 1) with hc
  have hψbd : ψ '' {z ∈ standardHalfDisc | z.1 0 = 0} ⊆ (𝓡∂ 2).boundary S := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hbd z).2 hz.2
  have hcz : ∀ z ∈ standardHalfDisc, z.1 0 = 0 → bandValue ((ι (ψ z)).1 1) = c := fun z hz h0 =>
    hι.bandValue_eq (isPreconnected_halfDisc_wall.image _ hψ.continuous.continuousOn) hψbd
      (mem_image_of_mem ψ ⟨hz, h0⟩) (mem_image_of_mem ψ hp₀)
  obtain ⟨g, hg, hgc⟩ := hι.exists_bandHeight_eq (c := c)
    (TwoPunctures.isCompact_standardHalfDisc.image (hι.contMDiff.continuous.comp hψ.continuous)) (by
      rintro _ ⟨z, hz, rfl⟩ h0
      have hz0 := (hbd z).1 ((hι.boundary_iff _).2 h0)
      exact ⟨(hι.ne_puncture _ h0).1, (hι.ne_puncture _ h0).2, hcz z hz hz0⟩)
  have hΓ := hι.isPushMap hg
  let f' : ℝ → ℝ := fun s => Real.arctan (f s) + c
  have heq : ∀ q ∈ standardHalfBall, Prod.map (ι ∘ ψ) f' =ᶠ[𝓝 q] bandMap ι g ∘ Prod.map ψ f := by
    intro q hq
    filter_upwards [((hψ.continuous.comp continuous_fst).continuousAt (x := q)).eventually
      (hgc (ψ q.1) (mem_image_of_mem _ hq.1))] with z hz
    simp only [bandMap, Function.comp_apply, Prod.map_fst, Prod.map_snd, f'] at hz ⊢
    rw [hz]
    rfl
  have himg : Prod.map (ι ∘ ψ) f' '' standardHalfBall =
      bandMap ι g '' (Prod.map ψ f '' standardHalfBall) := by
    rw [image_image]
    exact image_congr fun q hq => (heq q hq).self_of_nhds
  refine ⟨g, hg, ι ∘ ψ, f', (ι (ψ 0)).1 1, ⟨hι.contMDiff.comp hψ, fun z => ?_,
    hι.injective.comp_injOn hinj,
    fun z => ?_⟩, ⟨(Real.contDiff_arctan.comp hf).add contDiff_const, fun s => ?_⟩,
    fun i => hΓ.hasPicture (((hψ.comp contMDiff_fst).prodMk
      (hf.contMDiff.comp contMDiff_snd)).mdifferentiable (by simp)) heq (hpic i),
    fun i j => ?_, fun i => ?_, hcz, fun s => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (f := ψ) (g := ι)
      (hι.preserves (ψ z)) (hpres z) ((hι.contMDiff _).mdifferentiableAt (by simp))
      ((hψ z).mdifferentiableAt (by simp))
  · rw [mem_boundary_iff]
    exact (hι.boundary_iff _).symm.trans (hbd z)
  · have hd : HasDerivAt f' (1 / (1 + f s ^ 2) * deriv f s) s :=
      ((Real.hasDerivAt_arctan (f s)).comp s
        (hf.differentiable (by simp) s).hasDerivAt).add_const c
    rw [hd.deriv]
    exact mul_pos (by positivity) (hf' s)
  · rw [himg]
    exact hΓ.agreeOutside (hag i j)
  · rintro _ ⟨hp, hpB⟩ hpb - q hq q' hq'
    rw [IsPushMap.pushWeb_carrier] at hp
    obtain ⟨p, hpW, rfl⟩ := hp
    have hpB' : p ∉ Prod.map ψ f '' standardHalfBall :=
      fun h => hpB (himg ▸ mem_image_of_mem _ h)
    have hpbd : p.1 ∈ (𝓡∂ 2).boundary S := (hΓ.boundary_iff p).1 hpb
    rw [mem_singleton_iff] at hq hq'
    subst hq hq'
    intro hmem
    simp only [bandMap, f', hg.eq_bandValue _ hpbd, mem_Icc] at hmem
    obtain ⟨h1, h2⟩ := hmem
    have ha := Real.neg_pi_div_two_lt_arctan p.2
    have ha' := Real.arctan_lt_pi_div_two p.2
    have hb := Real.neg_pi_div_two_lt_arctan (f (-1))
    have hb' := Real.arctan_lt_pi_div_two (f 1)
    have hband : bandValue ((ι p.1).1 1) = c :=
      bandValue_eq_of_abs_sub_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
    refine hno i p ⟨hpW, hpB'⟩ hpbd
      (hι.connected _ hpbd _ ((hbd 0).2 rfl) hband) _ rfl _ rfl ?_
    rw [hband] at h1 h2
    exact ⟨Real.arctan_strictMono.le_iff_le.1 (by linarith),
      Real.arctan_strictMono.le_iff_le.1 (by linarith)⟩
  · simp only [f', ← hc, add_sub_cancel_right]
    exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

end IsBandModel

end Skein.SLnTriangle
