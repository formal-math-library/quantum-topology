/-
A framed arc that moves in a coordinate ball of a thickened surface is an isotopy of webs.
-/
import Canon.Lemmas.Checks.FramedArcExtension
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionInteriorEdge
import Canon.Lemmas.Skein.MarkedEnds
import Canon.Lemmas.Skein.SLnSkein.StackRelators
import Canon.Lemmas.Skein.SLnWeb.StandardBall

/-!
# Framed arcs that move in a ball

A framed arc of space runs along the first axis, except for a loop that moves in the open cube.
If a web is this arc inside a coordinate ball of the thickened surface, then the motion of the arc
is an isotopy of the web, which keeps the web outside the ball.

## Main definitions

* `Skein.SLnCut.arcPicture`: the picture of a framed arc of space.
* `Skein.SLnCut.IsMovingArc`: a moving framed arc.

## Main results

* `Skein.SLnCut.IsMovingArc.exists_isotopic`: the isotopy of webs.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.SLnCut

/-- The open cube, in triples. -/
def openCube : Set (ℝ × ℝ × ℝ) :=
  Ioo (-3) 3 ×ˢ Ioo (-3) 3 ×ˢ Ioo (-3) 3

/-- The open cube is open. -/
theorem isOpen_openCube : IsOpen openCube :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- The picture of an arc of space with a framing, both given by triples. -/
def arcPicture (c ν : ℝ → ℝ × ℝ × ℝ) : Set (TangentPair (𝓡 3) Coords) :=
  framedPoints (fun t => ⟨TangleB.tripleOfEuclid.symm (c t),
    (TangleB.tripleOfEuclid.symm (ν t) : Coords)⟩) univ

/-- A moving framed arc: it runs along the first axis except at the times in `[-1, 1]`, at which
it moves in the open cube. -/
structure IsMovingArc (c ν : ℝ → ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff_curve : ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 q.2
  contDiff_framing : ContDiff ℝ ∞ fun q : ℝ × ℝ => ν q.1 q.2
  curve_eq : ∀ s, ∀ t ∉ Icc (-1 : ℝ) 1, c s t = (t, 0, 0)
  framing_eq : ∀ s, ∀ t ∉ Icc (-1 : ℝ) 1, ν s t = ν 0 t
  mem_openCube : ∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, c s t ∈ openCube
  linearIndependent : ∀ s t, LinearIndependent ℝ ![deriv (c s) t, ν s t]
  injective : ∀ s, Injective (c s)

/-- A framed curve of space as the picture of an arc. -/
theorem framedPoints_eq_arcPicture {γ w : ℝ → Coords} {c ν : ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ t, TangleB.tripleOfEuclid (γ t) = c t) (hw : ∀ t, TangleB.tripleOfEuclid (w t) = ν t) :
    framedPoints (fun t => (⟨γ t, w t⟩ : TangentBundle (𝓡 3) Coords)) univ = arcPicture c ν := by
  obtain rfl : γ = fun t => TangleB.tripleOfEuclid.symm (c t) :=
    funext fun t => TangleB.tripleOfEuclid.eq_symm_apply.2 (hγ t)
  obtain rfl : w = fun t => TangleB.tripleOfEuclid.symm (ν t) :=
    funext fun t => TangleB.tripleOfEuclid.eq_symm_apply.2 (hw t)
  rfl

/-- The members of the picture of an arc. -/
theorem mem_arcPicture_iff {c ν : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c)
    {x : TangentPair (𝓡 3) Coords} : x ∈ arcPicture c ν ↔ ∃ t a b r : ℝ, 0 < a ∧ 0 < b ∧
      x = ⟨TangleB.tripleOfEuclid.symm (c t),
        (a • TangleB.tripleOfEuclid.symm (deriv c t) : Coords),
        (b • TangleB.tripleOfEuclid.symm (ν t) + r • TangleB.tripleOfEuclid.symm (deriv c t) :
          Coords)⟩ := by
  have hv : ∀ t, @Eq Coords (curveVelocity (J := 𝓡 3) (M := Coords)
      (fun t => ⟨TangleB.tripleOfEuclid.symm (c t), (TangleB.tripleOfEuclid.symm (ν t) : Coords)⟩)
      univ t) (TangleB.tripleOfEuclid.symm (deriv c t)) := fun t => by
    rw [curveVelocity, mfderivWithin_univ, mfderiv_eq_fderiv]
    exact TangleB.deriv_tripleOfEuclid_symm_comp hc t
  constructor
  · rintro ⟨t, -, a, b, r, ha, hb, rfl⟩
    exact ⟨t, a, b, r, ha, hb, tangentPair_ext rfl (congrArg (a • · : Coords → Coords) (hv t))
      (congrArg (fun v : Coords => b • TangleB.tripleOfEuclid.symm (ν t) + r • v) (hv t))⟩
  · rintro ⟨t, a, b, r, ha, hb, rfl⟩
    exact ⟨t, mem_univ t, a, b, r, ha, hb, tangentPair_ext rfl
      (congrArg (a • · : Coords → Coords) (hv t)).symm
      (congrArg (fun v : Coords => b • TangleB.tripleOfEuclid.symm (ν t) + r • v) (hv t)).symm⟩

/-- The differential of a map of triples in Euclidean coordinates. -/
theorem fderiv_tripleOfEuclid_conj {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : Differentiable ℝ Θ)
    (y v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun x => TangleB.tripleOfEuclid.symm (Θ (TangleB.tripleOfEuclid x)))
      (TangleB.tripleOfEuclid.symm y) (TangleB.tripleOfEuclid.symm v) =
        TangleB.tripleOfEuclid.symm (fderiv ℝ Θ y v) := by
  have h := TangleB.tripleOfEuclid.symm.hasFDerivAt.comp (TangleB.tripleOfEuclid.symm y)
    ((hΘ (TangleB.tripleOfEuclid (TangleB.tripleOfEuclid.symm y))).hasFDerivAt.comp
      (TangleB.tripleOfEuclid.symm y) TangleB.tripleOfEuclid.hasFDerivAt)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  refine (congrArg (fun L : Coords →L[ℝ] Coords => L (TangleB.tripleOfEuclid.symm v))
    h.fderiv).trans ?_
  simp

/-- The standard ball in triples. -/
theorem symm_mem_standardBall_iff (x : ℝ × ℝ × ℝ) :
    TangleB.tripleOfEuclid.symm x ∈ standardBall ↔ |x.1| ≤ 3 ∧ |x.2.1| ≤ 3 ∧ |x.2.2| ≤ 3 := by
  simp [standardBall, Fin.forall_fin_succ, TangleB.tripleOfEuclid]

/-- The open cube is in the standard ball. -/
theorem symm_mem_standardBall {x : ℝ × ℝ × ℝ} (hx : x ∈ openCube) :
    TangleB.tripleOfEuclid.symm x ∈ standardBall :=
  (symm_mem_standardBall_iff x).2 ⟨abs_le.2 ⟨hx.1.1.le, hx.1.2.le⟩,
    abs_le.2 ⟨hx.2.1.1.le, hx.2.1.2.le⟩, abs_le.2 ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩

namespace IsMovingArc

variable {c ν : ℝ → ℝ → ℝ × ℝ × ℝ}

/-- The arc is in the standard ball at the times in `[-3, 3]`. -/
theorem mem_standardBall_iff (h : IsMovingArc c ν) (s t : ℝ) :
    TangleB.tripleOfEuclid.symm (c s t) ∈ standardBall ↔ t ∈ Icc (-3 : ℝ) 3 := by
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · exact iff_of_true (symm_mem_standardBall (h.mem_openCube s t ht))
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [symm_mem_standardBall_iff, h.curve_eq s t ht]
    simp [abs_le]

/-- A moving arc is run backwards. -/
theorem reverse (h : IsMovingArc c ν) : IsMovingArc (fun s => c (1 - s)) fun s => ν (1 - s) where
  contDiff_curve := h.contDiff_curve.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  contDiff_framing :=
    h.contDiff_framing.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  curve_eq s := h.curve_eq (1 - s)
  framing_eq s t ht := (h.framing_eq (1 - s) t ht).trans (h.framing_eq (1 - 0) t ht).symm
  mem_openCube s := h.mem_openCube (1 - s)
  linearIndependent s := h.linearIndependent (1 - s)
  injective s := h.injective (1 - s)

/-- A map that carries the arc in the ball to another one with its framing carries the picture to
the other one. -/
theorem image_arcPicture (h : IsMovingArc c ν) {Ξ : Coords → Coords}
    (hΞ : ∀ t ∈ Icc (-3 : ℝ) 3, Ξ (TangleB.tripleOfEuclid.symm (c 0 t)) =
      TangleB.tripleOfEuclid.symm (c 1 t) ∧
      fderiv ℝ Ξ (TangleB.tripleOfEuclid.symm (c 0 t))
        (TangleB.tripleOfEuclid.symm (deriv (c 0) t)) =
          TangleB.tripleOfEuclid.symm (deriv (c 1) t) ∧
      fderiv ℝ Ξ (TangleB.tripleOfEuclid.symm (c 0 t)) (TangleB.tripleOfEuclid.symm (ν 0 t)) =
        TangleB.tripleOfEuclid.symm (ν 1 t)) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) Ξ '' (arcPicture (c 0) (ν 0) ∩ pairsOver standardBall) =
      arcPicture (c 1) (ν 1) ∩ pairsOver standardBall := by
  have hcs : ∀ s, ContDiff ℝ ∞ (c s) := fun s =>
    h.contDiff_curve.comp (contDiff_const.prodMk contDiff_id)
  have key : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ a b r : ℝ, tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) Ξ
      ⟨TangleB.tripleOfEuclid.symm (c 0 t),
        (a • TangleB.tripleOfEuclid.symm (deriv (c 0) t) : Coords),
        (b • TangleB.tripleOfEuclid.symm (ν 0 t) +
          r • TangleB.tripleOfEuclid.symm (deriv (c 0) t) : Coords)⟩ =
      ⟨TangleB.tripleOfEuclid.symm (c 1 t),
        (a • TangleB.tripleOfEuclid.symm (deriv (c 1) t) : Coords),
        (b • TangleB.tripleOfEuclid.symm (ν 1 t) +
          r • TangleB.tripleOfEuclid.symm (deriv (c 1) t) : Coords)⟩ := fun t ht a b r => by
    obtain ⟨h1, h2, h3⟩ := hΞ t ht
    have h4 : @Eq (Coords →L[ℝ] Coords)
      (mfderiv (𝓡 3) (𝓡 3) Ξ (TangleB.tripleOfEuclid.symm (c 0 t)))
      (fderiv ℝ Ξ (TangleB.tripleOfEuclid.symm (c 0 t))) := mfderiv_eq_fderiv
    refine tangentPair_ext h1 ((congrArg (fun L : Coords →L[ℝ] Coords => L _) h4).trans ?_)
      ((congrArg (fun L : Coords →L[ℝ] Coords => L _) h4).trans ?_)
    · rw [map_smul, h2]
    · rw [map_add, map_smul, map_smul, h2, h3]
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
    obtain ⟨t, a, b, r, ha, hb, rfl⟩ := (mem_arcPicture_iff (hcs 0)).1 hx
    have ht := (h.mem_standardBall_iff 0 t).1 hxB
    rw [key t ht a b r]
    exact ⟨(mem_arcPicture_iff (hcs 1)).2 ⟨t, a, b, r, ha, hb, rfl⟩,
      (h.mem_standardBall_iff 1 t).2 ht⟩
  · rintro ⟨hx, hxB⟩
    obtain ⟨t, a, b, r, ha, hb, rfl⟩ := (mem_arcPicture_iff (hcs 1)).1 hx
    have ht := (h.mem_standardBall_iff 1 t).1 hxB
    exact ⟨_, ⟨(mem_arcPicture_iff (hcs 0)).2 ⟨t, a, b, r, ha, hb, rfl⟩,
      (h.mem_standardBall_iff 0 t).2 ht⟩, key t ht a b r⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {φ : Coords → S × ℝ} {W : FramedWeb (𝓡∂ 2) S n}

/-- **A moving arc in a ball is an isotopy of webs.**  The web outside the ball is kept. -/
theorem exists_isotopic (h : IsMovingArc c ν) (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hW : W.HasPicture φ standardBall (arcPicture (c 0) (ν 0)) ∅ fun _ => ∅) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧
      W'.HasPicture φ standardBall (arcPicture (c 1) (ν 1)) ∅ (fun _ => ∅) ∧
      FramedWeb.AgreeOutside (φ '' standardBall) W W' := by
  obtain ⟨Θ, hΘ, hΘc⟩ := FurtherNotions.exists_supportedFamily_framedArc isOpen_openCube (a := -3)
    (b := 3) h.contDiff_curve h.contDiff_framing
    (fun s t ht => ⟨(h.curve_eq s t ht).trans (h.curve_eq 0 t ht).symm, h.framing_eq s t ht⟩)
    h.mem_openCube (fun s t _ => h.linearIndependent s t) fun s => (h.injective s).injOn
  have h1 := hΘ.comp_equiv TangleB.tripleOfEuclid
  set Ξ : Coords → Coords := fun x =>
    TangleB.tripleOfEuclid.symm (Θ 1 (TangleB.tripleOfEuclid x)) with hΞ
  set U : Set Coords := TangleB.tripleOfEuclid ⁻¹' openCube with hU
  have hUB : U ⊆ standardBall := fun x hx => by
    simpa using symm_mem_standardBall (show TangleB.tripleOfEuclid x ∈ openCube from hx)
  have hΞB : Ξ '' standardBall = standardBall := by
    have h2 : Ξ ⁻¹' standardBall = standardBall := ext ((h1.mono hUB).mem_iff 1)
    rw [← h2, image_preimage_eq _ (h1.bijective 1).surjective, h2]
  -- the diffeotopy of the thickened surface
  obtain ⟨Φ, hΦ, hΦφ⟩ := h1.exists_isPush (q := φ) _
    (isOpen_openCube.preimage TangleB.tripleOfEuclid.continuous) hφ.1.contMDiffOn
    (fun z _ => hφ.2.1 z) (hφ.2.2.mono hUB)
  have hoff : ∀ y ∉ φ '' U, Φ y = y := fun y hy => hΦ.eq_of_notMem hy
  have hbd : ∀ x ∈ φ '' standardBall, x.1 ∉ (𝓡∂ 2).boundary S := fun x hx hxb =>
    disjoint_left.1 (hφ.disjoint_fst_preimage hxb) (image_subset_range _ _ hx) rfl
  obtain ⟨W', L, hWW', hf, hv, -, hLU, hag⟩ :=
    FurtherTheorems.SLnInjective.exists_isotopic_push (fun x hx => hbd x (image_mono hUB hx)) hΦ W
  have hst : ∀ (V : FramedWeb (𝓡∂ 2) S n) (k : Fin n), Disjoint (V.states k) (φ '' standardBall) :=
    fun V k => disjoint_left.2 fun x hx hxB => hbd x hxB (V.states_subset hx).2
  have hs : ∀ k, W'.states k = Φ '' W.states k := fun k => by
    have h2 := hag.2.2 k
    rw [((hst W k).mono_right (hLU.trans (image_mono hUB))).sdiff_eq_left,
      ((hst W' k).mono_right (hLU.trans (image_mono hUB))).sdiff_eq_left] at h2
    rw [← h2, image_congr fun x hx => hoff x fun hxU =>
      disjoint_left.1 (hst W k) hx (image_mono hUB hxU), image_id']
  -- the picture in the ball
  have hΞφ : EqOn (φ ∘ Ξ) (Φ ∘ φ) standardBall := fun z hz => by
    by_cases hzU : z ∈ U
    · exact (hΦφ z hzU).symm
    · rw [comp_apply, comp_apply, show Ξ z = z from h1.eq_of_notMem 1 hzU, hoff]
      rintro ⟨y, hy, he⟩
      exact hzU (hφ.2.2 (hUB hy) hz he ▸ hy)
  have hφd : MDifferentiable (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ := hφ.1.mdifferentiable (by simp)
  have hΞd : MDifferentiable (𝓡 3) (𝓡 3) Ξ :=
    ((h1.contDiff 1).differentiable (by simp)).mdifferentiable
  obtain ⟨h3, h4, -⟩ := (hW.image Φ hφd hf hv hs).congr SLnCounit.uniqueMDiffOn_standardBall
    ((Φ.mdifferentiable (by simp)).comp hφd) (hφd.comp hΞd) hΞφ
  rw [image_comp, hΞB] at h3 h4
  refine ⟨W', hWW', ⟨?_, ?_, fun k => ?_⟩, hag.mono (hLU.trans (image_mono hUB))⟩
  · rw [h3, tangentPairMap_comp hΞd hφd, image_comp, h.image_arcPicture fun t ht => ?_]
    have hd := fderiv_tripleOfEuclid_conj ((hΘ.contDiff 1).differentiable (by simp)) (c 0 t)
    exact ⟨by simp [hΞ, (hΘc t ht).1], by rw [hΞ, hd, (hΘc t ht).2.1],
      by rw [hΞ, hd, (hΘc t ht).2.2]⟩
  · rw [h4, empty_inter, image_empty, image_empty]
  · rw [empty_inter, image_empty]
    exact (hst W' k).inter_eq

end IsMovingArc

end Skein.SLnCut
