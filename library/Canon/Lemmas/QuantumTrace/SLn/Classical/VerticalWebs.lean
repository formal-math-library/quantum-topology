/-
Webs made of one vertically framed closed curve.
-/
import Canon.QuantumTrace.SLn.Monodromy
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Canon.Lemmas.Skein.SLnCut.GeneralPosition
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Webs made of one vertically framed closed curve

A smooth immersed closed curve `γ` of the interior of `S` with heights `h` which differ at the
double points gives a web of one circle with upward vertical framing.  Every vertically framed
knot is of this kind.  Two such webs are isotopic when they are joined by a smooth family of
them; in particular when the heights are in the same order at every double point, and when the
curve is moved by a diffeomorphism smoothly isotopic to the identity.

## Main definitions

* `Skein.verticalCurve γ h`: the curve `(γ, h)` with upward unit framing.

## Main results

* `Skein.isWebParam_verticalCurve`: it parametrises a web.
* `Skein.FramedWeb.IsVerticalKnot.exists_heights`: every vertically framed knot is of this kind.
* `Skein.FramedWeb.deformation_of_verticalFamily`: smooth families.
* `Skein.FramedWeb.deformation_of_order`: the heights matter only through their order at the
  double points.
* `Skein.FramedWeb.deformation_of_isSmoothlyIsotopicRefl`: moving the curve by an isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Bundle Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ}

variable (I) in
/-- The curve `(γ, h)` of the thickened surface with the upward unit framing. -/
def verticalCurve (γ : ℝ → S) (h : ℝ → ℝ) (t : ℝ) : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  TotalSpace.mk' (E × ℝ) (E := TangentSpace (I.prod 𝓘(ℝ, ℝ))) (γ t, h t) ((0 : E), (1 : ℝ))

omit [IsManifold I ∞ S] in
/-- The velocity of a curve with heights has the velocity of the curve as horizontal part. -/
theorem fst_curveVelocity {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hF : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun t => (F t).proj) (t : ℝ) :
    Prod.fst (curveVelocity F univ t : E × ℝ) =
      mfderiv 𝓘(ℝ, ℝ) I (fun t => (F t).proj.1) t (1 : ℝ) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) t :=
    hF.mdifferentiableAt (by simp)
  have h := mfderiv_comp t (g := Prod.fst) (mdifferentiableAt_fst (x := (F t).proj)) hd
  rw [mfderiv_fst] at h
  unfold curveVelocity
  rw [mfderivWithin_univ]
  exact (congr($h (1 : ℝ))).symm

/-- A smooth immersed curve with smooth heights and upward framing is a regular framed curve. -/
theorem isFramedCurve_verticalCurve {γ : ℝ → S} {h : ℝ → ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hh : ContDiff ℝ ∞ h) (hreg : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) :
    IsFramedCurve (verticalCurve I γ h) univ := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun t => (γ t, h t) :=
    hγ.prodMk hh.contMDiff
  refine ⟨hs.contMDiffOn,
    (SLnCut.continuous_verticalField.comp (hγ.continuous.prodMk hh.continuous)).continuousOn,
    fun t _ => LinearIndependent.pair_iff.2 fun a b hab => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : E × ℝ, v = curveVelocity (verticalCurve I γ h) univ t := ⟨_, rfl⟩
  have hab' : a • v + b • ((0 : E), (1 : ℝ)) = 0 := by
    rw [hv]
    exact hab
  have h1 : a • Prod.fst (curveVelocity (verticalCurve I γ h) univ t : E × ℝ) = 0 := by
    have := congrArg (Prod.fst : E × ℝ → E) hab'
    rw [← hv]
    simpa using this
  rw [fst_curveVelocity (F := verticalCurve I γ h) hs] at h1
  have ha : a = 0 := by
    rcases smul_eq_zero.1 h1 with ha | ha
    · exact ha
    · exact absurd (ContinuousLinearMap.ext_ring ha) (hreg t)
  refine ⟨ha, ?_⟩
  have h2 := congrArg (Prod.snd : E × ℝ → ℝ) hab'
  simpa [ha] using h2

/-- A smooth immersed closed curve of the interior with heights which differ at the double
points parametrises a web. -/
theorem isWebParam_verticalCurve {γ : ℝ → S} {h : ℝ → ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hh : ContDiff ℝ ∞ h) (hγp : Periodic γ 1) (hhp : Periodic h 1)
    (hreg : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hint : ∀ t, γ t ∈ I.interior S)
    (hsep : ∀ s s', γ s = γ s' → h s = h s' → ∃ k : ℤ, s' = s + k) :
    IsWebParam n (fun _ : Fin 1 => verticalCurve I γ h) (Fin.elim0 : Fin 0 → _) := by
  refine ⟨fun _ => ⟨isFramedCurve_verticalCurve hγ hh hreg, fun t => ?_, hint⟩,
    fun j => j.elim0, fun i i' t t' he => ?_, fun _ j => j.elim0, fun j => j.elim0,
    fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0⟩
  · exact congrArg (fun p : S × ℝ => TotalSpace.mk' (E × ℝ)
      (E := TangentSpace (I.prod 𝓘(ℝ, ℝ))) p ((0 : E), (1 : ℝ))) (Prod.ext (hγp t) (hhp t))
  · obtain ⟨e1, e2⟩ := Prod.mk.inj he
    exact ⟨Subsingleton.elim _ _, hsep t t' e1 e2⟩

omit [IsManifold I ∞ S] in
/-- A drawing without edges has no vertices. -/
theorem webVertices_elim0 :
    webVertices (Fin.elim0 : Fin 0 → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨_, x, _⟩ => x.1.elim0

omit [IsManifold I ∞ S] in
/-- A drawing without edges has no end points. -/
theorem webStates_elim0 (k : Fin n) :
    webStates (Fin.elim0 : Fin 0 → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (Fin.elim0 : Fin 0 → Bool → Fin n) k = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨_, x, _⟩ => x.1.elim0

/-- **The web of a vertically framed curve.** -/
theorem exists_framedWeb_verticalCurve {γ : ℝ → S} {h : ℝ → ℝ}
    (hp : IsWebParam n (fun _ : Fin 1 => verticalCurve I γ h) (Fin.elim0 : Fin 0 → _)) :
    ∃ W : FramedWeb I S n, W.frames =
        webFrames (fun _ : Fin 1 => verticalCurve I γ h) (Fin.elim0 : Fin 0 → _) ∧
      W.vertices = ∅ ∧ ∀ k, W.states k = ∅ :=
  ⟨⟨_, ∅, fun _ => ∅, 1, 0, _, _, Fin.elim0, hp, rfl, webVertices_elim0.symm,
    funext fun k => (webStates_elim0 k).symm⟩, rfl, rfl, fun _ => rfl⟩

namespace FramedWeb

/-- **The web of a vertically framed curve is a vertically framed knot.** -/
theorem isVerticalKnot_of_verticalCurve {W : FramedWeb I S n} {α : C(AddCircle (1 : ℝ), S)}
    {γ : ℝ → S} {h : ℝ → ℝ} (hγ : ∀ t : ℝ, γ t = α (t : AddCircle (1 : ℝ)))
    (hp : IsWebParam n (fun _ : Fin 1 => verticalCurve I γ h) (Fin.elim0 : Fin 0 → _))
    (hfr : W.frames = webFrames (fun _ : Fin 1 => verticalCurve I γ h) (Fin.elim0 : Fin 0 → _))
    (hv : W.vertices = ∅) (hst : ∀ k, W.states k = ∅) : W.IsVerticalKnot α :=
  ⟨verticalCurve I γ h, hp, hfr, hv, hst, fun t => ⟨hγ t, 1, one_pos, rfl⟩⟩

/-- **The heights of a vertically framed knot.**  A vertically framed knot over `α` is the web of
a vertically framed curve over `α`, and `α` is a smooth immersed curve of the interior. -/
theorem IsVerticalKnot.exists_heights {W : FramedWeb I S n} {α : C(AddCircle (1 : ℝ), S)}
    (hW : W.IsVerticalKnot α) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => α (t : AddCircle (1 : ℝ))) ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => α (t : AddCircle (1 : ℝ))) t ≠ 0) ∧
      (∀ t : ℝ, α (t : AddCircle (1 : ℝ)) ∈ I.interior S) ∧
      ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Periodic h 1 ∧
        (∀ s s' : ℝ, α (s : AddCircle (1 : ℝ)) = α (s' : AddCircle (1 : ℝ)) → h s = h s' →
          ∃ k : ℤ, s' = s + k) ∧
        W.frames = webFrames (fun _ : Fin 1 =>
          verticalCurve I (fun t : ℝ => α (t : AddCircle (1 : ℝ))) h) (Fin.elim0 : Fin 0 → _) ∧
        W.vertices = ∅ ∧ ∀ k, W.states k = ∅ := by
  obtain ⟨c, hp, hfr, hv, hst, hc⟩ := hW
  obtain ⟨⟨hcs, -, hci⟩, hcper, hcint⟩ := hp.1 0
  have hα : (fun t : ℝ => α (t : AddCircle (1 : ℝ))) = fun t => (c t).proj.1 :=
    funext fun t => (hc t).1.symm
  have hs : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun t => (c t).proj := contMDiffOn_univ.1 hcs
  rw [hα]
  refine ⟨contMDiff_fst.comp hs, fun t h0 => ?_, fun t => (hc t).1 ▸ hcint t,
    fun t => (c t).proj.2, contMDiff_iff_contDiff.1 (contMDiff_snd.comp hs),
    fun t => congrArg (fun x : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => x.proj.2) (hcper t),
    fun s s' e1 e2 => (hp.2.2.1 0 0 s s' (Prod.ext ?_ e2)).2, ?_, hv, hst⟩
  · obtain ⟨r, hr, hr2⟩ := (hc t).2
    have h1 : Prod.fst (curveVelocity c univ t : E × ℝ) = 0 := by
      rw [fst_curveVelocity hs, h0]
      rfl
    have hkey := LinearIndependent.pair_iff.1 (hci t (mem_univ t)) r
      (-(Prod.snd (curveVelocity c univ t : E × ℝ))) ?_
    · exact hr.ne' hkey.1
    · obtain ⟨v, hv'⟩ : ∃ v : E × ℝ, v = curveVelocity c univ t := ⟨_, rfl⟩
      rw [← hv'] at h1
      have h2 : r • v + -v.2 • ((0 : E), r) = 0 :=
        Prod.ext (by simp [h1]) (by simp; ring)
      rw [hv'] at h2
      rw [hr2]
      exact h2
  · rw [(hc s).1, (hc s').1]
    exact e1
  · rw [hfr]
    unfold webFrames
    congr 1
    refine iUnion_congr fun _ => ?_
    choose r hr hr2 using fun t => (hc t).2
    refine framedPoints_eq_of_framing (a := fun _ => 0) (b := r) (fun t _ => hr t)
      (fun t _ => rfl) fun t _ => ?_
    obtain ⟨v, hv'⟩ : ∃ v : E × ℝ, v = curveVelocity
        (verticalCurve I (fun t => (c t).proj.1) fun t => (c t).proj.2) univ t := ⟨_, rfl⟩
    have h3 : ((0 : E), r t) = r t • ((0 : E), (1 : ℝ)) + (0 : ℝ) • v := by simp
    rw [hv'] at h3
    exact (hr2 t).trans h3

/-- **Smooth families of vertically framed curves.**  A smooth family of immersed closed curves
of the interior with smooth heights which differ at the double points, for parameters in
`[0, 1]`, is a deformation between the webs of its ends. -/
theorem deformation_of_verticalFamily {W W' : FramedWeb I S n} {γ : ℝ → ℝ → S}
    {h : ℝ → ℝ → ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => γ p.1 p.2)
    (hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (hγp : ∀ u, Periodic (γ u) 1) (hhp : ∀ u, Periodic (h u) 1)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, mfderiv 𝓘(ℝ, ℝ) I (γ u) t ≠ 0)
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, γ u t ∈ I.interior S)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', γ u s = γ u s' → h u s = h u s' →
      ∃ k : ℤ, s' = s + k)
    (hfr : W.frames =
      webFrames (fun _ : Fin 1 => verticalCurve I (γ 0) (h 0)) (Fin.elim0 : Fin 0 → _))
    (hv : W.vertices = ∅) (hst : ∀ k, W.states k = ∅)
    (hfr' : W'.frames =
      webFrames (fun _ : Fin 1 => verticalCurve I (γ 1) (h 1)) (Fin.elim0 : Fin 0 → _))
    (hv' : W'.vertices = ∅) (hst' : ∀ k, W'.states k = ∅) : W.Deformation W' := by
  refine ⟨1, 0, fun u _ => verticalCurve I (γ u) (h u), fun _ => Fin.elim0, Fin.elim0,
    fun _ => ⟨hγ.prodMk hh.contMDiff,
      SLnCut.continuous_verticalField.comp (hγ.continuous.prodMk hh.continuous)⟩,
    fun j => j.elim0, fun u hu => ?_, hfr, hv.trans webVertices_elim0.symm,
    funext fun k => (hst k).trans (webStates_elim0 k).symm, hfr',
    hv'.trans webVertices_elim0.symm, funext fun k => (hst' k).trans (webStates_elim0 k).symm⟩
  have hincl : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (u, t) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  exact isWebParam_verticalCurve (hγ.comp hincl)
    (hh.comp (contDiff_const.prodMk contDiff_id)) (hγp u) (hhp u) (hreg u hu) (hint u hu)
    (hsep u hu)

/-- **The heights matter only through their order at the double points.** -/
theorem deformation_of_order {W W' : FramedWeb I S n} {γ : ℝ → S} {h η : ℝ → ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Periodic γ 1)
    (hreg : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hint : ∀ t, γ t ∈ I.interior S)
    (hh : ContDiff ℝ ∞ h) (hhp : Periodic h 1) (hη : ContDiff ℝ ∞ η) (hηp : Periodic η 1)
    (hord : ∀ s s', γ s = γ s' →
      (∃ k : ℤ, s' = s + k) ∨ (h s < h s' ∧ η s < η s') ∨ (h s' < h s ∧ η s' < η s))
    (hfr : W.frames =
      webFrames (fun _ : Fin 1 => verticalCurve I γ h) (Fin.elim0 : Fin 0 → _))
    (hv : W.vertices = ∅) (hst : ∀ k, W.states k = ∅)
    (hfr' : W'.frames =
      webFrames (fun _ : Fin 1 => verticalCurve I γ η) (Fin.elim0 : Fin 0 → _))
    (hv' : W'.vertices = ∅) (hst' : ∀ k, W'.states k = ∅) : W.Deformation W' := by
  refine deformation_of_verticalFamily (γ := fun _ => γ)
    (h := fun u s => (1 - u) * h s + u * η s) (hγ.comp contDiff_snd.contMDiff) (by fun_prop)
    (fun _ => hγp) (fun u s => by simp only [hhp s, hηp s]) (fun _ _ => hreg) (fun _ _ => hint)
    (fun u hu s s' e1 e2 => ?_) (by simpa using hfr) hv hst (by simpa using hfr') hv' hst'
  rcases hord s s' e1 with hk | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hk
  · rcases hu.1.eq_or_lt with h0 | h0
    · subst h0
      simp only [sub_zero, one_mul, zero_mul, add_zero] at e2
      exact absurd e2 h1.ne
    · have := mul_pos h0 (sub_pos.2 h2)
      have := mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 h1).le
      linarith
  · rcases hu.1.eq_or_lt with h0 | h0
    · subst h0
      simp only [sub_zero, one_mul, zero_mul, add_zero] at e2
      exact absurd e2 h1.ne'
    · have := mul_pos h0 (sub_pos.2 h2)
      have := mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 h1).le
      linarith

/-- **Moving the curve by an isotopy.**  A diffeomorphism smoothly isotopic to the identity
carries the web of a vertically framed curve to a web of the same isotopy class over the image
curve, with the same heights. -/
theorem deformation_of_isSmoothlyIsotopicRefl {W W' : FramedWeb I S n} {γ : ℝ → S} {h : ℝ → ℝ}
    {φ : S ≃ₘ⟮I, I⟯ S} (hφ : Manifold.IsSmoothlyIsotopicRefl φ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Periodic γ 1)
    (hreg : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hint : ∀ t, γ t ∈ I.interior S)
    (hh : ContDiff ℝ ∞ h) (hhp : Periodic h 1)
    (hsep : ∀ s s', γ s = γ s' → h s = h s' → ∃ k : ℤ, s' = s + k)
    (hfr : W.frames =
      webFrames (fun _ : Fin 1 => verticalCurve I γ h) (Fin.elim0 : Fin 0 → _))
    (hv : W.vertices = ∅) (hst : ∀ k, W.states k = ∅)
    (hfr' : W'.frames =
      webFrames (fun _ : Fin 1 => verticalCurve I (φ ∘ γ) h) (Fin.elim0 : Fin 0 → _))
    (hv' : W'.vertices = ∅) (hst' : ∀ k, W'.states k = ∅) : W.Deformation W' := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hφ.exists_family
  have e0 : (fun t => Ψ 0 (γ t)) = γ := funext fun t => h0 _
  have e1 : (fun t => Ψ 1 (γ t)) = φ ∘ γ := funext fun t => h1 _
  refine deformation_of_verticalFamily (γ := fun u t => Ψ u (γ t)) (h := fun _ => h) ?_
    (hh.comp contDiff_snd) (fun u t => congrArg (Ψ u) (hγp t)) (fun _ => hhp)
    (fun u _ t hz => ?_) (fun u _ t => ?_) (fun u _ s s' e e' => hsep s s' ((Ψ u).injective e) e')
    (by rw [e0]; exact hfr) hv hst (by rw [e1]; exact hfr') hv' hst'
  · refine hΨ.comp (f := fun p : ℝ × ℝ => (p.1, γ p.2)) ?_
    exact contDiff_fst.contMDiff.prodMk (hγ.comp contDiff_snd.contMDiff)
  · refine hreg t (ContinuousLinearMap.ext_ring ?_)
    refine ((Ψ u).mfderivToContinuousLinearEquiv (by simp) (γ t)).injective ?_
    have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) t ((Ψ u).contMDiff.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    rw [show (⇑(Ψ u) ∘ γ) = fun t => Ψ u (γ t) from rfl, hz] at h2
    exact (congr($h2 (1 : ℝ))).symm.trans (map_zero _).symm
  · have h2 := ((Ψ u).isLocalDiffeomorph).preimage_interior (n := ∞) (by simp)
    exact (Set.ext_iff.1 h2 (γ t)).2 (hint t)

end FramedWeb

end Skein
