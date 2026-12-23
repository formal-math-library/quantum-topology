/-
Ratios of systems of orientations of discs under a diffeomorphism of the target.
-/
import Canon.Lemmas.FloerApplications.Sutured.OrientationPullback
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.FloerApplications.Signs.PathCongr
import Canon.Lemmas.FloerApplications.Signs.RatioSign

/-!
# Ratios of orientations under a diffeomorphism

Let a diffeomorphism carry two subsets to two others, with a coherent system of orientations of
discs for each pair.  The systems may have a ratio over a class and its image: one sign by which
they differ at all representatives.  Ratios multiply under composites, they are unique, and the
signs of holomorphic discs and of their images differ by them.

## Main definitions

* `RefinedNotions.SignedNaturality.HasImageRatio`: the ratio over a class and its image.

## Main results

* `RefinedNotions.SignedNaturality.HasImageRatio.trans`: composites.
* `RefinedNotions.SignedNaturality.HasImageRatio.unique`: there is one ratio.
* `RefinedNotions.SignedNaturality.HasImageRatio.diskSign_eq`: the signs of discs.
-/

open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation
open FarFloer.Signs FarFloer.Sutured FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X X' X'' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X'] [TopologicalSpace X'']
  [ChartedSpace (Fin d → ℂ) X''] {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {Ψ : X' ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X''}
  {Ta Tb : Set X} {Ta' Tb' : Set X'} {Ta'' Tb'' : Set X''}

/-- The representative carried by a composite. -/
theorem pushRep_trans (r : StripRep d X) : pushRep (Φ.trans Ψ) r = pushRep Ψ (pushRep Φ r) := by
  have h1 : ∀ m : X, diffeoDeriv (Φ.trans Ψ) m = (diffeoDeriv Ψ (Φ m)).comp (diffeoDeriv Φ m) :=
    fun m => mfderiv_comp m (Ψ.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) _)
  have h2 : ∀ m : X'', diffeoDeriv (Φ.trans Ψ).symm m =
      (diffeoDeriv Φ.symm (Ψ.symm m)).comp (diffeoDeriv Ψ.symm m) :=
    fun m => mfderiv_comp m (Φ.symm.mdifferentiable (by simp) _)
      (Ψ.symm.mdifferentiable (by simp) _)
  refine Prod.ext rfl (Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) rfl))
  · exact congrArg (ContinuousLinearMap.comp · (r.frame p)) (h1 _)
  · refine (congrArg ((r.coframe p).comp ·) (h2 _)).trans ?_
    have e : ∀ m m' : X', m = m' → ∀ L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (r.coframe p).comp ((diffeoDeriv Φ.symm m).comp L) =
        ((r.coframe p).comp (diffeoDeriv Φ.symm m')).comp L := by
      rintro m _ rfl L
      rfl
    exact e _ _ (Ψ.symm_apply_apply _) _

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'']

/-- Over the class `φ` and its image under `Φ` the system `o'` is `ε` times the system `o`. -/
def HasImageRatio (hα : Φ '' Ta = Ta') (hβ : Φ '' Tb = Tb')
    (o : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X | IsTamedPath Ta Tb J} Ta Tb)
    (o' : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X' | IsTamedPath Ta' Tb' J}
      Ta' Tb') {x y : ↥(Ta ∩ Tb)} (φ : WhitneyClass Ta Tb (x : X) y) (ε : ℤˣ) : Prop :=
  ∀ ⦃J J'⦄, IsTamedPath Ta Tb J → IsTamedPath Ta' Tb' J' → Intertwines Φ J J' →
    ∀ r : StripRep d X, r.IsOver φ → ∀ β : StripBorder d,
      β.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
        o'.sign (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y)
          (classImage hα hβ rfl rfl φ) J' (pushRep Φ r) β = ε * o.sign φ J r β

variable {hα : Φ '' Ta = Ta'} {hβ : Φ '' Tb = Tb'} {hα' : Ψ '' Ta' = Ta''} {hβ' : Ψ '' Tb' = Tb''}
  {o : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X | IsTamedPath Ta Tb J} Ta Tb}
  {o' : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X' | IsTamedPath Ta' Tb' J}
    Ta' Tb'}
  {o'' : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'' | IsTamedPath Ta'' Tb'' J}
    Ta'' Tb''}
  {x y : ↥(Ta ∩ Tb)} {φ : WhitneyClass Ta Tb (x : X) y} {ε ε' : ℤˣ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X''] in
/-- A path is tamed when one that agrees with it between zero and one is. -/
theorem isTamedPath_congr {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (h : EqOn J J' (Icc 0 1))
    (hJ : IsTamedPath Ta Tb J) : IsTamedPath Ta Tb J' := by
  obtain ⟨⟨h1, h2⟩, hf⟩ := hJ
  refine ⟨⟨fun s hs => h hs ▸ h1 s hs, h2.congr fun a ha => ?_⟩, fun x => ?_⟩
  · show _ = (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)
    rw [h ha.1]
  · obtain ⟨β, hβ, hpos, hab⟩ := hf x
    refine ⟨β, hβ, fun s hs v hv => ?_, hab⟩
    have := hpos s hs v hv
    unfold GLUB.flatPath at this ⊢
    rwa [← h hs]

/-- **Composites.** -/
theorem HasImageRatio.trans (h : HasImageRatio hα hβ o o' φ ε)
    (h' : HasImageRatio (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y) hα' hβ'
      o' o'' (classImage hα hβ rfl rfl φ) ε')
    (hΨ : ∀ J, IsTamedPath Ta'' Tb'' J → ∃ K, IsTamedPath Ta' Tb' K ∧ Intertwines Ψ K J)
    (h₁ : Φ.trans Ψ '' Ta = Ta'') (h₂ : Φ.trans Ψ '' Tb = Tb'') :
    HasImageRatio h₁ h₂ o o'' φ (ε * ε') := by
  intro J J'' hJ hJ'' hi r hr b hb
  obtain ⟨J', hJ', hi'⟩ := hΨ J'' hJ''
  have hd : ∀ (p : X) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p),
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ.trans Ψ) p v =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Ψ (Φ p)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ p v) := fun p v =>
    DFunLike.congr_fun (mfderiv_comp p (Ψ.mdifferentiable (by simp) _)
      (Φ.mdifferentiable (by simp) _)) v
  have hi₁ : Intertwines Φ J J' := fun s p v => by
    refine mfderiv_injective Ψ (Φ p) ?_
    rw [← hd, hi, hi', ← hd]
    rfl
  have hr' := isOver_pushRep hα hβ rfl rfl hr
  have e : classImage h₁ h₂ rfl rfl φ =
      classImage hα' hβ' rfl rfl (classImage hα hβ rfl rfl φ) := by
    induction φ using Quot.ind
    rfl
  have h3 := h' hJ' hJ'' hi' (pushRep Φ r) hr' b ((operator_pushRep hi₁ r).symm ▸ hb)
  rw [pushRep_trans, e, Units.val_mul, mul_comm (ε : ℤ), mul_assoc, ← h hJ hJ' hi₁ r hr b hb]
  exact h3

/-- **The signs of discs.** -/
theorem HasImageRatio.diskSign_eq (h : HasImageRatio hα hβ o o' φ ε)
    {J K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
    (hJ : IsTamedPath Ta Tb J) (hJ' : IsTamedPath Ta' Tb' J') (hK : EqOn K J (Icc 0 1))
    (hi : Intertwines Φ K J') (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    o'.diskSign (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y) J'
        (classImage hα hβ rfl rfl φ) (compEquiv Φ '' O) = ε * o.diskSign J φ O := by
  have hK' := isTamedPath_congr hK.symm hJ
  have hi' : ∀ L ∈ ({K} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)), Intertwines Φ L J' := by
    simpa using hi
  let p := pullbackOrientation (𝒥 := {K}) (P := fun _ => J') hα hβ (fun _ _ => hJ')
    continuousOn_const hi' o'
  let q := restrictPaths (𝒥 := {K}) o (singleton_subset_iff.2 hK')
  have h1 : p.diskSign K φ O = ε * q.diskSign K φ O :=
    diskSign_eq_mul_of_hasSignRatio (fun L r hL hr b hb => by
      obtain rfl := hL
      exact h hK' hJ' hi r hr b hb) K O
  have h2 : q.diskSign K φ O = o.diskSign K φ O :=
    diskSign_eq_of_sign_eq (o := o) (o' := q) hK' rfl (fun _ _ _ _ => rfl) O
  have h3 (ε : ℤ) := hasDiskSign_pullback_iff (φ := φ) (O := O) (ε := ε) hα hβ (𝒥 := {K})
    (P := fun _ => J') (fun _ _ => hJ') continuousOn_const hi' o' rfl
  rw [diskSign_congr_path o hK hK' hJ O, ← h2, ← h1]
  classical
  exact if_congr (h3 1).symm rfl (if_congr (h3 (-1)).symm rfl rfl)

/-- **The ratio is unique.** -/
theorem HasImageRatio.unique [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    (h : HasImageRatio hα hβ o o' φ ε) (h' : HasImageRatio hα hβ o o' φ ε')
    {F : FramedTori (d := d) Ta Tb} (hF : F.ExtendsLocally) (hfl : HasFlatCharts (d := d) Ta Tb)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
    (hJ : IsTamedPath Ta Tb J) (hJ' : IsTamedPath Ta' Tb' J') (hi : Intertwines Φ J J') :
    ε = ε' := by
  obtain ⟨k, R, r, -, hr, -⟩ := exists_isOver_static hfl hF x.2 y.2 φ 0
  obtain ⟨b, hb⟩ := hJ.exists_framing hF hr
  have e := (h hJ hJ' hi r hr b hb).symm.trans (h' hJ hJ' hi r hr b hb)
  refine Units.ext (mul_right_cancel₀ ?_ e)
  rcases o.sign_eq_one_or φ J r b hJ hr hb with e | e <;> simp [e]

end RefinedNotions.SignedNaturality
