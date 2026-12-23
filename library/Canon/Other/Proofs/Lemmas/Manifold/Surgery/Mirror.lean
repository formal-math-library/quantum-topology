import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Knot.LinkingReflection
import Canon.Other.Proofs.Lemmas.Knot.MirrorSurface
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Unique
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Surgery on a mirror image

The mirror image of a link, with the opposite integers, gives by surgery the same manifold with
the opposite orientation.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Module

namespace Canon

open SphereThree Link

/-- The reflection of the three-sphere is smooth. -/
lemma contMDiff_sphereFlip : ContMDiff (𝓡 3) (𝓡 3) ∞ sphereFlip := by
  have hA : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
      (!₂[x 0, x 1, -x 2, x 3] : EuclideanSpace ℝ (Fin 4)) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (hA.contMDiff.comp contMDiff_coe_sphere) _

/-- The reflection of the three-sphere as a diffeomorphism. -/
def sphereFlipDiffeomorph : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree where
  toEquiv := sphereFlip.toEquiv
  contMDiff_toFun := contMDiff_sphereFlip
  contMDiff_invFun := contMDiff_sphereFlip

/-- The reflection of the three-sphere is an involution. -/
lemma sphereFlip_sphereFlip (q : SphereThree) : sphereFlip (sphereFlip q) = q :=
  sphereFlip.left_inv q

/-- A frame with one vector turned round is positive for the opposite orientation. -/
lemma IsPositiveFrame.update_neg {E ι : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq ι]
    {o : Orientation ℝ E ι} {v : ι → E} (h : IsPositiveFrame o v) (k : ι) :
    IsPositiveFrame (-o) (Function.update v k (-v k)) := by
  induction o using Module.Ray.ind with | h f hf =>
  rw [isPositiveFrame_rayOfNeZero] at h
  rw [isPositiveFrame_neg_rayOfNeZero, f.map_update_neg, Function.update_eq_self]
  linarith

namespace Link

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : Link}

/-- The reflected tubes are tubes around the mirror image. -/
theorem IsOpenTubeFamily.mirror {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτ : L.IsOpenTubeFamily τ) : L.mirror.IsOpenTubeFamily fun i p => zReflection (τ i p) := by
  obtain ⟨R, hR⟩ := zReflection_eq_linear
  have hinv : ∀ p, R (R p) = p := fun p => by rw [hR, zReflection_zReflection]
  exact
    { smooth := fun i => by rw [← hR]; exact R.contDiff.comp (hτ.smooth i)
      periodic := fun i t z => congrArg zReflection (hτ.periodic i t z)
      deriv_bijective := fun i p => by
        rw [← hR, show (fun p => R (τ i p)) = R ∘ τ i from rfl,
          (R.hasFDerivAt.comp p ((hτ.smooth i).differentiable (by simp) p).hasFDerivAt).fderiv]
        exact (Function.Involutive.bijective hinv).comp (hτ.deriv_bijective i p)
      eq_imp := fun i j p q e => hτ.eq_imp i j p q <| by
        simpa [zReflection_zReflection] using congrArg zReflection e
      core := fun i t => congrArg zReflection (hτ.core i t) }

/-- The reflected tubes realise the opposite integers. -/
theorem HasTubeFramings.mirror {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {f : Fin L.numComponents → ℤ} (h : L.HasTubeFramings τ f) :
    L.mirror.HasTubeFramings (fun i p => zReflection (τ i p)) (-f) := by
  obtain ⟨R, hR⟩ := zReflection_eq_linear
  refine ⟨h.1.mirror, fun i => ?_⟩
  obtain ⟨hd, hlk⟩ := h.2 i
  have hd' : AreDisjointLoops (L.mirror.curve i) fun t => zReflection (τ i (t, 1)) :=
    ⟨(L.mirror.smooth i).of_le (by simp), by
      rw [← hR]
      exact R.contDiff.comp hd.contDiff_right, L.mirror.periodic i,
      fun t => congrArg zReflection (hd.periodic_right t), fun s t e => hd.apply_ne s t
        ((zReflection_zReflection _).symm.trans
          ((congrArg zReflection e).trans (zReflection_zReflection _)))⟩
  refine ⟨hd', linkingNumber_eq_of_eq_intCast _ ?_⟩
  rw [show L.mirror.curve i = fun t => zReflection (L.curve i t) from rfl,
    gaussLinkingIntegral_zReflection (hd.contDiff_left.differentiable one_ne_zero)
      (hd.contDiff_right.differentiable one_ne_zero), ← linkingNumber_cast hd, hlk]
  exact (Int.cast_neg _).symm

/-- A surgery gluing composed with the reflection is one on the mirror image, for the opposite
orientation. -/
theorem IsSurgeryGluing.mirror {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M}
    (g : L.IsSurgeryGluing o τ ψ σ) :
    L.mirror.IsSurgeryGluing (-o) (fun i p => zReflection (τ i p)) (ψ ∘ sphereFlip) σ := by
  obtain ⟨R, hR⟩ := zReflection_eq_linear
  have hmem : ∀ q, q ∈ L.mirror.sphereImage ↔ sphereFlip q ∈ L.sphereImage := fun q => by
    rw [sphereImage_mirror]
    exact ⟨fun ⟨p, hp, e⟩ => by rwa [← e, sphereFlip_sphereFlip],
      fun hq => ⟨_, hq, sphereFlip_sphereFlip q⟩⟩
  refine
    { tubes := g.tubes.mirror
      exterior_localDiffeomorph := fun q hq =>
        (sphereFlipDiffeomorph.isLocalDiffeomorph q).comp
          (hg := g.exterior_localDiffeomorph _ ((hmem q).not.1 hq))
      exterior_injective := fun p hp q hq e => sphereFlip.injective
        (g.exterior_injective ((hmem p).not.1 hp) ((hmem q).not.1 hq) e)
      exterior_oriented := fun x hx => ?_
      solid_localDiffeomorph := g.solid_localDiffeomorph
      solid_periodic := g.solid_periodic
      gluing := fun i t u r hr => by
        simp [g.gluing i t u r hr, sphereFlip_toSphereThree, zReflection_zReflection]
      core_eq_imp := g.core_eq_imp
      core_notMem := fun i t => ?_
      cover := fun y => ?_ }
  · have hx' : zReflection x ∉ L.image := fun hm => hx <| by
      obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨i, t, (congrArg zReflection e).trans (zReflection_zReflection x)⟩
    have hq : toSphereThree (zReflection x) ∉ L.sphereImage := fun ⟨y, hy, e⟩ =>
      hx' (toSphereThree_injective e ▸ hy)
    have hF : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree)
        (zReflection x) :=
      ((g.exterior_localDiffeomorph _ hq).mdifferentiableAt (by simp)).comp _
        ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
    rw [show (ψ ∘ sphereFlip) (toSphereThree x) = ψ (toSphereThree (zReflection x)) from
      congrArg ψ (sphereFlip_toSphereThree x)]
    convert (g.exterior_oriented _ hx').update_neg (Fin.cast (by simp) (2 : Fin 3)) using 1
    · rfl
    funext j
    have e : (ψ ∘ sphereFlip) ∘ toSphereThree = (ψ ∘ toSphereThree) ∘ R := by
      funext p
      simp [hR, sphereFlip_toSphereThree]
    rw [e, differential_comp (by simpa [hR] using hF) R.mdifferentiableAt]
    have hd : differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) R x = R :=
      R.hasMFDerivAt.mfderiv
    rw [ContinuousLinearMap.comp_apply, hd]
    simp only [hR]
    have hj : ∀ k : Fin 3, zReflection (EuclideanSpace.single k 1) =
        if k = 2 then -EuclideanSpace.single k (1 : ℝ) else EuclideanSpace.single k 1 := fun k => by
      ext a; fin_cases k <;> fin_cases a <;> simp [zReflection]
    rw [hj]
    split_ifs with h2
    · obtain rfl : j = Fin.cast (by simp) (2 : Fin 3) := by
        simpa [Fin.ext_iff] using h2
      simp
    · rw [Function.update_of_ne (fun hj2 => h2 (by simp [hj2]))]
  · rintro ⟨q, hq, e⟩
    exact g.core_notMem i t ⟨_, (hmem q).not.1 hq, e⟩
  · rcases g.cover y with ⟨q, hq, e⟩ | h
    · refine .inl ⟨sphereFlip q, fun hm => hq ?_, by simp [sphereFlip_sphereFlip, e]⟩
      simpa [sphereFlip_sphereFlip] using (hmem _).1 hm
    · exact .inr h

/-- Surgery on the mirror image with the opposite integers gives the same manifold with the
opposite orientation. -/
theorem IsIntegralSurgery.mirror {f : Fin L.numComponents → ℤ} (h : L.IsIntegralSurgery f o) :
    L.mirror.IsIntegralSurgery (-f) (-o) :=
  let ⟨_, _, _, hτ, g⟩ := h
  ⟨_, _, _, hτ.mirror, g.mirror⟩

end Link

end Canon

end
