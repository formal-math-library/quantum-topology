import Canon.Skein.SLn.Web
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Webs moved by ambient diffeotopies

A smooth family of diffeomorphisms of a thickened surface, starting at the identity and fixing
the points over the boundary, moves every web by an isotopy: the circles and edges are composed
with the diffeomorphisms and the framings are carried along by their differentials.

## Main results

* `Skein.IsWebParam.tangentMap_diffeomorph`: the image of the circles and edges of a web.
* `Skein.FramedWeb.exists_isotopic_tangentMap`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map carries the velocity of a path of tangent vectors by its differential. -/
theorem curveVelocity_tangentMap {Φ : M → N} {F : ℝ → TangentBundle J M} {s : Set ℝ} {t : ℝ}
    (hΦ : MDifferentiableAt J J' Φ (F t).proj)
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s t)
    (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) s t) :
    curveVelocity (fun t => tangentMap J J' Φ (F t)) s t =
      mfderiv J J' Φ (F t).proj (curveVelocity F s t) := by
  show mfderivWithin 𝓘(ℝ, ℝ) J' (Φ ∘ fun t => (F t).proj) s t (1 : ℝ) = _
  rw [mfderiv_comp_mfderivWithin t hΦ hF hs]
  rfl

end Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

omit [IsManifold I ∞ S] in
/-- A diffeomorphism which fixes the points over the boundary keeps the points over the interior
over the interior. -/
theorem fst_mem_interior_of_fix (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hfix : ∀ x : S × ℝ, x.1 ∈ I.boundary S → Φ x = x) {x : S × ℝ} :
    (Φ x).1 ∈ I.interior S ↔ x.1 ∈ I.interior S := by
  rw [← I.compl_boundary, mem_compl_iff, mem_compl_iff, not_iff_not]
  refine ⟨fun h => ?_, fun h => by rwa [hfix x h]⟩
  have hx : Φ x = x := Φ.injective (hfix _ h)
  rwa [hx] at h

omit [IsManifold I ∞ S] in
/-- A diffeomorphism which fixes the points over the boundary keeps the vertical vectors there. -/
theorem mfderiv_vertical_of_fix {Φ : S × ℝ → S × ℝ}
    (hΦ : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ)
    (hfix : ∀ x : S × ℝ, x.1 ∈ I.boundary S → Φ x = x) {x : S × ℝ} (hx : x.1 ∈ I.boundary S)
    (r : ℝ) : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ x ((0 : E), r) = ((0 : E), r) := by
  have hj : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun h : ℝ => (x.1, h)) x.2 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ)) x.2 (hΦ (x.1, x.2)) hj
  rw [show Φ ∘ (fun h : ℝ => (x.1, h)) = fun h : ℝ => (x.1, h) from
    funext fun h => hfix (x.1, h) hx, mfderiv_prod_right] at h
  have h2 := congr($h r)
  exact h2.symm

/-- **The image of a web.** A diffeomorphism fixing the points over the boundary carries
parametrised circles and edges of a web to parametrised circles and edges of a web. -/
theorem IsWebParam.tangentMap_diffeomorph (h : IsWebParam n c e)
    (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hfix : ∀ x : S × ℝ, x.1 ∈ I.boundary S → Φ x = x) :
    IsWebParam n (fun i t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (c i t))
      (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (e j t)) := by
  obtain ⟨hc, he, hcc, hce, hee, hbd, hht, hv⟩ := h
  have hΦd : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ :=
    Φ.mdifferentiable (by simp)
  have hinj : ∀ x, Function.Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ x) :=
    fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hcurve : ∀ (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ),
      UniqueMDiffOn 𝓘(ℝ, ℝ) s → IsFramedCurve F s →
      IsFramedCurve (fun t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (F t)) s := by
    intro F s hs hF
    refine ⟨Φ.contMDiff.comp_contMDiffOn hF.1,
      (Φ.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn hF.2.1, fun t ht => ?_⟩
    rw [curveVelocity_tangentMap (hΦd _) ((hF.1 t ht).mdifferentiableWithinAt (by simp)) (hs t ht)]
    refine LinearIndependent.pair_iff.2 fun a b hab =>
      LinearIndependent.pair_iff.1 (hF.2.2 t ht) a b ?_
    refine hinj (F t).proj ?_
    rw [map_zero, map_add, map_smul, map_smul]
    exact hab
  have hI : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)
  have hend : ∀ x, endTime x ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hvel : ∀ x, endVelocity (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (e j t))
      x = mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (endFrame e x).proj (endVelocity e x) :=
    fun x => curveVelocity_tangentMap (hΦd _)
      (((he x.1).1.1 _ (hend x.2)).mdifferentiableWithinAt (by simp)) (hI _ (hend x.2))
  refine ⟨fun i => ⟨hcurve _ _ uniqueMDiffOn_univ (hc i).1,
      fun t => by simp only [(hc i).2.1 t],
      fun t => (fst_mem_interior_of_fix Φ hfix).2 ((hc i).2.2 t)⟩,
    fun j => ⟨hcurve _ _ hI (he j).1,
      fun t ht => (fst_mem_interior_of_fix Φ hfix).2 ((he j).2 t ht)⟩,
    fun i i' t t' h => hcc i i' t t' (Φ.injective h),
    fun i j t t' ht' h => hce i j t t' ht' (Φ.injective h),
    fun j j' t ht t' ht' h => (hee j j' t ht t' ht' (Φ.injective h)).imp_right fun h' =>
      ⟨h'.1, h'.2.1, (fst_mem_interior_of_fix Φ hfix).2 h'.2.2⟩,
    fun x hx => ?_, fun x y hx hy h1 h2 => ?_, fun x hx => ?_⟩
  · have hx' : (endFrame e x).proj.1 ∈ I.boundary S := by
      by_contra hcon
      rw [← I.compl_interior] at hx
      rw [← mem_compl_iff, I.compl_boundary] at hcon
      exact hx ((fst_mem_interior_of_fix Φ hfix).2 hcon)
    obtain ⟨r, hr, heq⟩ := hbd x hx'
    refine ⟨r, hr, ?_⟩
    show mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (endFrame e x).proj (endFraming e x) = _
    rw [heq]
    exact mfderiv_vertical_of_fix hΦd hfix hx' r
  · have hb : ∀ z, (Φ (endFrame e z).proj).1 ∈ I.boundary S →
        Φ (endFrame e z).proj = (endFrame e z).proj := fun z hz =>
      Φ.injective (hfix _ hz)
    have hx' := hb x hx
    have hy' := hb y hy
    change connectedComponentIn _ (Φ (endFrame e x).proj).1 =
      connectedComponentIn _ (Φ (endFrame e y).proj).1 at h1
    change (Φ (endFrame e x).proj).2 = (Φ (endFrame e y).proj).2 at h2
    change (Φ (endFrame e x).proj).1 ∈ I.boundary S at hx
    change (Φ (endFrame e y).proj).1 ∈ I.boundary S at hy
    rw [hx'] at h1 h2 hx
    rw [hy'] at h1 h2 hy
    exact hht x y hx hy h1 h2
  · obtain ⟨hcard, hall⟩ := hv x ((fst_mem_interior_of_fix Φ hfix).1 hx)
    have hiff : ∀ y, (endFrame (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (e j t))
        y).proj = (endFrame (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (e j t))
        x).proj ↔ (endFrame e y).proj = (endFrame e x).proj := fun y =>
      ⟨fun h => Φ.injective h, fun h => congrArg Φ h⟩
    refine ⟨by simp only [hiff, hcard], fun y hy => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hall y ((hiff y).1 hy)
    refine ⟨h1, congrArg (tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ) h2,
      h3.imp_right fun h3 a r ha heq => h3 a r ha ?_⟩
    rw [hvel, hvel, (hiff y).1 hy] at heq
    refine hinj (endFrame e x).proj ?_
    rw [heq]
    exact ((map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).symm

/-- The differentials of the members of a smooth family of maps act continuously on tangent
vectors, jointly with the parameter. -/
theorem continuous_tangentMap_family {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {T : Type*}
    [TopologicalSpace T] [ChartedSpace H' T] [IsManifold I' ∞ T] {Ψ : ℝ → S × ℝ → T × ℝ}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I'.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Ψ q.1 q.2) :
    Continuous fun q : ℝ × TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      tangentMap (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) (Ψ q.1) q.2 := by
  have h0 : Continuous fun u : ℝ => (⟨u, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)) (IB := 𝓘(ℝ, ℝ)) (n := 0)).continuous
  have h1 : Continuous fun q : ℝ × TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      tangentMap (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I'.prod 𝓘(ℝ, ℝ))
        (fun q : ℝ × S × ℝ => Ψ q.1 q.2)
        ((equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)).symm (⟨q.1, 0⟩, q.2)) :=
    (hΨ.continuous_tangentMap (by simp)).comp
      ((contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
        ((h0.comp continuous_fst).prodMk continuous_snd))
  refine h1.congr fun ⟨u, p⟩ => ?_
  have hd : MDifferentiable (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I'.prod 𝓘(ℝ, ℝ))
      fun q : ℝ × S × ℝ => Ψ q.1 q.2 := hΨ.mdifferentiable (by simp)
  have hj : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ)))
      fun y : S × ℝ => (u, y) := mdifferentiable_const.prodMk mdifferentiable_id
  have := congrFun (tangentMap_comp hd hj) p
  simp only [Function.comp_def, tangentMap_prod_right] at this
  exact this.symm

/-- **Isotopy by an ambient diffeotopy.** A smooth family of diffeomorphisms starting at the
identity and fixing the points over the boundary carries a web to an isotopic web, parametrised
by the images of its circles and edges. -/
theorem FramedWeb.exists_isotopic_tangentMap {W : FramedWeb I S n}
    {s : Fin nE → Bool → Fin n} (h : IsWebParam n c e) (hfr : W.frames = webFrames c e)
    (hvx : W.vertices = webVertices e) (hst : W.states = webStates e s)
    {Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Ψ q.1 q.2) (h0 : ∀ x, Ψ 0 x = x)
    (hfix : ∀ v x, x.1 ∈ I.boundary S → Ψ v x = x) :
    ∃ W' : FramedWeb I S n, W.Deformation W' ∧
      W'.frames = webFrames
        (fun i t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 1) (c i t))
        (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 1) (e j t)) ∧
      W'.vertices =
        webVertices (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 1) (e j t)) ∧
      W'.states =
        webStates (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 1) (e j t)) s := by
  refine ⟨⟨_, _, _, nC, nE, _, _, s, h.tangentMap_diffeomorph (Ψ 1) (hfix 1), rfl, rfl, rfl⟩,
    ⟨nC, nE, fun u i t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ u) (c i t),
      fun u j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ u) (e j t), s,
      fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩,
      fun u _ => h.tangentMap_diffeomorph (Ψ u) (hfix u), ?_, ?_, ?_, rfl, rfl, rfl⟩,
    rfl, rfl, rfl⟩
  · refine hΨ.comp (f := fun p : ℝ × ℝ => (p.1, (c i p.2).proj)) ?_
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk ((contMDiffOn_univ.1 (h.1 i).1.1).comp contMDiff_snd)
  · exact (continuous_tangentMap_family (Ψ := fun u x => Ψ u x) hΨ).comp
      (continuous_fst.prodMk ((continuousOn_univ.1 (h.1 i).1.2.1).comp continuous_snd))
  · refine hΨ.comp_contMDiffOn (f := fun p : ℝ × ℝ => (p.1, (e j p.2).proj)) ?_
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_fst.prodMk ((h.2.1 j).1.1.comp contMDiffOn_snd fun q hq => hq.2)
  · exact (continuous_tangentMap_family (Ψ := fun u x => Ψ u x) hΨ).comp_continuousOn
      (continuousOn_fst.prodMk ((h.2.1 j).1.2.1.comp continuousOn_snd fun q hq => hq.2))
  all_goals
    have hid : (Ψ 0 : S × ℝ → S × ℝ) = id := funext h0
    simp only [hid, tangentMap_id, id_eq]
    first | exact hfr | exact hvx | exact hst

end Skein
