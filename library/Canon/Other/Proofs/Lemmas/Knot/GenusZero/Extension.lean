import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceDepth
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Region

/-!
# Extending a Seifert surface beyond its link

A Seifert surface is part of the zero set of one smooth function of space that is regular along
it. Near each of its points it is the half of that zero set on which a flattening height is
non-negative, so it sits in a connected open smooth surface, of which no non-empty compact piece
is open.

## Main results

* `SeifertSurface.exists_extension`: the surface beyond the link.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric

namespace Canon

section Pieces

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S T K : Set V}

omit [NormedSpace ℝ V] in
/-- A connected set that meets a compact piece of a surface open in it lies in the piece. -/
lemma subset_of_isCompact_of_mem_nhdsWithin (hK : IsCompact K) (hopen : ∀ x ∈ K, K ∈ 𝓝[S] x)
    (hT : IsPreconnected T) (hTS : T ⊆ S) (hne : (T ∩ K).Nonempty) : T ⊆ K := by
  choose! O hO hxO hOK using fun x hx => mem_nhdsWithin.1 (hopen x hx)
  refine fun y hy => by_contra fun hyK => ?_
  obtain ⟨z, hz, hzU, hzK⟩ := hT (⋃ x ∈ K, O x) Kᶜ (isOpen_biUnion hO)
    hK.isClosed.isOpen_compl
    (fun z _ => (em (z ∈ K)).imp (fun hzK => mem_biUnion hzK (hxO z hzK)) id)
    (hne.imp fun z hz => ⟨hz.1, mem_biUnion hz.2 (hxO z hz.2)⟩) ⟨y, hy, hyK⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzU
  exact hzK (hOK x hx ⟨hzx, hTS hz⟩)

/-- A patch shrinks to a patch of a part of the surface that is open at its centre. -/
lemma SurfacePatch.exists_restrict (φ : SurfacePatch S) (hTS : T ⊆ S) (hT : T ∈ 𝓝[S] φ 0) :
    ∃ ψ : SurfacePatch T, ψ 0 = φ 0 ∧ ∀ z, ∃ c > (0 : ℝ), ψ z = φ (c • z) := by
  obtain ⟨-, -, χ, hχ, hχ0, -, hχT, hχc⟩ := φ.exists_shrink hT
  refine ⟨{ toFun := φ.comp hχ
            contDiff := (φ.comp hχ).contDiff
            injective := (φ.comp hχ).injective
            injective_fderiv := (φ.comp hχ).injective_fderiv
            mem := fun z => hχT (mem_image_of_mem _ (mem_range_self z))
            exists_open_image := fun U hU => ?_ }, congrArg φ hχ0, fun z => ?_⟩
  · obtain ⟨W, hW, h⟩ := (φ.comp hχ).exists_open_image U hU
    refine ⟨W, hW, Subset.antisymm ?_ ((inter_subset_inter_left W hTS).trans h.symm.subset)⟩
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hχT (mem_image_of_mem _ (mem_range_self z)), (h.subset (mem_image_of_mem _ hz)).2⟩
  · obtain ⟨c, hc, e⟩ := hχc z
    exact ⟨c, hc, congrArg φ e⟩

/-- In a surface with a patch about each point, the components of an open part are open. -/
lemma connectedComponentIn_mem_nhdsWithin_of_patches
    (hS : ∀ x ∈ S, ∃ φ : SurfacePatch S, φ 0 = x)
    (hTS : T ⊆ S) (hT : ∀ x ∈ T, T ∈ 𝓝[S] x) {a x : V} (hx : x ∈ connectedComponentIn T a) :
    connectedComponentIn T a ∈ 𝓝[S] x := by
  have hxT := connectedComponentIn_subset T a hx
  obtain ⟨φ, rfl⟩ := hS x (hTS hxT)
  obtain ⟨ψ, hψ0, -⟩ := φ.exists_restrict hTS (hT _ hxT)
  rw [← hψ0] at hx hxT ⊢
  refine nhdsWithin_le_of_mem (hT _ hxT) (mem_of_superset
    (ψ.range_mem_nhdsWithin (mem_range_self 0)) ?_)
  rw [connectedComponentIn_eq hx]
  exact (isPreconnected_range ψ.continuous).subset_connectedComponentIn (mem_range_self 0)
    ψ.range_subset

end Pieces

namespace SeifertSurface

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane as `v₂ = 0`, with the imaginary part as height `v₀`. -/
def heightIncl : ℂ →L[ℝ] E3 :=
  Complex.imCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.reCLM.smulRight (EuclideanSpace.single 1 1)

/-- The point of the plane over which a point of space lies. -/
def heightProj : E3 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (1 : Fin 3)).smulRight 1 +
    (EuclideanSpace.proj (0 : Fin 3)).smulRight Complex.I

lemma heightIncl_apply (z : ℂ) :
    heightIncl z 0 = z.im ∧ heightIncl z 1 = z.re ∧ heightIncl z 2 = 0 := by
  simp [heightIncl]

lemma heightProj_heightIncl (z : ℂ) : heightProj (heightIncl z) = z := by
  obtain ⟨h0, h1, -⟩ := heightIncl_apply z
  apply Complex.ext <;> simp [heightProj, h0, h1]

lemma heightIncl_heightProj {v : E3} (hv : v 2 = 0) : heightIncl (heightProj v) = v := by
  obtain ⟨h0, h1, h2⟩ := heightIncl_apply (heightProj v)
  ext i
  fin_cases i
  · exact h0.trans (by simp [heightProj])
  · exact h1.trans (by simp [heightProj])
  · exact h2.trans hv.symm

variable {L : Link} (F : SeifertSurface L)

/-- A smooth function of space vanishing on the surface and regular along it. -/
lemma exists_equation : ∃ G : E3 → ℝ, ContDiff ℝ ∞ G ∧
    ∀ p ∈ F.carrier, G p = 0 ∧ fderiv ℝ G p ≠ 0 := by
  choose e he hxe hmem hnot using fun x : F.carrier => F.exists_sliceChart x.2
  have hR : ∀ x : F.carrier, ∃ r > (0 : ℝ), closedBall (x : E3) r ⊆ (e x).source := fun x =>
    nhds_basis_closedBall.mem_iff.1 ((e x).open_source.mem_nhds (hxe x))
  choose r hr hrs using hR
  let χ : ∀ x : F.carrier, ContDiffBump (x : E3) := fun x =>
    ⟨r x / 2, r x, half_pos (hr x), half_lt_self (hr x)⟩
  obtain ⟨T, hT⟩ := F.isCompact.elim_finite_subcover (fun x : F.carrier => ball (x : E3) (r x))
    (fun _ => isOpen_ball) fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, mem_ball_self (hr _)⟩
  set ψ : F.carrier → E3 → ℝ := fun x y => χ x y * e x y 2
  have hout : ∀ x y, y ∉ (e x).source → ψ x =ᶠ[𝓝 y] fun _ => 0 := fun x y hy => by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds fun h => hy (hrs x h)] with z hz
    simp only [ψ, (χ x).zero_of_le_dist (le_of_not_ge fun h => hz h), zero_mul]
  have hψ : ∀ x, ContDiff ℝ ∞ (ψ x) := fun x => contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ (e x).source
    · exact (χ x).contDiffAt.mul (((EuclideanSpace.proj (𝕜 := ℝ)
        (2 : Fin 3)).contDiff.contDiffAt).comp (f := e x) y
          ((he x).smooth.contDiffAt ((e x).open_source.mem_nhds hy)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hout x y hy)
  have hterm : ∀ x, ∀ p ∈ F.carrier,
      ψ x p = 0 ∧ 0 ≤ fderiv ℝ (ψ x) p (F.normal p) ∧
        (p ∈ ball (x : E3) (r x) → 0 < fderiv ℝ (ψ x) p (F.normal p)) := fun x p hp => by
    by_cases hpe : p ∈ (e x).source
    · have h2 : e x p 2 = 0 := (((he x).mem_iff p hpe).1 hp).1
      have hd := ((χ x).contDiff (n := 1)).differentiable one_ne_zero p
      have hd2 : HasFDerivAt (fun y => e x y 2)
          ((EuclideanSpace.proj (2 : Fin 3)).comp (fderiv ℝ (e x) p)) p :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp p
          (((he x).smooth.contDiffAt ((e x).open_source.mem_nhds hpe)).differentiableAt
            (by simp)).hasFDerivAt
      have hval : fderiv ℝ (ψ x) p (F.normal p) = χ x p * fderiv ℝ (e x) p (F.normal p) 2 := by
        rw [show ψ x = fun y => χ x y * e x y 2 from rfl,
          (hd.hasFDerivAt.fun_mul hd2).fderiv]
        simp [h2]
      refine ⟨by simp [ψ, h2], hval ▸ mul_nonneg (χ x).nonneg ((he x).normal_pos p hpe hp).le,
        fun hb => hval ▸ mul_pos ((χ x).pos_of_mem_ball hb) ((he x).normal_pos p hpe hp)⟩
    · have h := hout x p hpe
      refine ⟨h.eq_of_nhds, by simp [h.fderiv_eq],
        fun hb => absurd (hrs x (ball_subset_closedBall hb)) hpe⟩
  refine ⟨fun p => ∑ x ∈ T, ψ x p, ContDiff.sum fun x _ => hψ x, fun p hp =>
    ⟨Finset.sum_eq_zero fun x _ => (hterm x p hp).1, fun h0 => ?_⟩⟩
  have hpos : 0 < fderiv ℝ (fun p => ∑ x ∈ T, ψ x p) p (F.normal p) := by
    rw [fderiv_fun_sum fun x _ => (hψ x).differentiable (by simp) p, sum_apply]
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (hT hp)
    exact Finset.sum_pos' (fun x _ => (hterm x p hp).2.1) ⟨x, hx, (hterm x p hp).2.2 hpx⟩
  simp [h0] at hpos

/-- Coordinates of space in which a function is the last one and the surface is the closed upper
half of its zero set, with the link as edge. -/
structure IsExtensionChart (G : E3 → ℝ) (Φ : OpenPartialHomeomorph E3 E3) : Prop where
  smooth : ContDiffOn ℝ ∞ Φ Φ.source
  smooth_symm : ContDiffOn ℝ ∞ Φ.symm Φ.target
  last : ∀ y ∈ Φ.source, Φ y 2 = G y
  mem_iff : ∀ y ∈ Φ.source, y ∈ F.carrier ↔ G y = 0 ∧ 0 ≤ Φ y 0
  mem_image_iff : ∀ y ∈ Φ.source, y ∈ L.image ↔ G y = 0 ∧ Φ y 0 = 0

/-- Every point of the surface has such coordinates. -/
lemma exists_extensionChart {G : E3 → ℝ} (hG : ContDiff ℝ ∞ G)
    (hG0 : ∀ p ∈ F.carrier, G p = 0 ∧ fderiv ℝ G p ≠ 0) {x : E3} (hx : x ∈ F.carrier) :
    ∃ Φ, F.IsExtensionChart G Φ ∧ x ∈ Φ.source := by
  obtain ⟨e, he, hxe, -, -⟩ := F.exists_sliceChart hx
  set f : E3 → ℝ := fun v => G (e.symm v)
  have hf : ContDiffOn ℝ ∞ f e.target := hG.comp_contDiffOn he.smooth_symm
  set u := e x
  have hut : u ∈ e.target := e.map_source hxe
  obtain ⟨hu2, hu0⟩ := (he.mem_iff x hxe).1 hx
  have hfu : f u = 0 := by simp [f, u, e.left_inv hxe, (hG0 x hx).1]
  have hfd : ∀ v ∈ e.target, HasFDerivAt f (fderiv ℝ f v) v := fun v hv =>
    ((hf.contDiffAt (e.open_target.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  -- along the surface the function is constant
  have hflat : ∀ j : Fin 3, j ≠ 2 → fderiv ℝ f u (EuclideanSpace.single j 1) = 0 := fun j hj => by
    refine fderiv_apply_eq_zero (hfd u hut) hfu ?_
    have hl : Continuous fun t : ℝ => u + t • EuclideanSpace.single j (1 : ℝ) := by fun_prop
    filter_upwards [nhdsWithin_le_nhds
      ((hl.tendsto' 0 u (by simp)).eventually (e.open_target.mem_nhds hut)),
      self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    refine (hG0 _ ((he.mem_iff _ (e.map_target ht)).2 ?_)).1
    rw [e.right_inv ht]
    refine ⟨by simp [u, hu2, hj.symm], ?_⟩
    by_cases h : j = 0
    · subst h; simpa [u] using add_nonneg hu0 ht0.le
    · simp [u, hu0, Ne.symm h]
  set W := {v ∈ e.target | fderiv ℝ f v (EuclideanSpace.single 2 1) ≠ 0}
  have hW : IsOpen W :=
    (((hf.continuousOn_fderiv_of_isOpen e.open_target (by simp)).clm_apply
      continuousOn_const).isOpen_inter_preimage e.open_target isOpen_ne)
  have huW : u ∈ W := by
    refine ⟨hut, fun h2 => (hG0 x hx).2 ?_⟩
    have hz : fderiv ℝ f u = 0 := ContinuousLinearMap.ext fun v => by
      rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, EuclideanSpace.basisFun_apply]
      by_cases hj : j = 2
      · rw [hj, h2, smul_zero]
      · rw [hflat j hj, smul_zero]
    have hev : G =ᶠ[𝓝 x] f ∘ e := by
      filter_upwards [e.open_source.mem_nhds hxe] with y hy
      simp [f, e.left_inv hy]
    rw [(((hfd u hut).comp x ((he.smooth.contDiffAt (e.open_source.mem_nhds hxe)).differentiableAt
      (by simp)).hasFDerivAt).congr_of_eventuallyEq hev).fderiv, hz]
    simp
  -- the last coordinate is traded for the function
  set H : E3 → E3 := fun v => v + (f v - v 2) • EuclideanSpace.single 2 1
  have hH : ContDiffOn ℝ ∞ H e.target :=
    contDiffOn_id.add ((hf.sub (EuclideanSpace.proj (2 : Fin 3)).contDiff.contDiffOn).smul
      contDiffOn_const)
  have hHc : ∀ v, H v 0 = v 0 ∧ H v 1 = v 1 ∧ H v 2 = f v := fun v => by simp [H]
  have hequiv : ∀ v ∈ W, ∃ A : E3 ≃L[ℝ] E3, HasFDerivAt H (A : E3 →L[ℝ] E3) v := fun v hv => by
    set A : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 +
      (fderiv ℝ f v - EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single 2 1)
    have hA : HasFDerivAt H A v := (hasFDerivAt_id v).add
      (((hfd v hv.1).sub (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt).smul_const _)
    have hinj : Injective A := (injective_iff_map_eq_zero A).2 fun w hw => by
      have hw' : w + (fderiv ℝ f v w - w 2) • EuclideanSpace.single 2 (1 : ℝ) = 0 := by
        simpa [A] using hw
      have h0 : w 0 = 0 := by simpa using congrArg (fun z : E3 => z 0) hw'
      have h1 : w 1 = 0 := by simpa using congrArg (fun z : E3 => z 1) hw'
      have h2 : fderiv ℝ f v w = 0 := by simpa using congrArg (fun z : E3 => z 2) hw'
      have hw2 : w = w 2 • EuclideanSpace.single 2 1 := by
        ext i
        fin_cases i <;> simp [h0, h1]
      rw [hw2, map_smul, smul_eq_mul] at h2
      rw [hw2, (mul_eq_zero.1 h2).resolve_right hv.2, zero_smul]
    exact ⟨(LinearEquiv.ofBijective A.toLinearMap
      ⟨hinj, LinearMap.surjective_of_injective (f := A.toLinearMap) hinj⟩).toContinuousLinearEquiv,
      hA⟩
  obtain ⟨A, hA⟩ := hequiv u huW
  set h := ((hH.contDiffAt (e.open_target.mem_nhds hut)).toOpenPartialHomeomorph H hA
    (by simp)).restrOpen W hW with hh
  have hhW : h.source ⊆ W := by
    rw [hh, OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_right
  have huh : u ∈ h.source := by
    rw [hh, OpenPartialHomeomorph.restrOpen_source]
    exact ⟨(hH.contDiffAt (e.open_target.mem_nhds hut)).mem_toOpenPartialHomeomorph_source hA
      (by simp), huW⟩
  have hcoe : ⇑h = H := rfl
  set Ψ := e.trans h
  set flat : E3 → E3 := fun v => v - v 2 • EuclideanSpace.single 2 1
  have hflatc : ∀ v, flat v 0 = v 0 ∧ flat v 1 = v 1 ∧ flat v 2 = 0 := fun v => by simp [flat]
  set O := Ψ.source ∩ (e.source ∩ e ⁻¹' (flat ⁻¹' (e.target ∩ e.symm ⁻¹' Ψ.source)))
  have hO : IsOpen O := Ψ.open_source.inter (e.isOpen_inter_preimage
    ((e.isOpen_inter_preimage_symm Ψ.open_source).preimage
      (show Continuous flat by simp only [flat]; fun_prop)))
  have hxO : x ∈ O := by
    have hfl : flat u = u := by simp [flat, u, hu2]
    refine ⟨⟨hxe, huh⟩, hxe, ?_⟩
    show flat u ∈ e.target ∩ e.symm ⁻¹' Ψ.source
    rw [hfl]
    exact ⟨hut, by rw [mem_preimage, e.left_inv hxe]; exact ⟨hxe, huh⟩⟩
  refine ⟨Ψ.restrOpen O hO, ?_, by simpa [OpenPartialHomeomorph.restrOpen_source] using
    ⟨⟨hxe, huh⟩, hxO⟩⟩
  have hsrc : ∀ y ∈ (Ψ.restrOpen O hO).source, y ∈ e.source ∧ e y ∈ h.source ∧ y ∈ O := fun y hy => by
    rw [OpenPartialHomeomorph.restrOpen_source] at hy
    exact ⟨hy.1.1, hy.1.2, hy.2⟩
  have hval : ∀ y, Ψ.restrOpen O hO y = H (e y) := fun y => rfl
  have hG' : ∀ y ∈ e.source, f (e y) = G y := fun y hy => by simp [f, e.left_inv hy]
  have hmemF : ∀ y ∈ (Ψ.restrOpen O hO).source, y ∈ F.carrier ↔ G y = 0 ∧ 0 ≤ e y 0 := fun y hy => by
    obtain ⟨hye, hyh, hyΨ, -, hyt, hyt'⟩ := hsrc y hy
    refine ⟨fun hyF => ⟨(hG0 y hyF).1, ((he.mem_iff y hye).1 hyF).2⟩, fun ⟨hGy, h0⟩ => ?_⟩
    set y' := e.symm (flat (e y))
    have hy' : y' ∈ F.carrier := by
      rw [he.mem_iff y' (e.map_target hyt), e.right_inv hyt]
      exact ⟨(hflatc _).2.2, (hflatc _).1.symm ▸ h0⟩
    have hΨ : Ψ y' = Ψ y := by
      show H (e y') = H (e y)
      ext i
      rw [e.right_inv hyt]
      obtain ⟨c0, c1, c2⟩ := hHc (flat (e y))
      obtain ⟨d0, d1, d2⟩ := hHc (e y)
      obtain ⟨f0, f1, -⟩ := hflatc (e y)
      fin_cases i
      · exact c0.trans (f0.trans d0.symm)
      · exact c1.trans (f1.trans d1.symm)
      · refine c2.trans (Eq.trans ?_ d2.symm)
        rw [hG' y hye, hGy]
        exact (hG0 y' hy').1
    rwa [← Ψ.injOn hyt' hyΨ hΨ]
  exact
    { smooth := (hH.comp he.smooth fun y hy => e.map_source hy).mono fun y hy => (hsrc y hy).1
      smooth_symm := fun v hv => by
        have hv' : v ∈ h.target ∧ h.symm v ∈ e.target := by
          have h1 : v ∈ Ψ.target := hv.1
          rwa [show Ψ = e.trans h from rfl, OpenPartialHomeomorph.trans_target] at h1
        obtain ⟨B, hB⟩ := hequiv _ (hhW (h.map_target hv'.1))
        exact ((he.smooth_symm.contDiffAt (e.open_target.mem_nhds hv'.2)).comp v
          (h.contDiffAt_symm hv'.1 hB
            (hH.contDiffAt (e.open_target.mem_nhds hv'.2)))).contDiffWithinAt
      last := fun y hy => by rw [hval, (hHc _).2.2, hG' y (hsrc y hy).1]
      mem_iff := fun y hy => by rw [hval, (hHc _).1]; exact hmemF y hy
      mem_image_iff := fun y hy => by
        rw [hval, (hHc _).1]
        refine ⟨fun hi => ⟨(hG0 y (F.image_subset hi)).1,
          (he.mem_image_iff (hsrc y hy).1 (F.image_subset hi)).1 hi⟩, fun ⟨hGy, h0⟩ => ?_⟩
        exact (he.mem_image_iff (hsrc y hy).1 ((hmemF y hy).2 ⟨hGy, h0.ge⟩)).2 h0 }

/-- The points of the zero set of a function that lie in extension charts. -/
def extensionSet (G : E3 → ℝ) : Set E3 :=
  {y | G y = 0 ∧ ∃ Φ, F.IsExtensionChart G Φ ∧ y ∈ Φ.source}

variable {F} {G : E3 → ℝ} {Φ : OpenPartialHomeomorph E3 E3}

/-- A patch of the zero set about each of its points in a chart; its upper half is the surface if
the centre lies on the link. -/
lemma IsExtensionChart.exists_patch (hΦ : F.IsExtensionChart G Φ) {y : E3} (hy : y ∈ Φ.source)
    (h2 : G y = 0) :
    ∃ φ : SurfacePatch (F.extensionSet G), φ 0 = y ∧
      (y ∈ L.image → ∀ z, (φ z ∈ F.carrier ↔ 0 ≤ z.im) ∧ (φ z ∈ L.image ↔ z.im = 0)) := by
  set c := heightProj (Φ y)
  have hc : heightIncl c = Φ y := heightIncl_heightProj (by rw [hΦ.last y hy, h2])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((Φ.open_target.preimage heightIncl.continuous).mem_nhds
      (show heightIncl c ∈ Φ.target from hc ▸ Φ.map_source hy))
  set ν := OpenPartialHomeomorph.univBall c r with hν
  have hνb : ∀ z, ν z ∈ ball c r := fun z => by
    rw [← OpenPartialHomeomorph.univBall_target c hr]
    exact ν.map_source (by simp [hν])
  have ht : ∀ z, heightIncl (ν z) ∈ Φ.target := fun z => hball (hνb z)
  set g : ℂ → E3 := fun z => Φ.symm (heightIncl (ν z))
  have hgs : ∀ z, g z ∈ Φ.source := fun z => Φ.map_target (ht z)
  have hgΦ : ∀ z, Φ (g z) = heightIncl (ν z) := fun z => Φ.right_inv (ht z)
  have hgG : ∀ z, G (g z) = 0 := fun z => by
    rw [← hΦ.last _ (hgs z), hgΦ, (heightIncl_apply _).2.2]
  have hsm : ContDiff ℝ ∞ g := hΦ.smooth_symm.comp_contDiff
    (heightIncl.contDiff.comp OpenPartialHomeomorph.contDiff_univBall) ht
  have hinv : LeftInverse (fun w => ν.symm (heightProj (Φ w))) g := fun z => by
    simp only [hgΦ, heightProj_heightIncl]
    exact ν.left_inv (by simp [hν])
  have hνsymm : ∀ z, DifferentiableAt ℝ ν.symm (ν z) := fun z =>
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)).contDiffAt
      (isOpen_ball.mem_nhds (hνb z))).differentiableAt (by simp)
  refine ⟨{ toFun := g
            contDiff := hsm
            injective := hinv.injective
            injective_fderiv := fun z => injective_fderiv_of_leftInverse
              (G := fun w => ν.symm (heightProj (Φ w)))
              (hsm.differentiable (by simp) z) ?_ (Eventually.of_forall hinv)
            mem := fun z => ⟨hgG z, Φ, hΦ, hgs z⟩
            exists_open_image := fun U hU => ?_ }, ?_, fun hyL z => ?_⟩
  · refine DifferentiableAt.comp (g := ν.symm) _ ?_ (heightProj.differentiableAt.comp _
      ((hΦ.smooth.contDiffAt (Φ.open_source.mem_nhds (hgs z))).differentiableAt (by simp)))
    rw [hgΦ, heightProj_heightIncl]
    exact hνsymm z
  · refine ⟨Φ.source ∩ Φ ⁻¹' (heightProj ⁻¹' (ν '' U)), Φ.isOpen_inter_preimage
      (((IsPlaneEmbedding.univBall c r).isOpenMap U hU).preimage heightProj.continuous),
      Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨hgG z, Φ, hΦ, hgs z⟩, hgs z, z, hz, by rw [hgΦ, heightProj_heightIncl]⟩
    · rintro w ⟨⟨hw, -⟩, hws, z, hz, e⟩
      refine ⟨z, hz, ?_⟩
      show Φ.symm (heightIncl (ν z)) = w
      rw [e, heightIncl_heightProj (by rw [hΦ.last w hws, hw]), Φ.left_inv hws]
  · show Φ.symm (heightIncl (ν 0)) = y
    rw [hν, OpenPartialHomeomorph.univBall_apply_zero, hc, Φ.left_inv hy]
  · have hc0 : c.im = 0 := by
      rw [← (heightIncl_apply c).1, hc]
      exact ((hΦ.mem_image_iff y hy).1 hyL).2
    have him : (ν z).im = r * (√(1 + ‖z‖ ^ 2))⁻¹ * z.im := by
      rw [hν, OpenPartialHomeomorph.univBall, dif_pos hr]
      change (r • ((√(1 + ‖z‖ ^ 2))⁻¹ • z) + c).im = _
      simp [hc0, mul_assoc]
    have hk : 0 < r * (√(1 + ‖z‖ ^ 2))⁻¹ := by positivity
    show (g z ∈ F.carrier ↔ _) ∧ (g z ∈ L.image ↔ _)
    rw [hΦ.mem_iff _ (hgs z), hΦ.mem_image_iff _ (hgs z), hgΦ, (heightIncl_apply _).1, him]
    simp [hgG, hk.ne', mul_nonneg_iff_of_pos_left hk]

/-- **A Seifert surface extends beyond its link** to a smooth surface in which no non-empty
compact piece is open. -/
theorem exists_extension (F : SeifertSurface L) :
    ∃ S : Set E3, IsSmoothSurface S ∧ F.carrier ⊆ S ∧
      (∀ K ⊆ S, IsCompact K → K.Nonempty → ∃ x ∈ K, K ∉ 𝓝[S] x) ∧
      (∀ x ∈ F.carrier, x ∉ L.image → F.carrier ∈ 𝓝[S] x) ∧
      ∀ x ∈ L.image, ∃ φ : SurfacePatch S, φ 0 = x ∧
        ∀ z, (φ z ∈ F.carrier ↔ 0 ≤ z.im) ∧ (φ z ∈ L.image ↔ z.im = 0) := by
  obtain ⟨G, hG, hG0⟩ := F.exists_equation
  set Z := F.extensionSet G
  have hFZ : F.carrier ⊆ Z := fun x hx => ⟨(hG0 x hx).1, F.exists_extensionChart hG hG0 hx⟩
  have hZ : ∀ x ∈ Z, ∃ φ : SurfacePatch Z, φ 0 = x := fun x ⟨hx, Φ, hΦ, hxs⟩ =>
    (hΦ.exists_patch hxs hx).imp fun _ h => h.1
  set k := L.curve ⟨0, F.numComponents_pos⟩ 0
  have hk : k ∈ L.image := mem_iUnion.2 ⟨_, mem_range_self 0⟩
  have hkF := F.image_subset hk
  obtain ⟨hk0, Φ, hΦ, hks⟩ := hFZ hkF
  obtain ⟨ψ, hψ0, hψ⟩ := hΦ.exists_patch hks hk0
  set p := ψ (-Complex.I)
  have hpF : p ∉ F.carrier := fun h => by
    have := (hψ hk _).1.1 h
    norm_num at this
  set A := Z \ {p}
  have hA : ∀ x ∈ A, A ∈ 𝓝[Z] x := fun x hx =>
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hx.2))
  have hFA : F.carrier ⊆ A := fun x hx => ⟨hFZ hx, fun h => hpF (h ▸ hx)⟩
  set S := connectedComponentIn A k
  have hSA : S ⊆ A := connectedComponentIn_subset A k
  have hSZ : S ⊆ Z := hSA.trans sdiff_subset
  have hSo : ∀ x ∈ S, S ∈ 𝓝[Z] x := fun x hx =>
    connectedComponentIn_mem_nhdsWithin_of_patches hZ sdiff_subset hA hx
  have hFS : F.carrier ⊆ S :=
    F.isConnected.isPreconnected.subset_connectedComponentIn hkF hFA
  have hSsurf : IsSmoothSurface S := fun x hx => by
    obtain ⟨φ, hφ0⟩ := hZ x (hSZ hx)
    obtain ⟨θ, hθ0, -⟩ := φ.exists_restrict hSZ (hφ0 ▸ hSo x hx)
    exact ⟨θ, 0, hθ0.trans hφ0⟩
  have hnc : ¬ IsCompact S := fun hS => by
    have hpC : p ∈ connectedComponentIn Z k :=
      (isPreconnected_range ψ.continuous).subset_connectedComponentIn ⟨0, hψ0⟩ ψ.range_subset
        (mem_range_self _)
    have hsub := subset_of_isCompact_of_mem_nhdsWithin hS hSo isPreconnected_connectedComponentIn
      (connectedComponentIn_subset Z k) ⟨k, mem_connectedComponentIn (hFZ hkF), hFS hkF⟩
    exact (hSA (hsub hpC)).2 rfl
  refine ⟨S, hSsurf, hFS, fun K hKS hK hne => ?_, fun x hx hxL => ?_, fun x hx => ?_⟩
  · by_contra! hcon
    refine hnc ((Subset.antisymm ?_ hKS) ▸ hK)
    exact subset_of_isCompact_of_mem_nhdsWithin hK hcon isPreconnected_connectedComponentIn
      Subset.rfl (hne.imp fun z hz => ⟨hKS hz, hz⟩)
  · obtain ⟨hx0, Φ', hΦ', hxs⟩ := hFZ hx
    have hpos : 0 < Φ' x 0 := ((hΦ'.mem_iff x hxs).1 hx).2.lt_of_ne' fun h0 =>
      hxL ((hΦ'.mem_image_iff x hxs).2 ⟨hx0, h0⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Φ'.open_source.mem_nhds hxs),
      mem_nhdsWithin_of_mem_nhds ((((EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 3)).continuous.continuousAt).comp (Φ'.continuousAt hxs)).eventually_const_lt hpos)]
      with w hw hws hw0
    exact (hΦ'.mem_iff w hws).2 ⟨(hSZ hw).1, le_of_lt hw0⟩
  · obtain ⟨hx0, Φ', hΦ', hxs⟩ := hFZ (F.image_subset hx)
    obtain ⟨φ, hφ0, hφ⟩ := hΦ'.exists_patch hxs hx0
    obtain ⟨θ, hθ0, hθ⟩ := φ.exists_restrict hSZ (hφ0 ▸ hSo x (hFS (F.image_subset hx)))
    refine ⟨θ, hθ0.trans hφ0, fun z => ?_⟩
    obtain ⟨c, hc, e⟩ := hθ z
    rw [e, (hφ hx _).1, (hφ hx _).2]
    simp [hc.ne', mul_nonneg_iff_of_pos_left hc]

end SeifertSurface

end Canon
