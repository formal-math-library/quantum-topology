import Canon.Other.Proofs.Lemmas.Knot.Tube.CoreStraightening
import Canon.Other.Proofs.Lemmas.Knot.GenusCut.LevelField
import Canon.Other.Proofs.Lemmas.Knot.SmoothTube
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A tube adapted to a Seifert surface

A knot has an oriented tube which meets a Seifert surface of it exactly in the rays of one
direction, and on which a defining function of the surface is a positive multiple of the
imaginary part of the disc coordinate.

## Main results

* `Canon.SeifertSurface.eventually_mem_carrier_iff_eq_zero`: off the link the surface is locally
  the zero set of any defining function.
* `Canon.SeifertSurface.exists_adaptedTube`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff RealInnerProductSpace Real

namespace Canon

private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

private abbrev cylinder : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

/-- Two functions that change along a vector and vanish at a point: if the zero set of the first
lies in that of the second near the point, the two sets agree there. -/
theorem eventually_zero_of_zero_subset {f g : Space → ℝ} {x n : Space} (hn : ‖n‖ = 1)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hfx : f x = 0)
    (hfn : fderiv ℝ f x n ≠ 0) (hgn : fderiv ℝ g x n ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0) : ∀ᶠ y in 𝓝 x, g y = 0 → f y = 0 := by
  have hnn : ⟪n, n⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  let P : Space →L[ℝ] Space := ContinuousLinearMap.id ℝ Space - (innerSL ℝ n).smulRight n
  have hP : ∀ v, P v = v - ⟪n, v⟫ • n := fun v => rfl
  have hPn : ∀ v, ⟪n, P v⟫ = (0 : ℝ) := fun v => by
    rw [hP, inner_sub_right, real_inner_smul_right, hnn, mul_one, sub_self]
  have key : ∀ k : Space → ℝ, ContDiffAt ℝ ∞ k x → fderiv ℝ k x n ≠ 0 →
      ∃ Φ : OpenPartialHomeomorph Space Space, x ∈ Φ.source ∧ ⇑Φ = fun y => P y + k y • n := by
    intro k hk hkn
    have hd : HasFDerivAt (fun y => P y + k y • n) (P + (fderiv ℝ k x).smulRight n) x :=
      P.hasFDerivAt.add ((hk.differentiableAt (by simp)).hasFDerivAt.smul_const n)
    have hi : Injective (P + (fderiv ℝ k x).smulRight n).toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      replace hv : P v + fderiv ℝ k x v • n = 0 := hv
      have h0 : fderiv ℝ k x v = 0 := by
        have := congrArg (fun w => ⟪n, w⟫) hv
        simpa [inner_add_right, real_inner_smul_right, hPn, hn] using this
      rw [h0, zero_smul, add_zero, hP, sub_eq_zero] at hv
      rw [hv, map_smul, smul_eq_mul, mul_eq_zero] at h0
      rw [hv, h0.resolve_right hkn, zero_smul]
    let e := (LinearEquiv.ofBijective _
      ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩).toContinuousLinearEquiv
    have hc : ContDiffAt ℝ ∞ (fun y => P y + k y • n) x :=
      P.contDiff.contDiffAt.add (hk.smul contDiffAt_const)
    exact ⟨hc.toOpenPartialHomeomorph _ (f' := e) hd (by simp),
      hc.mem_toOpenPartialHomeomorph_source (f' := e) hd (by simp), rfl⟩
  obtain ⟨A, hxA, hA⟩ := key f hf hfn
  obtain ⟨B, hxB, hB⟩ := key g hg hgn
  have hW : A.source ∩ (B.source ∩ {y | f y = 0 → g y = 0}) ∈ 𝓝 x :=
    inter_mem (A.open_source.mem_nhds hxA) (inter_mem (B.open_source.mem_nhds hxB) h)
  have himg : A '' (A.source ∩ (B.source ∩ {y | f y = 0 → g y = 0})) ∈ 𝓝 (P x) := by
    have he : A x = P x := by simp [hA, hfx]
    rw [← he, ← A.map_nhds_eq hxA]
    exact image_mem_map hW
  filter_upwards [P.continuous.continuousAt himg, B.open_source.mem_nhds hxB]
    with y ⟨w, ⟨_, hwB, hwg⟩, hw⟩ hyB hy
  replace hw : P w + f w • n = P y := (congrFun hA w).symm.trans hw
  have h0 : f w = 0 := by
    have := congrArg (fun u => ⟪n, u⟫) hw
    simpa [inner_add_right, real_inner_smul_right, hPn, hn] using this
  rw [h0, zero_smul, add_zero] at hw
  exact B.injOn hwB hyB (by simp [hB, hw, hwg h0, hy]) ▸ h0

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L) {G : Space → ℝ} {x : Space}

/-- Off the link the surface is near each of its points the zero set of a defining function. -/
theorem eventually_mem_carrier_iff_eq_zero (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ y ∈ F.carrier, G y = 0) (hd : fderiv ℝ G x (F.normal x) ≠ 0) (hx : x ∈ F.carrier)
    (hxL : x ∉ L.image) : ∀ᶠ y in 𝓝 x, y ∈ F.carrier ↔ G y = 0 := by
  obtain ⟨U, hU, hxU, f, hf, he, hfd, -⟩ := F.exists_chart x hx hxL
  have hfx : f x = 0 := ((Set.ext_iff.1 he x).1 ⟨hx, hxU⟩).2
  have hmem : ∀ y ∈ U, f y = 0 → y ∈ F.carrier := fun y hy h =>
    ((Set.ext_iff.1 he y).2 ⟨hy, h⟩).1
  have h := eventually_zero_of_zero_subset (F.norm_normal x hx) (hf.contDiffAt (hU.mem_nhds hxU))
    hG.contDiffAt hfx hfd.ne' hd
    ((hU.eventually_mem hxU).mono fun y hy h => h0 y (hmem y hy h))
  filter_upwards [h, hU.mem_nhds hxU] with y hy hyU
  exact ⟨h0 y, fun h => hmem y hyU (hy h)⟩

/-- At the link the surface is not the whole zero set of a defining function. -/
theorem not_eventually_zero_subset_carrier (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ y ∈ F.carrier, G y = 0) {a : ℝ} (ha : a ≠ 0)
    (hd : ∀ v, fderiv ℝ G x v = a * ⟪F.normal x, v⟫) (hxL : x ∈ L.image) :
    ¬ ∀ᶠ y in 𝓝 x, G y = 0 → y ∈ F.carrier := fun hev => by
  have hx := F.image_subset hxL
  obtain ⟨V, hV, hxV, f, h, -, hh, hcar, himg, hn, hw⟩ := F.exists_adapted_chart hx
  obtain ⟨-, hhx⟩ := ((Set.ext_iff.1 himg x).1 ⟨hxL, hxV⟩).2
  have hext : IsLocalExtrOn h {z | G z = G x} x := Or.inl <| eventually_nhdsWithin_iff.2 <| by
    filter_upwards [hev, hV.mem_nhds hxV] with z hz hzV hzG
    rw [hhx]
    exact ((Set.ext_iff.1 hcar z).1 ⟨hz (hzG.trans (h0 x hx)), hzV⟩).2.2
  obtain ⟨c, hc⟩ := exists_eq_mul_of_isLocalExtrOn hext hG.contDiffAt
    (hh.contDiffAt (hV.mem_nhds hxV)) (n := F.normal x) (by
      rw [hd, F.inner_normal_self hx, mul_one]; exact ha)
  obtain ⟨w, hw1, hw2⟩ := hw x ⟨hxL, hxV⟩
  obtain ⟨hfn, hfd⟩ := hn x ⟨hx, hxV⟩
  rw [hfd, mul_eq_zero] at hw1
  rw [hc, hd, hw1.resolve_left hfn.ne', mul_zero, mul_zero] at hw2
  exact lt_irrefl _ hw2

end SeifertSurface

/-! ### Fibre coordinates near the core -/

/-- Coordinates in the discs of the solid torus, with zero on the core, can be straightened: some
open embedding turns them into a positive multiple of the disc coordinate. -/
theorem exists_fibre_straightening {φ : Circle × ℂ → ℂ} (hφ : ContMDiff cylinder 𝓘(ℝ, ℂ) ∞ φ)
    (h0 : ∀ z, φ (z, 0) = 0) (hd : ∀ z, Injective (fderiv ℝ (fun w => φ (z, w)) 0)) :
    ∃ (Q : Circle × ℂ → Circle × ℂ) (μ : ℂ → ℝ), IsOpenEmbedding Q ∧
      IsLocalDiffeomorph cylinder cylinder ∞ Q ∧ (∀ z, Q (z, 0) = (z, 0)) ∧
      ContDiff ℝ ∞ μ ∧ (∀ w, 0 < μ w) ∧ ∀ z w, φ (Q (z, w)) = μ w • w := by
  let P : Circle × ℂ → Circle × ℂ := fun q => (q.1, φ q)
  have hP : ContMDiff cylinder cylinder ∞ P := contMDiff_fst.prodMk hφ
  have hbij : ∀ z, Bijective (mfderiv cylinder cylinder P (z, 0)) := fun z => by
    have hPd := hP.mdifferentiableAt (by simp) (x := (z, (0 : ℂ)))
    let B : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
      mfderiv cylinder cylinder P (z, 0)
    show Bijective B
    suffices hi : Injective B.toLinearMap from ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
    refine (injective_iff_map_eq_zero _).2 fun v (hv : B v = 0) => ?_
    have h1 : v.1 = 0 := by
      have h := congrArg (fun T => T v) (mfderiv_comp (z, (0 : ℂ))
        (mdifferentiableAt_fst (I := 𝓡 1) (I' := 𝓘(ℝ, ℂ)) (x := P (z, 0))) hPd)
      simp only [comp_apply, mfderiv_fst] at h
      rw [show Prod.fst ∘ P = Prod.fst from rfl, mfderiv_fst] at h
      exact h.trans (congrArg Prod.fst hv)
    have hι : MDifferentiableAt 𝓘(ℝ, ℂ) cylinder (fun w : ℂ => (z, w)) (0 : ℂ) :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have e := mfderiv_comp (0 : ℂ)
      (mdifferentiableAt_snd (I := 𝓡 1) (I' := 𝓘(ℝ, ℂ)) (x := P (z, 0))) (hPd.comp (0 : ℂ) hι)
    rw [mfderiv_comp (0 : ℂ) hPd hι, mfderiv_snd, mfderiv_prod_right] at e
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Prod.snd ∘ P ∘ fun w : ℂ => (z, w)) (0 : ℂ) v.2 = (0 : ℂ) :=
      ((congrArg (fun T => T v.2) e).trans
        (congrArg (fun u => (B u).2) (Prod.ext h1.symm rfl : ((0 : _), v.2) = v))).trans
          (congrArg Prod.snd hv)
    rw [mfderiv_eq_fderiv] at h2
    exact Prod.ext h1 ((injective_iff_map_eq_zero _).1 (hd z) v.2 h2)
  let O : Set (Circle × ℂ) := {q | IsLocalDiffeomorphAt cylinder cylinder ∞ P q}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun q ⟨Φ, hq, he⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hq) fun q' hq' => ⟨Φ, hq', he⟩
  have hcore : univ ×ˢ {(0 : ℂ)} ⊆ O := fun q ⟨_, hq⟩ => by
    obtain ⟨z, w⟩ := q
    obtain rfl : w = 0 := hq
    exact isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem hP.contMDiffOn (hbij z)
  obtain ⟨T, hT, hTi⟩ := InjOn.exists_mem_nhdsSet (f := P) (s := univ ×ˢ {(0 : ℂ)})
    (fun q hq q' hq' e => Prod.ext (congrArg Prod.fst e :)
      ((hq.2 : q.2 = (0 : ℂ)).trans (hq'.2 : q'.2 = (0 : ℂ)).symm))
    (isCompact_univ.prod isCompact_singleton) (fun _ _ => hP.continuous.continuousAt)
    (fun q hq => by
      obtain ⟨Φ, hqΦ, he⟩ := hcore hq
      exact ⟨Φ.source, Φ.open_source.mem_nhds hqΦ,
        fun a ha b hb e => Φ.injOn ha hb ((he ha).symm.trans (e.trans (he hb)))⟩)
  set W := interior T ∩ O
  have hW : IsOpen W := isOpen_interior.inter hO
  have hcW : univ ×ˢ {(0 : ℂ)} ⊆ W :=
    subset_inter (subset_interior_iff_mem_nhdsSet.2 hT) hcore
  have hWi : InjOn P W := hTi.mono (inter_subset_left.trans interior_subset)
  have hinv : ∀ q ∈ W, map P (𝓝 q) = 𝓝 (P q) ∧
      ContMDiffAt cylinder cylinder ∞ (invFunOn P W) (P q) := fun q hq =>
    map_nhds_and_contMDiffAt_invFunOn hW hP.contMDiffOn hWi hq
      ((hq.2 : IsLocalDiffeomorphAt cylinder cylinder ∞ P q).mfderivToContinuousLinearEquiv
        (by simp)).bijective
  have hPW : IsOpen (P '' W) := isOpen_iff_mem_nhds.2 fun _ ⟨q, hq, e⟩ => by
    rw [← e, ← (hinv q hq).1]
    exact image_mem_map (hW.mem_nhds hq)
  obtain ⟨r, hr, hball⟩ := SolidTorus.exists_fibre_subset hPW fun z =>
    ⟨(z, 0), hcW ⟨trivial, rfl⟩, Prod.ext rfl (h0 z)⟩
  set b := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hbt : b.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  have hb : ∀ w, ‖b w‖ < r := fun w =>
    mem_ball_zero_iff.1 (hbt ▸ b.map_source (hbs ▸ mem_univ w))
  have hbμ : ∀ w, b w = (r * (√(1 + ‖w‖ ^ 2))⁻¹) • w := fun w => by
    simp only [b, OpenPartialHomeomorph.univBall, dif_pos hr]
    show OpenPartialHomeomorph.unitBallBall 0 r hr (OpenPartialHomeomorph.univUnitBall w) = _
    simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall_apply, mul_assoc]
  have hμ : ContDiff ℝ ∞ fun w : ℂ => r * (√(1 + ‖w‖ ^ 2))⁻¹ :=
    contDiff_const.mul (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w => by
      positivity).inv fun w => by positivity)
  let S : Circle × ℂ → Circle × ℂ := fun q => (q.1, b q.2)
  have hS : ∀ q, S q ∈ P '' W := fun q => hball q.1 (b q.2) (hb q.2).le
  have hPQ : ∀ q, P (invFunOn P W (S q)) = S q := fun q => invFunOn_eq (hS q)
  have hQW : ∀ q, invFunOn P W (S q) ∈ W := fun q => invFunOn_mem (hS q)
  have hSs : ContMDiff cylinder cylinder ∞ S :=
    contMDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.contMDiff.comp contMDiff_snd)
  have hQs : ContMDiff cylinder cylinder ∞ (invFunOn P W ∘ S) := fun q => by
    obtain ⟨u, hu, he⟩ := hS q
    exact ((he ▸ (hinv u hu).2 :)).comp q (hSs q)
  set V := W ∩ P ⁻¹' (univ ×ˢ ball 0 r)
  have hV : IsOpen V := hW.inter ((isOpen_univ.prod isOpen_ball).preimage hP.continuous)
  let D : PartialDiffeomorph cylinder cylinder (Circle × ℂ) (Circle × ℂ) ∞ :=
    { toFun := invFunOn P W ∘ S
      invFun := fun u => (u.1, b.symm (φ u))
      source := univ
      target := V
      map_source' := fun q _ => ⟨hQW q, by
        show P _ ∈ univ ×ˢ ball 0 r
        rw [comp_apply, hPQ]
        exact ⟨trivial, mem_ball_zero_iff.2 (hb q.2)⟩⟩
      map_target' := fun _ _ => trivial
      left_inv' := fun q _ => by
        show ((P _).1, b.symm (P _).2) = q
        rw [comp_apply, hPQ]
        exact Prod.ext rfl (b.left_inv (hbs ▸ mem_univ q.2))
      right_inv' := fun u ⟨hu, _, hu'⟩ => by
        show invFunOn P W (u.1, b (b.symm (φ u))) = u
        rw [b.right_inv (hbt ▸ hu')]
        exact hWi.leftInvOn_invFunOn hu
      open_source := isOpen_univ
      open_target := hV
      contMDiffOn_toFun := hQs.contMDiffOn
      contMDiffOn_invFun := contMDiffOn_fst.prodMk
        (OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp hφ.contMDiffOn
          fun u hu => hu.2.2) }
  have hQl : IsLocalDiffeomorph cylinder cylinder ∞ (invFunOn P W ∘ S) := fun q =>
    ⟨D, mem_univ q, fun _ _ => rfl⟩
  refine ⟨_, _, .of_continuous_injective_isOpenMap hQs.continuous (fun p q e => ?_)
    hQl.isLocalHomeomorph.isOpenMap, hQl, fun z => ?_, hμ, fun w => by positivity, fun z w => ?_⟩
  · exact (D.left_inv (mem_univ p)).symm.trans
      ((congrArg D.invFun e).trans (D.left_inv (mem_univ q)))
  · refine hWi (hQW (z, 0)) (hcW ⟨trivial, rfl⟩) ((hPQ _).trans (Prod.ext rfl ?_))
    simp [b, S, P, h0]
  · exact (congrArg Prod.snd (hPQ (z, w))).trans (hbμ w)

namespace SeifertSurface

variable {K : Knot} (F : SeifertSurface K.1)

/-- A knot has an oriented tube meeting a Seifert surface in the rays of the positive reals, on
which a defining function of the surface is a positive multiple of the imaginary part. -/
theorem exists_adaptedTube :
    ∃ (τ : Circle × ℂ → Space) (G : Space → ℝ) (μ : ℂ → ℝ),
      IsOpenEmbedding τ ∧ ContMDiff cylinder (𝓡 3) ∞ τ ∧ IsLocalDiffeomorph cylinder (𝓡 3) ∞ τ ∧
      IsOrientedTube (ManifoldOrientation.sphere 3) K.1.sphereImage (toSphereThree ∘ τ) ∧
      (∀ z w, τ (z, w) ∈ F.carrier ↔ w.im = 0 ∧ 0 ≤ w.re) ∧
      ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ (∀ x ∈ F.carrier, fderiv ℝ G x ≠ 0) ∧
      (∀ x ∈ F.carrier \ K.1.image, ∀ᶠ y in 𝓝 x, y ∈ F.carrier ↔ G y = 0) ∧
      ContDiff ℝ ∞ μ ∧ (∀ w, 0 < μ w) ∧ ∀ z w, G (τ (z, w)) = μ w * w.im := by
  obtain ⟨G, hGs, hGc, hG⟩ := F.exists_definingFunction
  have hG0 : ∀ y ∈ F.carrier, G y = 0 := fun y hy => (hG y hy).1
  have hGn : ∀ y ∈ F.carrier, fderiv ℝ G y (F.normal y) ≠ 0 := fun y hy => by
    obtain ⟨-, a, ha, h⟩ := hG y hy
    rw [h, F.inner_normal_self hy, mul_one]
    exact ha.ne'
  obtain ⟨T₀, hT₀, hc, hg⟩ := K.1.exists_tubeMaps
  have : Subsingleton (Fin K.1.numComponents) := Fin.subsingleton_iff_le_one.2 K.2.le
  let i : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq K.2.symm⟩
  obtain ⟨g, hgs, hgq, hgd⟩ := hg i
  set T := T₀ i
  have hTe : IsOpenEmbedding T := hT₀.comp (f := fun p : Circle × ℂ => (i, p))
    (.of_continuous_injective_isOpenMap (by fun_prop) (fun _ _ e => (Prod.ext_iff.1 e).2)
      fun s hs => by
        convert (isOpen_discrete ({i} : Set (Fin K.1.numComponents))).prod hs using 1
        ext ⟨j, z, w⟩
        simp [eq_comm, and_comm])
  have hTK : range (fun z => T (z, 0)) = K.1.image := by
    rw [Link.image, hc i]
    exact subset_antisymm (subset_iUnion (fun j => range (K.1.curve j)) i)
      (iUnion_subset fun j => by rw [Subsingleton.elim j i])
  have hcar₀ : ∀ z, T (z, 0) ∈ F.carrier := fun z => F.image_subset (hTK ▸ mem_range_self z)
  -- near each point of the circle the tube is read on the line
  have hTloc : ∀ z₀ : Circle, ∃ s : Circle → ℝ, ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ s z₀ ∧
      ∀ z w, T (z, w) = g (s z, w) := fun z₀ => by
    obtain ⟨s, hs, hse⟩ := exists_contMDiffAt_angle z₀
    exact ⟨s, hs, fun z w => by rw [← hgq (s z, w), hse]⟩
  have hTs : ContMDiff cylinder (𝓡 3) ∞ T := fun p => by
    obtain ⟨s, hs, hsT⟩ := hTloc p.1
    rw [show T = g ∘ fun q => (s q.1, q.2) from funext fun q => hsT q.1 q.2]
    exact (hgs.contMDiff _).comp p
      ((hs.comp p contMDiff_fst.contMDiffAt).prodMk_space contMDiff_snd.contMDiffAt)
  -- the gradient of the defining function in the discs
  set A : Circle → ℂ →L[ℝ] ℝ := fun z => fderiv ℝ (fun w => G (T (z, w))) 0
  have hGg : ContDiff ℝ ∞ (G ∘ g) := hGs.comp hgs
  have hA : ∀ z₀, ∃ s : Circle → ℝ, ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ s z₀ ∧
      (∀ z w, T (z, w) = g (s z, w)) ∧ ∀ z v, A z v = fderiv ℝ (G ∘ g) (s z, 0) (0, v) :=
    fun z₀ => by
      obtain ⟨s, hs, hsT⟩ := hTloc z₀
      refine ⟨s, hs, hsT, fun z v => ?_⟩
      have h : HasFDerivAt (fun w => G (T (z, w)))
          ((fderiv ℝ (G ∘ g) (s z, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 := by
        simp only [hsT]
        exact HasFDerivAt.comp (g := G ∘ g) 0 (hGg.differentiable (by simp) _).hasFDerivAt
          (hasFDerivAt_prodMk_right (s z) 0)
      exact congrArg (fun L => L v) h.fderiv
  have hAs : ∀ v, ContMDiff (𝓡 1) 𝓘(ℝ) ∞ fun z => A z v := fun v z₀ => by
    obtain ⟨s, hs, -, hAs⟩ := hA z₀
    rw [show (fun z => A z v) = (fun t : ℝ => fderiv ℝ (G ∘ g) (t, 0) (0, v)) ∘ s from
      funext fun z => hAs z v]
    exact (((hGg.fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
      contDiff_const).contMDiff.contMDiffAt.comp z₀ hs
  have hA1 : ∀ z, A z 1 ^ 2 + A z Complex.I ^ 2 ≠ 0 := fun z h => by
    obtain ⟨s, -, hsT, hAz⟩ := hA z
    have h1 : A z 1 = 0 := by nlinarith [sq_nonneg (A z 1), sq_nonneg (A z Complex.I)]
    have h2 : A z Complex.I = 0 := by nlinarith [sq_nonneg (A z 1), sq_nonneg (A z Complex.I)]
    have hAz0 : ∀ v : ℂ, fderiv ℝ (G ∘ g) (s z, 0) (0, v) = 0 := fun v => by
      rw [← hAz, show v = v.re • (1 : ℂ) + v.im • Complex.I by simp, map_add,
        map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero]
    have ht : fderiv ℝ (G ∘ g) (s z, 0) (1, 0) = 0 := by
      have h : HasDerivAt (fun t : ℝ => (G ∘ g) (t, 0)) (fderiv ℝ (G ∘ g) (s z, 0) (1, 0)) (s z) :=
        HasFDerivAt.comp_hasDerivAt (s z) (hGg.differentiable (by simp) _).hasFDerivAt
          ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
      rw [← h.deriv, show (fun t : ℝ => (G ∘ g) (t, 0)) = fun _ => (0 : ℝ) from funext fun t => by
        rw [comp_apply, ← hgq]; exact hG0 _ (hcar₀ _), deriv_const]
    obtain ⟨u, hu⟩ := (hgd (s z, 0)).2 (F.normal (T (z, 0)))
    refine hGn _ (hcar₀ z) ?_
    rw [← hu, hsT]
    show (fderiv ℝ G _).comp (fderiv ℝ g _) u = 0
    rw [← fderiv_comp _ (hGs.differentiable (by simp) _) (hgs.differentiable (by simp) _),
      show u = u.1 • ((1 : ℝ), (0 : ℂ)) + (0, u.2) by simp, map_add, map_smul, ht, hAz0,
      smul_zero, add_zero]
  -- the complex coordinate whose imaginary part is the defining function
  set φ : Circle × ℂ → ℂ := fun q =>
    ((-(A q.1 Complex.I * q.2.re) + A q.1 1 * q.2.im : ℝ) : ℂ) + (G (T q) : ℂ) * Complex.I
  have hφs : ContMDiff cylinder 𝓘(ℝ, ℂ) ∞ φ := by
    have h1 : ∀ v, ContMDiff cylinder 𝓘(ℝ) ∞ fun q : Circle × ℂ => A q.1 v := fun v =>
      (hAs v).comp contMDiff_fst
    exact (Complex.ofRealCLM.contDiff.contMDiff.comp
      ((((h1 _).mul (Complex.reCLM.contDiff.contMDiff.comp contMDiff_snd)).neg).add
        ((h1 _).mul (Complex.imCLM.contDiff.contMDiff.comp contMDiff_snd)))).add
      ((contDiff_id.mul contDiff_const).contMDiff.comp
        (Complex.ofRealCLM.contDiff.contMDiff.comp (hGs.contMDiff.comp hTs)))
  have hφd : ∀ z, Injective (fderiv ℝ (fun w => φ (z, w)) 0) := fun z => by
    have hd : HasFDerivAt (fun w => φ (z, w)) (Complex.ofRealCLM.comp
        (-((A z Complex.I) • Complex.reCLM) + (A z 1) • Complex.imCLM) +
          Complex.I • Complex.ofRealCLM.comp (A z)) 0 := by
      obtain ⟨s, -, hsT, -⟩ := hA z
      have h : HasFDerivAt (fun w => G (T (z, w))) (A z) 0 := by
        refine DifferentiableAt.hasFDerivAt ?_
        simp only [hsT]
        exact (hGg.differentiable (by simp) _).comp 0
          ((differentiableAt_const _).prodMk differentiableAt_id)
      exact (Complex.ofRealCLM.hasFDerivAt.comp 0
        (((Complex.reCLM.hasFDerivAt.const_mul (A z Complex.I)).neg).add
          (Complex.imCLM.hasFDerivAt.const_mul (A z 1)))).add
        ((Complex.ofRealCLM.hasFDerivAt.comp 0 h).mul_const Complex.I)
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hre := congrArg Complex.re hv
    have him := congrArg Complex.im hv
    simp at hre him
    rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by simp, map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul] at him
    have key : ∀ x, x * (A z 1 ^ 2 + A z Complex.I ^ 2) = 0 → x = 0 := fun x hx =>
      (mul_eq_zero.1 hx).resolve_right (hA1 z)
    exact Complex.ext (key _ (by linear_combination (A z 1) * him - (A z Complex.I) * hre))
      (key _ (by linear_combination (A z Complex.I) * him + (A z 1) * hre))
  obtain ⟨Q, μ, hQe, hQl, hQ0, hμs, hμ, hQφ⟩ := exists_fibre_straightening hφs (fun z => by
    simp [φ, hG0 _ (hcar₀ z)]) hφd
  -- the tube, with the surface on some side
  set τ₀ := T ∘ Q
  have hτ₀e : IsOpenEmbedding τ₀ := hTe.comp hQe
  have hGτ₀ : ∀ z w, G (τ₀ (z, w)) = μ w * w.im := fun z w => by
    have := congrArg Complex.im (hQφ z w)
    simpa [φ, τ₀] using this
  have hτ₀K : range (fun z => τ₀ (z, 0)) = K.1.image := by simp [τ₀, hQ0, hTK]
  have hlink : ∀ z w, τ₀ (z, w) ∈ K.1.image ↔ w = 0 := fun z w => by
    rw [← hτ₀K]
    exact ⟨fun ⟨z', h⟩ => (congrArg Prod.snd (hτ₀e.injective h)).symm, fun h => ⟨z, h ▸ rfl⟩⟩
  have hτ₀car : ∀ z w, τ₀ (z, w) ∈ F.carrier → w.im = 0 := fun z w h =>
    (mul_eq_zero.1 ((hGτ₀ z w).symm.trans (hG0 _ h))).resolve_left (hμ w).ne'
  let half : ℝ → Set Space := fun e => τ₀ '' (univ ×ˢ {w : ℂ | w.im = 0 ∧ 0 < e * w.re})
  have hhalf : ∀ e : ℝ, half e ⊆ F.carrier ∨ Disjoint (half e) F.carrier := fun e => by
    have hconn : IsPreconnected (half e) := by
      refine (isPreconnected_univ.prod (Convex.isPreconnected ?_)).image _
        hτ₀e.continuous.continuousOn
      exact (convex_hyperplane Complex.imCLM.toLinearMap.isLinear 0).inter
        (convex_halfSpace_gt (e • Complex.reCLM).toLinearMap.isLinear 0)
    have hloc : ∀ x ∈ half e ∩ F.carrier, ∀ᶠ y in 𝓝 x, y ∈ half e → y ∈ F.carrier := by
      rintro x ⟨⟨⟨z, w⟩, ⟨-, -, hw⟩, rfl⟩, hx⟩
      filter_upwards [F.eventually_mem_carrier_iff_eq_zero hGs hG0 (hGn _ hx) hx
        fun h => by simp [(hlink z w).1 h] at hw] with y hy
      rintro ⟨⟨z', w'⟩, ⟨-, hw', -⟩, rfl⟩
      exact hy.2 (by rw [hGτ₀, hw', mul_zero])
    choose! U hU using fun x hx => _root_.eventually_nhds_iff.1 (hloc x hx)
    by_contra hcon
    rw [not_or, not_subset, not_disjoint_iff] at hcon
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
    obtain ⟨y, hy, hy1, hy2⟩ := hconn (⋃ x ∈ half e ∩ F.carrier, U x) F.carrierᶜ
      (isOpen_biUnion fun x hx => (hU x hx).2.1) F.isCompact.isClosed.isOpen_compl
      (fun x hx => (em (x ∈ F.carrier)).imp
        (fun h => mem_biUnion ⟨hx, h⟩ (hU x ⟨hx, h⟩).2.2) id)
      ⟨b, hb, mem_biUnion ⟨hb, hb'⟩ (hU b ⟨hb, hb'⟩).2.2⟩ ⟨a, ha, ha'⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy1
    exact hy2 ((hU x hx).1 y hyx hy)
  obtain ⟨e, he, hsub⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ half e ⊆ F.carrier := by
    obtain ⟨y, hyr, hyc, hyL⟩ := mem_closure_iff.1
      (F.carrier_subset_closure_diff (F.image_subset ((hlink 1 0).2 rfl))) _ hτ₀e.isOpen_range
      (mem_range_self _)
    obtain ⟨⟨z, w⟩, rfl⟩ := hyr
    have him := hτ₀car z w hyc
    have hw : w.re ≠ 0 := fun h => hyL ((hlink z w).2 (Complex.ext h him))
    have key : ∀ e : ℝ, 0 < e * w.re → half e ⊆ F.carrier := fun e h => (hhalf e).resolve_right
      fun hd => hd.le_bot ⟨⟨(z, w), ⟨trivial, him, h⟩, rfl⟩, hyc⟩
    rcases hw.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, key _ (by linarith)⟩
    · exact ⟨1, Or.inl rfl, key _ (by linarith)⟩
  have hdis : Disjoint (half (-e)) F.carrier := (hhalf _).resolve_left fun hsub' => by
    obtain ⟨-, a, ha, hd⟩ := hG _ (F.image_subset ((hlink 1 0).2 rfl))
    refine F.not_eventually_zero_subset_carrier hGs hG0 ha.ne' hd ((hlink 1 0).2 rfl) ?_
    filter_upwards [hτ₀e.isOpen_range.mem_nhds (mem_range_self _)] with y ⟨⟨z, w⟩, hy⟩ hyG
    subst hy
    have him : w.im = 0 := (mul_eq_zero.1 ((hGτ₀ z w).symm.trans hyG)).resolve_left (hμ w).ne'
    rcases lt_trichotomy (e * w.re) 0 with h | h | h
    · exact hsub' ⟨(z, w), ⟨trivial, him, by linarith⟩, rfl⟩
    · rw [show w = 0 from Complex.ext (by rcases he with rfl | rfl <;> simpa using h) him]
      exact F.image_subset ((hlink z 0).2 rfl)
    · exact hsub ⟨(z, w), ⟨trivial, him, h⟩, rfl⟩
  have hiff : ∀ z w, τ₀ (z, w) ∈ F.carrier ↔ w.im = 0 ∧ 0 ≤ e * w.re := fun z w => by
    refine ⟨fun h => ⟨hτ₀car z w h, not_lt.1 fun hlt =>
      hdis.le_bot ⟨⟨(z, w), ⟨trivial, hτ₀car z w h, by linarith⟩, rfl⟩, h⟩⟩, fun ⟨him, hre⟩ => ?_⟩
    rcases hre.eq_or_lt with h | h
    · rw [show w = 0 from Complex.ext (by rcases he with rfl | rfl <;> simpa [eq_comm] using h) him]
      exact F.image_subset ((hlink z 0).2 rfl)
    · exact hsub ⟨(z, w), ⟨trivial, him, h⟩, rfl⟩
  -- turn the positive ray into the surface and orient
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have he0 : e ≠ 0 := left_ne_zero_of_mul_eq_one he2
  let R : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 e he0)
  let D : (Circle × ℂ) ≃ₘ⟮cylinder, cylinder⟯ (Circle × ℂ) :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr R.toDiffeomorph
  have hTd : IsLocalDiffeomorph cylinder (𝓡 3) ∞ T := fun p => by
    refine isLocalDiffeomorphAt_of_injOn isOpen_univ hTs.contMDiffOn hTe.injective.injOn
      (fun q _ => ?_) (mem_univ p)
    obtain ⟨s, hs, hse⟩ := exists_contMDiffAt_angle q.1
    let c : ℝ × ℂ → Circle × ℂ := fun a => (Circle.exp (2 * π * a.1), a.2)
    have hc' : ContMDiff 𝓘(ℝ, ℝ × ℂ) cylinder ∞ c :=
      (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk
        contDiff_snd.contMDiff
    have hcq : c (s q.1, q.2) = q := Prod.ext (hse q.1) rfl
    have hcomp := mfderiv_comp (s q.1, q.2) (hTs.mdifferentiableAt (by simp) (x := c (s q.1, q.2)))
      (hc'.mdifferentiableAt (by simp))
    rw [show T ∘ c = g from funext hgq, mfderiv_eq_fderiv] at hcomp
    let B : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] Space :=
      mfderiv cylinder (𝓡 3) T (c (s q.1, q.2))
    have hBs : Surjective B.toLinearMap := fun y => by
      obtain ⟨u, hu⟩ := (hgd (s q.1, q.2)).2 y
      exact ⟨_, (congrArg (fun L => L u) hcomp).symm.trans hu⟩
    rw [← hcq]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.toLinearMap)
      (by simp [Complex.finrank_real_complex])).2 hBs, hBs⟩
  have hsph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toSphereThree := fun x =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
      toSphereThree_injective.injOn (fun y _ => ⟨mfderiv_toSphereThree_injective y,
        fun u => by
          let B : Space →L[ℝ] Space := mfderiv (𝓡 3) (𝓡 3) toSphereThree y
          exact (LinearMap.injective_iff_surjective (f := B.toLinearMap)).1
            (mfderiv_toSphereThree_injective y) u⟩) (mem_univ x)
  set τ₁ := τ₀ ∘ D
  have hl₁ : IsLocalDiffeomorph cylinder (𝓡 3) ∞ τ₁ := fun p =>
    (D.isLocalDiffeomorph p).comp _ _ ((hQl _).comp _ _ (hTd _))
  have he₁ : IsOpenEmbedding τ₁ := hτ₀e.comp D.toHomeomorph.isOpenEmbedding
  have hD : ∀ z w, D (z, w) = (z, e • w) := fun _ _ => rfl
  have hK₁ : range (fun z : Circle => (toSphereThree ∘ τ₁) (z, 0)) = K.1.sphereImage := by
    simp only [comp_apply, τ₁, hD, smul_zero]
    rw [show (fun z => toSphereThree (τ₀ (z, 0))) = toSphereThree ∘ fun z => τ₀ (z, 0) from rfl,
      range_comp, hτ₀K]
    rfl
  have hcar₁ : ∀ z w, τ₁ (z, w) ∈ F.carrier ↔ w.im = 0 ∧ 0 ≤ w.re := fun z w => by
    show τ₀ (D (z, w)) ∈ _ ↔ _
    rw [hD, hiff]
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, ← mul_assoc, he2, one_mul,
      mul_eq_zero]
    simp [he0]
  rcases isOrientedTube_or_discConj (o := ManifoldOrientation.sphere 3)
    (isOpenEmbedding_toSphereThree.comp he₁) (fun p => (hl₁ p).comp _ _ (hsph _)) hK₁ with h | h
  · refine ⟨τ₁, fun x => e * G x, fun w => μ (e • w), he₁, hl₁.contMDiff, hl₁, h, hcar₁, ?_⟩
    refine ⟨contDiff_const.mul hGs, hGc.mul_left, fun x hx h0 => hGn x hx ?_, fun x hx => ?_,
      hμs.comp (contDiff_const_smul e), fun w => hμ _, fun z w => ?_⟩
    · rw [fderiv_const_mul (hGs.differentiable (by simp) _)] at h0
      simpa [he0] using congrArg (fun L => L (F.normal x)) h0
    · filter_upwards [F.eventually_mem_carrier_iff_eq_zero hGs hG0 (hGn x hx.1) hx.1 hx.2]
        with y hy
      simp [hy, he0]
    · show e * G (τ₀ (D (z, w))) = _
      rw [hD, hGτ₀]
      simp only [Complex.smul_im, smul_eq_mul]
      linear_combination μ (e • w) * w.im * he2
  · refine ⟨τ₁ ∘ discConj, fun x => -e * G x, fun w => μ (e • (starRingEnd ℂ) w),
      he₁.comp discConj.toHomeomorph.isOpenEmbedding, (hl₁.contMDiff.comp discConj.contMDiff),
      fun p => (discConj.isLocalDiffeomorph p).comp _ _ (hl₁ _), h, fun z w => ?_, ?_⟩
    · show τ₁ (z, (starRingEnd ℂ) w) ∈ _ ↔ _
      simp [hcar₁]
    refine ⟨contDiff_const.mul hGs, hGc.mul_left, fun x hx h0 => hGn x hx ?_, fun x hx => ?_,
      hμs.comp ((contDiff_const_smul e).comp Complex.conjCLE.contDiff), fun w => hμ _,
      fun z w => ?_⟩
    · rw [fderiv_const_mul (hGs.differentiable (by simp) _)] at h0
      simpa [he0] using congrArg (fun L => L (F.normal x)) h0
    · filter_upwards [F.eventually_mem_carrier_iff_eq_zero hGs hG0 (hGn x hx.1) hx.1 hx.2]
        with y hy
      simp [hy, he0]
    · show -e * G (τ₀ (D (z, (starRingEnd ℂ) w))) = _
      rw [hD, hGτ₀]
      simp only [Complex.smul_im, Complex.conj_im, smul_eq_mul]
      linear_combination μ (e • (starRingEnd ℂ) w) * w.im * he2

end SeifertSurface

end Canon

end
