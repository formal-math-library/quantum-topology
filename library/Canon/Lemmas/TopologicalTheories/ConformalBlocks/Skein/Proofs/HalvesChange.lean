/-
Diffeomorphisms onto the sphere which carry the same sides to the halves are isotopic.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.GermMotion
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.Orientation.FixedPoint
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.HalfSphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Halves
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.SphereIsotopy

/-!
# Identifications with the sphere which carry the same sides to the halves

The sphere has marks at real places of the plane, framed downwards.  Let two diffeomorphisms of a
surface onto it take the same points to the marks and the same vectors to positive multiples of
the framings, and let each be joined, resting near these points, to a homeomorphism, the two
homeomorphisms carrying the same sides to the halves about the equator.  Then the first, followed
by the end of a motion of the sphere which keeps the marks and their rays, is isotopic to the
second by an isotopy resting near the points.  So a standard sphere is identified with the sphere
of a row by its halves alone, whatever discs it has.

## Main results

* `FarTopology.ConformalBlocks.Skein.exists_rowMotion`: germs at places of the line which keep
  both sides are the end of one supported family which keeps them.
* `FarTopology.ConformalBlocks.Skein.exists_isotopy_of_sides`: the isotopy.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function BordismB BordismPresentation.ModularFunctor
open DGGPR.Spanning (spacePoint)

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

/-- **Germs at several places of the line** which keep both sides and the upward direction are
the end of one supported family which keeps both sides, the places and the upward direction. -/
theorem exists_rowMotion (E : Finset ℝ) (φ : ℝ → ℂ → ℂ)
    (hφ : ∀ a ∈ E, ∃ W : Set ℂ, IsOpen W ∧ (0 : ℂ) ∈ W ∧ ContDiffOn ℝ ∞ (φ a) W ∧
      ∀ y ∈ W, SignType.sign (φ a y).im = SignType.sign y.im)
    (hφ0 : ∀ a ∈ E, φ a 0 = 0) (hdet : ∀ a ∈ E, 0 < (fderiv ℝ (φ a) 0).det)
    (hI : ∀ a ∈ E, ∃ d : ℝ, 0 < d ∧ fderiv ℝ (φ a) 0 Complex.I = d • Complex.I) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily univ Θ ∧
      (∀ t x, SignType.sign (Θ t x).im = SignType.sign x.im) ∧
      ∀ a ∈ E, (∀ t, Θ t a = a) ∧
        (∀ t, ∃ c : ℝ, 0 < c ∧ fderiv ℝ (Θ t) a Complex.I = c • Complex.I) ∧
        ∀ᶠ y in 𝓝 (a : ℂ), Θ 1 y = a + φ a (y - a) := by
  let O : ℝ → Set ℂ := fun a => {z | ∀ b ∈ E, b ≠ a → dist z a < dist z b}
  have hO : ∀ a, IsOpen (O a) := fun a => by
    have e : O a = ⋂ b ∈ E, {z : ℂ | b ≠ a → dist z a < dist z b} := by ext; simp [O]
    rw [e]
    refine isOpen_biInter_finset fun b _ => ?_
    by_cases h : b = a
    · simp [h]
    · simpa [h] using isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)
  have haO : ∀ a : ℝ, (a : ℂ) ∈ O a := fun a b _ hb => by
    simpa [dist_eq_norm] using dist_pos.2 (fun e => hb (Complex.ofReal_injective e).symm)
  suffices ∀ s ⊆ E, ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily univ Θ ∧
      (∀ t x, SignType.sign (Θ t x).im = SignType.sign x.im) ∧
      (∀ t x, (∀ a ∈ s, x ∉ O a) → Θ t x = x) ∧
      ∀ a ∈ s, (∀ t, Θ t a = a) ∧
        (∀ t, ∃ c : ℝ, 0 < c ∧ fderiv ℝ (Θ t) a Complex.I = c • Complex.I) ∧
        ∀ᶠ y in 𝓝 (a : ℂ), Θ 1 y = a + φ a (y - a) by
    obtain ⟨Θ, h1, h2, -, h3⟩ := this E subset_rfl
    exact ⟨Θ, h1, h2, h3⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ x => x, .refl _, fun _ _ => rfl, fun _ _ _ => rfl, by simp⟩
  | @insert a s has ih =>
    intro hs
    rw [Finset.insert_subset_iff] at hs
    obtain ⟨Θ, hΘ, hsign, hout, hmark⟩ := ih hs.2
    obtain ⟨W, hW, h0W, hsm, hside⟩ := hφ a hs.1
    have hcont : Continuous fun x : ℂ => x + a := continuous_id.add continuous_const
    obtain ⟨Φ, hΦ, hΦsign, hΦ0, hΦI, hΦ1⟩ := exists_supportedFamily_germ hW h0W hsm (hφ0 a hs.1)
      hside (hdet a hs.1) (hI a hs.1) ((hO a).preimage hcont) (by simpa using haO a)
    let Ψ : ℝ → ℂ → ℂ := fun t z => a + Φ t (z - a)
    have hΨ : Manifold.IsSupportedFamily (O a) Ψ := by
      obtain ⟨h1, h2, ⟨Φ', h3, h4⟩, C, hC, hCO, hid⟩ := hΦ
      refine ⟨contDiff_const.add (h1.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))),
        fun x => by simp [Ψ, h2], ⟨fun t z => a + Φ' t (z - a),
          contDiff_const.add (h3.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))),
          fun t x => ⟨by simp [Ψ, (h4 t _).1], by simp [Ψ, (h4 t _).2]⟩⟩,
        (fun x : ℂ => x + a) '' C, hC.image hcont, image_subset_iff.2 hCO, fun t x hx => ?_⟩
      simp only [Ψ]
      rw [hid t _ fun hc => hx ⟨_, hc, sub_add_cancel x _⟩, add_sub_cancel]
    have hdisj : ∀ b ∈ s, ∀ z ∈ O b, z ∉ O a := fun b hb z hzb hza =>
      have hne : b ≠ a := fun e => has (e ▸ hb)
      lt_asymm (hza b (hs.2 hb) hne) (hzb a hs.1 hne.symm)
    refine ⟨fun t x => Ψ t (Θ t x), (hΨ.mono (subset_univ _)).comp hΘ, fun t x => ?_,
      fun t x hx => ?_, fun b hb => ?_⟩
    · have h1 := hΦsign t (Θ t x - a)
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
      simpa [Ψ, h1] using hsign t x
    · rw [Finset.forall_mem_insert] at hx
      simp only [hout t x hx.2, hΨ.eq_of_notMem t hx.1]
    rcases Finset.mem_insert.1 hb with rfl | hb
    · have hfix : ∀ t, ∀ᶠ y in 𝓝 (b : ℂ), Θ t y = y := fun t => by
        filter_upwards [(hO b).mem_nhds (haO b)] with y hy
        exact hout t y fun c hc hyc => hdisj c hc y hyc hy
      refine ⟨fun t => by simp [(hfix t).self_of_nhds, Ψ, hΦ0], fun t => ?_, ?_⟩
      · obtain ⟨c, hc, hd⟩ := hΦI t
        refine ⟨c, hc, ?_⟩
        have e : (fun x => Ψ t (Θ t x)) =ᶠ[𝓝 (b : ℂ)] fun x => (b : ℂ) + Φ t (x - b) :=
          (hfix t).mono fun y hy => by simp [Ψ, hy]
        rw [e.fderiv_eq, fderiv_const_add, fderiv_comp_sub, sub_self, hd]
      · have h1 : ∀ᶠ y in 𝓝 (b : ℂ), Φ 1 (y - b) = φ b (y - b) :=
          ((continuous_id.sub continuous_const).tendsto' _ _ (sub_self _)).eventually hΦ1
        filter_upwards [hfix 1, h1] with y hy hy'
        simp [Ψ, hy, hy']
    · obtain ⟨hb0, hbI, hb1⟩ := hmark b hb
      have hfix : ∀ t, ∀ᶠ y in 𝓝 (b : ℂ), Ψ t (Θ t y) = Θ t y := fun t => by
        filter_upwards [((hΘ.contDiff t).continuous.tendsto' _ _ (hb0 t)).eventually
          ((hO b).mem_nhds (haO b))] with y hy
        exact hΨ.eq_of_notMem t (hdisj b hb _ hy)
      refine ⟨fun t => (hfix t).self_of_nhds.trans (hb0 t), fun t => ?_, ?_⟩
      · obtain ⟨c, hc, hd⟩ := hbI t
        exact ⟨c, hc, by rw [Filter.EventuallyEq.fderiv_eq (hfix t)]; exact hd⟩
      · filter_upwards [hfix 1, hb1] with y hy hy'
        exact hy.trans hy'

/-- The sign of the height of a point over the plane is that of the imaginary part. -/
theorem sign_spacePoint_spherePoint (w : ℂ) :
    SignType.sign (spacePoint (spherePoint w)).2.2 = SignType.sign w.im := by
  obtain ⟨c, hc, e⟩ := exists_spacePoint_spherePoint_snd_snd w
  rw [e, sign_mul, sign_pos hc, one_mul]

/-- The framing of the mark at the real place `a`: downwards. -/
abbrev rowVector (a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡 2) spherePoint (a : ℂ) (-Complex.I)

variable {X : ClosedOrientedManifold 2}

/-- **Identifications carrying the same sides to the halves are isotopic.**  `g` and `g'` take the
same points to the marks and the same vectors to positive multiples of the framings; resting near
these points they are joined to homeomorphisms `b` and `b'` which carry the same sides to the
halves.  Then `g`, moved by a motion `Ξ` of the sphere which keeps the marks and their rays, is
isotopic to `g'` resting near the points. -/
theorem exists_isotopy_of_sides
    (g g' : X.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.sphere 2).carrier)
    (hg : X.orientation.Preserves (ClosedOrientedManifold.sphere 2).orientation g)
    (hg' : X.orientation.Preserves (ClosedOrientedManifold.sphere 2).orientation g')
    (E : Finset ℝ) (hmark : ∀ a ∈ E, ∃ (x : X.carrier) (v : TangentSpace (𝓡 2) x),
      g x = spherePoint (a : ℂ) ∧ g' x = spherePoint (a : ℂ) ∧
      (∃ c : ℝ, 0 < c ∧
        (mfderiv (𝓡 2) (𝓡 2) g x v : EuclideanSpace ℝ (Fin 2)) = c • rowVector a) ∧
      ∃ c : ℝ, 0 < c ∧
        (mfderiv (𝓡 2) (𝓡 2) g' x v : EuclideanSpace ℝ (Fin 2)) = c • rowVector a)
    (b b' : X.carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier)
    (H H' : C(I × X.carrier, (ClosedOrientedManifold.sphere 2).carrier)) {U U' : Set X.carrier}
    (hH : ∀ s, Bijective fun x => H (s, x)) (hH0 : ∀ x, H (0, x) = g x)
    (hH1 : ∀ x, H (1, x) = b x) (hU : IsOpen U) (hUE : ∀ a ∈ E, g.symm (spherePoint (a : ℂ)) ∈ U)
    (hrest : ∀ s, ∀ x ∈ U, H (s, x) = g x)
    (hH' : ∀ s, Bijective fun x => H' (s, x)) (hH'0 : ∀ x, H' (0, x) = g' x)
    (hH'1 : ∀ x, H' (1, x) = b' x) (hU' : IsOpen U')
    (hU'E : ∀ a ∈ E, g.symm (spherePoint (a : ℂ)) ∈ U')
    (hrest' : ∀ s, ∀ x ∈ U', H' (s, x) = g' x)
    (hsides : ∀ x,
      SignType.sign (spacePoint (b x)).2.2 = SignType.sign (spacePoint (b' x)).2.2) :
    ∃ Ξ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p => Ξ p.1 p.2 : ℝ × _ → _) ∧
      (∀ y, Ξ 0 y = y) ∧
      (∀ a ∈ E, ∀ t, Ξ t (spherePoint (a : ℂ)) = spherePoint (a : ℂ) ∧ ∃ c : ℝ, 0 < c ∧
        (mfderiv (𝓡 2) (𝓡 2) (Ξ t) (spherePoint (a : ℂ)) (rowVector a) :
          EuclideanSpace ℝ (Fin 2)) = c • rowVector a) ∧
      ∃ (K : C(I × X.carrier, (ClosedOrientedManifold.sphere 2).carrier)) (V : Set X.carrier),
        (∀ s, Bijective fun x => K (s, x)) ∧ (∀ x, K (0, x) = Ξ 1 (g x)) ∧
        (∀ x, K (1, x) = g' x) ∧ IsOpen V ∧ (∀ a ∈ E, g.symm (spherePoint (a : ℂ)) ∈ V) ∧
        ∀ s, ∀ x ∈ V, K (s, x) = K (0, x) := by
  let S2 := ClosedOrientedManifold.sphere 2
  let G := g.symm.trans g'
  have hGg : ∀ x, G (g x) = g' x := fun x => congrArg g' (g.symm_apply_apply x)
  have hG : S2.orientation.Preserves S2.orientation G :=
    (hg.diffeomorph_symm).diffeomorph_trans hg'
  rcases E.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨K, hKb, hK0, hK1⟩ := exists_isotopy_of_preserves G.toHomeomorph
      ((preserves_iff_homeomorphPreserves G).1 hG)
    refine ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, fun _ => rfl, by simp,
      ⟨fun p => K (p.1, g p.2), K.continuous.comp (continuous_fst.prodMk
        (g.continuous.comp continuous_snd))⟩, ∅, fun s => (hKb s).comp g.bijective,
      fun x => hK0 _, fun x => (hK1 _).trans (hGg x), isOpen_empty, by simp, fun _ _ h => h.elim⟩
  -- the germs of `g'` after `g⁻¹` at the marks
  have hinj := injective_spherePoint
  let inv := invFunOn spherePoint univ
  have hinv : ∀ w, inv (spherePoint w) = w := fun w =>
    hinj.injOn.leftInvOn_invFunOn (mem_univ w)
  let φ : ℝ → ℂ → ℂ := fun a y => inv (G (spherePoint (a + y))) - a
  have hGfix : ∀ a ∈ E, G (spherePoint (a : ℂ)) = spherePoint (a : ℂ) := fun a ha => by
    obtain ⟨x, v, h1, h2, -⟩ := hmark a ha
    rw [← h1, hGg, h2, h1]
  have hφ0 : ∀ a ∈ E, φ a 0 = 0 := fun a ha => by simp [φ, hGfix a ha, hinv]
  -- near the marks `b` and `b'` are `g` and `g'`
  have hbU : ∀ x ∈ U, b x = g x := fun x hx => (hH1 x).symm.trans (hrest 1 x hx)
  have hbU' : ∀ x ∈ U', b' x = g' x := fun x hx => (hH'1 x).symm.trans (hrest' 1 x hx)
  have hGc : ∀ a : ℝ, Continuous fun y : ℂ => G (spherePoint (a + y)) := fun a =>
    G.continuous.comp (contMDiff_spherePoint.continuous.comp (continuous_const.add continuous_id))
  let W : ℝ → Set ℂ := fun a => {y | g.symm (spherePoint (a + y)) ∈ U ∩ U' ∧
    G (spherePoint (a + y)) ∈ range spherePoint}
  have hW : ∀ a, IsOpen (W a) := fun a =>
    ((hU.inter hU').preimage (g.symm.continuous.comp
      (contMDiff_spherePoint.continuous.comp (continuous_const.add continuous_id)))).inter
      (isOpenEmbedding_spherePoint.isOpen_range.preimage (hGc a))
  have hW0 : ∀ a ∈ E, (0 : ℂ) ∈ W a := fun a ha => by
    refine ⟨?_, ?_⟩ <;> simp only [add_zero]
    exacts [⟨hUE a ha, hU'E a ha⟩, ⟨a, (hGfix a ha).symm⟩]
  have hφs : ∀ a, ∀ y ∈ W a, spherePoint (a + φ a y) = G (spherePoint (a + y)) := fun a y hy => by
    obtain ⟨w, hw⟩ := hy.2
    simp [φ, ← hw, hinv]
  have hside : ∀ a, ∀ y ∈ W a, SignType.sign (φ a y).im = SignType.sign y.im := fun a y hy => by
    have h := hsides (g.symm (spherePoint (a + y)))
    rw [hbU _ hy.1.1, hbU' _ hy.1.2, g.apply_symm_apply] at h
    have h2 : SignType.sign (spacePoint (G (spherePoint (a + y)))).2.2 =
        SignType.sign (spacePoint (spherePoint (a + y))).2.2 := h.symm
    rw [← hφs a y hy, sign_spacePoint_spherePoint, sign_spacePoint_spherePoint] at h2
    simpa using h2
  have hφsm : ∀ a, ContDiffOn ℝ ∞ (φ a) (W a) := fun a y hy => by
    obtain ⟨w, hw⟩ := hy.2
    have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ inv (G (spherePoint (a + y))) := by
      rw [← hw]
      exact (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hinj.injOn (mem_univ w)
        (isLocalDiffeomorph_spherePoint w)).contMDiffAt
    exact (((h1.comp y ((G.contMDiff.comp (contMDiff_spherePoint.comp
      (contDiff_const.add contDiff_id).contMDiff)) y)).contDiffAt).sub
        contDiffAt_const).contDiffWithinAt
  -- their differentials
  let A : ℝ → (ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun a =>
    mfderiv 𝓘(ℝ, ℂ) (𝓡 2) spherePoint (a : ℂ)
  have hAb : ∀ a, Bijective (A a) := fun a => by
    have h := (isLocalDiffeomorph_spherePoint (a : ℂ)).mfderivToContinuousLinearEquiv (by simp)
    have e := (isLocalDiffeomorph_spherePoint (a : ℂ)).mfderivToContinuousLinearEquiv_coe
      (n := ∞) (by simp)
    show Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) spherePoint (a : ℂ))
    rw [← e]
    exact ContinuousLinearEquiv.bijective _
  have hsp : ∀ a : ℝ, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) spherePoint (a : ℂ) := fun a =>
    contMDiff_spherePoint.mdifferentiableAt (by simp)
  have hchain : ∀ a ∈ E, ∀ z, A a (fderiv ℝ (φ a) 0 z) =
      mfderiv (𝓡 2) (𝓡 2) G (spherePoint (a : ℂ)) (A a z) := fun a ha z => by
    have hd : DifferentiableAt ℝ (φ a) 0 :=
      ((hφsm a).contDiffAt ((hW a).mem_nhds (hW0 a ha))).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun y => (a : ℂ) + φ a y) (fderiv ℝ (φ a) 0) 0 :=
      hd.hasFDerivAt.const_add _
    have h2 : HasFDerivAt (fun y : ℂ => (a : ℂ) + y) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (0 : ℂ)).const_add _
    have e : spherePoint ∘ (fun y => (a : ℂ) + φ a y) =ᶠ[𝓝 0]
        (G ∘ spherePoint) ∘ fun y => (a : ℂ) + y := by
      filter_upwards [(hW a).mem_nhds (hW0 a ha)] with y hy using hφs a y hy
    have key : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (spherePoint ∘ fun y => (a : ℂ) + φ a y) 0 z :
        EuclideanSpace ℝ (Fin 2)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ((G ∘ spherePoint) ∘ fun y => (a : ℂ) + y) 0 z :=
      DFunLike.congr_fun e.mfderiv_eq z
    have hl : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => (a : ℂ) + φ a y) 0 z : ℂ) =
        fderiv ℝ (φ a) 0 z := DFunLike.congr_fun (mfderiv_eq_fderiv.trans h1.fderiv) z
    have hr : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : ℂ => (a : ℂ) + y) 0 z : ℂ) = z :=
      DFunLike.congr_fun (mfderiv_eq_fderiv.trans h2.fderiv) z
    have k1 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (spherePoint ∘ fun y => (a : ℂ) + φ a y) 0 z :
        EuclideanSpace ℝ (Fin 2)) =
        A a (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => (a : ℂ) + φ a y) 0 z) :=
      mfderiv_comp_apply_of_eq (0 : ℂ) (hsp a) h1.differentiableAt.mdifferentiableAt
        (by simp [hφ0 a ha]) z
    have k2 : @Eq (EuclideanSpace ℝ (Fin 2))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ((G ∘ spherePoint) ∘ fun y => (a : ℂ) + y) 0 z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (G ∘ spherePoint) (a : ℂ)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : ℂ => (a : ℂ) + y) 0 z)) :=
      mfderiv_comp_apply_of_eq (0 : ℂ) ((G.contMDiff.mdifferentiableAt (by simp)).comp _ (hsp a))
        h2.differentiableAt.mdifferentiableAt (add_zero _) z
    have k3 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (G ∘ spherePoint) (a : ℂ) z : EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡 2) (𝓡 2) G (spherePoint (a : ℂ)) (A a z) :=
      mfderiv_comp_apply (a : ℂ) (G.contMDiff.mdifferentiableAt (by simp)) (hsp a) z
    rw [← hl, ← k1, key, k2, hr, k3]
  have hdet : ∀ a ∈ E, 0 < (fderiv ℝ (φ a) 0).det := fun a ha => by
    let e : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearEquiv.ofBijective (A a).toLinearMap (hAb a)
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡 2) G (spherePoint (a : ℂ))
    have hB : 0 < LinearMap.det B.toLinearMap :=
      hG.det_pos_of_fixed (hGfix a ha) fun v => rfl
    rw [ContinuousLinearMap.det]
    rw [← LinearMap.det_conj _ e] 
    convert hB using 2
    refine LinearMap.ext fun v => ?_
    obtain ⟨z, rfl⟩ := e.surjective v
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, comp_apply, e.symm_apply_apply]
    exact hchain a ha z
  have hI : ∀ a ∈ E, ∃ d : ℝ, 0 < d ∧ fderiv ℝ (φ a) 0 Complex.I = d • Complex.I := fun a ha => by
    obtain ⟨x, v, h1, h2, ⟨c, hc, hv⟩, c', hc', hv'⟩ := hmark a ha
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡 2) G (spherePoint (a : ℂ))
    have h3 : B (c • rowVector a) = c' • rowVector a := by
      rw [← hv, ← hv', ← (show G ∘ g = g' from funext hGg)]
      exact (mfderiv_comp_apply_of_eq x (y := spherePoint (a : ℂ))
        (G.contMDiff.mdifferentiableAt (by simp))
        (g.contMDiff.mdifferentiableAt (by simp)) h1 v).symm
    refine ⟨c' / c, div_pos hc' hc, (hAb a).1 ?_⟩
    rw [hchain a ha, map_smul]
    refine smul_right_injective _ hc.ne' ?_
    show c • B (A a Complex.I) = c • (c' / c) • A a Complex.I
    rw [smul_smul, mul_div_cancel₀ _ hc.ne', ← map_smul]
    have e : rowVector a = -A a Complex.I := map_neg (A a) Complex.I
    simpa [e] using h3
  obtain ⟨Θ, hΘ, hΘsign, hΘmark⟩ := exists_rowMotion E φ
    (fun a ha => ⟨W a, hW a, hW0 a ha, hφsm a, hside a⟩) hφ0 hdet hI
  obtain ⟨Θ', hΘ', hinv'⟩ := hΘ.exists_inverse
  obtain ⟨hΘs, hΘ0, -, C, hC, -, hid⟩ := id hΘ
  have hmd : ∀ {k : ℝ → ℂ → ℂ}, ContDiff ℝ ∞ (uncurry k) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℂ => k p.1 p.2 := fun {k} h => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h.contMDiff
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞout⟩ := Manifold.exists_diffeomorph_family_implant
    hinj isLocalDiffeomorph_spherePoint hC (hmd hΘs) (hmd hΘ'.1)
    (fun s z => (hinv' s z).2) (fun s z => (hinv' s z).1) hΘ0 hid
  have hΞsign : ∀ t y, SignType.sign (spacePoint (Ξ t y)).2.2 =
      SignType.sign (spacePoint y).2.2 := fun t y => by
    rcases eq_pole_or_exists y with rfl | ⟨w, rfl⟩
    · rw [hΞout t _ fun ⟨w, _, e⟩ => spherePoint_ne_pole w e]
    · rw [hΞq, sign_spacePoint_spherePoint, sign_spacePoint_spherePoint, hΘsign]
  have hΞfix : ∀ a ∈ E, ∀ t, Ξ t (spherePoint (a : ℂ)) = spherePoint (a : ℂ) := fun a ha t => by
    rw [hΞq, (hΘmark a ha).1]
  have hΞray : ∀ a ∈ E, ∀ t, ∃ c : ℝ, 0 < c ∧
      (mfderiv (𝓡 2) (𝓡 2) (Ξ t) (spherePoint (a : ℂ)) (rowVector a) :
        EuclideanSpace ℝ (Fin 2)) = c • rowVector a := fun a ha t => by
    obtain ⟨c, hc, hd⟩ := (hΘmark a ha).2.1 t
    refine ⟨c, hc, ?_⟩
    have e : ⇑(Ξ t) ∘ spherePoint = spherePoint ∘ Θ t := funext fun z => hΞq t z
    have key : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (⇑(Ξ t) ∘ spherePoint) (a : ℂ) (-Complex.I) :
        EuclideanSpace ℝ (Fin 2)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (spherePoint ∘ Θ t) (a : ℂ) (-Complex.I) := by rw [e]
    have k1 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (⇑(Ξ t) ∘ spherePoint) (a : ℂ) (-Complex.I) :
        EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡 2) (𝓡 2) (Ξ t) (spherePoint (a : ℂ)) (rowVector a) :=
      mfderiv_comp_apply (a : ℂ) ((Ξ t).contMDiff.mdifferentiableAt (by simp)) (hsp a) _
    have k2 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (spherePoint ∘ Θ t) (a : ℂ) (-Complex.I) :
        EuclideanSpace ℝ (Fin 2)) = A a (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Θ t) (a : ℂ) (-Complex.I)) :=
      mfderiv_comp_apply_of_eq (a : ℂ) (hsp a)
        (((hΘ.contDiff t).differentiable (by simp)) (a : ℂ)).mdifferentiableAt
        ((hΘmark a ha).1 t) _
    rw [← k1, key, k2]
    rw [mfderiv_eq_fderiv]
    show A a (fderiv ℝ (Θ t) a (-Complex.I)) = c • A a (-Complex.I)
    rw [map_neg, hd, ← smul_neg, map_smul]
  have hΞG : ∀ a ∈ E, ⇑(Ξ 1) =ᶠ[𝓝 (spherePoint (a : ℂ))] G := fun a ha => by
    rw [EventuallyEq, ← isOpenEmbedding_spherePoint.map_nhds_eq, eventually_map]
    filter_upwards [(hΘmark a ha).2.2,
      ((show Continuous fun z : ℂ => z - a by fun_prop).tendsto' (a : ℂ) 0 (sub_self _)).eventually
        ((hW a).mem_nhds (hW0 a ha))] with y hy hy'
    rw [hΞq, hy, hφs a _ hy']
    simp
  -- the homeomorphism which keeps the halves
  let h := (Ξ 1).symm.toHomeomorph.trans (b.symm.trans b')
  have hh : ∀ x, h (Ξ 1 (b x)) = b' x := fun x => by
    show b' (b.symm ((Ξ 1).symm (Ξ 1 (b x)))) = b' x
    rw [(Ξ 1).symm_apply_apply, b.symm_apply_apply]
  have hhsign : ∀ y, SignType.sign (spacePoint (h y)).2.2 = SignType.sign (spacePoint y).2.2 :=
    fun y => by
      obtain ⟨z, rfl⟩ : ∃ z, Ξ 1 z = y := ⟨_, (Ξ 1).apply_symm_apply y⟩
      obtain ⟨x, rfl⟩ := b.surjective z
      rw [hh, hΞsign, hsides]
  obtain ⟨hup, hlow⟩ := image_halves h
    (fun y hy => by
      have := hhsign y
      rcases hy.eq_or_lt with h0 | h0
      · rw [← h0, sign_zero] at this
        exact (sign_eq_zero_iff.1 this).ge
      · rw [sign_pos h0] at this
        exact (sign_eq_one_iff.1 this).le)
    (fun y hy => by
      have := hhsign y
      rcases hy.eq_or_lt with h0 | h0
      · rw [h0, sign_zero] at this
        exact (sign_eq_zero_iff.1 this).le
      · rw [sign_neg h0] at this
        exact (sign_eq_neg_one_iff.1 this).le)
  have hfix : ∀ a ∈ (E : Set ℝ), h =ᶠ[𝓝 (spherePoint (a : ℂ))] id := fun a ha => by
    have hp : b.symm (spherePoint (a : ℂ)) = g.symm (spherePoint (a : ℂ)) := by
      rw [b.symm_apply_eq, hbU _ (hUE a ha), g.apply_symm_apply]
    have h1 : ∀ᶠ z in 𝓝 (spherePoint (a : ℂ)), h (Ξ 1 z) = Ξ 1 z := by
      filter_upwards [hΞG a ha, (b.symm.continuous.tendsto' _ _ hp).eventually
        ((hU.inter hU').mem_nhds ⟨hUE a ha, hU'E a ha⟩)] with z hz hz'
      obtain ⟨x, rfl⟩ := b.surjective z
      rw [b.symm_apply_apply] at hz'
      rw [hh, hz, hbU x hz'.1, hGg, hbU' x hz'.2]
    have h2 := ((Ξ 1).symm.continuous.tendsto' (spherePoint (a : ℂ)) _
      ((Ξ 1).symm_apply_eq.2 (hΞfix a ha 1).symm)).eventually h1
    simpa [EventuallyEq] using h2
  obtain ⟨J, U₀, hJb, hJ0, hJ1, hU₀, hJE, hJrest⟩ := exists_isotopy_of_halves h hup hlow
    (E := (E : Set ℝ)) (Finset.coe_nonempty.2 hne) hfix
  -- the three steps
  let V : Set X.carrier := U ∩ U' ∩ (fun x => Ξ 1 (g x)) ⁻¹' U₀
  have hV : ∀ x ∈ V, Ξ 1 (g x) = g' x := fun x ⟨⟨hx, hx'⟩, hx''⟩ => by
    rw [← hbU' x hx', ← hh x, hbU x hx, ← hJ1, hJrest 1 _ hx'']
  let P : C(X.carrier, (ClosedOrientedManifold.sphere 2).carrier) → Prop := fun f =>
    Bijective f ∧ ∀ x ∈ V, f x = g' x
  let c₀ : C(X.carrier, (ClosedOrientedManifold.sphere 2).carrier) :=
    ⟨fun x => Ξ 1 (g x), (Ξ 1).continuous.comp g.continuous⟩
  let c₁ : C(X.carrier, (ClosedOrientedManifold.sphere 2).carrier) :=
    ⟨fun x => Ξ 1 (b x), (Ξ 1).continuous.comp b.continuous⟩
  let F₁ : ContinuousMap.HomotopyWith c₀ c₁ P :=
    { toFun := fun p => Ξ 1 (H p)
      continuous_toFun := (Ξ 1).continuous.comp H.continuous
      map_zero_left := fun x => congrArg (Ξ 1) (hH0 x)
      map_one_left := fun x => congrArg (Ξ 1) (hH1 x)
      prop' := fun t => ⟨(Ξ 1).bijective.comp (hH t), fun x hx =>
        (congrArg (Ξ 1) (hrest t x hx.1.1)).trans (hV x hx)⟩ }
  let F₂ : ContinuousMap.HomotopyWith c₁ ⟨b', b'.continuous⟩ P :=
    { toFun := fun p => J (p.1, Ξ 1 (b p.2))
      continuous_toFun := J.continuous.comp
        (continuous_fst.prodMk ((Ξ 1).continuous.comp (b.continuous.comp continuous_snd)))
      map_zero_left := fun x => hJ0 _
      map_one_left := fun x => (hJ1 _).trans (hh x)
      prop' := fun t => ⟨(hJb t).comp ((Ξ 1).bijective.comp b.bijective), fun x hx => by
        show J (t, Ξ 1 (b x)) = g' x
        rw [hbU x hx.1.1]
        exact (hJrest t _ hx.2).trans (hV x hx)⟩ }
  let F₃ : ContinuousMap.HomotopyWith ⟨g', g'.continuous⟩ ⟨b', b'.continuous⟩ P :=
    { toFun := H'
      continuous_toFun := H'.continuous
      map_zero_left := hH'0
      map_one_left := hH'1
      prop' := fun t => ⟨hH' t, fun x hx => hrest' t x hx.1.2⟩ }
  let F := (F₁.trans F₂).trans F₃.symm
  refine ⟨Ξ, hΞ, hΞ0, fun a ha t => ⟨hΞfix a ha t, hΞray a ha t⟩,
    ⟨fun p => F p, F.continuous⟩, V, fun s => (F.prop s).1, fun x => F.apply_zero x,
    fun x => F.apply_one x, (hU.inter hU').inter (hU₀.preimage c₀.continuous),
    fun a ha => ⟨⟨hUE a ha, hU'E a ha⟩, ?_⟩,
    fun s x hx => ((F.prop s).2 x hx).trans ((hV x hx).symm.trans (F.apply_zero x).symm)⟩
  show Ξ 1 (g (g.symm _)) ∈ U₀
  rw [g.apply_symm_apply, hΞfix a ha]
  exact hJE a ha

end FarTopology.ConformalBlocks.Skein

end
