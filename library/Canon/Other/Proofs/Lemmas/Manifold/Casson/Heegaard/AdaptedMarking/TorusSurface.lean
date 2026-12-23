import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.CappedSurface
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Adapted.DiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationConj
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# Two punctured tori in one surface

Two open embeddings of the torus off a closed disc into a closed connected orientable surface
agree on the outer torus after a homeomorphism of the surface, one of them possibly reflected.

## Main results

* `Canon.CassonHeegaard.exists_homeomorph_eqOn_outerTorus`
-/

noncomputable section

open Set Function Metric Topology Filter OnePoint
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.CassonHeegaard

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {e ι : Circle × Circle → S}

omit [CompactSpace S] in
/-- A homeomorphism of the capped outsides that turns the disc at infinity as `σ` turns the torus
gives a map of the surface that turns the torus as `σ`. -/
theorem exists_glue (he : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => e z)
    (hι : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => ι z)
    {σ : Circle × Circle → Circle × Circle} (hσ : Continuous σ)
    (hσD : MapsTo σ (torusAngle '' ball 0 (19 / 16))ᶜ (torusAngle '' ball 0 (19 / 16))ᶜ)
    {c : ℂ → ℂ} (hc0 : c 0 = 0)
    (hcσ : ∀ z ≠ 0, c z ≠ 0 ∧ torusAngle (ringChart (c z)) = σ (torusAngle (ringChart z)))
    (Φ : OnePoint ↥(beyond e) ≃ₜ OnePoint ↥(beyond ι))
    (hΦ : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (capMap e z) = capMap ι (c z)) :
    ∃ F : S → S, Continuous F ∧
      (∀ p ∈ (torusAngle '' ball 0 (19 / 16))ᶜ, F (e p) = ι (σ p)) ∧
      ∀ x : S, x ∈ e '' (torusAngle '' ball 0 (19 / 16))ᶜ ∨
        ∃ (hx : x ∈ beyond e) (y : ↥(beyond ι)),
          ((⟨x, hx⟩ : ↥(beyond e)) : OnePoint ↥(beyond e)) ∉ capMap e '' ball 0 1 ∧
            Φ ((⟨x, hx⟩ : ↥(beyond e)) : OnePoint ↥(beyond e)) = y ∧ F x = y := by
  classical
  set D : Set (Circle × Circle) := (torusAngle '' ball 0 (19 / 16))ᶜ
  have hD : D ⊆ punctureᶜ := compl_image_ball_subset (by norm_num)
  have hT : e '' D = range fun p : D => e p := image_eq_range _ _
  have hTc : IsClosed (e '' D) := ((isCompact_compl_image_ball _).image_of_continuousOn
    ((continuousOn_torus he).mono hD)).isClosed
  set K : Set S := (e '' (torusAngle '' closedBall 0 (19 / 16))ᶜ)ᶜ
  have hK : IsClosed K := (isOpen_image_compl he (by norm_num)).isClosed_compl
  have hKsub : K ⊆ beyond e := compl_subset_compl.2 (image_mono (outerTorus_eq ▸
    compl_subset_compl.2 (image_mono (closedBall_subset_ball (by norm_num)))))
  have h19 : ringRadius 1 = 19 / 16 := by norm_num [ringRadius]
  have hball : ∀ (x : ↥(beyond e)),
      ((x : OnePoint ↥(beyond e)) ∈ capMap e '' ball 0 1 ↔ (x : S) ∉ K) := fun x => by
    rw [capMap_image_ball he one_pos, h19]
    simp [K]
  let out : OnePoint ↥(beyond ι) → S := fun y => y.elim (ι torusBase) Subtype.val
  have hne : ∀ x : ↥(beyond e), Φ (x : OnePoint ↥(beyond e)) ≠ OnePoint.infty :=
    fun x h => coe_ne_infty x (by
      rw [← capMap_zero (e := ι), ← hc0, ← hΦ 0 (by simp)] at h
      rw [Φ.injective h, capMap_zero])
  let F : S → S := fun x => if x ∈ e '' D then ι (σ (invFunOn e D x)) else
    if hx : x ∈ beyond e then out (Φ ((⟨x, hx⟩ : ↥(beyond e)) : OnePoint ↥(beyond e))) else x
  have hinv : ∀ p ∈ D, invFunOn e D (e p) = p := fun p hp =>
    (injOn_torus he).mono hD |>.leftInvOn_invFunOn hp
  have hFD : ∀ p ∈ D, F (e p) = ι (σ p) := fun p hp => by
    rw [show F (e p) = ι (σ (invFunOn e D (e p))) from if_pos (mem_image_of_mem e hp), hinv p hp]
  have hFK : ∀ x (hx : x ∈ K),
      F x = out (Φ ((⟨x, hKsub hx⟩ : ↥(beyond e)) : OnePoint ↥(beyond e))) := fun x hx => by
    by_cases hxT : x ∈ e '' D
    · obtain ⟨p, hp, rfl⟩ := hxT
      rw [hFD p hp]
      -- on the common circle
      have hpc : p ∈ torusAngle '' closedBall 0 (19 / 16) :=
        not_not.1 fun h => hx (mem_image_of_mem e h)
      obtain ⟨w, hw, rfl⟩ := hpc
      have hw' : ‖w‖ = 19 / 16 := le_antisymm (mem_closedBall_zero_iff.1 hw)
        (not_lt.1 fun h => hp (mem_image_of_mem _ (mem_ball_zero_iff.2 h)))
      have hwt : ‖w‖ ∈ Ioo (9 / 8 : ℝ) (5 / 4) := by rw [hw']; norm_num
      have hz : ringChart.symm w ≠ 0 := ringChart.map_target hwt
      have hz1 : ‖ringChart.symm w‖ = 1 := by
        show ‖((ringHeight ‖w‖ / ‖w‖ : ℝ) : ℂ) * w‖ = 1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw']
        norm_num [ringHeight]
      obtain ⟨h₁, h₁'⟩ := capMap_of_ne he hz
      obtain ⟨h₂, h₂'⟩ := capMap_of_ne hι (hcσ _ hz).1
      have hΦz := hΦ _ (mem_closedBall_zero_iff.2 hz1.le)
      rw [h₂'] at hΦz
      have hcap : capMap e (ringChart.symm w) =
          ((⟨e (torusAngle w), hKsub hx⟩ : ↥(beyond e)) : OnePoint ↥(beyond e)) := by
        rw [h₁']
        exact congrArg _ (Subtype.ext (congrArg (e ∘ torusAngle) (ringChart.right_inv hwt)))
      rw [← hcap, hΦz]
      show ι (σ (torusAngle w)) = ι _
      rw [(hcσ _ hz).2, ringChart.right_inv hwt]
    · exact (if_neg hxT).trans (dif_pos (hKsub hx))
  have hcover : ∀ x, x ∈ e '' D ∨ x ∈ K := fun x => or_iff_not_imp_right.2 fun hx =>
    image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall)) (not_not.1 hx)
  refine ⟨F, ?_, hFD, fun x => (hcover x).imp_right fun hx => ?_⟩
  · have hu : e '' D ∪ K = univ := eq_univ_of_forall hcover
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hTc hK
    · have hemb : IsEmbedding fun p : D => e p := he.isEmbedding.comp (IsEmbedding.inclusion hD)
      have h : ContinuousOn (fun p => ι (σ p)) D :=
        (continuousOn_torus hι).comp hσ.continuousOn (hσD.mono_right hD)
      have h' :=
        (continuousOn_iff_continuous_domRestrict.1 h).comp hemb.toHomeomorph.symm.continuous
      rw [hT, continuousOn_iff_continuous_domRestrict]
      refine h'.congr fun y => ?_
      obtain ⟨_, p, rfl⟩ := y
      rw [comp_apply, show (⟨_, ⟨p, rfl⟩⟩ : range fun p : D => e p) = hemb.toHomeomorph p from rfl,
        Homeomorph.symm_apply_apply]
      exact (hFD p p.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      have hout : ∀ y : ↥(beyond ι), ContinuousAt out (y : OnePoint ↥(beyond ι)) := fun y =>
        isOpenEmbedding_coe.continuousAt_iff.1 continuous_subtype_val.continuousAt
      have hin : Continuous fun x : K =>
          ((⟨x, hKsub x.2⟩ : ↥(beyond e)) : OnePoint ↥(beyond e)) :=
        OnePoint.continuous_coe.comp (continuous_subtype_val.subtype_mk _)
      refine Continuous.congr (continuous_iff_continuousAt.2 fun x => ?_) fun x =>
        (hFK x.1 x.2).symm
      obtain ⟨y, hy⟩ := ne_infty_iff_exists.1 (hne ⟨x, hKsub x.2⟩)
      exact (hy ▸ hout y).comp (f := fun x : K =>
        Φ ((⟨x, hKsub x.2⟩ : ↥(beyond e)) : OnePoint ↥(beyond e)))
        (Φ.continuous.comp hin).continuousAt
  · obtain ⟨y, hy⟩ := ne_infty_iff_exists.1 (hne ⟨x, hKsub hx⟩)
    refine ⟨hKsub hx, y, fun h => (hball ⟨x, hKsub hx⟩).1 h hx, hy.symm, ?_⟩
    rw [hFK x hx, ← hy]
    rfl

omit [CompactSpace S] [T2Space S] in
/-- The maps glued from inverse homeomorphisms of the capped outsides are inverse. -/
theorem leftInverse_glue (he : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => e z)
    (hι : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => ι z)
    {σ : Circle × Circle → Circle × Circle} (hσσ : Involutive σ)
    (hσD : MapsTo σ (torusAngle '' ball 0 (19 / 16))ᶜ (torusAngle '' ball 0 (19 / 16))ᶜ)
    {c : ℂ → ℂ} (hcc : Involutive c) (hcn : ∀ z, ‖c z‖ = ‖z‖)
    (hcσ : ∀ z ≠ 0, c z ≠ 0 ∧ torusAngle (ringChart (c z)) = σ (torusAngle (ringChart z)))
    (Φ : OnePoint ↥(beyond e) ≃ₜ OnePoint ↥(beyond ι))
    (hΦ : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (capMap e z) = capMap ι (c z)) {F G : S → S}
    (hFD : ∀ p ∈ (torusAngle '' ball 0 (19 / 16))ᶜ, F (e p) = ι (σ p))
    (hGD : ∀ p ∈ (torusAngle '' ball 0 (19 / 16))ᶜ, G (ι p) = e (σ p))
    (hFK : ∀ x : S, x ∈ e '' (torusAngle '' ball 0 (19 / 16))ᶜ ∨
      ∃ (hx : x ∈ beyond e) (y : ↥(beyond ι)),
        ((⟨x, hx⟩ : ↥(beyond e)) : OnePoint ↥(beyond e)) ∉ capMap e '' ball 0 1 ∧
          Φ ((⟨x, hx⟩ : ↥(beyond e)) : OnePoint ↥(beyond e)) = y ∧ F x = y)
    (hGK : ∀ x : S, x ∈ ι '' (torusAngle '' ball 0 (19 / 16))ᶜ ∨
      ∃ (hx : x ∈ beyond ι) (y : ↥(beyond e)),
        ((⟨x, hx⟩ : ↥(beyond ι)) : OnePoint ↥(beyond ι)) ∉ capMap ι '' ball 0 1 ∧
          Φ.symm ((⟨x, hx⟩ : ↥(beyond ι)) : OnePoint ↥(beyond ι)) = y ∧ G x = y) :
    LeftInverse G F := by
  have hcball : ∀ z, c z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball 0 1 := fun z => by simp [hcn]
  intro x
  rcases hFK x with ⟨p, hp, rfl⟩ | ⟨hx, y, hxc, hy, hFx⟩
  · rw [hFD p hp, hGD _ (hσD hp), hσσ]
  have hyc : (y : OnePoint ↥(beyond ι)) ∉ capMap ι '' ball 0 1 := by
    rintro ⟨z, hz, hzy⟩
    refine hxc ⟨c z, (hcball z).2 hz, Φ.injective ?_⟩
    rw [hΦ _ (ball_subset_closedBall ((hcball z).2 hz)), hcc, hy, hzy]
  rcases hGK (F x) with ⟨p, hp, hpy⟩ | ⟨hx', y', -, hy', hGx⟩
  · -- the circle of radius `19 / 16`
    have hpy' : ι p = y := hpy.trans hFx
    have hpo : p ∉ outerTorus := fun h => y.2 ⟨p, h, hpy'⟩
    rw [outerTorus_eq, notMem_compl_iff] at hpo
    obtain ⟨v, hv, rfl⟩ := hpo
    have hv' : 19 / 16 ≤ ‖v‖ := not_lt.1 fun h => hp (mem_image_of_mem _ (mem_ball_zero_iff.2 h))
    have hvt : ‖v‖ ∈ Ioo (9 / 8 : ℝ) (5 / 4) := ⟨by linarith, mem_ball_zero_iff.1 hv⟩
    have hz : ringChart.symm v ≠ 0 := ringChart.map_target hvt
    obtain ⟨h, h'⟩ := capMap_of_ne hι hz
    have hzy : capMap ι (ringChart.symm v) = (y : OnePoint ↥(beyond ι)) :=
      h'.trans (congrArg _ (Subtype.ext
        ((congrArg (ι ∘ torusAngle) (ringChart.right_inv hvt)).trans hpy')))
    have hz1 : ‖ringChart.symm v‖ ≤ 1 := by
      show ‖((ringHeight ‖v‖ / ‖v‖ : ℝ) : ℂ) * v‖ ≤ 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (ringHeight_pos hvt) (by linarith)),
        div_mul_cancel₀ _ (by linarith : ‖v‖ ≠ 0), ringHeight, tsub_le_iff_right,
        div_le_iff₀ (by linarith)]
      linarith
    set z := ringChart.symm v
    have hcz : c z ∈ closedBall (0 : ℂ) 1 := by simpa [hcn] using hz1
    have hxz : capMap e (c z) = ((⟨x, hx⟩ : ↥(beyond e)) : OnePoint ↥(beyond e)) :=
      Φ.injective (by rw [hΦ _ hcz, hcc, hzy, hy])
    obtain ⟨h₁, h₁'⟩ := capMap_of_ne he (hcσ z hz).1
    rw [h₁', coe_eq_coe] at hxz
    have hval : e (torusAngle (ringChart (c z))) = x := congrArg Subtype.val hxz
    rw [hFx, ← hpy', hGD _ hp, ← hval, (hcσ z hz).2, ringChart.right_inv hvt]
  · rw [hGx]
    have h0 : ((⟨F x, hx'⟩ : ↥(beyond ι)) : OnePoint ↥(beyond ι)) = y :=
      congrArg _ (Subtype.ext hFx)
    rw [h0, ← hy, Homeomorph.symm_apply_apply, coe_eq_coe] at hy'
    exact congrArg Subtype.val hy'.symm

variable [ConnectedSpace S]

/-- The capped outsides of two tori in one surface are homeomorphic, a disc at infinity going onto
the other as the identity or conjugation does. -/
theorem exists_homeomorph_capped
    (he : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => e z)
    (hι : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => ι z)
    (hS : IsOrientableManifold 2 S) (hint : manifoldInterior 2 S = univ) {χ : ℤ}
    (hχ : HasEulerChar S χ) :
    ∃ (Φ : OnePoint ↥(beyond e) ≃ₜ OnePoint ↥(beyond ι)) (c : ℂ → ℂ),
      (c = id ∨ c = conj) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Φ (capMap e z) = capMap ι (c z) := by
  obtain ⟨w, hw, h₁⟩ := exists_hasEulerChar_capped he hχ
  obtain ⟨w', hw', h₂⟩ := exists_hasEulerChar_capped hι hχ
  rw [← hw.unique hw'] at h₂
  have hM := isClosedTopologicalManifold_capped he hint
  have hN := isClosedTopologicalManifold_capped hι hint
  have := hM.t2Space
  have := hN.t2Space
  have := hM.secondCountable
  have := hN.secondCountable
  have hNo := isOrientableManifold_capped hι hS hint
  obtain ⟨cM, _⟩ := exists_chartedSpace_isManifold_of_surface hM.interior_eq_univ
  obtain ⟨cN, _⟩ := exists_chartedSpace_isManifold_of_surface hN.interior_eq_univ
  obtain ⟨oM⟩ := (isOrientableManifold_capped he hS hint).isSmoothlyOrientable
    (n := 2) (M := OnePoint ↥(beyond e))
  obtain ⟨oN⟩ := hNo.isSmoothlyOrientable (n := 2) (M := OnePoint ↥(beyond ι))
  let A : ClosedOrientedManifold 2 := { carrier := OnePoint ↥(beyond e), orientation := oM }
  let B : ClosedOrientedManifold 2 := { carrier := OnePoint ↥(beyond ι), orientation := oN }
  have : ConnectedSpace A.carrier := connectedSpace_capped he
  have : ConnectedSpace B.carrier := connectedSpace_capped hι
  obtain ⟨ψ₀, -⟩ := StandardSurface.exists_diffeomorph_of_hasEulerChar (S := A) (S' := B) h₁ h₂
  let ψ : OnePoint ↥(beyond e) ≃ₜ OnePoint ↥(beyond ι) := ψ₀.toHomeomorph
  obtain ⟨o⟩ := SurfaceOrientation.nonempty_of_orientable hNo
  have key : ∀ f : ℂ → OnePoint ↥(beyond ι), IsOpenEmbedding f →
      ∃ (d : StringNet.DiscFamily o Unit) (a : ℂ → ℂ), (a = id ∨ a = conj) ∧
        d.disc () = f ∘ a := fun f hf => by
    have mk : ∀ a : ℂ → ℂ, IsOpenEmbedding (f ∘ a) → (∀ z, o.IsPositiveAt (f ∘ a) z) →
        ∃ d : StringNet.DiscFamily o Unit, d.disc () = f ∘ a := fun a ha hpos =>
      ⟨⟨fun _ => f ∘ a, fun _ => ha.continuous.continuousOn,
        fun x _ y _ h => Prod.ext rfl (ha.injective h), fun _ z _ => hpos z⟩, rfl⟩
    rcases o.isPositiveAt_or_conj hf with h | h
    · obtain ⟨d, hd⟩ := mk id hf h
      exact ⟨d, id, Or.inl rfl, hd⟩
    · obtain ⟨d, hd⟩ := mk _ (hf.comp Complex.conjLIE.toHomeomorph.isOpenEmbedding) h
      exact ⟨d, _, Or.inr rfl, hd⟩
  obtain ⟨i, a, ha, hi⟩ := key _ (ψ.isOpenEmbedding.comp (isOpenEmbedding_capMap he))
  obtain ⟨j, b, hb, hj⟩ := key _ (isOpenEmbedding_capMap hι)
  have : PreconnectedSpace (OnePoint ↥(beyond ι)) :=
    (connectedSpace_capped hι).toPreconnectedSpace
  obtain ⟨P, -, hP⟩ := StringNet.DiscFamily.exists_isPush_eqOn hN i j fun _ => by
    rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial
  have haa : ∀ z, a (a z) = z := fun z => by rcases ha with rfl | rfl <;> simp
  refine ⟨ψ.trans P, b ∘ a, ?_, fun z hz => ?_⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact Or.inl (funext fun z => by simp)
  · have hz' : a z ∈ closedBall (0 : ℂ) 1 := by
      rcases ha with rfl | rfl <;> simpa using hz
    have := hP () hz'
    simp only [comp_apply, hi, hj, haa] at this
    exact this

/-- Two open embeddings of the punctured torus into a closed connected orientable surface agree
on the outer torus after a homeomorphism of the surface, one of them possibly reflected. -/
theorem exists_homeomorph_eqOn_outerTorus
    (he : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => e z)
    (hι : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => ι z)
    (hS : IsOrientableManifold 2 S) (hint : manifoldInterior 2 S = univ) {χ : ℤ}
    (hχ : HasEulerChar S χ) :
    ∃ h : S ≃ₜ S, (∀ p ∈ outerTorus, e p = h (ι p)) ∨
      ∀ p ∈ outerTorus, e p = h (ι (reflectTorus p)) := by
  obtain ⟨Φ, c, hc, hΦ⟩ := exists_homeomorph_capped he hι hS hint hχ
  suffices H : ∀ σ : Circle × Circle → Circle × Circle, Continuous σ → Involutive σ →
      MapsTo σ (torusAngle '' ball 0 (19 / 16))ᶜ (torusAngle '' ball 0 (19 / 16))ᶜ →
      Involutive c → c 0 = 0 → (∀ z, ‖c z‖ = ‖z‖) →
      (∀ z ≠ 0, torusAngle (ringChart (c z)) = σ (torusAngle (ringChart z))) →
      ∃ h : S ≃ₜ S, ∀ p ∈ outerTorus, e p = h (ι (σ p)) by
    rcases hc with rfl | rfl
    · obtain ⟨h, hh⟩ := H id continuous_id (fun _ => rfl) (mapsTo_id _) (fun _ => rfl) rfl
        (fun _ => rfl) fun _ _ => rfl
      exact ⟨h, Or.inl hh⟩
    · obtain ⟨h, hh⟩ := H reflectTorus (by unfold reflectTorus; fun_prop) involutive_reflectTorus
        (fun p hp h => hp ((reflectTorus_mem_image_iff fun z hz => by simpa using hz).1 h))
        Complex.conj_conj (map_zero _) Complex.norm_conj
        fun z _ => by rw [ringChart_conj, reflectTorus_torusAngle]
      exact ⟨h, Or.inr hh⟩
  intro σ hσ hσσ hσD hcc hc0 hcn hcσ
  have hcσ' : ∀ z ≠ 0, c z ≠ 0 ∧ torusAngle (ringChart (c z)) = σ (torusAngle (ringChart z)) :=
    fun z hz => ⟨fun h => hz (by rw [← hcc z, h, hc0]), hcσ z hz⟩
  have hΦ' : ∀ z ∈ closedBall (0 : ℂ) 1, Φ.symm (capMap ι z) = capMap e (c z) := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hΦ _ (by simpa [hcn] using hz), hcc]
  obtain ⟨F, hF, hFD, hFK⟩ := exists_glue he hι hσ hσD hc0 hcσ' Φ hΦ
  obtain ⟨G, hG, hGD, hGK⟩ := exists_glue hι he hσ hσD hc0 hcσ' Φ.symm hΦ'
  refine ⟨{
    toFun := G
    invFun := F
    left_inv := leftInverse_glue hι he hσσ hσD hcc hcn hcσ' Φ.symm hΦ' hGD hFD hGK
      (by simpa using hFK)
    right_inv := leftInverse_glue he hι hσσ hσD hcc hcn hcσ' Φ hΦ hFD hGD hFK hGK
    continuous_toFun := hG
    continuous_invFun := hF }, fun p hp => ?_⟩
  have hpD : p ∈ (torusAngle '' ball 0 (19 / 16))ᶜ := (outerTorus_eq.le.trans
    (compl_subset_compl.2 (image_mono (ball_subset_ball (by norm_num))))) hp
  exact ((hGD _ (hσD hpD)).trans (congrArg e (hσσ p))).symm

end Canon.CassonHeegaard

end
