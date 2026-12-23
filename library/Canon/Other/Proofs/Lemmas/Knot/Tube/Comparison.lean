import Canon.Other.Proofs.Lemmas.Knot.TameComplement
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Knot.Tube.Sign
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Order

/-!
# Two Seifert tubes about one core have the same peripheral pair

For orientation-preserving Seifert-framed tubes about one core in the 3-sphere there is an
isomorphism of the knot groups that takes meridian and longitude to meridian and longitude, or
both to their inverses. If the two cores run in the same direction, it takes each class of the
boundary torus to the class with the same coefficients.
-/

noncomputable section

open Topology

namespace Canon

open SphereThree

variable {τ τ' : SolidTorus → SphereThree}

/-- The class in first homology of the complement of a straight loop on the boundary torus. -/
private def torusHomology (hτ : IsTube τ) (p q : ℤ) :
    AbelianizedFundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl 1) :=
  abelianizedClass (FundamentalGroup.mapOfEq hτ.torusToCompl rfl (torusBaseClass p q))

private theorem torusHomology_add (hτ : IsTube τ) (a b a' b' : ℤ) :
    torusHomology hτ a b + torusHomology hτ a' b' = torusHomology hτ (a + a') (b + b') := by
  rw [torusHomology, torusHomology, torusHomology, ← torusBaseClass_mul, map_mul, abelianizedClass,
    abelianizedClass, abelianizedClass, map_mul]
  rfl

private theorem torusHomology_mapOfEq (hτ : IsTube τ) {M : C(Torus, Torus)} (hM : M 1 = 1)
    (h : hτ.torusToCompl.Homotopic (hτ.torusToCompl.comp M)) (p q : ℤ) :
    torusHomology hτ p q = abelianizedClass (FundamentalGroup.mapOfEq hτ.torusToCompl rfl
      (FundamentalGroup.mapOfEq M hM (torusBaseClass p q))) := by
  obtain ⟨c, hc⟩ := exists_mulEquiv_of_homotopic h (x := (1 : Torus)) (y := hτ.torusToCompl 1)
    (z := hτ.torusToCompl 1) rfl (congrArg hτ.torusToCompl hM)
  rw [torusHomology, mapOfEq_comp (z := hτ.torusToCompl 1) _ _ _ _ (congrArg hτ.torusToCompl hM),
    ← hc, equivOfPath_loop]
  exact congrArg Additive.ofMul (by rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left])

private theorem torusHomology_zero_right_ne (hτ : IsTube τ) {k : ℤ} (hk : k ≠ 0) :
    torusHomology hτ k 0 ≠ 0 := fun h => by
  refine hτ.not_isNullHomologousCurve_meridianPower hk ?_
  have e := mapOfEq_torusBaseClass hτ.torusToCompl (hτ.meridianPower k) k 0
    (fun z => by simp [IsTube.meridianPower, torusCurve])
    (congrArg hτ.torusToCompl (show (1 : Torus) = (1, (1 : Circle) ^ k) by simp [Prod.ext_iff]))
  have h1 : hτ.torusToCompl 1 = hτ.meridianPower k 1 :=
    congrArg hτ.torusToCompl (show (1 : Torus) = (1, (1 : Circle) ^ k) by simp [Prod.ext_iff])
  have key : ∀ y (hy : hτ.torusToCompl 1 = y),
      abelianizedClass (FundamentalGroup.mapOfEq hτ.torusToCompl hy (torusBaseClass k 0)) = 0 :=
    fun y hy => by subst hy; exact h
  exact (congrArg abelianizedClass e).symm.trans (key _ h1)

private theorem torusHomology_longitude (hτ : IsTube τ) (hS : IsSeifertFramed τ) :
    torusHomology hτ 0 1 = 0 := by
  obtain ⟨hτ₁, hnull⟩ := hS
  have e := mapOfEq_torusBaseClass hτ.torusToCompl hτ.longitudeLoop 0 1
    (fun z => by simp [IsTube.longitudeLoop, torusCurve]) rfl
  exact (congrArg abelianizedClass e).trans hnull

/-- The data read off a transition map from the first tube to the second. -/
private theorem matrix_of_transition (hτ : IsTube τ) (hτ' : IsTube τ')
    (hK : tubeCore τ' = tubeCore τ) {f f' : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hf' : IsOpenEmbedding f') (hfτ : ∀ p, τ p = f (p.1, p.2)) (hfτ' : ∀ p, τ' p = f' (p.1, p.2))
    (hfo : ∀ v : EuclideanSpace ℝ (Fin 3), f (Circle.exp (v 0), ⟨v 1, v 2⟩) ≠ northPole →
      IsOrientationPreservingAt
        (fun u => ofSphereThree (f (Circle.exp (u 0), ⟨u 1, u 2⟩))) v)
    (hfo' : ∀ v : EuclideanSpace ℝ (Fin 3), f' (Circle.exp (v 0), ⟨v 1, v 2⟩) ≠ northPole →
      IsOrientationPreservingAt
        (fun u => ofSphereThree (f' (Circle.exp (u 0), ⟨u 1, u 2⟩))) v)
    {ε : ℝ} (hε : 0 < ε) {G : C(Circle × ℂ, Circle × ℂ)}
    (hfG : ∀ z w, ‖w‖ ≤ ε → f (G (z, w)) = f' (z, w))
    (hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0) :
    ∃ (a c d : ℤ) (k : C(Circle, Circle)) (θ : C(Circle, ℝ)),
      ((tubeComplCongr hK).comp hτ'.torusToCompl).Homotopic
        (hτ.torusToCompl.comp (torusMatrixMap a 0 c d)) ∧
      (∀ z, τ (SolidTorus.core (k z)) = τ' (SolidTorus.core z)) ∧
      (∀ z, k z = Circle.exp (θ z) * z ^ a) ∧
      ((a = 1 ∨ a = -1) → (d = 1 ∨ d = -1) → a = d) ∧ (∀ z, (G (z, 0)).1 = k z) ∧
      (transitionTorusMap G hε.ne' hG).Homotopic (torusMatrixMap a 0 c d) := by
  let k : C(Circle, Circle) := ⟨fun z => (G (z, 0)).1, by fun_prop⟩
  obtain ⟨θ, a, hk⟩ := exists_eq_exp_mul_zpow k
  obtain ⟨a', b, c, d, hM⟩ := exists_homotopic_torusMatrixMap (transitionTorusMap G hε.ne' hG)
  have hka : (k.comp ContinuousMap.fst).Homotopic (torusCharacter a 0) :=
    ⟨⟨⟨fun x => Circle.exp ((1 - (x.1 : ℝ)) * θ x.2.1) * x.2.1 ^ a, by fun_prop⟩,
      fun p => by simp [hk], fun p => by simp [torusCharacter]⟩⟩
  have hfst : (torusCharacter a' b).Homotopic (torusCharacter a 0) :=
    (((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp hM).symm.trans
      (homotopic_fst_transitionTorusMap hε.ne' hG)).trans hka
  obtain ⟨rfl, rfl⟩ := torusCharacter_inj hfst
  refine ⟨a', c, d, k, θ, (homotopic_torusToCompl_comp hτ hτ' hK hf hf' hfτ hfτ' hε hfG hG).trans
    ((ContinuousMap.Homotopic.refl _).comp hM), fun z => ?_, hk, fun ha hd => ?_, fun _ => rfl,
    hM⟩
  · rw [hfτ, hfτ']
    have h0 : G (z, 0) = (k z, 0) := Prod.ext rfl ((hG z 0).2 rfl)
    simpa [SolidTorus.core, h0] using hfG z 0 (by simp [hε.le])
  · exact eq_of_orientation hf hf' hfo hfo' hε hfG hG hk ha hd
      ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp hM)

/-- The data read off some transition map from the first tube to the second. -/
private theorem exists_matrix (hτ : IsTube τ) (hτ' : IsTube τ')
    (ho : IsOrientationPreservingTube τ) (ho' : IsOrientationPreservingTube τ')
    (hK : tubeCore τ' = tubeCore τ) :
    ∃ (a c d : ℤ) (k : C(Circle, Circle)) (θ : C(Circle, ℝ)),
      ((tubeComplCongr hK).comp hτ'.torusToCompl).Homotopic
        (hτ.torusToCompl.comp (torusMatrixMap a 0 c d)) ∧
      (∀ z, τ (SolidTorus.core (k z)) = τ' (SolidTorus.core z)) ∧
      (∀ z, k z = Circle.exp (θ z) * z ^ a) ∧
      ((a = 1 ∨ a = -1) → (d = 1 ∨ d = -1) → a = d) := by
  obtain ⟨f, hf, hfτ, hfo⟩ := ho
  obtain ⟨f', hf', hfτ', hfo'⟩ := ho'
  have hcore : Set.range (fun z => f' (z, 0)) = Set.range (fun z => f (z, 0)) := by
    convert hK using 1 <;> simp [tubeCore, SolidTorus.core, Function.comp_def, hfτ, hfτ']
  obtain ⟨ε, hε, G, hfG, hG⟩ := exists_tubeTransition hf hf' hcore
  obtain ⟨a, c, d, k, θ, h1, h2, h3, h4, -⟩ :=
    matrix_of_transition hτ hτ' hK hf hf' hfτ hfτ' hfo hfo' hε hfG hG
  exact ⟨a, c, d, k, θ, h1, h2, h3, h4⟩

/-- The degrees of the transition between two orientation-preserving tubes, the framings being
Seifert: along and about the core they are one and the same sign, and the longitude does not turn
about the core. -/
private theorem degrees_of_matrix (hτ : IsTube τ) (hτ' : IsTube τ')
    (ho : IsOrientationPreservingTube τ) (ho' : IsOrientationPreservingTube τ')
    (hS : IsSeifertFramed τ) (hS' : IsSeifertFramed τ') (hK : tubeCore τ' = tubeCore τ)
    {a c d : ℤ} {k : C(Circle, Circle)} {θ : C(Circle, ℝ)}
    (hM : ((tubeComplCongr hK).comp hτ'.torusToCompl).Homotopic
      (hτ.torusToCompl.comp (torusMatrixMap a 0 c d)))
    (hk : ∀ z, τ (SolidTorus.core (k z)) = τ' (SolidTorus.core z))
    (hθ : ∀ z, k z = Circle.exp (θ z) * z ^ a)
    (hsign : (a = 1 ∨ a = -1) → (d = 1 ∨ d = -1) → a = d) :
    (a = 1 ∨ a = -1) ∧ c = 0 ∧ d = a ∧
      ∃ e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl 1) ≃*
          FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusToCompl 1),
        ∀ i j, e (FundamentalGroup.mapOfEq hτ.torusToCompl rfl (torusBaseClass (a * i) (a * j))) =
          FundamentalGroup.mapOfEq hτ'.torusToCompl rfl (torusBaseClass i j) := by
  obtain ⟨a', c', d', k', θ', hM', hk', hθ', -⟩ := exists_matrix hτ' hτ ho' ho hK.symm
  have hinj : Function.Injective (τ ∘ SolidTorus.core) :=
    hτ.isEmbedding.injective.comp fun x y h => congrArg Prod.fst h
  have haa : a * a' = 1 := by
    have hkk : ∀ z, k (k' z) = z := fun z => hinj <| (hk _).trans (hk' z)
    have h0 := Circle.eq_zero_of_nullhomotopic_zpow (n := 1 - a' * a)
      (f := ⟨fun z => Circle.exp (θ (k' z) + a * θ' z), by fun_prop⟩) (fun z => by
        have hz := hkk z
        rw [hθ, show k' z ^ a = (Circle.exp (θ' z) * z ^ a') ^ a by rw [hθ'], mul_zpow,
          ← Circle.exp_zsmul, ← zpow_mul, ← mul_assoc, ← Circle.exp_add, zsmul_eq_mul] at hz
        rw [ContinuousMap.coe_mk, zpow_sub, zpow_one]
        exact eq_mul_inv_of_mul_eq hz)
      ⟨1, ⟨⟨⟨fun x => Circle.exp ((1 - (x.1 : ℝ)) * (θ (k' x.2) + a * θ' x.2)), by fun_prop⟩,
        fun z => by simp, fun z => by simp⟩⟩⟩
    linarith [mul_comm a' a]
  -- going there and back
  have hback : hτ.torusToCompl.Homotopic (hτ.torusToCompl.comp
      ((torusMatrixMap a 0 c d).comp (torusMatrixMap a' 0 c' d'))) := by
    have h := (ContinuousMap.Homotopic.refl (tubeComplCongr hK)).comp hM'
    exact h.trans (hM.comp (ContinuousMap.Homotopic.refl (torusMatrixMap a' 0 c' d')))
  have hclass := fun p q => torusHomology_mapOfEq hτ
    (show ((torusMatrixMap a 0 c d).comp (torusMatrixMap a' 0 c' d')) 1 = 1 by
      simp [torusMatrixMap_one]) hback p q
  have hcomp : ∀ p q, FundamentalGroup.mapOfEq
      ((torusMatrixMap a 0 c d).comp (torusMatrixMap a' 0 c' d'))
      (by simp [torusMatrixMap_one]) (torusBaseClass p q) =
      torusBaseClass (c * (a' * q) + d * (c' * q + d' * p)) (a * (a' * q)) := fun p q => by
    rw [← mapOfEq_comp _ _ (torusMatrixMap_one a' 0 c' d') (torusMatrixMap_one a 0 c d),
      mapOfEq_torusMatrixMap, mapOfEq_torusMatrixMap]
    simp
  have hdd : d * d' = 1 := by
    have h := hclass 1 0
    rw [hcomp, ← torusHomology] at h
    by_contra hne
    refine torusHomology_zero_right_ne hτ (sub_ne_zero.2 hne) ?_
    have h2 := torusHomology_add hτ (d * d' - 1) 0 1 0
    simp only [mul_zero, mul_one, zero_add, add_zero, sub_add_cancel] at h h2
    rwa [← h, add_eq_right] at h2
  have had : a = d :=
    hsign (Int.eq_one_or_neg_one_of_mul_eq_one haa) (Int.eq_one_or_neg_one_of_mul_eq_one hdd)
  subst had
  -- the framings agree
  obtain ⟨p, hp⟩ := exists_mulEquiv_of_homotopic hM.symm (x := (1 : Torus))
    (y := hτ.torusToCompl 1) (z := tubeComplCongr hK (hτ'.torusToCompl 1))
    (congrArg hτ.torusToCompl (torusMatrixMap_one a 0 c a)) rfl
  let ψ : FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusToCompl 1) ≃*
      FundamentalGroup ↥(tubeCore τ)ᶜ (tubeComplCongr hK (hτ'.torusToCompl 1)) :=
    { FundamentalGroup.map (tubeComplCongr hK) (hτ'.torusToCompl 1) with
      invFun := FundamentalGroup.map (tubeComplCongr hK.symm) (tubeComplCongr hK _)
      left_inv := fun g => (fundamentalGroup_map_comp _ _ g).symm.trans
        (fundamentalGroup_map_id g)
      right_inv := fun g => (fundamentalGroup_map_comp _ _ g).symm.trans
        (fundamentalGroup_map_id g) }
  let e := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).trans ψ.symm
  have he : ∀ i j, e (FundamentalGroup.mapOfEq hτ.torusToCompl rfl
      (torusBaseClass (c * j + a * i) (a * j))) =
        FundamentalGroup.mapOfEq hτ'.torusToCompl rfl (torusBaseClass i j) := fun i j => by
    have h := hp (torusBaseClass i j)
    rw [← mapOfEq_comp _ _ (torusMatrixMap_one a 0 c a) rfl, mapOfEq_torusMatrixMap] at h
    simp only [zero_mul, add_zero] at h
    show ψ.symm _ = _
    refine ψ.symm_apply_eq.2 (h.trans ?_)
    rw [← mapOfEq_comp (tubeComplCongr hK) hτ'.torusToCompl rfl rfl rfl]
    exact (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  have hc : c = 0 := by
    by_contra hne
    refine torusHomology_zero_right_ne hτ hne ?_
    have h' : abelianizedClass (e (FundamentalGroup.mapOfEq hτ.torusToCompl rfl
        (torusBaseClass (c * 1 + a * 0) (a * 1)))) = 0 :=
      (congrArg abelianizedClass (he 0 1)).trans (torusHomology_longitude hτ' hS')
    have h'' : torusHomology hτ c a = 0 := by
      have := congrArg (fun x => (MonoidHom.toAdditive
        (Abelianization.map e.symm.toMonoidHom)) x) h'
      simpa [abelianizedClass, torusHomology] using this
    have h3 := torusHomology_add hτ c 0 0 a
    rw [add_zero, zero_add, h''] at h3
    suffices h4 : torusHomology hτ 0 a = 0 by rwa [h4, add_zero] at h3
    rcases Int.eq_one_or_neg_one_of_mul_eq_one haa with rfl | rfl
    · exact torusHomology_longitude hτ hS
    · have h5 := torusHomology_add hτ 0 (-1) 0 1
      rw [torusHomology_longitude hτ hS, add_zero] at h5
      rw [h5, neg_add_cancel, add_zero, torusHomology, torusBaseClass_zero]
      exact (congrArg abelianizedClass (map_one _)).trans (congrArg Additive.ofMul (map_one _))
  subst hc
  exact ⟨Int.eq_one_or_neg_one_of_mul_eq_one haa, rfl, rfl, e, fun i j => by simpa using he i j⟩

/-- For two orientation-preserving Seifert-framed tubes about one core a transition map follows
the core with a degree `a = ±1` and acts on the boundary torus, up to homotopy, as `a` in both
factors. -/
theorem transition_degrees (hτ : IsTube τ) (hτ' : IsTube τ')
    (ho : IsOrientationPreservingTube τ) (ho' : IsOrientationPreservingTube τ')
    (hS : IsSeifertFramed τ) (hS' : IsSeifertFramed τ') (hK : tubeCore τ' = tubeCore τ)
    {f f' : Circle × ℂ → SphereThree} (hfτ : ∀ p, τ p = f (p.1, p.2))
    (hfτ' : ∀ p, τ' p = f' (p.1, p.2)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {G : C(Circle × ℂ, Circle × ℂ)} (hfG : ∀ z w, ‖w‖ ≤ ε → f (G (z, w)) = f' (z, w))
    (hG1 : ∀ z w, ‖w‖ ≤ ε → ‖(G (z, w)).2‖ ≤ 1) (hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0) :
    ∃ a : ℤ, (a = 1 ∨ a = -1) ∧
      (∃ θ : C(Circle, ℝ), ∀ z, (G (z, 0)).1 = Circle.exp (θ z) * z ^ a) ∧
      (transitionTorusMap G hε.ne' hG).Homotopic (torusMatrixMap a 0 0 a) := by
  obtain ⟨g, hg, hgτ, hgo⟩ := id ho
  obtain ⟨g', hg', hgτ', hgo'⟩ := id ho'
  have hgG : ∀ z w, ‖w‖ ≤ ε → g (G (z, w)) = g' (z, w) := fun z w hw => by
    have h1 : (G (z, w)).2 ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using hG1 z w hw
    have h2 : w ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using hw.trans hε1
    calc g (G (z, w)) = τ ((G (z, w)).1, ⟨_, h1⟩) :=
          (hgτ ((G (z, w)).1, ⟨(G (z, w)).2, h1⟩)).symm
      _ = f (G (z, w)) := hfτ _
      _ = f' (z, w) := hfG z w hw
      _ = τ' (z, ⟨w, h2⟩) := (hfτ' (z, ⟨w, h2⟩)).symm
      _ = g' (z, w) := hgτ' (z, ⟨w, h2⟩)
  obtain ⟨a, c, d, k, θ, h1, h2, h3, h4, h5, h6⟩ :=
    matrix_of_transition hτ hτ' hK hg hg' hgτ hgτ' hgo hgo' hε hgG hG
  obtain ⟨ha, rfl, rfl, -⟩ := degrees_of_matrix hτ hτ' ho ho' hS hS' hK h1 h2 h3 h4
  exact ⟨d, ha, ⟨θ, fun z => (h5 z).trans (h3 z)⟩, h6⟩

/-- For two orientation-preserving Seifert-framed tubes about one core the meridians and the
longitudes correspond, up to one sign, under an isomorphism of the knot groups. -/
theorem exists_mulEquiv_peripheral (hτ : IsTube τ) (hτ' : IsTube τ')
    (ho : IsOrientationPreservingTube τ) (ho' : IsOrientationPreservingTube τ')
    (hS : IsSeifertFramed τ) (hS' : IsSeifertFramed τ') (hK : tubeCore τ' = tubeCore τ) :
    ∃ (e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) ≃*
        FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusToCompl (1, 1))) (s : ℤ),
      (s = 1 ∨ s = -1) ∧ e (hτ.meridianClass ^ s) = hτ'.meridianClass ∧
        e (hτ.longitudeClass ^ s) = hτ'.longitudeClass := by
  obtain ⟨a, c, d, k, θ, hM, hk, hθ, hsign⟩ := exists_matrix hτ hτ' ho ho' hK
  obtain ⟨ha, -, -, e, he⟩ := degrees_of_matrix hτ hτ' ho ho' hS hS' hK hM hk hθ hsign
  have hμ : ∀ {σ : SolidTorus → SphereThree} (hσ : IsTube σ),
      FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 1 0) = hσ.meridianClass :=
    fun hσ => mapOfEq_torusBaseClass _ hσ.meridianLoop 1 0
      (fun z => by simp [IsTube.meridianLoop, torusCurve]) rfl
  have hl : ∀ {σ : SolidTorus → SphereThree} (hσ : IsTube σ),
      FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 0 1) = hσ.longitudeClass :=
    fun hσ => mapOfEq_torusBaseClass _ hσ.longitudeLoop 0 1
      (fun z => by simp [IsTube.longitudeLoop, torusCurve]) rfl
  have hsp : ∀ i j, FundamentalGroup.mapOfEq hτ.torusToCompl rfl (torusBaseClass i j) ^ a =
      FundamentalGroup.mapOfEq hτ.torusToCompl rfl (torusBaseClass (a * i) (a * j)) := fun i j => by
    rcases ha with rfl | rfl
    · simp
    · rw [zpow_neg_one, ← map_inv, ← torusBaseClass_neg]; simp
  refine ⟨e, a, ha, ?_, ?_⟩
  · refine ((congrArg (fun x => e (x ^ a)) (hμ hτ).symm).trans ?_).trans ((he 1 0).trans (hμ hτ'))
    rw [hsp]
  · refine ((congrArg (fun x => e (x ^ a)) (hl hτ).symm).trans ?_).trans ((he 0 1).trans (hl hτ'))
    rw [hsp]

/-- For two orientation-preserving Seifert-framed tubes whose cores differ by a change of the
parameter homotopic to the identity an isomorphism of the knot groups takes each straight loop of
the boundary torus to the straight loop with the same coefficients. -/
theorem exists_mulEquiv_torusBaseClass (hτ : IsTube τ) (hτ' : IsTube τ')
    (ho : IsOrientationPreservingTube τ) (ho' : IsOrientationPreservingTube τ')
    (hS : IsSeifertFramed τ) (hS' : IsSeifertFramed τ') (hK : tubeCore τ' = tubeCore τ)
    {φ : C(Circle, Circle)} (hφ : φ.Homotopic (ContinuousMap.id Circle))
    (hcore : ∀ z, τ' (SolidTorus.core z) = τ (SolidTorus.core (φ z))) :
    ∃ e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl 1) ≃*
        FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusToCompl 1),
      ∀ i j, e (FundamentalGroup.mapOfEq hτ.torusToCompl rfl (torusBaseClass i j)) =
        FundamentalGroup.mapOfEq hτ'.torusToCompl rfl (torusBaseClass i j) := by
  obtain ⟨a, c, d, k, θ, hM, hk, hθ, hsign⟩ := exists_matrix hτ hτ' ho ho' hK
  obtain ⟨-, -, -, e, he⟩ := degrees_of_matrix hτ hτ' ho ho' hS hS' hK hM hk hθ hsign
  have hkφ : k = φ := ContinuousMap.ext fun z =>
    congrArg Prod.fst (hτ.isEmbedding.injective ((hk z).trans (hcore z)))
  have hpow : k.Homotopic ⟨fun z => z ^ a, continuous_zpow a⟩ :=
    ⟨⟨⟨fun x => Circle.exp ((1 - (x.1 : ℝ)) * θ x.2) * x.2 ^ a, by fun_prop⟩,
      fun z => by simp [hθ], fun z => by simp⟩⟩
  obtain rfl : a = 1 := Circle.eq_of_homotopic_zpow (fun _ => rfl) (fun z => (zpow_one z).symm)
    (hpow.symm.trans (hkφ ▸ hφ))
  exact ⟨e, fun i j => by simpa using he i j⟩

end Canon
