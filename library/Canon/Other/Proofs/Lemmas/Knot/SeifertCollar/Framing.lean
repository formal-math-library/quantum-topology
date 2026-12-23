import Canon.Other.Proofs.Lemmas.Knot.Exterior.Abelianization
import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedHomology

/-!
# A longitude on a Seifert surface is the preferred one

The collar of a Seifert surface gives a map of the complement of the knot to the circle which
takes the value `-1` exactly on the surface and winds once along a loop crossing it. A longitude
lying on the surface does not wind, so the tube is Seifert framed.

## Main results

* `Canon.SeifertSurface.exists_circleMap_compl`
* `Canon.SeifertSurface.isSeifertFramed_of_longitude_subset`
-/

noncomputable section

open Set Filter Topology Real
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon.SeifertSurface

/-- A map of the complement of a knot to the circle which is `-1` exactly on a Seifert surface,
and a loop along which it winds once. -/
theorem exists_circleMap_compl {K : Knot} (F : SeifertSurface K.1) {C : Set SphereThree}
    (hC : C = K.1.sphereImage) :
    ∃ θ : C(↥Cᶜ, Circle), (∀ x : ↥Cᶜ, θ x = Circle.exp π ↔
        (x : SphereThree) ∈ toSphereThree '' F.carrier) ∧
      ∃ (a : ↥Cᶜ) (l : Path a a) (L : C(I, ℝ)),
        (∀ s, Circle.exp (L s) = θ (l s)) ∧ L 1 - L 0 = 2 * π := by
  classical
  subst hC
  obtain ⟨δ, ⟨hinj, hcol⟩, hδ⟩ := (F.eventually_collar.and self_mem_nhdsWithin).exists
  replace hδ : (0 : ℝ) < δ := hδ
  -- the width of the collar shrinks towards the knot
  let η : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => δ / 2 * min 1 (Metric.infDist p K.1.image)
  have hηc : Continuous η := 
    continuous_const.mul (continuous_const.min (Metric.continuous_infDist_pt _))
  have hηδ : ∀ p, η p ≤ δ / 2 := fun p =>
    mul_le_of_le_one_right (half_pos hδ).le (min_le_left _ _)
  have hηK : ∀ p ∈ K.1.image, η p = 0 := fun p hp => by simp [η, Metric.infDist_zero_of_mem hp]
  have hne : K.1.image.Nonempty :=
    ⟨_, mem_iUnion.2 ⟨⟨0, K.2.symm ▸ Nat.one_pos⟩, 0, rfl⟩⟩
  have hη0 : ∀ p : ↥(F.carrier \ K.1.image), 0 < η p := fun p => mul_pos (half_pos hδ)
    (lt_min one_pos ((K.1.isCompact_image.isClosed.notMem_iff_infDist_pos hne).1 p.2.2))
  have hcompl : ∀ q : ↥(F.carrier \ K.1.image) × ↥(Ioo (-δ) δ),
      toSphereThree (F.pushOff q.2 (q.1 : EuclideanSpace ℝ (Fin 3))) ∈ (K.1.sphereImage)ᶜ :=
    fun q ⟨x, hx, he⟩ =>
      F.pushOff_notMem_image hinj q.1.2 q.2.2 (toSphereThree_injective he ▸ hx)
  set c : ↥(F.carrier \ K.1.image) × ↥(Ioo (-δ) δ) → ↥(K.1.sphereImage)ᶜ :=
    fun q => ⟨_, hcompl q⟩
  have hc : IsOpenEmbedding c :=
    (K.1.isClosed_sphereImage.isOpen_compl.isOpenEmbedding_subtypeVal.of_comp_iff c).1
      (isOpenEmbedding_toSphereThree.comp hcol)
  let height : ↥(F.carrier \ K.1.image) × ↥(Ioo (-δ) δ) → Circle := fun q =>
    if |(q.2 : ℝ)| ≤ η q.1 then Circle.exp (π * ((q.2 : ℝ) / η q.1 + 1)) else 1
  let f : ↥(K.1.sphereImage)ᶜ → Circle := Function.extend c height fun _ => 1
  set A : Set ↥(K.1.sphereImage)ᶜ := c '' {q | |(q.2 : ℝ)| ≤ η q.1}
  have hA : IsClosed A := by
    have hT : IsCompact ((F.carrier ×ˢ Icc (-(δ / 2)) (δ / 2)) ∩
        {q : EuclideanSpace ℝ (Fin 3) × ℝ | |q.2| ≤ η q.1}) :=
      (F.isCompact.prod isCompact_Icc).inter_right
        (isClosed_le continuous_snd.abs (hηc.comp continuous_fst))
    have hcpt := (hT.image_of_continuousOn
      (f := fun q : EuclideanSpace ℝ (Fin 3) × ℝ => toSphereThree (F.pushOff q.2 q.1))
      (continuous_toSphereThree.comp_continuousOn (continuousOn_fst.add (continuousOn_snd.smul
        (F.continuousOn_normal.comp continuousOn_fst fun q hq => hq.1.1))))).isClosed
    convert hcpt.preimage continuous_subtype_val using 1
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, q.2), ⟨⟨q.1.2.1, abs_le.1 (le_trans hq (hηδ _))⟩, hq⟩, rfl⟩
    · rintro ⟨⟨p, s⟩, ⟨⟨hp, hs⟩, hsη⟩, he⟩
      have hs' : s ∈ Ioo (-δ) δ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hpK : p ∉ K.1.image := fun hpK => by
        obtain rfl : s = 0 := abs_nonpos_iff.1 (le_of_le_of_eq hsη (hηK p hpK))
        exact y.2 ⟨p, hpK, by simpa [pushOff] using he⟩
      exact ⟨(⟨p, hp, hpK⟩, ⟨s, hs'⟩), hsη, Subtype.ext he⟩
  have hf : ∀ q, f (c q) = height q := fun q => hc.injective.extend_apply _ _ q
  have hf1 : ∀ y, y ∉ c '' {q | |(q.2 : ℝ)| < η q.1} → f y = 1 := fun y hy => by
    by_cases hr : y ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      have hq : η q.1 ≤ |(q.2 : ℝ)| := le_of_not_gt fun h => hy ⟨q, h, rfl⟩
      rw [hf]
      rcases hq.eq_or_lt with h | h
      · simp only [height, if_pos h.symm.le]
        rcases abs_cases (q.2 : ℝ) with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [show (q.2 : ℝ) = η q.1 by linarith, div_self (hη0 q.1).ne',
            mul_comm, one_add_one_eq_two,
            Circle.exp_two_pi]
        · rw [show (q.2 : ℝ) = -η q.1 by linarith, neg_div, div_self (hη0 q.1).ne',
            neg_add_cancel,
            mul_zero, Circle.exp_zero]
      · simp only [height, if_neg h.not_ge]
    · exact Function.extend_apply' _ _ _ hr
  have hcont : Continuous f := by
    have h1 : ContinuousOn f A := by
      rw [hc.isInducing.continuousOn_image_iff]
      refine (Continuous.continuousOn (show Continuous fun q :
        ↥(F.carrier \ K.1.image) × ↥(Ioo (-δ) δ) => Circle.exp (π * ((q.2 : ℝ) / η q.1 + 1)) from
          Circle.exp.continuous.comp (continuous_const.mul ((((continuous_subtype_val.comp
            continuous_snd).div (hηc.comp (continuous_subtype_val.comp continuous_fst))
              fun q => (hη0 q.1).ne')).add continuous_const)))).congr fun q hq => ?_
      rw [Function.comp_apply, hf]
      exact if_pos hq
    have h2 : ContinuousOn f (c '' {q | |(q.2 : ℝ)| < η q.1})ᶜ :=
      continuousOn_const.congr fun y hy => hf1 y hy
    rw [← continuousOn_univ, show (univ : Set ↥(K.1.sphereImage)ᶜ) =
      A ∪ (c '' {q | |(q.2 : ℝ)| < η q.1})ᶜ from (eq_univ_of_forall fun y =>
        (em (y ∈ A)).imp id fun hy ⟨q, hq, he⟩ => hy ⟨q, show |(q.2 : ℝ)| ≤ η q.1 from
          le_of_lt hq,
          he⟩).symm]
    exact h1.union_of_isClosed h2 hA (hc.isOpenMap _ (isOpen_lt
      ((continuous_subtype_val.comp continuous_snd).abs)
      (hηc.comp (continuous_subtype_val.comp continuous_fst)))).isClosed_compl
  have hne1 : (1 : Circle) ≠ Circle.exp π := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ).re) h
    simp at this
    linarith
  have hiff : ∀ x : ↥(K.1.sphereImage)ᶜ, f x = Circle.exp π ↔
      (x : SphereThree) ∈ toSphereThree '' F.carrier := fun x => by
    constructor
    · intro h
      by_contra hx
      by_cases hr : x ∈ c '' {q | |(q.2 : ℝ)| < η q.1}
      · obtain ⟨q, hq, rfl⟩ := hr
        rw [hf] at h
        simp only [height, if_pos (le_of_lt hq.out)] at h
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
        have hlt := abs_lt.1 (show |(q.2 : ℝ) / η q.1| < 1 by
          rw [abs_div, abs_of_pos (hη0 q.1), div_lt_one (hη0 q.1)]; exact hq)
        have hk2 : (q.2 : ℝ) / η q.1 = 2 * k := mul_left_cancel₀ pi_ne_zero (by linarith)
        have h1 : ((k : ℤ) : ℝ) < 1 := by linarith
        have h2 : (-1 : ℝ) < k := by linarith
        norm_cast at h1 h2
        obtain rfl : k = 0 := by omega
        have hq0 : (q.2 : ℝ) = 0 := by simpa [(hη0 q.1).ne'] using hk2
        exact hx ⟨q.1, q.1.2.1, by simp [c, hq0, pushOff]⟩
      · exact hne1 ((hf1 x hr).symm.trans h)
    · rintro ⟨p, hp, hpx⟩
      have hpK : p ∉ K.1.image := fun h => x.2 ⟨p, h, hpx⟩
      have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
      rw [show x = c (⟨p, hp, hpK⟩, ⟨0, h0⟩) from
        Subtype.ext (by simp [c, pushOff, hpx]), hf]
      simp [height, (hη0 ⟨p, hp, hpK⟩).le]
  -- a loop through the collar and back off the surface
  obtain ⟨p₀, hp₀⟩ := F.isPathConnected_interior.nonempty
  set e := η p₀
  have he0 : 0 < e := hη0 ⟨p₀, hp₀⟩
  have heδ : e ≤ δ / 2 := hηδ p₀
  have hm : ∀ t : I, e * ((t : ℝ) - 1 / 2) ∈ Ioo (-δ) δ := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  let across : I → ↥(K.1.sphereImage)ᶜ := fun t => c (⟨p₀, hp₀⟩, ⟨_, hm t⟩)
  let P : Path (across 0) (across 1) :=
    ⟨⟨across, hc.continuous.comp (by fun_prop)⟩, rfl, rfl⟩
  have hoff : ∀ t : I, (t : ℝ) ≠ 1 / 2 →
      F.pushOff (e * ((t : ℝ) - 1 / 2)) p₀ ∈ F.carrierᶜ := fun t ht =>
    F.pushOff_notMem hinj hp₀.1 (hm t) (mul_ne_zero he0.ne' (sub_ne_zero.2 ht))
  obtain ⟨β, hβ⟩ := F.isPathConnected_compl.joinedIn _ (hoff 1 (by norm_num))
    _ (hoff 0 (by norm_num))
  let R : Path (across 1) (across 0) :=
    ⟨⟨fun t => ⟨toSphereThree (β t), fun ⟨x, hx, he⟩ =>
      hβ t (toSphereThree_injective he ▸ F.image_subset hx)⟩,
      (continuous_toSphereThree.comp β.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg toSphereThree β.source), Subtype.ext (congrArg toSphereThree β.target)⟩
  have hslit : ∀ t, (f (R t) : ℂ) ∈ Complex.slitPlane := fun t => by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h => ?_, Circle.coe_ne_zero _⟩
    have : f (R t) = Circle.exp π := by rw [← Circle.exp_arg (f (R t)), h]
    obtain ⟨x, hx, he⟩ := (hiff _).1 this
    exact hβ t (toSphereThree_injective he ▸ hx)
  have hmid : ∀ t, f (P t) = Circle.exp (π * ((t : ℝ) - 1 / 2 + 1)) := fun t => by
    show f (c _) = _
    rw [hf]
    simp only [height]
    rw [if_pos (show |e * ((t : ℝ) - 1 / 2)| ≤ e by
      rw [abs_mul, abs_of_pos he0]
      exact mul_le_of_le_one_right he0.le (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)),
      mul_div_cancel_left₀ _ he0.ne']
  have hend : ∀ t : I, f (R t) = Circle.exp (2 * π + Complex.arg (f (R t))) := fun t => by
    rw [Circle.exp_add, Circle.exp_two_pi, one_mul, Circle.exp_arg]
  have harg : ∀ θ : ℝ, θ ∈ Ioc (-π) π → Complex.arg (Circle.exp θ : ℂ) = θ := fun θ hθ => by
    rw [Circle.coe_exp, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self two_pi_pos).2 (by constructor <;> linarith [hθ.1, hθ.2])
  have hR0 : Complex.arg (f (R 0) : ℂ) = -(π / 2) := by
    rw [R.source, ← P.target, hmid, show π * (((1 : I) : ℝ) - 1 / 2 + 1) =
      2 * π + -(π / 2) by simp; ring, Circle.exp_add, Circle.exp_two_pi, one_mul,
      harg _ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩]
  have hR1 : Complex.arg (f (R 1) : ℂ) = π / 2 := by
    rw [R.target, ← P.source, hmid, show π * (((0 : I) : ℝ) - 1 / 2 + 1) = π / 2 by simp; ring,
      harg _ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩]
  let L₁ : Path (π / 2) (3 * π / 2) :=
    ⟨⟨fun t => π * ((t : ℝ) - 1 / 2 + 1), by fun_prop⟩, by simp; ring, by simp; ring⟩
  let L₂ : Path (3 * π / 2) (5 * π / 2) :=
    ⟨⟨fun t => 2 * π + Complex.arg (f (R t) : ℂ), continuous_const.add
      (continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := Complex.arg)
        (f := fun t => (f (R t) : ℂ)) (Complex.continuousAt_arg (hslit t))
        ((continuous_subtype_val.comp (hcont.comp R.continuous)).continuousAt))⟩,
      by simp only [hR0]; ring, by simp only [hR1]; ring⟩
  refine ⟨⟨f, hcont⟩, hiff, across 0, P.trans R, (L₁.trans L₂).toContinuousMap, fun s => ?_, ?_⟩
  · show Circle.exp ((L₁.trans L₂) s) = f ((P.trans R) s)
    simp only [Path.trans_apply]
    split_ifs
    · exact (hmid _).symm
    · exact (hend _).symm
  · show (L₁.trans L₂) 1 - (L₁.trans L₂) 0 = _
    rw [Path.target, Path.source]
    ring

/-- A tube about a knot whose longitude lies on a Seifert surface is Seifert framed. -/
theorem isSeifertFramed_of_longitude_subset {K : Knot} (F : SeifertSurface K.1)
    {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hK : tubeCore τ = K.1.sphereImage)
    (hlong : ∀ z, τ (SolidTorus.boundaryMap (z, 1)) ∈ toSphereThree '' F.carrier) :
    IsSeifertFramed τ := by
  obtain ⟨θ, hθ, a, l, L, hL, hLk⟩ := F.exists_circleMap_compl hK
  have : PathConnectedSpace ↥(tubeCore τ)ᶜ := by
    have := K.1.pathConnectedSpace_compl_sphereImage
    exact (Homeomorph.setCongr (show (K.1.sphereImage)ᶜ = (tubeCore τ)ᶜ by
      rw [hK])).surjective.pathConnectedSpace (Homeomorph.setCongr _).continuous
  set x := hτ.torusToCompl (1, 1)
  let χ : FundamentalGroup ↥(tubeCore τ)ᶜ x →* Multiplicative ℤ := windingHom θ x
  have hlam : χ hτ.longitudeClass = 1 := by
    let p : Path x x := circlePath.map hτ.longitudeLoop.continuous
    have h := windingHom_conj θ (Path.refl x) p (k := 0) ⟨fun _ => π, continuous_const⟩
      (fun s => ((hθ (p s)).2 (hlong _)).symm) (by simp)
    rw [ofAdd_zero] at h
    rw [← h]
    refine congrArg χ (congrArg FundamentalGroup.fromPath ?_)
    show Path.Homotopic.Quotient.mk p =
      Path.Homotopic.Quotient.mk (((Path.refl x).trans p).trans (Path.refl x).symm)
    rw [Path.refl_symm]
    exact (Quotient.sound ((Path.Homotopic.trans_refl _).trans
      (Path.Homotopic.refl_trans p))).symm
  obtain ⟨γ, hγ⟩ : ∃ γ, χ γ = Multiplicative.ofAdd 1 :=
    ⟨_, windingHom_conj θ (PathConnectedSpace.somePath x a) l (k := 1) L hL (by simp [hLk])⟩
  have hab : ∀ g, ∃ n : ℤ, χ g = χ hτ.meridianClass ^ n ∧
      Abelianization.of g = Abelianization.of hτ.meridianClass ^ n := fun g => by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1
      (hτ.zpowers_meridianClass ▸ Subgroup.mem_top (Abelianization.of g))
    refine ⟨n, ?_, hn.symm⟩
    rw [← Abelianization.lift_apply_of χ g, ← hn, map_zpow, Abelianization.lift_apply_of]
  obtain ⟨m, hm, -⟩ := hab γ
  obtain ⟨n, hn, hn'⟩ := hab hτ.longitudeClass
  rw [hγ] at hm
  rw [hlam] at hn
  have hne : (χ hτ.meridianClass).toAdd ≠ 0 := fun h => by
    have := congrArg Multiplicative.toAdd hm
    simp [toAdd_zpow, h] at this
  have hn0 : n = 0 := by
    have := congrArg Multiplicative.toAdd hn
    simpa [toAdd_zpow, hne] using this.symm
  refine ⟨hτ, ?_⟩
  rw [hn0, zpow_zero] at hn'
  exact hn'

end Canon.SeifertSurface
