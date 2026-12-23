/-
The exchanged planes of a stabilised manifold and their isometries.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SmallExchange
import Canon.Lemmas.HandleCalculus.Proofs.Wall.ExchangeSum
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumMoves
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.Exchanged
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.Flip
import Canon.Lemmas.SimplyConnectedFour.Isometry.Split
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Assembly

/-!
# The planes of a sum with `S² × S²`

The classes of the summand of a sum with `S² × S²` form a hyperbolic pair of exchanged classes,
and every isometry of this pair is a diffeomorphism: the factors may be interchanged and both
classes negated.  An exchanged class of the first summand stays one in the sum, so a manifold
stabilised twice has two orthogonal pairs of exchanged classes.

## Main results

* `IntegralForm.exists_lastPlane`: the pair of the summand, with its isometries.
* `IntegralForm.exists_liftedClass`: exchanged classes pass to sums.
-/

open Set Function Metric Manifold
open HandleCalculus HandleCalculus.Wall
open BordismB (IsInteriorSum IsSphereProductSum IsSumData IsStabilisation)
open scoped Manifold ContDiff

noncomputable section

namespace IntegralForm

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- An isometry fixing the orthogonal of a pair keeps or interchanges it, up to one sign. -/
theorem IsPair.exists_image {V : Type*} [AddCommGroup V] {B : LinearMap.BilinForm ℤ V} {u w : V}
    {g : V ≃ₗ[ℤ] V} (hp : IsPair B u w) (hB : B.IsSymm) (hU : Bijective fun x => B x)
    (hg : g ∈ isometries B) (hfix : ∀ z, B z u = 0 → B z w = 0 → g z = z) :
    ∃ ε : ℤ, ε * ε = 1 ∧ (g u = ε • u ∧ g w = ε • w ∨ g u = ε • w ∧ g w = ε • u) := by
  have hwu := (hp.symm hB).pairing
  have hspan : ∀ v, (v = u ∨ v = w) → g v = B (g v) w • u + B (g v) u • w := fun v hv => by
    refine sub_eq_zero.1 (eq_zero_of_forall hU fun y => ?_)
    set z := y - B y w • u - B y u • w with hz
    have hzu : B z u = 0 := by simp [hz, hp.left, hwu]
    have hzw : B z w = 0 := by simp [hz, hp.right, hp.pairing]
    have hvz : B (g v) z = 0 := by
      rw [← hfix z hzu hzw, hg]
      rcases hv with rfl | rfl <;> rw [hB.eq]
      exacts [hzu, hzw]
    have hy : y = z + B y w • u + B y u • w := by rw [hz]; abel
    have hvz' : B (g v) y = B y w * B (g v) u + B y u * B (g v) w := by
      conv_lhs => rw [hy]
      simp [hvz]
    simp [hvz', hB.eq u y, hB.eq w y, mul_comm]
    ring
  have hu := hspan u (Or.inl rfl)
  have hw := hspan w (Or.inr rfl)
  set a := B (g u) w
  set b := B (g u) u
  set c := B (g w) w
  set d := B (g w) u
  have e₁ : a * b = 0 := by
    have h := hg u u
    rw [hu, hp.left] at h
    simp [hp.left, hp.right, hp.pairing, hwu] at h
    linarith
  have e₂ : c * d = 0 := by
    have h := hg w w
    rw [hw, hp.right] at h
    simp [hp.left, hp.right, hp.pairing, hwu] at h
    linarith
  have e₃ : a * d + b * c = 1 := by
    have h := hg u w
    rw [hu, hw, hp.pairing] at h
    simp [hp.left, hp.right, hp.pairing, hwu] at h
    linarith
  rcases mul_eq_zero.1 e₁ with ha | hb
  · rw [ha, zero_mul, zero_add] at e₃
    have hd : d = 0 := by
      rcases mul_eq_zero.1 e₂ with h | h
      · rw [h, mul_zero] at e₃; exact absurd e₃ zero_ne_one
      · exact h
    obtain ⟨hcb, hbb⟩ : c = b ∧ b * b = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one e₃ with h | h <;> rw [h] at e₃ ⊢ <;>
        constructor <;> linarith
    exact ⟨b, hbb, Or.inr ⟨by rw [hu, ha, zero_smul, zero_add],
      by rw [hw, hd, hcb, zero_smul, add_zero]⟩⟩
  · rw [hb, zero_mul, add_zero] at e₃
    have hc : c = 0 := by
      rcases mul_eq_zero.1 e₂ with h | h
      · exact h
      · rw [h, mul_zero] at e₃; exact absurd e₃ zero_ne_one
    obtain ⟨hda, haa⟩ : d = a ∧ a * a = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one e₃ with h | h <;> rw [h] at e₃ ⊢ <;>
        constructor <;> linarith
    exact ⟨a, haa, Or.inl ⟨by rw [hu, hb, zero_smul, add_zero],
      by rw [hw, hc, hda, zero_smul, zero_add]⟩⟩

/-- The negative of an exchanged class is one. -/
theorem IsExchangedClass.neg {N : ClosedFour} {u : Classes N} (hu : IsExchangedClass N u) :
    IsExchangedClass N (-u) := by
  obtain ⟨Z, T, F, h, e, hZ, hev, a, rfl⟩ := hu
  exact ⟨Z, T, F, h, e, hZ, hev, -a, by rw [map_neg, map_neg]⟩

/-- A product of two spheres as a closed four-manifold is simply connected. -/
theorem simplyConnectedSpace_of_sphereProduct {S : ClosedFour}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2) : SimplyConnectedSpace S.carrier :=
  have := BordismB.connectedSpace_sphereTwo
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (S2 × S2) := SimplyConnectedSpace.prod
  ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- An odd or even manifold is even with its sum with `S² × S²`. -/
theorem hasEvenForm_of_sphereProductSum {Z W : ClosedFour} [SimplyConnectedSpace Z.carrier]
    (h : IsSphereProductSum Z W) (hev : HasEvenForm W) : HasEvenForm Z :=
  (hasEvenForm_stabilisation_iff (n := 1)
    (show IsStabilisation 1 Z W from ⟨Z, BordismB.Equiv.refl Z, h⟩)).1 hev

variable {S Z W : ClosedFour}

/-- **The pair of the summand of a sum with `S² × S²`**: both classes are exchanged, and the
isometries fixing its orthogonal are diffeomorphisms. -/
theorem exists_lastPlane [SimplyConnectedSpace Z.carrier]
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2)
    (hψ : S.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) ψ)
    (hs : IsInteriorSum S Z W) {Q : LinearMap.BilinForm ℤ (H₂ Z.carrier)}
    (hQ : IsHomologyIntersectionForm Z.orientation Q)
    {P : LinearMap.BilinForm ℤ (H₂ S.carrier)} (hP : IsHomologyIntersectionForm S.orientation P)
    {Q' : LinearMap.BilinForm ℤ (H₂ W.carrier)}
    (hQ' : IsHomologyIntersectionForm W.orientation Q') :
    ∃ (o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))) (i₁ : R4 → Z.carrier)
      (i₂ : R4 → S.carrier) (j₁ : Z.carrier → W.carrier) (j₂ : S.carrier → W.carrier)
      (hd : IsSumData o S Z W i₁ i₂ j₁ j₂)
      (Φ : H₂ W.carrier ≃ₗ[ℤ] H₂ Z.carrier × H₂ S.carrier) (u w : H₂ S.carrier),
      (∀ z z', Q' z z' = Q (Φ z).1 (Φ z').1 + P (Φ z).2 (Φ z').2) ∧
      (∀ a, Φ (push₂ (isNeck_of_sumData hd).glueLeft a) = (push₂ (inclCompl (i₁ 0)) a, 0)) ∧
      IsPair (classesForm Q') (classesEquiv W (Φ.symm (0, u))) (classesEquiv W (Φ.symm (0, w))) ∧
      IsExchangedClass W (classesEquiv W (Φ.symm (0, u))) ∧
      IsExchangedClass W (classesEquiv W (Φ.symm (0, w))) ∧
      (∀ z, ∃ m n : ℤ, z = m • u + n • w) ∧
      ∀ g ∈ isometries (classesForm Q'),
        (∀ z, classesForm Q' z (classesEquiv W (Φ.symm (0, u))) = 0 →
          classesForm Q' z (classesEquiv W (Φ.symm (0, w))) = 0 → g z = z) →
        g ∈ diffeoIsometries W := by
  have := simplyConnectedSpace_of_sphereProduct ψ
  have := simplyConnectedSpace_interiorSum hs
  obtain ⟨γ, hγ⟩ := exists_sphereGenerator
  obtain ⟨o, i₁, i₂, j₁, j₂, hd, Φ, T, F, h, e, D, u, σ, hΦ, hΦ₁, hΦ₂, -, -, hcore, hσ, huu,
    hpair, hgen⟩ := exists_planeExchange ψ hψ hs hγ hQ hP hQ'
  set w₀ := push₂ (⟨σ, σ.continuous⟩ : C(S.carrier, S.carrier)) u with hw₀
  obtain ⟨s, hs2, hsw⟩ : ∃ s : ℤ, s * s = 1 ∧ P u (s • w₀) = 1 := by
    rcases hpair with h1 | h1
    · exact ⟨1, rfl, by rw [map_zsmul, h1]; rfl⟩
    · exact ⟨-1, rfl, by rw [map_zsmul, h1]; rfl⟩
  have hww : P w₀ w₀ = 0 := (hP.apply_map_diffeomorph hP σ hσ u u).trans huu
  have hgen' : ∀ z, ∃ m n : ℤ, z = m • u + n • (s • w₀) := fun z => by
    obtain ⟨m, n, rfl⟩ := hgen z
    exact ⟨m, n * s, by rw [← mul_zsmul, mul_assoc, hs2, mul_one]⟩
  set u₀ := classesEquiv W (Φ.symm (0, u))
  set w := classesEquiv W (Φ.symm (0, s • w₀))
  have hp : IsPair (classesForm Q') u₀ w := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [u₀, w, classesForm_apply, hΦ, Φ.apply_symm_apply]
    · simp [huu]
    · simp [hww]
    · simpa using hsw
  have hev : HasEvenForm W → HasEvenForm Z := fun h' =>
    hasEvenForm_of_sphereProductSum ⟨S, ψ, hψ, hs⟩ h'
  have hu₀ : IsExchangedClass W u₀ :=
    ⟨Z, T, F, h, e, inferInstance, hev, γ, congrArg _ (Φ.injective (by
      rw [hcore, Φ.apply_symm_apply]))⟩
  -- the interchange and the negation
  obtain ⟨σW, hσW, hσz⟩ := exists_rightDiffeo hd Φ hΦ₁ hΦ₂ σ hσ
  obtain ⟨ν, hν, hνx⟩ := exists_diffeomorph_sphereProduct_neg ψ hψ
  obtain ⟨νW, hνW, hνz⟩ := exists_rightDiffeo hd Φ hΦ₁ hΦ₂ ν hν
  have hσu : push₂ (⟨σW, σW.continuous⟩ : C(W.carrier, W.carrier)) (Φ.symm (0, u)) =
      Φ.symm (0, w₀) := Φ.injective (by rw [hσz]; simp [hw₀])
  have hw : IsExchangedClass W w := by
    have h1 := hu₀.map σW hσW
    simp only [u₀, AddEquiv.symm_apply_apply, hσu] at h1
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hs2 with h2 | h2
    · simpa [w, h2] using h1
    · have h3 : w = -classesEquiv W (Φ.symm (0, w₀)) := by
        rw [← map_neg, ← map_neg]
        simp [w, h2]
      exact h3 ▸ h1.neg
  refine ⟨o, i₁, i₂, j₁, j₂, hd, Φ, u, s • w₀, hΦ, hΦ₁, hp, hu₀, hw, hgen', fun g hg hfix => ?_⟩
  have hperp : ∀ x, classesForm Q' (classesEquiv W x) u₀ = 0 →
      classesForm Q' (classesEquiv W x) w = 0 → (Φ x).2 = 0 := by
    intro x hxu hxw
    simp only [u₀, w, classesForm_apply, hΦ, Φ.apply_symm_apply, map_zero, zero_add] at hxu hxw
    refine form_injective hP (LinearMap.ext fun y => ?_)
    obtain ⟨m, n, rfl⟩ := hgen' y
    rw [map_zero, LinearMap.zero_apply, map_add, map_zsmul, map_zsmul, hxu, hxw]
    simp
  -- an element of the group is known by its values on the pair
  have hBs : (classesForm Q').IsSymm := classesForm_isSymm hQ'
  have hext : ∀ k : Classes W ≃ₗ[ℤ] Classes W,
      (∀ z, classesForm Q' z u₀ = 0 → classesForm Q' z w = 0 → k z = z) →
      k u₀ = g u₀ → k w = g w → g = k := by
    intro k hk hku hkw
    refine LinearEquiv.ext fun y => ?_
    obtain ⟨z, hz, hy⟩ : ∃ z, (classesForm Q' z u₀ = 0 ∧ classesForm Q' z w = 0) ∧
        y = z + classesForm Q' y w • u₀ + classesForm Q' y u₀ • w :=
      ⟨y - classesForm Q' y w • u₀ - classesForm Q' y u₀ • w,
        ⟨by simp [hp.left, (hp.symm hBs).pairing], by simp [hp.right, hp.pairing]⟩, by abel⟩
    conv_lhs => rw [hy]
    conv_rhs => rw [hy]
    simp only [map_add, map_smul, hfix z hz.1 hz.2, hk z hz.1 hz.2, hku, hkw]
  -- the maps of the two diffeomorphisms
  obtain ⟨kσ, hkσ, hσe⟩ := exists_mem_diffeoIsometries σW hσW
  obtain ⟨kν, hkν, hνe⟩ := exists_mem_diffeoIsometries νW hνW
  have hfix' : ∀ z, classesForm Q' z u₀ = 0 → classesForm Q' z w = 0 →
      kσ z = z ∧ kν z = z := by
    intro z hzu hzw
    obtain ⟨x, rfl⟩ := (classesEquiv W).surjective z
    have hx := hperp x hzu hzw
    refine ⟨?_, ?_⟩
    · rw [hσe]
      exact congrArg _ (Φ.injective (by rw [hσz, hx, map_zero]; exact Prod.ext rfl hx.symm))
    · rw [hνe]
      exact congrArg _ (Φ.injective (by rw [hνz, hx, map_zero]; exact Prod.ext rfl hx.symm))
  have hνu : kν u₀ = -u₀ ∧ kν w = -w := by
    constructor <;>
    · simp only [u₀, w]
      rw [hνe, ← map_neg]
      exact congrArg _ (Φ.injective (by rw [hνz, map_neg]; simp [hνx]))
  have hσu' : kσ u₀ = s • w := by
    simp only [u₀, w]
    rw [hσe, hσu, ← map_zsmul]
    refine congrArg _ (Φ.injective ?_)
    rw [map_zsmul, Φ.apply_symm_apply, Φ.apply_symm_apply]
    exact Prod.ext (zsmul_zero s).symm (by show w₀ = s • s • w₀; rw [← mul_zsmul, hs2, one_zsmul])
  have hσw : kσ w = s • u₀ := by
    obtain ⟨ε, hε, ⟨h1, -⟩ | ⟨h1, h2⟩⟩ := hp.exists_image hBs (classesForm_bijective hQ')
      (diffeoIsometries_le hQ' hkσ) fun z hzu hzw => (hfix' z hzu hzw).1
    · exfalso
      have h3 := congrArg (fun v => classesForm Q' v u₀) (h1.symm.trans hσu')
      simp [hp.left, (hp.symm hBs).pairing] at h3
      rw [← h3] at hs2
      simp at hs2
    · have h3 := congrArg (fun v => classesForm Q' v u₀) (h1.symm.trans hσu')
      simp [(hp.symm hBs).pairing] at h3
      rw [h2, h3]
  obtain ⟨ε, hε, hor⟩ := hp.exists_image hBs (classesForm_bijective hQ') hg hfix
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases Int.eq_one_or_neg_one_of_mul_eq_one hε with rfl | rfl
    · rw [hext 1 (fun z _ _ => rfl) (by simpa using h1.symm) (by simpa using h2.symm)]
      exact one_mem _
    · rw [hext kν (fun z hzu hzw => (hfix' z hzu hzw).2) (by simp [hνu.1, h1])
        (by simp [hνu.2, h2])]
      exact hkν
  · rcases eq_or_ne ε s with rfl | hne
    · rw [hext kσ (fun z hzu hzw => (hfix' z hzu hzw).1) (hσu'.trans h1.symm) (hσw.trans h2.symm)]
      exact hkσ
    · have hεs : ε = -s := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hε with rfl | rfl <;>
          rcases Int.eq_one_or_neg_one_of_mul_eq_one hs2 with rfl | rfl <;> simp at hne ⊢
      rw [hext (kν * kσ) (fun z hzu hzw => show kν (kσ z) = z by
          rw [(hfix' z hzu hzw).1, (hfix' z hzu hzw).2])
        (show kν (kσ u₀) = g u₀ by rw [hσu', map_smul, hνu.2, h1, hεs, smul_neg, neg_smul])
        (show kν (kσ w) = g w by rw [hσw, map_smul, hνu.1, h2, hεs, smul_neg, neg_smul])]
      exact mul_mem hkν hkσ

/-- **Exchanged classes pass to sums with `S² × S²`.** -/
theorem exists_liftedClass [SimplyConnectedSpace Z.carrier]
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2)
    (hψ : S.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) ψ)
    {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))} {i₁ : R4 → Z.carrier}
    {i₂ : R4 → S.carrier} {j₁ : Z.carrier → W.carrier} {j₂ : S.carrier → W.carrier}
    (hd : IsSumData o S Z W i₁ i₂ j₁ j₂) (Φ : H₂ W.carrier ≃ₗ[ℤ] H₂ Z.carrier × H₂ S.carrier)
    (hΦ₁ : ∀ a, Φ (push₂ (isNeck_of_sumData hd).glueLeft a) = (push₂ (inclCompl (i₁ 0)) a, 0))
    {u : Classes Z} (hu : IsExchangedClass Z u) :
    IsExchangedClass W (classesEquiv W (Φ.symm ((classesEquiv Z).symm u, 0))) := by
  obtain ⟨M, T, F, h, e, hM, hev, a, rfl⟩ := hu
  have := simplyConnectedSpace_of_sphereProduct ψ
  -- the centre is moved off the sphere
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  obtain ⟨x₀⟩ : Nonempty S2 :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hs : F (x₀, v) ∉ sphereCore F := by
    rintro ⟨q, hq, he⟩
    rw [e.sphereTube.injective he] at hq
    simpa [v] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hq
  obtain ⟨τ, hτ, hτs, hτi⟩ := exists_movePoint (F (x₀, v)) (i₁ 0)
  let e' := e.map (Diffeomorph.refl (𝓡∂ 4) M.carrier ∞)
    (fun x => M.orientation.preservesAt_id x) τ hτ
  have hoff : i₁ 0 ∉ sphereCore (τ ∘ F) := by
    rintro ⟨q, hq, he⟩
    exact hs ⟨q, hq, τ.injective (he.trans hτs.symm)⟩
  obtain ⟨M', r, T', h', hs', hr, hcentre, e''⟩ := e'.exists_sum hd hoff
  have := simplyConnectedSpace_interiorSum hs'
  have hW : IsSphereProductSum Z W := ⟨S, ψ, hψ, hd.isInteriorSum⟩
  refine ⟨M', _, _, _, e'', inferInstance,
    fun h1 => (hev (hasEvenForm_of_sphereProductSum hW h1)).sphereProductSum ⟨S, ψ, hψ, hs'⟩, a,
    congrArg _ (Φ.injective ?_)⟩
  have hc : ∀ x, e'.sphereTube.coreMap x ∈ ({i₁ 0}ᶜ : Set Z.carrier) := fun x hx =>
    hoff (hx ▸ ⟨(x, 0), rfl, rfl⟩)
  let c : C(S2, ({i₁ 0}ᶜ : Set Z.carrier)) :=
    ⟨fun x => ⟨e'.sphereTube.coreMap x, hc x⟩, e'.sphereTube.coreMap.continuous.subtype_mk _⟩
  have h1 : e''.sphereTube.coreMap = (isNeck_of_sumData hd).glueLeft.comp c :=
    ContinuousMap.ext fun x => congrArg (fun v => j₁ (τ (F (x, v))))
      (HandleCalculus.Wall.squash_zero r)
  have h2 : push₂ e'.sphereTube.coreMap = push₂ e.sphereTube.coreMap :=
    push₂_congr (f := (⟨τ, τ.continuous⟩ : C(Z.carrier, Z.carrier)).comp e.sphereTube.coreMap)
      (by
        simpa using hτi.comp (ContinuousMap.Homotopic.refl e.sphereTube.coreMap))
  rw [(classesEquiv Z).symm_apply_apply, Φ.apply_symm_apply, h1, ← push₂_comp, hΦ₁, push₂_comp,
    show (inclCompl (i₁ 0)).comp c = e'.sphereTube.coreMap from rfl, h2]

end IntegralForm
