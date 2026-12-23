/-
Transvections along exchanged spheres as isometries of diffeomorphisms.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.CharacteristicSphere
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Spherical
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.Classes

/-!
# Transvections along exchanged spheres

In a simply connected closed four-manifold with spherical classes, let `u` be the class of a
sphere exchanged with a circle in another one, whose form is even if that of the manifold is.
All transvections of a hyperbolic pair `(u, w)` along `u` come from positive diffeomorphisms: in
odd form some class of odd square is orthogonal to `u`, and in even form the circle never comes
back twisted.

## Main definitions

* `IntegralForm.IsExchangedClass`: the classes of exchanged spheres.

## Main results

* `HandleCalculus.Wall.IsExchange.exists_eichler_of_even`: the transvections in even form.
* `IntegralForm.hasTransvections_of_isExchangedClass`: all of them are diffeomorphisms.
* `IntegralForm.IsExchangedClass.map`: diffeomorphisms keep the exchanged classes.
-/

open Set Function Metric Manifold
open HandleCalculus HandleCalculus.Wall
open Manifold.CircleSurgery (circleVector)
open scoped Manifold ContDiff unitInterval

noncomputable section

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

namespace HandleCalculus.Wall

variable {M N : ClosedFour} {T : CircleModel → M.carrier} {F : SphereModel → N.carrier}
  {h : M.carrier → N.carrier}

/-- **Transvections of even square over a source of even form.** -/
theorem IsExchange.exists_eichler_of_even [SimplyConnectedSpace M.carrier]
    [SimplyConnectedSpace N.carrier] (e : IsExchange M N T F h) (hev : HasEvenForm M)
    {D : C(R2, M.carrier)} (hD : ∀ v, D v ∉ circleCore T)
    (hDb : ∀ θ, D (circleVector θ) = T (twistPole, θ)) {γ : H₂ S2}
    (hγ : ∀ x, ∃ n : ℤ, x = n • γ) (hsph : ∀ y, ∃ g : C(S2, M.carrier), push₂ g γ = y)
    {Q : LinearMap.BilinForm ℤ (H₂ N.carrier)} (hQ : IsHomologyIntersectionForm N.orientation Q)
    {f z : H₂ N.carrier} (hf : f ∈ LinearMap.range (push₂ e.sphereTube.coreMap)) (hz : Q f z = 1)
    (hoff : ∀ x, x ∈ classesOff (sphereCore F) ↔ Q f x = 0)
    {x : H₂ N.carrier} (hxf : Q f x = 0) {k : ℤ} (hx : Q x x = 2 * k) :
    ∃ φ : N.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ N.carrier, N.orientation.Preserves N.orientation φ ∧
      ((∀ y, push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)) y =
          y + (Q y f • x - Q y x • f) - (k * Q y f) • f) ∨
        ∀ y, push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)) y =
          y + (-1 : ℤ) • (Q y f • x - Q y x • f) - (k * Q y f) • f) := by
  have hH := e.subsingleton_homologyOne_compl
  obtain ⟨A, hA, hA'⟩ := e.circleTube.exists_collarDiscs hD hDb
  obtain ⟨r₀, -, hr₀, v₀, hv₀, hker⟩ := e.exists_homology
  let A₀ : C(R2, M.carrier) := A.comp ⟨fun v => (0, v), by fun_prop⟩
  have hA₀ : ∀ θ, A₀ (circleVector θ) = T (0, θ) := fun θ => by
    show A (0, circleVector θ) = _
    simp [hA]
  obtain ⟨x', hx'⟩ := (hoff x).2 hxf
  obtain ⟨g, hg⟩ := hsph (push₂ r₀ x')
  obtain ⟨G, r, hr, hG, hGi, ⟨hGD, hGc⟩, hGT⟩ := e.circleTube.exists_return hA₀ g
  rcases hGT with hfix | htw
  swap
  · exfalso
    have he : G ∘ thinCircle r T = linearTube (thinCircle r T) axialTwist := by
      rw [← thinCircle_twist]
      exact funext fun p => htw (squash r p.1, p.2) (norm_squash_lt hr p.1)
    exact not_twist_of_hasEvenForm hev (e.thin hr) (he ▸ (e.thin hr).map_source G hG)
  obtain ⟨k', ε, hε, hk', φ, hφ, hform⟩ := e.exists_eichler_of_fixed hH hQ hγ hf hz hA hA' hr₀ hv₀
    hker G hG hGi hr hfix hGD (x' := x') (by rw [hGc, hg])
  rw [hx'] at hk' hform
  obtain rfl : k' = k := by linarith
  rcases hε with rfl | rfl
  · exact ⟨φ, hφ, Or.inl fun y => by rw [hform y, one_smul]⟩
  · exact ⟨φ, hφ, Or.inr hform⟩

end HandleCalculus.Wall

namespace IntegralForm

/-- The class of a sphere exchanged with a circle in a simply connected manifold, whose form is
even if the one at hand has even form. -/
def IsExchangedClass (N : ClosedFour) (u : Classes N) : Prop :=
  ∃ (Z : ClosedFour) (T : CircleModel → Z.carrier) (F : SphereModel → N.carrier)
    (h : Z.carrier → N.carrier) (e : IsExchange Z N T F h),
    SimplyConnectedSpace Z.carrier ∧ (HasEvenForm N → HasEvenForm Z) ∧
      ∃ a : H₂ S2, classesEquiv N (push₂ e.sphereTube.coreMap a) = u

variable {N N' : ClosedFour}

/-- A positive diffeomorphism carries exchanged classes to exchanged classes. -/
theorem IsExchangedClass.map [SimplyConnectedSpace N'.carrier] {u : Classes N} (hu : IsExchangedClass N u)
    (φ : N.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ N'.carrier)
    (hφ : N.orientation.Preserves N'.orientation φ) :
    IsExchangedClass N' (classesEquiv N' (push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N'.carrier))
      ((classesEquiv N).symm u))) := by
  obtain ⟨Z, T, F, h, e, hZ, hev, a, rfl⟩ := hu
  refine ⟨Z, _, _, _, e.map (Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞)
    (fun x => Z.orientation.preservesAt_id x) φ hφ, hZ,
    fun h' => hev (h'.equiv (BordismB.Equiv.symm (equiv_of_diffeomorph φ hφ))), a, ?_⟩
  rw [(classesEquiv N).symm_apply_apply, push₂_comp]
  rfl

/-- A tube and a thinner one have the same core map. -/
theorem coreMap_thinSphere {F : SphereModel → N.carrier} {r : ℝ} (hF : IsSphereTube N F)
    (hF' : IsSphereTube N (thinSphere r F)) : hF'.coreMap = hF.coreMap :=
  ContinuousMap.ext fun s => congrArg (fun v => F (s, v)) (HandleCalculus.Wall.squash_zero r)

/-- **All transvections along an exchanged class of a hyperbolic pair come from
diffeomorphisms.** -/
theorem hasTransvections_of_isExchangedClass [SimplyConnectedSpace N.carrier]
    (hsphN : HasSphericalClasses N) {Q : LinearMap.BilinForm ℤ (H₂ N.carrier)}
    (hQ : IsHomologyIntersectionForm N.orientation Q) {u w : Classes N}
    (hp : IsPair (classesForm Q) u w) (hu : IsExchangedClass N u) :
    HasTransvections (classesForm Q) (diffeoIsometries N) ⊤ u := by
  obtain ⟨Z, T, F, h, e, hZ, hev, a, hau⟩ := hu
  obtain ⟨γ, hγ⟩ := exists_sphereGenerator
  obtain ⟨r, T', h', D, hr, e', hD, hDb⟩ := e.exists_disc
  obtain ⟨f, rfl⟩ := (classesEquiv N).surjective u
  obtain ⟨z, rfl⟩ := (classesEquiv N).surjective w
  have hz : Q f z = 1 := by simpa using hp.pairing
  have hf : f ∈ LinearMap.range (push₂ e'.sphereTube.coreMap) :=
    ⟨a, by rw [coreMap_thinSphere e.sphereTube]; exact (classesEquiv N).injective hau⟩
  have hH := e'.subsingleton_homologyOne_compl
  obtain ⟨d, hd, -, hdoff, hsurj⟩ := e'.sphereTube.exists_dualClass hQ
  obtain ⟨n, hn⟩ := e'.sphereTube.exists_eq_smul hγ hf hz hd
  obtain ⟨za, hza⟩ := hsurj hH 1
  rw [hn, map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hza
  have hoff : ∀ x, x ∈ classesOff (sphereCore (thinSphere r F)) ↔ Q f x = 0 := fun x => by
    rw [hdoff, hn, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hza with h1 | h1 <;> simp [h1]
  have hsphZ := e'.spherical_source (hsphN γ hγ)
  intro x _ hxu k hk g hg
  obtain ⟨x, rfl⟩ := (classesEquiv N).surjective x
  simp only [classesForm_apply] at hxu hk
  have hxf : Q f x = 0 := by rw [form_symm hQ]; exact hxu
  -- a map acting as a transvection, read on classes
  have mk : ∀ {x' : H₂ N.carrier}, (∃ φ : N.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ N.carrier,
      N.orientation.Preserves N.orientation φ ∧
      ∀ y, push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)) y =
        y + (Q y f • x' - Q y x' • f) - (k * Q y f) • f) →
      ∀ g' : Classes N ≃ₗ[ℤ] Classes N, (∀ y, g' y =
        eichlerMap (classesForm Q) (classesEquiv N f) (classesEquiv N x') k y) →
      g' ∈ diffeoIsometries N := by
    rintro x' ⟨φ, hφ, hφy⟩ g' hg'
    refine ⟨φ, hφ, fun y => ?_⟩
    rw [hg', eichlerMap_apply, classesForm_apply, classesForm_apply, hφy]
    simp only [map_add, map_sub]
    simp only [map_zsmul]
    abel
  suffices ∃ φ : N.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ N.carrier, N.orientation.Preserves N.orientation φ ∧
      ((∀ y, push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)) y =
          y + (Q y f • x - Q y x • f) - (k * Q y f) • f) ∨
        ∀ y, push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)) y =
          y + (-1 : ℤ) • (Q y f • x - Q y x • f) - (k * Q y f) • f) by
    obtain ⟨φ, hφ, h1 | h1⟩ := this
    · exact mk ⟨φ, hφ, h1⟩ g hg
    -- the transvection of the opposite vector is the inverse
    let g' := eichler (classesForm Q) (classesForm_isSymm hQ) hp.left
      (show classesForm Q (classesEquiv N (-x)) (classesEquiv N f) = 0 by simp [hxu])
      (show classesForm Q (classesEquiv N (-x)) (classesEquiv N (-x)) = 2 * k by simp [hk])
    have hg'G : g' ∈ diffeoIsometries N := mk (x' := -x) ⟨φ, hφ, fun y => by
      rw [h1 y, map_neg, zsmul_neg, neg_zsmul, neg_zsmul, one_zsmul]
      abel⟩ g' fun y => by rw [eichler_apply, eichlerMap_apply]
    suffices g = g'⁻¹ from this ▸ (diffeoIsometries N).inv_mem hg'G
    refine LinearEquiv.ext fun y => ?_
    rw [hg]
    show _ = g'.symm y
    rw [LinearEquiv.eq_symm_apply]
    show eichlerMap _ _ (classesEquiv N (-x)) k _ = y
    rw [map_neg]
    exact eichlerMap_neg hp.left (by simpa using hxu) (by simpa using hxf) (by simpa using hk) y
  by_cases hN : HasEvenForm N
  · exact e'.exists_eichler_of_even (hev hN) hD hDb hγ hsphZ hQ hf hz hoff hxf hk
  · -- a class of odd square orthogonal to the sphere
    obtain ⟨q, hqf, hq⟩ : ∃ q, Q f q = 0 ∧ Odd (Q q q) := by
      simp only [HasEvenForm, not_forall] at hN
      obtain ⟨Q', hQ', y, hy⟩ := hN
      obtain rfl : Q' = Q := (existsUnique_form N.orientation).unique hQ' hQ
      refine ⟨y - Q' f y • z, by simp [hz], ?_⟩
      have hzz : Q' z z = 0 := by simpa using hp.right
      rw [Int.not_even_iff_odd] at hy
      have : Q' (y - Q' f y • z) (y - Q' f y • z) = Q' y y - 2 * (Q' f y * Q' y z) := by
        simp [hzz, form_symm hQ z y]
        ring
      rw [this]
      exact hy.sub_even (even_two_mul _)
    obtain ⟨φ, hφ, h1⟩ := e'.exists_eichler hH hD hDb hγ hsphZ hQ hf hz hoff hqf hq hxf hk
    exact ⟨φ, hφ, Or.inl h1⟩

end IntegralForm
