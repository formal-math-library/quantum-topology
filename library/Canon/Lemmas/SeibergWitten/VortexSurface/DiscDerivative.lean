/-
The derivative of a section along the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphSmooth
import Canon.Lemmas.EmbeddedContact.Nearby.NormalCoordinates
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution
import Canon.Lemmas.FloerApplications.Taubes.Surface.Area
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphSection
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.TangentComponents
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Derivatives along normal discs

Let a surface in the normal discs of a holomorphic curve consist of zeros of a normal section `σ`.
Then the derivative of `σ` along the discs is an isomorphism with the line bundle along the surface.
Its norm and that of its inverse do not depend on `σ`.

## Main results

* `SeibergWitten.VortexSurface.contMDiffOn_discDeriv`: the derivative is smooth.
* `SeibergWitten.VortexSurface.norm_discDeriv_le`: its bounds.
* `SeibergWitten.VortexSurface.continuousOn_of_mfderiv_field_eq`: the components of the derivatives
  of the surface are continuous.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MonopoleFloer Set
open FurtherProofs.InstantonKnot SeibergWitten.LargeField
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

/-- A linear map `A` onto a plane, with isometric sections, vanishes on the graph of `L` in the
coordinates `ν`. Then it is invertible on the second factor, with bounds. -/
private theorem norm_le_and_exists {V : Submodule ℝ ℍ[ℝ]} (hV : Module.finrank ℝ V = 2)
    {ν : ℂ × ℂ →ₗ[ℝ] ℍ[ℝ]} {A : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} {L : ℂ →ₗ[ℝ] ℂ} {K r : ℝ} (hr : 0 ≤ r)
    (hν : ∀ x, ‖ν x‖ ≤ K * ‖x‖ ∧ ‖x‖ ≤ K * ‖ν x‖) (hL : ∀ c, ‖L c‖ ≤ r * ‖c‖)
    (hA : ∀ h, A h ∈ V ∧ ‖A h‖ ≤ ‖h‖) (hN : ∀ w ∈ V, ∃ n, A n = w ∧ ‖n‖ = ‖w‖)
    (h0 : ∀ c, A (ν (c, L c)) = 0) :
    (∀ x, ‖A (ν (0, x))‖ ≤ K * ‖x‖ ∧ ‖x‖ ≤ K * (1 + r) * ‖A (ν (0, x))‖) ∧
      ∀ w ∈ V, ∃ x, A (ν (0, x)) = w := by
  have hνi : Function.Injective ν := (injective_iff_map_eq_zero ν).2 fun x hx => by
    have h1 := (hν x).2
    rw [hx, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  have hνs : Function.Surjective ν :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [Quaternion.finrank_eq_four, Complex.finrank_real_complex])).1 hνi
  have h1 (w : ℍ[ℝ]) (hw : w ∈ V) : ∃ x, A (ν (0, x)) = w ∧ ‖x‖ ≤ K * (1 + r) * ‖w‖ := by
    obtain ⟨n, rfl, hn⟩ := hN w hw
    obtain ⟨⟨c, x⟩, rfl⟩ := hνs n
    have h2 : ((0 : ℂ), x - L c) = (c, x) - (c, L c) := by simp
    refine ⟨x - L c, by rw [h2, map_sub, map_sub, h0, sub_zero], ?_⟩
    have h3 := (hν (c, x)).2
    calc ‖x - L c‖ ≤ ‖x‖ + ‖L c‖ := norm_sub_le _ _
      _ ≤ ‖(c, x)‖ + r * ‖(c, x)‖ := add_le_add (norm_snd_le (c, x))
        ((hL c).trans (mul_le_mul_of_nonneg_left (norm_fst_le (c, x)) hr))
      _ = (1 + r) * ‖(c, x)‖ := by ring
      _ ≤ (1 + r) * (K * ‖ν (c, x)‖) := by gcongr
      _ = _ := by rw [hn]; ring
  let D : ℂ →ₗ[ℝ] V := (A ∘ₗ ν ∘ₗ LinearMap.inr ℝ ℂ ℂ).codRestrict V fun x => (hA _).1
  have hD : Function.Surjective D := fun w => by
    obtain ⟨x, hx, -⟩ := h1 w w.2
    exact ⟨x, Subtype.ext hx⟩
  have hDi : Function.Injective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [hV, Complex.finrank_real_complex])).2 hD
  refine ⟨fun x => ⟨(hA _).2.trans ((hν _).1.trans_eq ?_), ?_⟩,
    fun w hw => (h1 w hw).imp fun _ h => h.1⟩
  · simp [Prod.norm_def]
  · obtain ⟨x', hx', h2⟩ := h1 _ (hA (ν (0, x))).1
    rwa [hDi (Subtype.ext hx' : D x' = D x)] at h2

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}

/-- The frame as an isomorphism of the quaternions with the tangent space. -/
theorem exists_linearEquiv_tangentVector
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (p : ℝ × Y) :
    ∃ T : ℍ[ℝ] ≃ₗ[ℝ] ℝ × Space, ∀ h, T h = tangentVector e p h := by
  let T : ℍ[ℝ] →ₗ[ℝ] ℝ × Space :=
    ∑ k, (innerSL ℝ (unit k) : ℍ[ℝ] →ₗ[ℝ] ℝ).smulRight (cylinderFrame e k p)
  have hT (h : ℍ[ℝ]) : T h = tangentVector e p h := by
    rw [tangentVector_eq_sum]
    simp only [T, LinearMap.sum_apply]
    rfl
  have hs : Function.Surjective T := fun w => by
    obtain ⟨h, hh⟩ := surjective_tangentVector (he := he) (p := p) w
    exact ⟨h, (hT h).trans hh⟩
  have hi : Function.Injective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [Quaternion.finrank_eq_four])).2 hs
  exact ⟨.ofBijective T ⟨hi, hs⟩, hT⟩

/-- The components of the derivative of a smooth surface along the vector field are continuous. -/
theorem continuousOn_of_mfderiv_field_eq {M : Type u} {C : Parametrisation M} [T1Space C.Domain]
    [IsManifold 𝓘(ℂ) ω C.Domain] {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ} {X : C.Domain → ℂ}
    (hX : IsSurfaceField C ς q X) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {W : C.Domain → ℝ × Y}
    (hW : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W C.interior) {h : C.Domain → ℍ[ℝ]}
    (hh : ∀ z ∈ C.interior, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z) =
      tangentVector e (W z) (h z)) : ContinuousOn h C.interior := by
  intro z hz
  obtain ⟨κ, b, U, hκ, ζ, hζ, rfl⟩ := exists_isCoordinate hX hz
  have hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (W ∘ κ) U :=
    hW.comp hκ.contMDiffOn fun _ h => hκ.mem_interior h
  have hs (c ζ : ℂ) : ∃ h, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (W ∘ κ) ζ c =
      tangentVector e ((W ∘ κ) ζ) h := by
    obtain ⟨h, hh⟩ := surjective_tangentVector (he := he) (p := (W ∘ κ) ζ)
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (W ∘ κ) ζ c)
    exact ⟨h, hh.symm⟩
  choose t ht using hs
  have ht1 (c : ℂ) : ContinuousOn (t c) U :=
    continuousOn_of_mfderiv_eq he hκ.isOpen hF fun ζ _ => ht c ζ
  set a : ℂ → ℂ := fun ζ => (conj (b ζ))⁻¹
  have ha : ContinuousOn a U := (Complex.continuous_conj.comp_continuousOn
    hκ.contDiffOn.continuousOn).inv₀ fun w hw => (map_ne_zero conj).2 (hκ.ne_zero hw)
  have h1 : ∀ w ∈ U, h (κ w) = (a w).re • t 1 w + (a w).im • t I w := fun w hw => by
    obtain ⟨T, hT⟩ := exists_linearEquiv_tangentVector he (W (κ w))
    refine T.injective ?_
    rw [map_add, map_smul, map_smul, hT, hT, hT, ← hh (κ w) (hκ.mem_interior hw)]
    obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℝ] ℝ × Space,
        D = mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W (κ w) := ⟨_, rfl⟩
    have h2 := ((hW.contMDiffAt (isOpen_punctured.mem_nhds (hκ.mem_interior hw))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp w ((hκ.contMDiffOn.contMDiffAt
        (hκ.isOpen.mem_nhds hw)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 (c : ℂ) : tangentVector e (W (κ w)) (t c w) = D (c * (conj (b w) * X (κ w))) := by
      rw [hD, ← hκ.mfderiv_apply hw]
      exact (ht c w).symm.trans (DFunLike.congr_fun h2.mfderiv c)
    rw [h3, h3, ← map_smul, ← map_smul, ← map_add, ← hD, real_smul, real_smul]
    congr 1
    have h4 : conj (b w) ≠ 0 := (map_ne_zero conj).2 (hκ.ne_zero hw)
    calc X (κ w) = a w * (conj (b w) * X (κ w)) := by rw [← mul_assoc, inv_mul_cancel₀ h4, one_mul]
      _ = _ := by
        conv_lhs => rw [← re_add_im (a w)]
        ring
  obtain ⟨Φ, h2, h3, h4⟩ := hκ.exists_inverse hζ
  have h5 : ContinuousAt (fun w => h (κ w)) ζ := by
    refine (ContinuousOn.continuousAt ?_ (hκ.isOpen.mem_nhds hζ))
    exact (((continuous_re.comp_continuousOn ha).smul (ht1 1)).add
      ((continuous_im.comp_continuousOn ha).smul (ht1 I))).congr h1
  rw [← h2] at h5
  exact ((h5.comp h3.continuousAt).congr (h4.mono fun w hw => by simp [hw])).continuousWithinAt

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative of `σ` is zero on tangent vectors of a surface of zeros. -/
theorem derivMap_eq_zero_of_mfderiv_eq {M : Type u} {C : Parametrisation M} {W : C.Domain → ℝ × Y}
    {z : C.Domain} (hW : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (h0 : ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) {c : ℂ} {h : ℍ[ℝ]}
    (hh : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z c = tangentVector e (W z) h) :
    derivMap e σ (W z) h = 0 := by
  have h5 := ((hσ.mdifferentiableAt (x := W z) (by simp)).hasMFDerivAt.comp z
    hW.hasMFDerivAt).mfderiv
  have h6 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) ((fun p : ℝ × Y => σ p.1 p.2) ∘ W) z = 0 :=
    (Filter.EventuallyEq.mfderiv_eq (f₁ := (fun p : ℝ × Y => σ p.1 p.2) ∘ W)
      (f := fun _ => (0 : ℍ[ℝ])) h0).trans mfderiv_const
  rw [derivMap_apply, pathDeriv_eq_mfderiv_apply (hσ.mdifferentiableAt (by simp))]
  refine (congrArg _ hh.symm).trans ((DFunLike.congr_fun (h5.symm.trans h6) c).trans ?_)
  rfl

/-- The derivative of a function in terms of its values on the vector field. -/
private theorem norm_mfderiv_field_le {M : Type u} {C : Parametrisation M} {X f : C.Domain → ℂ}
    {z : C.Domain} {r' : ℝ} {df : ℂ →L[ℝ] ℂ} (hdf : df = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (hfr : ‖fieldJet X f z‖ ≤ r') (c : ℂ) : ‖df (X z * c)‖ ≤ 2 * r' * ‖c‖ := by
  have h1 : df (X z * c) = c.re • df (X z) + c.im • df (I * X z) := by
    rw [← map_smul, ← map_smul, ← map_add, real_smul, real_smul, ← mul_assoc, ← add_mul,
      re_add_im, mul_comm]
  rw [fieldJet, ← hdf] at hfr
  have h3 : ‖df (X z)‖ ≤ r' := ((norm_fst_le _).trans (norm_snd_le _)).trans hfr
  have h4 : ‖df (I * X z)‖ ≤ r' := ((norm_snd_le _).trans (norm_snd_le _)).trans hfr
  calc ‖df (X z * c)‖ ≤ |c.re| * ‖df (X z)‖ + |c.im| * ‖df (I * X z)‖ := by
        rw [h1]
        exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs])
    _ ≤ ‖c‖ * r' + ‖c‖ * r' := by
        gcongr
        exacts [abs_re_le_norm c, abs_im_le_norm c]
    _ = _ := by ring

section Discs

variable {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {C : Parametrisation Y}
  [T1Space C.Domain] {b : C.Domain → ℝ × Space} {X : C.Domain → ℂ}
  {E : TangentBundle (𝓡 3) Y → Y} {r₁ : ℝ} {ι : Type*} {x₀ : ι → Y} {κ : ι → ℂ → C.Domain}
  {U : ι → Set ℂ} {f : C.Domain → ℂ}
  (hbox : ∀ j, IsNormalBox α J E C b X r₁ (x₀ j) (κ j) (U j))
  (hcover : C.interior ⊆ ⋃ j, κ j '' U j)
  (hC : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ C.map C.interior)
  (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.interior)

include hbox hcover hC

omit [T1Space C.Domain] in
/-- The derivative along a disc is the derivative along its tangent vectors. -/
theorem discDeriv_apply (hfr : ∀ z ∈ C.interior, ‖f z‖ < r₁)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    {W : C.Domain → ℝ × Y} (hW : W = (moved E C (frameSection α J C b f ())).map)
    {z : C.Domain} (hz : z ∈ C.interior) {x : ℂ} {h : ℍ[ℝ]}
    (hh : normalDeriv α J E C b X z (f z) (0, x) = tangentVector e (W z) h) :
    discDeriv α J E C b σ f z x = pathDeriv e σ (W z).1 (W z).2 h := by
  subst hW
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
  set c : ℂ → ℝ × Y := fun w => (constantMove α J E C b w).map (κ j ζ)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) c (f (κ j ζ)) :=
    (((hbox j).contMDiffAt_constantMove hC hζ (hfr _ hz)).comp
      (f := fun w : ℂ => (κ j ζ, w)) (f (κ j ζ))
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have h2 : normalDeriv α J E C b X (κ j ζ) (f (κ j ζ)) (0, x) =
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) c (f (κ j ζ)) x := by
    rw [normalDeriv, ContinuousLinearMap.coprod_apply, map_zero, zero_add]
    exact (mfderiv_map (v := planeMap ∅ c) h1 x).symm
  have h3 := pathDeriv_eq_mfderiv_apply (e := e) (f := σ) (t := (c (f (κ j ζ))).1)
    (y := (c (f (κ j ζ))).2) (hσ.mdifferentiableAt (by simp)) h
  refine Eq.trans ?_ h3.symm
  rw [discDeriv, ← mfderiv_eq_fderiv]
  have h4 := ((hσ.mdifferentiableAt (x := c (f (κ j ζ))) (by simp)).hasMFDerivAt.comp (f (κ j ζ))
    h1.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun h4 x).trans ?_
  exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2)
    (c (f (κ j ζ)))) (h2.symm.trans hh)

include hf

/-- The derivative along the discs depends smoothly on the disc. -/
theorem contMDiffOn_discDeriv [IsManifold 𝓘(ℂ) ω C.Domain] (hfr : ∀ z ∈ C.interior, ‖f z‖ < r₁)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℍ[ℝ]) ∞ (discDeriv α J E C b σ f) C.interior := fun z hz => by
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
  have h1 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun q : C.Domain × ℂ => σ ((constantMove α J E C b q.2).map q.1).1
        ((constantMove α J E C b q.2).map q.1).2) (κ j ζ, f (κ j ζ)) :=
    (hσ.contMDiffAt (x := (constantMove α J E C b (f (κ j ζ))).map (κ j ζ))).comp (κ j ζ, f (κ j ζ))
      ((hbox j).contMDiffAt_constantMove hC hζ (hfr _ hz))
  have : IsManifold 𝓘(ℝ, ℂ) ∞ C.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real C.Domain
  have : IsManifold 𝓘(ℝ, ℂ) 1 C.Domain := .of_le (n := ∞) (mod_cast le_top)
  have h2 := ContMDiffAt.mfderiv (n := ∞) (m := ∞) (x₀ := κ j ζ) (fun (z : C.Domain) (w : ℂ) =>
    σ ((constantMove α J E C b w).map z).1 ((constantMove α J E C b w).map z).2) f h1
    (hf.contMDiffAt (isOpen_punctured.mem_nhds hz)) le_rfl
  have h3 := inTangentCoordinates_model_space (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℍ[ℝ])) f
    (fun z => σ ((constantMove α J E C b (f z)).map z).1 ((constantMove α J E C b (f z)).map z).2)
    (discDeriv α J E C b σ f) (κ j ζ)
  simp only [mfderiv_eq_fderiv] at h2
  exact (h3 ▸ h2).contMDiffWithinAt

/-- **The derivative along the normal discs** at the points of a surface where `σ` is zero: it is an
isomorphism with the line bundle, with bounds. -/
theorem norm_discDeriv_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) {r' : ℝ} (hr' : r' < r₁)
    (hfr : ∀ z ∈ C.interior, ‖fieldJet X f z‖ ≤ r') {W : C.Domain → ℝ × Y}
    (hW : W = (moved E C (frameSection α J C b f ())).map) {z : C.Domain} (hz : z ∈ C.interior)
    {K : ℝ} (hK : ∀ (x : ℂ × ℂ) (h : ℍ[ℝ]), normalDeriv α J E C b X z (f z) x =
      tangentVector e (W z) h → ‖h‖ ≤ K * ‖x‖ ∧ ‖x‖ ≤ K * ‖h‖)
    (hp : W z ∈ Ω) (h0 : ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) :
    (∀ x, discDeriv α J E C b σ f z x ∈ lineSpace (v (W z).1 (W z).2) (direction he u (W z).2)) ∧
      (∀ x, ‖discDeriv α J E C b σ f z x‖ ≤ K * ‖x‖ ∧
        ‖x‖ ≤ K * (1 + 2 * r') * ‖discDeriv α J E C b σ f z x‖) ∧
      ∀ w ∈ lineSpace (v (W z).1 (W z).2) (direction he u (W z).2),
        ∃ x, discDeriv α J E C b σ f z x = w := by
  have hr0 : 0 ≤ r' := (norm_nonneg _).trans (hfr z hz)
  have hfr1 (z : C.Domain) (hz : z ∈ C.interior) : ‖f z‖ < r₁ :=
    (norm_fst_le (fieldJet X f z)).trans_lt ((hfr z hz).trans_lt hr')
  have h0z := h0.self_of_nhds
  obtain ⟨T, hT⟩ := exists_linearEquiv_tangentVector he (W z)
  set ν : ℂ × ℂ →ₗ[ℝ] ℍ[ℝ] := T.symm ∘ₗ (normalDeriv α J E C b X z (f z) : ℂ × ℂ →ₗ[ℝ] ℝ × Space)
  have hν (x : ℂ × ℂ) : normalDeriv α J E C b X z (f z) x = tangentVector e (W z) (ν x) := by
    rw [← hT]
    exact (T.apply_symm_apply _).symm
  obtain ⟨df, hdf⟩ : ∃ df : ℂ →L[ℝ] ℂ, df = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z := ⟨_, rfl⟩
  let L : ℂ →ₗ[ℝ] ℂ := (df : ℂ →ₗ[ℝ] ℂ) ∘ₗ LinearMap.mulLeft ℝ (X z)
  have hL (c : ℂ) : ‖L c‖ ≤ 2 * r' * ‖c‖ := norm_mfderiv_field_le hdf (hfr z hz) c
  have hD (x : ℂ) : discDeriv α J E C b σ f z x = derivMap e σ (W z) (ν (0, x)) := by
    rw [derivMap_apply]
    exact discDeriv_apply hbox hcover hC hfr1 hσ.contMDiff hW hz (hν (0, x))
  have hA0 (c : ℂ) : derivMap e σ (W z) (ν (c, L c)) = 0 := by
    have h1 := hν (c, L c)
    have h2 := curveDeriv_moved_mul hbox hcover hC hf hfr1 hz c
    rw [← hdf] at h2
    have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z := by
      have h3 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W C.interior :=
        hW ▸ contMDiffOn_moved hbox hcover hC hf hfr1
      exact (h3.contMDiffAt ((isOpen_punctured (v := C)).mem_nhds hz)).mdifferentiableAt (by simp)
    have h4 : tangentVector e (W z) (ν (c, L c)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z * c) := by
      subst hW
      exact h1.symm.trans (h2.symm.trans (mfderiv_map h3 _).symm)
    exact derivMap_eq_zero_of_mfderiv_eq h3 hσ.contMDiff h0 h4.symm
  obtain ⟨h1, h2⟩ := norm_le_and_exists (finrank_lineSpace (hv1 _ _) (hn1 _)) (ν := ν)
    (A := (derivMap e σ (W z) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) (L := L) (K := K) (r := 2 * r') (by positivity)
    (fun x => hK x _ (hν x)) hL (fun h => ⟨hσ.imQ_mul_derivMap hn hv h0z h,
      hσ.norm_derivMap_le hn hv h0z hp h⟩) (fun w hw => ⟨normalVector e σ (W z).1 (W z).2 w,
        hσ.derivMap_normalVector hn hv h0z hp hw, hσ.norm_normalVector h0z hp hw⟩) hA0
  simp only [hD]
  exact ⟨fun x => hσ.imQ_mul_derivMap hn hv h0z _, h1, h2⟩

/-- The lengths of the tangent vectors of the surface. -/
theorem norm_le_of_mfderiv_field_eq {r' : ℝ} (hr' : r' < r₁)
    (hfr : ∀ z ∈ C.interior, ‖fieldJet X f z‖ ≤ r') {W : C.Domain → ℝ × Y}
    (hW : W = (moved E C (frameSection α J C b f ())).map) {z : C.Domain} (hz : z ∈ C.interior)
    {K : ℝ} (hK : ∀ (x : ℂ × ℂ) (h : ℍ[ℝ]), normalDeriv α J E C b X z (f z) x =
      tangentVector e (W z) h → ‖h‖ ≤ K * ‖x‖ ∧ ‖x‖ ≤ K * ‖h‖) {c : ℂ} {h : ℍ[ℝ]}
    (hh : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z * c) = tangentVector e (W z) h) :
    ‖h‖ ≤ |K| * (1 + 2 * r') * ‖c‖ ∧ ‖c‖ ≤ K * ‖h‖ := by
  have hr0 : 0 ≤ r' := (norm_nonneg _).trans (hfr z hz)
  have hfr1 (z : C.Domain) (hz : z ∈ C.interior) : ‖f z‖ < r₁ :=
    (norm_fst_le (fieldJet X f z)).trans_lt ((hfr z hz).trans_lt hr')
  obtain ⟨df, hdf⟩ : ∃ df : ℂ →L[ℝ] ℂ, df = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z := ⟨_, rfl⟩
  have h1 := curveDeriv_moved_mul hbox hcover hC hf hfr1 hz c
  rw [← hdf] at h1
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z := by
    have h3 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W C.interior :=
      hW ▸ contMDiffOn_moved hbox hcover hC hf hfr1
    exact (h3.contMDiffAt ((isOpen_punctured (v := C)).mem_nhds hz)).mdifferentiableAt (by simp)
  have h4 : normalDeriv α J E C b X z (f z) (c, df (X z * c)) = tangentVector e (W z) h := by
    subst hW
    exact h1.symm.trans ((mfderiv_map h3 _).symm.trans hh)
  obtain ⟨h5, h6⟩ := hK _ _ h4
  have h7 := norm_mfderiv_field_le hdf (hfr z hz) c
  have h8 : ‖(c, df (X z * c))‖ ≤ (1 + 2 * r') * ‖c‖ := by
    rw [Prod.norm_mk, add_mul, one_mul]
    exact max_le (le_add_of_nonneg_right (by positivity)) (h7.trans (le_add_of_nonneg_left
      (norm_nonneg c)))
  refine ⟨h5.trans ?_, (norm_fst_le (c, df (X z * c))).trans h6⟩
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self K) h8 (norm_nonneg _) (abs_nonneg K)

end Discs

end SeibergWitten.VortexSurface
