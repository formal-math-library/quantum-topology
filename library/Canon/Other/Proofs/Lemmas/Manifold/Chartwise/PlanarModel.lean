import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Reflection
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.SphereModel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PolarModel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HomTwoCard
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisPunctures

/-!
# A surface cut along a cut system as the plane without punctures

The complement of the cores of `g` disjoint bands on a closed surface of genus `g`, if connected,
is the plane without the punctures `0, …, 2 g - 2` of the axis, with the sides of the bands as
polar coordinates about the punctures and infinity, in any given arrangement.

## Main definitions

* `Canon.AxisPunctures.endPoint`: polar coordinates about a puncture or infinity;
* `Canon.PlanarModel e n`: such a chart of the complement.

## Main results

* `Canon.exists_planarModel`: the chart exists.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

namespace AxisPunctures

/-- The point with polar coordinates `r` and `t` turns about a puncture, or about infinity. -/
def endPoint {n : ℕ} (l : Option (Fin n)) (r t : ℝ) : ℂ :=
  match l with
  | some j => (j : ℕ) + r * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
  | none => (r⁻¹ : ℝ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

/-- Near a puncture and near infinity lie no punctures. -/
theorem endPoint_mem_complement {n : ℕ} (l : Option (Fin n)) {r : ℝ} (hr : 0 < r)
    (hrn : r * (n + 4) ≤ 1) (t : ℝ) : endPoint l r t ∈ complement n := by
  have hr1 : r < 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  intro k hk
  have hn : ‖Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  cases l with
  | some j =>
    have h : ((((k : ℕ) : ℤ) - (j : ℕ) : ℤ) : ℂ) =
        r * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
      have : ((j : ℕ) : ℂ) + r * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) = (k : ℕ) := hk
      push_cast at this ⊢
      linear_combination -this
    have h2 := congrArg (‖·‖) h
    rw [Complex.norm_intCast, norm_mul, hn, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le] at h2
    have h0 : ((k : ℕ) : ℤ) - (j : ℕ) = 0 := by
      have h3 : |(((k : ℕ) : ℤ) - (j : ℕ) : ℤ)| < 1 := by
        exact_mod_cast h2.trans_lt hr1
      exact Int.abs_lt_one_iff.1 h3
    rw [h0] at h2
    simp at h2
    linarith
  | none =>
    have h2 := congrArg (‖·‖) hk
    have h3 : ‖endPoint (n := n) none r t‖ = r⁻¹ := by
      rw [endPoint, norm_mul, hn, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    rw [h3, Complex.norm_natCast] at h2
    have hk' : ((k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.2
    have : r * ((k : ℕ) : ℝ) = 1 := by rw [← h2, mul_inv_cancel₀ hr.ne']
    nlinarith

end AxisPunctures

open AxisPunctures

/-- A chart of the complement of the cores of bands by the plane without punctures, in which the
sides of the bands are polar coordinates about the punctures and infinity. -/
structure PlanarModel {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g : ℕ} (e : Fin g → ℝ × ℝ → S) (n : ℕ) where
  /-- The end at which each side is. -/
  endEquiv : Fin g × Bool ≃ Option (Fin n)
  /-- The chart. -/
  toFun : ℂ → S
  /-- Its inverse. -/
  invFun : S → ℂ
  /-- The sense in which each side runs round its end. -/
  sign : Fin g × Bool → ℤˣ
  /-- The width of the sides seen in the chart. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius * (n + 4) ≤ 1
  contMDiffOn_toFun : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ toFun (complement n)
  contMDiffOn_invFun : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ invFun (coreCompl e)
  mapsTo_toFun : MapsTo toFun (complement n) (coreCompl e)
  mapsTo_invFun : MapsTo invFun (coreCompl e) (complement n)
  leftInvOn : LeftInvOn invFun toFun (complement n)
  rightInvOn : RightInvOn invFun toFun (coreCompl e)
  toFun_endPoint : ∀ k r t, 0 < r → r < radius →
    toFun (endPoint (endEquiv k) r ((sign k : ℤ) * t)) = e k.1 (t, coreSide k.2 * r)

/-- The complement of `g` disjoint bands' cores, if connected, on a closed surface of genus `g` is
the plane without punctures, with the sides at any given ends. -/
theorem exists_planarModel {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {g n : ℕ}
    {e : Fin g → ℝ × ℝ → S.carrier} (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) (hc : IsConnected (coreCompl e))
    (hS : homTwoCard S.carrier = 2 ^ (2 * g)) (E : Fin g × Bool ≃ Option (Fin n)) :
    ∃ M : PlanarModel e n, M.endEquiv = E := by
  classical
  obtain ⟨C⟩ := nonempty_bandCapping e he hd
  have := C.connectedSpace hc
  set Y := C.surface
  have hχ : HasEulerChar Y.carrier 2 := by
    simpa using C.hasEulerChar _ (ClosedOrientedManifold.hasEulerChar_of_homTwoCard hS)
  have hY : IsSurfaceOfType 0 0 Y.carrier := by
    obtain ⟨m, D, -⟩ := StandardSurface.exists_diffeomorph_standardSurface Y
    obtain rfl : m = 0 := by
      have := hχ.unique ((StandardSurface.hasEulerChar_surface m).of_homeomorph
        D.toHomeomorph.symm)
      omega
    exact (StandardSurface.isSurfaceOfType 0).of_homeomorph D.toHomeomorph.symm
  obtain ⟨ψ₀, d, hψ₀, hψ₀i, hd₀, hψ₀r, hψd⟩ := hY.exists_planeChart_inversion
  set L := Complex.orthonormalBasisOneI.repr with hL
  -- the germs at the ends of the plane and of the capped surface
  let c : Option (Fin n) → EuclideanSpace ℝ (Fin 2) → Y.carrier := fun l =>
    match l with
    | some j => fun v => ψ₀ (L ((j : ℕ) : ℂ) + v)
    | none => d
  have hcl : ∀ l, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c l) 0 := fun l => by
    cases l with
    | none => exact hd₀ 0
    | some j =>
      let A : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
        { toEquiv := Equiv.addLeft (L ((j : ℕ) : ℂ))
          contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
          contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
      exact (A.isLocalDiffeomorph 0).comp (g := ψ₀) (hg := hψ₀ _)
  have hne : ∀ a, ψ₀ a ≠ d 0 := fun a => hψ₀r.le (mem_range_self a)
  have hcinj : Injective fun l => c l 0 := fun l l' h => by
    cases l <;> cases l' <;> simp [c] at h ⊢
    · exact hne _ h.symm
    · exact hne _ h
    · exact Fin.ext (Nat.cast_injective (R := ℂ) (L.injective (hψ₀i h)))
  let c' : Option (Fin n) → EuclideanSpace ℝ (Fin 2) → Y.carrier := fun l => C.disc (E.symm l)
  have hT : ∀ (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      {f : EuclideanSpace ℝ (Fin 2) → Y.carrier}, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f 0 →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (f ∘ T) 0 := fun T f hf =>
    (T.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0).comp (g := f)
      (hg := (map_zero T).symm ▸ hf)
  let p := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  let Q : Bool → EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := fun a =>
    bif a then polarReflection else LinearIsometryEquiv.refl ℝ _
  let sg : Bool → ℤˣ := fun a => bif a then -1 else 1
  have hQ : ∀ a t r, Q a (turnPolar (t, r)) = turnPolar (((sg a : ℤ) : ℝ) * t, r) := fun a t r => by
    cases a <;> simp [Q, sg, polarReflection_turnPolar]
  have hor : ∀ (f : EuclideanSpace ℝ (Fin 2) → Y.carrier), IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f 0 →
      ∃ a, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) Y.orientation
        (f ∘ Q a) 0 := fun f hf =>
    (preservesOrientationAt_or_comp Y.orientation hf p polarReflection det_polarReflection).elim
      (fun h => ⟨false, by simpa [Q] using h⟩) fun h => ⟨true, by simpa [Q] using h⟩
  choose a ha using fun l => hor _ (hcl l)
  choose a' ha' using fun l => hor _ (C.isLocalDiffeomorph_disc (E.symm l) 0)
  obtain ⟨γ, hγ, hgerm⟩ := exists_isCompactlyIsotopicToId_germs le_rfl
    (fun l => hT (Q (a l)) (hcl l))
    (fun l => hT (Q (a' l)) (C.isLocalDiffeomorph_disc (E.symm l) 0))
    ha ha' (fun l l' h => hcinj (by simpa using h))
    (fun l l' h => E.symm.injective (by_contra fun hne' => disjoint_left.1 (C.disjoint_disc hne')
      ⟨0, rfl⟩ ⟨0, by simpa using h.symm⟩))
  obtain ⟨G, hG⟩ := hγ.isIsotopicToIdIn_univ.exists_diffeomorph
  have hcentre : ∀ l, γ (c l 0) = C.disc (E.symm l) 0 := fun l => by
    simpa using (hgerm l).self_of_nhds
  -- the chart of the capped surface
  let φ : ℂ → Y.carrier := fun z => G (ψ₀ (L z))
  have hφ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ := fun z =>
    ((L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z).comp (g := ψ₀)
      (hg := hψ₀ _)).comp (g := G) (hg := G.isLocalDiffeomorph _)
  have hφi : Injective φ := G.injective.comp (hψ₀i.comp L.injective)
  have hφγ : ∀ z, φ z = γ (ψ₀ (L z)) := fun z => congrFun hG _
  have hmem : ∀ z, (φ z ∈ (range fun k => C.disc k 0)ᶜ) ↔ z ∈ complement n := fun z => by
    refine ⟨fun h j hj => h ⟨E.symm (some j), ?_⟩, fun h => ?_⟩
    · change C.disc (E.symm (some j)) 0 = φ z
      rw [← hcentre, hφγ, hj]
      simp [c]
    · rintro ⟨k, hk⟩
      have hk' : φ z = γ (c (E k) 0) := by rw [hcentre, E.symm_apply_apply]; exact hk.symm
      rw [hφγ] at hk'
      have h1 := hγ.isIsotopicToIdIn_univ.bijective.1 hk'
      cases hE : E k with
      | none => rw [hE] at h1; exact hne _ h1
      | some j => rw [hE] at h1; simp [c] at h1; exact h j (L.injective (hψ₀i h1))
  have hφs : ∀ y ∈ (range fun k => C.disc k 0)ᶜ, ∃ z, φ z = y := fun y hy => by
    obtain ⟨w, rfl⟩ := hγ.isIsotopicToIdIn_univ.bijective.2 y
    have hw : w ≠ d 0 := fun h => hy ⟨E.symm none, ((hcentre none).symm.trans (by rw [h]))⟩
    obtain ⟨v, rfl⟩ := hψ₀r.ge hw
    exact ⟨L.symm v, by rw [hφγ, L.apply_symm_apply]⟩
  -- the width
  have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ∀ l, γ (c l (Q (a l) v)) = c' l (Q (a' l) v) := eventually_all.2 hgerm
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨{
    endEquiv := E
    toFun := fun z => C.invFun (φ z)
    invFun := fun y => Function.invFun φ (C.toFun y)
    sign := fun k => sg (xor (a (E k)) (a' (E k)))
    radius := min ρ ((n + 4 : ℝ)⁻¹)
    radius_pos := lt_min hρ (by positivity)
    radius_le := by
      have h : (0 : ℝ) < n + 4 := by positivity
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h.le).trans_eq (inv_mul_cancel₀ h.ne')
    contMDiffOn_toFun := C.contMDiffOn_invFun.comp hφ.contMDiff.contMDiffOn
      fun z hz => (hmem z).2 hz
    contMDiffOn_invFun := ?_
    mapsTo_toFun := fun z hz => C.mapsTo_invFun ((hmem z).2 hz)
    mapsTo_invFun := fun y hy => ?_
    leftInvOn := fun z hz => by
      simp only
      rw [C.rightInvOn ((hmem z).2 hz)]
      exact Function.leftInverse_invFun hφi z
    rightInvOn := fun y hy => by
      simp only
      rw [Function.invFun_eq (hφs _ (C.mapsTo_toFun hy)), C.leftInvOn hy]
    toFun_endPoint := fun k r t hr hrρ => ?_ }, rfl⟩
  · intro y hy
    obtain ⟨z, hz⟩ := hφs _ (C.mapsTo_toFun hy)
    have hinv : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (Function.invFun φ) (C.toFun y) := by
      have hl := hφ z
      have hmemz := hl.localInverse_mem_source
      rw [hz] at hmemz
      refine (hl.localInverse.contMDiffOn_toFun.contMDiffAt
        (hl.localInverse.open_source.mem_nhds hmemz)).congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse.open_source.mem_nhds hmemz] with w hw
      refine hφi ?_
      rw [Function.invFun_eq ⟨_, hl.localInverse_right_inv hw⟩]
      exact (hl.localInverse_right_inv hw).symm
    exact hinv.comp_contMDiffWithinAt y (C.contMDiffOn_toFun y hy)
  · obtain ⟨z, hz⟩ := hφs _ (C.mapsTo_toFun hy)
    change Function.invFun φ (C.toFun y) ∈ complement n
    rw [← hz, Function.leftInverse_invFun hφi z]
    exact (hmem z).1 (hz ▸ C.mapsTo_toFun hy)
  · obtain ⟨i, b⟩ := k
    set l := E (i, b) with hl
    set σ := xor (a l) (a' l) with hσ
    have hr' : r < ρ := hrρ.trans_le (min_le_left _ _)
    set v := turnPolar (((sg (a' l) : ℤ) : ℝ) * t, r)
    have hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      rwa [mem_ball_zero_iff, norm_turnPolar, abs_of_pos hr]
    have h1 := hball v hv l
    rw [hQ, hQ] at h1
    have e1 : ((sg (a l) : ℤ) : ℝ) * (((sg (a' l) : ℤ) : ℝ) * t) = ((sg σ : ℤ) : ℝ) * t := by
      rw [hσ]; cases a l <;> cases a' l <;> simp [sg]
    have e2 : ((sg (a' l) : ℤ) : ℝ) * (((sg (a' l) : ℤ) : ℝ) * t) = t := by
      cases a' l <;> simp [sg]
    rw [e1, e2] at h1
    have h2 : ψ₀ (L (endPoint l r (((sg σ : ℤ) : ℝ) * t))) =
        c l (turnPolar (((sg σ : ℤ) : ℝ) * t, r)) := by
      cases hE : l with
      | some j => exact congrArg ψ₀ (map_add L _ _)
      | none =>
        change ψ₀ _ = d _
        rw [← hψd _ fun h => by simpa [norm_turnPolar, hr.ne'] using congrArg norm h,
          norm_turnPolar, abs_of_pos hr]
        refine congrArg ψ₀ ?_
        simp only [endPoint, turnPolar, ← map_smul, Complex.real_smul]
        congr 1
        push_cast
        field_simp
    change C.invFun (φ (endPoint l r _)) = _
    rw [hφγ, h2, h1]
    have hq : (0 : ℝ) < coreSide b * (coreSide b * r) := by
      rwa [← mul_assoc, coreSide_mul_self, one_mul]
    have h3 : C.toFun (e i (t, coreSide b * r)) = c' l (turnPolar (t, r)) := by
      rw [C.toFun_band i b (t, coreSide b * r) hq, ← mul_assoc, coreSide_mul_self, one_mul]
      simp [c', l]
    rw [← h3]
    exact C.leftInvOn (apply_mem_coreCompl he hd i (mul_ne_zero (coreSide_ne_zero b) hr.ne'))

end Canon

end
