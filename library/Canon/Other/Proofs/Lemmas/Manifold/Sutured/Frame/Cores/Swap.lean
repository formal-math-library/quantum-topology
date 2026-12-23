import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscSuperset
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Pieces
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Body
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.SwapCutoff
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.SwapEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# The swap off a body at a gap value

Let a sheet have a lift `θ` about a body `0 ≤ k` of a piece, cross the edge of the body without a
curve that bounds a disc there, and let no level of the lift beyond a gap value `t`, seen from it,
beat its part of the edge. Let some point of the edge have a lift in the gap of `t`. In a band
outside the edge of any small width the lift is swapped for `t` along given lines. The new sheet
misses the body and crosses the lines in the band; each component leads out of the band, as one
inside would be a copy of the whole edge, beyond `t`; it has at least the Euler characteristic of
the old one, and a sphere component would give the old one a trivial curve.

## Main results

* `Canon.Sutured.Piece.IsBody.exists_swap`
-/

noncomputable section

open Set Metric Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Equal differentials of the second function give the same transversality. -/
private theorem surjective_pair_congr {k f g : N → ℝ} {x : N}
    (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (he : ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v))
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, f y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, g y)) x) := fun p => by
  obtain ⟨v, hv, hv'⟩ := exists_mfderiv_pair hk hf hs (show ℝ × ℝ from p).1 (show ℝ × ℝ from p).2
  exact ⟨v, (mfderiv_pair_apply hk hg v).trans (Prod.ext hv ((he v).trans hv'))⟩

/-- A sphere in a sheet that meets the level `-δ` gives a disc of the piece whose rim is a curve
of the sheet there pushed to the level zero. -/
private theorem exists_pushed_disc [IsManifold (𝓡 3) ∞ N] [T2Space N] {P : Piece N} {φ : N → ℂ}
    (hφ : P.IsSheet φ) {k θ : N → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) {δ₀ η M δ : ℝ}
    {Φ : ℝ → N → N} {X : (x : N) → TangentSpace (𝓡 3) x} (h : IsEdgeLines k θ δ₀ η M Φ X)
    (hδ : 0 ≤ δ) (hδ₀ : δ ≤ δ₀) (hband : {x | -δ ≤ k x} ⊆ {x | 0 < P.height x})
    (htr : ∀ x, k x = -δ → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, (φ y).im)) x))
    (hturn : ∀ x, k x = -δ → φ x = 1 → ∃ n : ℤ, θ x = 2 * π * n)
    {K U : Set N} (hU : IsOpen U) (hKU : K = P.sheet φ ∩ U) (hK : IsClosed K)
    (e : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {y : N} (hy : y ∈ K) (hky : k y = -δ) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) P.side ∧
      InjOn f (sphere 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, k (f z) = 0 ∧ ∃ n : ℤ, θ (f z) = 2 * π * n := by
  classical
  set C := K ∩ {x | k x = -δ}
  have hKS : K ⊆ P.sheet φ := hKU ▸ inter_subset_left
  have hC : IsCompact C := (hφ.isCompact_sheet.of_isClosed_subset hK hKS).inter_right
    (isClosed_eq hk.continuous continuous_const)
  set O := U ∩ ({x | 0 < (φ x).re} ∩ {x | 0 < P.height x})
  have hCO : C = O ∩ (fun x => (k x + δ, (φ x).im)) ⁻¹' {0} := by
    ext x
    refine ⟨fun ⟨hxK, (hkx : k x = -δ)⟩ => ⟨⟨(hKU ▸ hxK :).2, by simp [(hKS hxK).2],
      hband (show -δ ≤ k x from hkx.ge)⟩, by simp [hkx, (hKS hxK).2]⟩,
      fun ⟨⟨hxU, hxr, hxh⟩, hx⟩ => ?_⟩
    have h1 : k x + δ = 0 := congrArg Prod.fst hx
    have h2 : (φ x).im = 0 := congrArg Prod.snd hx
    exact ⟨hKU.symm ▸
        ⟨⟨le_of_lt hxh, hφ.eq_one_of_im_eq_zero (le_of_lt hxh) h2 (le_of_lt hxr)⟩, hxU⟩,
      show k x = -δ by linarith⟩
  have harc : HasArcs C := hasArcs_level_pair
    ((hk.add contMDiff_const).prodMk_space hφ.contMDiff_im)
    (hU.inter ((isOpen_lt continuous_const
      (Complex.continuous_re.comp hφ.contMDiff.continuous)).inter
      P.isCompactSide.isOpen_pos)) hCO fun x hx p => by
        obtain ⟨v, hv, hv'⟩ := exists_mfderiv_pair ((hk x).mdifferentiableAt (by simp))
          ((hφ.contMDiff_im x).mdifferentiableAt (by simp)) (htr x hx.2 (hKS hx.1).2)
          (show ℝ × ℝ from p).1 (show ℝ × ℝ from p).2
        refine ⟨v, (mfderiv_pair_apply (((hk x).add contMDiffAt_const).mdifferentiableAt (by simp))
          ((hφ.contMDiff_im x).mdifferentiableAt (by simp)) v).trans (Prod.ext ?_ hv')⟩
        exact ((mfderiv_comp_pair_apply (F := fun p : ℝ × ℝ => p.1 + δ)
          (hasFDerivAt_fst.add_const δ) ((hk x).mdifferentiableAt (by simp))
          ((hk x).mdifferentiableAt (by simp)) v).trans rfl).trans hv
  obtain ⟨γ, hγ, -, hγC⟩ := harc.exists_circle_mem hC (p := y) ⟨hy, hky⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  have : SimplyConnectedSpace K := e.toHomotopyEquiv.simplyConnectedSpace
  let g : ℂ → K := fun z =>
    if hz : z ∈ Submonoid.unitSphere ℂ then ⟨γ ⟨z, hz⟩, (hγC ⟨_, rfl⟩).1⟩ else ⟨y, hy⟩
  have hg : ∀ z (hz : z ∈ sphere (0 : ℂ) 1), (g z : N) = γ ⟨z, hz⟩ := fun z hz => by
    simp only [g, dif_pos (show z ∈ Submonoid.unitSphere ℂ from hz)]
  obtain ⟨F, hF, hFg⟩ := exists_continuousOn_closedBall_eqOn_sphere (γ := g) <|
    IsInducing.subtypeVal.continuousOn_iff.2 <| by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (γ.continuous.comp
        (continuous_subtype_val.subtype_mk fun z : sphere (0 : ℂ) 1 => z.2)).congr
        fun z => (hg z z.2).symm
  set τ : ℂ → ℝ := fun z => max 0 (2 * ‖z‖ - 1) * δ
  set w : ℂ → ℂ := fun z => (max (1 / 2) ‖z‖)⁻¹ • z
  have hwm : ∀ z, w z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _
  have hws : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → w z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      max_eq_right hz, inv_mul_cancel₀ (by linarith)]
  have hwc : Continuous w :=
    ((continuous_const.max continuous_norm).inv₀ fun z => by positivity).smul continuous_id
  have hFC : ∀ z ∈ sphere (0 : ℂ) 1, (F z : N) ∈ C := fun z hz => by
    rw [hFg hz, hg z hz]
    exact hγC ⟨_, rfl⟩
  set f : ℂ → N := fun z => Φ (τ z) (F (w z))
  have hτ : ∀ z ∈ closedBall (0 : ℂ) 1, τ z ∈ Icc 0 δ := fun z hz => by
    refine ⟨mul_nonneg (le_max_left _ _) hδ, mul_le_of_le_one_left hδ (max_le zero_le_one ?_)⟩
    linarith [mem_closedBall_zero_iff.1 hz]
  have hlevel : ∀ x ∈ C, ∀ s ∈ Icc 0 δ, k (Φ s x) = -δ + s := fun x hx s hs => by
    have hkx : k x = -δ := hx.2
    rw [h.height x s (by rw [hkx, abs_neg, abs_of_nonneg hδ]; exact hδ₀)
      (by rw [hkx, abs_le]; constructor <;> linarith [hs.1, hs.2]), hkx]
  have hrim : ∀ z (hz : z ∈ sphere (0 : ℂ) 1), f z = Φ δ (γ ⟨z, hz⟩) := fun z hz => by
    have hn := mem_sphere_zero_iff_norm.1 hz
    simp only [f, τ, w, hn]
    norm_num
    rw [hFg hz, hg z hz]
  refine ⟨f, h.continuous.comp_continuousOn (((continuous_const.max ((continuous_const.mul
    continuous_norm).sub continuous_const)).mul continuous_const).continuousOn.prodMk
    (continuous_subtype_val.comp_continuousOn (hF.comp hwc.continuousOn fun z _ => hwm z))),
    fun z hz => ?_, fun z hz z' hz' he => ?_, fun z hz => ?_⟩
  · rcases le_or_gt (2 * ‖z‖) 1 with hle | hlt
    · simp only [f, τ, max_eq_left (sub_nonpos.2 hle), zero_mul, h.map_zero]
      exact (hKS (F (w z)).2).1
    · refine le_of_lt (show 0 < P.height (f z) from hband ?_)
      show -δ ≤ k (f z)
      rw [show k (f z) = -δ + τ z from hlevel _ (hFC _ (hws z (by linarith))) _ (hτ z hz)]
      linarith [(hτ z hz).1]
  · rw [hrim z hz, hrim z' hz'] at he
    have hinj := congrArg (Φ (-δ)) he
    rw [← h.map_add, ← h.map_add, neg_add_cancel, h.map_zero, h.map_zero] at hinj
    exact congrArg Subtype.val (hγ hinj)
  · have hx : (γ ⟨z, hz⟩ : N) ∈ C := hγC ⟨_, rfl⟩
    have hkx : k (γ ⟨z, hz⟩) = -δ := hx.2
    obtain ⟨n, hn⟩ := hturn _ hkx (hKS hx.1).2
    rw [hrim z hz]
    refine ⟨(hlevel _ hx δ ⟨hδ, le_rfl⟩).trans (neg_add_cancel δ), n, ?_⟩
    exact h.turn _ δ n (by rw [hkx, abs_neg, abs_of_nonneg hδ]; exact hδ₀)
      (by rw [hkx, neg_add_cancel, abs_zero]; exact hδ.trans hδ₀) hn

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A component in a level that is a graph over a part of a connected set, off the rim of that
part, lies over the whole set. -/
private theorem exists_mem_of_graph [T2Space N] {E T K U A : Set N} (hE : IsConnected E)
    {D : Set N} (hD : IsOpen D) (hA : E ∩ D ⊆ A) (hAE : A ⊆ E) (e : T ≃ₜ A) (hU : IsOpen U)
    (hKU : K = T ∩ U) (hK : IsCompact K) (hne : K.Nonempty)
    (hKD : ∀ x : T, (x : N) ∈ K → (e x : N) ∈ D) {q : N} (hq : q ∈ E) :
    ∃ x : T, (x : N) ∈ K ∧ (e x : N) = q := by
  have hKT : K ⊆ T := hKU ▸ inter_subset_left
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let f : K → E := fun x => ⟨e ⟨x, hKT x.2⟩, hAE (e ⟨x, hKT x.2⟩).2⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp (e.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have hopen : IsOpen (range f) := by
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (e.isOpenMap _
      (hU.preimage (continuous_subtype_val : Continuous (Subtype.val : T → N))))
    have : range f = Subtype.val ⁻¹' (O ∩ D) := by
      ext ⟨q, hq⟩
      refine ⟨?_, fun ⟨hqO, hqD⟩ => ?_⟩
      · rintro ⟨x, hx⟩
        obtain rfl : (e ⟨x, hKT x.2⟩ : N) = q := congrArg Subtype.val hx
        exact ⟨(hOe.symm.subset (mem_image_of_mem e
          (show (⟨x, hKT x.2⟩ : T) ∈ Subtype.val ⁻¹' U from (hKU.subset x.2).2)) :), hKD _ x.2⟩
      · obtain ⟨x, hxU, hx⟩ :=
          hOe.subset (show (⟨q, hA ⟨hq, hqD⟩⟩ : A) ∈ Subtype.val ⁻¹' O from hqO)
        exact ⟨⟨x, hKU.symm ▸ ⟨x.2, hxU⟩⟩, Subtype.ext (congrArg Subtype.val hx :)⟩
    rw [this]
    exact (hO.inter hD).preimage continuous_subtype_val
  have : PreconnectedSpace E := isPreconnected_iff_preconnectedSpace.1 hE.isPreconnected
  obtain ⟨x, hx⟩ := hne
  have hrange : range f = univ :=
    IsClopen.eq_univ ⟨(isCompact_range hf).isClosed, hopen⟩ ⟨_, ⟨x, hx⟩, rfl⟩
  obtain ⟨z, hz⟩ : (⟨q, hq⟩ : E) ∈ range f := hrange.ge (mem_univ _)
  exact ⟨⟨z, hKT z.2⟩, z.2, congrArg Subtype.val hz⟩

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {k θ : SphereThree → ℝ}

/-- **The swap off a body.** At a gap value `t` with no upper level below it and no lower one
above it, and with a point of the edge in its gap, the lift is pulled to `t` along given lines in
a band `-δ < k` of any small width: the new sheet misses the body, crosses the lines in the band,
leads out of it, has no sphere and no less Euler characteristic. -/
theorem Piece.IsBody.exists_swap (hk : P.IsBody k) (hφ : P.IsSheet φ)
    (hfree : ∀ x ∈ P.sheet φ, IsEmpty (connectedComponentIn (P.sheet φ) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) {a δ₀ η M : ℝ}
    {Φ : ℝ → SphereThree → SphereThree} {X : (x : SphereThree) → TangentSpace (𝓡 3) x}
    (hl : IsEdgeLines k θ δ₀ η M Φ X) (hδ₀ : δ₀ ∈ Ioo 0 a) (hη : 0 < η)
    (haP : {x | -a ≤ k x} ⊆ {x | 0 < P.height x})
    (hlift : ∀ x, -a ≤ k x → φ x = Complex.exp (θ x * Complex.I))
    (hess : ∀ f : ℂ → SphereThree, ContinuousOn f (closedBall 0 1) →
      MapsTo f (closedBall 0 1) {x | k x = 0} → InjOn f (sphere 0 1) →
      ¬ MapsTo f (sphere 0 1) (P.sheet φ))
    {t : ℝ} {y : SphereThree} (hy : k y = 0)
    (hside : ∀ n : ℤ, t < 2 * π * n ↔ θ y < 2 * π * n) (ht : ∀ n : ℤ, t ≠ 2 * π * n)
    (hup : ∀ n : ℤ, 2 * π * n < t → ¬ IsUpperLevel k θ 1 (2 * π * n))
    (hlow : ∀ n : ℤ, t < 2 * π * n → ¬ IsUpperLevel k θ (-1) (2 * π * n)) :
    ∃ δ ∈ Ioc 0 δ₀, ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s, ρ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, s ≤ -δ → ρ s = 0) ∧ (∀ s, 0 ≤ s → ρ s = 1) ∧
      ∃ φ', P.IsSheet φ' ∧
        (∀ x, -a ≤ k x → φ' x = Complex.exp (swapAngle ρ k θ t x * Complex.I)) ∧
        (∀ x, k x ≤ -δ → φ' x = φ x) ∧
        (∀ x, k x ∈ Ioc (-δ) 0 → φ' x = 1 →
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (swapAngle ρ k θ t) x (X x)) ≠ 0) ∧
        (∀ x ∈ P.sheet φ', (connectedComponentIn (P.sheet φ') x ∩ {z | k z ≤ -δ}).Nonempty) ∧
        (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
        eulerCharacteristic (P.sheet φ) ≤ eulerCharacteristic (P.sheet φ') := by
  classical
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hks : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := hk.isCompactSide.contMDiff
  have hkd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x := fun x => (hks x).mdifferentiableAt hd0
  have hθd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) θ x := fun x => (hθ x).mdifferentiableAt hd0
  have hC : IsCompact {x | -a ≤ k x} := P.isCompact_side.of_isClosed_subset
    (isClosed_le continuous_const hks.continuous)
    fun x hx => le_of_lt (show 0 < P.height x from haP hx)
  obtain ⟨d, hd, hgap⟩ : ∃ d > (0 : ℝ), ∀ n : ℤ, d ≤ |2 * π * n - t| := by
    set q := t / (2 * π)
    have hq : t = 2 * π * q := by simp only [q]; field_simp
    have h0 : (⌊q⌋ : ℝ) < q := (Int.floor_le q).lt_of_ne fun h => ht ⌊q⌋ (by rw [h]; exact hq)
    refine ⟨2 * π * min (q - ⌊q⌋) (⌊q⌋ + 1 - q),
      mul_pos two_pi_pos (lt_min (sub_pos.2 h0) (sub_pos.2 (Int.lt_floor_add_one q))), fun n => ?_⟩
    rw [hq, ← mul_sub, abs_mul, abs_of_pos two_pi_pos]
    refine mul_le_mul_of_nonneg_left ?_ two_pi_pos.le
    rcases le_or_gt n ⌊q⌋ with hn | hn
    · have : (n : ℝ) ≤ ⌊q⌋ := by exact_mod_cast hn
      rw [abs_of_nonpos (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have : (⌊q⌋ : ℝ) + 1 ≤ n := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith [Int.lt_floor_add_one q])]
      exact (min_le_right _ _).trans (by linarith)
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (f := fun x => θ x - t)
    (hθ.continuous.sub continuous_const).continuousOn
  obtain ⟨δ, hδ, ρ, hρ, -, hρ01, hρ0, hρ1, hρpos, -, hkey⟩ :=
    exists_swap_cutoff hδ₀.1 hη hd M B
  have hδa : δ < a := hδ.2.trans_lt hδ₀.2
  have habs : ∀ x, |k x| ≤ δ₀ → -a ≤ k x := fun x hx => by linarith [(abs_le.1 hx).1, hδ₀.2]
  have hBt : ∀ x, |k x| ≤ δ₀ → |θ x - t| ≤ B := fun x hx => hB x (habs x hx)
  set θ' := swapAngle ρ k θ t
  have hθ's : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ' := contMDiff_swapAngle hρ hks hθ t
  have hθ'd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) θ' x := fun x => (hθ's x).mdifferentiableAt hd0
  have hbelow : ∀ x, k x ≤ -δ → θ' x = θ x := fun x hx => by
    simp only [θ', swapAngle, hρ0 _ hx, sub_zero, one_mul, add_sub_cancel]
  set φ' : SphereThree → ℂ := fun x =>
    if -a ≤ k x then Complex.exp (θ' x * Complex.I) else φ x
  have hnew : ∀ x, -a ≤ k x → φ' x = Complex.exp (θ' x * Complex.I) := fun x hx => if_pos hx
  have hold : ∀ x, k x ≤ -δ → φ' x = φ x := fun x hx => by
    by_cases hxa : -a ≤ k x
    · rw [hnew x hxa, hbelow x hx, hlift x hxa]
    · exact if_neg hxa
  have hevold : ∀ x, k x < -δ → φ' =ᶠ[𝓝 x] φ := fun x hx =>
    (hks.continuous.continuousAt.eventually (eventually_lt_nhds hx)).mono fun y hy => hold y hy.le
  have hevnew : ∀ x, -a < k x → ∀ᶠ y in 𝓝 x, φ' y = Complex.exp (θ' y * Complex.I) := fun x hx =>
    (hks.continuous.continuousAt.eventually (eventually_gt_nhds hx)).mono fun y hy => hnew y hy.le
  have hevφ : ∀ x, -a < k x → ∀ᶠ y in 𝓝 x, φ y = Complex.exp (θ y * Complex.I) := fun x hx =>
    (hks.continuous.continuousAt.eventually (eventually_gt_nhds hx)).mono fun y hy => hlift y hy.le
  have hedge : ∀ x, P.height x = 0 → k x < -δ := fun x hx => lt_of_not_ge fun hle =>
    (show 0 < P.height x from haP (show -a ≤ k x by linarith)).ne' hx
  -- at the end of the band
  have hρend : deriv ρ (-δ) = 0 := by
    refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
    rw [hρ0 _ le_rfl]
    exact (hρ01 s).1
  have hend : ∀ x, k x = -δ → ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x v) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x v) := fun x hx v => by
    rw [mfderiv_swapAngle_apply hρ (hkd x) (hθd x), hx, hρend, hρ0 _ le_rfl]
    ring
  have hendtr : ∀ x, k x = -δ → ∀ n : ℤ, θ x = 2 * π * n →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, θ y)) x) := fun x hx n hn =>
    hl.transverse x (by rw [hx, abs_neg, abs_of_pos hδ.1]; exact hδ.2) (by
      rw [hn, show 2 * π * n / 2 = n * π by ring, sin_int_mul_pi, abs_zero]
      exact hη.le)
  -- the signs of the whole turns seen from the gap value
  have hsg : ∀ n : ℤ, ∃ sg : ℝ, |sg| = 1 ∧ d ≤ sg * (2 * π * n - t) ∧
      ¬ IsUpperLevel k θ (-sg) (2 * π * n) := fun n => by
    rcases lt_or_gt_of_ne (ht n) with hlt | hlt
    · exact ⟨1, abs_one, by rw [one_mul, ← abs_of_pos (sub_pos.2 hlt)]; exact hgap n, hlow n hlt⟩
    · refine ⟨-1, by simp, ?_, by rw [neg_neg]; exact hup n hlt⟩
      rw [neg_one_mul, ← abs_of_neg (sub_neg.2 hlt)]
      exact hgap n
  have hout : ∀ x, 0 ≤ k x → ∀ n : ℤ, θ' x ≠ 2 * π * n := fun x hx n => by
    simp only [θ', swapAngle, hρ1 _ hx, sub_self, zero_mul, add_zero]
    exact ht n
  have him' : ∀ x, -a < k x → φ' x = 1 → ∀ v,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ' y).im) x v) =
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x v) := fun x hx h1 =>
    mfderiv_im_of_lift (hθ'd x) (hevnew x hx) h1
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ' := fun x => by
    rcases lt_or_ge (k x) (-δ) with hlt | hge
    · exact (hφ.contMDiff x).congr_of_eventuallyEq (hevold x hlt)
    · exact (((Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff.comp
          hθ's) x).congr_of_eventuallyEq (hevnew x (by linarith))
  have hpaireq : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℂ → SphereThree → F)
      (x : SphereThree), k x < -δ →
      mfderiv (𝓡 3) 𝓘(ℝ, F) (fun y => g (φ' y) y) x =
        mfderiv (𝓡 3) 𝓘(ℝ, F) (fun y => g (φ y) y) x :=
    fun g x hx => Filter.EventuallyEq.mfderiv_eq
      ((hevold x hx).mono fun y hy => congrArg (fun c => g c y) hy)
  have hs' : P.IsSheet φ' := by
    refine ⟨hsmooth, fun x hx => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx hs h1 => ?_,
      fun x hx => ?_⟩
    · by_cases hxa : -a ≤ k x
      · rw [hnew x hxa, Complex.norm_exp_ofReal_mul_I]
      · rw [show φ' x = φ x from if_neg hxa]
        exact hφ.norm_eq_one x hx
    · rcases lt_or_ge (k x) (-δ) with hlt | hge
      · rw [hpaireq (fun c _ => c.im) x hlt]
        exact hφ.regular x hx ((hevold x hlt).eq_of_nhds.symm.trans h1)
      have hxa : -a < k x := by linarith
      obtain ⟨n, hn⟩ := (exp_mul_I_eq_one_iff_turn _).1 ((hnew x hxa.le).symm.trans h1)
      intro h0
      have hz : ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x v) = 0 := fun v =>
        (him' x hxa h1 v).symm.trans (DFunLike.congr_fun h0 v)
      rcases hge.eq_or_lt with he | hgt
      · obtain ⟨v, -, hv⟩ := exists_mfderiv_pair (hkd x) (hθd x)
          (hendtr x he.symm n ((hbelow x he.ge).symm.trans hn)) 0 1
        exact one_ne_zero (α := ℝ) (hv.symm.trans ((hend x he.symm v).symm.trans (hz v)))
      · obtain ⟨sg, hsg1, hsgd, -⟩ := hsg n
        have hxδ : |k x| ≤ δ₀ := abs_le.2
          ⟨by linarith [hδ.2], le_of_lt (lt_of_lt_of_le
            (lt_of_not_ge fun h => hout x h n hn) hδ₀.1.le)⟩
        have := (hl.slope_neg hρ hks hθ hρ01 hkey rfl hsg1 hd hsgd hxδ (hBt x hxδ)
          (hρpos _ hgt) hn).1
        rw [hz, mul_zero] at this
        exact lt_irrefl _ this
    · rw [hpaireq (fun c y => (P.height y, c.im)) x (hedge x hx)]
      exact hφ.transverse x hx ((hold x (hedge x hx).le).symm.trans h1)
    · rw [hpaireq (fun c y => (P.height y, P.sign y, c.im)) x (hedge x hx)]
      exact hφ.transverse_sutures x hx hs ((hold x (hedge x hx).le).symm.trans h1)
    · rw [hold x (hedge x (P.filled_subset hx).1).le]
      exact hφ.ne_one_of_filled x hx
  have hbandP : {x | -δ ≤ k x} ⊆ {x | 0 < P.height x} := fun x (hx : -δ ≤ k x) =>
    haP (show -a ≤ k x by linarith)
  have htr' : ∀ x, k x = -δ → φ' x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, (φ' y).im)) x) := fun x hx h1 => by
    have hxa : -a < k x := by linarith
    obtain ⟨n, hn⟩ := (exp_mul_I_eq_one_iff_turn _).1 ((hnew x hxa.le).symm.trans h1)
    exact surjective_pair_congr (hkd x) (hθd x) ((hs'.contMDiff_im x).mdifferentiableAt hd0)
      (fun v => (him' x hxa h1 v).trans (hend x hx v))
      (hendtr x hx n ((hbelow x hx.le).symm.trans hn))
  have hL : IsLevelPart (P.sheet φ') {x | 0 < (φ' x).re} P.height fun y => (φ' y).im :=
    ⟨P.isCompactSide, hs'.contMDiff_im,
      isOpen_lt continuous_const (Complex.continuous_re.comp hsmooth.continuous), hs'.sheet_eq,
      hs'.isCompact_sheet, fun x hx => hs'.regular x hx.1 hx.2,
      fun x hx h0 => surjective_mfderiv_swap_pair ((hs'.contMDiff_im x).mdifferentiableAt hd0)
        ((P.isCompactSide.contMDiff x).mdifferentiableAt hd0) (hs'.transverse x h0 hx.2)⟩
  -- a component in the band would lie over the whole edge
  have hreach : ∀ x ∈ P.sheet φ',
      (connectedComponentIn (P.sheet φ') x ∩ {z | k z ≤ -δ}).Nonempty := by
    intro x hx
    obtain ⟨hclosed, U, hU, hKU⟩ := hL.exists_isOpen_component hx
    set K := connectedComponentIn (P.sheet φ') x
    have hKS : K ⊆ P.sheet φ' := connectedComponentIn_subset _ _
    have hxK : x ∈ K := mem_connectedComponentIn hx
    by_contra hne
    have hKgt : ∀ z ∈ K, -δ < k z := fun z hz => lt_of_not_ge fun hle => hne ⟨z, hz, hle⟩
    obtain ⟨n, hn⟩ := exists_eq_turn isPreconnected_connectedComponentIn
      hθ's.continuous.continuousOn (fun z hz => (exp_mul_I_eq_one_iff_turn _).1
        ((hnew z (by linarith [hKgt z hz])).symm.trans (hKS hz).2))
    obtain ⟨sg, hsg1, hsgd, -⟩ := hsg n
    obtain ⟨g, hg⟩ := hl.exists_homeomorph_foot hρ hks hθ hρ01 hδ.2 hδ.1.le hρ0 hρ1 hρpos hkey
      hBt (hC.of_isClosed_subset (isClosed_le continuous_const hks.continuous)
        fun z (hz : -δ ≤ k z) => show -a ≤ k z by linarith) rfl hsg1 hd hsgd
    obtain ⟨z, hz, hzy⟩ := exists_mem_of_graph hk.isConnected_edge
      (D := {z | 0 < sg * (θ z - 2 * π * n)})
      (isOpen_lt continuous_const (continuous_const.mul (hθ.continuous.sub continuous_const)))
      (A := {z | k z = 0} ∩ {z | -sg * θ z ≤ -sg * (2 * π * n)})
      (fun z ⟨hz, (hz' : 0 < sg * (θ z - 2 * π * n))⟩ =>
        ⟨hz, show -sg * θ z ≤ -sg * (2 * π * n) by nlinarith⟩)
      inter_subset_left g hU (K := K) (by
        refine Subset.antisymm (fun z hz => ⟨⟨(hKgt z hz).le, hn z hz⟩, (hKU.subset hz).2⟩) ?_
        rintro z ⟨⟨hzk, hzn⟩, hzU⟩
        exact hKU.symm.subset ⟨⟨le_of_lt (show 0 < P.height z from hbandP hzk),
          (hnew z (by linarith)).trans ((exp_mul_I_eq_one_iff_turn _).2 ⟨n, hzn⟩)⟩, hzU⟩)
      (hs'.isCompact_sheet.of_isClosed_subset hclosed hKS) ⟨x, hxK⟩
      (fun z hz => (hg z).2 (hKgt z hz)) (q := y) hy
    have hpos := (hg z).2 (hKgt z hz)
    rw [hzy] at hpos
    rcases lt_or_gt_of_ne (ht n) with hlt | hlt
    · nlinarith [(hside n).1 hlt]
    · nlinarith [le_of_not_gt fun h => lt_asymm hlt ((hside n).2 h)]
  have hcross : ∀ x, k x ∈ Ioc (-δ) 0 → φ' x = 1 →
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x (X x)) ≠ 0 := by
    intro x hx h1 h0
    obtain ⟨n, hn⟩ := (exp_mul_I_eq_one_iff_turn _).1
      ((hnew x (by linarith [hx.1])).symm.trans h1)
    obtain ⟨sg, hsg1, hsgd, -⟩ := hsg n
    have hxδ : |k x| ≤ δ₀ := abs_le.2
      ⟨by linarith [hx.1, hδ.2], by linarith [hx.2, hδ₀.1]⟩
    have := (hl.slope_neg hρ hks hθ hρ01 hkey rfl hsg1 hd hsgd hxδ (hBt x hxδ)
      (hρpos _ hx.1) hn).1
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  refine ⟨δ, hδ, ρ, hρ, hρ01, hρ0, hρ1, φ', hs', hnew, hold, hcross, hreach, ?_, ?_⟩
  · -- no spheres
    intro x hx
    obtain ⟨hclosed, U, hU, hKU⟩ := hL.exists_isOpen_component hx
    set K := connectedComponentIn (P.sheet φ') x
    have hKS : K ⊆ P.sheet φ' := connectedComponentIn_subset _ _
    have hKp : IsPreconnected K := isPreconnected_connectedComponentIn
    have hxK : x ∈ K := mem_connectedComponentIn hx
    refine ⟨fun e => ?_⟩
    by_cases hmeet : ∃ y ∈ K, k y = -δ
    · obtain ⟨y, hy, hky⟩ := hmeet
      obtain ⟨f, hf, hfs, hfi, hfz⟩ := exists_pushed_disc hs' hks hl hδ.1.le hδ.2 hbandP htr'
        (fun z hz h1 => by
          obtain ⟨n, hn⟩ := (exp_mul_I_eq_one_iff_turn _).1
            ((hnew z (by linarith)).symm.trans h1)
          exact ⟨n, (hbelow z hz.le).symm.trans hn⟩)
        hU hKU hclosed e hy hky
      obtain ⟨f', hf', hfE, hff⟩ := hk.exists_disc f hf hfs fun z hz => (hfz z hz).1
      refine hess f' hf' hfE (fun z hz z' hz' he => hfi hz hz' ?_) fun z hz => ?_
      · rwa [← hff hz, ← hff hz']
      · obtain ⟨hk0, n, hn⟩ := hfz z hz
        rw [hff hz]
        exact ⟨hfs (sphere_subset_closedBall hz), (hlift _ (by linarith [hδ₀.1, hδ₀.2])).trans
          ((exp_mul_I_eq_one_iff_turn _).2 ⟨n, hn⟩)⟩
    push Not at hmeet
    -- a component below the band is one of the old sheet
    obtain ⟨w, hw, hwk⟩ := hreach x hx
    have hKlt : ∀ z ∈ K, k z < -δ := fun z hz => lt_of_not_ge fun hle => by
      obtain ⟨v, hv, he⟩ := hKp.intermediate_value hw hz hks.continuous.continuousOn
        (show -δ ∈ Icc (k w) (k z) from ⟨hwk, hle⟩)
      exact hmeet v hv he
    have hsub : K ⊆ P.sheet φ := fun z hz =>
      ⟨(hKS hz).1, (hold z (hKlt z hz).le).symm.trans (hKS hz).2⟩
    have heq := connectedComponentIn_of_clopen hsub hclosed (fun z hz => by
      filter_upwards [hks.continuous.continuousAt.eventually (eventually_lt_nhds (hKlt z hz)),
        hU.mem_nhds (hKU.subset hz).2] with y hy hyU hyS
      exact hKU.symm.subset ⟨⟨hyS.1, (hold y hy.le).trans hyS.2⟩, hyU⟩) hxK
    rw [hKp.connectedComponentIn hxK] at heq
    exact (hfree x (hsub hxK)).false ((Homeomorph.setCongr heq.symm).trans e)
  -- the Euler characteristic
  have hN : IsOrientableManifold 3 SphereThree := isOrientableManifold_sphere
  obtain ⟨m, hm⟩ := exists_nat_ge ((B + |t|) / (2 * π))
  have hmem : ∀ (x : SphereThree) (n : ℤ) (r : ℝ), |r - t| ≤ B → r = 2 * π * n →
      n ∈ Finset.Icc (-m : ℤ) m := fun x n r hr he => by
    have h1 : |2 * π * n| ≤ B + |t| := by
      rw [← he]
      linarith [abs_sub_abs_le_abs_sub r t]
    rw [abs_mul, abs_of_pos two_pi_pos] at h1
    have h2 : |(n : ℝ)| ≤ m := ((le_div_iff₀' two_pi_pos).2 h1).trans hm
    rw [Finset.mem_Icc]
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  have hreg : ∀ x, k x = -δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0 := fun x hx h0 => by
    have := hl.speed x (by rw [hx, abs_neg, abs_of_pos hδ.1]; exact hδ.2)
    rw [h0] at this
    exact zero_ne_one (α := ℝ) this
  rw [hφ.eulerCharacteristic_eq_add_levels hN hks hbandP hreg
      (fun x hx h1 => by
        have hxa : -a < k x := by linarith
        obtain ⟨n, hn⟩ := (exp_mul_I_eq_one_iff_turn _).1 ((hlift x hxa.le).symm.trans h1)
        exact surjective_pair_congr (hkd x) (hθd x) ((hφ.contMDiff_im x).mdifferentiableAt hd0)
          (mfderiv_im_of_lift (hθd x) (hevφ x hxa) h1) (hendtr x hx n hn))
      hθ.continuous (fun x hx => hlift x (by linarith)) (s := Finset.Icc (-m : ℤ) m)
      (fun x n hx he => hmem x n _ (hB x (show -a ≤ k x by linarith)) he),
    hs'.eulerCharacteristic_eq_add_levels hN hks hbandP hreg htr' hθ's.continuous
      (fun x hx => hnew x (by linarith)) (s := Finset.Icc (-m : ℤ) m) (fun x n hx he => by
        refine hmem x n _ ?_ he
        have h1 := hρ01 (k x)
        have h2 : |θ x - t| ≤ B := hB x (show -a ≤ k x by linarith)
        simp only [θ', swapAngle, add_sub_cancel_left, abs_mul]
        rw [abs_of_nonneg (by linarith [h1.2])]
        nlinarith [abs_nonneg (θ x - t), h1.1]),
    show P.sheet φ' ∩ {x | k x ≤ -δ} = P.sheet φ ∩ {x | k x ≤ -δ} from ext fun x =>
      ⟨fun h => ⟨⟨h.1.1, (hold x h.2).symm.trans h.1.2⟩, h.2⟩,
        fun h => ⟨⟨h.1.1, (hold x h.2).trans h.1.2⟩, h.2⟩⟩]
  refine add_le_add_right (Finset.sum_le_sum fun n _ => ?_) _
  obtain ⟨sg, hsg1, hsgd, hlev⟩ := hsg n
  obtain ⟨g, -⟩ := hl.exists_homeomorph_foot hρ hks hθ hρ01 hδ.2 hδ.1.le hρ0 hρ1 hρpos hkey
    hBt (hC.of_isClosed_subset (isClosed_le continuous_const hks.continuous)
      fun z (hz : -δ ≤ k z) => show -a ≤ k z by linarith) rfl hsg1 hd hsgd
  obtain ⟨r⟩ := hl.nonempty_homotopyEquiv_level hks.continuous hδ.2 hδ.1.le (n := n) rfl
  rw [← eulerCharacteristic_eq_of_homotopyEquiv r,
    eulerCharacteristic_eq_of_homotopyEquiv g.toHomotopyEquiv]
  exact not_lt.1 hlev

end Canon.Sutured

end
