import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.LocalGauge
import Canon.Other.Proofs.Lemmas.Manifold.LocalGauge
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.Coordinates

/-!
# A flat connection over a flat connection of the base

A flat connection on the punctured base, diagonal about the punctures, and a twist along the fibre
give a flat connection on the product off the cores. In each tube it is, after a change of frame
which extends over the disc, the diagonal form along the core, so it extends over the cores.

## Main definitions

* `Canon.SeifertDecomposition.FlatData`: the data;
* `Canon.SeifertDecomposition.FlatData.form`: the connection.

## Main results

* `Canon.SeifertDecomposition.FlatData.isSUConnection_form`,
  `Canon.SeifertDecomposition.FlatData.isFlatConnection_form`
-/

noncomputable section

open Set Filter Topology Function Matrix Metric
open scoped Manifold ContDiff

namespace Canon.SeifertDecomposition

variable {M : ClosedOrientedManifold 3} (D : SeifertDecomposition M) {n : ℕ}

/-- The tube about a core out to a radius. -/
def tubeBall (i : Fin D.count) (r : ℝ) : Set M.carrier := D.tube i '' (univ ×ˢ ball 0 r)

theorem mem_tubeBall {i : Fin D.count} {r : ℝ} {x : M.carrier} :
    x ∈ D.tubeBall i r ↔ x ∈ range (D.tube i) ∧ ‖D.meridianCoord i x‖ < r := by
  constructor
  · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨⟨_, rfl⟩, by rw [D.meridianCoord_tube]; simpa using hw⟩
  · rintro ⟨hx, hr⟩
    obtain ⟨z, hz, -⟩ := D.tube_meridianCoord hx
    exact ⟨(z, D.meridianCoord i x), ⟨trivial, by simpa using hr⟩, hz⟩

theorem isOpen_tubeBall (i : Fin D.count) (r : ℝ) : IsOpen (D.tubeBall i r) :=
  (D.isOrientedTube i).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)

theorem tubeBall_subset_range (i : Fin D.count) (r : ℝ) : D.tubeBall i r ⊆ range (D.tube i) :=
  image_subset_range _ _

/-- The data of a flat connection: one on the punctured base which is `i residue Im (dz / z)` in
the charts, the winding and the shift of the twist along the fibre, and about each core a frame
change over the disc which is a diagonal of powers outside a small disc. -/
structure FlatData (n : ℕ) where
  /-- The form on the base. -/
  baseForm : MatrixOneForm (𝓡 2) (StandardCollar.surface D.genus).carrier n
  /-- It is locally pure gauge off the centres. -/
  exists_gauge : ∀ x ∈ D.puncturedBase, ∃ U h, IsLocalGauge baseForm U h ∧ x ∈ U ∧
    ∀ y ∈ U, h y ∈ specialUnitaryGroup (Fin n) ℂ
  /-- The radius of the discs about the centres. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The residues at the centres. -/
  residue : Fin D.count → Fin n → ℝ
  residue_sum : ∀ i, ∑ k, residue i k = 0
  chart_form : ∀ i (z w : ℂ), 0 < ‖z‖ → ‖z‖ < radius →
    baseForm (D.chart i z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D.chart i) z w) =
      diagonal fun k => ((residue i k * (w / z).im : ℝ) : ℂ) * Complex.I
  /-- The integral part of the twist along the fibre. -/
  winding : Fin n → ℤ
  /-- The central part of the twist along the fibre. -/
  shift : ℝ
  twist_sum : (∑ k, (winding k : ℝ)) + n * shift = 0
  /-- The winding of the frame about the cores. -/
  charge : Fin D.count → Fin n → ℤ
  charge_eq : ∀ i k, (charge i k : ℝ) = D.p i * residue i k + D.q i * (winding k + shift)
  /-- The change of frame over the discs. -/
  fill : Fin D.count → ℂ → Matrix (Fin n) (Fin n) ℂ
  fill_smooth : ∀ i a b, ContDiff ℝ ∞ fun z => fill i z a b
  fill_mem : ∀ i z, fill i z ∈ specialUnitaryGroup (Fin n) ℂ
  fill_eq : ∀ i z, radius / 8 ≤ ‖z‖ → fill i z = diagonal fun k => (z / ‖z‖) ^ charge i k

namespace FlatData

variable {D} (d : D.FlatData n)

/-- The twist along the fibre. -/
def twist (x : M.carrier) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun k => D.fibreCoord x ^ d.winding k

/-- The form over the punctured base before the twist. -/
def preForm : MatrixOneForm (𝓡 3) M.carrier n :=
  d.baseForm.comap (𝓡 3) D.projection + argumentForm (𝓡 3) (fun _ => d.shift) D.fibreCoord

/-- The connection off the cores. -/
def productForm : MatrixOneForm (𝓡 3) M.carrier n := gaugeTransform d.twist d.preForm

/-- The weights along a core. -/
def tubeWeight (i : Fin D.count) (k : Fin n) : ℝ :=
  D.b i * d.residue i k + D.a i * (d.winding k + d.shift)

/-- The connection near a core. -/
def tubeForm (i : Fin D.count) : MatrixOneForm (𝓡 3) M.carrier n :=
  gaugeTransform (fun x => d.fill i (D.meridianCoord i x))
    (argumentForm (𝓡 3) (d.tubeWeight i) (D.longitudeCoord i))

open Classical in
/-- The connection. -/
def form : MatrixOneForm (𝓡 3) M.carrier n := fun x =>
  if h : ∃ i, x ∈ D.tubeBall i d.radius then d.tubeForm h.choose x else d.productForm x

variable {x : M.carrier} {i : Fin D.count}

theorem form_eq_tube (hx : x ∈ D.tubeBall i d.radius) : d.form x = d.tubeForm i x := by
  have h : ∃ k, x ∈ D.tubeBall k d.radius := ⟨i, hx⟩
  have e : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1 (D.disjoint_range_tube hne)
      (D.tubeBall_subset_range _ _ h.choose_spec) (D.tubeBall_subset_range _ _ hx)
  rw [form, dif_pos h, e]

theorem sum_tubeWeight (i : Fin D.count) : ∑ k, d.tubeWeight i k = 0 := by
  simp only [tubeWeight, Finset.sum_add_distrib, ← Finset.mul_sum, d.residue_sum, mul_zero,
    zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d.twist_sum]

/-- The unit vector along the disc coordinate of a tube, smooth off the core. -/
theorem contMDiffAt_unitMeridian (hx : x ∈ range (D.tube i)) (h0 : D.meridianCoord i x ≠ 0) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞
      (fun y => D.meridianCoord i y / (‖D.meridianCoord i y‖ : ℂ)) x :=
  ((show ContDiffAt ℝ ∞ (fun z : ℂ => z / (‖z‖ : ℂ)) (D.meridianCoord i x) from
    (ContDiffAt.mul (𝕜 := ℝ) (f := fun z : ℂ => z) (g := fun z : ℂ => ((‖z‖⁻¹ : ℝ) : ℂ))
      contDiffAt_id (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((contDiffAt_norm ℝ h0).inv (norm_ne_zero_iff.2 h0)))).congr_of_eventuallyEq
      (.of_forall fun z => by push_cast; rw [div_eq_mul_inv])).contMDiffAt).comp x
    (D.contMDiffAt_tubeCoords hx).1

theorem argDifferential_unitMeridian (hx : x ∈ range (D.tube i)) (h0 : D.meridianCoord i x ≠ 0)
    (v : TangentSpace (𝓡 3) x) :
    argDifferential (𝓡 3) (fun y => D.meridianCoord i y / (‖D.meridianCoord i y‖ : ℂ)) x v =
      argDifferential (𝓡 3) (D.meridianCoord i) x v := by
  have hω := (D.contMDiffAt_tubeCoords hx).1.mdifferentiableAt (by simp)
  have hr : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ‖D.meridianCoord i y‖⁻¹) x :=
    (((contDiffAt_norm ℝ (n := ∞) h0).inv (by simpa using h0)).contMDiffAt.comp x
      (D.contMDiffAt_tubeCoords hx).1).mdifferentiableAt (by simp)
  rw [show (fun y => D.meridianCoord i y / (‖D.meridianCoord i y‖ : ℂ)) =
      fun y => D.meridianCoord i y * ((‖D.meridianCoord i y‖⁻¹ : ℝ) : ℂ) from
    funext fun y => by push_cast; rw [div_eq_mul_inv]]
  rw [argDifferential_mul (g := fun y => ((‖D.meridianCoord i y‖⁻¹ : ℝ) : ℂ)) hω
    ((Complex.ofRealCLM.hasMFDerivAt.comp x hr.hasMFDerivAt).mdifferentiableAt) h0
    (by simpa using h0), argDifferential_ofReal hr, add_zero]

/-- Outside the small discs the two forms agree in a tube. -/
theorem productForm_eq_tubeForm (hx : x ∈ D.tubeBall i d.radius)
    (hr : d.radius / 8 < ‖D.meridianCoord i x‖) : d.productForm x = d.tubeForm i x := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨hxr, hlt⟩ := D.mem_tubeBall.1 hx
  set om := D.meridianCoord i with hω
  set e := D.longitudeCoord i with he
  set u : M.carrier → ℂ := fun y => om y / (‖om y‖ : ℂ) with hu
  have h0 : om x ≠ 0 := fun h => by
    rw [h, norm_zero] at hr
    linarith [d.radius_pos]
  set W : Set M.carrier := range (D.tube i) ∩ om ⁻¹' {0}ᶜ with hW
  have hWo : IsOpen W := ContinuousOn.isOpen_inter_preimage
    (fun y hy => (D.contMDiffAt_tubeCoords hy).1.continuousAt.continuousWithinAt)
    (D.isOrientedTube i).isOpenEmbedding.isOpen_range isOpen_compl_singleton
  have hxW : x ∈ W := ⟨hxr, h0⟩
  have hcoord : ∀ y ∈ W, y ∈ D.regularPart ∧
      D.projection y = D.chart i ((‖om y‖ : ℂ) * (u y ^ D.p i * e y ^ D.b i)) ∧
      D.fibreCoord y = u y ^ D.q i * e y ^ D.a i := by
    intro y hy
    obtain ⟨z, hz, hz'⟩ := D.tube_meridianCoord hy.1
    have h := D.tube_coordinates i z (w := om y) hy.2
    rw [hz] at h
    simp only [hu, he, hz']
    exact h
  have hu0 : u x ≠ 0 := div_ne_zero h0 (by simpa using h0)
  have he0 : e x ≠ 0 := fun h => by
    have h1 : ‖e x‖ = 1 := D.norm_longitudeCoord i x
    simp [h] at h1
  have hu1 : ∀ y ∈ W, ‖u y‖ = 1 := fun y hy => by
    have h := norm_pos_iff.2 hy.2
    simp only [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self h.ne'
  have hud : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) u x :=
    (contMDiffAt_unitMeridian hxr h0).mdifferentiableAt (by simp)
  have hed : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) e x :=
    (D.contMDiffAt_tubeCoords hxr).2.mdifferentiableAt (by simp)
  have hz : ∀ {f : M.carrier → ℂ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) f x → f x ≠ 0 → ∀ k : ℤ,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => f y ^ k) x := fun hf h k =>
    ((hasDerivAt_zpow k _ (Or.inl h)).complexToReal_fderiv.hasMFDerivAt.comp x
      hf.hasMFDerivAt).mdifferentiableAt
  -- the arguments of the two product coordinates
  set θ := argDifferential (𝓡 3) om x v with hθ
  set η := argDifferential (𝓡 3) e x v with hη
  have huθ : argDifferential (𝓡 3) u x v = θ := argDifferential_unitMeridian hxr h0 v
  have hpow : ∀ k l : ℤ,
      argDifferential (𝓡 3) (fun y => u y ^ k * e y ^ l) x v = k * θ + l * η := fun k l => by
    rw [argDifferential_mul (hz hud hu0 k) (hz hed he0 l) (zpow_ne_zero _ hu0)
      (zpow_ne_zero _ he0), argDifferential_zpow hud hu0, argDifferential_zpow hed he0, huθ]
  have hτ : argDifferential (𝓡 3) D.fibreCoord x v = D.q i * θ + D.a i * η := by
    rw [argDifferential_congr (g := fun y => u y ^ D.q i * e y ^ D.a i)
      (eventually_of_mem (hWo.mem_nhds hxW) fun y hy => (hcoord y hy).2.2), hpow]
  set ζ : M.carrier → ℂ := fun y => (‖om y‖ : ℂ) * (u y ^ D.p i * e y ^ D.b i) with hζ
  have hrd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ‖om y‖) x :=
    ((contDiffAt_norm ℝ (n := ∞) h0).contMDiffAt.comp x
      (D.contMDiffAt_tubeCoords hxr).1).mdifferentiableAt (by simp)
  have hrC : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => ((‖om y‖ : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.hasMFDerivAt.comp x hrd.hasMFDerivAt).mdifferentiableAt
  have hpe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => u y ^ D.p i * e y ^ D.b i) x :=
    ((hz hud hu0 (D.p i)).hasMFDerivAt.mul (hz hed he0 (D.b i)).hasMFDerivAt).mdifferentiableAt
  have hζd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ζ x :=
    (hrC.hasMFDerivAt.mul hpe.hasMFDerivAt).mdifferentiableAt
  have hζn : ‖ζ x‖ = ‖om x‖ := by
    simp [hζ, hu1 x hxW, D.norm_longitudeCoord, he]
  have hπ : d.baseForm (D.projection x) (mfderiv (𝓡 3) (𝓡 2) D.projection x v) =
      diagonal fun k => ((d.residue i k * (D.p i * θ + D.b i * η) : ℝ) : ℂ) * Complex.I := by
    have hev : D.projection =ᶠ[𝓝 x] D.chart i ∘ ζ :=
      eventually_of_mem (hWo.mem_nhds hxW) fun y hy => (hcoord y hy).2.1
    have hv : ∀ (a b : (StandardCollar.surface D.genus).carrier), a = b →
        ∀ w : EuclideanSpace ℝ (Fin 2), d.baseForm a w = d.baseForm b w := by
      rintro a b rfl w; rfl
    have hm : mfderiv (𝓡 3) (𝓡 2) D.projection x v =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D.chart i) (ζ x) (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ζ x v) := by
      have h := (hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 2)).trans (mfderiv_comp x
        ((D.isPositiveDiscChart i).contMDiff.mdifferentiableAt (by simp)) hζd)
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) h
    rw [hm]
    refine (hv _ _ hev.self_of_nhds _).trans ?_
    show d.baseForm (D.chart i (ζ x)) _ = _
    refine (d.chart_form i (ζ x) _ (hζn ▸ norm_pos_iff.2 h0) (hζn ▸ hlt)).trans ?_
    refine congrArg diagonal (funext fun k => ?_)
    show ((d.residue i k * argDifferential (𝓡 3) ζ x v : ℝ) : ℂ) * Complex.I = _
    rw [argDifferential_mul hrC hpe (by simpa using h0)
      (mul_ne_zero (zpow_ne_zero (D.p i) hu0) (zpow_ne_zero (D.b i) he0)), argDifferential_ofReal hrd,
      zero_add]
    exact congrArg (fun t : ℝ => ((d.residue i k * t : ℝ) : ℂ) * Complex.I) (hpow (D.p i) (D.b i))
  have hpre : d.preForm x v = diagonal fun k =>
      ((d.residue i k * (D.p i * θ + D.b i * η) + d.shift * (D.q i * θ + D.a i * η) : ℝ) : ℂ) *
        Complex.I := by
    show d.baseForm.comap (𝓡 3) D.projection x v + argumentForm (𝓡 3) _ D.fibreCoord x v = _
    rw [MatrixOneForm.comap_apply, hπ, argumentForm_apply, diagonal_add, hτ]
    exact congrArg diagonal (funext fun k => by push_cast; ring)
  have hfill : (fun y => d.fill i (om y)) =ᶠ[𝓝 x] fun y => diagonal fun k => u y ^ d.charge i k :=
    eventually_of_mem (((D.contMDiffAt_tubeCoords hxr).1.continuousAt.norm.eventually_const_lt hr))
      fun y hy => d.fill_eq i _ hy.le
  have hus : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ u W := fun y hy =>
    (contMDiffAt_unitMeridian hy.1 hy.2).contMDiffWithinAt
  have hτs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ D.fibreCoord D.regularPart := fun y hy =>
    (D.contMDiffAt_projection_fibreCoord hy).2.contMDiffWithinAt
  rw [productForm, tubeForm, gaugeTransform_congr (g := fun y => d.fill i (om y)) hfill,
    gaugeTransform_diagonal_zpow (d.charge i) hWo hus hu1 hxW
      (argumentForm_apply (d.tubeWeight i) e x v),
    show d.twist = fun y => diagonal fun k => D.fibreCoord y ^ d.winding k from rfl,
    gaugeTransform_diagonal_zpow d.winding D.isOpen_regularPart hτs
      (fun y _ => D.norm_fibreCoord y) (hcoord x hxW).1 hpre]
  refine congrArg diagonal (funext fun k => congrArg (fun t : ℝ => (t : ℂ) * Complex.I) ?_)
  rw [huθ, hτ, d.charge_eq, tubeWeight, hη]
  ring

/-- The connection is the product form off the cores and outside the small discs. -/
theorem form_eq_product (hx : ∀ i, x ∈ D.tubeBall i d.radius →
    d.radius / 8 < ‖D.meridianCoord i x‖) : d.form x = d.productForm x := by
  by_cases h : ∃ i, x ∈ D.tubeBall i d.radius
  · obtain ⟨i, hi⟩ := h
    rw [d.form_eq_tube hi, d.productForm_eq_tubeForm hi (hx i hi)]
  · rw [form, dif_neg h]

/-- The part off the cores and outside the small discs of the tubes. -/
def outerPart : Set M.carrier :=
  D.regularPart ∩ ⋂ i, (D.tube i '' (univ ×ˢ closedBall 0 (d.radius / 8)))ᶜ

theorem isOpen_outerPart : IsOpen d.outerPart :=
  D.isOpen_regularPart.inter (isOpen_iInter_of_finite fun i =>
    (((isCompact_univ.prod (isCompact_closedBall _ _)).image
      (D.isOrientedTube i).isOpenEmbedding.continuous).isClosed).isOpen_compl)

theorem form_eq_of_mem_outerPart (hx : x ∈ d.outerPart) : d.form x = d.productForm x := by
  refine d.form_eq_product fun i hi => lt_of_not_ge fun hle => ?_
  obtain ⟨z, hz, -⟩ := D.tube_meridianCoord (D.tubeBall_subset_range _ _ hi)
  exact mem_iInter.1 hx.2 i ⟨(z, D.meridianCoord i x), ⟨trivial, by simpa using hle⟩, hz⟩

theorem mem_outerPart_or (x : M.carrier) :
    x ∈ d.outerPart ∨ ∃ i, x ∈ D.tubeBall i d.radius := by
  by_cases h : ∃ i, x ∈ D.tubeBall i d.radius
  · exact Or.inr h
  refine Or.inl ⟨D.mem_regularPart_iff.2 fun i z e => h ⟨i, (z, 0), ⟨trivial, ?_⟩, e⟩,
    mem_iInter.2 fun i => ?_⟩
  · simpa using d.radius_pos
  · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, e⟩
    refine h ⟨i, (z, w), ⟨trivial, ?_⟩, e⟩
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff]
    linarith [d.radius_pos]

theorem mem_specialUnitary_exp (β : Fin n → ℝ) (hβ : ∑ k, β k = 0) (a : ℝ) :
    (diagonal fun k => Complex.exp (((β k * a : ℝ) : ℂ) * Complex.I)) ∈
      specialUnitaryGroup (Fin n) ℂ := by
  refine mem_specialUnitaryGroup_iff.2
    ⟨diagonal_exp_mem_unitaryGroup fun k => β k * a, ?_⟩
  rw [det_diagonal, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_mul,
    hβ]
  simp

/-- Every point has a gauge of the connection with special unitary values. -/
theorem exists_gauge_form (x : M.carrier) :
    ∃ U h, IsLocalGauge d.form U h ∧ x ∈ U ∧ ∀ y ∈ U, h y ∈ specialUnitaryGroup (Fin n) ℂ := by
  rcases d.mem_outerPart_or x with hx | ⟨i, hx⟩
  · obtain ⟨z, hz, hp, -⟩ := D.exists_trivialisation_eq hx.1
    obtain ⟨U, h, hU, hpU, hm⟩ := d.exists_gauge _ hp
    have hπ : ContMDiffOn (𝓡 3) (𝓡 2) ∞ D.projection d.outerPart := fun y hy =>
      (D.contMDiffAt_projection_fibreCoord hy.1).1.contMDiffWithinAt
    have hτ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ D.fibreCoord d.outerPart := fun y hy =>
      (D.contMDiffAt_projection_fibreCoord hy.1).2.contMDiffWithinAt
    obtain ⟨V, a, hxV, hVW, ha, hs⟩ := exists_localGauge_argumentForm (fun _ : Fin n => d.shift)
      d.isOpen_outerPart hτ (fun y _ => D.norm_fibreCoord y) hx
    set W := V ∩ D.projection ⁻¹' U with hW
    have hWo : IsOpen W := (hπ.mono hVW).continuousOn.isOpen_inter_preimage hs.1 hU.1
    have hbase := hU.comap hWo ((hπ.mono hVW).mono inter_subset_left) fun y hy => hy.2
    have hpre := hbase.add_of_commute (hs.mono hWo inter_subset_left) fun y _ v => by
      rw [← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    have htw : ∀ y ∈ W, d.twist y =
        diagonal fun k => Complex.exp (((d.winding k * a y : ℝ) : ℂ) * Complex.I) := fun y hy =>
      congrArg diagonal (funext fun k => by
        rw [ha y hy.1, ← Complex.exp_int_mul]
        push_cast
        ring_nf)
    have hprod := hpre.gaugeTransformOn (g := d.twist) (fun k l => ?_)
      (fun y hy => htw y hy ▸ diagonal_exp_mem_unitaryGroup fun k => (d.winding k : ℝ) * a y)
    refine ⟨W, _, hprod.congr fun y hy => (d.form_eq_of_mem_outerPart (hVW hy.1)).symm,
      ⟨hxV, hpU⟩, fun y hy => ?_⟩
    · rw [mul_assoc, htw y hy, diagonal_mul_diagonal]
      refine mul_mem (hm _ hy.2) ?_
      have e : (fun k => Complex.exp (((d.shift * a y : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((d.winding k * a y : ℝ) : ℂ) * Complex.I)) = fun k =>
          Complex.exp ((((d.shift + d.winding k) * a y : ℝ) : ℂ) * Complex.I) := funext fun k => by
        rw [← Complex.exp_add]
        push_cast
        ring_nf
      rw [e]
      refine mem_specialUnitary_exp (fun k => d.shift + (d.winding k : ℝ)) ?_ (a y)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith [d.twist_sum]
    · intro y hy
      rcases eq_or_ne k l with rfl | hkl
      · simp only [twist, diagonal_apply_eq]
        have hy0 : D.fibreCoord y ≠ 0 := fun h => by simpa [h] using D.norm_fibreCoord y
        exact (((((analyticAt_id (𝕜 := ℂ)).zpow hy0 (n := d.winding k)).contDiffAt (n := ∞)).restrict_scalars
          ℝ).contMDiffAt.comp y
          (hτ.contMDiffAt (d.isOpen_outerPart.mem_nhds (hVW hy.1)))).contMDiffWithinAt
      · simp only [twist, diagonal_apply_ne _ hkl]
        exact contMDiffWithinAt_const
  · have he : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (D.longitudeCoord i) (D.tubeBall i d.radius) :=
      fun y hy => (D.contMDiffAt_tubeCoords (D.tubeBall_subset_range _ _ hy)).2.contMDiffWithinAt
    obtain ⟨V, a, hxV, hVW, -, hs⟩ := exists_localGauge_argumentForm (d.tubeWeight i)
      (D.isOpen_tubeBall i d.radius) he (fun y _ => D.norm_longitudeCoord i y) hx
    have hg := hs.gaugeTransformOn (g := fun y => d.fill i (D.meridianCoord i y))
      (fun k l y hy => ((d.fill_smooth i k l).contMDiff.contMDiffAt.comp y
        (D.contMDiffAt_tubeCoords
          (D.tubeBall_subset_range _ _ (hVW hy))).1).contMDiffWithinAt)
      (fun y _ => (mem_specialUnitaryGroup_iff.1 (d.fill_mem i _)).1)
    exact ⟨V, _, hg.congr fun y hy => (d.form_eq_tube (hVW hy)).symm, hxV, fun y _ =>
      mul_mem (mem_specialUnitary_exp _ (d.sum_tubeWeight i) (a y)) (d.fill_mem i _)⟩

theorem isSUConnection_form : IsSUConnection d.form :=
  isSUConnection_of_isLocalGauge d.exists_gauge_form

theorem isFlatConnection_form : IsFlatConnection d.form :=
  isFlatConnection_of_isLocalGauge d.exists_gauge_form

end FlatData

end Canon.SeifertDecomposition

end
