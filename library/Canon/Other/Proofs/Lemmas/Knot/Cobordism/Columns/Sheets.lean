import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.TangentPlanes
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.TangentField
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Sheets over the plane and the time

Near a regular point of a cobordism without vertical horizontal tangent the projection to the
plane and the time is an immersion: a conormal of its image depends smoothly on the point of the
plane and the time, and the velocity of a moving point of the plane that meets the conormal
condition lifts smoothly to a tangent vector.

## Main results

* `LinkCobordism.exists_sheetData`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- The projection of space-time to the plane and the time. -/
def shadowTime : SpaceTime →L[ℝ] (ℝ × ℝ) × ℝ :=
  ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) 1)).comp
    (ContinuousLinearMap.fst ℝ _ ℝ))).prod (ContinuousLinearMap.snd ℝ _ ℝ)

@[simp] lemma shadowTime_apply (q : SpaceTime) : shadowTime q = (shadowPoint q, q.2) := rfl

/-- The scalar product on the plane and the time. -/
def dot3 (x y : (ℝ × ℝ) × ℝ) : ℝ := x.1.1 * y.1.1 + x.1.2 * y.1.2 + x.2 * y.2

/-- The vector product on the plane and the time. -/
def cross3 (x y : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((x.1.2 * y.2 - x.2 * y.1.2, x.2 * y.1.1 - x.1.1 * y.2), x.1.1 * y.1.2 - x.1.2 * y.1.1)

lemma dot3_cross3_smul_add (x y : (ℝ × ℝ) × ℝ) (a b : ℝ) :
    dot3 (cross3 x y) (a • x + b • y) = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_self_pos {x : (ℝ × ℝ) × ℝ} (hx : x ≠ 0) : 0 < dot3 x x := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  simp only [dot3]
  by_contra h
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  simp [ha, hb, hc] at hx

/-- The coordinates in the plane of two vectors of a vector normal to their product. -/
lemma smul_dot3_self_eq (x y z : (ℝ × ℝ) × ℝ) :
    dot3 (cross3 x y) (cross3 x y) • z = dot3 (cross3 z y) (cross3 x y) • x +
      dot3 (cross3 x z) (cross3 x y) • y + dot3 (cross3 x y) z • cross3 x y := by
  ext <;> simp [dot3, cross3] <;> ring

lemma cross3_ne_zero {x y : (ℝ × ℝ) × ℝ} (h : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    cross3 x y ≠ 0 := fun h0 => by
  obtain ⟨⟨x₁, x₂⟩, x₃⟩ := x
  obtain ⟨⟨y₁, y₂⟩, y₃⟩ := y
  simp only [cross3, Prod.mk_eq_zero] at h0
  obtain ⟨⟨e₁, e₂⟩, e₃⟩ := h0
  have k₁ := h y₁ (-x₁) (by ext <;> simp <;> linarith)
  have k₂ := h y₂ (-x₂) (by ext <;> simp <;> linarith)
  have k₃ := h y₃ (-x₃) (by ext <;> simp <;> linarith)
  have := h 1 0 (by ext <;> simp <;> linarith [k₁.2, k₂.2, k₃.2])
  simp at this

namespace LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- The data of a sheet near a point: an open set about it, one about its projection, the
conormal and the lift of velocities. -/
structure SheetData (p : SpaceTime) where
  /-- The neighbourhood of the point. -/
  source : Set SpaceTime
  /-- The neighbourhood of its projection. -/
  base : Set ((ℝ × ℝ) × ℝ)
  /-- The conormal of the sheet in the plane and the time. -/
  normal : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ
  /-- The vertical velocity over a velocity in the plane. -/
  lift : SpaceTime → ℝ × ℝ → ℝ
  isOpen_source : IsOpen source
  mem_source : p ∈ source
  isOpen_base : IsOpen base
  mem_base : shadowTime p ∈ base
  contDiffOn_normal : ContDiffOn ℝ ∞ normal base
  contDiffOn_lift : ContDiffOn ℝ ∞ (fun z : SpaceTime × (ℝ × ℝ) => lift z.1 z.2) (source ×ˢ univ)
  normal_ne : (normal (shadowTime p)).1 ≠ 0
  mem_base_of_mem : ∀ q ∈ source, shadowTime q ∈ base
  dot_tangent : ∀ q ∈ source, q ∈ T.carrier → ∀ v ∈ tangentSpan T.carrier q,
    dot3 (normal (shadowTime q)) (shadowTime v) = 0
  lift_mem : ∀ q ∈ source, q ∈ T.carrier → ∀ X : ℝ × ℝ, dot3 (normal (shadowTime q)) (X, 1) = 0 →
    (!₂[X.1, X.2, lift q X], (1 : ℝ)) ∈ tangentSpan T.carrier q

variable {T} {p : SpaceTime}

/-- On the tangent plane at a regular point without vertical horizontal tangent the projection
to the plane and the time is injective. -/
lemma eq_zero_of_shadowTime_eq_zero (hv : T.HasNoVerticalTangent p) {v : SpaceTime}
    (hmem : v ∈ tangentSpan T.carrier p) (h : shadowTime v = 0) : v = 0 :=
  hv v hmem (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- Sheets exist at regular points without vertical horizontal tangent. -/
theorem exists_sheetData (hp : p ∈ T.carrier) (hcrit : ¬ T.IsCriticalPoint p)
    (hvert : T.HasNoVerticalTangent p) : Nonempty (T.SheetData p) := by
  obtain ⟨c₁, c₂, hli, hspan, -⟩ := T.exists_curves hp
  have hc₁ : c₁ ∈ tangentSpan T.carrier p := hspan ▸ Submodule.subset_span (by simp)
  have hc₂ : c₂ ∈ tangentSpan T.carrier p := hspan ▸ Submodule.subset_span (by simp)
  obtain ⟨U₁, P, hU₁, hpU₁, hP, hPv⟩ := T.exists_planeProjection hp
  let w₁ : SpaceTime → SpaceTime := fun q => P q c₁
  let w₂ : SpaceTime → SpaceTime := fun q => P q c₂
  let m₁ : SpaceTime → (ℝ × ℝ) × ℝ := fun q => shadowTime (w₁ q)
  let m₂ : SpaceTime → (ℝ × ℝ) × ℝ := fun q => shadowTime (w₂ q)
  let N : SpaceTime → (ℝ × ℝ) × ℝ := fun q => cross3 (m₁ q) (m₂ q)
  have hw₁ : ContDiffOn ℝ ∞ w₁ U₁ := hP.clm_apply contDiffOn_const
  have hw₂ : ContDiffOn ℝ ∞ w₂ U₁ := hP.clm_apply contDiffOn_const
  have hm₁ : ContDiffOn ℝ ∞ m₁ U₁ := shadowTime.contDiff.comp_contDiffOn hw₁
  have hm₂ : ContDiffOn ℝ ∞ m₂ U₁ := shadowTime.contDiff.comp_contDiffOn hw₂
  have hN : ContDiffOn ℝ ∞ N U₁ := by
    have h : ContDiff ℝ ∞ fun z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) => cross3 z.1 z.2 := by
      unfold cross3; fun_prop
    exact h.comp_contDiffOn (hm₁.prodMk hm₂)
  have hm₁p : m₁ p = shadowTime c₁ := by simp [m₁, w₁, (hPv p hpU₁ hp c₁).2 hc₁]
  have hm₂p : m₂ p = shadowTime c₂ := by simp [m₂, w₂, (hPv p hpU₁ hp c₂).2 hc₂]
  have hind : ∀ a b : ℝ, a • m₁ p + b • m₂ p = 0 → a = 0 ∧ b = 0 := fun a b h => by
    rw [hm₁p, hm₂p, ← map_smul, ← map_smul, ← map_add] at h
    exact LinearIndependent.pair_iff.1 hli a b (eq_zero_of_shadowTime_eq_zero hvert
      (add_mem (Submodule.smul_mem _ _ hc₁) (Submodule.smul_mem _ _ hc₂)) h)
  have hNp : N p ≠ 0 := cross3_ne_zero hind
  -- the conormal is not vertical
  have hNp1 : (N p).1 ≠ 0 := fun h1 => by
    refine hcrit ⟨hp, fun v hv => ?_⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hspan ▸ hv)
    have h := dot3_cross3_smul_add (m₁ p) (m₂ p) a b
    change dot3 (N p) _ = 0 at h
    have hN2 : (N p).2 ≠ 0 := fun h2 => hNp (Prod.ext h1 h2)
    simp only [dot3, h1, Prod.fst_zero, Prod.snd_zero, zero_mul, zero_add, mul_eq_zero, hN2,
      false_or] at h
    rw [hm₁p, hm₂p] at h
    simpa [shadowTime_apply] using h
  -- the sheet as a graph
  obtain ⟨φ, hpφ, hs, hs', -, hmem⟩ := T.exists_chart p hp
  set n := N p
  let Lf : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun z => (dot3 (cross3 z (m₂ p)) n / dot3 n n, dot3 (cross3 (m₁ p) z) n / dot3 n n)
      map_add' := fun y z => by ext <;> simp [dot3, cross3] <;> ring
      map_smul' := fun a z => by ext <;> simp [dot3, cross3] <;> ring }
  have hnn : dot3 n n ≠ 0 := (dot3_self_pos hNp).ne'
  have hLf : ∀ a b, Lf (a • m₁ p + b • m₂ p) = (a, b) := fun a b => by
    show (_, _) = _
    simp only [Prod.mk.injEq, div_eq_iff hnn]
    constructor <;> simp [n, N, dot3, cross3] <;> ring
  let K : SpaceTime → (ℝ × ℝ) × (ℝ × ℝ) := fun q => (Lf (shadowTime q), φ q 2, φ q 3)
  have hK : ContDiffOn ℝ ∞ K φ.source :=
    (Lf.contDiff.comp shadowTime.contDiff).contDiffOn.prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp_contDiffOn hs).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp_contDiffOn hs))
  set D := fderiv ℝ φ p
  have hD : HasFDerivAt φ D p :=
    ((hs.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hpφ)).hasFDerivAt
  let K' : SpaceTime →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := (Lf.comp shadowTime).prod
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).comp D).prod
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).comp D))
  have hK' : HasFDerivAt K K' p :=
    (Lf.comp shadowTime).hasFDerivAt.prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp p hD).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp p hD))
  have hsurj : Function.Surjective K' := fun z => by
    -- a normal vector, corrected by a tangent one
    obtain ⟨v, hv⟩ : ∃ v, D v = !₂[0, 0, z.2.1, z.2.2] := by
      refine ⟨fderiv ℝ φ.symm (φ p) !₂[0, 0, z.2.1, z.2.2], ?_⟩
      have hE := ((hs'.differentiableOn (by simp)).differentiableAt
        (φ.open_target.mem_nhds (φ.map_source hpφ))).hasFDerivAt
      have hDE := (((φ.left_inv hpφ).symm ▸ hD : HasFDerivAt φ D (φ.symm (φ p))).comp (φ p) hE)
      exact congrArg (fun f => f !₂[0, 0, z.2.1, z.2.2]) ((hDE.congr_of_eventuallyEq
        (φ.eventually_right_inverse (φ.map_source hpφ) |>.mono fun x hx => hx.symm)).unique
          (hasFDerivAt_id _))
    obtain ⟨hr₁, hr₂⟩ := T.apply_eq_zero_of_mem_tangentSpan hs hmem hp hpφ hc₁
    obtain ⟨hr₃, hr₄⟩ := T.apply_eq_zero_of_mem_tangentSpan hs hmem hp hpφ hc₂
    set y := z.1 - Lf (shadowTime v)
    refine ⟨v + y.1 • c₁ + y.2 • c₂, ?_⟩
    have h := hLf y.1 y.2
    rw [hm₁p, hm₂p, ← map_smul, ← map_smul] at h
    simp only [K', ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, map_add, map_smul, add_assoc, Prod.smul_mk, Prod.mk_add_mk] at h ⊢
    rw [h]
    refine Prod.ext (by simp only [y]; ext <;> simp) (Prod.ext ?_ ?_) <;> simp [D] at hv ⊢ <;>
      simp [hv, hr₁, hr₂, hr₃, hr₄]
  have hinj : Function.Injective K' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := K'.toLinearMap) (by simp [Module.finrank_prod])).2 hsurj
  let e : SpaceTime ≃L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    (LinearEquiv.ofBijective K'.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have he : HasFDerivAt K (e : SpaceTime →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ)) p := hK'
  have hKp : ContDiffAt ℝ ∞ K p := hK.contDiffAt (φ.open_source.mem_nhds hpφ)
  let k := hKp.toOpenPartialHomeomorph K he (by simp)
  have hpk : p ∈ k.source := hKp.mem_toOpenPartialHomeomorph_source he (by simp)
  let g : (ℝ × ℝ) × ℝ → SpaceTime := fun x => k.symm (Lf x, 0, 0)
  obtain ⟨-, hp2, hp3⟩ := (hmem p hpφ).1 hp
  have hKval : ∀ q ∈ φ.source, q ∈ T.carrier → K q = (Lf (shadowTime q), 0, 0) := fun q hq hqT => by
    obtain ⟨-, h2, h3⟩ := (hmem q hq).1 hqT
    simp [K, h2, h3]
  -- the inverse is smooth as long as the derivative stays invertible
  set V := φ.source ∩ fderiv ℝ K ⁻¹'
    range (fun f : SpaceTime ≃L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) => (f : SpaceTime →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ)))
  have hV : IsOpen V := (hK.continuousOn_fderiv_of_isOpen φ.open_source (by simp)
    ).isOpen_inter_preimage φ.open_source ContinuousLinearEquiv.isOpen
  have hpV : p ∈ V := ⟨hpφ, e, he.fderiv.symm⟩
  set O := (fun x => (Lf x, ((0, 0) : ℝ × ℝ))) ⁻¹' (k.target ∩ k.symm ⁻¹' (V ∩ U₁))
  have hO : IsOpen O := (k.isOpen_inter_preimage_symm (hV.inter hU₁)).preimage
    (Lf.continuous.prodMk continuous_const)
  have hkp : k.symm (Lf (shadowTime p), 0, 0) = p := by
    rw [← hKval p hpφ hp]
    exact k.left_inv hpk
  have hpO : shadowTime p ∈ O := by
    refine ⟨?_, ?_⟩
    · show (Lf (shadowTime p), ((0, 0) : ℝ × ℝ)) ∈ k.target
      rw [← hKval p hpφ hp]
      exact k.map_source hpk
    · show k.symm (Lf (shadowTime p), 0, 0) ∈ V ∩ U₁
      rw [hkp]
      exact ⟨hpV, hpU₁⟩
  have hgp : g (shadowTime p) = p := hkp
  have hOs : ContDiffOn ℝ ∞ (N ∘ g) O := fun x hx => by
    obtain ⟨hxt, ⟨hxφ, f, hf⟩, hxU⟩ := hx
    have hKat : ContDiffAt ℝ ∞ K (g x) := hK.contDiffAt (φ.open_source.mem_nhds hxφ)
    have hd : HasFDerivAt k (f : SpaceTime →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ)) (g x) :=
      (show fderiv ℝ K (g x) = f from hf.symm) ▸ (hKat.differentiableAt (by simp)).hasFDerivAt
    exact (ContDiffAt.comp x (hN.contDiffAt (hU₁.mem_nhds hxU))
      ((k.contDiffAt_symm hxt hd hKat).comp x (Lf.contDiff.prodMk contDiff_const).contDiffAt)
      ).contDiffWithinAt
  obtain ⟨U₂, hU₂sub, hU₂, hpU₂⟩ := mem_nhds_iff.1
    ((hN.continuousOn.continuousAt (hU₁.mem_nhds hpU₁)).eventually_ne hNp)
  set U := U₁ ∩ U₂ ∩ φ.source ∩ k.source ∩ shadowTime ⁻¹' O
  have hnormal : ∀ q ∈ U, q ∈ T.carrier → (N ∘ g) (shadowTime q) = N q := fun q hq hqT => by
    show N (k.symm _) = N q
    rw [← hKval q hq.1.1.2 hqT]
    exact congrArg N (k.left_inv hq.1.2)
  refine ⟨{
    source := U
    base := O
    normal := N ∘ g
    lift := fun q X => (dot3 (cross3 (X, 1) (m₂ q)) (N q) / dot3 (N q) (N q)) * (w₁ q).1 2 +
      (dot3 (cross3 (m₁ q) (X, 1)) (N q) / dot3 (N q) (N q)) * (w₂ q).1 2
    isOpen_source := (((hU₁.inter hU₂).inter φ.open_source).inter k.open_source).inter
      (hO.preimage shadowTime.continuous)
    mem_source := ⟨⟨⟨⟨hpU₁, hpU₂⟩, hpφ⟩, hpk⟩, hpO⟩
    isOpen_base := hO
    mem_base := hpO
    contDiffOn_normal := hOs
    contDiffOn_lift := ?_
    normal_ne := by
      show (N (g (shadowTime p))).1 ≠ 0
      rwa [hgp]
    mem_base_of_mem := fun q hq => hq.2
    dot_tangent := fun q hq hqT v hv => ?_
    lift_mem := fun q hq hqT X hX => ?_ }⟩
  · have hd : ContDiff ℝ ∞ fun z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) => dot3 z.1 z.2 := by
      unfold dot3; fun_prop
    have hc : ContDiff ℝ ∞ fun z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) => cross3 z.1 z.2 := by
      unfold cross3; fun_prop
    have hsub : MapsTo (Prod.fst : SpaceTime × (ℝ × ℝ) → SpaceTime) (U ×ˢ univ) U₁ :=
      fun z hz => hz.1.1.1.1.1
    have hX : ContDiffOn ℝ ∞ (fun z : SpaceTime × (ℝ × ℝ) => ((z.2, (1 : ℝ)) : (ℝ × ℝ) × ℝ))
        (U ×ˢ univ) := (contDiff_snd.prodMk contDiff_const).contDiffOn
    have hA := hm₁.comp contDiff_fst.contDiffOn hsub
    have hB := hm₂.comp contDiff_fst.contDiffOn hsub
    have hC := hN.comp contDiff_fst.contDiffOn hsub
    have hz₁ := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst
      ).comp_contDiffOn (hw₁.comp contDiff_fst.contDiffOn hsub)
    have hz₂ := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst
      ).comp_contDiffOn (hw₂.comp contDiff_fst.contDiffOn hsub)
    have hne : ∀ z ∈ U ×ˢ (univ : Set (ℝ × ℝ)), dot3 (N z.1) (N z.1) ≠ 0 := fun z hz =>
      (dot3_self_pos (hU₂sub hz.1.1.1.1.2)).ne'
    exact (((hd.comp_contDiffOn ((hc.comp_contDiffOn (hX.prodMk hB)).prodMk hC)).div
        (hd.comp_contDiffOn (hC.prodMk hC)) hne).mul hz₁).add
      (((hd.comp_contDiffOn ((hc.comp_contDiffOn (hA.prodMk hX)).prodMk hC)).div
        (hd.comp_contDiffOn (hC.prodMk hC)) hne).mul hz₂)
  · -- two projected tangent vectors span the image of the plane
    rw [hnormal q hq hqT]
    obtain ⟨v₁, v₂, -, hqspan, -⟩ := T.exists_curves hqT
    have hqN : N q ≠ 0 := hU₂sub hq.1.1.1.2
    have hw : ∀ c, P q c ∈ tangentSpan T.carrier q := fun c => (hPv q hq.1.1.1.1 hqT c).1
    have hfr : Module.finrank ℝ (tangentSpan T.carrier q) ≤ 2 := by
      rw [hqspan, ← Matrix.range_cons_cons_empty v₁ v₂ ![]]
      exact (finrank_range_le_card _).trans (by simp)
    have hli' : LinearIndependent ℝ ![w₁ q, w₂ q] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      by_contra hne
      refine hqN ?_
      have h' : a • m₁ q + b • m₂ q = 0 := by
        simp only [m₁, m₂, ← map_smul, ← map_add, hab, map_zero]
      simp only [N, cross3, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h' ⊢
      obtain ⟨⟨e₁, e₂⟩, e₃⟩ := h'
      rcases not_and_or.1 hne with ha | hb
      · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> refine (mul_right_inj' ha).1 ?_ <;> rw [mul_zero]
        · linear_combination (m₂ q).2 * e₂ - (m₂ q).1.2 * e₃
        · linear_combination (m₂ q).1.1 * e₃ - (m₂ q).2 * e₁
        · linear_combination (m₂ q).1.2 * e₁ - (m₂ q).1.1 * e₂
      · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> refine (mul_right_inj' hb).1 ?_ <;> rw [mul_zero]
        · linear_combination (m₁ q).1.2 * e₃ - (m₁ q).2 * e₂
        · linear_combination (m₁ q).2 * e₁ - (m₁ q).1.1 * e₃
        · linear_combination (m₁ q).1.1 * e₂ - (m₁ q).1.2 * e₁
    have heq : Submodule.span ℝ (Set.range ![w₁ q, w₂ q]) = tangentSpan T.carrier q := by
      refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        exacts [hw c₁, hw c₂]
      · rw [finrank_span_eq_card hli']
        simpa using hfr
    rw [← heq, Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at hv
    obtain ⟨a, b, rfl⟩ := hv
    simp only [map_add, map_smul]
    exact dot3_cross3_smul_add _ _ a b
  · rw [hnormal q hq hqT] at hX
    have hqN : dot3 (N q) (N q) ≠ 0 := (dot3_self_pos (hU₂sub hq.1.1.1.2)).ne'
    set A := dot3 (cross3 (X, 1) (m₂ q)) (N q) / dot3 (N q) (N q)
    set B := dot3 (cross3 (m₁ q) (X, 1)) (N q) / dot3 (N q) (N q)
    have hcomb : A • m₁ q + B • m₂ q = (X, 1) := by
      have h := congrArg (fun z => (dot3 (N q) (N q))⁻¹ • z)
        (smul_dot3_self_eq (m₁ q) (m₂ q) (X, 1))
      change _ • (dot3 (N q) (N q) • _) = _ • (_ + _ + dot3 (N q) _ • N q) at h
      rw [hX, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hqN, one_smul, smul_add, smul_smul,
        smul_smul] at h
      rw [h]
      simp [A, B, div_eq_inv_mul, N]
    have hmem' : A • w₁ q + B • w₂ q ∈ tangentSpan T.carrier q :=
      add_mem (Submodule.smul_mem _ _ (hPv q hq.1.1.1.1 hqT c₁).1)
        (Submodule.smul_mem _ _ (hPv q hq.1.1.1.1 hqT c₂).1)
    convert hmem' using 1
    simp only [m₁, m₂, ← map_smul, ← map_add] at hcomb
    simp only [shadowTime_apply, shadowPoint, Prod.ext_iff] at hcomb
    obtain ⟨⟨h0, h1⟩, h2⟩ := hcomb
    refine Prod.ext ?_ h2.symm
    ext j
    fin_cases j
    · simpa using h0.symm
    · simpa using h1.symm
    · simp [A, B]

end LinkCobordism

end Canon
