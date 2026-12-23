/-
Smooth collars of manifolds with boundary that need not be compact.
-/
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.NeatEmbedding
import Canon.Lemmas.Manifold.OpenRetraction

/-!
# Smooth collars of manifolds that need not be compact

Let `W` be a σ-compact Hausdorff manifold with boundary and `j : N → W` a smooth embedding onto the
boundary, with injective differentials.  Then `j` extends to a smooth embedding `[0, ∞) × N → W` as
an open set, under which `[0, T] × N` is closed in `W` for every `T`.

A height of `W`, zero exactly on the boundary and regular there, and a retraction of an open set
onto the boundary are coordinates `W → [0, ∞) × N` near every boundary point.  On some closed
neighbourhood of the boundary they are proper, so that they have an inverse near `{0} × N`, and the
half-open cylinder can be squeezed into the domain of this inverse.

## Main results

* `Manifold.exists_isOpen_isLocalDiffeomorphAt_invFunOn`: a map which is closed on a neighbourhood
  of a set of points where it is injective and a local diffeomorphism has an inverse near them.
* `Manifold.exists_collar_of_sigmaCompact`: the collar.
-/

open Set Filter Function Module Topology
open scoped ContDiff

namespace Manifold

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- A map that is closed on a set and a local diffeomorphism at some points of its interior, each
the only one of this set with the same image, has a smooth inverse near the images of these
points. -/
theorem exists_isOpen_isLocalDiffeomorphAt_invFunOn [Nonempty X] {n : WithTop ℕ∞} {G : X → Y}
    {F : Set X} (hF : IsClosedMap (F.domRestrict G)) {A : Set X} (hA : A ⊆ interior F)
    (hG : ∀ a ∈ A, IsLocalDiffeomorphAt I J n G a) (h : ∀ a ∈ A, ∀ y ∈ F, G y = G a → y = a) :
    ∃ S : Set Y, IsOpen S ∧ G '' A ⊆ S ∧ S ⊆ G '' F ∧ InjOn G (F ∩ G ⁻¹' S) ∧
      ∀ q ∈ S, IsLocalDiffeomorphAt J I n (invFunOn G F) q := by
  refine ⟨interior {q | q ∈ G '' F ∧ (∀ y ∈ F, ∀ z ∈ F, G y = q → G z = q → y = z) ∧
    IsLocalDiffeomorphAt J I n (invFunOn G F) q}, isOpen_interior, ?_, fun q hq =>
      (interior_subset hq).1, fun y hy z hz hyz => (interior_subset hy.2).2.1 y hy.1 z hz.1 rfl
        hyz.symm, fun q hq => (interior_subset hq).2.2⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨Φ, haΦ, hΦ⟩ := hG a ha
  set O := Φ.source ∩ interior F
  have hO : IsOpen O := Φ.open_source.inter isOpen_interior
  have hC : IsClosed (G '' (F \ O)) := by
    have h1 : IsClosed ((Subtype.val : F → X) ⁻¹' Oᶜ) := hO.isClosed_compl.preimage
      continuous_subtype_val
    convert hF _ h1 using 1
    ext q
    constructor
    · rintro ⟨y, ⟨hy, hyO⟩, rfl⟩
      exact ⟨⟨y, hy⟩, hyO, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, ⟨y.2, hy⟩, rfl⟩
  have hV : IsOpen (Φ '' O \ G '' (F \ O)) :=
    (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO inter_subset_left).sdiff hC
  have huniq : ∀ q ∈ Φ '' O \ G '' (F \ O), ∃ o ∈ O, G o = q ∧ ∀ y ∈ F, G y = q → y = o := by
    rintro q ⟨⟨o, ho, rfl⟩, hq⟩
    refine ⟨o, ho, hΦ ho.1, fun y hy hyq => ?_⟩
    have hyO : y ∈ O := of_not_not fun hyO => hq ⟨y, ⟨hy, hyO⟩, hyq⟩
    exact Φ.injOn hyO.1 ho.1 ((hΦ hyO.1).symm.trans hyq)
  refine interior_maximal (fun q hq => ?_) hV ⟨⟨a, ⟨haΦ, hA ha⟩, (hΦ haΦ).symm⟩, ?_⟩
  · obtain ⟨o, ho, hoq, hu⟩ := huniq q hq
    refine ⟨⟨o, interior_subset ho.2, hoq⟩, fun y hy z hz hyq hzq => (hu y hy hyq).trans
      (hu z hz hzq).symm, isLocalDiffeomorphAt_congr_of_eventuallyEq (f := Φ.symm)
        ⟨Φ.symm, ?_, fun _ _ => rfl⟩ ?_⟩
    · exact hoq ▸ (hΦ ho.1).symm ▸ Φ.map_source ho.1
    · filter_upwards [hV.mem_nhds hq] with q' hq'
      obtain ⟨o', ho', rfl, hu'⟩ := huniq q' hq'
      have h1 : ∃ y ∈ F, G y = G o' := ⟨o', interior_subset ho'.2, rfl⟩
      rw [hu' _ (invFunOn_mem h1) (invFunOn_eq h1), hΦ ho'.1]
      exact Φ.left_inv ho'.1
  · rintro ⟨y, ⟨hy, hyO⟩, hya⟩
    exact hyO (h a ha y hy hya ▸ ⟨haΦ, hA ha⟩)

end Inverse

section Squeeze

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The half-open cylinder can be squeezed into the part below a positive function. -/
theorem exists_squeeze_of_pos {δ : N → ℝ} (hδ : ContMDiff J 𝓘(ℝ, ℝ) ∞ δ) (h0 : ∀ x, 0 < δ x) :
    ∃ q : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N,
      IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ q ∧ Injective q ∧
        (∀ x, q (halfLineMk 0, x) = (halfLineMk 0, x)) ∧
          (∀ p, halfLineCoord (q p).1 < δ (q p).2) ∧
            ∀ T, IsClosed (q '' {p | halfLineCoord p.1 ≤ T}) := by
  let q : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N := fun p =>
    (halfLineMk (δ p.2 * (halfLineCoord p.1 / (1 + halfLineCoord p.1))), p.2)
  let g : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N := fun p =>
    (halfLineMk (halfLineCoord p.1 / (δ p.2 - halfLineCoord p.1)), p.2)
  have hpos (p : EuclideanHalfSpace 1 × N) : 0 < 1 + halfLineCoord p.1 :=
    add_pos_of_pos_of_nonneg one_pos (halfLineCoord_nonneg _)
  have hq (p) : halfLineCoord (q p).1 = δ p.2 * (halfLineCoord p.1 / (1 + halfLineCoord p.1)) :=
    halfLineCoord_mk_of_nonneg (mul_nonneg (h0 _).le
      (div_nonneg (halfLineCoord_nonneg _) (hpos p).le))
  have hlt (p) : halfLineCoord (q p).1 < δ (q p).2 := by
    rw [hq]
    exact mul_lt_of_lt_one_right (h0 _) ((div_lt_one (hpos p)).2 (lt_one_add _))
  have hg (p) (hp : halfLineCoord p.1 < δ p.2) :
      halfLineCoord (g p).1 = halfLineCoord p.1 / (δ p.2 - halfLineCoord p.1) :=
    halfLineCoord_mk_of_nonneg (div_nonneg (halfLineCoord_nonneg _) (sub_pos.2 hp).le)
  have hgq (p) : g (q p) = p := by
    refine Prod.ext (halfLine_ext ?_) rfl
    rw [hg _ (hlt p), hq]
    have := (hpos p).ne'
    have := (h0 p.2).ne'
    change _ / (δ p.2 - _) = _
    have : δ p.2 - δ p.2 * (halfLineCoord p.1 / (1 + halfLineCoord p.1)) =
      δ p.2 / (1 + halfLineCoord p.1) := by field_simp; ring
    rw [this]
    field_simp
  have hqg (p) (hp : halfLineCoord p.1 < δ p.2) : q (g p) = p := by
    refine Prod.ext (halfLine_ext ?_) rfl
    rw [hq, hg _ hp]
    change δ p.2 * _ = _
    have := (sub_pos.2 hp).ne'
    have := (h0 p.2).ne'
    have : 1 + halfLineCoord p.1 / (δ p.2 - halfLineCoord p.1) =
      δ p.2 / (δ p.2 - halfLineCoord p.1) := by field_simp; ring
    rw [this]
    field_simp
  have hc : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞ fun p : EuclideanHalfSpace 1 × N =>
    halfLineCoord p.1 := contMDiff_halfLineCoord.comp contMDiff_fst
  have hδ2 : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞ fun p : EuclideanHalfSpace 1 × N => δ p.2 :=
    hδ.comp contMDiff_snd
  have hqs : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ q := by
    refine (contMDiff_iff_halfLineCoord_comp.2 ?_).prodMk contMDiff_snd
    exact (hδ2.mul (hc.div₀ (contMDiff_const.add hc) fun p => (hpos p).ne')).congr hq
  have hgs : ContMDiffOn ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g {p | halfLineCoord p.1 < δ p.2} := by
    refine (contMDiffOn_iff_halfLineCoord_comp.2 ?_).prodMk contMDiff_snd.contMDiffOn
    exact (hc.contMDiffOn.div₀ (hδ2.sub hc).contMDiffOn fun p hp => (sub_pos.2 hp).ne').congr hg
  let Φ : PartialDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N)
      (EuclideanHalfSpace 1 × N) ∞ :=
    { toFun := q
      invFun := g
      source := univ
      target := {p | halfLineCoord p.1 < δ p.2}
      map_source' := fun p _ => hlt p
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => hgq p
      right_inv' := fun p hp => hqg p hp
      open_source := isOpen_univ
      open_target := isOpen_lt hc.continuous hδ2.continuous
      contMDiffOn_toFun := hqs.contMDiffOn
      contMDiffOn_invFun := hgs }
  refine ⟨q, fun p => ⟨Φ, mem_univ _, fun _ _ => rfl⟩, LeftInverse.injective hgq, fun x =>
    Prod.ext (halfLine_ext ?_) rfl, hlt, fun T => ?_⟩
  · rw [hq]
    simp
  · have h : q '' {p | halfLineCoord p.1 ≤ T} =
        {p | halfLineCoord p.1 * (1 + T) ≤ δ p.2 * T} ∩ {p | 0 ≤ T} := by
      ext p
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨?_, (halfLineCoord_nonneg _).trans hp⟩
        change halfLineCoord (q p).1 * (1 + T) ≤ δ p.2 * T
        rw [hq, mul_assoc, div_mul_eq_mul_div]
        refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (hpos p)).2 ?_) (h0 _).le
        linarith [show halfLineCoord p.1 ≤ T from hp]
      · rintro ⟨hp, hT⟩
        have hp' : halfLineCoord p.1 * (1 + T) ≤ δ p.2 * T := hp
        have hT' : 0 ≤ T := hT
        have hpδ : halfLineCoord p.1 < δ p.2 :=
          lt_of_mul_lt_mul_right (by linarith [h0 p.2]) (by linarith : 0 ≤ 1 + T)
        refine ⟨g p, ?_, hqg p hpδ⟩
        rw [mem_ofPred_eq, hg p hpδ, div_le_iff₀ (sub_pos.2 hpδ)]
        linarith
    rw [h]
    exact (isClosed_le (hc.continuous.mul continuous_const)
      (hδ2.continuous.mul continuous_const)).inter isClosed_const

variable (J) in
/-- A neighbourhood of the bottom of a half-open cylinder contains the part below some positive
smooth function. -/
theorem exists_contMDiff_pos_forall_lt_mem [FiniteDimensional ℝ E] [IsManifold J ∞ N] [T2Space N]
    [SigmaCompactSpace N] {S : Set (EuclideanHalfSpace 1 × N)} (hS : IsOpen S)
    (h : ∀ x, (halfLineMk 0, x) ∈ S) :
    ∃ δ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ δ ∧ (∀ x, 0 < δ x) ∧
      ∀ p, halfLineCoord p.1 < δ p.2 → p ∈ S := by
  obtain ⟨δ, hδ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const J (n := ⊤)
    (t := fun x => {d : ℝ | 0 < d ∧ ∀ t, halfLineCoord t < d → (t, x) ∈ S})
    (fun x => OrdConnected.convex ⟨fun a ha b hb d hd =>
      ⟨ha.1.trans_le hd.1, fun t ht => hb.2 t (ht.trans_le hd.2)⟩⟩) fun x => by
      obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hS.mem_nhds (h x))
      obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset isOpen_interior
        (mem_interior_iff_mem_nhds.2 hu)
      refine ⟨ε, ?_⟩
      filter_upwards [hv] with y hy
      exact ⟨hε, fun t ht => huv ⟨interior_subset (hεu t ht), hy⟩⟩
  exact ⟨δ, δ.contMDiff, fun x => (hδ x).1, fun p hp => (hδ p.2).2 p.1 hp⟩

end Squeeze

variable {m : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- **The inverse function theorem at the boundary**, for maps to a half-open cylinder: a height and
a retraction onto the boundary are coordinates near the boundary. -/
theorem isLocalDiffeomorphAt_height_retraction {τ : W → ℝ}
    (hτ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ τ) (h0 : ∀ y, 0 ≤ τ y)
    (hb : ∀ y, τ y = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint y)
    (hd : ∀ y, (𝓡∂ (m + 1)).IsBoundaryPoint y → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) τ y ≠ 0)
    {U : Set W} (hU : IsOpen U) {r : W → N} (hr : ContMDiffOn (𝓡∂ (m + 1)) (𝓡 m) ∞ r U)
    {j : N → W} (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j)
    (hjb : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint (j x)) (hjU : ∀ x, j x ∈ U) (hrj : ∀ x, r (j x) = x)
    (x : N) : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (fun y => (halfLineMk (τ y), r y)) (j x) := by
  set G : W → EuclideanHalfSpace 1 × N := fun y => (halfLineMk (τ y), r y)
  have hrx : MDifferentiableAt (𝓡∂ (m + 1)) (𝓡 m) r (j x) :=
    (hr.contMDiffAt (hU.mem_nhds (hjU x))).mdifferentiableAt (by simp)
  have hτx : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) τ (j x) := hτ.mdifferentiableAt (by simp)
  have hjx : MDifferentiableAt (𝓡 m) (𝓡∂ (m + 1)) j x := hj.mdifferentiableAt (by simp)
  have hGU : ContMDiffOn (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ G U :=
    (contMDiff_halfLineMk_comp hτ h0).contMDiffOn.prodMk hr
  have hGx : MDifferentiableAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) G (j x) :=
    (hGU.contMDiffAt (hU.mem_nhds (hjU x))).mdifferentiableAt (by simp)
  -- the differential of the height vanishes on the boundary only
  let A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x
  let B : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    mfderiv (𝓡∂ (m + 1)) (𝓡 m) r (j x)
  let L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) τ (j x)
  have hBA : B.comp A = .id ℝ _ := by
    have h := mfderiv_comp x hrx hjx
    rw [show r ∘ j = id from funext hrj, mfderiv_id] at h
    exact h.symm
  have hLA : L.comp A = 0 := by
    have h := mfderiv_comp x hτx hjx
    rw [show τ ∘ j = fun _ => 0 from funext fun x => (hb _).2 (hjb x), mfderiv_const] at h
    exact h.symm
  have hker (v) (hv : L v = 0) (hv' : B v = 0) : v = 0 := by
    have hA : Injective A := LeftInverse.injective (g := B) fun u => congr($hBA u)
    have h : A.toLinearMap.range = L.toLinearMap.ker := by
      refine Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_ker_iff.2 congr(($hLA).1)) ?_
      have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := L.toLinearMap)
        fun h => hd _ (hjb x) (ContinuousLinearMap.coe_injective h)
      rw [LinearMap.finrank_range_of_inj hA]
      simp only [finrank_euclideanSpace_fin] at h1 ⊢
      omega
    obtain ⟨u, rfl⟩ : v ∈ A.toLinearMap.range := h ▸ hv
    rw [show u = 0 from (congr($hBA u) : B (A u) = u).symm.trans hv', map_zero]
  let T : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) :=
    mfderiv (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) G (j x)
  have hinj : Injective T := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hker v ?_ ?_
    · have h := mfderiv_comp (j x) (((contMDiff_halfLineCoord (n := ∞)).comp
        contMDiff_fst).mdifferentiableAt (by simp) : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ)
          (halfLineCoord ∘ Prod.fst) (G (j x))) hGx
      rw [show (halfLineCoord ∘ Prod.fst) ∘ G = τ from funext fun y => by simp [G, h0]] at h
      exact (congr($h v)).trans ((congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ)
          (halfLineCoord ∘ Prod.fst) (G (j x))) hv).trans (ContinuousLinearMap.map_zero _))
    · have h := mfderiv_comp (j x) (mdifferentiableAt_snd (x := G (j x))) hGx
      exact (congr($h v)).trans ((congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡 m)
          Prod.snd (G (j x))) hv).trans (ContinuousLinearMap.map_zero _))
  have hbij : Bijective T := ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := T.toLinearMap) (by simp [add_comm])).1 hinj⟩
  -- the map on the open set, charted over the half-space
  let V : TopologicalSpace.Opens W := ⟨U, hU⟩
  let D := ProdOverHalfSpace.diffeomorph m (EuclideanHalfSpace 1 × N) ∞
  let v : V := ⟨j x, hjU x⟩
  have hv : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (Subtype.val : V → W) v :=
    isLocalDiffeomorph_subtype_val V v
  have hf : ContMDiff (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ (G ∘ (Subtype.val : V → W)) :=
    fun y => (hGU.contMDiffAt (hU.mem_nhds y.2)).comp y contMDiff_subtype_val.contMDiffAt
  have hDf : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (D ∘ G ∘ (Subtype.val : V → W))
      v := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary (D.contMDiff.comp hf)
      (bijective_mfderiv_comp_diffeomorph (by simp) D (hf.mdifferentiableAt (by simp)) ?_) ?_
    · rw [mfderiv_comp v hGx (hv.mdifferentiableAt (by simp))]
      exact hbij.comp (hv.mfderivToContinuousLinearEquiv (by simp)).bijective
    · refine Eventually.of_forall fun y hy => ?_
      rw [← (isLocalDiffeomorph_subtype_val V).preimage_boundary (by simp : (∞ : WithTop ℕ∞) ≠ 0)]
        at hy
      rw [← D.image_boundary (by simp), ModelWithCorners.boundary_of_boundaryless_right]
      refine mem_image_of_mem _ ⟨(mem_boundary_euclideanHalfSpace_iff _).2 ?_, mem_univ _⟩
      exact (halfLineCoord_mk _).trans (by rw [(hb y).2 hy, max_self])
  exact isLocalDiffeomorphAt_of_comp_right (j := (Subtype.val : V → W)) (w := v) hv
    (isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _ hDf
      (D.symm.isLocalDiffeomorph _)) (by simp [comp_def]))

/-- The collar, for Euclidean charts of the boundary. -/
private theorem exists_collar_of_sigmaCompact_aux {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N] [T2Space W]
    [SigmaCompactSpace W] {j : N → W} (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j)
    (hje : IsEmbedding j) (hjd : ∀ x, Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x))
    (hjb : range j = (𝓡∂ (m + 1)).boundary W) :
    ∃ c : EuclideanHalfSpace 1 × N → W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Injective c ∧
        (∀ x, c (halfLineMk 0, x) = j x) ∧ ∀ T, IsClosed (c '' {p | halfLineCoord p.1 ≤ T}) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨fun p => isEmptyElim p.2, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2,
      fun x => isEmptyElim x, fun T => by
        rw [Set.eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 × N | halfLineCoord p.1 ≤ T}]
        simp⟩
  have : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (m + 1))
  have : LocallyCompactSpace (EuclideanHalfSpace 1) := (𝓡∂ 1).locallyCompactSpace
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (𝓡 m)
  have hjc : IsClosedEmbedding j :=
    ⟨hje, hjb ▸ ModelWithCorners.isClosed_boundary (n := ∞) (by simp)⟩
  have : T2Space N := hje.t2Space
  have : SigmaCompactSpace N := hjc.sigmaCompactSpace
  have : Nonempty W := hN.map j
  have hjb' (x) : (𝓡∂ (m + 1)).IsBoundaryPoint (j x) := hjb.le (mem_range_self x)
  -- a height and a retraction onto the boundary
  obtain ⟨τ, hτ, hτ0, hτb, hτd⟩ := exists_height_isBoundaryPoint (n := m) (M := W)
  obtain ⟨K, ι, hι, hιc, hιd⟩ :=
    Checks.WhitneyEmbedding.exists_embedding_euclidean_of_sigmaCompact (𝓡∂ (m + 1)) W
  obtain ⟨O, ρ, hO, hρ, hιO, hρι⟩ := BareCurves.exists_retraction_of_isEmbeddedSubmanifold
    (w := ι ∘ j) (E := EuclideanSpace ℝ (Fin m)) ⟨hιc.isEmbedding.comp hje, hι.comp hj, fun x => by
      rw [mfderiv_comp x (hι.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
      exact (hιd (j x)).comp (hjd x)⟩
  let r : W → N := ρ ∘ ι
  have hrj (x) : r (j x) = x := hρι x
  have hU : IsOpen (ι ⁻¹' O) := hO.preimage hι.continuous
  have hr : ContMDiffOn (𝓡∂ (m + 1)) (𝓡 m) ∞ r (ι ⁻¹' O) :=
    hρ.comp hι.contMDiffOn subset_rfl
  let G : W → EuclideanHalfSpace 1 × N := fun y => (halfLineMk (τ y), r y)
  have hG (x) : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ G (j x) :=
    isLocalDiffeomorphAt_height_retraction hτ hτ0 hτb hτd hU hr hj hjb' hιO hrj x
  have hGj (x) : G (j x) = (halfLineMk 0, x) :=
    Prod.ext (congrArg halfLineMk ((hτb _).2 (hjb' x))) (hrj x)
  -- a closed neighbourhood of the boundary on which these coordinates are proper
  obtain ⟨p, hp, hpc⟩ := exists_contMDiff_isCompact_preimage_Iic (𝓡∂ (m + 1)) W
  have hV : IsOpen (ι ⁻¹' O ∩ {y | p y - p (j (r y)) < 1}) :=
    (hp.continuous.continuousOn.sub (hp.continuous.comp_continuousOn
      (hj.continuous.comp_continuousOn hr.continuousOn))).isOpen_inter_preimage hU isOpen_Iio
  obtain ⟨u, hu, hju, huV⟩ := normal_exists_closure_subset hjc.isClosed_range hV (by
    rintro _ ⟨x, rfl⟩
    refine ⟨hιO x, ?_⟩
    simp [hrj])
  have hGc : ContinuousOn G (closure u) :=
    (((contMDiff_halfLineMk_comp hτ hτ0).continuous.continuousOn).prodMk
      hr.continuousOn).mono fun y hy => (huV hy).1
  have hGp : IsClosedMap ((closure u).domRestrict G) := by
    refine (isProperMap_iff_isCompact_preimage.2 ⟨hGc.domRestrict, fun C hC => ?_⟩).isClosedMap
    obtain ⟨b, hb⟩ := ((hC.image continuous_snd).image (hp.continuous.comp hj.continuous)).bddAbove
    refine (isClosed_closure.isClosedEmbedding_subtypeVal.isCompact_preimage
      (hpc (b + 1))).of_isClosed_subset (hC.isClosed.preimage hGc.domRestrict) fun y hy => ?_
    have h1 : p (j (r y)) ≤ b := hb (mem_image_of_mem _ (mem_image_of_mem Prod.snd hy))
    have h2 : p y - p (j (r y)) < 1 := (huV y.2).2
    exact (by linarith : p y ≤ b + 1)
  obtain ⟨S, hS, hjS, hSF, hinj, hloc⟩ := exists_isOpen_isLocalDiffeomorphAt_invFunOn hGp
    (A := range j) (hju.trans (hu.subset_interior_iff.2 subset_closure))
      (by rintro _ ⟨x, rfl⟩; exact hG x) (by
        rintro _ ⟨x, rfl⟩ y - hyx
        rw [hGj] at hyx
        have h1 : max (τ y) 0 = 0 := (halfLineCoord_mk _).symm.trans
          ((congrArg halfLineCoord (Prod.ext_iff.1 hyx).1).trans (by simp))
        obtain ⟨x', rfl⟩ : y ∈ range j := hjb.ge ((hτb y).1 (by rwa [max_eq_left (hτ0 y)] at h1))
        rw [hGj] at hyx
        exact congrArg j (Prod.ext_iff.1 hyx).2)
  have hS0 (x) : (halfLineMk 0, x) ∈ S := hGj x ▸ hjS (mem_image_of_mem G (mem_range_self x))
  obtain ⟨δ, hδ, hδ0, hδS⟩ := exists_contMDiff_pos_forall_lt_mem (𝓡 m) hS hS0
  obtain ⟨q, hq, hqi, hq0, hqδ, hqc⟩ := exists_squeeze_of_pos hδ hδ0
  have hGq (z) : invFunOn G (closure u) (q z) ∈ closure u ∧
      G (invFunOn G (closure u) (q z)) = q z :=
    invFunOn_pos (hSF (hδS _ (hqδ z)))
  have hinv (y) (hy : y ∈ closure u) (hyS : G y ∈ S) : invFunOn G (closure u) (G y) = y := by
    have h := invFunOn_pos (s := closure u) (f := G) ⟨y, hy, rfl⟩
    exact hinj ⟨h.1, by rwa [mem_preimage, h.2]⟩ ⟨hy, hyS⟩ h.2
  refine ⟨invFunOn G (closure u) ∘ q, fun z => IsLocalDiffeomorphAt.comp _ _ (hq z)
    (hloc _ (hδS _ (hqδ z))), fun z w h => hqi ?_, fun x => ?_, fun T => ?_⟩
  · rw [← (hGq z).2, ← (hGq w).2]
    exact congrArg G h
  · rw [comp_apply, hq0, ← hGj, hinv (j x) (subset_closure (hju (mem_range_self x)))]
    exact hGj x ▸ hS0 x
  · convert hGc.preimage_isClosed_of_isClosed isClosed_closure (hqc T) using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(hGq z).1, z, hz, (hGq z).2.symm⟩
    · rintro ⟨hy, z, hz, hzy⟩
      refine ⟨z, hz, ?_⟩
      rw [comp_apply, hzy]
      exact hinv y hy (hzy ▸ hδS _ (hqδ z))

/-- **The smooth collar.**  A smooth embedding of a manifold onto the boundary of a σ-compact
manifold, with injective differentials, extends to an embedding of the half-open cylinder as an open
set, under which every bounded part `[0, T] × N` of the cylinder is closed. -/
theorem exists_collar_of_sigmaCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] (hE : finrank ℝ E = m) {N : Type} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space W] [SigmaCompactSpace W] {j : N → W}
    (hj : ContMDiff I (𝓡∂ (m + 1)) ∞ j) (hje : IsEmbedding j)
    (hjd : ∀ x, Injective (mfderiv I (𝓡∂ (m + 1)) j x))
    (hjb : range j = (𝓡∂ (m + 1)).boundary W) :
    ∃ c : EuclideanHalfSpace 1 × N → W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod I) (𝓡∂ (m + 1)) ∞ c ∧ Injective c ∧
        (∀ x, c (halfLineMk 0, x) = j x) ∧ ∀ T, IsClosed (c '' {p | halfLineCoord p.1 ≤ T}) := by
  obtain ⟨N', _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_euclideanSpace I hE ∞ N
  obtain ⟨c, hc, hci, hc0, hcT⟩ := exists_collar_of_sigmaCompact_aux (hj.comp Φ.symm.contMDiff)
    (hje.comp Φ.symm.toHomeomorph.isEmbedding) (fun x => by
      rw [mfderiv_comp x (hj.mdifferentiableAt (by simp))
        (Φ.symm.contMDiff.mdifferentiableAt (by simp))]
      exact (hjd _).comp (Φ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective)
    ((Φ.symm.surjective.range_comp j).trans hjb)
  refine ⟨c ∘ Prod.map id Φ, fun p => IsLocalDiffeomorphAt.comp _ _
    (((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph.prodMap Φ.isLocalDiffeomorph) p) (hc _),
    hci.comp (injective_id.prodMap Φ.injective),
    fun x => (hc0 _).trans (congrArg j (Φ.symm_apply_apply x)), fun T => ?_⟩
  convert hcT T using 1
  rw [image_comp]
  congr 1
  ext p
  exact ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun hp => ⟨(p.1, Φ.symm p.2), hp,
    Prod.ext rfl (Φ.apply_symm_apply p.2)⟩⟩

end Manifold
