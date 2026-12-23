/-
The data from which the band of a plumbing is built along a smooth path of curves.
-/
import Canon.Lemmas.Bordism.GlueingHomeomorph
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommSeams
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Frame
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Profile

/-!
# Band data

Along a smooth path of curves adapted to a glueing the band needs discs of one radius at the two
points, frames in which the polar coordinates of the glueing are those of the plane, and
diffeomorphisms of the discs which make the coordinates linear in the frames near the points.

## Main definitions

* `FarTopology.ConformalBlocks.BandData`: these data, with `band` and `exterior`, the two parts
  of the glued surface.

## Main results

* `FarTopology.ConformalBlocks.isOpen_preimage_collapse`: open sets pulled back by the collapse.
* `FarTopology.ConformalBlocks.exists_bandData`: the data exist for all small radii.
-/

noncomputable section

open BordismB BordismB.MarkedSurface Set Filter Metric Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Open sets of time and point which meet `p` and `q` at the same times pull back to open
sets** along the collapse. -/
theorem isOpen_preimage_collapse (G : S.Glueing p q g S') {T : Set (ℝ × S.surface.carrier)}
    (hT : IsOpen T)
    (hpq : ∀ s, (s, (p : S.surface.carrier)) ∈ T ↔ (s, (q : S.surface.carrier)) ∈ T) :
    IsOpen {a : ℝ × S'.surface.carrier | (a.1, G.collapse a.2) ∈ T} := by
  refine isOpen_iff_mem_nhds.2 fun ⟨s, y⟩ hy => ?_
  by_cases hseam : y ∈ range G.seam
  · have hp' : G.collapse y = p := (G.mem_range_seam_iff y).1 hseam
    have hsp : (s, (p : S.surface.carrier)) ∈ T := hp' ▸ hy
    obtain ⟨J₁, hJ₁, U₁, hU₁, h₁⟩ := mem_nhds_prod_iff.1 (hT.mem_nhds hsp)
    obtain ⟨J₂, hJ₂, U₂, hU₂, h₂⟩ := mem_nhds_prod_iff.1 (hT.mem_nhds ((hpq s).1 hsp))
    obtain ⟨U₁', h₁', ho₁, hm₁⟩ := _root_.mem_nhds_iff.1 hU₁
    obtain ⟨U₂', h₂', ho₂, hm₂⟩ := _root_.mem_nhds_iff.1 hU₂
    have hquot : Topology.IsQuotientMap (pinchMap (p : S.surface.carrier) q) :=
      isQuotientMap_quotient_mk'
    have hsat : (pinchMap (p : S.surface.carrier) q) ⁻¹'
        (pinchMap (p : S.surface.carrier) q '' (U₁' ∪ U₂')) = U₁' ∪ U₂' := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro x ⟨z, hz, hzx⟩
      rcases (pinchMap_eq_iff _ _ _ _).1 hzx with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hz
      · exact Or.inr hm₂
      · exact Or.inl hm₁
    have hopen : IsOpen (G.collapse ⁻¹' (U₁' ∪ U₂')) := by
      rw [← hsat, ← preimage_comp]
      refine IsOpen.preimage G.continuous_pinch (hquot.isOpen_preimage.1 ?_)
      rw [hsat]
      exact ho₁.union ho₂
    filter_upwards [prod_mem_nhds (inter_mem hJ₁ hJ₂)
      (hopen.mem_nhds (show y ∈ G.collapse ⁻¹' (U₁' ∪ U₂') by
        rw [mem_preimage, hp']; exact Or.inl hm₁))] with a ha
    rcases ha.2 with h | h
    · exact h₁ ⟨ha.1.1, h₁' h⟩
    · exact h₂ ⟨ha.1.2, h₂' h⟩
  · have hc : ContinuousAt (fun a : ℝ × S'.surface.carrier => (a.1, G.collapse a.2)) (s, y) :=
      continuous_fst.continuousAt.prodMk
        ((G.contMDiffAt_collapse hseam).continuousAt.comp continuous_snd.continuousAt)
    exact hc.preimage_mem_nhds (hT.mem_nhds hy)

/-- The scale of the coordinate at `q` against that at `p` in two frames. -/
def frameScale (c : PointedCurve S m) (p q : S.points)
    (P Q : EuclideanSpace ℝ (Fin 2) → S.surface.carrier) : ℝ :=
  ‖c.frameDifferential (Sum.inl q) Q (polar 1 0)‖ / ‖c.frameDifferential (Sum.inl p) P (polar 1 0)‖

/-- The data of the band of the plumbings of the curves `c s`, `s` in the set of times. -/
structure BandData (G : S.Glueing p q g S') (c : ℝ → PointedCurve S m) where
  /-- The times. -/
  times : Set ℝ
  /-- The radius of plumbing. -/
  δ : ℝ
  /-- The radius within which the coordinates are linear. -/
  κ : ℝ
  /-- The width of the polar strip. -/
  width : ℝ
  /-- The radius of the discs. -/
  radius : ℝ
  /-- The frame at `p`. -/
  P : EuclideanSpace ℝ (Fin 2) → S.surface.carrier
  /-- The frame at `q`. -/
  Q : EuclideanSpace ℝ (Fin 2) → S.surface.carrier
  /-- The differential of the frame at `p`. -/
  A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) (p : S.surface.carrier)
  /-- The polar coordinates across the seam. -/
  Ψ : ℝ × ℝ → S'.surface.carrier
  /-- The set around `p`. -/
  Vp : Set S.surface.carrier
  /-- The set around `q`. -/
  Vq : Set S.surface.carrier
  /-- The diffeomorphisms of the discs at `p`. -/
  Np : ℝ → ℂ → ℂ
  /-- The diffeomorphisms of the discs at `q`. -/
  Nq : ℝ → ℂ → ℂ
  /-- The radius is positive. -/
  δ_pos : 0 < δ
  /-- The radius is less than that of the discs. -/
  δ_lt : δ < radius
  /-- The inner radius is positive. -/
  κ_pos : 0 < κ
  /-- The inner radius is a quarter of the radius at most. -/
  four_κ_le : 4 * κ ≤ δ
  /-- The width is positive. -/
  width_pos : 0 < width
  /-- So it is after scaling. -/
  four_κ_scale_le : ∀ s ∈ times, 4 * κ * frameScale (c s) p q P Q ≤ δ
  /-- The scales are positive. -/
  scale_pos : ∀ s ∈ times, 0 < frameScale (c s) p q P Q
  /-- The discs at `p`. -/
  discp : PointedCurve.IsDiscFamily c (Sum.inl p) times Vp radius
  /-- The discs at `q`. -/
  discq : PointedCurve.IsDiscFamily c (Sum.inl q) times Vq radius
  /-- The two sets are disjoint. -/
  disjoint_sets : Disjoint Vp Vq
  /-- They hold no other point. -/
  point_notMem : ∀ s ∈ times, ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → (c s).point i ∉ Vp ∪ Vq
  /-- The frame at `p` is smooth. -/
  contMDiff_P : ContMDiff (𝓡 2) (𝓡 2) ∞ P
  /-- The frame at `q` is smooth. -/
  contMDiff_Q : ContMDiff (𝓡 2) (𝓡 2) ∞ Q
  /-- The frame at `p` is centred there. -/
  P_zero : P 0 = p
  /-- The frame at `q` is centred there. -/
  Q_zero : Q 0 = q
  /-- `A` is the differential of the frame at `p`. -/
  A_eq : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v
  /-- In the frames the coordinates at `q` are conjugate to those at `p`, up to the scale. -/
  conj_eq : ∀ s ∈ times, ∀ θ, (c s).frameDifferential (Sum.inl q) Q (polar 1 (-θ)) =
    frameScale (c s) p q P Q * conj ((c s).frameDifferential (Sum.inl p) P (polar 1 θ))
  /-- The polar map is a local diffeomorphism on the seam. -/
  isLocalDiffeomorphAt : ∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ (0, θ)
  /-- The polar map on the seam. -/
  Ψ_zero : ∀ θ, Ψ (0, θ) = G.seam (Module.Ray.map A (planeRay θ))
  /-- The collapse on the side of `p`. -/
  collapse_pos : ∀ r θ, 0 < r → r < width → G.collapse (Ψ (r, θ)) = P (polar r θ)
  /-- The collapse on the side of `q`. -/
  collapse_neg : ∀ r θ, -width < r → r < 0 → G.collapse (Ψ (r, θ)) = Q (polar (-r) (-θ))
  /-- The diffeomorphisms at `p` vary smoothly. -/
  contDiffOn_Np : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => Np a.1 a.2) (times ×ˢ univ)
  /-- The diffeomorphisms at `q` vary smoothly. -/
  contDiffOn_Nq : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => Nq a.1 a.2) (times ×ˢ univ)
  /-- They linearise the coordinates at `p` near the origin and are the identity further out. -/
  specp : ∀ s ∈ times, Function.Bijective (Np s) ∧ (∀ z, 0 < (fderiv ℝ (Np s) z).det) ∧
    (∀ z, ‖Np s z - z‖ ≤ ‖z‖ / 2) ∧ (∀ z, 2 * κ ≤ ‖z‖ → Np s z = z) ∧
    ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ < width → P x ∈ Vp ∧
      (c s).coord (Sum.inl p) (P x) ∈ ball (0 : ℂ) radius ∧
      ‖(c s).frameDifferential (Sum.inl p) P x‖ ≤ κ ∧
      Np s ((c s).coord (Sum.inl p) (P x)) = (c s).frameDifferential (Sum.inl p) P x
  /-- They linearise the coordinates at `q` near the origin and are the identity further out. -/
  specq : ∀ s ∈ times, Function.Bijective (Nq s) ∧ (∀ z, 0 < (fderiv ℝ (Nq s) z).det) ∧
    (∀ z, ‖Nq s z - z‖ ≤ ‖z‖ / 2) ∧ (∀ z, 2 * κ ≤ ‖z‖ → Nq s z = z) ∧
    ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ < width → Q x ∈ Vq ∧
      (c s).coord (Sum.inl q) (Q x) ∈ ball (0 : ℂ) radius ∧
      ‖(c s).frameDifferential (Sum.inl q) Q x‖ ≤ κ * min 1 (frameScale (c s) p q P Q) ∧
      Nq s ((c s).coord (Sum.inl q) (Q x)) = (c s).frameDifferential (Sum.inl q) Q x

namespace BandData

variable {G : S.Glueing p q g S'} {c : ℝ → PointedCurve S m} (D : BandData G c)

/-- The band at the time `s`. -/
def band (s : ℝ) : Set S'.surface.carrier :=
  G.collapse ⁻¹' ((c s).coordPreimage (Sum.inl p) (ball 0 D.δ) ∪
    (c s).coordPreimage (Sum.inl q) (ball 0 D.δ))

/-- The part of the glued surface outside the closed discs of half the radius. -/
def exterior (s : ℝ) : Set S'.surface.carrier :=
  G.collapse ⁻¹' ((c s).coordPreimage (Sum.inl p) (closedBall 0 (D.δ / 2)) ∪
    (c s).coordPreimage (Sum.inl q) (closedBall 0 (D.δ / 2)))ᶜ

/-- The point `p` is in its discs. -/
theorem left_mem (s : ℝ) {U : Set ℂ} (hU : (0 : ℂ) ∈ U) :
    (p : S.surface.carrier) ∈ (c s).coordPreimage (Sum.inl p) U := by
  rw [← (c s).point_inl p]
  exact (c s).point_mem_coordPreimage (Sum.inl p) hU

/-- The point `q` is in its discs. -/
theorem right_mem (s : ℝ) {U : Set ℂ} (hU : (0 : ℂ) ∈ U) :
    (q : S.surface.carrier) ∈ (c s).coordPreimage (Sum.inl q) U := by
  rw [← (c s).point_inl q]
  exact (c s).point_mem_coordPreimage (Sum.inl q) hU

/-- The band is open in time and point. -/
theorem isOpen_band : IsOpen {a : ℝ × S'.surface.carrier | a.1 ∈ D.times ∧ a.2 ∈ D.band a.1} := by
  have hb : ball (0 : ℂ) D.δ ⊆ ball 0 D.radius := ball_subset_ball D.δ_lt.le
  have h := isOpen_preimage_collapse G
    ((D.discp.isOpen_setOf_mem isOpen_ball hb).union (D.discq.isOpen_setOf_mem isOpen_ball hb))
    fun s => by
      constructor
      · rintro (h | h) <;> exact Or.inr ⟨h.1, right_mem s (mem_ball_self D.δ_pos)⟩
      · rintro (h | h) <;> exact Or.inl ⟨h.1, left_mem s (mem_ball_self D.δ_pos)⟩
  have e : {a : ℝ × S'.surface.carrier | a.1 ∈ D.times ∧ a.2 ∈ D.band a.1} =
      {a | (a.1, G.collapse a.2) ∈
        {a : ℝ × S.surface.carrier | a.1 ∈ D.times ∧
          a.2 ∈ (c a.1).coordPreimage (Sum.inl p) (ball 0 D.δ)} ∪
        {a : ℝ × S.surface.carrier | a.1 ∈ D.times ∧
          a.2 ∈ (c a.1).coordPreimage (Sum.inl q) (ball 0 D.δ)}} := by
    ext a
    exact ⟨fun h => h.2.imp (fun h' => ⟨h.1, h'⟩) fun h' => ⟨h.1, h'⟩,
      fun h => h.elim (fun h' => ⟨h'.1, Or.inl h'.2⟩) fun h' => ⟨h'.1, Or.inr h'.2⟩⟩
  rw [e]
  exact h

/-- The exterior is open in time and point. -/
theorem isOpen_exterior :
    IsOpen {a : ℝ × S'.surface.carrier | a.1 ∈ D.times ∧ a.2 ∈ D.exterior a.1} := by
  have hr : D.δ / 2 < D.radius := by linarith [D.δ_pos, D.δ_lt]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (D.δ / 2) := mem_closedBall_self (by linarith [D.δ_pos])
  have h := isOpen_preimage_collapse G
    ((D.discp.isOpen_setOf_notMem hr).inter (D.discq.isOpen_setOf_notMem hr)) fun s => by
      constructor
      · exact fun h => absurd (left_mem s h0) h.1.2
      · exact fun h => absurd (right_mem s h0) h.2.2
  have e : {a : ℝ × S'.surface.carrier | a.1 ∈ D.times ∧ a.2 ∈ D.exterior a.1} =
      {a | (a.1, G.collapse a.2) ∈
        {a : ℝ × S.surface.carrier | a.1 ∈ D.times ∧
          a.2 ∉ (c a.1).coordPreimage (Sum.inl p) (closedBall 0 (D.δ / 2))} ∩
        {a : ℝ × S.surface.carrier | a.1 ∈ D.times ∧
          a.2 ∉ (c a.1).coordPreimage (Sum.inl q) (closedBall 0 (D.δ / 2))}} := by
    ext a
    exact ⟨fun h => ⟨⟨h.1, fun h' => h.2 (Or.inl h')⟩, h.1, fun h' => h.2 (Or.inr h')⟩,
      fun h => ⟨h.1.1, fun h' => h'.elim h.1.2 h.2.2⟩⟩
  rw [e]
  exact h

/-- A point of the exterior is not on the seam. -/
theorem notMem_seam {s : ℝ} {y : S'.surface.carrier} (hy : y ∈ D.exterior s) :
    y ∉ range G.seam := fun h => hy (Or.inl (by
  rw [(G.mem_range_seam_iff y).1 h]
  exact left_mem s (mem_closedBall_self (by linarith [D.δ_pos]))))

/-- The band and the exterior cover the surface. -/
theorem mem_band_or_exterior (s : ℝ) (y : S'.surface.carrier) :
    y ∈ D.band s ∨ y ∈ D.exterior s := by
  have h : closedBall (0 : ℂ) (D.δ / 2) ⊆ ball 0 D.δ :=
    closedBall_subset_ball (by linarith [D.δ_pos])
  by_cases hy : y ∈ D.exterior s
  · exact Or.inr hy
  · refine Or.inl ((not_not.1 hy).imp ?_ ?_) <;> exact fun h' => ⟨h'.1, h h'.2⟩

/-- The band does not meet both discs. -/
theorem notMem_both {s : ℝ} (hs : s ∈ D.times) {x : S.surface.carrier} {U U' : Set ℂ}
    (hU : U ⊆ ball 0 D.radius) (hU' : U' ⊆ ball 0 D.radius)
    (hp : x ∈ (c s).coordPreimage (Sum.inl p) U) :
    x ∉ (c s).coordPreimage (Sum.inl q) U' := fun hq =>
  Set.disjoint_left.1 D.disjoint_sets ((D.discp.mem_coordPreimage_iff hs hU x).1 hp).1
    ((D.discq.mem_coordPreimage_iff hs hU' x).1 hq).1

/-- The radius is a radius of plumbing. -/
theorem isPlumbingRadius {s : ℝ} (hs : s ∈ D.times) : (c s).IsPlumbingRadius p q D.δ := by
  have hsub : closedBall (0 : ℂ) D.δ ⊆ ball 0 D.radius := closedBall_subset_ball D.δ_lt
  refine ⟨D.δ_pos, hsub.trans (D.discp.ball_subset s hs), hsub.trans (D.discq.ball_subset s hs),
    Set.disjoint_left.2 fun x hp => D.notMem_both hs hsub hsub hp, fun i hip hiq hi => ?_⟩
  exact D.point_notMem s hs i hip hiq (hi.imp
    (fun h => ((D.discp.mem_coordPreimage_iff hs hsub _).1 h).1)
    fun h => ((D.discq.mem_coordPreimage_iff hs hsub _).1 h).1)

end BandData

/-- **Adapted coordinates are conjugate in the frames** of a glueing, up to a positive factor. -/
theorem conj_eq_of_isAdapted {c : PointedCurve S m} (hc : c.IsAdapted g)
    {P Q : EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    {A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) (p : S.surface.carrier)}
    {B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) (q : S.surface.carrier)}
    (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P) (hP0 : P 0 = p)
    (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v)
    (hQ : ContMDiff (𝓡 2) (𝓡 2) ∞ Q) (hQ0 : Q 0 = q)
    (hB : ∀ v, B v = mfderiv (𝓡 2) (𝓡 2) Q 0 v)
    (hgc : ∀ θ, g (Module.Ray.map A (planeRay θ)) = Module.Ray.map B (planeRay (-θ))) (θ : ℝ) :
    c.frameDifferential (Sum.inl q) Q (polar 1 (-θ)) =
      frameScale c p q P Q * conj (c.frameDifferential (Sum.inl p) P (polar 1 θ)) := by
  have hp : (p : S.surface.carrier) ∈ c.coordDomain (Sum.inl p) := by
    rw [← c.point_inl p]
    exact (c.insertion.2 (Sum.inl p)).2.1
  have hq : (q : S.surface.carrier) ∈ c.coordDomain (Sum.inl q) := by
    rw [← c.point_inl q]
    exact (c.insertion.2 (Sum.inl q)).2.1
  let L := c.frameDifferential (Sum.inl p) P
  let M := c.frameDifferential (Sum.inl q) Q
  let R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => !₂[x 0, -x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a x => by ext i; fin_cases i <;> simp }
  have hR : ∀ φ, R (polar 1 φ) = polar 1 (-φ) := fun φ => by
    ext i
    fin_cases i <;> simp [R, MarkedSurface.polar]
  have hL : Function.Bijective L := by
    refine c.bijective_frameDifferential hP ?_ (by rwa [hP0])
    rw [show (mfderiv (𝓡 2) (𝓡 2) P 0 : _ → _) = A from funext fun v => (hA v).symm]
    exact A.bijective
  obtain ⟨a, ha, hM⟩ := exists_eq_mul_conj L.toLinearMap (M.toLinearMap.comp R) hL fun x hx => by
    obtain ⟨φ, hφ⟩ := exists_planeRay_eq (rayOfNeZero ℝ x hx)
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := ((ray_eq_iff _ _).1 hφ).exists_pos (polar_one_ne_zero φ) hx
    obtain ⟨r, hr', he⟩ := hc _ (A.map_ne_zero_iff.2 (polar_one_ne_zero φ)) _
      (B.map_ne_zero_iff.2 (polar_one_ne_zero (-φ))) (hgc φ)
    rw [hA, hB, ← c.frameDifferential_apply hP hP0 hp, ← c.frameDifferential_apply hQ hQ0 hq] at he
    have hx' : x = (r₁ / r₂) • polar 1 φ := by
      rw [div_eq_inv_mul, mul_smul, hr, inv_smul_smul₀ hr₂.ne']
    refine ⟨(r₁ / r₂) ^ 2 * r, by positivity, ?_⟩
    show L x * M (R x) = _
    rw [hx', map_smul, map_smul, map_smul, hR, Complex.real_smul, Complex.real_smul]
    calc (↑(r₁ / r₂) * L (polar 1 φ)) * (↑(r₁ / r₂) * M (polar 1 (-φ)))
        = (↑(r₁ / r₂) : ℂ) ^ 2 * (L (polar 1 φ) * M (polar 1 (-φ))) := by ring
      _ = _ := by rw [he]; push_cast; ring
  have h : ∀ φ, M (polar 1 (-φ)) = a * conj (L (polar 1 φ)) := fun φ => by
    simpa [hR] using hM (polar 1 φ)
  have ha' : frameScale c p q P Q = a := by
    have h0 := h 0
    rw [neg_zero] at h0
    have hne : L (polar 1 0) ≠ 0 :=
      fun h => polar_one_ne_zero 0 (hL.1 (h.trans (map_zero _).symm))
    show ‖M (polar 1 0)‖ / ‖L (polar 1 0)‖ = a
    rw [h0, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg ha.le,
      mul_div_assoc, div_self (norm_ne_zero_iff.2 hne), mul_one]
  rw [ha']
  exact h θ

/-- **Band data exist for every small radius.** -/
theorem exists_bandData (G : S.Glueing p q g S') {c : ℝ → PointedCurve S m}
    (hc : PointedCurve.IsSmoothPath c) (ha : ∀ s, (c s).IsAdapted g) (s₀ : ℝ) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ ε > (0 : ℝ), ∃ D : BandData G c,
      D.times = Ioo (s₀ - ε) (s₀ + ε) ∧ D.δ = δ := by
  classical
  obtain ⟨P, Q, A, B, Ψ, ε₀, hε₀, hP, hP0, hA, hQ, hQ0, hB, hgc, hΨ, hΨ0, hPlaw, hQlaw⟩ :=
    G.exists_polar
  have hpq : (p : S.surface.carrier) ≠ q := fun h => G.isGlueingMap.1 (Subtype.ext h)
  obtain ⟨Up, Uq, hUpo, hUqo, hpUp, hqUq, hdisj⟩ := t2_separation hpq
  -- the other points keep away from `p` and `q`
  let others : Set (PointIndex S m) := {i | i ≠ Sum.inl p ∧ i ≠ Sum.inl q}
  let K : Set S.surface.carrier := (fun i => (c s₀).point i) '' others
  have hK : IsClosed K := ((toFinite others).image _).isClosed
  have hnot : ∀ j : S.points, j = p ∨ j = q → (j : S.surface.carrier) ∉ K := by
    rintro j hj ⟨i, hi, he⟩
    have he : (c s₀).point i = j := he
    rw [← (c s₀).point_inl j] at he
    have h := (c s₀).insertion.point_injective he
    rcases hj with rfl | rfl
    · exact hi.1 h
    · exact hi.2 h
  obtain ⟨Kn, hKno, hKn, hKnp, hKnq⟩ : ∃ Kn : Set S.surface.carrier, IsOpen Kn ∧ K ⊆ Kn ∧
      (p : S.surface.carrier) ∉ closure Kn ∧ (q : S.surface.carrier) ∉ closure Kn := by
    obtain ⟨O₁, O₂, h₁, h₂, hK₁, hpq₂, hd⟩ := SeparatedNhds.of_isCompact_isCompact
      hK.isCompact (toFinite {(p : S.surface.carrier), (q : S.surface.carrier)}).isCompact
      (Set.disjoint_right.2 (by
        rintro x (rfl | rfl)
        exacts [hnot p (Or.inl rfl), hnot q (Or.inr rfl)]))
    have hcl : closure O₁ ⊆ O₂ᶜ :=
      closure_minimal (disjoint_left.1 hd) h₂.isClosed_compl
    exact ⟨O₁, h₁, hK₁, fun h => hcl h (hpq₂ (Or.inl rfl)),
      fun h => hcl h (hpq₂ (Or.inr rfl))⟩
  have hWp : Up ∩ (closure Kn)ᶜ ∈ 𝓝 ((c s₀).point (Sum.inl p)) := by
    rw [show (c s₀).point (Sum.inl p) = p from (c s₀).point_inl p]
    exact inter_mem (hUpo.mem_nhds hpUp) (isClosed_closure.isOpen_compl.mem_nhds hKnp)
  have hWq : Uq ∩ (closure Kn)ᶜ ∈ 𝓝 ((c s₀).point (Sum.inl q)) := by
    rw [show (c s₀).point (Sum.inl q) = q from (c s₀).point_inl q]
    exact inter_mem (hUqo.mem_nhds hqUq) (isClosed_closure.isOpen_compl.mem_nhds hKnq)
  obtain ⟨εp, hεp, Vp, hVp, Rp, hDp⟩ := PointedCurve.exists_isDiscFamily hc s₀ (Sum.inl p) hWp
  obtain ⟨εq, hεq, Vq, hVq, Rq, hDq⟩ := PointedCurve.exists_isDiscFamily hc s₀ (Sum.inl q) hWq
  have hmove : ∀ᶠ s in 𝓝 s₀, ∀ i ∈ others, (c s).point i ∈ Kn :=
    (toFinite others).eventually_all.2 fun i hi =>
      (hc.contMDiff_point i).continuous.continuousAt.eventually_mem
        (hKno.mem_nhds (hKn ⟨i, hi, rfl⟩))
  -- the linearisations in the frames
  have hbP : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) P 0) := by
    rw [show (mfderiv (𝓡 2) (𝓡 2) P 0 : _ → _) = A from funext fun v => (hA v).symm]
    exact A.bijective
  have hbQ : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) Q 0) := by
    rw [show (mfderiv (𝓡 2) (𝓡 2) Q 0 : _ → _) = B from funext fun v => (hB v).symm]
    exact B.bijective
  have hPm : ∀ s ∈ Ioo (s₀ - εp) (s₀ + εp), P 0 ∈ (c s).coordDomain (Sum.inl p) := fun s hs => by
    rw [hP0, ← (c s).point_inl p]
    exact ((c s).insertion.2 (Sum.inl p)).2.1
  have hs₀p : s₀ ∈ Ioo (s₀ - εp) (s₀ + εp) := ⟨by linarith, by linarith⟩
  have hs₀q : s₀ ∈ Ioo (s₀ - εq) (s₀ + εq) := ⟨by linarith, by linarith⟩
  obtain ⟨κp, hκp, hNp⟩ := hDp.exists_linearised hP hbP hs₀p
    fun s _ => ((c s).point_inl p).trans hP0.symm
  obtain ⟨κq, hκq, hNq⟩ := hDq.exists_linearised hQ hbQ hs₀q
    fun s _ => ((c s).point_inl q).trans hQ0.symm
  -- the scale
  have hL0 : ∀ (s : ℝ) (j : S.points) (F : EuclideanSpace ℝ (Fin 2) → S.surface.carrier),
      ContMDiff (𝓡 2) (𝓡 2) ∞ F → F 0 = j → Function.Bijective (mfderiv (𝓡 2) (𝓡 2) F 0) →
      ∀ x ≠ 0, (c s).frameDifferential (Sum.inl j) F x ≠ 0 := fun s j F hF hF0 hFb x hx h0 => by
    refine hx (((c s).bijective_frameDifferential hF hFb ?_).1 (h0.trans (map_zero _).symm))
    rw [hF0, ← (c s).point_inl j]
    exact ((c s).insertion.2 (Sum.inl j)).2.1
  have hscale0 : ∀ s, 0 < frameScale (c s) p q P Q := fun s =>
    div_pos (norm_pos_iff.2 (hL0 s q Q hQ hQ0 hbQ _ (polar_one_ne_zero 0)))
      (norm_pos_iff.2 (hL0 s p P hP hP0 hbP _ (polar_one_ne_zero 0)))
  have hVp0 : P 0 ∈ Vp := by
    rw [hP0, ← (c s₀).point_inl p]
    have h := hDp.mapsTo s₀ hs₀p (mem_ball_self hDp.radius_pos)
    rwa [PointedCurve.coordInv_zero] at h
  have hVq0 : Q 0 ∈ Vq := by
    rw [hQ0, ← (c s₀).point_inl q]
    have h := hDq.mapsTo s₀ hs₀q (mem_ball_self hDq.radius_pos)
    rwa [PointedCurve.coordInv_zero] at h
  have hscalec : ContinuousAt (fun s => frameScale (c s) p q P Q) s₀ :=
    (((hDq.contDiffOn_frameDifferential hQ hVq0).continuousOn.continuousAt
      (hDq.isOpen_times.mem_nhds hs₀q)).clm_apply continuousAt_const).norm.div
    (((hDp.contDiffOn_frameDifferential hP hVp0).continuousOn.continuousAt
      (hDp.isOpen_times.mem_nhds hs₀p)).clm_apply continuousAt_const).norm
    (norm_ne_zero_iff.2 (hL0 s₀ p P hP hP0 hbP _ (polar_one_ne_zero 0)))
  set lam₀ := frameScale (c s₀) p q P Q
  refine ⟨min (min Rp Rq / 2) (min κp κq), lt_min
    (half_pos (lt_min hDp.radius_pos hDq.radius_pos))
    (lt_min hκp hκq), fun δ hδ => ?_⟩
  have hδR : δ ≤ min Rp Rq / 2 := hδ.2.trans (min_le_left _ _)
  have hRR : 0 < min Rp Rq := lt_min hDp.radius_pos hDq.radius_pos
  set κ := δ / (4 * (1 + 2 * lam₀)) with hκdef
  have hlam0 := hscale0 s₀
  have hκ : 0 < κ := div_pos hδ.1 (by positivity)
  have h4κ : 4 * κ ≤ δ := by
    rw [hκdef, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hδ.1]
  have hκle : κ ≤ δ := by linarith
  obtain ⟨εP, hεP, ρp, hρp, Np, hIp, hNps, hNp⟩ := hNp κ
    ⟨hκ, hκle.trans (hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  obtain ⟨εQ, hεQ, ρq, hρq, Nq, hIq, hNqs, hNq⟩ := hNq κ
    ⟨hκ, hκle.trans (hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  -- the width on the side of `q`, where the differential is compared with the scale
  have hqsmall : ∀ᶠ a : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 (s₀, 0),
      ‖(c a.1).frameDifferential (Sum.inl q) Q a.2‖ ≤
        κ * min 1 (frameScale (c a.1) p q P Q) := by
    have h1 : ContinuousAt (fun a : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (c a.1).frameDifferential (Sum.inl q) Q a.2) (s₀, 0) :=
      (((hDq.contDiffOn_frameDifferential hQ hVq0).continuousOn.continuousAt
        (hDq.isOpen_times.mem_nhds hs₀q)).comp (g := fun s => (c s).frameDifferential (Sum.inl q) Q)
          (x := (s₀, (0 : EuclideanSpace ℝ (Fin 2)))) (f := Prod.fst)
          continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt
    have h2 : ContinuousAt (fun a : ℝ × EuclideanSpace ℝ (Fin 2) =>
        κ * min 1 (frameScale (c a.1) p q P Q)) (s₀, 0) :=
      continuousAt_const.mul (continuousAt_const.min
        (hscalec.comp (g := fun s => frameScale (c s) p q P Q)
          (x := (s₀, (0 : EuclideanSpace ℝ (Fin 2)))) (f := Prod.fst) continuous_fst.continuousAt))
    refine (h1.norm.eventually_lt h2 ?_).mono fun a ha => ha.le
    simp only [map_zero, norm_zero]
    exact mul_pos hκ (lt_min one_pos (hscale0 s₀))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hqsmall.and ((continuous_fst.tendsto (s₀, (0 : EuclideanSpace ℝ (Fin 2)))).eventually
      (hmove.and (hscalec.eventually_lt_const (show lam₀ < 2 * lam₀ by linarith))))))
  set ε := min (min εP εQ) η
  have hεpos : 0 < ε := lt_min (lt_min hεP hεQ) hη
  have hle₁ : ε ≤ εP := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : ε ≤ εQ := (min_le_left _ _).trans (min_le_right _ _)
  have hle₃ : ε ≤ η := min_le_right _ _
  have hsub₁ : Ioo (s₀ - ε) (s₀ + ε) ⊆ Ioo (s₀ - εP) (s₀ + εP) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hsub₂ : Ioo (s₀ - ε) (s₀ + ε) ⊆ Ioo (s₀ - εQ) (s₀ + εQ) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hin : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ < η →
      (s, x) ∈ ball (s₀, (0 : EuclideanSpace ℝ (Fin 2))) η := fun s hs x hx => by
    rw [← ball_prod_same, Real.ball_eq_Ioo]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_ball_zero_iff.2 hx⟩
  refine ⟨ε, hεpos,
    { times := Ioo (s₀ - ε) (s₀ + ε)
      δ := δ
      κ := κ
      width := min (min ρp ρq) (min ε₀ η)
      radius := min Rp Rq
      P := P
      Q := Q
      A := A
      Ψ := Ψ
      Vp := Vp
      Vq := Vq
      Np := Np
      Nq := Nq
      δ_pos := hδ.1
      δ_lt := by linarith
      κ_pos := hκ
      four_κ_le := h4κ
      width_pos := lt_min (lt_min hρp hρq) (lt_min hε₀ hη)
      four_κ_scale_le := fun s hs => by
        have hl : frameScale (c s) p q P Q < 2 * lam₀ :=
          (hball _ (hin s hs 0 (by simpa using hη))).2.2
        rw [hκdef, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [hδ.1, hscale0 s]
      scale_pos := fun s _ => hscale0 s
      discp := (hDp.mono isOpen_Ioo (hsub₁.trans hIp)).mono_radius
        (lt_min hDp.radius_pos hDq.radius_pos)
        (min_le_left _ _)
      discq := (hDq.mono isOpen_Ioo (hsub₂.trans hIq)).mono_radius
        (lt_min hDp.radius_pos hDq.radius_pos)
        (min_le_right _ _)
      disjoint_sets := hdisj.mono (fun x hx => (hVp hx).1) fun x hx => (hVq hx).1
      point_notMem := fun s hs i hip hiq h => by
        have hi : (c s).point i ∈ Kn :=
          (hball _ (hin s hs 0 (by simpa using hη))).2.1 i ⟨hip, hiq⟩
        rcases h with h | h
        · exact (hVp h).2 (subset_closure hi)
        · exact (hVq h).2 (subset_closure hi)
      contMDiff_P := hP
      contMDiff_Q := hQ
      P_zero := hP0
      Q_zero := hQ0
      A_eq := hA
      conj_eq := fun s _ θ => ?_
      isLocalDiffeomorphAt := hΨ
      Ψ_zero := hΨ0
      collapse_pos := fun r θ hr hr' =>
        hPlaw r θ hr (hr'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      collapse_neg := fun r θ hr hr' => hQlaw r θ
        (lt_of_le_of_lt (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))) hr) hr'
      contDiffOn_Np := hNps.mono (prod_mono hsub₁ Subset.rfl)
      contDiffOn_Nq := hNqs.mono (prod_mono hsub₂ Subset.rfl)
      specp := fun s hs => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hNp s (hsub₁ hs)
        refine ⟨h1, h2, h3, h4, fun x hx => ?_⟩
        obtain ⟨e1, -, e3, e4⟩ := h5 x (hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        refine ⟨e1, mem_ball_zero_iff.2 ?_, e3, e4⟩
        have := h3 ((c s).coord (Sum.inl p) (P x))
        have hb := norm_sub_norm_le ((c s).coord (Sum.inl p) (P x))
          (Np s ((c s).coord (Sum.inl p) (P x)))
        rw [norm_sub_rev] at hb
        rw [e4] at this hb
        linarith
      specq := fun s hs => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hNq s (hsub₂ hs)
        refine ⟨h1, h2, h3, h4, fun x hx => ?_⟩
        obtain ⟨e1, -, e3, e4⟩ := h5 x (hx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        refine ⟨e1, mem_ball_zero_iff.2 ?_, (hball _ (hin s hs x
          (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))))).1, e4⟩
        have := h3 ((c s).coord (Sum.inl q) (Q x))
        have hb := norm_sub_norm_le ((c s).coord (Sum.inl q) (Q x))
          (Nq s ((c s).coord (Sum.inl q) (Q x)))
        rw [norm_sub_rev] at hb
        rw [e4] at this hb
        linarith },
    rfl, rfl⟩
  · exact conj_eq_of_isAdapted (ha s) hP hP0 hA hQ hQ0 hB hgc θ

end FarTopology.ConformalBlocks

end
