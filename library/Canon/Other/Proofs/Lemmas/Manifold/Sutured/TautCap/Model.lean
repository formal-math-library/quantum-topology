import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.SurfaceSheet

/-!
# The exterior of a surface in the zero surgery

In a surgery along the adapted tube the height of the exterior and the meridian map extend over
the new solid torus, where they are one less than the squared radius and the angle along the core;
so the surface is capped off by a meridian disc.

## Main definitions

* `Canon.Sutured.IsCappedExterior`

## Main results

* `Canon.Sutured.IsSurfaceExterior.exists_isCappedExterior`
* `Canon.Sutured.IsCappedExterior.newTube_mem_image_side_iff`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

attribute [local instance] finrank_real_complex_fact'

variable {K : Knot} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- `ψ` and `σ` are surgery along the tube `τ` of the surface exterior `E`, `H` extends the height
of `E` and `Φ` its sheet map. -/
structure IsCappedExterior (F : SeifertSurface K.1)
    (τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)) (E : Piece SphereThree) (φ : SphereThree → ℂ)
    (o : ManifoldOrientation (𝓡 3) M) (σ : Circle × ℂ → M) (ψ : SphereThree → M)
    (Φ : M → ℂ) (H : M → ℝ) : Prop where
  exterior : IsSurfaceExterior F τ E φ
  gluing : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) o
    (fun _ : Unit => toSphereThree ∘ τ) (fun _ => σ) ψ
  contMDiff_map : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ
  contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H
  map_newTube : ∀ (u : Circle) (v : ℂ), ‖v‖ < 2 → Φ (σ (u, v)) = u
  height_newTube : ∀ (u : Circle) (v : ℂ), ‖v‖ < 2 → H (σ (u, v)) = ‖v‖ ^ 2 - 1
  map_image : ∀ x ∈ E.side, Φ (ψ x) = φ x
  height_image : ∀ x ∈ E.side, H (ψ x) = E.height x

variable {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {o : ManifoldOrientation (𝓡 3) M}
  {σ : Circle × ℂ → M} {ψ : SphereThree → M}

/-! ### The tube and the gluing -/

theorem IsSurfaceExterior.tube_mem_side_iff (hX : IsSurfaceExterior F τ E φ) (p : Circle × ℂ) :
    toSphereThree (τ p) ∈ E.side ↔ 1 ≤ ‖p.2‖ := by
  rw [hX.side_eq]
  show toSphereThree (τ p) ∉ _ ↔ _
  rw [← not_lt, not_iff_not]
  refine ⟨?_, fun h => ⟨p, ⟨trivial, mem_ball_zero_iff.2 h⟩, rfl⟩⟩
  rintro ⟨q, ⟨-, hq⟩, e⟩
  rw [hX.isOpenEmbedding.injective (toSphereThree_injective e)] at hq
  exact mem_ball_zero_iff.1 hq

theorem IsSurfaceExterior.iUnion_core_eq (hX : IsSurfaceExterior F τ E φ) :
    ⋃ _ : Unit, coreCircle (toSphereThree ∘ τ) = K.1.sphereImage := by
  rw [iUnion_const]
  exact hX.isSeifertFramedTube.1.range_core

theorem IsSurfaceExterior.side_subset_compl_core (hX : IsSurfaceExterior F τ E φ) :
    E.side ⊆ (⋃ _ : Unit, coreCircle (toSphereThree ∘ τ))ᶜ := fun x hx hc => by
  obtain ⟨-, ⟨z, rfl⟩⟩ := mem_iUnion.1 hc
  have := (hX.tube_mem_side_iff (z, 0)).1 hx
  simp at this
  linarith

section

variable (hX : IsSurfaceExterior F τ E φ)
  (G : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) o
    (fun _ : Unit => toSphereThree ∘ τ) (fun _ => σ) ψ)
include hX G

private theorem mem_or (y : M) :
    (∃ x ∈ E.side, ψ x = y) ∨ ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ σ p = y := by
  by_cases hy : y ∈ ⋃ _ : Unit, coreCircle σ
  · obtain ⟨-, ⟨z, rfl⟩⟩ := mem_iUnion.1 hy
    exact .inr ⟨(z, 0), by simp, rfl⟩
  obtain ⟨x, hx, rfl⟩ := G.image_compl.ge hy
  by_cases hs : x ∈ E.side
  · exact .inl ⟨x, hs, rfl⟩
  rw [hX.side_eq, notMem_compl_iff] at hs
  obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hs
  have hw0 : w ≠ 0 := fun h => hx (mem_iUnion.2 ⟨(), z, by rw [h]⟩)
  exact .inr ⟨exchangeCircles (z, w),
    by rw [norm_exchangeCircles_snd]; exact mem_ball_zero_iff.1 hw, (G.gluing () z w hw0).symm⟩

private theorem eq_exchange {p : Circle × ℂ} {x : SphereThree} (hx : x ∈ E.side)
    (h : ψ x = σ p) : p.2 ≠ 0 ∧ x = toSphereThree (τ (exchangeCircles p)) := by
  have hxc := hX.side_subset_compl_core hx
  have hp : p.2 ≠ 0 := fun h0 => G.map_notMem_core hxc () ⟨p.1, by rw [h, ← h0]⟩
  refine ⟨hp, G.injOn hxc ?_ (h.trans (G.newTube_eq () hp))⟩
  exact fun hc => let ⟨_, hi⟩ := mem_iUnion.1 hc
    G.notMem_core () () (exchangeCircles_snd_ne_zero hp) hi

/-- A function given on the exterior and on the new tube, agreeing where both apply, is smooth. -/
private theorem exists_contMDiff_patch {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : Circle × ℂ → V} {b : SphereThree → V}
    (ha : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ b)
    (hab : ∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ → ‖p.2‖ < 2 →
      b (toSphereThree (τ (exchangeCircles p))) = a p) :
    ∃ g : M → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g ∧ (∀ p, ‖p.2‖ < 2 → g (σ p) = a p) ∧
      ∀ x ∈ E.side, g (ψ x) = b x := by
  classical
  have : Nonempty SphereThree := ⟨toSphereThree (τ (1, 0))⟩
  let g : M → V := fun y => if y ∈ σ '' (univ ×ˢ ball 0 1) then a (invFun σ y)
    else b (invFunOn ψ (⋃ _ : Unit, coreCircle (toSphereThree ∘ τ))ᶜ y)
  have hσ : Injective σ := (G.newTube_isOpenEmbedding ()).injective
  have hleft : ∀ p, invFun σ (σ p) = p := leftInverse_invFun hσ
  have hψ : ∀ x ∈ E.side, invFunOn ψ (⋃ _ : Unit, coreCircle (toSphereThree ∘ τ))ᶜ (ψ x) = x :=
    fun x hx => G.injOn.leftInvOn_invFunOn (hX.side_subset_compl_core hx)
  have hnot : ∀ x ∈ E.side, ψ x ∉ σ '' (univ ×ˢ ball 0 1) := by
    rintro x hx ⟨p, ⟨-, hp⟩, e⟩
    obtain ⟨hp0, hxp⟩ := eq_exchange hX G hx e.symm
    have := (hX.tube_mem_side_iff (exchangeCircles p)).1 (hxp ▸ hx)
    rw [norm_exchangeCircles_snd] at this
    exact this.not_gt (mem_ball_zero_iff.1 hp)
  have h2 : ∀ x ∈ E.side, g (ψ x) = b x := fun x hx => by
    simp only [g, if_neg (hnot x hx), hψ x hx]
  have h1 : ∀ p : Circle × ℂ, ‖p.2‖ < 2 → g (σ p) = a p := fun p hp => by
    rcases lt_or_ge ‖p.2‖ 1 with h | h
    · have hin : σ p ∈ σ '' (univ ×ˢ ball 0 1) := ⟨p, ⟨trivial, mem_ball_zero_iff.2 h⟩, rfl⟩
      simp only [g, if_pos hin, hleft]
    · have hp0 : p.2 ≠ 0 := fun h0 => by simp [h0] at h; linarith
      have hs : toSphereThree (τ (exchangeCircles p)) ∈ E.side :=
        (hX.tube_mem_side_iff _).2 (by rwa [norm_exchangeCircles_snd])
      exact (congrArg g (G.newTube_eq () hp0)).trans ((h2 _ hs).trans (hab p h hp))
  refine ⟨g, fun y => ?_, h1, h2⟩
  by_cases hy : y ∈ σ '' (univ ×ˢ ball 0 2)
  · have hO := ((G.newTube_isOpenEmbedding ()).isOpenMap _
      (isOpen_univ.prod (isOpen_ball (x := (0 : ℂ)) (ε := 2)))).mem_nhds hy
    refine ((ha.comp_contMDiffOn (PropertyR.contMDiffOn_invFun_range
      (G.newTube_isLocalDiffeomorph ()) hσ)).contMDiffAt
      (mem_of_superset hO (image_subset_range _ _))).congr_of_eventuallyEq ?_
    filter_upwards [hO] with z hz
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hz
    rw [comp_apply, hleft, h1 p (mem_ball_zero_iff.1 hp)]
  obtain ⟨x, hx, rfl⟩ := (mem_or hX G y).resolve_right fun ⟨p, hp, e⟩ =>
    hy ⟨p, ⟨trivial, mem_ball_zero_iff.2 (by linarith)⟩, e⟩
  have hpos : 0 < E.height x := (show 0 ≤ E.height x from hx).lt_of_ne' fun h0 => by
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hX.edge_eq.le h0
    rw [mem_sphere_zero_iff_norm] at hp
    have hp0 : p.2 ≠ 0 := fun h => by simp [h] at hp
    exact hy ⟨exchangeCircles p, ⟨trivial, mem_ball_zero_iff.2 (by
      rw [norm_exchangeCircles_snd, hp]; norm_num)⟩, (G.gluing () p.1 p.2 hp0).symm⟩
  have hl := G.isLocalDiffeomorphAt (hX.side_subset_compl_core hx)
  have hli : hl.localInverse (ψ x) = x :=
    hl.localInverse_eqOn_left hl.localInverse_mem_target
  refine ((hb.contMDiffAt (x := hl.localInverse (ψ x))).comp (ψ x)
    hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  have hc := hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
    (show {z | 0 < E.height z} ∈ 𝓝 (hl.localInverse (ψ x)) by
      rw [hli]; exact (isOpen_lt continuous_const E.continuous_height).mem_nhds hpos)
  filter_upwards [hl.localInverse_eventuallyEq_right, hc] with z hz hzp
  exact (congrArg g hz).symm.trans (h2 _ (show 0 < E.height _ from hzp).le)

/-- The height and the sheet map extend over the new solid torus. -/
theorem IsSurfaceExterior.exists_isCappedExterior :
    ∃ Φ H, IsCappedExterior F τ E φ o σ ψ Φ H := by
  have hex : ∀ p : Circle × ℂ, p.2 ≠ 0 → ((exchangeCircles p).2 / (‖(exchangeCircles p).2‖ : ℂ))
      = (p.1 : ℂ) := fun p hp => by
    rw [norm_exchangeCircles_snd, exchangeCircles]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp))
  obtain ⟨Φ, hΦ, hΦσ, hΦψ⟩ := exists_contMDiff_patch hX G (a := fun p => (p.1 : ℂ))
    (contMDiff_coe_sphere.comp contMDiff_fst) hX.isSheet.contMDiff fun p h1 h2 => by
      have hp0 : p.2 ≠ 0 := fun h0 => by simp [h0] at h1; linarith
      rw [hX.angle_tube _ _ (by rw [norm_exchangeCircles_snd]; linarith)
        (by rwa [norm_exchangeCircles_snd]), hex p hp0]
  obtain ⟨H, hH, hHσ, hHψ⟩ := exists_contMDiff_patch hX G (a := fun p => ‖p.2‖ ^ 2 - 1)
    ((((contDiff_norm_sq ℝ).sub contDiff_const).contMDiff).comp contMDiff_snd)
    E.isCompactSide.contMDiff fun p h1 h2 => by
      rw [hX.height_tube _ _ (by rwa [norm_exchangeCircles_snd]), norm_exchangeCircles_snd]
  exact ⟨Φ, H, hX, G, hΦ, hH, fun u v h => hΦσ (u, v) h, fun u v h => hHσ (u, v) h, hΦψ, hHψ⟩

end

/-! ### Consequences -/

namespace IsCappedExterior

variable {Φ : M → ℂ} {H : M → ℝ} (hC : IsCappedExterior F τ E φ o σ ψ Φ H)
include hC

theorem mem_or (y : M) :
    (∃ x ∈ E.side, ψ x = y) ∨ ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ σ p = y :=
  Sutured.mem_or hC.exterior hC.gluing y

theorem eq_exchange {p : Circle × ℂ} {x : SphereThree} (hx : x ∈ E.side) (h : ψ x = σ p) :
    p.2 ≠ 0 ∧ x = toSphereThree (τ (exchangeCircles p)) :=
  Sutured.eq_exchange hC.exterior hC.gluing hx h

theorem newTube_mem_image_side_iff (p : Circle × ℂ) : σ p ∈ ψ '' E.side ↔ 1 ≤ ‖p.2‖ := by
  refine ⟨fun ⟨x, hx, e⟩ => ?_, fun h => ?_⟩
  · obtain ⟨-, rfl⟩ := hC.eq_exchange hx e
    simpa [norm_exchangeCircles_snd] using (hC.exterior.tube_mem_side_iff _).1 hx
  · have hp0 : p.2 ≠ 0 := fun h0 => by simp [h0] at h; linarith
    exact ⟨_, (hC.exterior.tube_mem_side_iff _).2 (by rwa [norm_exchangeCircles_snd]),
      (hC.gluing.newTube_eq () hp0).symm⟩

theorem norm_eq_one (y : M) : ‖Φ y‖ = 1 := by
  rcases hC.mem_or y with ⟨x, hx, rfl⟩ | ⟨⟨u, v⟩, hp, rfl⟩
  · rw [hC.map_image x hx]
    exact hC.exterior.isSheet.norm_eq_one x hx
  · rw [hC.map_newTube u v (by linarith [show ‖v‖ < 1 from hp])]
    exact Circle.norm_coe u

theorem neg_one_le_height (y : M) : -1 ≤ H y := by
  rcases hC.mem_or y with ⟨x, hx, rfl⟩ | ⟨⟨u, v⟩, hp, rfl⟩
  · rw [hC.height_image x hx]
    linarith [show 0 ≤ E.height x from hx]
  · rw [hC.height_newTube u v (by linarith [show ‖v‖ < 1 from hp])]
    nlinarith [sq_nonneg ‖v‖]

/-- Where the height is less than one the new tube applies. -/
theorem exists_newTube_of_height_lt {y : M} (hy : H y < 1) :
    ∃ p : Circle × ℂ, ‖p.2‖ < 2 ∧ σ p = y := by
  rcases hC.mem_or y with ⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [hC.height_image x hx] at hy
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ :=
      not_not.1 fun h => hy.not_ge (hC.exterior.one_le_height x h)
    have hw0 : w ≠ 0 := fun h => by
      have := (hC.exterior.tube_mem_side_iff (z, w)).1 hx
      simp [h] at this
      linarith
    exact ⟨exchangeCircles (z, w),
      by rw [norm_exchangeCircles_snd]; exact mem_ball_zero_iff.1 hw,
      (hC.gluing.gluing () z w hw0).symm⟩
  · exact ⟨p, by linarith, rfl⟩

end IsCappedExterior

end Canon.Sutured

end
