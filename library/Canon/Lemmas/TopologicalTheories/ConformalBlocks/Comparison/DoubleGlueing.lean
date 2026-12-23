/-
Two glueings at disjoint pairs are halves of a double glueing.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.DoubleCut
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Corner
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Germs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.OfGlueing

/-!
# Double glueings from two glueings

For two glueings of one marked surface at disjoint pairs of points and a glueing of the first
result at the images of the second pair, the last surface is also glued from the second result,
compatibly off the seams, when it has no first cohomology.

## Main results

* `FarTopology.ConformalBlocks.exists_doubleGlueing`: the double glueing.
-/

open AlgebraicTopology Set Function Filter Topology Metric Manifold
open BordismB (MarkedSurface ClosedOrientedManifold pinchMap)
open BordismB.MarkedSurface (polar planeRay)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

open CurveGlueing

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- A map which followed by a collapse is a given map carries a ray to the ray of a marked point
when the given map carries it to the ray of the image point. -/
theorem rayMap_eq_of_collapse {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') {y : S'.points} {x : S.points} (hyx : G.collapse y = x)
    {X : Type} [TopologicalSpace X] [ChartedSpace E₂ X] {f : X → S'.surface.carrier}
    {h : X → S.surface.carrier} {z : X} (hy : f z = y) (hz : h z = x)
    (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f z) (hfh : (fun w => G.collapse (f w)) =ᶠ[𝓝 z] h)
    {Df : TangentSpace (𝓡 2) z ≃ₗ[ℝ] TangentSpace (𝓡 2) (y : S'.surface.carrier)}
    (hDf : ∀ v, Df v = mfderiv (𝓡 2) (𝓡 2) f z v)
    {Dh : TangentSpace (𝓡 2) z ≃ₗ[ℝ] TangentSpace (𝓡 2) (x : S.surface.carrier)}
    (hDh : ∀ v, Dh v = mfderiv (𝓡 2) (𝓡 2) h z v)
    {r : Module.RaySpace (TangentSpace (𝓡 2) z)} (hr : Module.Ray.map Dh r = S.ray x) :
    Module.Ray.map Df r = S'.ray y := by
  obtain ⟨-, D, hD, hDr⟩ := exists_rayMap_eq_of_eventuallyEq (Y := S'.surface) (Z := S.surface)
    (g := G.collapse) (r := r) hy hz hf
    ((G.contMDiffAt_collapse ((G.mem_points_iff _).1 y.2).1).mdifferentiableAt (by simp))
    hfh hDf hDh
  obtain ⟨D', hD', hD'r⟩ := G.ray_eq y x hyx
  obtain rfl : D = D' := LinearEquiv.ext fun v => (hD v).trans (hD' v).symm
  exact (Module.Ray.map D).injective (hDr.trans (hr.trans hD'r.symm))

/-- The plane orientation in which the first disc of a cut is positive is the one in which the
second is negative. -/
theorem CurveGlueing.IsCutAlong.preservesAt_neg_snd {M A : ClosedOrientedManifold 2}
    {φ : E₂ → M.carrier} {i : Bool → E₂ → A.carrier} {R ε : ℝ} {c : M.carrier → A.carrier}
    (hc : IsCutAlong M.orientation φ A.orientation i R ε c)
    {w : _root_.Orientation ℝ E₂ (Fin (Module.finrank ℝ E₂))}
    (hw : (Orientation.ofModel (𝓡 2) w).PreservesAt A.orientation (i true) 0) :
    (Orientation.ofModel (𝓡 2) (-w)).PreservesAt A.orientation (i false) 0 := by
  obtain ⟨w', hw'⟩ := hc.preservesAt_disc
  obtain ⟨h₁, h₂⟩ := hw' 0 (mem_ball_self hc.radius_pos)
  rcases w'.eq_or_eq_neg w (Fintype.card_fin _) with rfl | rfl
  · rwa [← Orientation.neg_ofModel, Orientation.preservesAt_neg_left_iff]
  · rw [← Orientation.neg_ofModel, Orientation.preservesAt_neg_left_iff] at h₁
    exact absurd h₁ hw.not_neg

/-- **Two glueings at disjoint pairs are two halves of one double glueing**: for given first
glueings the second ones exist with the compatibility asked of double glueings. -/
theorem exists_doubleGlueing {S S₁ S₂ Z : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points}
    {p₂ q₂ : S₂.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
    {d₀ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
    (G₁ : S.Glueing p q c S₁) (G₂ : S.Glueing a b d S₂) (G₀ : S₁.Glueing a₁ b₁ d₀ Z)
    [Subsingleton (AlgebraicTopology.singularCohomologyB ℤ Z.surface.carrier ℤ 1)]
    (hpa : p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b)
    (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b) (hp : G₂.collapse p₂ = p)
    (hq : G₂.collapse q₂ = q) :
    ∃ (d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier)))
      (c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier)))
      (G₁₂ : S₁.Glueing a₁ b₁ d₁ Z) (G₂₁ : S₂.Glueing p₂ q₂ c₂ Z),
      ∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
        G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y) := by
  classical
  have hR : (1 : ℝ) < 2 := one_lt_two
  have hne : ∀ {x y : S.points}, x ≠ y → (x : S.surface.carrier) ≠ y := fun h e => h (Subtype.ext e)
  have hab : (a₁ : S₁.surface.carrier) ≠ b₁ := fun e => G₀.isGlueingMap.1 (Subtype.ext e)
  have hseam : ∀ x : S₁.points, (x : S₁.surface.carrier) ∉ range G₁.seam := fun x =>
    ((G₁.mem_points_iff _).1 x.2).1
  -- the cuts of the three glueings
  obtain ⟨φ₁, i, ε, h₁, hφ₁, hφ₁i, hφ₁U, hφ₁s, hiV, hi1, hi0, ⟨Di, hDi, hDir⟩,
    ⟨Di', hDi', hDi'r⟩⟩ := exists_isCutAlong_of_glueing G₁
      (U := {(a₁ : S₁.surface.carrier), (b₁ : S₁.surface.carrier)}ᶜ)
      (Set.toFinite _).isClosed.isOpen_compl
      (fun y hy h => by
        rcases h with rfl | h
        · exact hseam a₁ hy
        · exact hseam b₁ (mem_singleton_iff.1 h ▸ hy))
      (V := {(a : S.surface.carrier), (b : S.surface.carrier)}ᶜ)
      (Set.toFinite _).isClosed.isOpen_compl (by simp [hne hpa.1, hne hpa.2.1])
      (by simp [hne hpa.2.2.1, hne hpa.2.2.2]) hR
  obtain ⟨ψ₂, j, ε₂, h₂, hψ₂, hψ₂i, -, hψ₂s, -, hj1, hj0, ⟨Dj, hDj, hDjr⟩,
    ⟨Dj', hDj', hDj'r⟩⟩ := exists_isCutAlong_of_glueing G₂ isOpen_univ (subset_univ _)
      isOpen_univ (mem_univ _) (mem_univ _) hR
  obtain ⟨ψ₀, k₀, ε₁, h₀₀, hψ₀, hψ₀i, -, hψ₀s, -, hk₀1, hk₀0, -, -⟩ :=
    exists_isCutAlong_of_glueing G₀ isOpen_univ (subset_univ _) isOpen_univ (mem_univ _)
      (mem_univ _) hR
  have h0 : (0 : E₂) ∈ ball (0 : E₂) 2 := mem_ball_self two_pos
  obtain ⟨w, hw⟩ := h₂.preservesAt_disc
  -- the signs are made equal
  obtain ⟨ψ, k, h₀, hψ, hψi, hψs, hk0, hkw⟩ : ∃ (ψ : E₂ → Z.surface.carrier)
      (k : Bool → E₂ → S₁.surface.carrier),
      IsCutAlong Z.surface.orientation ψ S₁.surface.orientation k 2 ε₁ G₀.collapse ∧
      IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ ψ {x | (2 : ℝ)⁻¹ < ‖x‖ ∧ ‖x‖ < 2} ∧
      InjOn ψ {x | (2 : ℝ)⁻¹ < ‖x‖ ∧ ‖x‖ < 2} ∧ ψ '' sphere 0 1 = range G₀.seam ∧
      (∀ l, k l 0 = k₀ l 0) ∧
      (Orientation.ofModel (𝓡 2) w).PreservesAt S₁.surface.orientation (k true) 0 := by
    obtain ⟨w₀, hw₀⟩ := h₀₀.preservesAt_disc
    rcases w₀.eq_or_eq_neg w (Fintype.card_fin _) with rfl | rfl
    · exact ⟨ψ₀, k₀, h₀₀, hψ₀, hψ₀i, hψ₀s, fun l => rfl, (hw₀ 0 h0).1⟩
    · obtain ⟨ψ, k, h, hψ, hψi, hψs, hk, hkw⟩ := h₀₀.exists_flip hψ₀ hψ₀i (hw₀ 0 h0).1
      exact ⟨ψ, k, h, hψ, hψi, hψs.trans hψ₀s, hk,
        by rwa [show - -w = w from neg_neg (G := Module.Ray ℝ _) w] at hkw⟩
  let pt : Bool → S₁.points := fun l => if l then a₁ else b₁
  have hkpt : ∀ l, k l 0 = pt l := fun l => by
    cases l
    exacts [(hk0 false).trans hk₀0, (hk0 true).trans hk₀1]
  have hjpt : ∀ l, j l 0 = G₁.collapse (pt l) := fun l => by
    cases l
    exacts [hj0.trans hb.symm, hj1.trans ha.symm]
  -- the discs of the second glueing, seen on the first
  have : Nonempty S₁.surface.carrier := ⟨a₁⟩
  have hso : IsOpen (range G₁.seam)ᶜ := G₁.isClosed_range_seam.isOpen_compl
  set v : S.surface.carrier → S₁.surface.carrier := invFunOn G₁.collapse (range G₁.seam)ᶜ
  have hvl : ∀ l, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ v (j l 0) ∧
      S.surface.orientation.PreservesAt S₁.surface.orientation v (j l 0) := fun l => by
    have hx : (pt l : S₁.surface.carrier) ∉ φ₁ '' sphere 0 1 := hφ₁s ▸ hseam _
    rw [hjpt]
    exact ⟨Manifold.isLocalDiffeomorphAt_invFunOn hso G₁.bijOn_collapse.injOn (hseam _)
        (h₁.isLocalDiffeomorphAt_collapse _ hx),
      preservesAt_invFunOn hso G₁.bijOn_collapse.injOn (hseam _)
        (h₁.isLocalDiffeomorphAt_collapse _ hx) (h₁.preservesAt_collapse _ hx)⟩
  have hv0 : ∀ l, (fun x => v (j l x)) 0 = k l 0 := fun l => by
    show v (j l 0) = k l 0
    rw [hkpt, hjpt]
    exact G₁.bijOn_collapse.injOn.leftInvOn_invFunOn (hseam _)
  have hvev : ∀ l, (fun x => G₁.collapse (v (j l x))) =ᶠ[𝓝 0] j l := fun l => by
    filter_upwards [(h₂.isLocalDiffeomorphAt_disc l 0 h0).contMDiffAt.continuousAt.preimage_mem_nhds
      ((Set.toFinite {(p : S.surface.carrier),
        (q : S.surface.carrier)}).isClosed.isOpen_compl.mem_nhds
        (show j l 0 ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)} : Set _)ᶜ by
          rw [hjpt]
          exact G₁.bijOn_collapse.mapsTo (hseam _)))] with x hx
    exact invFunOn_eq (G₁.bijOn_collapse.surjOn hx)
  have hvw : ∀ l, ∀ w', (Orientation.ofModel (𝓡 2) w').PreservesAt S.surface.orientation (j l) 0 →
      (Orientation.ofModel (𝓡 2) w').PreservesAt S₁.surface.orientation (fun x => v (j l x)) 0 :=
    fun l w' h => (hvl l).2.comp h ((hvl l).1.mdifferentiableAt (by simp))
      ((h₂.isLocalDiffeomorphAt_disc l 0 h0).mdifferentiableAt (by simp))
  have hvd : ∀ l, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun x => v (j l x)) 0 := fun l =>
    (h₂.isLocalDiffeomorphAt_disc l 0 h0).comp (𝓡 2) S₁.surface.carrier (hvl l).1
  -- the motion of the germs
  obtain ⟨Wa, Wb, hWa, hWb, haW, hbW, hWab⟩ := t2_separation hab
  set P : Set S₁.surface.carrier :=
    ((S₁.points : Set S₁.surface.carrier) \ {(a₁ : S₁.surface.carrier), (b₁ : S₁.surface.carrier)})
  have hPo : IsOpen Pᶜ := (S₁.points.finite_toSet.sdiff).isClosed.isOpen_compl
  have haP : (a₁ : S₁.surface.carrier) ∈ Wa ∩ Pᶜ := ⟨haW, fun h => h.2 (Or.inl rfl)⟩
  have hbP : (b₁ : S₁.surface.carrier) ∈ Wb ∩ Pᶜ := ⟨hbW, fun h => h.2 (Or.inr rfl)⟩
  obtain ⟨Φa, hΦao, hΦaid, hΦa0, hΦae⟩ := exists_diffeomorph_germ
    (h₀.isLocalDiffeomorphAt_disc true 0 h0) (hvd true) (hv0 true) hkw (hvw true w (hw 0 h0).1)
    (hWa.inter hPo) ((hkpt true).symm ▸ haP)
  obtain ⟨Φb, hΦbo, hΦbid, hΦb0, hΦbe⟩ := exists_diffeomorph_germ
    (h₀.isLocalDiffeomorphAt_disc false 0 h0) (hvd false) (hv0 false)
    (h₀.preservesAt_neg_snd hkw) (hvw false (-w) (h₂.preservesAt_neg_snd (hw 0 h0).1))
    (hWb.inter hPo) ((hkpt false).symm ▸ hbP)
  rw [hkpt] at hΦa0 hΦb0
  have hanb : (a₁ : S₁.surface.carrier) ∉ Wb ∩ Pᶜ := fun h => disjoint_left.1 hWab haW h.1
  have hbna : (b₁ : S₁.surface.carrier) ∉ Wa ∩ Pᶜ := fun h => disjoint_left.1 hWab h.1 hbW
  set Φ := Φa.trans Φb
  have hΦo : S₁.surface.orientation.Preserves S₁.surface.orientation Φ :=
    hΦao.diffeomorph_trans hΦbo
  have hΦnear : ∀ x ∈ P, Φ =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [hΦaid x fun h => h.2 hx, hΦbid x fun h => h.2 hx] with y hy hy'
    show Φb (Φa y) = y
    rw [show Φa y = y from hy]
    exact hy'
  have hΦfix : ∀ x ∈ S₁.points, Φ x = x := fun x hx => by
    by_cases hxP : x ∈ P
    · exact (hΦnear x hxP).self_of_nhds
    · replace hxP : x = a₁ ∨ x ∈ ({(b₁ : S₁.surface.carrier)} : Set _) := by
        by_contra h
        exact hxP ⟨hx, h⟩
      show Φb (Φa x) = x
      rcases hxP with rfl | hxb
      · rw [show Φa (a₁ : S₁.surface.carrier) = a₁ from hΦa0]
        exact (hΦbid _ hanb).self_of_nhds
      · rw [mem_singleton_iff.1 hxb, show Φa (b₁ : S₁.surface.carrier) = b₁ from
          (hΦaid _ hbna).self_of_nhds]
        exact hΦb0
  have hmemΦ : ∀ x, Φ x ∈ S₁.points ↔ x ∈ S₁.points := fun x =>
    ⟨fun h => (Φ.injective (hΦfix _ h)) ▸ h, fun h => (hΦfix x h).symm ▸ h⟩
  have hΦk : ∀ l, (fun x => Φ (k l x)) =ᶠ[𝓝 0] fun x => v (j l x) := fun l => by
    have hkc : Tendsto (k l) (𝓝 0) (𝓝 (pt l : S₁.surface.carrier)) := hkpt l ▸
      (h₀.isLocalDiffeomorphAt_disc l 0 h0).contMDiffAt.continuousAt
    cases l
    · filter_upwards [hΦbe, hkc.eventually (hΦaid _ hbna)] with x hx hx'
      show Φb (Φa (k false x)) = _
      rw [show Φa (k false x) = k false x from hx']
      exact hx
    · have hvc : Tendsto (fun x => v (j true x)) (𝓝 0) (𝓝 (a₁ : S₁.surface.carrier)) :=
        ((hv0 true).trans (hkpt true)) ▸ (hvd true).contMDiffAt.continuousAt
      filter_upwards [hΦae, hvc.eventually (hΦbid _ hanb)] with x hx hx'
      show Φb (Φa (k true x)) = _
      rw [hx]
      exact hx'
  set c₁₂ : Z.surface.carrier → S₁.surface.carrier := fun y => Φ (G₀.collapse y)
  set k' : Bool → E₂ → S₁.surface.carrier := fun l x => Φ (k l x)
  have h₁₂ : IsCutAlong Z.surface.orientation ψ S₁.surface.orientation k' 2 ε₁ c₁₂ :=
    h₀.diffeomorph_comp Φ hΦo
  have hk'0 : ∀ l, k' l 0 = pt l := fun l => by
    show Φ (k l 0) = pt l
    rw [hkpt]
    exact hΦfix _ (pt l).2
  have hjk : ∀ l, (fun x => G₁.collapse (k' l x)) =ᶠ[𝓝 0] j l := fun l => by
    filter_upwards [hΦk l, hvev l] with x hx hx'
    show G₁.collapse (Φ (k l x)) = _
    rw [hx]
    exact hx'
  -- the fourth cut
  obtain ⟨φ, l, δ, c₂₁, h₂₁, hφ, hφi, hφC, hc₂₁m, hc₂₁, hl⟩ :=
    exists_isCutAlong_corner hR h₁₂ h₁ h₂ hψ hψi hφ₁ hφ₁i hψ₂ hψ₂i hjk
      (fun l x hx e => hφ₁U hx (by rw [e, hk'0]; cases l <;> simp [pt]))
      (fun l l' x hx e => hiV l hx (by rw [e]; cases l' <;> simp [hj0, hj1]))
  have hDd : ∀ {f : E₂ → S₁.surface.carrier}, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f 0 →
      MDifferentiableAt (𝓡 2) (𝓡 2) f 0 := fun hf => hf.mdifferentiableAt (by simp)
  -- the glueing of the first surface
  let Dp : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier) :=
    ((h₁₂.isLocalDiffeomorphAt_disc true 0 h0).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv
  let Dq : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier) :=
    ((h₁₂.isLocalDiffeomorphAt_disc false 0 h0).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv
  have hDpr : Module.Ray.map Dp (planeRay 0) = S₁.ray a₁ :=
    rayMap_eq_of_collapse G₁ ha (hk'0 true) hj1 (hDd (h₁₂.isLocalDiffeomorphAt_disc true 0 h0))
      (hjk true) (fun v => rfl) hDj hDjr
  have hDqr : Module.Ray.map Dq (planeRay 0) = S₁.ray b₁ :=
    rayMap_eq_of_collapse G₁ hb (hk'0 false) hj0 (hDd (h₁₂.isLocalDiffeomorphAt_disc false 0 h0))
      (hjk false) (fun v => rfl) hDj' hDj'r
  have hpts₁ : ∀ y, y ∈ Z.points ↔ y ∉ ψ '' sphere 0 1 ∧ c₁₂ y ∈ S₁.points := fun y => by
    rw [hψs, hmemΦ]
    exact G₀.mem_points_iff y
  have hray₁ : ∀ (y : Z.points) (x : S₁.points), c₁₂ y = x →
      ∃ D : TangentSpace (𝓡 2) (y : Z.surface.carrier) ≃ₗ[ℝ]
          TangentSpace (𝓡 2) (x : S₁.surface.carrier),
        (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) c₁₂ y v) ∧ Module.Ray.map D (Z.ray y) = S₁.ray x := by
    intro y x hyx
    obtain ⟨hy, hym⟩ := (G₀.mem_points_iff _).1 y.2
    have hx : G₀.collapse y = x := (hΦfix _ hym).symm.trans hyx
    obtain ⟨D, hD, hDr⟩ := G₀.ray_eq y x hx
    have hyP : G₀.collapse y ∈ P := ⟨hym, G₀.bijOn_collapse.mapsTo hy⟩
    have hev : c₁₂ =ᶠ[𝓝 (y : Z.surface.carrier)] G₀.collapse :=
      (G₀.contMDiffAt_collapse hy).continuousAt.eventually (hΦnear _ hyP)
    exact ⟨D, fun u => (hD u).trans
      (congrArg (fun T : E₂ →L[ℝ] E₂ => T u) (Filter.EventuallyEq.mfderiv_eq hev).symm), hDr⟩
  have hsph : sphere (0 : E₂) 1 ⊆ {x | (2 : ℝ)⁻¹ < ‖x‖ ∧ ‖x‖ < 2} := sphere_subset_shell hR
  have hk₁₂ : Continuous fun y => pinchMap (a₁ : S₁.surface.carrier) b₁ (c₁₂ y) := by
    have h := h₁₂.continuous_pinch fun x hx => hψ ⟨x, hsph hx⟩
    rwa [hk'0 true, hk'0 false] at h
  have hL : ∀ (L L' : Submodule ℤ (singularCohomologyB ℤ Z.surface.carrier ℤ 1)), L = L' :=
    fun L L' => SetLike.ext fun u => by simp [Subsingleton.elim u 0]
  obtain ⟨G₁₂, hG₁₂c, hG₁₂r⟩ := h₁₂.exists_glueing_of (S := S₁) (S' := Z) hR hψ hψi
    (p := a₁) (q := b₁) (hk'0 true) (hk'0 false) (fun v => rfl : ∀ v, Dp v = _) hDpr
    (fun v => rfl : ∀ v, Dq v = _) hDqr hpts₁ hray₁ hk₁₂ (hL _ _)
  -- the glueing of the second surface
  have hseam₂ : ∀ x : S₂.points, (x : S₂.surface.carrier) ∉ ψ₂ '' sphere 0 1 := fun x =>
    hψ₂s ▸ ((G₂.mem_points_iff _).1 x.2).1
  have hl1 : l true 0 = p₂ := h₂.bijOn_collapse.injOn (hl true 0 h0).1 (hseam₂ p₂)
    ((hl true 0 h0).2.trans (hi1.trans hp.symm))
  have hl0 : l false 0 = q₂ := h₂.bijOn_collapse.injOn (hl false 0 h0).1 (hseam₂ q₂)
    ((hl false 0 h0).2.trans (hi0.trans hq.symm))
  have hKl : ∀ m, (fun x => G₂.collapse (l m x)) =ᶠ[𝓝 0] i m := fun m => by
    filter_upwards [ball_mem_nhds (0 : E₂) two_pos] with x hx using (hl m x hx).2
  let El : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier) :=
    ((h₂₁.isLocalDiffeomorphAt_disc true 0 h0).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv
  let El' : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier) :=
    ((h₂₁.isLocalDiffeomorphAt_disc false 0 h0).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv
  have hElr : Module.Ray.map El (planeRay 0) = S₂.ray p₂ :=
    rayMap_eq_of_collapse G₂ hp hl1 hi1
      ((h₂₁.isLocalDiffeomorphAt_disc true 0 h0).mdifferentiableAt (by simp))
      (hKl true) (fun v => rfl) hDi hDir
  have hEl'r : Module.Ray.map El' (planeRay 0) = S₂.ray q₂ :=
    rayMap_eq_of_collapse G₂ hq hl0 hi0
      ((h₂₁.isLocalDiffeomorphAt_disc false 0 h0).mdifferentiableAt (by simp))
      (hKl false) (fun v => rfl) hDi' hDi'r
  have hpts₂ : ∀ y, y ∈ Z.points ↔ y ∉ φ '' sphere 0 1 ∧ c₂₁ y ∈ S₂.points := by
    refine fun y => ⟨fun hy => ?_, fun ⟨hy, hc⟩ => ?_⟩
    · obtain ⟨hyψ, hy₁⟩ := (hpts₁ y).1 hy
      obtain ⟨hy₂, hKy⟩ := hc₂₁ y hyψ
      refine ⟨fun h => hseam ⟨_, hy₁⟩ (hφ₁s ▸ ((hφC y).1 h).2), (G₂.mem_points_iff _).2
        ⟨hψ₂s ▸ hy₂, ?_⟩⟩
      rw [hKy]
      exact ((G₁.mem_points_iff _).1 hy₁).2
    · have hyψ : y ∉ ψ '' sphere 0 1 := fun h => hseam₂ ⟨_, hc⟩ (hc₂₁m y h)
      refine (hpts₁ y).2 ⟨hyψ, (G₁.mem_points_iff _).2
        ⟨hφ₁s ▸ fun h => hy ((hφC y).2 ⟨hyψ, h⟩), ?_⟩⟩
      rw [← (hc₂₁ y hyψ).2]
      exact ((G₂.mem_points_iff _).1 hc).2
  have hray₂ : ∀ (y : Z.points) (x : S₂.points), c₂₁ y = x →
      ∃ D : TangentSpace (𝓡 2) (y : Z.surface.carrier) ≃ₗ[ℝ]
          TangentSpace (𝓡 2) (x : S₂.surface.carrier),
        (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) c₂₁ y v) ∧ Module.Ray.map D (Z.ray y) = S₂.ray x := by
    intro y x hyx
    obtain ⟨hyψ, hy₁⟩ := (hpts₁ y).1 y.2
    obtain ⟨D₁₂, hD₁₂, hD₁₂r⟩ := hray₁ y ⟨_, hy₁⟩ rfl
    have hxm : G₂.collapse x ∈ S.points := ((G₂.mem_points_iff _).1 x.2).2
    have hKy : G₁.collapse (c₁₂ y) = G₂.collapse x := by rw [← (hc₂₁ y hyψ).2, hyx]
    obtain ⟨D₁, hD₁, hD₁r⟩ := G₁.ray_eq ⟨_, hy₁⟩ ⟨_, hxm⟩ hKy
    have hd₂₁ := h₂₁.isLocalDiffeomorphAt_collapse _ ((hpts₂ y).1 y.2).1
    let D : TangentSpace (𝓡 2) (y : Z.surface.carrier) ≃ₗ[ℝ]
        TangentSpace (𝓡 2) (x : S₂.surface.carrier) :=
      (hd₂₁.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    refine ⟨D, fun u => rfl, rayMap_eq_of_collapse G₂ (y := x) (x := ⟨_, hxm⟩) rfl
      (h := fun z => G₁.collapse (c₁₂ z)) hyx hKy (hd₂₁.mdifferentiableAt (by simp)) ?_
      (fun u => rfl) (Dh := D₁₂.trans D₁) (fun u => ?_) ((rayMap_trans _ _ _).trans ?_)⟩
    · filter_upwards [((isCompact_sphere (0 : E₂) 1).image_of_continuousOn fun z hz =>
        (hψ ⟨z, hsph hz⟩).contMDiffAt.continuousAt.continuousWithinAt).isClosed.isOpen_compl
          |>.mem_nhds
          hyψ] with z hz
      exact (hc₂₁ z hz).2
    · refine (hD₁ (D₁₂ u)).trans ?_
      rw [hD₁₂]
      exact (mfderiv_comp_apply (x := (y : Z.surface.carrier))
        ((G₁.contMDiffAt_collapse ((G₁.mem_points_iff _).1 hy₁).1).mdifferentiableAt (by simp))
        ((h₁₂.isLocalDiffeomorphAt_collapse _ hyψ).mdifferentiableAt (by simp)) u).symm
    · rw [hD₁₂r, hD₁r]
  have hk₂₁ : Continuous fun y => pinchMap (p₂ : S₂.surface.carrier) q₂ (c₂₁ y) := by
    have h := h₂₁.continuous_pinch fun x hx => hφ ⟨x, hsph hx⟩
    rwa [hl1, hl0] at h
  obtain ⟨G₂₁, hG₂₁c, -⟩ := h₂₁.exists_glueing_of (S := S₂) (S' := Z) hR hφ hφi
    (p := p₂) (q := q₂) hl1 hl0 (fun v => rfl : ∀ v, El v = _) hElr
    (fun v => rfl : ∀ v, El' v = _) hEl'r hpts₂ hray₂ hk₂₁ (hL _ _)
  refine ⟨_, _, G₁₂, G₂₁, fun y hy _ => ?_⟩
  rw [hG₁₂r] at hy
  rw [hG₁₂c, hG₂₁c]
  exact ((hc₂₁ y hy).2).symm

end FarTopology.ConformalBlocks

end
