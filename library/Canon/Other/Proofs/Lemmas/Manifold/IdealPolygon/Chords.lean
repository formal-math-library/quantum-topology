import Canon.Other.Proofs.Lemmas.Manifold.IdealPolygon.Lens

/-!
# Chords of a polygon

Two edges of a triangulation which run through a polygon bounded by its skeleton split the corners:
each of them lies beside the other and has a corner strictly between its ends on the side away
from the other. The proof cuts the polygon along one edge and applies the one edge case to the
piece with the other edge.
-/

noncomputable section

open scoped Real Topology
open Set Metric Function

namespace Canon

lemma image_one_sub_Ioo {X : Type*} (u : ℝ → X) :
    (fun s => u (1 - s)) '' Ioo (0 : ℝ) 1 = u '' Ioo 0 1 := by
  rw [← image_image u (fun s : ℝ => 1 - s), image_const_sub_Ioo, sub_self, sub_zero]

namespace PolygonChart

variable {S : MarkedSurface} (χ : PolygonChart S)

/-- The corners: the points of the circle over marked points. -/
def corners : Set ℂ := {z ∈ sphere (0 : ℂ) 1 | χ.toFun z ∈ S.marked}

/-- A point of the closed disc over a marked point is a corner. -/
lemma mem_corners {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hm : χ.toFun z ∈ S.marked) :
    z ∈ χ.corners := by
  rw [← ball_union_sphere] at hz
  exact ⟨hz.resolve_left fun h => χ.marked_notMem _ hm ⟨z, h, rfl⟩, hm⟩

/-- A polygon carried along by a homeomorphism of the surface keeping the marked points. -/
def map (φ : S.carrier ≃ₜ S.carrier) (hφ : ∀ x, φ x ∈ S.marked ↔ x ∈ S.marked) :
    PolygonChart S where
  toFun := φ ∘ χ.toFun
  continuousOn := φ.continuous.comp_continuousOn χ.continuousOn
  injOn := φ.injective.comp_injOn χ.injOn
  isOpen_image := by rw [image_comp]; exact φ.isOpenMap _ χ.isOpen_image
  sphere_notMem z hz h := by
    rw [image_comp, comp_apply, φ.injective.mem_set_image] at h
    exact χ.sphere_notMem z hz h
  marked_notMem p hp h := by
    rw [image_comp] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact χ.marked_notMem x ((hφ x).1 hp) hx
  finite_corners := χ.finite_corners.subset fun z hz => ⟨hz.1, (hφ _).1 hz.2⟩

lemma region_map (φ : S.carrier ≃ₜ S.carrier) (hφ : ∀ x, φ x ∈ S.marked ↔ x ∈ S.marked) :
    (χ.map φ hφ).region = φ '' χ.region :=
  image_comp φ χ.toFun (ball 0 1)

lemma corners_map (φ : S.carrier ≃ₜ S.carrier) (hφ : ∀ x, φ x ∈ S.marked ↔ x ∈ S.marked) :
    (χ.map φ hφ).corners = χ.corners :=
  Set.ext fun _ => and_congr_right fun _ => hφ _

variable {χ}

/-- An edge inside a polygon is an arc across the disc between two corners, if the rest of the
skeleton in the polygon is a connected piece which keeps away from it and, unless empty, reaches
two points of the circle. -/
theorem exists_discArc {U : IdealTriangulation S} {e : Fin U.numEdges} {K : Set ℂ}
    (he : χ.region ∩ U.skeleton ⊆ (U.edge e).inner ∪ χ.toFun '' K) (hKb : K ⊆ ball 0 1)
    (hKc : IsPreconnected K)
    (hKe : ∀ x ∈ ball (0 : ℂ) 1, χ.toFun x ∈ (U.edge e).inner → x ∉ closure K)
    (hKend : K.Nonempty → ∀ z, ∃ z' ∈ closure K, ‖z'‖ = 1 ∧ z' ≠ z)
    (hsub : (U.edge e).inner ⊆ χ.region) :
    ∃ u : ℝ → ℂ, IsDiscArc u ∧ u 0 ∈ χ.corners ∧ u 1 ∈ χ.corners ∧
      ∀ s ∈ Icc (0 : ℝ) 1, χ.toFun (u s) = U.edge e s := by
  set a := U.edge e
  obtain ⟨u, huc, hui, hum, h0, h1, hua⟩ := χ.exists_lift a.continuousOn a.zero_mem a.one_mem
    a.injOn fun s hs => hsub (mem_image_of_mem _ hs)
  have hue : χ.toFun ∘ u '' Ioo 0 1 = a.inner :=
    image_congr fun s hs => hua s (Ioo_subset_Icc_self hs)
  have hm0 : χ.toFun (u 0) ∈ S.marked := by
    rw [hua 0 (left_mem_Icc.2 zero_le_one)]; exact a.zero_mem
  have hm1 : χ.toFun (u 1) ∈ S.marked := by
    rw [hua 1 (right_mem_Icc.2 zero_le_one)]; exact a.one_mem
  have hne := lift_ne_of_preconnected he hKb hKc
    (fun s hs => hKe _ (hum hs) (hue.subset ⟨s, hs, rfl⟩)) (fun h => hKend h _) huc hui hum h0 hue
    hm0
  refine ⟨u, ⟨huc, ?_, h0, h1, hum⟩, ⟨mem_sphere_zero_iff_norm.2 h0, hm0⟩,
    ⟨mem_sphere_zero_iff_norm.2 h1, hm1⟩, hua⟩
  have hball : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → u t ≠ z := fun t ht z hz h =>
    (mem_ball_zero_iff.1 (hum ht)).ne (h ▸ hz)
  intro s hs t ht h
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs' <;>
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
  all_goals first
    | rfl
    | exact hui hs' ht' h
    | exact absurd h hne
    | exact absurd h.symm hne
    | exact absurd h.symm (hball _ ht' _ h0)
    | exact absurd h.symm (hball _ ht' _ h1)
    | exact absurd h (hball _ hs' _ h0)
    | exact absurd h (hball _ hs' _ h1)

/-- Two arcs across the disc with the same pair of ends give an isotopy supported in the polygon
which carries the image of the first onto that of the second. -/
theorem exists_isotopy_image {u v : ℝ → ℂ} (hu : IsDiscArc u) (hv : IsDiscArc v)
    (h : s(u 0, u 1) = s(v 0, v 1)) :
    ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
      (∀ x ∉ χ.region, φ x = x) ∧
      φ '' (χ.toFun ∘ u '' Ioo 0 1) = χ.toFun ∘ v '' Ioo 0 1 := by
  suffices key : ∀ w : ℝ → ℂ, IsDiscArc w → u 0 = w 0 → u 1 = w 1 →
      w '' Ioo 0 1 = v '' Ioo 0 1 →
      ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
        (∀ x ∉ χ.region, φ x = x) ∧
        φ '' (χ.toFun ∘ u '' Ioo 0 1) = χ.toFun ∘ v '' Ioo 0 1 by
    rcases Sym2.eq_iff.1 h with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · exact key v hv e₀ e₁ rfl
    · exact key _ hv.reverse (by simpa using e₀) (by simpa using e₁) (image_one_sub_Ioo v)
  intro w hw e₀ e₁ hwv
  obtain ⟨φ, hφ, hfix, hφu⟩ := χ.exists_isotopy hu hw e₀ e₁
  refine ⟨φ, hφ, hfix, ?_⟩
  rw [image_comp χ.toFun v, ← hwv, ← image_comp χ.toFun w, image_image]
  exact image_congr fun s hs => hφu s (Ioo_subset_Icc_self hs)

variable {U : IdealTriangulation S}

/-- Two edges through a polygon: one lies beside the other, and on its far side it has a corner
strictly between its ends. -/
theorem exists_corner_beside (hb : χ.IsBoundedBy U) {e₁ e₂ : Fin U.numEdges} (hne : e₁ ≠ e₂)
    (he : χ.region ∩ U.skeleton ⊆ (U.edge e₁).inner ∪ (U.edge e₂).inner) {u v : ℝ → ℂ}
    (hu : IsDiscArc u) (hv : IsDiscArc v) (hue : χ.toFun ∘ u '' Ioo 0 1 = (U.edge e₁).inner)
    (hve : χ.toFun ∘ v '' Ioo 0 1 = (U.edge e₂).inner) (hu0 : u 0 ∈ χ.corners)
    (hu1 : u 1 ∈ χ.corners) (hv0 : v 0 ∈ χ.corners) (hv1 : v 1 ∈ χ.corners)
    {α β : ℝ} (hαβ : α < β) (hβα : β < α + 2 * π) (h0 : Circle.exp α = u 0)
    (h1 : Circle.exp β = u 1) :
    ∃ γ δ : ℝ, γ < δ ∧
      (α ≤ γ ∧ δ ≤ β ∧ ¬(γ = α ∧ δ = β) ∨
        β ≤ γ ∧ δ ≤ α + 2 * π ∧ ¬(γ = β ∧ δ = α + 2 * π)) ∧
      s((Circle.exp γ : ℂ), (Circle.exp δ : ℂ)) = s(v 0, v 1) ∧
      ∃ θ ∈ Ioo γ δ, χ.toFun (Circle.exp θ) ∈ S.marked := by
  classical
  obtain ⟨P₁, P₂, ⟨hc₁, hi₁, hS₁⟩, ⟨hc₂, hi₂, hS₂⟩, hK, hI, hb₁, hb₂⟩ :=
    exists_sides hu hαβ hβα h0 h1
  set D := closedBall (0 : ℂ) 1 with hD
  have hcb : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ D := fun t =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  have hsph : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  have huv : ∀ x ∈ ball (0 : ℂ) 1, x ∈ u '' Icc 0 1 → x ∉ v '' Icc 0 1 := by
    rintro x hx ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    have hopen : ∀ (w : ℝ → ℂ), IsDiscArc w → ∀ r ∈ Icc (0 : ℝ) 1, w r ∈ ball (0 : ℂ) 1 →
        r ∈ Ioo (0 : ℝ) 1 := fun w hw r hr hwr => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | h
      · exact absurd hw.norm_zero (mem_ball_zero_iff.1 hwr).ne
      · exact absurd hw.norm_one (mem_ball_zero_iff.1 hwr).ne
      · exact h
    exact (U.edge_disjoint hne).notMem_of_mem_left
      (hue.subset (mem_image_of_mem _ (hopen u hu s hs hx)))
      (hve.subset ⟨t, hopen v hv t ht (e ▸ hx), congrArg χ.toFun e⟩)
  have hsk : ∀ x ∈ ball (0 : ℂ) 1, χ.toFun x ∈ U.skeleton →
      x ∈ u '' Icc 0 1 ∪ v '' Icc 0 1 := fun x hx h => by
    rcases he ⟨mem_image_of_mem _ hx, h⟩ with h | h
    · obtain ⟨s, hs, e⟩ := hue.symm.subset h
      exact .inl ⟨s, Ioo_subset_Icc_self hs, χ.injOn (hu.mapsTo hs) hx e⟩
    · obtain ⟨s, hs, e⟩ := hve.symm.subset h
      exact .inr ⟨s, Ioo_subset_Icc_self hs, χ.injOn (hv.mapsTo hs) hx e⟩
  -- the side of `u` that holds `v`, as a polygon with one edge through it
  have key : ∀ (P Q : ℂ → ℂ) (b c : ℝ), ContinuousOn P D → ContinuousOn Q D →
      InjOn P D → InjOn Q D → MapsTo P (ball 0 1) (ball 0 1) → MapsTo Q (ball 0 1) (ball 0 1) →
      P '' D ∩ Q '' D ⊆ u '' Icc 0 1 → u 1 = circularArc β b 0 → circularArc β b 1 = u 0 →
      u 1 = circularArc β c 0 → circularArc β c 1 = u 0 →
      (∀ z : Circle, P z = joinCurve u (circularArc β b) z) →
      (∀ z : Circle, Q z = joinCurve u (circularArc β c) z) →
      P '' D ∪ Q '' D = D → v '' Ioo 0 1 ⊆ P '' ball 0 1 →
      (∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 →
        (∀ r ∈ Ioo x y, χ.toFun (circularArc β b r) ∉ S.marked) →
          InjOn (fun r => χ.toFun (circularArc β b r)) (Ioo x y)) →
      ∃ x y : ℝ, 0 ≤ x ∧ x < y ∧ y ≤ 1 ∧ ¬(x = 0 ∧ y = 1) ∧
        s(circularArc β b x, circularArc β b y) = s(v 0, v 1) ∧
        ∃ r ∈ Ioo x y, χ.toFun (circularArc β b r) ∈ S.marked := by
    intro P Q b c hPc hQc hPi hQi hPb hQb hPQ a0 a1 c0 c1 hPS hQS hPQD hvP hsub
    have hA : ∀ s, (circularArc β b s) ∈ sphere (0 : ℂ) 1 := fun s => hsph _
    have hPu : ∀ s ∈ Icc (0 : ℝ) 1, P (Circle.exp (π * s)) = u s ∧
        Q (Circle.exp (π * s)) = u s := fun s hs => by
      rw [hPS, hQS, joinCurve_exp a0 a1 ⟨hs.1, by linarith [hs.2]⟩,
        joinCurve_exp c0 c1 ⟨hs.1, by linarith [hs.2]⟩]
      simp [joinArcs, hs.2]
    have hPA : ∀ s ∈ Icc (0 : ℝ) 1, P (Circle.exp (π * (1 + s))) = circularArc β b s :=
      fun s hs => by
        rw [hPS, joinCurve_exp a0 a1 ⟨by linarith [hs.1], by linarith [hs.2]⟩,
          joinArcs_one_add a0 hs.1]
    have hPball := notMem_arc_of_mem_image_ball hPi fun s hs => (hPu s hs).1
    have hQball := notMem_arc_of_mem_image_ball hQi fun s hs => (hPu s hs).2
    have hPbs : P '' ball 0 1 ⊆ ball 0 1 := hPb.image_subset
    have hPD : MapsTo P D D := fun z hz => hPQD.subset (Or.inl (mem_image_of_mem P hz))
    have hQD : MapsTo Q D D := fun z hz => hPQD.subset (Or.inr (mem_image_of_mem Q hz))
    -- a point of `v` is in the image of the disc
    have hvD : v '' Icc 0 1 ⊆ P '' D := by
      rw [← closure_Ioo (zero_ne_one' ℝ)]
      refine (ContinuousOn.image_closure
        (by rw [closure_Ioo (zero_ne_one' ℝ)]; exact hv.continuousOn)).trans ?_
      exact closure_minimal (hvP.trans (image_mono ball_subset_closedBall))
        ((isCompact_closedBall _ _).image_of_continuousOn hPc).isClosed
    have hbeyond : χ.toFun '' (Q '' ball 0 1) ⊆ (χ.toFun '' (P '' ball 0 1) ∪ U.skeleton)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩ (⟨x, hx, e'⟩ | h)
      · have hxy : x = y := χ.injOn (hPbs hx) (hQb.image_subset hy) e'
        subst hxy
        exact hQball x hy
          (hPQ ⟨image_mono ball_subset_closedBall hx, image_mono ball_subset_closedBall hy⟩)
      · refine hQball y hy ((hsk y (hQb.image_subset hy) h).elim id fun hyv => ?_)
        exact hPQ ⟨hvD hyv, image_mono ball_subset_closedBall hy⟩
    have hclQ : ∀ z ∈ D, χ.toFun (Q z) ∈
        closure (χ.toFun '' (P '' ball 0 1) ∪ U.skeleton)ᶜ := fun z hz => by
      refine closure_mono (image_comp χ.toFun Q (ball 0 1) ▸ hbeyond) ?_
      refine (((χ.continuousOn.comp hQc hQD) z hz).mono ball_subset_closedBall).mem_closure_image ?_
      rwa [hD, ← closure_ball (0 : ℂ) one_ne_zero] at hz
    have hLo : IsOpen (χ.toFun ∘ P '' ball 0 1) := by
      rw [image_comp]
      exact χ.isOpen_image_of_subset_ball (isOpen_image_of_continuousOn_injOn (E := ℂ) isOpen_ball
        (hPc.mono ball_subset_closedBall) (hPi.mono ball_subset_closedBall)) hPbs
    let ψ : PolygonChart S :=
      { toFun := χ.toFun ∘ P
        continuousOn := χ.continuousOn.comp hPc hPD
        injOn := χ.injOn.comp (hPi.mono ball_subset_closedBall) hPb
        isOpen_image := hLo
        sphere_notMem := fun z hz ⟨w, hw, e⟩ => by
          have hzw := hPi (sphere_subset_closedBall hz) (ball_subset_closedBall hw)
            (χ.eq_of_apply_eq (hPD (sphere_subset_closedBall hz)) (hPb hw) e.symm)
          exact (mem_ball_zero_iff.1 (hzw ▸ hw)).ne (mem_sphere_zero_iff_norm.1 hz)
        marked_notMem := fun p hp h => by
          rw [image_comp] at h
          exact χ.marked_notMem p hp (image_mono hPbs h)
        finite_corners := by
          refine Set.Finite.of_finite_image (f := P) ?_ (hPi.mono fun z hz =>
            sphere_subset_closedBall hz.1)
          refine χ.finite_corners.subset ?_
          rintro _ ⟨z, hz, rfl⟩
          exact χ.mem_corners (hPD (sphere_subset_closedBall hz.1)) hz.2 }
    -- the pieces of the circle of the new polygon
    have hpieces : ∀ θ : ℝ, ∀ m : ℤ, θ ∈ Icc ((m : ℝ) * π) ((m + 1) * π) →
        (Even m ∧ P (Circle.exp θ) = u (θ / π - m)) ∨
          (¬Even m ∧ P (Circle.exp θ) = circularArc β b (θ / π - m)) := by
      intro θ m hθ
      have hr : θ / π - m ∈ Icc (0 : ℝ) 1 := by
        constructor
        · rw [sub_nonneg, le_div_iff₀ Real.pi_pos]; exact hθ.1
        · rw [sub_le_iff_le_add, div_le_iff₀ Real.pi_pos]; linarith [hθ.2]
      rcases Int.even_or_odd m with hm | hm
      · refine .inl ⟨hm, ?_⟩
        rw [← (hPu _ hr).1]
        obtain ⟨k, hk⟩ := hm
        refine congrArg (fun z : Circle => P z) (Circle.exp_eq_exp.2 ⟨k, ?_⟩)
        have : (m : ℝ) = 2 * k := by exact_mod_cast (by omega : m = 2 * k)
        rw [this]
        field_simp
        ring
      · refine .inr ⟨Int.not_even_iff_odd.2 hm, ?_⟩
        rw [← hPA _ hr]
        obtain ⟨k, hk⟩ := hm
        refine congrArg (fun z : Circle => P z) (Circle.exp_eq_exp.2 ⟨k, ?_⟩)
        have : (m : ℝ) = 2 * k + 1 := by exact_mod_cast (by omega : m = 2 * k + 1)
        rw [this]
        field_simp
        ring
    have hψb : ψ.IsBoundedBy U := by
      refine ⟨fun z hz => ?_, ?_, fun z hz hm => ?_⟩
      · obtain ⟨x, hx, he'⟩ := exists_exp_pi_mul_eq ⟨z, hz⟩
        obtain rfl : z = Circle.exp (π * x) := (congrArg Subtype.val he').symm
        show χ.toFun (P _) ∈ U.skeleton
        rcases le_or_gt x 1 with h | h
        · rw [(hPu x ⟨hx.1, h⟩).1]
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (⟨hx.1, h⟩ : x ∈ Icc (0 : ℝ) 1) with
            rfl | rfl | hx'
          · exact .inl hu0.2
          · exact .inl hu1.2
          · exact .inr (mem_iUnion.2 ⟨e₁, hue ▸ ⟨x, hx', rfl⟩⟩)
        · rw [show π * x = π * (1 + (x - 1)) by ring, hPA _ ⟨by linarith, by linarith [hx.2]⟩]
          exact hb.mem_skeleton _ (hA _)
      · intro a a' haa' _ hno
        set m := ⌊a / π⌋
        have hm1 : (m : ℝ) * π ≤ a := (le_div_iff₀ Real.pi_pos).1 (Int.floor_le _)
        have hm2 : a < (m + 1) * π := (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one _)
        have hend : a' ≤ (m + 1) * π := by
          by_contra! hlt
          refine hno ((m + 1) * π) ⟨hm2, hlt⟩ ?_
          show χ.toFun (P _) ∈ S.marked
          rcases hpieces ((m + 1) * π) m ⟨by linarith [Real.pi_pos], le_rfl⟩ with ⟨-, e⟩ | ⟨-, e⟩
          · rw [e, show ((m : ℝ) + 1) * π / π - m = 1 by field_simp; ring]
            exact hu1.2
          · rw [e, show ((m : ℝ) + 1) * π / π - m = 1 by field_simp; ring, a1]
            exact hu0.2
        have hin : ∀ θ ∈ Ioo a a', θ ∈ Icc ((m : ℝ) * π) ((m + 1) * π) := fun θ hθ =>
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have hconv : ∀ θ ∈ Ioo a a', θ / π - m ∈ Ioo (a / π - m) (a' / π - m) := fun θ hθ =>
          ⟨sub_lt_sub_right (div_lt_div_of_pos_right hθ.1 Real.pi_pos) _,
            sub_lt_sub_right (div_lt_div_of_pos_right hθ.2 Real.pi_pos) _⟩
        have hx0 : 0 ≤ a / π - m := by rw [sub_nonneg, le_div_iff₀ Real.pi_pos]; exact hm1
        have hy1 : a' / π - m ≤ 1 := by
          rw [sub_le_iff_le_add, div_le_iff₀ Real.pi_pos]; linarith
        intro s hs t ht h
        change χ.toFun (P (Circle.exp s)) = χ.toFun (P (Circle.exp t)) at h
        have hfin : s / π - m = t / π - m → s = t := fun e => by
          field_simp at e; linarith
        by_cases hev : Even m
        · have hu' : ∀ θ ∈ Ioo a a', P (Circle.exp θ) = u (θ / π - m) := fun θ hθ =>
            ((hpieces θ m (hin θ hθ)).resolve_right fun e => e.1 hev).2
          rw [hu' s hs, hu' t ht] at h
          have mem : ∀ θ ∈ Ioo a a', θ / π - m ∈ Ioo (0 : ℝ) 1 := fun θ hθ =>
            ⟨hx0.trans_lt (hconv θ hθ).1, (hconv θ hθ).2.trans_le hy1⟩
          exact hfin (hu.injOn (Ioo_subset_Icc_self (mem s hs)) (Ioo_subset_Icc_self (mem t ht))
            (χ.injOn (hu.mapsTo (mem s hs)) (hu.mapsTo (mem t ht)) h))
        · have hu' : ∀ θ ∈ Ioo a a', P (Circle.exp θ) = circularArc β b (θ / π - m) :=
            fun θ hθ => ((hpieces θ m (hin θ hθ)).resolve_left fun e => hev e.1).2
          rw [hu' s hs, hu' t ht] at h
          refine hfin (hsub (a / π - m) (a' / π - m) hx0
            (sub_lt_sub_right (div_lt_div_of_pos_right haa' Real.pi_pos) _) hy1
            (fun r hr => ?_) (hconv s hs) (hconv t ht) h)
          have hθ : (r + m) * π ∈ Ioo a a' := by
            constructor
            · have := (sub_lt_iff_lt_add.1 hr.1)
              rwa [div_lt_iff₀ Real.pi_pos] at this
            · have := (lt_sub_iff_add_lt.1 hr.2)
              rwa [lt_div_iff₀ Real.pi_pos] at this
          have := hno _ hθ
          change χ.toFun (P _) ∉ S.marked at this
          rwa [hu' _ hθ, show (r + m) * π / π - m = r by field_simp; ring] at this
      · obtain ⟨x, hx, he'⟩ := exists_exp_pi_mul_eq ⟨z, hz⟩
        obtain rfl : z = Circle.exp (π * x) := (congrArg Subtype.val he').symm
        simp only [ψ, comp_apply] at hm ⊢
        rcases le_or_gt x 1 with h | h
        · refine .inr (.inr ?_)
          rw [(hPu x ⟨hx.1, h⟩).1, ← (hPu x ⟨hx.1, h⟩).2, PolygonChart.region, image_comp]
          exact hclQ _ (hcb _)
        · have hs : x - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
          have he₀ : P (Circle.exp (π * x)) = circularArc β b (x - 1) := by
            rw [show π * x = π * (1 + (x - 1)) by ring, hPA _ hs]
          rw [he₀] at hm ⊢
          rcases hb.other_side _ (hA _) hm with h' | ⟨w, hw, hwz, e'⟩ | h'
          · exact .inl h'
          · rcases hPQD.symm.subset (sphere_subset_closedBall hw) with
              ⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩
            · refine .inr (.inl ⟨z', ?_, fun e => hwz (e ▸ he₀), e'⟩)
              rw [hD, ← ball_union_sphere] at hz'
              exact hz'.resolve_left fun hzb =>
                (mem_ball_zero_iff.1 (hPb hzb)).ne (mem_sphere_zero_iff_norm.1 hw)
            · refine .inr (.inr ?_)
              rw [← e', PolygonChart.region, image_comp]
              exact hclQ z' hz'
          · refine .inr (.inr (closure_mono (compl_subset_compl.2
              (union_subset_union_left _ ?_)) h'))
            rw [PolygonChart.region, image_comp]
            exact image_mono hPbs
    have hψe : ψ.region ∩ U.skeleton ⊆ (U.edge e₂).inner := by
      rintro _ ⟨⟨z, hz, rfl⟩, h⟩
      rcases hsk _ (hPb hz) h with h' | ⟨s, hs, e⟩
      · exact absurd h' (hPball _ (mem_image_of_mem P hz))
      · refine hve.subset ⟨s, ?_, congrArg χ.toFun e⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
        · exact absurd hv.norm_zero (e ▸ mem_ball_zero_iff.1 (hPb hz)).ne
        · exact absurd hv.norm_one (e ▸ mem_ball_zero_iff.1 (hPb hz)).ne
        · exact h
    -- the edge beside, read in the new polygon
    let w : ℝ → ℂ := invFunOn P D ∘ v
    have hwv : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ D ∧ P (w s) = v s := fun s hs =>
      ⟨invFunOn_mem (hvD (mem_image_of_mem v hs)), invFunOn_eq (hvD (mem_image_of_mem v hs))⟩
    have hwsph : ∀ s ∈ Icc (0 : ℝ) 1, ‖v s‖ = 1 → ∃ x ∈ Icc (0 : ℝ) 1,
        w s = Circle.exp (π * (1 + x)) := by
      intro s hs hn
      have h := (hwv s hs).1
      rw [hD, ← ball_union_sphere] at h
      rcases h with h | h
      · have := mem_ball_zero_iff.1 (hPb h)
        rw [(hwv s hs).2, hn] at this
        exact absurd this (lt_irrefl _)
      obtain ⟨x, hx, he'⟩ := exists_exp_pi_mul_eq ⟨_, h⟩
      have hx' : w s = Circle.exp (π * x) := (congrArg Subtype.val he').symm
      rcases lt_or_ge x 1 with h1 | h1
      · rcases hx.1.eq_or_lt with rfl | h0
        · refine ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
          rw [hx', mul_zero, show π * (1 + 1) = 2 * π by ring, Circle.exp_two_pi, Circle.exp_zero]
        · exfalso
          have hP' := (hPu x ⟨hx.1, h1.le⟩).1
          rw [← hx', (hwv s hs).2] at hP'
          rw [hP'] at hn
          exact (mem_ball_zero_iff.1 (hu.mapsTo ⟨h0, h1⟩)).ne hn
      · exact ⟨x - 1, ⟨by linarith, by linarith [hx.2]⟩, by rw [hx']; ring_nf⟩
    have hwarc : IsDiscArc w := by
      refine ⟨(continuousOn_invFunOn_of_isCompact (isCompact_closedBall _ _) hPc hPi).comp
        hv.continuousOn fun s hs => hvD (mem_image_of_mem v hs), fun s hs t ht e => ?_, ?_, ?_,
        fun s hs => ?_⟩
      · exact hv.injOn hs ht (by rw [← (hwv s hs).2, ← (hwv t ht).2, e])
      · obtain ⟨x, -, hx⟩ := hwsph 0 (left_mem_Icc.2 zero_le_one) hv.norm_zero
        rw [hx, Circle.norm_coe]
      · obtain ⟨x, -, hx⟩ := hwsph 1 (right_mem_Icc.2 zero_le_one) hv.norm_one
        rw [hx, Circle.norm_coe]
      · obtain ⟨z, hz, hzv⟩ := hvP (mem_image_of_mem v hs)
        have := hPi (ball_subset_closedBall hz) (hwv s (Ioo_subset_Icc_self hs)).1
          (hzv.trans (hwv s (Ioo_subset_Icc_self hs)).2.symm)
        exact this ▸ hz
    obtain ⟨x₀, hx₀, hw0⟩ := hwsph 0 (left_mem_Icc.2 zero_le_one) hv.norm_zero
    obtain ⟨x₁, hx₁, hw1⟩ := hwsph 1 (right_mem_Icc.2 zero_le_one) hv.norm_one
    have hend : ∀ (x : ℝ) (s : ℝ), x ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
        w s = Circle.exp (π * (1 + x)) → circularArc β b x = v s := fun x s hx hs e => by
      rw [← hPA x hx, ← e, (hwv s hs).2]
    have main : ∀ (w' : ℝ → ℂ) (x y : ℝ), IsDiscArc w' →
        ψ.toFun ∘ w' '' Ioo 0 1 = (U.edge e₂).inner →
        x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x < y →
        w' 0 = Circle.exp (π * (1 + x)) → w' 1 = Circle.exp (π * (1 + y)) →
        s(circularArc β b x, circularArc β b y) = s(v 0, v 1) →
        χ.toFun (circularArc β b x) ∈ S.marked → χ.toFun (circularArc β b y) ∈ S.marked →
        ∃ x y : ℝ, 0 ≤ x ∧ x < y ∧ y ≤ 1 ∧ ¬(x = 0 ∧ y = 1) ∧
          s(circularArc β b x, circularArc β b y) = s(v 0, v 1) ∧
          ∃ r ∈ Ioo x y, χ.toFun (circularArc β b r) ∈ S.marked := by
      intro w' x y hw' hw'e hx hy hxy hwx hwy hpair hmx hmy
      obtain ⟨⟨θ, hθ, hθm⟩, θ', hθ', hθ'm⟩ := exists_corner_between hψb hψe hw' hw'e
        (by rw [hwx]; show χ.toFun (P _) ∈ _; rw [hPA x hx]; exact hmx)
        (by rw [hwy]; show χ.toFun (P _) ∈ _; rw [hPA y hy]; exact hmy)
        (α := π * (1 + x)) (β := π * (1 + y)) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, hx.1, hy.2]) hwx.symm hwy.symm
      have hr : θ / π - 1 ∈ Ioo x y := by
        constructor
        · rw [lt_sub_iff_add_lt, lt_div_iff₀ Real.pi_pos]; linarith [hθ.1]
        · rw [sub_lt_iff_lt_add, div_lt_iff₀ Real.pi_pos]; linarith [hθ.2]
      refine ⟨x, y, hx.1, hxy, hy.2, ?_, hpair, _, hr, ?_⟩
      · rintro ⟨rfl, rfl⟩
        have hm : θ' / π - 2 ∈ Ioo (0 : ℝ) 1 := by
          constructor
          · rw [lt_sub_iff_add_lt, lt_div_iff₀ Real.pi_pos]; linarith [hθ'.1]
          · rw [sub_lt_iff_lt_add, div_lt_iff₀ Real.pi_pos]; linarith [hθ'.2]
        have he : P (Circle.exp θ') = u (θ' / π - 2) := by
          rcases hpieces θ' 2 ⟨by push_cast; linarith [hθ'.1],
              by push_cast; linarith [hθ'.2]⟩ with h | h
          · simpa using h.2
          · exact absurd (by decide : Even (2 : ℤ)) h.1
        change χ.toFun (P _) ∈ S.marked at hθ'm
        rw [he] at hθ'm
        exact χ.marked_notMem _ hθ'm ⟨_, hu.mapsTo hm, rfl⟩
      · change χ.toFun (P _) ∈ S.marked at hθm
        rwa [show θ = π * (1 + (θ / π - 1)) by field_simp; ring,
          hPA _ ⟨hx.1.trans hr.1.le, hr.2.le.trans hy.2⟩] at hθm
    have e0 := hend x₀ 0 hx₀ (left_mem_Icc.2 zero_le_one) hw0
    have e1 := hend x₁ 1 hx₁ (right_mem_Icc.2 zero_le_one) hw1
    have hwe : ψ.toFun ∘ w '' Ioo 0 1 = (U.edge e₂).inner := by
      rw [← hve]
      exact image_congr fun s hs => congrArg χ.toFun (hwv s (Ioo_subset_Icc_self hs)).2
    rcases lt_trichotomy x₀ x₁ with h | h | h
    · exact main w x₀ x₁ hwarc hwe hx₀ hx₁ h hw0 hw1 (by rw [e0, e1]) (e0 ▸ hv0.2) (e1 ▸ hv1.2)
    · subst h
      exact absurd (hwarc.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        (hw0.trans hw1.symm)) zero_ne_one
    · exact main _ x₁ x₀ hwarc.reverse ((image_one_sub_Ioo (ψ.toFun ∘ w)).trans hwe) hx₁ hx₀ h
        (by simpa using hw1) (by simpa using hw0) (by rw [e0, e1]; exact Sym2.eq_swap)
        (e1 ▸ hv1.2) (e0 ▸ hv0.2)
  have e₀ : ∀ b, u 1 = circularArc β b 0 := fun b => by simp [circularArc, h1]
  have e₁' : circularArc β α 1 = u 0 := by simp [circularArc, h0]
  have e₂' : circularArc β (α + 2 * π) 1 = u 0 := by simp [circularArc, Circle.exp_add, h0]
  -- which side holds `v`
  have hside : v '' Ioo 0 1 ⊆ P₁ '' ball 0 1 ∨ v '' Ioo 0 1 ⊆ P₂ '' ball 0 1 := by
    have hop : ∀ P : ℂ → ℂ, ContinuousOn P D → InjOn P D → IsOpen (P '' ball 0 1) :=
      fun P hc hi => isOpen_image_of_continuousOn_injOn (E := ℂ) isOpen_ball
        (hc.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall)
    have hnu : ∀ (P : ℂ → ℂ) (b : ℝ), InjOn P D → u 1 = circularArc β b 0 →
        circularArc β b 1 = u 0 → (∀ z : Circle, P z = joinCurve u (circularArc β b) z) →
        ∀ x ∈ P '' ball 0 1, x ∉ u '' Icc 0 1 := by
      intro P b hi a0 a1 hS
      refine notMem_arc_of_mem_image_ball hi fun s hs => ?_
      rw [hS, joinCurve_exp a0 a1 ⟨hs.1, by linarith [hs.2]⟩]
      simp [joinArcs, hs.2]
    have hcov : v '' Ioo 0 1 ⊆ P₁ '' ball 0 1 ∪ P₂ '' ball 0 1 := by
      rintro _ ⟨s, hs, rfl⟩
      have hball : v s ∈ ball (0 : ℂ) 1 := hv.mapsTo hs
      have hnot : v s ∉ u '' Icc 0 1 := fun h =>
        huv _ hball h (mem_image_of_mem v (Ioo_subset_Icc_self hs))
      have hpick : ∀ (P : ℂ → ℂ) (b : ℝ), u 1 = circularArc β b 0 → circularArc β b 1 = u 0 →
          (∀ z : Circle, P z = joinCurve u (circularArc β b) z) →
          v s ∈ P '' D → v s ∈ P '' ball 0 1 := by
        rintro P b a0 a1 hS ⟨z, hz, e⟩
        rw [hD, ← ball_union_sphere] at hz
        refine ⟨z, hz.resolve_right fun hz' => ?_, e⟩
        have hr : P z ∈ u '' Icc 0 1 ∪ circularArc β b '' Icc 0 1 := by
          rw [← range_joinCurve a0 a1, hS ⟨z, hz'⟩]
          exact mem_range_self _
        rcases hr with hr | ⟨r, -, hr⟩
        · exact hnot (e ▸ hr)
        · rw [e] at hr
          exact (mem_ball_zero_iff.1 hball).ne (hr ▸ Circle.norm_coe _)
      rcases hK.symm.subset (ball_subset_closedBall hball) with h | h
      exacts [.inl (hpick P₁ α (e₀ _) e₁' hS₁ h), .inr (hpick P₂ _ (e₀ _) e₂' hS₂ h)]
    exact (isPreconnected_Ioo.image v (hv.continuousOn.mono Ioo_subset_Icc_self)
      ).subset_or_subset (hop P₁ hc₁ hi₁) (hop P₂ hc₂ hi₂)
      (disjoint_left.2 fun x h₁ h₂ => hnu P₁ α hi₁ (e₀ _) e₁' hS₁ x h₁
        (hI ⟨image_mono ball_subset_closedBall h₁, image_mono ball_subset_closedBall h₂⟩)) hcov
  have hsub : ∀ a c : ℝ, a < c → c ≤ a + 2 * π →
      (∀ θ ∈ Ioo a c, χ.toFun (Circle.exp θ) ∉ S.marked) →
      InjOn (fun θ => χ.toFun (Circle.exp θ)) (Ioo a c) := hb.injOn_arc
  rcases hside with hside | hside
  · obtain ⟨x, y, hx, hxy, hy, hnot, hpair, r, hr, hm⟩ := key P₁ P₂ α (α + 2 * π) hc₁ hc₂ hi₁ hi₂
      hb₁ hb₂ hI (e₀ _) e₁' (e₀ _) e₂' hS₁ hS₂ hK hside fun x y hx hxy hy hno s hs t ht e => by
        have := hsub (β + y * (α - β)) (β + x * (α - β)) (by nlinarith) (by nlinarith)
          (fun θ hθ => by
            have hθ' : β + (β - θ) / (β - α) * (α - β) = θ := by
              field_simp [show β - α ≠ 0 by linarith]
              ring
            have := hno ((β - θ) / (β - α)) ⟨(lt_div_iff₀ (by linarith)).2 (by nlinarith [hθ.2]),
              (div_lt_iff₀ (by linarith)).2 (by nlinarith [hθ.1])⟩
            rwa [circularArc, hθ'] at this)
          (x₁ := β + s * (α - β)) ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
          (x₂ := β + t * (α - β)) ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩ e
        nlinarith
    refine ⟨β + y * (α - β), β + x * (α - β), by nlinarith, .inl ⟨by nlinarith, by nlinarith,
      fun e => hnot ⟨by nlinarith [e.2], by nlinarith [e.1]⟩⟩, ?_,
      β + r * (α - β), ⟨by nlinarith [hr.2], by nlinarith [hr.1]⟩, hm⟩
    rw [← hpair, circularArc, circularArc]
    exact Sym2.eq_swap
  · obtain ⟨x, y, hx, hxy, hy, hnot, hpair, r, hr, hm⟩ := key P₂ P₁ (α + 2 * π) α hc₂ hc₁ hi₂ hi₁
      hb₂ hb₁ ((inter_comm _ _).trans_subset hI) (e₀ _) e₂' (e₀ _) e₁' hS₂ hS₁
      ((union_comm _ _).trans hK) hside fun x y hx hxy hy hno s hs t ht e => by
        have := hsub (β + x * (α + 2 * π - β)) (β + y * (α + 2 * π - β)) (by nlinarith)
          (by nlinarith)
          (fun θ hθ => by
            have hθ' : β + (θ - β) / (α + 2 * π - β) * (α + 2 * π - β) = θ := by
              field_simp [show α + 2 * π - β ≠ 0 by linarith]
              ring
            have := hno ((θ - β) / (α + 2 * π - β))
              ⟨(lt_div_iff₀ (by linarith)).2 (by nlinarith [hθ.1]),
                (div_lt_iff₀ (by linarith)).2 (by nlinarith [hθ.2])⟩
            rwa [circularArc, hθ'] at this)
          (x₁ := β + s * (α + 2 * π - β)) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
          (x₂ := β + t * (α + 2 * π - β)) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ e
        nlinarith
    refine ⟨β + x * (α + 2 * π - β), β + y * (α + 2 * π - β), by nlinarith,
      .inr ⟨by nlinarith, by nlinarith, fun e => hnot ⟨by nlinarith [e.1], by nlinarith [e.2]⟩⟩,
      ?_, β + r * (α + 2 * π - β), ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩, hm⟩
    rw [← hpair, circularArc, circularArc]

end PolygonChart

end Canon

end
