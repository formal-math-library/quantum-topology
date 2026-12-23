/-
Curves of the plane, of the punctured plane and of the torus that bound a disc: consequences of
the Schoenflies theorem.
-/
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.PuncturedPlane
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Surface.CurveToCircle

/-!
# Simple closed curves of the plane, the punctured plane and the torus

The Schoenflies theorem of `Canon.Lemmas.Jordan` and its consequences, read for the notions of
`Canon.Surface.Curve` and `Canon.Surface.Multicurve`.

* In the plane every simple closed curve bounds a disc
  (`Surface.IsSimpleClosedCurve.boundsDisk_complex`), so the only multicurve of the plane is the
  empty one (`Surface.isMulticurve_complex_iff`).
* On the torus `Circle × Circle` a simple closed curve bounds a disc exactly when it is
  null-homotopic (`Surface.boundsDisk_torus_iff`).  A simple closed curve of the torus that does
  not bound a disc is the image of the circle `Circle × {1}` under a homeomorphism of the torus
  (`Surface.IsSimpleClosedCurve.exists_homeomorph_image_torus`), and two disjoint such curves are
  ambient isotopic (`Surface.ambientIsotopic_torus_of_disjoint`).
* In the punctured plane `{z : ℂ // z ≠ 0}`, an open annulus, a simple closed curve that does not
  bound a disc goes around the puncture and is ambient isotopic to the unit circle
  (`Surface.IsSimpleClosedCurve.ambientIsotopic_punctured_plane_unit_circle`).  Every multicurve
  is ambient isotopic to the concentric circles of radii `1`, `2`, …, `2 ^ (n - 1)`, where `n`
  is the number of its connected components (`Surface.IsMulticurve.ambientIsotopic_concentric`);
  so two multicurves are isotopic exactly when they have the same number of components
  (`Surface.isotopic_punctured_plane_iff`) and the isotopy classes of multicurves correspond to
  the natural numbers (`Surface.bijective_mk_concentric`).

The last point rests on `Surface.exists_isotopy_concentric`: finitely many pairwise disjoint
Jordan curves around the origin are made round and concentric, the outermost one first, by an
isotopy of the plane that fixes the origin.
-/

open Topology Set

namespace Surface

/-- **The Schoenflies theorem.** Every simple closed curve of the plane bounds a disc. -/
theorem IsSimpleClosedCurve.boundsDisk_complex {C : Set ℂ} (h : IsSimpleClosedCurve C) :
    BoundsDisk C := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨f, hf, himg, -⟩ := Jordan.exists_isEmbedding_closedBall hγ.continuous hγ.injective
  exact ⟨f, hf, himg⟩

/-- In the plane the curves that bound a disc are exactly the simple closed curves. -/
theorem boundsDisk_complex_iff {C : Set ℂ} : BoundsDisk C ↔ IsSimpleClosedCurve C :=
  ⟨BoundsDisk.isSimpleClosedCurve, IsSimpleClosedCurve.boundsDisk_complex⟩

/-- The only multicurve of the plane is the empty one. -/
theorem isMulticurve_complex_iff {C : Set ℂ} : IsMulticurve C ↔ C = ∅ := by
  constructor
  · rintro ⟨n, c, hc, -, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact iUnion_of_empty c
    · exact absurd (hc ⟨0, hn⟩).1.boundsDisk_complex (hc ⟨0, hn⟩).2
  · rintro rfl
    exact isMulticurve_empty

/-- On the torus a null-homotopic simple closed curve bounds a disc. -/
theorem IsContractibleCurve.boundsDisk_torus {C : Set (Circle × Circle)}
    (h : IsContractibleCurve C) : BoundsDisk C := by
  obtain ⟨γ, hγ, rfl, hnull⟩ := h
  obtain ⟨f, hf, himg⟩ :=
    Jordan.exists_isEmbedding_closedBall_torus γ.continuous hγ.injective hnull
  exact ⟨f, hf, himg⟩

/-- On the torus the curves that bound a disc are exactly the null-homotopic simple closed
curves. -/
theorem boundsDisk_torus_iff {C : Set (Circle × Circle)} :
    BoundsDisk C ↔ IsContractibleCurve C :=
  ⟨BoundsDisk.isContractibleCurve, IsContractibleCurve.boundsDisk_torus⟩

/-- **Change of coordinates on the torus.** A simple closed curve of the torus that does not
bound a disc is the image of the circle `Circle × {1}` under a homeomorphism of the torus. -/
theorem IsSimpleClosedCurve.exists_homeomorph_image_torus {C : Set (Circle × Circle)}
    (h : IsSimpleClosedCurve C) (hC : ¬ BoundsDisk C) :
    ∃ e : Circle × Circle ≃ₜ Circle × Circle, e '' {p | p.2 = 1} = C := by
  obtain ⟨γ, hγ, rfl⟩ := h
  have hess : ¬ (⟨γ, hγ.continuous⟩ : C(Circle, Circle × Circle)).Nullhomotopic := fun hn =>
    hC (IsContractibleCurve.boundsDisk_torus ⟨⟨γ, hγ.continuous⟩, hγ, rfl, hn⟩)
  obtain ⟨e, he⟩ :=
    Jordan.exists_homeomorph_torus_image_meridian hγ.continuous hγ.injective hess
  refine ⟨e, ?_⟩
  rw [← he]
  congr 1
  ext p
  simp

/-- A simple closed curve of the torus that does not bound a disc and misses the circle
`Circle × {1}` is ambient isotopic to that circle. -/
theorem IsSimpleClosedCurve.ambientIsotopic_torus_meridian {C : Set (Circle × Circle)}
    (h : IsSimpleClosedCurve C) (hC : ¬ BoundsDisk C)
    (hdisj : Disjoint C {p : Circle × Circle | p.2 = 1}) :
    Knot.AmbientIsotopic C {p : Circle × Circle | p.2 = 1} := by
  obtain ⟨γ, hγ, rfl⟩ := h
  have hess : ¬ (⟨γ, hγ.continuous⟩ : C(Circle, Circle × Circle)).Nullhomotopic := fun hn =>
    hC (IsContractibleCurve.boundsDisk_torus ⟨⟨γ, hγ.continuous⟩, hγ, rfl, hn⟩)
  have hmiss : ∀ ζ, (γ ζ).2 ≠ 1 := fun ζ hζ => hdisj.le_bot ⟨mem_range_self ζ, hζ⟩
  exact Jordan.exists_isotopy_of_disjoint_meridian hγ.continuous hγ.injective 1 hmiss hess

/-- Two disjoint simple closed curves of the torus, neither of which bounds a disc, are ambient
isotopic. -/
theorem ambientIsotopic_torus_of_disjoint {C D : Set (Circle × Circle)}
    (hC : IsSimpleClosedCurve C) (hC' : ¬ BoundsDisk C) (hD : IsSimpleClosedCurve D)
    (hD' : ¬ BoundsDisk D) (hdisj : Disjoint C D) : Knot.AmbientIsotopic C D := by
  obtain ⟨e, rfl⟩ := hD.exists_homeomorph_image_torus hD'
  have hCe : e '' (e.symm '' C) = C := by
    rw [← image_comp, e.self_comp_symm, image_id]
  have h1 : IsSimpleClosedCurve (e.symm '' C) :=
    (isSimpleClosedCurve_image_homeomorph e.symm C).2 hC
  have h2 : ¬ BoundsDisk (e.symm '' C) := fun hb =>
    hC' ((boundsDisk_image_homeomorph e.symm C).1 hb)
  have h3 : Disjoint (e.symm '' C) {p : Circle × Circle | p.2 = 1} := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hp
    exact hdisj.le_bot ⟨hx, ⟨e.symm x, hp, e.apply_symm_apply x⟩⟩
  have := (h1.ambientIsotopic_torus_meridian h2 h3).image e
  rwa [hCe] at this

/-! ### Nested curves around the origin -/

section Nested

open Metric Jordan

/-- A Jordan curve is connected. -/
theorem isConnected_of_isJordanCurve {J : Set ℂ} (hJ : IsJordanCurve J) : IsConnected J := by
  obtain ⟨γ, hγ, -, rfl⟩ := hJ
  exact isConnected_range hγ

/-- Two disjoint Jordan curves that both go around the origin are nested. -/
theorem subset_inside_or_subset_inside {J J' : Set ℂ} (hJ : IsJordanCurve J)
    (hJ' : IsJordanCurve J') (h0 : (0 : ℂ) ∈ inside J) (h0' : (0 : ℂ) ∈ inside J')
    (hd : Disjoint J J') : J ⊆ inside J' ∨ J' ⊆ inside J := by
  rcases subset_inside_or_subset_outside (isConnected_of_isJordanCurve hJ).isPreconnected hd
    with h | h
  · exact Or.inl h
  rcases subset_inside_or_subset_outside (isConnected_of_isJordanCurve hJ').isPreconnected
    hd.symm with h' | h'
  · exact Or.inr h'
  exfalso
  have hcell : IsPreconnected (cell J) := by
    rw [hJ.cell_eq_closure]
    exact hJ.isConnected_inside.isPreconnected.closure
  have hdc : Disjoint (cell J) J' := by
    rw [cell, disjoint_union_left]
    exact ⟨(disjoint_inside_outside J).mono_right h', hd⟩
  have hsub : cell J ⊆ inside J' :=
    subset_inside_of_isPreconnected hcell hdc (inside_subset_cell J h0) h0'
  obtain ⟨x, hx⟩ := hJ.nonempty
  exact (disjoint_inside_outside J').le_bot ⟨hsub (subset_cell J hx), h hx⟩

/-- The inside of a Jordan curve lies in the open disc whose radius is the largest norm of a
point of the curve. -/
theorem norm_lt_of_mem_inside {J : Set ℂ} (hJ : IsJordanCurve J) {M : ℝ}
    (hM : ∀ w ∈ J, ‖w‖ ≤ M) {z : ℂ} (hz : z ∈ inside J) : ‖z‖ < M := by
  have hsub : inside J ⊆ closedBall (0 : ℂ) M := by
    intro w hw
    by_contra hcon
    exact (disjoint_inside_outside J).le_bot
      ⟨hw, compl_closedBall_subset_outside (fun u hu => mem_closedBall_zero_iff.2 (hM u hu)) hcon⟩
  have hM0 : M ≠ 0 := by
    rintro rfl
    have hz0 : z = 0 := by simpa using hsub hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ.isOpen_inside z hz
    have : ((ε / 2 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 0 := hsub (hball (by
      rw [hz0, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith))
    rw [closedBall_zero, mem_singleton_iff, Complex.ofReal_eq_zero] at this
    linarith
  have := interior_maximal hsub hJ.isOpen_inside hz
  rwa [interior_closedBall (0 : ℂ) hM0, mem_ball_zero_iff] at this

/-- Among finitely many pairwise disjoint Jordan curves around the origin one is outermost: all
the others lie inside it. -/
theorem exists_outermost {s : Finset (Set ℂ)} (hs : s.Nonempty)
    (h : ∀ J ∈ s, IsJordanCurve J ∧ (0 : ℂ) ∈ inside J)
    (hd : (s : Set (Set ℂ)).Pairwise Disjoint) :
    ∃ J₀ ∈ s, ∀ J ∈ s, J ≠ J₀ → J ⊆ inside J₀ := by
  have hmax : ∀ J ∈ s, ∃ z ∈ J, ∀ w ∈ J, ‖w‖ ≤ ‖z‖ := fun J hJ =>
    (h J hJ).1.isCompact.exists_isMaxOn (h J hJ).1.nonempty continuous_norm.continuousOn
  choose! p hp hpmax using hmax
  obtain ⟨J₀, hJ₀, hJ₀max⟩ := s.exists_max_image (fun J => ‖p J‖) hs
  refine ⟨J₀, hJ₀, fun J hJ hne => ?_⟩
  rcases subset_inside_or_subset_inside (h J hJ).1 (h J₀ hJ₀).1 (h J hJ).2 (h J₀ hJ₀).2
    (hd hJ hJ₀ hne) with h' | h'
  · exact h'
  · exfalso
    have := norm_lt_of_mem_inside (h J hJ).1 (hpmax J hJ) (h' (hp J₀ hJ₀))
    exact absurd (hJ₀max J hJ) (not_le.2 this)

/-- **Simultaneous straightening of nested Jordan curves.** Finitely many pairwise disjoint
Jordan curves around the origin, contained in the open disc of radius `R`, are carried onto the
concentric circles of radii `ε`, `2 ε`, …, `2 ^ (n - 1) ε`, for every sufficiently small `ε > 0`,
by an isotopy of the plane that fixes the origin and the points of norm at least `R`. -/
theorem exists_isotopy_concentric (n : ℕ) : ∀ (s : Finset (Set ℂ)) (R : ℝ), s.card = n →
    (∀ J ∈ s, IsJordanCurve J ∧ (0 : ℂ) ∈ inside J ∧ J ⊆ ball 0 R) →
    (s : Set (Set ℂ)).Pairwise Disjoint →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ K : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => K p.1 p.2) ∧
        K 0 = Homeomorph.refl ℂ ∧ (∀ t, K t 0 = 0) ∧ (∀ t z, R ≤ ‖z‖ → K t z = z) ∧
        K 1 '' (⋃ J ∈ s, J) = {z | ∃ k < n, ‖z‖ = ε * 2 ^ k} := by
  induction n with
  | zero =>
    intro s R hcard _ _
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 hcard
    exact ⟨1, one_pos, fun ε _ _ => ⟨fun _ => Homeomorph.refl ℂ, continuous_snd, rfl,
      fun _ => rfl, fun _ _ _ => rfl, by simp⟩⟩
  | succ n ih =>
    intro s R hcard hs hd
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨J₀, hJ₀, hout⟩ :=
      exists_outermost hne (fun J hJ => ⟨(hs J hJ).1, (hs J hJ).2.1⟩) hd
    obtain ⟨hJ₀c, h0J₀, hJ₀R⟩ := hs J₀ hJ₀
    -- a small round disc inside the outermost curve, which is then made round
    obtain ⟨a, ha, hball⟩ : ∃ a > 0, closedBall (0 : ℂ) a ⊆ inside J₀ := by
      obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hJ₀c.isOpen_inside 0 h0J₀
      exact ⟨δ / 2, half_pos hδ, (closedBall_subset_ball (half_lt_self hδ)).trans hδsub⟩
    obtain ⟨K₁, hK₁c, hK₁0, hK₁1, hK₁in, hK₁out⟩ :=
      exists_isotopy_sphere_of_isJordanCurve hJ₀c ha hball hJ₀R
    set ρ : ℝ := 17 * a / 18 with hρ
    have hρ0 : 0 < ρ := by positivity
    have haR : a < R := by
      have h1 : ((a : ℝ) : ℂ) ∈ inside J₀ :=
        hball (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha.le])
      have := norm_lt_of_mem_inside hJ₀c (fun w hw => (mem_ball_zero_iff.1 (hJ₀R hw)).le) h1
      rwa [Complex.norm_real, Real.norm_of_nonneg ha.le] at this
    have hρR : ρ < R := by rw [hρ]; linarith
    -- the other curves, carried along, now lie in the disc of radius `ρ`
    have hinj : Function.Injective (fun J : Set ℂ => K₁ 1 '' J) :=
      Set.image_injective.2 (K₁ 1).injective
    have hcard' : ((s.erase J₀).image fun J => K₁ 1 '' J).card = n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hJ₀, hcard]
      rfl
    have hs' : ∀ J ∈ (s.erase J₀).image fun J => K₁ 1 '' J,
        IsJordanCurve J ∧ (0 : ℂ) ∈ inside J ∧ J ⊆ ball 0 ρ := by
      intro J' hJ'
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hJ'
      obtain ⟨hne', hJs⟩ := Finset.mem_erase.1 hJ
      obtain ⟨hJc, h0J, -⟩ := hs J hJs
      refine ⟨hJc.image (K₁ 1), ?_, ?_⟩
      · rw [inside_image]
        exact ⟨0, h0J, hK₁in 1 0 (by rw [norm_zero]; exact half_pos ha)⟩
      · have h1 : K₁ 1 '' J ⊆ K₁ 1 '' inside J₀ := image_mono (hout J hJs hne')
        rwa [← inside_image, hK₁1, inside_sphere hρ0] at h1
    have hd' : (((s.erase J₀).image fun J => K₁ 1 '' J : Finset (Set ℂ)) : Set (Set ℂ)).Pairwise
        Disjoint := by
      intro A hA B hB hAB
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA)
      obtain ⟨J', hJ', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB)
      have hJJ' : J ≠ J' := fun h => hAB (by rw [h])
      exact (Set.disjoint_image_iff (K₁ 1).injective).2
        (hd (Finset.mem_of_mem_erase hJ) (Finset.mem_of_mem_erase hJ') hJJ')
    obtain ⟨ε₁, hε₁, hstep⟩ := ih _ ρ hcard' hs' hd'
    refine ⟨min ε₁ (ρ / 2 ^ (n + 1)), lt_min hε₁ (by positivity), fun ε hε hεle => ?_⟩
    obtain ⟨K₂, hK₂c, hK₂0, hK₂z, hK₂out, hK₂1⟩ := hstep ε hε (hεle.trans (min_le_left _ _))
    -- the round circle of radius `ρ` is moved inwards onto the circle of radius `ε 2 ^ n`
    have hx : 0 < ε * 2 ^ n := by positivity
    have hxρ : ε * 2 ^ n * 2 ≤ ρ := by
      have h1 : ε ≤ ρ / 2 ^ (n + 1) := hεle.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      rwa [mul_assoc, ← pow_succ]
    have ha'0 : 0 < 18 * (ε * 2 ^ n) / 17 := by positivity
    have ha'ρ : 18 * (ε * 2 ^ n) / 17 < ρ := by linarith
    obtain ⟨K₃, hK₃c, hK₃0, hK₃1, hK₃in, hK₃out⟩ :=
      exists_isotopy_sphere_of_isJordanCurve (isJordanCurve_sphere hρ0) ha'0
        (by rw [inside_sphere hρ0]; exact closedBall_subset_ball ha'ρ)
        (sphere_subset_closedBall.trans (closedBall_subset_ball hρR))
    have hrad : 17 * (18 * (ε * 2 ^ n) / 17) / 18 = ε * 2 ^ n := by ring
    rw [hrad] at hK₃1
    refine ⟨fun t => (K₁ t).trans ((K₂ t).trans (K₃ t)), ?_, ?_, ?_, ?_, ?_⟩
    · exact hK₃c.comp (continuous_fst.prodMk (hK₂c.comp (continuous_fst.prodMk hK₁c)))
    · ext z
      simp [hK₁0, hK₂0, hK₃0]
    · intro t
      show K₃ t (K₂ t (K₁ t 0)) = 0
      rw [hK₁in t 0 (by rw [norm_zero]; exact half_pos ha), hK₂z t,
        hK₃in t 0 (by rw [norm_zero]; exact half_pos ha'0)]
    · intro t z hz
      show K₃ t (K₂ t (K₁ t z)) = z
      rw [hK₁out t z hz, hK₂out t z (hρR.le.trans hz), hK₃out t z hz]
    · have hsplit : (⋃ J ∈ s, J) = J₀ ∪ ⋃ J ∈ s.erase J₀, J := by
        conv_lhs => rw [← Finset.insert_erase hJ₀]
        rw [Finset.set_biUnion_insert]
      have himg₁ : K₁ 1 '' (⋃ J ∈ s, J) =
          sphere 0 ρ ∪ ⋃ J ∈ (s.erase J₀).image fun J => K₁ 1 '' J, J := by
        rw [hsplit, image_union, hK₁1, image_iUnion₂, Finset.set_biUnion_finset_image]
      have himg₂ : K₂ 1 '' (sphere 0 ρ ∪ ⋃ J ∈ (s.erase J₀).image fun J => K₁ 1 '' J, J) =
          sphere 0 ρ ∪ {z | ∃ k < n, ‖z‖ = ε * 2 ^ k} := by
        rw [image_union, hK₂1]
        congr 1
        refine (image_congr fun z hz => ?_).trans (image_id _)
        exact hK₂out 1 z (mem_sphere_zero_iff_norm.1 hz).ge
      have himg₃ : K₃ 1 '' (sphere 0 ρ ∪ {z | ∃ k < n, ‖z‖ = ε * 2 ^ k}) =
          sphere 0 (ε * 2 ^ n) ∪ {z | ∃ k < n, ‖z‖ = ε * 2 ^ k} := by
        rw [image_union, hK₃1]
        congr 1
        refine (image_congr fun z hz => ?_).trans (image_id _)
        obtain ⟨k, hk, hzk⟩ := hz
        refine hK₃in 1 z ?_
        have h2 : (2 : ℝ) ^ k * 2 ≤ 2 ^ n := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ one_le_two hk
        have h3 : ε * 2 ^ k * 2 ≤ ε * 2 ^ n := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h2 hε.le
        rw [hzk]
        linarith
      show (fun z => K₃ 1 (K₂ 1 (K₁ 1 z))) '' (⋃ J ∈ s, J) = _
      rw [← image_image (fun z => K₃ 1 (K₂ 1 z)) (K₁ 1), himg₁, ← image_image (K₃ 1) (K₂ 1),
        himg₂, himg₃]
      ext z
      simp only [mem_union, mem_sphere_zero_iff_norm, mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro (h | ⟨k, hk, h⟩)
        · exact ⟨n, Or.inr rfl, h⟩
        · exact ⟨k, Or.inl hk, h⟩
      · rintro ⟨k, hk | rfl, h⟩
        · exact Or.inr ⟨k, hk, h⟩
        · exact Or.inl h

end Nested

/-! ### Connected components -/

/-- The union of `n` pairwise disjoint closed connected sets has exactly `n` connected
components. -/
theorem card_connectedComponents_iUnion {X : Type*} [TopologicalSpace X] {n : ℕ}
    {c : Fin n → Set X} (hconn : ∀ i, IsConnected (c i)) (hcl : ∀ i, IsClosed (c i))
    (hd : Pairwise (Function.onFun Disjoint c)) :
    Nat.card (ConnectedComponents ↥(⋃ i, c i)) = n := by
  have hsub : ∀ i, c i ⊆ ⋃ i, c i := fun i => subset_iUnion c i
  choose x hx using fun i => (hconn i).nonempty
  have hpre : ∀ i, IsPreconnected (Subtype.val ⁻¹' c i : Set ↥(⋃ i, c i)) := by
    intro i
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right (hsub i)]
    exact (hconn i).isPreconnected
  have hclopen : ∀ i, IsClopen (Subtype.val ⁻¹' c i : Set ↥(⋃ i, c i)) := by
    intro i
    refine ⟨(hcl i).preimage continuous_subtype_val, ?_⟩
    have hcompl : (Subtype.val ⁻¹' c i : Set ↥(⋃ i, c i)) =
        (Subtype.val ⁻¹' ⋃ j, ⋃ (_ : j ≠ i), c j)ᶜ := by
      ext y
      simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro hy j hji hyj
        exact (hd hji).le_bot ⟨hyj, hy⟩
      · intro hy
        obtain ⟨k, hk⟩ := mem_iUnion.1 y.2
        by_cases hki : k = i
        · exact hki ▸ hk
        · exact absurd hk (hy k hki)
    rw [hcompl]
    exact ((isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => hcl j).preimage
      continuous_subtype_val).isOpen_compl
  have hbij : Function.Bijective fun i : Fin n =>
      (ConnectedComponents.mk ⟨x i, hsub i (hx i)⟩ : ConnectedComponents ↥(⋃ i, c i)) := by
    constructor
    · intro i j hij
      by_contra hne
      have h1 := ConnectedComponents.coe_eq_coe'.1 hij.symm
      have h2 := (hclopen i).connectedComponent_subset
        (show (⟨x i, hsub i (hx i)⟩ : ↥(⋃ i, c i)) ∈ Subtype.val ⁻¹' c i from hx i) h1
      exact (hd hne).le_bot ⟨h2, hx j⟩
    · intro q
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
      obtain ⟨i, hi⟩ := mem_iUnion.1 y.2
      exact ⟨i, ConnectedComponents.coe_eq_coe'.2 ((hpre i).subset_connectedComponent
        (show y ∈ Subtype.val ⁻¹' c i from hi) (hx i))⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

/-- Homeomorphic spaces have the same number of connected components. -/
theorem card_connectedComponents_eq_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) :
    Nat.card (ConnectedComponents A) = Nat.card (ConnectedComponents B) :=
  Nat.card_congr
    ⟨e.continuous.connectedComponentsMap, e.symm.continuous.connectedComponentsMap,
      fun q => by
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
        simp,
      fun q => by
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
        simp⟩

/-- A multicurve of a Hausdorff space made of `n` curves has `n` connected components. -/
theorem card_connectedComponents_of_isMulticurve {X : Type*} [TopologicalSpace X] [T2Space X]
    {n : ℕ} {c : Fin n → Set X} (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hd : Pairwise (Function.onFun Disjoint c)) :
    Nat.card (ConnectedComponents ↥(⋃ i, c i)) = n :=
  card_connectedComponents_iUnion (fun i => (hc i).isConnected)
    (fun i => (hc i).isCompact.isClosed) hd

/-! ### Multicurves of the punctured plane -/

section PuncturedPlane

open Metric Jordan

/-- An isotopy of the plane that fixes the origin restricts to an ambient isotopy of the
punctured plane. -/
theorem ambientIsotopic_punctured_plane {K : unitInterval → ℂ ≃ₜ ℂ}
    (hK : Continuous (fun p : unitInterval × ℂ => K p.1 p.2)) (h0 : K 0 = Homeomorph.refl ℂ)
    (hz : ∀ t, K t 0 = 0) (C : Set {z : ℂ // z ≠ 0}) :
    Knot.AmbientIsotopic C {x : {z : ℂ // z ≠ 0} | (x : ℂ) ∈ K 1 '' (Subtype.val '' C)} := by
  have hiff : ∀ t (z : ℂ), z ≠ 0 ↔ K t z ≠ 0 := fun t z =>
    not_congr ((K t).injective.eq_iff' (hz t)).symm
  refine ⟨fun t => (K t).subtype (hiff t), ?_, ?_, ?_⟩
  · exact (hK.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · ext x
    simp [h0]
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
      exact ⟨y, hy, Subtype.ext hyx⟩

/-- A simple closed curve of the punctured plane is a Jordan curve of the plane. -/
theorem isJordanCurve_image_val {c : Set {z : ℂ // z ≠ 0}} (h : IsSimpleClosedCurve c) :
    IsJordanCurve (Subtype.val '' c) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨Subtype.val ∘ γ, continuous_subtype_val.comp hγ.continuous,
    Subtype.val_injective.comp hγ.injective, range_comp _ _⟩

/-- A simple closed curve of the punctured plane that does not bound a disc there goes around
the puncture: the origin lies inside it. -/
theorem zero_mem_inside_of_not_boundsDisk {c : Set {z : ℂ // z ≠ 0}} (h : IsSimpleClosedCurve c)
    (hc : ¬ BoundsDisk c) : (0 : ℂ) ∈ inside (Subtype.val '' c) := by
  by_contra h0
  apply hc
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨f, hf, himg, hrange⟩ := Jordan.exists_isEmbedding_closedBall
    (continuous_subtype_val.comp hγ.continuous) (Subtype.val_injective.comp hγ.injective)
  have hr : range (Subtype.val ∘ γ) = Subtype.val '' range γ := range_comp _ _
  have hne : ∀ z, f z ≠ 0 := by
    intro z hz
    have hmem : f z ∈ cell (range (Subtype.val ∘ γ)) := hrange ▸ mem_range_self z
    rw [hz, hr] at hmem
    rcases hmem with hmem | ⟨x, -, hx⟩
    · exact h0 hmem
    · exact x.2 hx
  refine ⟨fun z => ⟨f z, hne z⟩, ?_, ?_⟩
  · exact IsEmbedding.of_comp (hf.continuous.subtype_mk _) continuous_subtype_val hf
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hmem : f z ∈ Subtype.val '' range γ := by
        rw [← hr, ← himg]
        exact ⟨z, hz, rfl⟩
      obtain ⟨y, hy, hyz⟩ := hmem
      have : y = ⟨f z, hne z⟩ := Subtype.ext hyz
      show (⟨f z, hne z⟩ : {z : ℂ // z ≠ 0}) ∈ range γ
      rwa [← this]
    · intro hx
      have hmem : (x : ℂ) ∈ f '' {z | ‖(z : ℂ)‖ = 1} := by
        rw [himg, hr]
        exact ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hmem
      exact ⟨z, hz, Subtype.ext hzx⟩

/-- **Multicurves of the punctured plane, first form.** The union of `n` pairwise disjoint simple
closed curves of the punctured plane, none of which bounds a disc, is ambient isotopic to the
union of the concentric circles of radii `ε`, `2 ε`, …, `2 ^ (n - 1) ε`, for every sufficiently
small `ε > 0`. -/
theorem exists_ambientIsotopic_concentric {n : ℕ} {c : Fin n → Set {z : ℂ // z ≠ 0}}
    (hc : ∀ i, IsSimpleClosedCurve (c i) ∧ ¬ BoundsDisk (c i))
    (hd : Pairwise (Function.onFun Disjoint c)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.AmbientIsotopic (⋃ i, c i)
        {x : {z : ℂ // z ≠ 0} | ∃ k < n, ‖(x : ℂ)‖ = ε * 2 ^ k} := by
  classical
  have hJc : ∀ i, IsJordanCurve (Subtype.val '' c i) := fun i => isJordanCurve_image_val (hc i).1
  have hJ0 : ∀ i, (0 : ℂ) ∈ inside (Subtype.val '' c i) := fun i =>
    zero_mem_inside_of_not_boundsDisk (hc i).1 (hc i).2
  have hJd : ∀ i j, i ≠ j → Disjoint (Subtype.val '' c i) (Subtype.val '' c j) := fun i j hij =>
    (disjoint_image_iff Subtype.val_injective).2 (hd hij)
  have hJinj : Function.Injective fun i => (Subtype.val '' c i : Set ℂ) := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx⟩ := (hJc i).nonempty
    have hx' : x ∈ Subtype.val '' c j := by
      have : Subtype.val '' c i = Subtype.val '' c j := hij
      rwa [← this]
    exact (hJd i j hne).le_bot ⟨hx, hx'⟩
  obtain ⟨R, hR⟩ :=
    (isCompact_iUnion fun i => (hJc i).isCompact).isBounded.subset_ball (0 : ℂ)
  obtain ⟨ε₀, hε₀, h⟩ := exists_isotopy_concentric n
    (Finset.univ.image fun i => (Subtype.val '' c i : Set ℂ)) R
    (by rw [Finset.card_image_of_injective _ hJinj, Finset.card_univ, Fintype.card_fin])
    (by
      intro J' hJ'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hJ'
      exact ⟨hJc i, hJ0 i, (subset_iUnion (fun i => (Subtype.val '' c i : Set ℂ)) i).trans hR⟩)
    (by
      intro A hA B hB hAB
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB)
      exact hJd i j fun hij => hAB (by rw [hij]))
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  obtain ⟨K, hKc, hK0, hKz, -, hK1⟩ := h ε hε hεle
  have hU : (⋃ J' ∈ Finset.univ.image fun i => (Subtype.val '' c i : Set ℂ), J') =
      Subtype.val '' ⋃ i, c i := by
    rw [Finset.set_biUnion_finset_image, image_iUnion]
    simp
  rw [hU] at hK1
  have := ambientIsotopic_punctured_plane hKc hK0 hKz (⋃ i, c i)
  rw [hK1] at this
  exact this

/-- Concentric circles of the punctured plane may be rescaled by an ambient isotopy. -/
theorem ambientIsotopic_concentric_scale {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Knot.AmbientIsotopic {x : {z : ℂ // z ≠ 0} | ∃ k < n, ‖(x : ℂ)‖ = ε * 2 ^ k}
      {x : {z : ℂ // z ≠ 0} | ∃ k < n, ‖(x : ℂ)‖ = 2 ^ k} := by
  have hne : ∀ t : unitInterval, ((Real.exp (-(t : ℝ) * Real.log ε) : ℝ) : ℂ) ≠ 0 := fun t =>
    Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
  have key := ambientIsotopic_punctured_plane
    (K := fun t => Homeomorph.mulLeft₀ ((Real.exp (-(t : ℝ) * Real.log ε) : ℝ) : ℂ) (hne t))
    (by
      show Continuous fun p : unitInterval × ℂ =>
        ((Real.exp (-(p.1 : ℝ) * Real.log ε) : ℝ) : ℂ) * p.2
      fun_prop)
    (by
      ext z
      simp)
    (fun t => by simp)
    {x : {z : ℂ // z ≠ 0} | ∃ k < n, ‖(x : ℂ)‖ = ε * 2 ^ k}
  have h1 : Real.exp (-((1 : unitInterval) : ℝ) * Real.log ε) = ε⁻¹ := by
    rw [Set.Icc.coe_one, neg_one_mul, Real.exp_neg, Real.exp_log hε]
  convert key using 1
  ext x
  simp only [mem_ofPred_eq, mem_image, Homeomorph.coe_mulLeft₀, h1]
  constructor
  · rintro ⟨k, hk, hx⟩
    have hx0 : (ε : ℂ) * x ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hε.ne') x.2
    refine ⟨ε * x, ⟨⟨ε * x, hx0⟩, ⟨k, hk, ?_⟩, rfl⟩, ?_⟩
    · show ‖(ε : ℂ) * x‖ = ε * 2 ^ k
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hx]
    · rw [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne'),
        one_mul]
  · rintro ⟨_, ⟨y, ⟨k, hk, hy⟩, rfl⟩, hyx⟩
    refine ⟨k, hk, ?_⟩
    rw [← hyx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hε.le), hy,
      ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

/-- **Multicurves of the punctured plane.** The union of `n` pairwise disjoint simple closed
curves of the punctured plane, none of which bounds a disc, is ambient isotopic to the union of
the concentric circles of radii `1`, `2`, …, `2 ^ (n - 1)`. -/
theorem ambientIsotopic_concentric_of_family {n : ℕ} {c : Fin n → Set {z : ℂ // z ≠ 0}}
    (hc : ∀ i, IsSimpleClosedCurve (c i) ∧ ¬ BoundsDisk (c i))
    (hd : Pairwise (Function.onFun Disjoint c)) :
    Knot.AmbientIsotopic (⋃ i, c i) {x : {z : ℂ // z ≠ 0} | ∃ k < n, ‖(x : ℂ)‖ = 2 ^ k} := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_ambientIsotopic_concentric hc hd
  exact (h ε₀ hε₀ le_rfl).trans (ambientIsotopic_concentric_scale hε₀ n)

/-- A round circle about the puncture is a simple closed curve of the punctured plane. -/
theorem isSimpleClosedCurve_punctured_plane_sphere {r : ℝ} (hr : 0 < r) :
    IsSimpleClosedCurve {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ = r} := by
  have hS : sphere (0 : ℂ) r ⊆ {z : ℂ | z ≠ 0} := by
    rintro z hz rfl
    rw [mem_sphere_zero_iff_norm, norm_zero] at hz
    exact hr.ne hz
  have h := PuncturedPlane.exists_isEmbedding_circle hr hS
  have heq : {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ = r} =
      {x : ↥{z : ℂ | z ≠ 0} | (x : ℂ) ∈ sphere (0 : ℂ) r} := by
    ext x
    exact mem_sphere_zero_iff_norm.symm
  rw [heq]
  exact h

/-- A round circle about the puncture does not bound a disc in the punctured plane. -/
theorem not_boundsDisk_punctured_plane_sphere {r : ℝ} (hr : 0 < r) :
    ¬ BoundsDisk {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ = r} := by
  have hS : sphere (0 : ℂ) r ⊆ {z : ℂ | z ≠ 0} := by
    rintro z hz rfl
    rw [mem_sphere_zero_iff_norm, norm_zero] at hz
    exact hr.ne hz
  have heq : {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ = r} =
      {x : ↥{z : ℂ | z ≠ 0} | (x : ℂ) ∈ sphere (0 : ℂ) r} := by
    ext x
    exact mem_sphere_zero_iff_norm.symm
  rw [heq]
  intro hb
  exact (PuncturedPlane.exists_isEmbedding_closedBall_iff hr hS).1 hb
    (mem_closedBall_self hr.le) rfl

/-- The concentric circles of radii `1`, `2`, …, `2 ^ (n - 1)` about the puncture, as a union of
`n` curves of the punctured plane. -/
theorem concentric_eq_iUnion (n : ℕ) :
    {x : {z : ℂ // z ≠ 0} | ∃ k < n, ‖(x : ℂ)‖ = 2 ^ k} =
      ⋃ i : Fin n, {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ = 2 ^ (i : ℕ)} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion]
  exact ⟨fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩

/-- Circles of distinct radii `2 ^ i` are disjoint. -/
theorem pairwise_disjoint_concentric (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun i : Fin n =>
      {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ = 2 ^ (i : ℕ)}) := by
  intro i j hij
  refine disjoint_left.2 fun x hx hx' => hij (Fin.ext ?_)
  have h : (2 : ℝ) ^ (i : ℕ) = 2 ^ (j : ℕ) := hx.symm.trans hx'
  exact pow_right_injective₀ two_pos (by norm_num) h

/-- The concentric circles of radii `1`, `2`, …, `2 ^ (n - 1)` about the puncture form a
multicurve of the punctured plane. -/
theorem isMulticurve_concentric (n : ℕ) :
    IsMulticurve {x : {z : ℂ // z ≠ 0} | ∃ k < n, ‖(x : ℂ)‖ = 2 ^ k} :=
  ⟨n, fun i => {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ = 2 ^ (i : ℕ)},
    fun i => ⟨isSimpleClosedCurve_punctured_plane_sphere (by positivity),
      not_boundsDisk_punctured_plane_sphere (by positivity)⟩,
    pairwise_disjoint_concentric n, concentric_eq_iUnion n⟩

/-- The `n` concentric circles have `n` connected components. -/
theorem card_connectedComponents_concentric (n : ℕ) :
    Nat.card (ConnectedComponents ↥{x : {z : ℂ // z ≠ 0} | ∃ k < n, ‖(x : ℂ)‖ = 2 ^ k}) = n := by
  rw [concentric_eq_iUnion]
  exact card_connectedComponents_of_isMulticurve
    (fun i => isSimpleClosedCurve_punctured_plane_sphere (by positivity))
    (pairwise_disjoint_concentric n)

/-- **Classification of the multicurves of the punctured plane.** Every multicurve of the
punctured plane is ambient isotopic to the concentric circles of radii `1`, `2`, …,
`2 ^ (n - 1)`, where `n` is the number of its connected components. -/
theorem IsMulticurve.ambientIsotopic_concentric {C : Set {z : ℂ // z ≠ 0}} (hC : IsMulticurve C) :
    Knot.AmbientIsotopic C {x : {z : ℂ // z ≠ 0} |
      ∃ k < Nat.card (ConnectedComponents ↥C), ‖(x : ℂ)‖ = 2 ^ k} := by
  obtain ⟨n, c, hc, hd, rfl⟩ := hC
  rw [card_connectedComponents_of_isMulticurve (fun i => (hc i).1) hd]
  exact ambientIsotopic_concentric_of_family hc hd

/-- Two multicurves of the punctured plane are isotopic exactly when they have the same number
of connected components. -/
theorem isotopic_punctured_plane_iff {C D : Set {z : ℂ // z ≠ 0}} (hC : IsMulticurve C)
    (hD : IsMulticurve D) :
    IsotopicB C D ↔
      Nat.card (ConnectedComponents ↥C) = Nat.card (ConnectedComponents ↥D) := by
  constructor
  · intro h
    obtain ⟨e⟩ := h.nonempty_homeomorph
    exact card_connectedComponents_eq_of_homeomorph e
  · intro h
    have h1 := hC.ambientIsotopic_concentric
    have h2 := hD.ambientIsotopic_concentric
    rw [h] at h1
    exact IsotopicB.of_ambientIsotopic (h1.trans h2.symm)

/-- For multicurves of the punctured plane isotopy through embeddings is the same as ambient
isotopy. -/
theorem isotopic_punctured_plane_iff_ambientIsotopic {C D : Set {z : ℂ // z ≠ 0}}
    (hC : IsMulticurve C) (hD : IsMulticurve D) : IsotopicB C D ↔ Knot.AmbientIsotopic C D := by
  refine ⟨fun h => ?_, IsotopicB.of_ambientIsotopic⟩
  have h1 := hC.ambientIsotopic_concentric
  rw [(isotopic_punctured_plane_iff hC hD).1 h] at h1
  exact h1.trans hD.ambientIsotopic_concentric.symm

/-- A simple closed curve of the punctured plane that does not bound a disc is ambient isotopic
to the unit circle. -/
theorem IsSimpleClosedCurve.ambientIsotopic_punctured_plane_unit_circle
    {C : Set {z : ℂ // z ≠ 0}} (h : IsSimpleClosedCurve C) (hC : ¬ BoundsDisk C) :
    Knot.AmbientIsotopic C {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ = 1} := by
  have key := ambientIsotopic_concentric_of_family (n := 1) (c := fun _ => C)
    (fun _ => ⟨h, hC⟩) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  have h1 : (⋃ _ : Fin 1, C) = C := iUnion_const C
  have h2 : {x : {z : ℂ // z ≠ 0} | ∃ k < 1, ‖(x : ℂ)‖ = 2 ^ k} =
      {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ = 1} := by
    ext x
    simp
  rwa [h1, h2] at key

/-- A multicurve of a Hausdorff space has finitely many connected components. -/
theorem IsMulticurve.finite_connectedComponents {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (hC : IsMulticurve C) : Finite (ConnectedComponents ↥C) := by
  obtain ⟨n, c, hc, hd, rfl⟩ := hC
  have hcard := card_connectedComponents_of_isMulticurve (fun i => (hc i).1) hd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty ↥(⋃ i : Fin 0, c i) := by
      rw [iUnion_of_empty]
      infer_instance
    have : IsEmpty (ConnectedComponents ↥(⋃ i : Fin 0, c i)) :=
      ConnectedComponents.isEmpty_iff_isEmpty.2 this
    infer_instance
  · exact Nat.finite_of_card_ne_zero (by omega)

/-- **The isotopy classes of multicurves of the punctured plane** are those of the concentric
circles of radii `1`, `2`, …, `2 ^ (n - 1)`, one class for every natural number `n`. -/
theorem bijective_mk_concentric :
    Function.Bijective fun n : ℕ =>
      MulticurveClass.mk {x : {z : ℂ // z ≠ 0} | ∃ k < n, ‖(x : ℂ)‖ = 2 ^ k}
        (isMulticurve_concentric n) := by
  constructor
  · intro m n h
    have h' := (isotopic_punctured_plane_iff (isMulticurve_concentric m)
      (isMulticurve_concentric n)).1
      ((MulticurveClass.mk_eq_mk_iff (isMulticurve_concentric m) (isMulticurve_concentric n)).1 h)
    rwa [card_connectedComponents_concentric, card_connectedComponents_concentric] at h'
  · intro q
    obtain ⟨C, hC, rfl⟩ := MulticurveClass.exists_mk_eq q
    refine ⟨Nat.card (ConnectedComponents ↥C), ?_⟩
    exact ((MulticurveClass.mk_eq_mk_iff _ hC).2
      (IsotopicB.of_ambientIsotopic hC.ambientIsotopic_concentric.symm))

end PuncturedPlane

end Surface
