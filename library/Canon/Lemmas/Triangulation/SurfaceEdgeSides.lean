/-
The two sides of an edge in a `C¹` triangulated surface.
-/
import Canon.Lemmas.Triangulation.SurfaceStar
import Canon.Lemmas.Triangulation.SurfaceTriangle
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The two sides of an edge

An edge of a triangulated surface lies in two triangles.  If the triangulation is of class `C¹`,
the differentials of the two at the middle of the edge, read in a Euclidean space, agree along the
edge and carry the directions into the triangles to opposite sides of it.

## Main results

* `TriangulationB.exists_isTriangle_pair`: the two triangles at an edge.
* `TriangulationB.coord_triangleMap_half`: the middle of an edge.
* `TriangulationB.IsOfClass.exists_opposite_side`: the differentials point to opposite sides.
-/

open Set Filter Topology Asymptotics
open scoped Manifold ContDiff

noncomputable section

/-- Where a map has an injective differential within a set, scaled differences of arguments
converge when those of the values do. -/
theorem HasFDerivWithinAt.tendsto_smul_sub {E F α : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter α} {H : E → F}
    {D : E →L[ℝ] F} {s : Set E} {q₀ : E} (h : HasFDerivWithinAt H D s q₀) {Λ : F →L[ℝ] E}
    (hΛ : ∀ v, Λ (D v) = v) {q : α → E} (hq : Tendsto q l (𝓝[s] q₀)) {c : α → ℝ} {ν : F}
    (hν : Tendsto (fun a => c a • (H (q a) - H q₀)) l (𝓝 ν)) :
    Tendsto (fun a => c a • (q a - q₀)) l (𝓝 (Λ ν)) ∧ (l.NeBot → D (Λ ν) = ν) := by
  set R : α → F := fun a => H (q a) - H q₀ - D (q a - q₀)
  have hR : R =o[l] fun a => q a - q₀ := h.isLittleO.comp_tendsto hq
  have hsum : (fun a => q a - q₀) = fun a => Λ (H (q a) - H q₀) - Λ (R a) := funext fun a => by
    simp only [R, map_sub, hΛ]
    abel
  have hΛR : (fun a => Λ (R a)) =o[l] fun a => q a - q₀ := (Λ.isBigO_comp R l).trans_isLittleO hR
  have hqO : (fun a => q a - q₀) =O[l] fun a => H (q a) - H q₀ := by
    have h1 : (fun a => q a - q₀) =O[l] fun a => Λ (H (q a) - H q₀) :=
      hΛR.right_isBigO_add.congr (fun _ => rfl) fun a => by
        simp only [R, map_sub, hΛ]
        abel
    exact h1.trans (Λ.isBigO_comp _ l)
  have hcR : Tendsto (fun a => c a • R a) l (𝓝 0) := by
    rw [← isLittleO_one_iff ℝ]
    exact ((isBigO_refl c l).smul_isLittleO (hR.trans_isBigO hqO)).trans_isBigO (hν.isBigO_one ℝ)
  have h1 : Tendsto (fun a => c a • (q a - q₀)) l (𝓝 (Λ ν)) := by
    have h2 := ((Λ.continuous.tendsto ν).comp hν).sub ((Λ.continuous.tendsto 0).comp hcR)
    rw [map_zero, sub_zero] at h2
    refine h2.congr fun a => ?_
    rw [congrFun hsum a]
    simp only [Function.comp_apply, map_smul, smul_sub, map_sub]
  refine ⟨h1, fun _ => ?_⟩
  refine tendsto_nhds_unique ((D.continuous.tendsto _).comp h1) ?_
  have h2 := hν.sub hcR
  rw [sub_zero] at h2
  refine h2.congr fun a => ?_
  simp only [R, Function.comp_apply, map_smul, smul_sub, map_sub]
  abel

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {T : TriangulationB M} {i j k k' : Fin T.numVertices}

/-- The triangles at an edge are two. -/
theorem exists_isTriangle_pair (hij : i ≠ j) (he : ({i, j} : Finset _) ∈ T.faces) :
    ∃ k k', k ≠ k' ∧ T.IsTriangle i j k ∧ T.IsTriangle i j k' ∧
      ∀ u, T.IsTriangle i j u → u = k ∨ u = k' := by
  obtain ⟨a, b, hab, h⟩ := T.exists_two_cofaces hij he
  have hperm : ∀ u, ({u, i, j} : Finset (Fin T.numVertices)) = {i, j, u} := fun u => by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hmk : ∀ u, u = a ∨ u = b → T.IsTriangle i j u := fun u hu => by
    obtain ⟨h1, h2, h3⟩ := (h u).2 hu
    exact ⟨hij, h1.symm, h2.symm, hperm u ▸ h3⟩
  exact ⟨a, b, hab, hmk a (Or.inl rfl), hmk b (Or.inr rfl),
    fun u hu => (h u).1 ⟨hu.ne_ac.symm, hu.ne_bc.symm, (hperm u).symm ▸ hu.mem⟩⟩

/-- Every third vertex of a triangle at an edge is one of any two different ones. -/
theorem eq_or_eq_of_isTriangle (h : T.IsTriangle i j k) (h' : T.IsTriangle i j k') (hne : k ≠ k')
    {u : Fin T.numVertices} (hu : T.IsTriangle i j u) : u = k ∨ u = k' := by
  obtain ⟨a, b, -, -, -, hab⟩ := exists_isTriangle_pair h.ne_ab
    (T.complex.isRelLowerSet_faces h.mem |>.2 (by simp [Finset.insert_subset_iff])
      (by simp))
  rcases hab _ h with rfl | rfl <;> rcases hab _ h' with rfl | rfl <;> rcases hab _ hu with rfl | rfl
  all_goals first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl

/-- The middle of an edge in the parametrisation of a triangle on it. -/
theorem mem_cornerTriangle_half :
    (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ cornerTriangle := by
  refine ⟨?_, ?_, ?_⟩ <;> simp
  norm_num

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
/-- The parametrisations of the triangles at an edge agree along it. -/
theorem triangleMap_edge_eq (h : T.IsTriangle i j k) (h' : T.IsTriangle i j k') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    T.triangleMap i j k' (t • !₂[1, 0]) = T.triangleMap i j k (t • !₂[1, 0]) := by
  have hmem : (t • !₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ cornerTriangle := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [ht.1, ht.2]
  refine T.ext_coord fun l => ?_
  rw [coord_triangleMap h' hmem, coord_triangleMap h hmem]
  simp [trianglePoint, triangleDir]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
/-- The coordinates of the middle of an edge. -/
theorem coord_triangleMap_half (h : T.IsTriangle i j k) :
    T.coord (T.triangleMap i j k !₂[1 / 2, 0]) i = 1 / 2 ∧
      T.coord (T.triangleMap i j k !₂[1 / 2, 0]) j = 1 / 2 ∧
      ∀ l, l ≠ i → l ≠ j → T.coord (T.triangleMap i j k !₂[1 / 2, 0]) l = 0 := by
  obtain ⟨ha, hb, hc, ho⟩ := trianglePoint_apply h !₂[1 / 2, 0]
  simp only [coord_triangleMap h mem_cornerTriangle_half]
  refine ⟨?_, ?_, fun l hli hlj => ?_⟩
  · rw [ha]
    norm_num
  · rw [hb]
    simp
  · rcases eq_or_ne l k with rfl | hlk
    · rw [hc]
      simp
    · exact ho l (by simp [hli, hlj, hlk])

/-- Near the middle of an edge there are only the two triangles on it. -/
theorem eventually_mem_pair (h : T.IsTriangle i j k) (h' : T.IsTriangle i j k') (hne : k ≠ k') :
    ∀ᶠ x in 𝓝 (T.triangleMap i j k !₂[1 / 2, 0]),
      (∀ l, l ∉ ({i, j, k} : Finset _) → T.coord x l = 0) ∨
        ∀ l, l ∉ ({i, j, k'} : Finset _) → T.coord x l = 0 := by
  obtain ⟨hi, hj, -⟩ := coord_triangleMap_half h
  filter_upwards [((T.continuous_coord i).tendsto _).eventually_const_lt (hi ▸ one_half_pos (α := ℝ)),
    ((T.continuous_coord j).tendsto _).eventually_const_lt (hj ▸ one_half_pos (α := ℝ))] with x hxi hxj
  rcases T.exists_face_of_pos h.ne_ab (y := T.toHomeomorph.symm x) hxi hxj with hx | ⟨u, hu1, hu2, hu, hx⟩
  · refine Or.inl fun l hl => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact hx l hl.1 hl.2.1
  · have hu' : T.IsTriangle i j u := ⟨h.ne_ab, hu1.symm, hu2.symm, by
      convert hu using 1
      ext
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto⟩
    rcases eq_or_eq_of_isTriangle h h' hne hu' with rfl | rfl
    · refine Or.inl fun l hl => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact hx l hl.1 hl.2.1 hl.2.2
    · refine Or.inr fun l hl => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact hx l hl.1 hl.2.1 hl.2.2

variable {N : ℕ} {ι : M → EuclideanSpace ℝ (Fin N)} {U : Set (EuclideanSpace ℝ (Fin N))}
  {r : EuclideanSpace ℝ (Fin N) → M}

/-- At the middle of an edge the differentials of its two triangles, read in a Euclidean space
with a retraction onto the surface, agree along the edge and send the directions into the
triangles to opposite sides. -/
theorem exists_opposite_side (hι : ContMDiff (𝓡 2) (𝓡 N) 1 ι) (hU : IsOpen U)
    (hr : ContMDiffOn (𝓡 N) (𝓡 2) 1 r U) (hmem : ∀ x, ι x ∈ U) (hinv : ∀ x, r (ι x) = x)
    (h : T.IsTriangle i j k) (h' : T.IsTriangle i j k') (hne : k ≠ k')
    {D D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hD : HasFDerivWithinAt (ι ∘ T.triangleMap i j k) D cornerTriangle !₂[1 / 2, 0])
    (hD' : HasFDerivWithinAt (ι ∘ T.triangleMap i j k') D' cornerTriangle !₂[1 / 2, 0])
    (hDi : Function.Injective D) (hD'i : Function.Injective D') :
    D' !₂[1, 0] = D !₂[1, 0] ∧
      ∃ w : EuclideanSpace ℝ (Fin 2), w 1 < 0 ∧ D' !₂[0, 1] = D w := by
  set q₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0] with hq₀
  set P := T.triangleMap i j k with hP
  set P' := T.triangleMap i j k' with hP'
  set m := P q₀ with hm
  have hq0s : q₀ = (1 / 2 : ℝ) • !₂[1, 0] := by
    refine PiLp.ext fun l => ?_
    fin_cases l <;> simp [hq₀]
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hm' : P' q₀ = m := by
    rw [hm, hq0s]
    exact triangleMap_edge_eq h h' hhalf
  have he : D' !₂[1, 0] = D !₂[1, 0] := by
    have hline : ∀ {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} {L},
        HasFDerivWithinAt H L cornerTriangle q₀ → HasDerivWithinAt (fun t : ℝ => H (t • !₂[1, 0]))
          (L !₂[1, 0]) (Icc 0 1) (1 / 2) := fun {H L} hH => by
      refine hH.comp_hasDerivWithinAt_of_eq (1 / 2 : ℝ)
        (f := fun t : ℝ => t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ?_ (fun t ht => ?_) hq0s
      · simpa using ((hasDerivAt_id (1 / 2 : ℝ)).smul_const
          (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt
      · refine ⟨?_, ?_, ?_⟩ <;> simp [ht.1, ht.2]
    refine (uniqueDiffOn_Icc zero_lt_one _ hhalf).eq_deriv _ (hline hD') ((hline hD).congr
      (fun t ht => ?_) ?_)
    · exact congrArg ι (triangleMap_edge_eq h h' ht)
    · exact congrArg ι (triangleMap_edge_eq h h' hhalf)
  refine ⟨he, ?_⟩
  have hιr : HasFDerivAt (ι ∘ r) (fderiv ℝ (ι ∘ r) (ι m)) (ι m) := by
    have hc : ContDiffOn ℝ 1 (ι ∘ r) U := contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hr)
    exact ((hc.contDiffAt (hU.mem_nhds (hmem m))).differentiableAt one_ne_zero).hasFDerivAt
  have hfix : fderiv ℝ (ι ∘ r) (ι m) (D' !₂[0, 1]) = D' !₂[0, 1] := by
    have hc := (show HasFDerivAt (ι ∘ r) _ ((ι ∘ P') q₀) by
      simpa [Function.comp, hm'] using hιr).comp_hasFDerivWithinAt q₀ hD'
    have heq : (ι ∘ r) ∘ ι ∘ P' = ι ∘ P' := funext fun x => by simp [hinv]
    rw [heq] at hc
    exact DFunLike.congr_fun
      ((uniqueDiffOn_cornerTriangle q₀ mem_cornerTriangle_half).eq hc hD') _
  -- the points of the surface over a segment against the second triangle
  set ν := -D' !₂[0, 1] with hν
  set x : ℝ → M := fun t => r (ι m + t • ν) with hx
  have hx0 : Tendsto x (𝓝[>] 0) (𝓝 m) := by
    have h1 : Tendsto (fun t : ℝ => ι m + t • ν) (𝓝 0) (𝓝 (ι m)) := by
      simpa using ((continuous_id.smul continuous_const).const_add (ι m)).tendsto (0 : ℝ)
        (f := fun t : ℝ => ι m + t • ν)
    have h2 := (hr.continuousOn.continuousAt (hU.mem_nhds (hmem m))).tendsto.comp h1
    rw [hinv] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • (ι (x t) - ι m)) (𝓝[>] 0) (𝓝 ν) := by
    have h1 : HasDerivAt (fun t : ℝ => (ι ∘ r) (ι m + t • ν)) ν 0 := by
      have h2 := hιr.comp_hasDerivAt_of_eq (0 : ℝ)
        (f := fun t : ℝ => ι m + t • ν) (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add (ι m))
        (by simp)
      rwa [hν, map_neg, hfix] at h2
    refine h1.tendsto_slope_zero_right.congr fun t => ?_
    simp [hx, hinv]
  have hside : ∀ {k₁ : Fin T.numVertices}, T.IsTriangle i j k₁ →
      T.triangleMap i j k₁ q₀ = m → ∀ {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N)},
      HasFDerivWithinAt (ι ∘ T.triangleMap i j k₁) L cornerTriangle q₀ → Function.Injective L →
      (∃ᶠ t in 𝓝[>] (0 : ℝ), ∀ l, l ∉ ({i, j, k₁} : Finset _) → T.coord (x t) l = 0) →
      ∃ u : EuclideanSpace ℝ (Fin 2), 0 ≤ u 1 ∧ L u = ν := by
    intro k₁ hk hmk L hL hLi hfr
    set l := 𝓝[>] (0 : ℝ) ⊓ 𝓟 {t | ∀ l, l ∉ ({i, j, k₁} : Finset _) → T.coord (x t) l = 0}
    have : l.NeBot := frequently_mem_iff_neBot.1 hfr
    set q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => !₂[T.coord (x t) j, T.coord (x t) k₁]
    have hev : ∀ᶠ t in l, q t ∈ cornerTriangle ∧ T.triangleMap i j k₁ (q t) = x t :=
      mem_inf_of_right fun t ht => exists_triangleMap_eq hk ht
    have hq : Tendsto q l (𝓝[cornerTriangle] q₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun _ h => h.1⟩
      have hc : Continuous fun y : M =>
          (!₂[T.coord y j, T.coord y k₁] : EuclideanSpace ℝ (Fin 2)) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => by
          fin_cases a <;> exact T.continuous_coord _)
      have : Tendsto q l _ := ((hc.tendsto m).comp hx0).mono_left inf_le_left
      rwa [← eq_of_triangleMap_eq hk mem_cornerTriangle_half hmk] at this
    obtain ⟨Λ₀, hΛ₀⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
      (LinearMap.ker_eq_bot.2 hLi)
    obtain ⟨h1, h2⟩ := hL.tendsto_smul_sub (Λ := Λ₀.toContinuousLinearMap)
      (fun v => LinearMap.congr_fun hΛ₀ v) hq (c := fun t => t⁻¹)
      ((hslope.mono_left inf_le_left).congr' (hev.mono fun t ht => by
        simp [Function.comp, ht.2, hmk]))
    refine ⟨_, ge_of_tendsto (((PiLp.continuous_apply 2 _ (1 : Fin 2)).tendsto _).comp h1) ?_,
      h2 inferInstance⟩
    filter_upwards [hev, (eventually_mem_nhdsWithin).filter_mono inf_le_left] with t ht ht0
    simpa [hq₀] using mul_nonneg (inv_nonneg.2 (mem_Ioi.1 ht0).le) ht.1.2.1
  have hev2 := hx0.eventually (eventually_mem_pair h h' hne)
  by_cases hfr : ∃ᶠ t in 𝓝[>] (0 : ℝ), ∀ l, l ∉ ({i, j, k'} : Finset _) → T.coord (x t) l = 0
  · obtain ⟨u, hu, hLu⟩ := hside h' hm' hD' hD'i hfr
    have : u = -!₂[0, 1] := hD'i (by rw [map_neg]; exact hLu)
    rw [this] at hu
    norm_num at hu
  · have hk : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ l, l ∉ ({i, j, k} : Finset _) → T.coord (x t) l = 0 := by
      filter_upwards [hev2, not_frequently.1 hfr] with t ht ht'
      exact ht.resolve_right ht'
    obtain ⟨u, hu, hLu⟩ := hside h rfl hD hDi hk.frequently
    refine ⟨-u, ?_, by rw [map_neg, hLu, hν, neg_neg]⟩
    rcases hu.eq_or_lt with hu0 | hu0
    · exfalso
      have h1 : u = (u 0) • !₂[1, 0] := by
        refine PiLp.ext fun l => ?_
        fin_cases l <;> simp [← hu0]
      have h2 : D' !₂[0, 1] = D' (-(u 0) • !₂[1, 0]) := by
        rw [map_smul, he, ← map_smul, neg_smul, map_neg, ← h1, hLu, hν, neg_neg]
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hD'i h2)
    · simpa using hu0

end TriangulationB

end
