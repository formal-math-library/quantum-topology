import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.Basic

/-!
# The complement of slabs which cut a space into balls

Disjoint slabs in a three-manifold `U` with boundary `F`, each meeting `F` just over the rim of
its disc, are open in `U`. If all components of their complement are closed balls and the curves
in the middle of their rims leave `F` connected, the complement is one ball, whose sphere consists
of its part of `F` and of the faces of the slabs.

## Main definitions

* `slabFace e p`: the map onto a face of a slab;
* `slabComplement e U`: the points of `U` outside the open slabs.

## Main results

* `nonempty_homeomorph_slabComplement`: the complement is a closed ball;
* `SlabsInBody.norm_apply_eq_one_iff`: its sphere.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ}

/-- The end of the interval on a side. -/
def faceLevel (b : Bool) : Icc (-1 : ℝ) 1 := if b then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩

theorem abs_faceLevel (b : Bool) : |(faceLevel b : ℝ)| = 1 := by cases b <;> simp [faceLevel]

theorem faceLevel_mul_self (b : Bool) : (faceLevel b : ℝ) * faceLevel b = 1 := by
  cases b <;> simp [faceLevel]

theorem faceLevel_injective : Injective faceLevel := fun b b' h => by
  have h' := congrArg Subtype.val h
  cases b <;> cases b' <;> simp [faceLevel] at h' ⊢ <;> norm_num at h'

/-- A point of the ends is the end on a side. -/
theorem exists_eq_faceLevel {s : Icc (-1 : ℝ) 1} (h : |(s : ℝ)| = 1) : ∃ b, s = faceLevel b := by
  rcases abs_eq (zero_le_one (α := ℝ)) |>.1 h with h | h
  exacts [⟨true, Subtype.ext (by simpa [faceLevel] using h)⟩,
    ⟨false, Subtype.ext (by simpa [faceLevel] using h)⟩]

variable (e : Fin m → Slab → X)

/-- The map onto a face of a slab. -/
def slabFace (p : Fin m × Bool) (z : closedBall (0 : E2) 1) : X := e p.1 (z, faceLevel p.2)

/-- The points of a slab strictly between its faces. -/
def slabInterior (i : Fin m) : Set X := e i '' {w | |(w.2 : ℝ)| < 1}

/-- The points of `U` outside the open slabs. -/
def slabComplement (U : Set X) : Set X := U \ ⋃ i, slabInterior e i

variable {e} {U F : Set X} {c : Fin m → Set X}

section

variable (he : ∀ i, Topology.IsEmbedding (e i)) (hsub : ∀ i, range (e i) ⊆ U)
  (hdisj : Pairwise (Disjoint on fun i => range (e i)))
include he hdisj

omit [T2Space X] in
/-- A point determines its slab and its place in it. -/
theorem slab_apply_eq {i j : Fin m} {w w' : Slab} (h : e i w = e j w') : i = j ∧ w = w' := by
  obtain rfl : i = j := by_contra fun hne =>
    Set.disjoint_left.1 (hdisj hne) (mem_range_self w) (h ▸ mem_range_self w')
  exact ⟨rfl, (he i).injective h⟩

omit [T2Space X] in
theorem slab_mem_iUnion_slabInterior_iff {i : Fin m} {w : Slab} :
    e i w ∈ ⋃ j, slabInterior e j ↔ |(w.2 : ℝ)| < 1 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, w, h, rfl⟩⟩
  obtain ⟨j, w', hw', h'⟩ := mem_iUnion.1 h
  obtain ⟨rfl, rfl⟩ := slab_apply_eq he hdisj h'
  exact hw'

include hsub

omit [T2Space X] in
theorem slab_mem_slabComplement_iff {i : Fin m} {w : Slab} :
    e i w ∈ slabComplement e U ↔ ∃ b, w.2 = faceLevel b := by
  simp only [slabComplement, Set.mem_sdiff, hsub i (mem_range_self w), true_and,
    slab_mem_iUnion_slabInterior_iff he hdisj, not_lt]
  refine ⟨fun h => exists_eq_faceLevel (le_antisymm (abs_le.2 w.2.2) h), ?_⟩
  rintro ⟨b, hb⟩
  rw [hb, abs_faceLevel]

omit [T2Space X] in
theorem slabFace_mem_slabComplement (p : Fin m × Bool) (z : closedBall (0 : E2) 1) :
    slabFace e p z ∈ slabComplement e U :=
  (slab_mem_slabComplement_iff he hsub hdisj).2 ⟨p.2, rfl⟩

omit [T2Space X] in
omit hsub in
theorem slabFace_injective {p q : Fin m × Bool} {z w : closedBall (0 : E2) 1}
    (h : slabFace e p z = slabFace e q w) : p = q ∧ z = w := by
  obtain ⟨h1, h2⟩ := slab_apply_eq he hdisj h
  exact ⟨Prod.ext h1 (faceLevel_injective (congrArg Prod.snd h2)), congrArg Prod.fst h2⟩

end

/-- The slabs lie in the three-manifold `U` with boundary `F`, meeting `F` over their rims. -/
structure SlabsInBody (e : Fin m → Slab → X) (U F : Set X) : Prop where
  isManifold : IsTopologicalManifoldWithBoundary 3 U
  isCompact : IsCompact U
  boundary_eq : Subtype.val '' manifoldBoundary 3 U = F
  isEmbedding : ∀ i, Topology.IsEmbedding (e i)
  range_subset : ∀ i, range (e i) ⊆ U
  mem_iff : ∀ i w, e i w ∈ F ↔ ‖(w.1 : E2)‖ = 1
  disjoint : Pairwise (Disjoint on fun i => range (e i))

namespace SlabsInBody

variable (h : SlabsInBody e U F)
include h

omit [T2Space X] in
theorem subset : F ⊆ U := by
  rw [← h.boundary_eq]
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem isClosed_surface : IsClosed F := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 h.isCompact
  rw [← h.boundary_eq]
  exact ((isClosed_manifoldBoundary.isCompact).image continuous_subtype_val).isClosed

omit [T2Space X] in
theorem notMem_of_mem_manifoldInterior {x : U} (hx : x ∈ manifoldInterior 3 U) : (x : X) ∉ F := by
  rw [← h.boundary_eq]
  rintro ⟨y, hy, e'⟩
  exact hy (Subtype.ext e' ▸ hx)

omit [T2Space X] in
/-- An open slab is the trace on `U` of an open set. -/
theorem exists_isOpen_slabInterior (i : Fin m) :
    ∃ O : Set X, IsOpen O ∧ slabInterior e i = O ∩ U := by
  set ρ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let g : closedBall (0 : E2) 1 × ℝ → U := fun a =>
    ⟨e i (a.1, ⟨ρ a.2, Ioo_subset_Icc_self (ρ a.2).2⟩), h.range_subset i (mem_range_self _)⟩
  have hg : Continuous g := ((h.isEmbedding i).continuous.comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp (ρ.continuous.comp continuous_snd)).subtype_mk _))).subtype_mk _
  have hgi : Injective g := fun a b hab => by
    have h1 := (h.isEmbedding i).injective (congrArg Subtype.val hab)
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h1
    exact Prod.ext h1.1 (ρ.injective (Subtype.ext h1.2))
  have hball := isTopologicalManifoldWithBoundary_closedBall (n := 2)
  have hopen := (isOpenMap_of_injective_boundary hball.prod_real h.isManifold hg hgi fun a ha => by
    have hn := mem_manifoldBoundary_closedBall_iff.1
      ((hball.mem_manifoldBoundary_prod_real_iff (p := a)).1 ha)
    exact fun hint => h.notMem_of_mem_manifoldInterior hint ((h.mem_iff i _).2 hn)).isOpen_range
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hopen
  refine ⟨O, hO, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := ρ.surjective ⟨w.2, abs_lt.1 hw⟩
    refine ⟨?_, h.range_subset i (mem_range_self _)⟩
    have hm : g (w.1, t) ∈ Subtype.val ⁻¹' O := hOeq ▸ mem_range_self _
    have he' : (⟨ρ t, Ioo_subset_Icc_self (ρ t).2⟩ : Icc (-1 : ℝ) 1) = w.2 :=
      Subtype.ext (congrArg Subtype.val ht :)
    simpa [g, he'] using hm
  · rintro x ⟨hxO, hxU⟩
    obtain ⟨a, ha⟩ : (⟨x, hxU⟩ : U) ∈ range g := hOeq ▸ hxO
    exact ⟨_, abs_lt.2 (ρ a.2).2, congrArg Subtype.val ha⟩

omit [T2Space X] in
theorem isCompact_slabComplement : IsCompact (slabComplement e U) := by
  choose O hO hOeq using h.exists_isOpen_slabInterior
  convert h.isCompact.diff (isOpen_iUnion hO) using 1
  ext x
  simp only [slabComplement, hOeq, Set.mem_sdiff, mem_iUnion, mem_inter_iff, not_exists]
  exact ⟨fun h' => ⟨h'.1, fun i hi => h'.2 i ⟨hi, h'.1⟩⟩, fun h' => ⟨h'.1, fun i hi => h'.2 i hi.1⟩⟩

/-- The sphere of a ball component of the complement consists of points of `F` and of the faces. -/
theorem norm_apply_eq_one_iff {x₀ : X}
    (ψ : connectedComponentIn (slabComplement e U) x₀ ≃ₜ closedBall (0 : E3) 1)
    (x : connectedComponentIn (slabComplement e U) x₀) :
    ‖(ψ x : E3)‖ = 1 ↔ (x : X) ∈ F ∨ ∃ p, (x : X) ∈ range (slabFace e p) := by
  classical
  have hK : connectedComponentIn (slabComplement e U) x₀ ⊆ (slabComplement e U) :=
    connectedComponentIn_subset _ _
  constructor
  · intro hn
    by_contra hne
    obtain ⟨hxF, hxp⟩ := not_or.1 hne
    have hxr : ∀ i, (x : X) ∉ range (e i) := by
      rintro i ⟨w, hw⟩
      obtain ⟨b, hb⟩ := (slab_mem_slabComplement_iff h.isEmbedding h.range_subset h.disjoint).1
        (show e i w ∈ (slabComplement e U) from hw ▸ hK x.2)
      exact hxp ⟨(i, b), w.1, by rw [← hw, slabFace, ← hb]⟩
    set y : U := ⟨x, (hK x.2).1⟩
    have hy : y ∈ manifoldInterior 3 U :=
      by_contra fun hb =>
        hxF (h.boundary_eq.le
          (mem_image_of_mem Subtype.val (show y ∈ manifoldBoundary 3 U from hb)))
    obtain ⟨χ, hχ⟩ := hy
    set N : Set U := χ.source ∩ Subtype.val ⁻¹' (⋃ i, range (e i))ᶜ
    have hN : IsOpen N := χ.open_source.inter ((isClosed_iUnion_of_finite fun i =>
      (isCompact_range (h.isEmbedding i).continuous).isClosed).isOpen_compl.preimage
      continuous_subtype_val)
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1
      (χ.isOpen_image_of_subset_source hN inter_subset_left) (χ y)
      (mem_image_of_mem χ ⟨hχ, by simpa using hxr⟩)
    have hsrc : ∀ v ∈ ball (χ y) r, v ∈ χ.target ∧ (χ.symm v : X) ∈ (slabComplement e U) :=
      fun v hv => by
      obtain ⟨z, hz, rfl⟩ := hrsub hv
      refine ⟨χ.map_source hz.1, ?_⟩
      rw [χ.left_inv hz.1]
      exact ⟨z.2, fun hm => hz.2 (iUnion_mono (fun i => image_subset_range _ _) hm)⟩
    have hcont : ContinuousOn (fun v => (χ.symm v : X)) (ball (χ y) r) :=
      continuous_subtype_val.comp_continuousOn (χ.continuousOn_symm.mono fun v hv => (hsrc v hv).1)
    have hKv : ∀ v ∈ ball (χ y) r, (χ.symm v : X) ∈ connectedComponentIn (slabComplement e U) x₀ :=
      fun v hv => by
      have hsub' := ((convex_ball (χ y) r).isPreconnected.image _ hcont).subset_connectedComponentIn
        ⟨χ y, mem_ball_self hr, congrArg Subtype.val (χ.left_inv hχ)⟩
          (image_subset_iff.2 fun v hv => (hsrc v hv).2)
      rw [connectedComponentIn_eq x.2]
      exact hsub' (mem_image_of_mem _ hv)
    let k : E3 → closedBall (0 : E3) 1 := fun v =>
      if hv : (χ.symm v : X) ∈ connectedComponentIn (slabComplement e U) x₀ then ψ ⟨_, hv⟩ else ψ x
    have hk : ContinuousOn k (ball (χ y) r) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (ball (χ y) r).domRestrict k =
          fun v : ball (χ y) r => ψ ⟨_, hKv v v.2⟩ :=
        funext fun v : ball (χ y) r => dif_pos (hKv v v.2)
      rw [this]
      exact ψ.continuous.comp ((hcont.domRestrict).subtype_mk _)
    have hki : InjOn k (ball (χ y) r) := fun a ha b hb hab => by
      simp only [k, dif_pos (hKv a ha), dif_pos (hKv b hb)] at hab
      exact χ.symm.injOn (hsrc a ha).1 (hsrc b hb).1
        (Subtype.ext (congrArg Subtype.val (ψ.injective hab) :))
    have hint := (isOpen_image_and_subset_manifoldInterior
      (isTopologicalManifoldWithBoundary_closedBall (n := 3)) isOpen_ball hk hki).2
      (mem_image_of_mem k (mem_ball_self hr))
    have hky : k (χ y) = ψ x := by
      simp only [k, χ.left_inv hχ, y]
      rw [dif_pos x.2]
    exact (mem_manifoldBoundary_closedBall_iff.2 (hky ▸ hn : ‖(k (χ y) : E3)‖ = 1)) hint
  · intro hx
    refine ((mem_closedBall_zero_iff.1 (ψ x).2).lt_or_eq).resolve_left fun hlt => ?_
    let k : E3 → U := fun v =>
      if hv : v ∈ closedBall (0 : E3) 1 then ⟨_, (hK (ψ.symm ⟨v, hv⟩).2).1⟩ else ⟨x, (hK x.2).1⟩
    have hk : ContinuousOn k (ball 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (ball (0 : E3) 1).domRestrict k =
          fun v => ⟨_, (hK (ψ.symm ⟨v, ball_subset_closedBall v.2⟩).2).1⟩ :=
        funext fun v => dif_pos (ball_subset_closedBall v.2)
      rw [this]
      exact (continuous_subtype_val.comp (ψ.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _
    have hki : InjOn k (ball 0 1) := fun a ha b hb hab => by
      simp only [k, dif_pos (ball_subset_closedBall ha), dif_pos (ball_subset_closedBall hb)] at hab
      have := ψ.symm.injective (Subtype.ext (congrArg Subtype.val hab :))
      exact congrArg Subtype.val this
    obtain ⟨hop, hint⟩ := isOpen_image_and_subset_manifoldInterior h.isManifold isOpen_ball hk hki
    have hm : (⟨x, (hK x.2).1⟩ : U) ∈ k '' ball 0 1 := ⟨ψ x, mem_ball_zero_iff.2 hlt, by
      simp only [k, dif_pos (ψ x).2, Subtype.coe_eta, ψ.symm_apply_apply]⟩
    rcases hx with hxF | ⟨⟨i, b⟩, z, hz⟩
    · exact h.notMem_of_mem_manifoldInterior (hint hm) hxF
    let t : ℕ → Icc (-1 : ℝ) 1 := fun n => ⟨(1 - 1 / ((n : ℝ) + 1)) * faceLevel b, abs_le.1 (by
      rw [abs_mul, abs_faceLevel, mul_one, abs_of_nonneg (sub_nonneg.2
        ((div_le_one (by positivity)).2 (by simp)))]
      exact sub_le_self _ (by positivity))⟩
    have ht : Tendsto t atTop (𝓝 (faceLevel b)) := by
      rw [tendsto_subtype_rng]
      simpa [t] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1 : ℝ)).mul_const
          (faceLevel b : ℝ)
    have htend : Tendsto (fun n => (⟨e i (z, t n), h.range_subset i (mem_range_self _)⟩ : U))
        atTop (𝓝 ⟨x, (hK x.2).1⟩) := by
      rw [tendsto_subtype_rng]
      simp only [← hz, slabFace]
      exact ((h.isEmbedding i).continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ht)
    obtain ⟨n, v, hv, hvn⟩ := (htend.eventually (hop.mem_nhds hm)).exists
    simp only [k, dif_pos (ball_subset_closedBall hv)] at hvn
    have hC : e i (z, t n) ∈ (slabComplement e U) :=
      (show (ψ.symm ⟨v, ball_subset_closedBall hv⟩ : X) = e i (z, t n) from
        congrArg Subtype.val hvn) ▸ hK (ψ.symm ⟨v, ball_subset_closedBall hv⟩).2
    refine hC.2 ((slab_mem_iUnion_slabInterior_iff h.isEmbedding h.disjoint).2 ?_)
    change |(1 - 1 / ((n : ℝ) + 1)) * faceLevel b| < 1
    rw [abs_mul, abs_faceLevel, mul_one, abs_of_nonneg (sub_nonneg.2
      ((div_le_one (by positivity)).2 (by simp)))]
    exact sub_lt_self _ (by positivity)

omit [T2Space X] in
theorem isPreconnected_range_slabFace (p : Fin m × Bool) :
    IsPreconnected (range (slabFace e p)) := by
  have : PreconnectedSpace (closedBall (0 : E2) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : E2) 1).isPreconnected
  exact isPreconnected_range ((h.isEmbedding p.1).continuous.comp (by fun_prop :
    Continuous fun z : closedBall (0 : E2) 1 => (z, faceLevel p.2)))

/-- Every ball component of the complement meets `F`. -/
theorem exists_mem_surface {x₀ : X}
    (ψ : connectedComponentIn (slabComplement e U) x₀ ≃ₜ closedBall (0 : E3) 1) :
    ∃ y ∈ connectedComponentIn (slabComplement e U) x₀, y ∈ F := by
  set a : E3 := EuclideanSpace.single 0 1
  have ha : ‖a‖ = 1 := by simp [a]
  set x := ψ.symm ⟨a, mem_closedBall_zero_iff.2 ha.le⟩
  rcases (h.norm_apply_eq_one_iff ψ x).1 (by simp [x, ha]) with hx | ⟨p, z, hz⟩
  · exact ⟨x, x.2, hx⟩
  obtain ⟨θ, hθ⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
  refine ⟨slabFace e p ⟨θ, sphere_subset_closedBall hθ⟩, ?_,
    (h.mem_iff _ _).2 (mem_sphere_zero_iff_norm.1 hθ)⟩
  rw [connectedComponentIn_eq x.2]
  refine (h.isPreconnected_range_slabFace p).subset_connectedComponentIn ⟨z, hz⟩ ?_
    (mem_range_self _)
  rintro _ ⟨w, rfl⟩
  exact slabFace_mem_slabComplement h.isEmbedding h.range_subset h.disjoint p w

/-- If the middle curves leave `F` connected, the part of `F` outside the open slabs is
connected. -/
theorem isPreconnected_surface_inter (hconn : IsPreconnected (F \ ⋃ i, c i))
    (hc : ∀ i, e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i) :
    IsPreconnected (F ∩ slabComplement e U) := by
  classical
  set C := slabComplement e U
  set H : Fin m × Bool → Set X := fun p =>
    e p.1 '' {w | ‖(w.1 : E2)‖ = 1 ∧ 0 ≤ (faceLevel p.2 : ℝ) * w.2}
  set G : Fin m × Bool → Set X := fun p => slabFace e p '' {z | ‖(z : E2)‖ = 1}
  have hH : ∀ p, IsClosed (H p) := fun p => by
    refine ((IsClosed.isCompact ?_).image (h.isEmbedding p.1).continuous).isClosed
    exact (isClosed_eq (f := fun w : Slab => ‖(w.1 : E2)‖)
      (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      (isClosed_le (g := fun w : Slab => (faceLevel p.2 : ℝ) * (w.2 : ℝ)) continuous_const
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
  have hHF : ∀ p, H p ⊆ F := by
    rintro p _ ⟨w, hw, rfl⟩
    exact (h.mem_iff _ _).2 hw.1
  have hHC : ∀ p, H p ∩ C ⊆ G p := by
    rintro ⟨i, b⟩ _ ⟨⟨w, hw, rfl⟩, hC⟩
    obtain ⟨b', hb'⟩ := (slab_mem_slabComplement_iff h.isEmbedding h.range_subset h.disjoint).1 hC
    refine ⟨w.1, hw.1, ?_⟩
    obtain rfl : b = b' := by
      have := hw.2
      rw [hb'] at this
      cases b <;> cases b' <;> simp [faceLevel] at this ⊢ <;> linarith
    simp only [slabFace]
    exact congrArg (e i) (Prod.ext rfl hb'.symm)
  have hG : ∀ p, G p ⊆ F ∩ C ∧ IsPreconnected (G p) ∧ (G p).Nonempty := fun p => by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(h.mem_iff _ _).2 hz,
        slabFace_mem_slabComplement h.isEmbedding h.range_subset h.disjoint p z⟩
    · have hs : IsPreconnected {z : closedBall (0 : E2) 1 | ‖(z : E2)‖ = 1} := by
        rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
        have hi : Subtype.val '' {z : closedBall (0 : E2) 1 | ‖(z : E2)‖ = 1} = sphere 0 1 := by
          ext v
          exact ⟨fun ⟨z, hz, e'⟩ => e' ▸ mem_sphere_zero_iff_norm.2 hz,
            fun hv => ⟨⟨v, sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv, rfl⟩⟩
        rw [hi]
        exact (isConnected_sphere
          (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
          0 zero_le_one).isPreconnected
      exact hs.image _ ((h.isEmbedding p.1).continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn
    · obtain ⟨θ, hθ⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
      exact ⟨_, ⟨⟨θ, sphere_subset_closedBall hθ⟩, mem_sphere_zero_iff_norm.1 hθ, rfl⟩⟩
  have hFC : ∀ x ∈ F ∩ C, x ∉ ⋃ i, c i := by
    rintro x hx hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rw [← hc i] at hi
    obtain ⟨w, hw, rfl⟩ := hi
    exact hx.2.2 ((slab_mem_iUnion_slabInterior_iff h.isEmbedding h.disjoint).2 (by simp [hw.2]))
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov hnt hnt'
  by_contra hempty
  have hno : ∀ x ∈ F ∩ C, x ∈ t → x ∈ t' → False := fun x hx h1 h2 => hempty ⟨x, hx, h1, h2⟩
  have hside : ∀ p, G p ⊆ t ∨ G p ⊆ t' := fun p =>
    isPreconnected_iff_subset_of_disjoint_closed.1 (hG p).2.1 t t' ht ht'
      ((hG p).1.trans hcov)
      (eq_empty_of_forall_notMem fun x hx => hno x ((hG p).1 hx.1) hx.2.1 hx.2.2)
  set T : Set X → Set X := fun s => s ∩ (F ∩ C) ∪ ⋃ p ∈ {p | G p ⊆ s}, H p
  have hT : ∀ s, IsClosed s → IsClosed (T s) := fun s hs =>
    (hs.inter (h.isClosed_surface.inter h.isCompact_slabComplement.isClosed)).union
      ((Set.toFinite _).isClosed_biUnion fun p _ => hH p)
  have hmem : ∀ x ∈ F \ ⋃ i, c i, x ∈ T t ∪ T t' := by
    rintro x ⟨hxF, hxc⟩
    by_cases hxC : x ∈ C
    · exact (hcov ⟨hxF, hxC⟩).imp (fun h1 => .inl ⟨h1, hxF, hxC⟩) fun h1 => .inl ⟨h1, hxF, hxC⟩
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 fun hn => hxC ⟨h.subset hxF, hn⟩)
      have hwn := (h.mem_iff _ _).1 hxF
      obtain ⟨b, hb⟩ : ∃ b, 0 ≤ (faceLevel b : ℝ) * w.2 := by
        rcases le_total 0 (w.2 : ℝ) with h0 | h0
        exacts [⟨true, by simpa [faceLevel] using h0⟩, ⟨false, by simpa [faceLevel] using h0⟩]
      rcases hside (i, b) with h1 | h1
      · exact .inl (.inr (mem_biUnion h1 ⟨w, ⟨hwn, hb⟩, rfl⟩))
      · exact .inr (.inr (mem_biUnion h1 ⟨w, ⟨hwn, hb⟩, rfl⟩))
  obtain ⟨y, ⟨hyF, hyc⟩, hyt, hyt'⟩ := isPreconnected_closed_iff.1 hconn (T t) (T t') (hT t ht)
    (hT t' ht') hmem
    (hnt.elim fun x hx => ⟨x, ⟨hx.1.1, hFC x hx.1⟩, .inl ⟨hx.2, hx.1⟩⟩)
    (hnt'.elim fun x hx => ⟨x, ⟨hx.1.1, hFC x hx.1⟩, .inl ⟨hx.2, hx.1⟩⟩)
  have hin : ∀ s, y ∈ T s → (y ∈ C ∧ y ∈ s) ∨ (y ∉ C ∧ ∃ p, G p ⊆ s ∧ y ∈ H p) := fun s hs => by
    rcases hs with hs | hs
    · exact .inl ⟨hs.2.2, hs.1⟩
    · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hs
      by_cases hyC : y ∈ C
      · exact .inl ⟨hyC, hp (hHC p ⟨hyp, hyC⟩)⟩
      · exact .inr ⟨hyC, p, hp, hyp⟩
  rcases hin t hyt with ⟨hC, h1⟩ | ⟨hC, p, hp, hyp⟩ <;>
    rcases hin t' hyt' with ⟨hC', h2⟩ | ⟨hC', q, hq, hyq⟩
  · exact hno y ⟨hyF, hC⟩ h1 h2
  · exact hC' hC
  · exact hC hC'
  obtain ⟨w, hw, rfl⟩ := hyp
  obtain ⟨w', hw', he'⟩ := hyq
  obtain ⟨hi, hww⟩ := slab_apply_eq h.isEmbedding h.disjoint he'
  subst w'
  have hs0 : (w.2 : ℝ) ≠ 0 := fun h0 =>
    hyc (mem_iUnion.2 ⟨p.1, hc p.1 ▸ ⟨w, ⟨hw.1, h0⟩, rfl⟩⟩)
  obtain ⟨i, b⟩ := p
  obtain ⟨j, b'⟩ := q
  obtain rfl : j = i := hi
  obtain rfl : b = b' := by
    have h1 := hw.2
    have h2 := hw'.2
    cases b <;> cases b' <;> simp [faceLevel] at h1 h2 ⊢ <;> exact hs0
      (le_antisymm (by linarith) (by linarith))
  obtain ⟨x, hx⟩ := (hG (j, b)).2.2
  exact hno x ((hG _).1 hx) (hp hx) (hq hx)

/-- The complement of the open slabs is one closed ball. -/
theorem nonempty_homeomorph_slabComplement (hne : U.Nonempty)
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    (hconn : IsPreconnected (F \ ⋃ i, c i))
    (hc : ∀ i, e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i) :
    ∃ x₀, connectedComponentIn (slabComplement e U) x₀ = slabComplement e U ∧
      Nonempty (connectedComponentIn (slabComplement e U) x₀ ≃ₜ closedBall (0 : E3) 1) := by
  obtain ⟨x₀, hx₀⟩ : (slabComplement e U).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    by_cases hm : x ∈ slabComplement e U
    · exact ⟨x, hm⟩
    · obtain ⟨i, w, -, -⟩ := mem_iUnion.1 (not_not.1 fun hn => hm ⟨hx, hn⟩)
      exact ⟨_, slabFace_mem_slabComplement h.isEmbedding h.range_subset h.disjoint (i, true) w.1⟩
  refine ⟨x₀, subset_antisymm (connectedComponentIn_subset _ _) fun x hx => ?_, hball _ hx₀⟩
  obtain ⟨ψ⟩ := hball x hx
  obtain ⟨ψ₀⟩ := hball x₀ hx₀
  obtain ⟨y, hy, hyF⟩ := h.exists_mem_surface ψ
  obtain ⟨y₀, hy₀, hy₀F⟩ := h.exists_mem_surface ψ₀
  have hsub := (h.isPreconnected_surface_inter hconn hc).subset_connectedComponentIn
    ⟨hy₀F, connectedComponentIn_subset _ _ hy₀⟩ inter_subset_right
    ⟨hyF, connectedComponentIn_subset _ _ hy⟩
  rw [connectedComponentIn_eq hy₀, connectedComponentIn_eq hsub, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hx

end SlabsInBody

end Canon
