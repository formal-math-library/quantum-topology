/-
The simplices of a subdivided gluing read in the tetrahedra.
-/
import Canon.NormalSurfaces.ZeroEfficient.Proofs.SphereSideSubdivision
import Canon.Lemmas.NormalSurfaces.Sweep.Stage
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors

/-!
# Lifts of simplices to the tetrahedra

A subdivision of the polyhedron of the second subdivision of a gluing is read in the tetrahedra by
the weights of their points, which are linear and injective on each chamber of coordinates.  Each
simplex through a point of a tetrahedron lifts to a chamber at that point.  An edge between lifts
is known by its image, up to the partner face when it lies in one face, and two such edges meet
at common ends alone.

## Main definitions

* `NormalSurfaces.chamber`: the points whose coordinates and centred coordinates have given orders.
* `NormalSurfaces.spot`: the image of a point of a tetrahedron in the subdivided polyhedron.
* `NormalSurfaces.IsLiftedEdge`: two lifts of the ends of an edge in one chamber.

## Main results

* `NormalSurfaces.exists_lifts`: simplices lift.
* `NormalSurfaces.IsLiftedEdge.meet`: lifted edges meet at common ends alone.
* `NormalSurfaces.IsLiftedEdge.eq_of_interior`, `NormalSurfaces.IsLiftedEdge.eq_or_eq_of_face`:
  uniqueness of lifts.
-/

open Equiv Set Finset Geometry Canon Canon.BarycentricChamber

noncomputable section

namespace NormalSurfaces

variable {σ : Type} (K : TetrahedralGluing σ) [DecidableEq K.secondSubdivision.Vertices]

/-- The points of the standard simplex whose coordinates are decreasing in the order `π` and whose
centred coordinates are decreasing in the order `ρ`. -/
def chamber (π ρ : Perm (Fin 4)) : Set (Fin 4 → ℝ) :=
  {y | y ∈ stdSimplex ℝ (Fin 4) ∧ Antitone (y ∘ π) ∧ Antitone (toCentred (y ∘ π) ∘ ρ)}

/-- Each point of the simplex lies in a chamber. -/
theorem exists_mem_chamber {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) :
    ∃ π ρ, y ∈ chamber π ρ :=
  let ⟨π, ρ, hπ, hρ⟩ := TetrahedralGluing.exists_chamber y
  ⟨π, ρ, hy, hπ, hρ⟩

/-- Chambers are convex. -/
theorem convex_chamber (π ρ : Perm (Fin 4)) : Convex ℝ (chamber π ρ) := by
  rintro y ⟨hy, hy₁, hy₂⟩ z ⟨hz, hz₁, hz₂⟩ a b ha hb hab
  have hlin : toCentred ((a • y + b • z) ∘ π) =
      a • toCentred (y ∘ π) + b • toCentred (z ∘ π) := by
    change TetrahedralGluing.toCentredLinear (a • (y ∘ π) + b • (z ∘ π)) = _
    simp [TetrahedralGluing.toCentredLinear, map_add]
  refine ⟨convex_stdSimplex ℝ _ hy hz ha hb hab, fun i j h => ?_, fun i j h => ?_⟩
  · simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h₁ := hy₁ h; have h₂ := hz₁ h
    simp only [Function.comp_apply] at h₁ h₂
    nlinarith
  · simp only [hlin, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h₁ := hy₂ h; have h₂ := hz₂ h
    simp only [Function.comp_apply] at h₁ h₂
    nlinarith

/-- A chamber read on a partner face is a chamber. -/
theorem relabel_mem_chamber (τ : Perm (Fin 4)) {π ρ : Perm (Fin 4)} {y : Fin 4 → ℝ}
    (hy : y ∈ chamber π ρ) : relabel τ y ∈ chamber (τ * π) ρ := by
  have h : relabel τ y ∘ ⇑(τ * π) = y ∘ π := funext fun i => by simp [relabel]
  refine ⟨⟨fun c => hy.1.1 _, (Equiv.sum_comp τ.symm y).trans hy.1.2⟩, ?_, ?_⟩
  · rw [h]; exact hy.2.1
  · rw [h]; exact hy.2.2

/-- The image of a point of a tetrahedron in the polyhedron of the second subdivision. -/
def spot (t : σ) (y : Fin 4 → ℝ) : K.secondSubdivision.Vertices → ℝ :=
  K.secondWeights (K.pointIn t y)

/-- On a chamber the image is linear. -/
theorem spot_eq (t : σ) {π ρ : Perm (Fin 4)} {y : Fin 4 → ℝ} (hy : y ∈ chamber π ρ) :
    spot K t y = K.chamberWeights ((t, π), ρ) y := by
  rw [spot, K.pointIn_of_mem t hy.1]
  exact K.secondWeights_mk t ⟨y, hy.1⟩ hy.2.1 hy.2.2

/-- Glued points have one image. -/
theorem spot_relabel {t : σ} {a : Fin 4} {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4))
    (ha : y a = 0) :
    spot K (K.partner (t, a)).1 (relabel (K.vertexMap (t, a)) y) = spot K t y := by
  have hy' : relabel (K.vertexMap (t, a)) y ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun c => hy.1 _, (Equiv.sum_comp _ y).trans hy.2⟩
  rw [spot, spot, K.pointIn_of_mem _ hy', K.pointIn_of_mem _ hy]
  exact congrArg K.secondWeights
    (Quot.sound ⟨a, ha, rfl, fun c => congrArg y (Equiv.symm_apply_apply _ c)⟩).symm

/-- The linear map of a chamber takes at its corners the centred coordinates. -/
theorem chamberWeights_cornerVertex (x : (σ × Perm (Fin 4)) × Perm (Fin 4)) (y : Fin 4 → ℝ)
    (i : Fin 4) : K.chamberWeights x y (K.secondSubdivision.cornerVertex (x, i)) =
      toCentred (toCentred (y ∘ x.1.2) ∘ x.2) i := by
  rw [K.chamberWeights_apply, Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj
    ((TetrahedralGluing.subdivision K).cellLabels_eq (fun _ => rfl)
      ((TetrahedralGluing.subdivision K).cornerVertex_eq_iff.1 h)).1) (by simp), if_pos rfl]

/-- The linear map of a chamber is injective. -/
theorem chamberWeights_injective (x : (σ × Perm (Fin 4)) × Perm (Fin 4)) :
    Function.Injective (K.chamberWeights x) := by
  intro y z h
  have h₁ : toCentred (toCentred (y ∘ x.1.2) ∘ x.2) = toCentred (toCentred (z ∘ x.1.2) ∘ x.2) :=
    funext fun i => by
      rw [← chamberWeights_cornerVertex K x y i, ← chamberWeights_cornerVertex K x z i, h]
  have h₂ : toCentred (y ∘ x.1.2) = toCentred (z ∘ x.1.2) := by
    have := congrArg ofCentred h₁
    rw [ofCentred_toCentred, ofCentred_toCentred] at this
    exact x.2.surjective.injective_comp_right this
  have := congrArg ofCentred h₂
  rw [ofCentred_toCentred, ofCentred_toCentred] at this
  exact x.1.2.surjective.injective_comp_right this

/-- On a chamber the image is injective. -/
theorem injOn_spot (t : σ) (π ρ : Perm (Fin 4)) : InjOn (spot K t) (chamber π ρ) :=
  fun _ hy _ hz h => chamberWeights_injective K _ (by rwa [← spot_eq K t hy, ← spot_eq K t hz])

/-- On a segment in a chamber the image is affine. -/
theorem spot_lineMap (t : σ) {π ρ : Perm (Fin 4)} {y z : Fin 4 → ℝ} (hy : y ∈ chamber π ρ)
    (hz : z ∈ chamber π ρ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    spot K t (AffineMap.lineMap y z r) = AffineMap.lineMap (spot K t y) (spot K t z) r := by
  rw [spot_eq K t ((convex_chamber π ρ).lineMap_mem hy hz hr), spot_eq K t hy, spot_eq K t hz]
  simp [AffineMap.lineMap_apply_module]

variable [Fintype K.secondSubdivision.Vertices]

/-- A point of the polyhedron in the span of the corners of a chamber comes from it. -/
theorem exists_mem_chamber_spot_eq (t : σ) (π ρ : Perm (Fin 4))
    {z : K.secondSubdivision.Vertices → ℝ} (hz : z ∈ (subdivisionComplex K).space)
    (hsupp : ∀ v, (∀ i, K.secondSubdivision.cornerVertex (((t, π), ρ), i) ≠ v) → z v = 0) :
    ∃ y ∈ chamber π ρ, spot K t y = z := by
  obtain ⟨h0, h1, -⟩ := SpineModels.mem_space_realise_iff.1 hz
  set c : Fin 4 → K.secondSubdivision.Vertices := fun i =>
    K.secondSubdivision.cornerVertex (((t, π), ρ), i) with hc
  have hinj : Function.Injective c := fun i j h =>
    ((TetrahedralGluing.subdivision K).cellLabels_eq (fun _ => rfl)
      ((TetrahedralGluing.subdivision K).cornerVertex_eq_iff.1 h)).1
  have hw : (fun i => z (c i)) ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun i => h0 _, ?_⟩
    rw [← h1, ← Finset.sum_subset (Finset.univ.image c).subset_univ fun v _ hv => hsupp v fun i hi
        =>
      hv (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩), Finset.sum_image hinj.injOn]
  set w₁ := ofCentred (fun i => z (c i)) ∘ ρ.symm with hw₁
  have hs₁ := isSorted_iff.1 (isSorted_ofCentred hw)
  have hw₁' : w₁ ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun j => hs₁.1.1 _, (Equiv.sum_comp ρ.symm _).trans hs₁.1.2⟩
  have hs₂ := isSorted_iff.1 (isSorted_ofCentred hw₁')
  set y := ofCentred w₁ ∘ π.symm with hy
  have hyπ : y ∘ π = ofCentred w₁ := funext fun j => by simp [hy]
  have hwρ : w₁ ∘ ρ = ofCentred fun i => z (c i) := funext fun j => by simp [hw₁]
  have hmem : y ∈ chamber π ρ := by
    refine ⟨⟨fun j => hs₂.1.1 _, (Equiv.sum_comp π.symm _).trans hs₂.1.2⟩, hyπ ▸ hs₂.2, ?_⟩
    rw [hyπ, toCentred_ofCentred, hwρ]
    exact hs₁.2
  refine ⟨y, hmem, funext fun v => ?_⟩
  rw [spot_eq K t hmem, K.chamberWeights_apply]
  simp only [hyπ, toCentred_ofCentred, hwρ]
  by_cases hv : ∃ i, c i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj (hinj h)) (by simp), if_pos rfl]
  · push Not at hv
    rw [hsupp v hv, Finset.sum_eq_zero fun i _ => if_neg (hv i)]

variable (T : SimplicialComplex ℝ (K.secondSubdivision.Vertices → ℝ))

/-- The image of a point of a tetrahedron is a point of the polyhedron. -/
theorem spot_mem_space (t : σ) (y : Fin 4 → ℝ) : spot K t y ∈ (subdivisionComplex K).space := by
  rw [subdivisionComplex, ← K.range_secondWeights]
  exact mem_range_self _

/-- **Lifting simplices.**  A simplex of a subdivision whose open face holds the image of a point
of a chamber lifts to that chamber, the point having positive weights at the lifts. -/
theorem exists_lifts (hT : IsSubdivision T (subdivisionComplex K)) (t : σ) {π ρ : Perm (Fin 4)}
    {y : Fin 4 → ℝ} (hy : y ∈ chamber π ρ) {s : Finset (K.secondSubdivision.Vertices → ℝ)}
    (hs : s ∈ T.faces) (hys : spot K t y ∈ openFace s) :
    ∃ (l : (K.secondSubdivision.Vertices → ℝ) → Fin 4 → ℝ) (w : _ → ℝ),
      (∀ v ∈ s, l v ∈ chamber π ρ ∧ spot K t (l v) = v ∧ 0 < w v) ∧
        ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • l v = y := by
  obtain ⟨w, hw, hw₁, hwy⟩ := hys
  have hvX : ∀ v ∈ s, v ∈ (subdivisionComplex K).space := fun v hv =>
    hT.space_eq ▸ T.convexHull_subset_space hs (subset_convexHull ℝ _ hv)
  have hzero : ∀ v ∈ s, ∀ i, (∀ j, K.secondSubdivision.cornerVertex (((t, π), ρ), j) ≠ i) →
      v i = 0 := by
    intro v hv i hi
    have h0 : spot K t y i = 0 := by
      rw [spot_eq K t hy, K.chamberWeights_apply]
      exact Finset.sum_eq_zero fun j _ => if_neg (hi j)
    rw [← hwy] at h0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_zero_iff_of_nonneg fun u hu => ?_] at h0
    · simpa [(hw v hv).ne'] using h0 v hv
    · exact mul_nonneg (hw u hu).le ((SpineModels.mem_space_realise_iff.1 (hvX u hu)).1 i)
  have hlift := fun v hv => exists_mem_chamber_spot_eq K t π ρ (hvX v hv) (hzero v hv)
  choose! l hl hlv using hlift
  refine ⟨l, w, fun v hv => ⟨hl v hv, hlv v hv, hw v hv⟩, hw₁,
    chamberWeights_injective K ((t, π), ρ) ?_⟩
  rw [map_sum, ← spot_eq K t hy, ← hwy]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [map_smul, ← spot_eq K t (hl v hv), hlv v hv]

/-- Coordinates that vanish at a point vanish at the lifts of its simplex. -/
theorem eq_zero_of_sum_eq_zero {ι : Type*} {s : Finset ι} {l : ι → Fin 4 → ℝ} {w : ι → ℝ}
    (hl : ∀ v ∈ s, l v ∈ stdSimplex ℝ (Fin 4)) (hw : ∀ v ∈ s, 0 < w v) {a : Fin 4}
    (h : (∑ v ∈ s, w v • l v) a = 0) {v : ι} (hv : v ∈ s) : l v a = 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg
    fun u hu => mul_nonneg (hw u hu).le ((hl u hu).1 a)] at h
  simpa [(hw v hv).ne'] using h v hv

/-- A vertex in the hull of a face is one of its points. -/
theorem mem_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ T.faces) {u : E}
    (hu : u ∈ T.vertices) (h : u ∈ convexHull ℝ (s : Set E)) : u ∈ s := by
  have := T.inter_subset_convexHull hu hs ⟨by simp, h⟩
  rw [Finset.coe_singleton] at this
  by_contra hus
  rw [Set.singleton_inter_eq_empty.2 (by simpa using hus), convexHull_empty] at this
  exact this

/-- Of points on the edge between the corners `c` and `d`, one lies between two others when its
coordinate at `c` does. -/
theorem mem_segment_of_apply {c d : Fin 4} (hcd : c ≠ d) {p q x : Fin 4 → ℝ}
    (h0 : ∀ e, e ≠ c → e ≠ d → p e = 0 ∧ q e = 0 ∧ x e = 0) (hp : p ∈ stdSimplex ℝ (Fin 4))
    (hq : q ∈ stdSimplex ℝ (Fin 4)) (hx : x ∈ stdSimplex ℝ (Fin 4))
    (h : x c ∈ segment ℝ (p c) (q c)) : x ∈ segment ℝ p q := by
  obtain ⟨α, β, hα, hβ, hαβ, e⟩ := h
  have two : ∀ {y : Fin 4 → ℝ}, (∀ e, e ≠ c → e ≠ d → y e = 0) → y ∈ stdSimplex ℝ (Fin 4) →
      y d = 1 - y c := fun {y} hy hys => by
    have := (Fintype.sum_eq_add c d hcd fun e he => hy e he.1 he.2).symm.trans hys.2
    linarith
  refine ⟨α, β, hα, hβ, hαβ, funext fun i => ?_⟩
  simp only [smul_eq_mul] at e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hic : i = c
  · subst hic; exact e
  by_cases hid : i = d
  · subst hid
    rw [two (fun e he he' => (h0 e he he').1) hp, two (fun e he he' => (h0 e he he').2.1) hq,
      two (fun e he he' => (h0 e he he').2.2) hx]
    linear_combination hαβ - e
  · simp [h0 i hic hid]

/-- Two faces meet in the edge between the two other corners. -/
theorem exists_opposite : ∀ {a b : Fin 4}, a ≠ b →
    ∃ c d, c ≠ d ∧ ∀ e, e ≠ c → e ≠ d → e = a ∨ e = b := by
  decide

/-- Two lifts, in one chamber of a tetrahedron, of the ends of an edge. -/
structure IsLiftedEdge (t : σ) (y z : Fin 4 → ℝ) : Prop where
  /-- The lifts are different. -/
  ne : y ≠ z
  /-- They lie in one chamber. -/
  exists_chamber : ∃ π ρ, y ∈ chamber π ρ ∧ z ∈ chamber π ρ
  /-- Their images span an edge. -/
  pair_mem : {spot K t y, spot K t z} ∈ T.faces

variable {K T}

namespace IsLiftedEdge

variable {t t' : σ} {y z y' z' : Fin 4 → ℝ}

/-- A lifted edge reversed. -/
theorem symm (h : IsLiftedEdge K T t y z) : IsLiftedEdge K T t z y :=
  ⟨h.ne.symm, let ⟨π, ρ, hy, hz⟩ := h.exists_chamber; ⟨π, ρ, hz, hy⟩,
    Finset.pair_comm (spot K t y) _ ▸ h.pair_mem⟩

/-- The ends have different images. -/
theorem spot_ne (h : IsLiftedEdge K T t y z) : spot K t y ≠ spot K t z :=
  let ⟨π, ρ, hy, hz⟩ := h.exists_chamber
  fun he => h.ne (injOn_spot K t π ρ hy hz he)

/-- The ends are in the simplex. -/
theorem mem_stdSimplex (h : IsLiftedEdge K T t y z) : y ∈ stdSimplex ℝ (Fin 4) :=
  let ⟨_, _, hy, _⟩ := h.exists_chamber
  hy.1

/-- The images of the ends are vertices. -/
theorem spot_mem_vertices (h : IsLiftedEdge K T t y z) : spot K t y ∈ T.vertices :=
  T.down_closed h.pair_mem (by simp) (Finset.singleton_nonempty _)

/-- A lifted edge in a face read on the partner face. -/
theorem map (h : IsLiftedEdge K T t y z) {a : Fin 4} (ha : BothOnFace a y z) :
    IsLiftedEdge K T (K.partner (t, a)).1 (relabel (K.vertexMap (t, a)) y)
      (relabel (K.vertexMap (t, a)) z) := by
  refine ⟨fun he => h.ne (funext fun c => ?_), ?_, ?_⟩
  · simpa [relabel] using congrFun he (K.vertexMap (t, a) c)
  · obtain ⟨π, ρ, hy, hz⟩ := h.exists_chamber
    exact ⟨_, ρ, relabel_mem_chamber _ hy, relabel_mem_chamber _ hz⟩
  · rw [spot_relabel K h.mem_stdSimplex ha.1, spot_relabel K h.symm.mem_stdSimplex ha.2]
    exact h.pair_mem

/-- No other lift of a vertex lies on a lifted edge. -/
theorem eq_of_mem_segment (h : IsLiftedEdge K T t y z) {u : Fin 4 → ℝ}
    (hu : u ∈ segment ℝ y z) (hv : spot K t u ∈ T.vertices) : u = y ∨ u = z := by
  obtain ⟨π, ρ, hy, hz⟩ := h.exists_chamber
  have huc := (convex_chamber π ρ).segment_subset hy hz hu
  rw [segment_eq_image_lineMap] at hu
  obtain ⟨r, hr, rfl⟩ := hu
  have hm := mem_of_mem_convexHull h.pair_mem hv (by
    rw [spot_lineMap K t hy hz hr, Finset.coe_pair, convexHull_pair]
    exact segment_eq_image_lineMap ℝ (spot K t y) _ ▸ mem_image_of_mem _ hr)
  rcases Finset.mem_insert.1 hm with e | e
  · exact .inl (injOn_spot K t π ρ huc hy e)
  · exact .inr (injOn_spot K t π ρ huc hz (Finset.mem_singleton.1 e))

/-- A coordinate vanishes inside a lifted edge only where it vanishes at both ends. -/
theorem lineMap_eq_zero_iff (h : IsLiftedEdge K T t y z) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (c : Fin 4) : AffineMap.lineMap y z r c = 0 ↔ y c = 0 ∧ z c = 0 := by
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun e => ?_, fun ⟨e₁, e₂⟩ => by simp [e₁, e₂]⟩
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg (by linarith [hr.2]) (h.mem_stdSimplex.1 c))
    (mul_nonneg hr.1.le (h.symm.mem_stdSimplex.1 c))] at e
  simpa [hr.1.ne', (sub_pos.2 hr.2).ne'] using e

/-- Inner points of lifted edges with one image are glued. -/
theorem mk_eq (h : IsLiftedEdge K T t y z) (h' : IsLiftedEdge K T t' y' z')
    (he : spot K t' y' = spot K t y) (he' : spot K t' z' = spot K t z) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    Quot.mk K.Glued ⟨t, AffineMap.lineMap y z r,
        (convex_stdSimplex ℝ _).lineMap_mem h.mem_stdSimplex h.symm.mem_stdSimplex hr⟩ =
      Quot.mk K.Glued ⟨t', AffineMap.lineMap y' z' r,
        (convex_stdSimplex ℝ _).lineMap_mem h'.mem_stdSimplex h'.symm.mem_stdSimplex hr⟩ := by
  obtain ⟨π, ρ, hy, hz⟩ := h.exists_chamber
  obtain ⟨π', ρ', hy', hz'⟩ := h'.exists_chamber
  apply K.injective_secondWeights
  rw [← K.pointIn_of_mem, ← K.pointIn_of_mem]
  exact ((spot_lineMap K t hy hz hr).trans
    (by rw [← he, ← he'])).trans (spot_lineMap K t' hy' hz' hr).symm

/-- An edge is determined by two of its inner points. -/
theorem eq_of_lineMap_eq {y z y' z' : Fin 4 → ℝ}
    (h₁ : AffineMap.lineMap y' z' (1 / 2 : ℝ) = AffineMap.lineMap y z (1 / 2 : ℝ))
    (h₂ : AffineMap.lineMap y' z' (1 / 3 : ℝ) = AffineMap.lineMap y z (1 / 3 : ℝ)) :
    y' = y ∧ z' = z := by
  constructor <;> funext c <;>
  · have e₁ := congrFun h₁ c; have e₂ := congrFun h₂ c
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e₁ e₂
    linarith

/-- An edge through the inside of a tetrahedron has one lift. -/
theorem eq_of_interior (h : IsLiftedEdge K T t y z) (hint : ∀ a, ¬BothOnFace a y z)
    (h' : IsLiftedEdge K T t' y' z') (he : spot K t' y' = spot K t y)
    (he' : spot K t' z' = spot K t z) : t' = t ∧ y' = y ∧ z' = z := by
  have key : ∀ r ∈ Ioo (0 : ℝ) 1, t = t' ∧
      AffineMap.lineMap y z r = AffineMap.lineMap y' z' r := fun r hr => by
    have := TetrahedralGluing.eq_of_mk_eq_of_interior
      (fun c hc => hint c ((h.lineMap_eq_zero_iff hr c).1 hc))
      (h.mk_eq h' he he' (Ioo_subset_Icc_self hr))
    exact ⟨congrArg (·.1) this, congrArg (fun p => (p.2 : Fin 4 → ℝ)) this⟩
  obtain ⟨ht, e₁⟩ := key (1 / 2) (by norm_num)
  obtain ⟨-, e₂⟩ := key (1 / 3) (by norm_num)
  exact ⟨ht.symm, eq_of_lineMap_eq e₁.symm e₂.symm⟩

/-- An edge through the inside of a face has two lifts, one in each of the glued faces. -/
theorem eq_or_eq_of_face (h : IsLiftedEdge K T t y z) {a : Fin 4} (ha : BothOnFace a y z)
    (huniq : ∀ b, BothOnFace b y z → b = a) (h' : IsLiftedEdge K T t' y' z')
    (he : spot K t' y' = spot K t y) (he' : spot K t' z' = spot K t z) :
    t' = t ∧ y' = y ∧ z' = z ∨
      t' = (K.partner (t, a)).1 ∧ y' = relabel (K.vertexMap (t, a)) y ∧
        z' = relabel (K.vertexMap (t, a)) z := by
  have key : ∀ r ∈ Ioo (0 : ℝ) 1,
      (t' = t ∧ AffineMap.lineMap y' z' r = AffineMap.lineMap y z r ∧ y' a = 0 ∧ z' a = 0) ∨
      (t' = (K.partner (t, a)).1 ∧ AffineMap.lineMap y' z' r =
          AffineMap.lineMap (relabel (K.vertexMap (t, a)) y) (relabel (K.vertexMap (t, a)) z) r ∧
        ∀ b, y' b = 0 ∧ z' b = 0 → b = (K.partner (t, a)).2) := by
    intro r hr
    have hr' := Ioo_subset_Icc_self hr
    set x : stdSimplex ℝ (Fin 4) := ⟨AffineMap.lineMap y z r,
      (convex_stdSimplex ℝ _).lineMap_mem h.mem_stdSimplex h.symm.mem_stdSimplex hr'⟩
    have hx : ∀ c, x c = 0 → c = a := fun c hc =>
      huniq c ((h.lineMap_eq_zero_iff hr c).1 hc)
    set m : Σ _ : σ, stdSimplex ℝ (Fin 4) :=
      ⟨(K.partner (t, a)).1, TetrahedralGluing.relabelPoint (K.vertexMap (t, a))⁻¹ x⟩ with hm
    have hm0 : ∀ c, ((m.2 : Fin 4 → ℝ) c) = 0 → c = (K.partner (t, a)).2 := fun c hc => by
      rw [← K.vertexMap_self (t, a)]
      have := hx _ hc
      simpa [Perm.inv_def, Equiv.symm_apply_eq] using this
    have hmem := TetrahedralGluing.mem_of_mk_eq (S := {⟨t, x⟩, m}) (fun p hp q hpq => ?_)
      (Or.inl rfl) (h.mk_eq h' he he' hr')
    · rcases hmem with hq | hq
      · obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.1 hq
        have hq := congrArg Subtype.val (eq_of_heq hq)
        exact .inl ⟨rfl, hq, (h'.lineMap_eq_zero_iff hr a).1
          ((congrFun hq a).trans ((h.lineMap_eq_zero_iff hr a).2 ha))⟩
      · obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.1 hq
        have hq := congrArg Subtype.val (eq_of_heq hq)
        refine .inr ⟨rfl, hq.trans (funext fun c => ?_), fun b hb => hm0 b ?_⟩
        · show (AffineMap.lineMap y z r : Fin 4 → ℝ) ((K.vertexMap (t, a))⁻¹ c) = _
          simp [relabel, AffineMap.lineMap_apply_module, Perm.inv_def]
        · exact (congrFun hq b).symm.trans ((h'.lineMap_eq_zero_iff hr b).2 hb)
    · rcases hp with rfl | rfl
      · exact Or.inr (TetrahedralGluing.eq_of_glued_of_unique hx hpq)
      · refine Or.inl ((TetrahedralGluing.eq_of_glued_of_unique hm0 hpq).trans ?_)
        simp only [hm, Prod.mk.eta, K.partner_partner, K.vertexMap_partner]
        refine Sigma.ext rfl (heq_of_eq ?_)
        ext c
        simp
  have hmix : ¬(t' = t ∧ y' a = 0 ∧ z' a = 0 ∧ t' = (K.partner (t, a)).1 ∧
      ∀ b, y' b = 0 ∧ z' b = 0 → b = (K.partner (t, a)).2) := fun ⟨e, e₁, e₂, e₃, e₄⟩ =>
    K.partner_ne (t, a) (Prod.ext (e₃.symm.trans e) (e₄ a ⟨e₁, e₂⟩).symm)
  rcases key (1 / 2) (by norm_num) with ⟨ht, e₁, hy', hz'⟩ | ⟨ht, e₁, hu⟩ <;>
    rcases key (1 / 3) (by norm_num) with ⟨ht', e₂, hy'', hz''⟩ | ⟨ht', e₂, hu'⟩
  · exact .inl ⟨ht, eq_of_lineMap_eq e₁ e₂⟩
  · exact absurd ⟨ht, hy', hz', ht', hu'⟩ hmix
  · exact absurd ⟨ht', hy'', hz'', ht, hu⟩ hmix
  · exact .inr ⟨ht, eq_of_lineMap_eq e₁ e₂⟩

/-- Lifted edges along one edge of a tetrahedron that overlap have a common end. -/
theorem common_end_of_collinear (h : IsLiftedEdge K T t y z) (h' : IsLiftedEdge K T t y' z')
    {c d : Fin 4} (hcd : c ≠ d)
    (hzero : ∀ e, e ≠ c → e ≠ d → y e = 0 ∧ z e = 0 ∧ y' e = 0 ∧ z' e = 0)
    {u : Fin 4 → ℝ} (hu : u ∈ segment ℝ y z) (hu' : u ∈ segment ℝ y' z') :
    y = y' ∨ y = z' ∨ z = y' ∨ z = z' := by
  have hproj : ∀ {p q x : Fin 4 → ℝ}, x ∈ segment ℝ p q → x c ∈ segment ℝ (p c) (q c) :=
    fun {p q x} hx => by
      obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hx
      exact ⟨α, β, hα, hβ, hαβ, rfl⟩
  have hy := h.mem_stdSimplex; have hz := h.symm.mem_stdSimplex
  have hy' := h'.mem_stdSimplex; have hz' := h'.symm.mem_stdSimplex
  have hcases : y' c ∈ segment ℝ (y c) (z c) ∨ z' c ∈ segment ℝ (y c) (z c) ∨
      y c ∈ segment ℝ (y' c) (z' c) ∨ z c ∈ segment ℝ (y' c) (z' c) := by
    have e := hproj hu; have e' := hproj hu'
    simp only [segment_eq_uIcc, Set.mem_uIcc] at e e' ⊢
    grind
  rcases hcases with e | e | e | e
  · rcases h.eq_of_mem_segment
      (mem_segment_of_apply hcd (fun i hi hi' => ⟨(hzero i hi hi').1, (hzero i hi hi').2.1,
      (hzero i hi hi').2.2.1⟩) hy hz hy' e) h'.spot_mem_vertices with e | e
    exacts [.inl e.symm, .inr (.inr (.inl e.symm))]
  · rcases h.eq_of_mem_segment
      (mem_segment_of_apply hcd (fun i hi hi' => ⟨(hzero i hi hi').1, (hzero i hi hi').2.1,
      (hzero i hi hi').2.2.2⟩) hy hz hz' e) h'.symm.spot_mem_vertices with e | e
    exacts [.inr (.inl e.symm), .inr (.inr (.inr e.symm))]
  · rcases h'.eq_of_mem_segment (mem_segment_of_apply hcd (fun i hi hi' => ⟨(hzero i hi hi').2.2.1,
      (hzero i hi hi').2.2.2, (hzero i hi hi').1⟩) hy' hz' hy e) h.spot_mem_vertices with e | e
    exacts [.inl e, .inr (.inl e)]
  · rcases h'.eq_of_mem_segment (mem_segment_of_apply hcd (fun i hi hi' => ⟨(hzero i hi hi').2.2.1,
      (hzero i hi hi').2.2.2, (hzero i hi hi').2.1⟩) hy' hz' hz e) h.symm.spot_mem_vertices with
      e | e
    exacts [.inr (.inr (.inl e)), .inr (.inr (.inr e))]

/-- **Meetings.**  Two lifted edges of one tetrahedron meet at a common end alone. -/
theorem meet (h : IsLiftedEdge K T t y z) (h' : IsLiftedEdge K T t y' z') {u : Fin 4 → ℝ}
    (hu : u ∈ segment ℝ y z) (hu' : u ∈ segment ℝ y' z') :
    y = y' ∨ y = z' ∨ z = y' ∨ z = z' := by
  by_cases heq : ({spot K t y, spot K t z} : Finset _) = {spot K t y', spot K t z'}
  · -- the images agree, say end by end
    wlog he : spot K t y' = spot K t y generalizing y' z'
    · have hm : spot K t z' = spot K t y := by
        have : spot K t y ∈ ({spot K t y', spot K t z'} : Finset _) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact (this.resolve_left fun e => he e.symm).symm
      rcases this h'.symm (segment_symm ℝ y' z' ▸ hu') (heq.trans (Finset.pair_comm _ _)) hm with
        e | e | e | e
      exacts [.inr (.inl e), .inl e, .inr (.inr (.inr e)), .inr (.inr (.inl e))]
    have he' : spot K t z' = spot K t z := by
      have : spot K t z ∈ ({spot K t y', spot K t z'} : Finset _) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact (this.resolve_left fun e => h.spot_ne (e.trans he).symm).symm
    obtain ⟨π, ρ, hy, hz⟩ := h.exists_chamber
    obtain ⟨π', ρ', hy', hz'⟩ := h'.exists_chamber
    rw [segment_eq_image_lineMap] at hu hu'
    obtain ⟨r, hr, rfl⟩ := hu
    obtain ⟨r', hr', hrr'⟩ := hu'
    have hs := congrArg (spot K t) hrr'
    rw [spot_lineMap K t hy hz hr, spot_lineMap K t hy' hz' hr', he, he'] at hs
    obtain rfl : r' = r := AffineMap.lineMap_injective ℝ h.spot_ne hs
    rcases eq_or_lt_of_le hr.1 with h0 | h0
    · subst h0; simp at hrr'; exact .inl hrr'.symm
    rcases eq_or_lt_of_le hr.2 with h1 | h1
    · subst h1; simp at hrr'; exact .inr (.inr (.inr hrr'.symm))
    -- both have the zero coordinates of the meeting point
    have hr₀ : r' ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
    have hz₀ : ∀ e, (y e = 0 ∧ z e = 0) ↔ y' e = 0 ∧ z' e = 0 := fun e => by
      rw [← h.lineMap_eq_zero_iff hr₀, ← h'.lineMap_eq_zero_iff hr₀, hrr']
    by_cases hint : ∀ a, ¬BothOnFace a y z
    · exact .inl (h.eq_of_interior hint h' he he').2.1.symm
    push Not at hint
    obtain ⟨a, ha⟩ := hint
    by_cases huniq : ∀ b, BothOnFace b y z → b = a
    · rcases h.eq_or_eq_of_face ha huniq h' he he' with ⟨-, e, -⟩ | ⟨ht, e, e'⟩
      · exact .inl e.symm
      · -- the partner face is another face
        have hb : BothOnFace (K.partner (t, a)).2 y' z' := by
          rw [← K.vertexMap_self (t, a), e, e']
          constructor <;> simp [relabel, ha.1, ha.2]
        exact absurd (Prod.ext ht.symm (huniq _ ((hz₀ _).2 hb))) (K.partner_ne (t, a))
    push Not at huniq
    obtain ⟨b, hb, hba⟩ := huniq
    obtain ⟨c, d, hcd, hcd'⟩ := exists_opposite hba.symm
    have hu : AffineMap.lineMap y z r' ∈ segment ℝ y z :=
      segment_eq_image_lineMap ℝ y z ▸ mem_image_of_mem _ hr
    have hu' : AffineMap.lineMap y z r' ∈ segment ℝ y' z' :=
      hrr' ▸ segment_eq_image_lineMap ℝ y' z' ▸ mem_image_of_mem _ hr
    refine h.common_end_of_collinear h' hcd (fun e h₁ h₂ => ?_) hu hu'
    rcases hcd' e h₁ h₂ with rfl | rfl
    exacts [⟨ha.1, ha.2, (hz₀ _).1 ha⟩, ⟨hb.1, hb.2, (hz₀ _).1 hb⟩]
  · obtain ⟨π, ρ, hy, hz⟩ := h.exists_chamber
    obtain ⟨π', ρ', hy', hz'⟩ := h'.exists_chamber
    have huc := (convex_chamber π ρ).segment_subset hy hz hu
    have huc' := (convex_chamber π' ρ').segment_subset hy' hz' hu'
    have himg : ∀ {p q π ρ}, p ∈ chamber π ρ → q ∈ chamber π ρ → u ∈ segment ℝ p q →
        spot K t u ∈ convexHull ℝ (({spot K t p, spot K t q} : Finset _) : Set _) := by
      intro p q π ρ hp hq hpq
      rw [segment_eq_image_lineMap] at hpq
      obtain ⟨r, hr, rfl⟩ := hpq
      rw [spot_lineMap K t hp hq hr, Finset.coe_pair, convexHull_pair]
      exact segment_eq_image_lineMap ℝ (spot K t p) _ ▸ mem_image_of_mem _ hr
    have hin := T.inter_subset_convexHull h.pair_mem h'.pair_mem
      ⟨himg hy hz hu, himg hy' hz' hu'⟩
    rw [← Finset.coe_inter] at hin
    set I := ({spot K t y, spot K t z} : Finset _) ∩ {spot K t y', spot K t z'}
    have hI : I.card = 1 := by
      have h1 : 0 < I.card := Finset.card_pos.2 (Finset.coe_nonempty.1
        (convexHull_nonempty_iff.1 ⟨_, hin⟩))
      have h2 : I.card < 2 := by
        by_contra hc
        refine heq ?_
        rw [← Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₂ := {spot K t y', _}))
          ((Finset.card_le_two).trans (not_lt.1 hc)),
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            ((Finset.card_le_two).trans (not_lt.1 hc))]
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hI
    rw [hv, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hin
    have hvm := hv.symm ▸ Finset.mem_singleton_self v
    simp only [I, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hvm
    obtain ⟨p, hp, hup⟩ : ∃ p, (p = y ∨ p = z) ∧ u = p := by
      rcases hvm.1 with e | e
      · exact ⟨y, .inl rfl, injOn_spot K t π ρ huc hy (hin.trans e)⟩
      · exact ⟨z, .inr rfl, injOn_spot K t π ρ huc hz (hin.trans e)⟩
    obtain ⟨q, hq, huq⟩ : ∃ q, (q = y' ∨ q = z') ∧ u = q := by
      rcases hvm.2 with e | e
      · exact ⟨y', .inl rfl, injOn_spot K t π' ρ' huc' hy' (hin.trans e)⟩
      · exact ⟨z', .inr rfl, injOn_spot K t π' ρ' huc' hz' (hin.trans e)⟩
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      simp [hup.symm.trans huq]

end IsLiftedEdge

end NormalSurfaces
