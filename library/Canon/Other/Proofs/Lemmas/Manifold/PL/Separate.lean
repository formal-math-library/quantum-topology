import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Surgery
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.Displace
import Canon.Other.Proofs.Lemmas.Manifold.PL.LocalStructure
import Canon.Other.Proofs.Lemmas.Manifold.PL.RimLabel
import Canon.Other.Proofs.Lemmas.Manifold.PL.SheetSides

/-!
# Pulling apart the sheets of a transversal disc

A transversal singular disc with essential rim is re-glued along its double curves into one
without crossings. Moving each double vertex a little into its corner makes this disc embedded,
with its rim still essential: the result is a piecewise-linear disc.
-/

open Set Topology Filter
open Canon.TriangleSurface

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Type*} [DecidableEq α]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} {R : Set E}
  {T₀ T : Finset (Finset α)} {g : α → E} {σ : α → α} {φ : α → Finset E → E →ᴬ[ℝ] ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] [DecidableEq α] in
/-- The cyclic pairs of an image are the images of the cyclic pairs. -/
theorem cyclicPairs_map (f : α → E) (l : List α) :
    cyclicPairs (l.map f) = (cyclicPairs l).map (Prod.map f f) := by
  rw [cyclicPairs, cyclicPairs, ← List.map_rotate, List.zip_map]

/-- The steps of a walk give its edges. -/
theorem pair_mem_pathEdges : ∀ (x : α) (L : List α) (p : α × α), p ∈ (x :: L).zip L →
    ({p.1, p.2} : Finset α) ∈ pathEdges (x :: L)
  | _, [], _, hp => by simp at hp
  | x, y :: L, p, hp => by
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rw [pathEdges]
    rcases hp with rfl | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (pair_mem_pathEdges y L p hp)

omit [DecidableEq α] in
/-- In a simple cycle of length at least three no step runs back along another. -/
theorem swap_notMem_cyclicPairs {l : List α} (hn : l.Nodup) (h3 : 3 ≤ l.length) {p : α × α}
    (hp : p ∈ cyclicPairs l) : p.swap ∉ cyclicPairs l := by
  intro hp'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  obtain ⟨k, hk, hk'⟩ := List.mem_iff_getElem.1 hp'
  simp only [cyclicPairs, List.length_zip, List.length_rotate, min_self] at hi hk
  simp only [cyclicPairs, List.getElem_zip, List.getElem_rotate, Prod.swap_prod_mk,
    Prod.mk.injEq, hn.getElem_inj_iff] at hk'
  obtain ⟨h₁, h₂⟩ := hk'
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with h | h <;>
    rcases (Nat.succ_le_of_lt hk).eq_or_lt with h' | h' <;>
    simp only [Nat.succ_eq_add_one] at h h' <;>
    simp [h, h', Nat.mod_eq_of_lt] at h₁ h₂ <;> omega

/-- A boundary point lies in a face of the complex that lies in the boundary. -/
theorem exists_face_of_mem_plBoundary [FiniteDimensional ℝ E] (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) {x : E} (hx : x ∈ plBoundary 3 K.space) :
    ∃ t ∈ K.faces, x ∈ convexHull ℝ (t : Set E) ∧
      convexHull ℝ (t : Set E) ⊆ plBoundary 3 K.space := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx.1
  obtain ⟨U, f, hf, hxU, hf0⟩ := hx.2
  obtain ⟨t, ht, hst, hcard, hw⟩ :=
    (mem_plBoundary_iff_exists_face hK hf hs hxs hxU).1 ⟨hx.1, U, f, hf, hxU, hf0⟩
  refine ⟨t, ht, convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hxs),
    fun y hy ↦ ?_⟩
  obtain ⟨s', hs't, hs'ne, hys'⟩ := exists_mem_openFace hy
  obtain ⟨U', f', hf', hyU'⟩ := hX y (K.convexHull_subset_space ht hy)
  exact (mem_plBoundary_iff_exists_face hK hf' (K.down_closed ht hs't hs'ne) hys' hyU').2
    ⟨t, ht, hs't, hcard, hw⟩

namespace IsTransversalDisc

variable (h₀ : IsTransversalDisc K R T₀ g σ φ)
include h₀

/-- The two sheet functions of a double vertex vanish there. -/
theorem value_self {x : α} (hx : x ∈ vertices (partners σ T₀)) {κ : Finset E} (hκ : κ ∈ K.faces)
    (hxκ : g x ∈ convexHull ℝ (κ : Set E)) : φ x κ (g x) = 0 ∧ φ (σ x) κ (g x) = 0 := by
  obtain ⟨t, ht, hxt⟩ := mem_vertices.1 (mem_vertices_of_double hx)
  obtain ⟨h1, h2⟩ := h₀.value_eq_zero t ht x hxt hx x hxt κ hκ hxκ hxκ
  exact ⟨h1, h2.2 hx⟩

end IsTransversalDisc

namespace IsUncrossing

variable (h : IsUncrossing g σ T₀ T) (h₀ : IsTransversalDisc K R T₀ g σ φ)
include h h₀

/-- The triangles of the re-glued disc are affinely independent. -/
theorem affineIndependent {s : Finset α} (hs : s ∈ T) : AffineIndependent ℝ fun x : s ↦ g x := by
  obtain ⟨t, ht, hts⟩ := h.exists_below hs
  refine AffineIndependent.of_set_of_injective ?_
    fun x y hxy ↦ Subtype.ext (h.injOn_triangle s hs x.2 y.2 hxy)
  have hrange : ∀ u : Finset α, range (fun x : u ↦ g x) = ↑(u.image g) := fun u ↦ by
    ext; simp
  rw [hrange, ← hts, ← hrange]
  exact (h₀.affineIndependent t ht).range

/-- Each triangle of the re-glued disc lies in a face. -/
theorem exists_face {s : Finset α} (hs : s ∈ T) :
    ∃ τ ∈ K.faces, ∀ x ∈ s, g x ∈ convexHull ℝ (τ : Set E) := by
  obtain ⟨t, ht, hts⟩ := h.exists_below hs
  obtain ⟨τ, hτ, hsub⟩ := h₀.exists_face t ht
  refine ⟨τ, hτ, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ :=
    Finset.mem_image.1 (hts.symm ▸ Finset.mem_image_of_mem g hx : g x ∈ t.image g)
  exact hyx ▸ hsub y hy

/-- Directions along open faces which point into the corners. -/
theorem exists_directions : ∃ u : α → E,
    (∀ x ∈ vertices T, ∃ f ∈ K.faces, g x ∈ openFace f ∧ u x ∈ vectorSpan ℝ (openFace f)) ∧
    ∀ x ∈ vertices (partners σ T), ∀ c, IsCorner K T₀ T g σ φ x c → ∀ κ ∈ K.faces,
      g x ∈ convexHull ℝ (κ : Set E) →
        (φ x κ).contLinear (u x) = c.1 ∧ (φ (σ x) κ).contLinear (u x) = c.2 := by
  have key : ∀ x : α, ∃ w : E,
      (x ∈ vertices T → ∃ f ∈ K.faces, g x ∈ openFace f ∧ w ∈ vectorSpan ℝ (openFace f)) ∧
      (x ∈ vertices (partners σ T) → ∀ c, IsCorner K T₀ T g σ φ x c → ∀ κ ∈ K.faces,
        g x ∈ convexHull ℝ (κ : Set E) →
          (φ x κ).contLinear w = c.1 ∧ (φ (σ x) κ).contLinear w = c.2) := by
    intro x
    by_cases hx : x ∈ vertices (partners σ T)
    · obtain ⟨c, hc⟩ := h.exists_isCorner h₀ hx
      obtain ⟨f, hf, hxf, w, hw, hval⟩ :=
        h₀.exists_direction x (h.mem_double h₀ hx) (c.1 : ℝ) (c.2 : ℝ)
      refine ⟨w, fun _ ↦ ⟨f, hf, hxf, hw⟩, fun _ c' hc' κ hκ hxκ ↦ ?_⟩
      obtain ⟨e, he, hxe⟩ := mem_vertices.1 hx
      obtain ⟨s₁, hs₁, s₂, hs₂, he₁, he₂, -, p, q, hp, hq, h₁, h₂⟩ := h.exists_sides h₀ he hxe
      rw [show c' = c from Prod.ext
        (((h.corner_eq h₀ hc' hs₂ (he₂ hxe) hx hp).1 h₂).trans
          ((h.corner_eq h₀ hc hs₂ (he₂ hxe) hx hp).1 h₂).symm)
        (((h.corner_eq h₀ hc' hs₁ (he₁ hxe) hx hq).2 h₁).trans
          ((h.corner_eq h₀ hc hs₁ (he₁ hxe) hx hq).2 h₁).symm)]
      exact hval κ hκ hxκ
    · refine ⟨0, fun hxT ↦ ?_, fun h' ↦ absurd h' hx⟩
      obtain ⟨s, hs, hxs⟩ := mem_vertices.1 hxT
      obtain ⟨τ, hτ, hsub⟩ := h.exists_face h₀ hs
      obtain ⟨f, hf, hxf⟩ := exists_face_mem_openFace K (K.convexHull_subset_space hτ (hsub x hxs))
      exact ⟨f, hf, hxf, zero_mem _⟩
  choose u hu₁ hu₂ using key
  exact ⟨u, hu₁, hu₂⟩

/-- The sheet functions of a double vertex take the values of its corner on the directions at
double vertices of the same triangle. -/
theorem value_direction {u : α → E}
    (hu : ∀ x ∈ vertices (partners σ T), ∀ c, IsCorner K T₀ T g σ φ x c → ∀ κ ∈ K.faces,
      g x ∈ convexHull ℝ (κ : Set E) →
        (φ x κ).contLinear (u x) = c.1 ∧ (φ (σ x) κ).contLinear (u x) = c.2)
    {s : Finset α} (hs : s ∈ T) {v x : α} (hvs : v ∈ s) (hxs : x ∈ s)
    (hv : v ∈ vertices (partners σ T)) (hx : x ∈ vertices (partners σ T₀))
    {c : SignType × SignType} (hc : IsCorner K T₀ T g σ φ v c) {κ : Finset E} (hκ : κ ∈ K.faces)
    (hvκ : g v ∈ convexHull ℝ (κ : Set E)) (hxκ : g x ∈ convexHull ℝ (κ : Set E)) :
    (φ v κ (g x) = 0 ∧ φ (σ v) κ (g x) = 0) ∧
      (φ v κ).contLinear (u x) = c.1 ∧ (φ (σ v) κ).contLinear (u x) = c.2 := by
  rcases eq_or_ne x v with rfl | hne
  · exact ⟨h₀.value_self hx hκ hxκ, hu x hv c hc κ hκ hxκ⟩
  have he := h.mem_partners_of_double h₀ hs hvs hxs hne.symm hv hx
  have hxT : x ∈ vertices (partners σ T) := mem_vertices.2 ⟨_, he, by simp⟩
  obtain ⟨c', hc'⟩ := h.exists_isCorner h₀ hxT
  obtain ⟨h₁, h₂⟩ := hu x hxT c' hc' κ hκ hxκ
  obtain ⟨z₁, z₂⟩ := h₀.value_self hx hκ hxκ
  rcases h.corner_eq_of_pair h₀ he hc hc' with ⟨hf, rfl⟩ | ⟨hf, rfl⟩
  · obtain ⟨k₁, k₂⟩ := h₀.sheet_eq hf hκ hvκ hxκ
    rw [← k₁, ← k₂]
    exact ⟨⟨z₁, z₂⟩, h₁, h₂⟩
  · obtain ⟨k₁, k₂⟩ := h₀.sheet_eq hf hκ hvκ (by rwa [h.map_eq])
    rw [h.involutive x] at k₂
    rw [← k₁, ← k₂]
    exact ⟨⟨z₂, z₁⟩, h₂, h₁⟩

/-- At a single point of a triangle the combination of the two sheet functions given by the corner
is positive. -/
theorem corner_pos {s : Finset α} (hs : s ∈ T) {v x : α} (hvs : v ∈ s) (hxs : x ∈ s)
    (hx : x ∉ vertices (partners σ T₀))
    {c : SignType × SignType} (hc : IsCorner K T₀ T g σ φ v c) {κ : Finset E} (hκ : κ ∈ K.faces)
    (hvκ : g v ∈ convexHull ℝ (κ : Set E)) (hxκ : g x ∈ convexHull ℝ (κ : Set E)) :
    0 < (c.1 : ℝ) * φ v κ (g x) + (c.2 : ℝ) * φ (σ v) κ (g x) := by
  have hxW : g x ∉ (vertices (partners σ T₀)).image g := fun hh ↦
    hx ((h₀.mem_double_image_iff (h.vertices_subset (subset_vertices hs hxs))).1 hh)
  rcases hc.2.2 s hs hvs with hd | hd <;>
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (hd κ hκ hvκ (g x) (Finset.mem_image_of_mem g hxs) hxW hxκ)
  · rw [sign_eq_zero_iff.1 e₂, mul_zero, add_zero, ← e₁, sign_mul_self]
    exact abs_pos.2 fun h0 ↦ hc.1 (by rw [← e₁, h0, sign_zero])
  · rw [sign_eq_zero_iff.1 e₁, mul_zero, zero_add, ← e₂, sign_mul_self]
    exact abs_pos.2 fun h0 ↦ hc.2.1 (by rw [← e₂, h0, sign_zero])

/-- Short moves into the corners leave only the common vertices of two triangles common. -/
theorem eventually_inter_subset [FiniteDimensional ℝ E] {u : α → E}
    (hcar : ∀ x ∈ vertices T, ∃ f ∈ K.faces, g x ∈ openFace f ∧ u x ∈ vectorSpan ℝ (openFace f))
    (hu : ∀ x ∈ vertices (partners σ T), ∀ c, IsCorner K T₀ T g σ φ x c → ∀ κ ∈ K.faces,
      g x ∈ convexHull ℝ (κ : Set E) →
        (φ x κ).contLinear (u x) = c.1 ∧ (φ (σ x) κ).contLinear (u x) = c.2)
    {s t : Finset α} (hs : s ∈ T) (ht : t ∈ T) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), convexHull ℝ (displace g u δ '' s) ∩ convexHull ℝ (displace g u δ '' t) ⊆
      convexHull ℝ (displace g u δ '' ↑(s ∩ t)) := by
  by_cases hinj : ∀ x ∈ s, ∀ y ∈ t, g x = g y → x = y
  · refine (eventually_inter_subset_displace g u (h.affineIndependent h₀ hs)
      (h.affineIndependent h₀ ht) ?_).filter_mono nhdsWithin_le_nhds
    obtain ⟨a, ha, has⟩ := h.exists_below hs
    obtain ⟨b, hb, hbt⟩ := h.exists_below ht
    have hrw : s.image g ∩ t.image g = (s ∩ t).image g := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, z, hz, hzx⟩
        exact ⟨x, ⟨hx, hinj x hx z hz hzx.symm ▸ hz⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, x, hx', rfl⟩
    have := h₀.inter_subset a ha b hb
    rwa [← Finset.coe_image, ← Finset.coe_image, has, hbt, hrw, Finset.coe_image,
      Finset.coe_image, Finset.coe_image] at this
  push Not at hinj
  obtain ⟨v, hvs, w, hwt, hvw, hne⟩ := hinj
  obtain rfl : w = σ v :=
    (h.vertex_eq v (subset_vertices hs hvs) w (subset_vertices ht hwt) hvw).resolve_left
      (Ne.symm hne)
  have hv : v ∈ vertices (partners σ T) :=
    h.mem_partners v (subset_vertices hs hvs) (subset_vertices ht hwt) (Ne.symm hne)
  have hσv := h.sigma_mem hv
  obtain ⟨c, hc⟩ := h.exists_isCorner h₀ hv
  obtain ⟨c', hc'⟩ := h.exists_isCorner h₀ hσv
  obtain rfl := h.corner_sigma h₀ hv hc hc'
  obtain ⟨τ, hτ, hsτ⟩ := h.exists_face h₀ hs
  obtain ⟨τ', hτ', htτ⟩ := h.exists_face h₀ ht
  have hvκ : g v ∈ convexHull ℝ (↑(τ ∩ τ') : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hτ hτ' ⟨hsτ v hvs, h.map_eq v ▸ htτ _ hwt⟩
  refine (eventually_disjoint_displace hτ hτ' hsτ htτ (fun x hx ↦ hcar x ?_) fun hne' ↦ ?_).mono
    fun δ hd ↦ by simp [hd.inter_eq]
  · rcases Finset.mem_union.1 hx with hx | hx
    exacts [subset_vertices hs hx, subset_vertices ht hx]
  set κ := τ ∩ τ'
  have hκ : κ ∈ K.faces := K.down_closed hτ Finset.inter_subset_left hne'
  have hsq : (0 : ℝ) < (c.1 : ℝ) * c.1 + (c.2 : ℝ) * c.2 := by
    have := hc.1
    have := hc.2.1
    revert this
    cases hc₁ : c.1 <;> cases hc₂ : c.2 <;> simp_all
  refine ⟨(c.1 : ℝ) • φ v κ + (c.2 : ℝ) • φ (σ v) κ, fun x hx hxκ ↦ ?_, fun x hx hxκ ↦ ?_⟩ <;>
    simp only [ContinuousAffineMap.add_apply, ContinuousAffineMap.smul_apply,
      ContinuousAffineMap.add_contLinear, ContinuousAffineMap.smul_contLinear,
      add_apply, smul_apply, smul_eq_mul]
  · by_cases hxD : x ∈ vertices (partners σ T₀)
    · obtain ⟨⟨z₁, z₂⟩, l₁, l₂⟩ := h.value_direction h₀ hu hs hvs hx hv hxD hc hκ hvκ hxκ
      rw [z₁, z₂, l₁, l₂]
      exact .inr ⟨by simp, hsq⟩
    · exact .inl (h.corner_pos h₀ hs hvs hx hxD hc hκ hvκ hxκ)
  · have hσκ : g (σ v) ∈ convexHull ℝ (κ : Set E) := by rwa [h.map_eq]
    by_cases hxD : x ∈ vertices (partners σ T₀)
    · obtain ⟨⟨z₁, z₂⟩, l₁, l₂⟩ := h.value_direction h₀ hu ht hwt hx hσv hxD hc' hκ hσκ hxκ
      rw [h.involutive v] at z₂ l₂
      refine .inr ⟨by rw [z₁, z₂]; simp, ?_⟩
      rw [l₁, l₂]
      simp only [SignType.coe_neg, mul_neg]
      linarith
    · have := h.corner_pos h₀ ht hwt hx hxD hc' hκ hσκ hxκ
      rw [h.involutive v] at this
      simp only [SignType.coe_neg, neg_mul] at this
      exact .inl (by linarith)

end IsUncrossing

omit [DecidableEq E] in
/-- Vertices realised so that triangles meet in common faces only are distinct. -/
theorem injOn_vertices {P : α → E} (hind : ∀ s ∈ T, AffineIndependent ℝ fun x : s ↦ P x)
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (P '' s) ∩ convexHull ℝ (P '' t) ⊆
      convexHull ℝ (P '' ↑(s ∩ t))) : InjOn P (vertices T) := by
  intro x hx y hy hxy
  obtain ⟨s, hs, hxs⟩ := mem_vertices.1 hx
  obtain ⟨t, ht, hyt⟩ := mem_vertices.1 hy
  have hmem := hint s hs t ht ⟨subset_convexHull ℝ _ ⟨x, hxs, rfl⟩,
    hxy ▸ subset_convexHull ℝ _ ⟨y, hyt, rfl⟩⟩
  have hxt : x ∈ t := by
    have hsub : P '' ↑(s ∩ t) = (fun z : s ↦ P z) '' {z | (z : α) ∈ t} := by
      ext; simp [and_assoc]; grind
    have := convexHull_subset_affineSpan _ hmem
    rw [hsub] at this
    exact ((hind s hs).mem_affineSpan_iff ⟨x, hxs⟩ _).1 this
  exact congrArg Subtype.val ((hind t ht).injective (a₁ := ⟨x, hxt⟩) (a₂ := ⟨y, hyt⟩) hxy)

variable {Y : Type*} [TopologicalSpace Y] {y₀ : Y} {ρ : C(R, Y)}

/-- A rim moved within `R` from one with non-trivial label product stays essential when the
triangles above it are embedded. -/
theorem isEssential_rim {g g' : α → E}
    (hind : ∀ s ∈ T, AffineIndependent ℝ fun x : s ↦ g' x)
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (g' '' s) ∩ convexHull ℝ (g' '' t) ⊆
      convexHull ℝ (g' '' ↑(s ∩ t)))
    (hC : ∀ e ∈ boundary T, ∃ C, Convex ℝ C ∧ C ⊆ R ∧ ∀ x ∈ e, g x ∈ C ∧ g' x ∈ C)
    (hl : ∃ l, IsRim T l ∧ rimProd (rimLabel y₀ ρ) (l.map g) ≠ 1) :
    IsEssential R ρ (⋃ e ∈ boundary T, convexHull ℝ (g' '' e)) := by
  obtain ⟨l, hl, hne⟩ := hl
  rw [rimProd_map] at hne
  obtain ⟨p, hp, hpne⟩ : ∃ p ∈ cyclicPairs l, rimLabel y₀ ρ (g p.1) (g p.2) ≠ 1 := by
    by_contra hno
    push Not at hno
    refine hne (List.prod_eq_one fun z hz ↦ ?_)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    exact hno q hq
  obtain ⟨hseg₀, hjoin⟩ : ∃ hh : segment ℝ (g p.2) (g p.1) ⊆ R,
      Joined y₀ (ρ ⟨g p.2, hh (left_mem_segment ℝ _ _)⟩) := by
    by_contra hno
    exact hpne (dif_neg hno)
  set x := p.2 with hxdef
  have hxb : x ∈ vertices (boundary T) := mem_vertices.2 ⟨{p.1, p.2}, by
    rw [← hl.toFinset_eq, List.mem_toFinset]; exact List.mem_map.2 ⟨p, hp, rfl⟩, by simp [hxdef]⟩
  obtain ⟨t, hxt, hpath, hrot⟩ := hl.exists_start hxb
  replace hne : rimProd (fun a b ↦ rimLabel y₀ ρ (g a) (g b)) (x :: t) ≠ 1 := fun hh ↦
    hne ((rimProd_eq_one_iff_of_isRotated _ hrot).1 hh)
  have hedge : ∀ q ∈ cyclicPairs (x :: t), ({q.1, q.2} : Finset α) ∈ boundary T := fun q hq ↦ by
    rw [← hxt.toFinset_eq, List.mem_toFinset]; exact List.mem_map.2 ⟨q, hq, rfl⟩
  have hstep : ∀ q ∈ (x :: (t ++ [x])).zip (t ++ [x]), rimLabel y₀ ρ (g' q.1) (g' q.2) =
      (rimLabel y₀ ρ (g q.1) (g' q.1))⁻¹ * rimLabel y₀ ρ (g q.1) (g q.2) *
        rimLabel y₀ ρ (g q.2) (g' q.2) := by
    intro q hq
    obtain ⟨C, hconv, hCR, hmem⟩ := hC {q.1, q.2} (by
      rw [← hpath, List.mem_toFinset]; exact pair_mem_pathEdges x _ q hq)
    obtain ⟨ha, ha'⟩ := hmem q.1 (by simp)
    obtain ⟨hb, hb'⟩ := hmem q.2 (by simp)
    rw [← rimLabel_symm, rimLabel_mul ρ hconv hCR ha' ha hb, rimLabel_mul ρ hconv hCR ha' hb hb']
  obtain ⟨e, he, hxe⟩ := mem_vertices.1 hxb
  obtain ⟨C, hconv, hCR, hmem⟩ := hC e he
  obtain ⟨hgx, hgx'⟩ := hmem x hxe
  have hjoin' : Joined y₀ (ρ ⟨g' x, hCR hgx'⟩) := hjoin.trans
    ⟨(segPath ((convex_iff_segment_subset.1 hconv hgx hgx').trans hCR)).map ρ.continuous⟩
  have hne' : rimProd (rimLabel y₀ ρ) ((x :: t).map g') ≠ 1 := by
    rw [rimProd_map, rimProd_cons]
    rw [rimProd_cons] at hne
    intro hone
    apply hne
    rw [List.cons_append] at hone ⊢
    rw [pathProd_conj (fun a b ↦ rimLabel y₀ ρ (g a) (g b)) _
      (fun a ↦ rimLabel y₀ ρ (g a) (g' a)) x (t ++ [x]) hstep,
      List.getLast_cons (by simp), List.getLast_append_singleton] at hone
    have := congrArg (fun z ↦ rimLabel y₀ ρ (g x) (g' x) * z * (rimLabel y₀ ρ (g x) (g' x))⁻¹) hone
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_one, mul_inv_cancel_right] using this
  have hinj := injOn_vertices hind hint
  have hvert : ∀ z ∈ x :: t, z ∈ vertices T := by
    intro z hz
    rw [← List.map_fst_zip (l₁ := x :: t) (l₂ := (x :: t).rotate 1) (by simp),
      List.mem_map] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    exact vertices_boundary_subset (mem_vertices.2 ⟨_, hedge q hq, by simp⟩)
  have hnd : ((x :: t).map g').Nodup :=
    hxt.nodup.map_on fun a ha b hb hab ↦ hinj (hvert a ha) (hvert b hb) hab
  have h3 := hxt.three_le
  have himg : ∀ a b : α, g' '' ↑({a, b} : Finset α) = {g' a, g' b} := fun a b ↦ by
    rw [Finset.coe_pair, image_pair]
  have hunion : (⋃ q ∈ cyclicPairs ((x :: t).map g'), segment ℝ q.1 q.2) =
      ⋃ e ∈ boundary T, convexHull ℝ (g' '' e) := by
    refine Subset.antisymm (iUnion₂_subset fun q hq ↦ ?_) (iUnion₂_subset fun e he ↦ ?_)
    · rw [cyclicPairs_map, List.mem_map] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      rw [Prod.map_fst, Prod.map_snd, ← convexHull_pair, ← himg]
      exact subset_biUnion_of_mem (u := fun e : Finset α ↦ convexHull ℝ (g' '' ↑e)) (hedge q hq)
    · rw [← hxt.toFinset_eq, List.mem_toFinset, List.mem_map] at he
      obtain ⟨q, hq, rfl⟩ := he
      rw [himg, convexHull_pair]
      exact fun y hy ↦ mem_iUnion₂.2 ⟨Prod.map g' g' q,
        by rw [cyclicPairs_map]; exact List.mem_map_of_mem hq, hy⟩
  rw [← hunion]
  refine (rimProd_ne_one_iff_isEssential ρ (x := g' x) (l := t.map g') hnd
    (by simp only [List.length_map]; simp only [List.length_cons] at h3; omega) (fun q hq ↦ ?_)
    (fun q hq r hr hqr ↦ ?_) (hCR hgx') hjoin').1 hne'
  · rw [← List.map_cons, cyclicPairs_map, List.mem_map] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨C, hconv, hCR, hmem⟩ := hC _ (hedge q hq)
    exact (convex_iff_segment_subset.1 hconv (hmem q.1 (by simp)).2
      (hmem q.2 (by simp)).2).trans hCR
  · rw [← List.map_cons, cyclicPairs_map, List.mem_map] at hq hr
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨r, hr, rfl⟩ := hr
    simp only [Prod.map_fst, Prod.map_snd]
    have hef : ({q.1, q.2} : Finset α) ≠ {r.1, r.2} := fun hh ↦ by
      have hh' : ({q.1, q.2} : Set α) = {r.1, r.2} := by
        simpa using congrArg (fun u : Finset α ↦ (u : Set α)) hh
      rcases Set.pair_eq_pair_iff.1 hh' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hqr (by rw [show q = r from Prod.ext h₁ h₂])
      · exact swap_notMem_cyclicPairs hxt.nodup hxt.three_le hq
          ((Prod.ext h₂ h₁ : q.swap = r) ▸ hr)
    set a : Finset α := {q.1, q.2} with ha
    set b : Finset α := {r.1, r.2} with hb
    obtain ⟨(ha2 : a.card = 2), s, hs, has⟩ :=
      mem_edges.1 (boundary_subset_edges (hedge q hq))
    obtain ⟨(hb2 : b.card = 2), s', hs', hbs⟩ :=
      mem_edges.1 (boundary_subset_edges (hedge r hr))
    rw [← convexHull_pair, ← convexHull_pair, ← himg, ← himg]
    have hface : ∀ {u : Finset α}, u ∈ T → ∀ {c d : Finset α}, c ⊆ u → d ⊆ u →
        convexHull ℝ (g' '' c) ∩ convexHull ℝ (g' '' d) ⊆ convexHull ℝ (g' '' ↑(c ∩ d)) := by
      intro u hu c d hc hd
      have hu' : AffineIndependent ℝ ((↑) : ↥(u.image g') → E) := by
        have := (hind u hu).range
        rwa [show range (fun x : u ↦ g' x) = ↑(u.image g') by ext; simp] at this
      rw [← Finset.coe_image, ← Finset.coe_image,
        ← hu'.convexHull_inter (Finset.image_subset_image hc) (Finset.image_subset_image hd)]
      refine convexHull_mono ?_
      rw [← Finset.coe_inter, ← Finset.image_inter_of_injOn, Finset.coe_image]
      exact (hinj.mono (Finset.coe_subset.2 (subset_vertices hu))).mono
        (union_subset (Finset.coe_subset.2 hc) (Finset.coe_subset.2 hd))
    intro y hy
    have h₁ := hint s hs s' hs' ⟨convexHull_mono (image_mono (Finset.coe_subset.2 has)) hy.1,
      convexHull_mono (image_mono (Finset.coe_subset.2 hbs)) hy.2⟩
    have h₂ := hface hs has Finset.inter_subset_left ⟨hy.1, h₁⟩
    have h₃ := hface hs' (Finset.inter_subset_right.trans Finset.inter_subset_right) hbs ⟨h₂, hy.2⟩
    have hsub : (a ∩ (s ∩ s')) ∩ b ⊆ a ∩ b :=
      Finset.inter_subset_inter Finset.inter_subset_left subset_rfl
    have h₄ := convexHull_mono (image_mono (Finset.coe_subset.2 hsub)) h₃
    have hle : (a ∩ b).card ≤ 1 := by
      by_contra hc
      have e₁ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := a) (s₂ := b))
        (by omega)
      have e₂ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := a) (s₂ := b))
        (by omega)
      exact hef (e₁.symm.trans e₂)
    rw [((Finset.card_le_one_iff_subsingleton.1 hle).image g').convex.convexHull_eq] at h₄
    obtain ⟨z, hz, rfl⟩ := h₄
    rw [Finset.coe_inter] at hz
    exact ⟨by simpa [ha] using mem_image_of_mem g' hz.1,
      by simpa [hb] using mem_image_of_mem g' hz.2⟩

/-- A transversal disc with non-trivial rim product yields an embedded piecewise-linear disc with
essential rim. -/
theorem IsTransversalDisc.exists_isPLDiscIn [FiniteDimensional ℝ E]
    (h₀ : IsTransversalDisc K R T₀ g σ φ) (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    {O : Set E} (hO : IsOpen O) (hR : R = O ∩ plBoundary 3 K.space)
    (hl : ∃ l, IsRim T₀ l ∧ rimProd (rimLabel y₀ ρ) (l.map g) ≠ 1) :
    ∃ j, IsPLDiscIn K.space R j ∧ IsEssential R ρ (j '' plSphere 1) := by
  classical
  obtain ⟨T, hT, himg, hsub, hbd, hcross, hl'⟩ :=
    h₀.toIsFolded.exists_uncrossed (fun a b ↦ rimLabel_symm y₀ ρ a b) hl
  have h : IsUncrossing g σ T₀ T := ⟨hT, hsub, himg, hbd, hcross⟩
  obtain ⟨u, hcar, hu⟩ := h.exists_directions h₀
  set B := hK.toFinset.filter fun β : Finset E ↦
    convexHull ℝ (β : Set E) ⊆ plBoundary 3 K.space with hB
  have hmemB : ∀ {β}, β ∈ B ↔ β ∈ K.faces ∧ convexHull ℝ (β : Set E) ⊆ plBoundary 3 K.space := by
    simp [hB]
  have hev₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ s ∈ T, AffineIndependent ℝ fun x : s ↦ displace g u δ x := by
    rw [Finset.eventually_all]
    exact fun s hs ↦ (eventually_affineIndependent_displace g u
      (h.affineIndependent h₀ hs)).filter_mono nhdsWithin_le_nhds
  have hev₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ T, ∀ t ∈ T,
      convexHull ℝ (displace g u δ '' s) ∩ convexHull ℝ (displace g u δ '' t) ⊆
        convexHull ℝ (displace g u δ '' ↑(s ∩ t)) := by
    simp only [Finset.eventually_all]
    exact fun s hs t ht ↦ h.eventually_inter_subset h₀ hcar hu hs ht
  have hev₃ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ T,
      convexHull ℝ (displace g u δ '' s) ⊆ K.space ∧
        ∀ β ∈ B, convexHull ℝ (displace g u δ '' s) ∩ convexHull ℝ (β : Set E) ⊆
          convexHull ℝ (displace g u δ '' ↑(s.filter fun x ↦ g x ∈ convexHull ℝ (β : Set E))) := by
    rw [Finset.eventually_all]
    intro s hs
    obtain ⟨τ, hτ, hsτ⟩ := h.exists_face h₀ hs
    have hc := fun x hx ↦ hcar x (subset_vertices hs hx)
    refine ((eventually_mem_convexHull_filter hτ hτ hsτ hc).mono fun δ hδ ↦
      hδ.1.trans (K.convexHull_subset_space hτ)).and ?_
    rw [Finset.eventually_all]
    exact fun β hβ ↦
      (eventually_mem_convexHull_filter hτ (hmemB.1 hβ).1 hsτ hc).mono fun δ hδ ↦ hδ.2
  have hev₄ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e ∈ boundary T,
      ∃ C, Convex ℝ C ∧ C ⊆ R ∧ ∀ x ∈ e, g x ∈ C ∧ displace g u δ x ∈ C := by
    rw [Finset.eventually_all]
    intro e he
    obtain ⟨f, hf, hfe⟩ := h.boundary_image e he
    have heR : convexHull ℝ (g '' e) ⊆ R := by
      have := h₀.rim_subset f hf
      rwa [← Finset.coe_image, hfe, Finset.coe_image] at this
    obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 (boundary_subset_edges he)
    obtain ⟨τ, hτ, hsτ⟩ := h.exists_face h₀ hs
    set w : α → ℝ := fun _ ↦ (e.card : ℝ)⁻¹
    have hw₁ : ∑ x ∈ e, w x = 1 := by simp [w, he2]
    have hm : ∑ x ∈ e, w x • g x ∈ convexHull ℝ (g '' e) :=
      sum_smul_mem_convexHull_image (fun x _ ↦ by simp [w]) hw₁
    obtain ⟨β, hβ, hmβ, hβsub⟩ :=
      exists_face_of_mem_plBoundary hK hX ((hR ▸ heR hm : _ ∈ O ∩ plBoundary 3 K.space).2)
    have heτ : ∀ x ∈ e, g x ∈ convexHull ℝ (τ : Set E) := fun x hx ↦ hsτ x (hes hx)
    have hmτ : ∑ x ∈ e, w x • g x ∈ convexHull ℝ (↑(τ ∩ β) : Set E) := by
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull hτ hβ
        ⟨(convex_convexHull ℝ _).sum_mem (fun x _ ↦ by simp [w]) hw₁ heτ, hmβ⟩
    have heβ : ∀ x ∈ e, g x ∈ convexHull ℝ (β : Set E) := fun x hx ↦
      convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_right)
        (mem_face_of_weight_pos (K.indep hτ) Finset.inter_subset_left
          (fun z _ ↦ by simp [w]) hw₁ heτ hmτ hx (by simp [w, he2]))
    refine (eventually_convexHull_displace_subset hβ hO heβ
      (fun y hy ↦ (hR ▸ heR hy : y ∈ O ∩ plBoundary 3 K.space).1)
      fun x hx ↦ hcar x (subset_vertices hs (hes hx))).mono ?_
    rintro δ ⟨C, hC, hCsub, hCmem⟩
    exact ⟨C, hC, fun y hy ↦ hR ▸ ⟨(hCsub hy).1, hβsub (hCsub hy).2⟩, hCmem⟩
  obtain ⟨δ, ⟨hind, hint⟩, hspace, hrim⟩ :=
    ((hev₁.and hev₂).and (hev₃.and hev₄)).exists
  obtain ⟨j, hj, hjs⟩ := hT.toIsDisc.exists_bijOn_plBall hind hint
  have hrimR : ∀ e ∈ boundary T, convexHull ℝ (displace g u δ '' e) ⊆ R := fun e he ↦ by
    obtain ⟨C, hC, hCR, hCmem⟩ := hrim e he
    exact (convexHull_min (image_subset_iff.2 fun x hx ↦ (hCmem x hx).2) hC).trans hCR
  refine ⟨j, ⟨hj.isPiecewiseAffineOn, hj.bijOn.injOn, fun z hz ↦ ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (hj.bijOn.mapsTo hz)
    exact (hspace s hs).1 hzs
  · rw [hj.bijOn.image_eq, hjs]
    refine Subset.antisymm ?_ (iUnion₂_subset fun e he ↦ subset_inter ?_
      fun y hy ↦ (hR ▸ hrimR e he hy : y ∈ O ∩ plBoundary 3 K.space).2)
    swap
    · obtain ⟨-, s, hs, hes⟩ := mem_edges.1 (boundary_subset_edges he)
      exact (convexHull_mono (image_mono (Finset.coe_subset.2 hes))).trans
        (subset_biUnion_of_mem (u := fun s : Finset α ↦ convexHull ℝ (displace g u δ '' ↑s)) hs)
    rintro y ⟨hy, hy'⟩
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    obtain ⟨β, hβ, hyβ, hβsub⟩ := exists_face_of_mem_plBoundary hK hX hy'
    have hya := (hspace s hs).2 β (hmemB.2 ⟨hβ, hβsub⟩) ⟨hys, hyβ⟩
    set a := s.filter fun x ↦ g x ∈ convexHull ℝ (β : Set E) with ha
    obtain ⟨e, he, hae⟩ : ∃ e ∈ boundary T, a ⊆ e := by
      have hne : a.Nonempty := by
        by_contra hh
        rw [Finset.not_nonempty_iff_eq_empty] at hh
        simp [hh] at hya
      obtain ⟨t, ht, hts⟩ := h.exists_below hs
      have hmem : ∀ x ∈ s, ∃ z ∈ t, g z = g x := fun x hx ↦
        Finset.mem_image.1 (hts.symm ▸ Finset.mem_image_of_mem g hx : g x ∈ t.image g)
      set a₀ := t.filter fun x ↦ g x ∈ convexHull ℝ (β : Set E)
      have ha₀ : a.image g ⊆ a₀.image g := fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨hxs, hxβ⟩ := Finset.mem_filter.1 hx
        obtain ⟨z, hz, hzx⟩ := hmem x hxs
        exact Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨hz, hzx ▸ hxβ⟩, hzx⟩
      obtain ⟨f, hf, hff⟩ := h₀.exists_boundary_edge t ht β hβ hβsub a₀ (Finset.filter_subset _ _)
        ((hne.image g).mono ha₀).of_image fun x hx ↦ (Finset.mem_filter.1 hx).2
      have haf := ha₀.trans hff
      have hinj : InjOn g (a : Set α) :=
        (h.injOn_triangle s hs).mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
      have hf2 := h₀.card_image_edge (boundary_subset_edges hf)
      have hle := Finset.card_le_card haf
      rw [Finset.card_image_of_injOn hinj, hf2] at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨v, hv⟩ := hne
        obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (haf (Finset.mem_image_of_mem g hv))
        obtain ⟨e, he, hve⟩ := mem_vertices.1 (h.mem_vertices_boundary h₀
          (subset_vertices hs (Finset.filter_subset _ _ hv)) (mem_vertices.2 ⟨f, hf, hw⟩) hwv.symm)
        refine ⟨e, he, fun x hx ↦ ?_⟩
        rwa [Finset.card_le_one.1 (by omega) x hx v hv]
      · refine ⟨a, h.mem_boundary_of_image h₀
          (mem_edges.2 ⟨heq, s, hs, Finset.filter_subset _ _⟩) hf
          (Finset.eq_of_subset_of_card_le haf ?_), subset_rfl⟩
        rw [Finset.card_image_of_injOn hinj, hf2, heq]
    exact mem_iUnion₂.2 ⟨e, he, convexHull_mono (image_mono (Finset.coe_subset.2 hae)) hya⟩
  · rw [hjs]
    exact iUnion₂_subset hrimR
  · rw [hjs]
    exact isEssential_rim hind hint hrim hl'

end Canon
