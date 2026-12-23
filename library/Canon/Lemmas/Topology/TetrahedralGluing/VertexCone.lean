/-
The cone neighbourhoods of the vertices of a gluing of tetrahedra.
-/
import Canon.Lemmas.Checks.NormalSurface.Manifold
import Canon.Lemmas.PL.ConeNeighborhood
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots

/-!
# Vertices of glued tetrahedra

Cutting a small triangle off each corner at a vertex of a finite gluing gives a connected closed
surface, and the part that is cut off is the cone over it.  So a space with a triangulation all of
whose singular points are vertices is a pseudo 3-manifold.

## Main results

* `FurtherNotions.VertexCone.isConeNeighborhood_vertex`
* `FurtherNotions.VertexCone.isPseudoThreeManifold_of_singularTriangulation`
-/

open Equiv NormalSurface Set TetrahedralGluing Topology

noncomputable section

namespace FurtherNotions.VertexCone

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The coordinates of the point a factor `q` as far from its nearest vertex, if one coordinate
exceeds one half. -/
def stretch (q : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun c => q * x c + (1 - q) * if 1 / 2 < x c then 1 else 0

/-- Near the vertex `a` the point is moved along the segment from it. -/
theorem stretch_eq (q : ℝ) (x : stdSimplex ℝ (Fin 4)) {a : Fin 4} (ha : 1 / 2 < x a) :
    stretch q x = coneScale a q x := by
  funext c
  rw [coneScale_apply, stretch]
  rcases eq_or_ne c a with rfl | hc
  · rw [if_pos ha, Pi.single_eq_same]
  · rw [if_neg (not_lt.2 (coord_le_half x hc.symm ha.le)), Pi.single_eq_of_ne hc]

open Classical in
/-- Stretching on the glued space; points that would leave the tetrahedron stay. -/
def stretchSpace (q : ℝ) : g.space → g.space :=
  Quot.map (fun p => ⟨p.1, if h : stretch q p.2 ∈ stdSimplex ℝ (Fin 4) then ⟨_, h⟩ else p.2⟩) <| by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨i, hi, rfl, hc⟩
    have hs : ∀ c, stretch q y (g.vertexMap (t, i) c) = stretch q x c := fun c => by
      simp only [stretch, hc]
    have hm : stretch q y ∈ stdSimplex ℝ (Fin 4) ↔ stretch q x ∈ stdSimplex ℝ (Fin 4) := by
      refine and_congr ?_ ?_
      · rw [← (g.vertexMap (t, i)).forall_congr_right]
        simp only [hs]
      · rw [← Equiv.sum_comp (g.vertexMap (t, i))]
        simp only [hs]
    refine ⟨i, ?_, rfl, fun c => ?_⟩
    · dsimp only
      split_ifs with h
      · show stretch q x i = 0
        rw [stretch, show (x : Fin 4 → ℝ) i = 0 from hi]
        norm_num
      · exact hi
    · dsimp only
      by_cases h : stretch q x ∈ stdSimplex ℝ (Fin 4)
      · rw [dif_pos h, dif_pos (hm.2 h)]
        exact hs c
      · rw [dif_neg h, dif_neg (mt hm.1 h)]
        exact hc c

/-- Near a vertex a point is moved along the segment from it. -/
theorem stretchSpace_mk (t : τ) (x : stdSimplex ℝ (Fin 4)) {a : Fin 4} (ha : 1 / 2 < x a) {q : ℝ}
    (hq : 0 ≤ q) (h : q * (1 - x a) ≤ 1) :
    stretchSpace g q (Quot.mk _ ⟨t, x⟩) =
      Quot.mk _ ⟨t, coneScale a q x, coneScale_mem x.2 hq h⟩ := by
  have hm : stretch q x ∈ stdSimplex ℝ (Fin 4) := by
    rw [stretch_eq q x ha]
    exact coneScale_mem x.2 hq h
  refine congrArg (fun y => Quot.mk _ (Sigma.mk t y)) ?_
  dsimp only
  rw [dif_pos hm]
  exact Subtype.ext (stretch_eq q x ha)

variable (S : Set g.EndPair)

/-- A positive height is a coordinate at a root. -/
theorem exists_coord_eq_pieceHeight {p : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : 0 < g.pieceHeight S p) : ∃ a, g.AtRoot S p.1 a ∧ p.2 a = g.pieceHeight S p := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun a => if g.AtRoot S p.1 a then p.2 a else 0
  change g.pieceHeight S p = _ at ha
  by_cases hr : g.AtRoot S p.1 a
  · exact ⟨a, hr, (ha.trans (if_pos hr)).symm⟩
  · rw [ha, if_neg hr] at h
    exact absurd h (lt_irrefl _)

/-- A triangle cut off a corner, parallel to the opposite face, is a normal disc. -/
theorem isNormalDisc_coord_eq (a : Fin 4) :
    IsNormalDisc {x | (x : Fin 4 → ℝ) a = 2 / 3} := by
  refine ⟨Homeomorph.refl _, fun i => if i = a then -(1 / 3) else 2 / 3, fun x b => Iff.rfl,
    fun i => ?_, ⟨a, ?_⟩, ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · dsimp only
    rw [if_pos rfl]
    norm_num
  · obtain ⟨b, hb⟩ := exists_ne a
    refine ⟨b, ?_⟩
    dsimp only
    rw [if_neg hb]
    norm_num
  · have key (x : stdSimplex ℝ (Fin 4)) :
        affineValue (fun i => if i = a then -(1 / 3) else 2 / 3) x = 2 / 3 - (x : Fin 4 → ℝ) a := by
      have h : ∀ i, (if i = a then -(1 / 3) else 2 / 3 : ℝ) * (x : Fin 4 → ℝ) i =
          2 / 3 * (x : Fin 4 → ℝ) i - if i = a then (x : Fin 4 → ℝ) i else 0 := fun i => by
        split_ifs <;> ring
      have hx : ∑ i, (x : Fin 4 → ℝ) i = 1 := x.2.2
      simp only [affineValue, h, Finset.sum_sub_distrib, ← Finset.mul_sum, hx,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]
    refine Eq.trans ?_ (image_id _).symm
    ext x
    change (x : Fin 4 → ℝ) a = 2 / 3 ↔ affineValue _ x = 0
    rw [key, sub_eq_zero, eq_comm]

/-- The triangles cut off the corners at the roots make a normal surface. -/
theorem isNormalSurface_rootHeight : g.IsNormalSurface {z | g.rootHeight S z = 2 / 3} := by
  intro t
  refine ⟨(fun a => {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) a = 2 / 3}) '' {a | g.AtRoot S t a},
    (toFinite _).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hne
    refine disjoint_left.2 fun x (hx : x a = 2 / 3) (hy : x b = 2 / 3) => ?_
    have hab : a ≠ b := fun h => hne (by rw [h])
    have := coord_le_half x hab (by rw [hx]; norm_num)
    rw [hy] at this
    norm_num at this
  · rintro _ ⟨a, -, rfl⟩
    exact isNormalDisc_coord_eq a
  · ext x
    simp only [sUnion_image, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, ha, hx⟩
      exact (g.pieceHeight_eq S ⟨t, x⟩ ha (by rw [show x a = 2 / 3 from hx]; norm_num)).trans hx
    · intro (h : g.pieceHeight S ⟨t, x⟩ = 2 / 3)
      obtain ⟨a, ha, hx⟩ := exists_coord_eq_pieceHeight g S (p := ⟨t, x⟩) (by rw [h]; norm_num)
      exact ⟨a, ha, hx.trans h⟩

/-- The triangle cut off a corner, in the glued space. -/
def cutTriangle (t : τ) (a : Fin 4) : Set g.space :=
  (fun x : stdSimplex ℝ (Fin 4) => Quot.mk g.Glued ⟨t, x⟩) '' {x | (x : Fin 4 → ℝ) a = 2 / 3}

/-- The point of a triangle on the edge from its corner to another vertex. -/
theorem exists_mem_cutTriangle {a b : Fin 4} (h : b ≠ a) :
    ∃ x : stdSimplex ℝ (Fin 4), x a = 2 / 3 ∧ ∀ c, c ≠ a → c ≠ b → x c = 0 := by
  refine ⟨⟨fun c => if c = a then 2 / 3 else if c = b then 1 / 3 else 0, fun c => ?_, ?_⟩,
    if_pos rfl, fun c ha hb => (if_neg ha).trans (if_neg hb)⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Fintype.sum_eq_add a b h.symm fun c hc => (if_neg hc.1).trans (if_neg hc.2), if_pos rfl,
      if_neg h, if_pos rfl]
    norm_num

/-- A tetrahedron is mapped to the glued space continuously. -/
theorem continuous_mk (t : τ) :
    Continuous fun x : stdSimplex ℝ (Fin 4) => (Quot.mk g.Glued ⟨t, x⟩ : g.space) :=
  continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)))

/-- A triangle is connected. -/
theorem isConnected_cutTriangle (t : τ) (a : Fin 4) : IsConnected (cutTriangle g t a) := by
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨x, hx, -⟩ := exists_mem_cutTriangle hb
  refine IsConnected.image ⟨⟨x, hx⟩, ?_⟩ _ (continuous_mk g t).continuousOn
  have hc : Convex ℝ (stdSimplex ℝ (Fin 4) ∩ {x | x a = 2 / 3}) :=
    (convex_stdSimplex ℝ _).inter fun x hx y hy r s _ _ hrs => by
      change r * x a + s * y a = 2 / 3
      rw [show x a = 2 / 3 from hx, show y a = 2 / 3 from hy, ← add_mul, hrs, one_mul]
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  convert hc.isPreconnected using 1
  ext x
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨y.2, hy⟩, fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩⟩

/-- A triangle lies on the surface exactly when its corner is at a root. -/
theorem cutTriangle_subset_iff (t : τ) (a : Fin 4) :
    cutTriangle g t a ⊆ {z | g.rootHeight S z = 2 / 3} ↔ g.AtRoot S t a := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_ne a
    obtain ⟨x, hx, -⟩ := exists_mem_cutTriangle hb
    have hh : g.pieceHeight S ⟨t, x⟩ = 2 / 3 := h ⟨x, hx, rfl⟩
    obtain ⟨e, he, hxe⟩ := exists_coord_eq_pieceHeight g S (p := ⟨t, x⟩) (by rw [hh]; norm_num)
    have : e = a := by
      by_contra hne
      have := coord_le_half x hne (by rw [show x e = _ from hxe, hh]; norm_num)
      rw [hx] at this
      norm_num at this
    exact this ▸ he
  · rintro ha _ ⟨x, hx, rfl⟩
    exact (g.pieceHeight_eq S ⟨t, x⟩ ha (by rw [show x a = 2 / 3 from hx]; norm_num)).trans hx

/-- The triangles cut off the corners of one class are glued to a connected surface. -/
theorem isConnected_rootHeight (c : τ × Fin 4) :
    IsConnected {z | g.rootHeight {g.cornerClass c} z = 2 / 3} := by
  set L : Set g.space := {z | g.rootHeight {g.cornerClass c} z = 2 / 3} with hL
  obtain ⟨z₀, hz₀⟩ := (isConnected_cutTriangle g c.1 c.2).nonempty
  have hroot : cutTriangle g c.1 c.2 ⊆ L := (cutTriangle_subset_iff g _ _ _).2 rfl
  -- the triangles in the component of `z₀`
  let P : τ × Fin 4 → Prop := fun x => cutTriangle g x.1 x.2 ⊆ connectedComponentIn L z₀
  have hP : ∀ t i a, a ≠ i → P (t, i) → P ((g.partner (t, a)).1, g.vertexMap (t, a) i) := by
    intro t i a ha h
    obtain ⟨b, hb, hba⟩ : ∃ b, b ≠ i ∧ b ≠ a := by
      clear h
      revert i a
      decide
    obtain ⟨x, hx, hx0⟩ := exists_mem_cutTriangle hb
    have hmem : (Quot.mk _ ⟨t, x⟩ : g.space) ∈ cutTriangle g t i := ⟨x, hx, rfl⟩
    have hr : g.AtRoot {g.cornerClass c} t i :=
      (cutTriangle_subset_iff g _ _ _).1 (h.trans (connectedComponentIn_subset _ _))
    have hsub : cutTriangle g (g.partner (t, a)).1 (g.vertexMap (t, a) i) ⊆ L :=
      (cutTriangle_subset_iff g _ _ _).2 ((g.atRoot_map _ ha).2 hr)
    have hmem' : (Quot.mk _ ⟨t, x⟩ : g.space) ∈
        cutTriangle g (g.partner (t, a)).1 (g.vertexMap (t, a) i) := by
      refine ⟨⟨fun e => x ((g.vertexMap (t, a)).symm e), fun e => x.2.1 _, ?_⟩, ?_, ?_⟩
      · exact (Equiv.sum_comp (g.vertexMap (t, a)).symm _).trans x.2.2
      · change x ((g.vertexMap (t, a)).symm (g.vertexMap (t, a) i)) = 2 / 3
        rw [Equiv.symm_apply_apply, hx]
      · refine (Quot.sound ⟨a, hx0 a ha hba.symm, rfl, fun e => ?_⟩).symm
        change x ((g.vertexMap (t, a)).symm (g.vertexMap (t, a) e)) = x e
        rw [Equiv.symm_apply_apply]
    change (_ : Set g.space) ⊆ _
    rw [connectedComponentIn_eq (h hmem)]
    exact (isConnected_cutTriangle g _ _).isPreconnected.subset_connectedComponentIn hmem' hsub
  let Q : g.EndPair → Prop := Quot.lift (fun x => P (x.1, x.2.1)) <| by
    rintro ⟨t, i, j⟩ _ ⟨a, hi, -, rfl⟩
    refine propext ⟨hP t i a hi, fun h => ?_⟩
    have := hP _ _ (g.vertexMap (t, a) a) ((g.vertexMap (t, a)).injective.ne hi) h
    have he : ((g.partner (t, a)).1, g.vertexMap (t, a) a) = g.partner (t, a) :=
      Prod.ext rfl (g.vertexMap_self (t, a))
    rw [he, g.partner_partner, g.vertexMap_partner] at this
    simpa using this
  have hQ : Q (g.cornerClass c) :=
    (isConnected_cutTriangle g c.1 c.2).isPreconnected.subset_connectedComponentIn hz₀ hroot
  have hsub : L ⊆ connectedComponentIn L z₀ := by
    intro z (hz : g.rootHeight _ z = 2 / 3)
    obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
    change g.pieceHeight _ ⟨t, x⟩ = 2 / 3 at hz
    obtain ⟨a, ha, hx⟩ := exists_coord_eq_pieceHeight g _ (p := ⟨t, x⟩) (by rw [hz]; norm_num)
    have : Q (g.cornerClass (t, a)) := by
      rw [show g.cornerClass (t, a) = g.cornerClass c from ha]
      exact hQ
    exact this ⟨x, hx.trans hz, rfl⟩
  exact ⟨⟨z₀, hroot hz₀⟩,
    (hsub.antisymm (connectedComponentIn_subset _ _)) ▸ isPreconnected_connectedComponentIn⟩

/-- The point at the height `1 - s / 3` on the segment from a root through a point of the
surface. -/
theorem rootHeight_stretchSpace {t : τ} {a : Fin 4} {x : stdSimplex ℝ (Fin 4)}
    (ha : g.AtRoot S t a) (hx : x a = 2 / 3) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    g.rootHeight S (stretchSpace g s (Quot.mk _ ⟨t, x⟩)) = 1 - s / 3 := by
  have ha' : (1 : ℝ) / 2 < x a := by rw [hx]; norm_num
  have hs := one_sub_coneScale a s x
  rw [show (x : Fin 4 → ℝ) a = 2 / 3 from hx] at hs
  rw [stretchSpace_mk g t x ha' h0 (by rw [hx]; linarith)]
  refine (g.pieceHeight_eq S ⟨t, _⟩ ha (?_ : (1 : ℝ) / 2 ≤ coneScale a s x a)).trans ?_
  · linarith
  · change coneScale a s x a = _
    linarith

/-- **The cone at a vertex.**  The corners at a vertex, cut off by small triangles, form the cone
over the surface made of these triangles. -/
theorem isConeNeighborhood_vertex [Finite τ] (c : τ × Fin 4) :
    IsConeNeighborhood (g.vertex c.1 c.2) {z | 2 / 3 ≤ g.rootHeight {g.cornerClass c} z}
      {z | g.rootHeight {g.cornerClass c} z = 2 / 3} := by
  classical
  have := g.t2Space_space
  have := g.compactSpace_space
  set S : Set g.EndPair := {g.cornerClass c} with hS
  set L : Set g.space := {z | g.rootHeight S z = 2 / 3} with hL
  set N : Set g.space := {z | 2 / 3 ≤ g.rootHeight S z} with hN
  have : CompactSpace L := isCompact_iff_compactSpace.1
    (isClosed_eq (g.continuous_rootHeight S) continuous_const).isCompact
  have hrep : ∀ z : L, ∃ (t : τ) (a : Fin 4) (x : stdSimplex ℝ (Fin 4)),
      g.AtRoot S t a ∧ x a = 2 / 3 ∧ Quot.mk _ ⟨t, x⟩ = z.1 := by
    rintro ⟨z, hz⟩
    obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
    change g.pieceHeight _ ⟨t, x⟩ = 2 / 3 at hz
    obtain ⟨a, ha, hx⟩ := exists_coord_eq_pieceHeight g _ (p := ⟨t, x⟩) (by rw [hz]; norm_num)
    exact ⟨t, a, x, ha, hx.trans hz, rfl⟩
  have hgt : ∀ {x : stdSimplex ℝ (Fin 4)} {a : Fin 4}, x a = 2 / 3 → 1 / 2 < x a := fun h => by
    rw [h]
    norm_num
  -- the segments from the vertex
  let F : L × unitInterval → g.space := fun a => stretchSpace g a.2 a.1
  have hF : Continuous F := by
    let X := Σ d : {d : τ × Fin 4 // g.AtRoot S d.1 d.2},
      {x : stdSimplex ℝ (Fin 4) // x d.1.2 = 2 / 3} × unitInterval
    have hX (a : Fin 4) : CompactSpace {x : stdSimplex ℝ (Fin 4) // x a = 2 / 3} :=
      isCompact_iff_compactSpace.1 (isClosed_eq ((continuous_apply a).comp continuous_subtype_val)
        continuous_const).isCompact
    let π : X → L × unitInterval := fun p => (⟨Quot.mk _ ⟨p.1.1.1, p.2.1.1⟩,
      (cutTriangle_subset_iff g S _ _).2 p.1.2 ⟨p.2.1.1, p.2.1.2, rfl⟩⟩, p.2.2)
    have hπ : Continuous π := continuous_sigma fun d => Continuous.prodMk
      (Continuous.subtype_mk ((continuous_mk g d.1.1).comp
        (continuous_subtype_val.comp continuous_fst)) _) continuous_snd
    have hsurj : Function.Surjective π := by
      rintro ⟨z, s⟩
      obtain ⟨t, a, x, ha, hx, h⟩ := hrep z
      exact ⟨⟨⟨(t, a), ha⟩, ⟨x, hx⟩, s⟩, Prod.ext (Subtype.ext h) rfl⟩
    refine (IsQuotientMap.of_surjective_continuous hsurj hπ).continuous_iff.2
      (continuous_sigma fun d => ?_)
    have hm : ∀ y : {x : stdSimplex ℝ (Fin 4) // x d.1.2 = 2 / 3} × unitInterval,
        (y.2 : ℝ) * (1 - y.1.1 d.1.2) ≤ 1 := fun y => by
      rw [y.1.2]
      linarith [y.2.2.2]
    have he : (F ∘ π) ∘ Sigma.mk d = (fun x => Quot.mk g.Glued ⟨d.1.1, x⟩) ∘ fun y =>
        ⟨coneScale d.1.2 y.2 y.1.1, coneScale_mem y.1.1.2 y.2.2.1 (hm y)⟩ :=
      funext fun y => stretchSpace_mk g d.1.1 y.1.1 (hgt y.1.2) y.2.2.1 (hm y)
    change Continuous ((F ∘ π) ∘ Sigma.mk d)
    rw [he]
    refine (continuous_mk g d.1.1).comp (Continuous.subtype_mk ?_ _)
    unfold coneScale
    fun_prop
  have hheight : ∀ a : L × unitInterval, g.rootHeight S (F a) = 1 - (a.2 : ℝ) / 3 := by
    rintro ⟨z, s⟩
    obtain ⟨t, a, x, ha, hx, h⟩ := hrep z
    change g.rootHeight S (stretchSpace g s z.1) = _
    rw [← h]
    exact rootHeight_stretchSpace g S ha hx s.2.1 s.2.2
  have hzero : ∀ z : L, F (z, 0) = g.vertex c.1 c.2 := by
    intro z
    obtain ⟨t, a, x, ha, hx, h⟩ := hrep z
    change stretchSpace g (0 : ℝ) z.1 = _
    rw [← h, stretchSpace_mk g t x (hgt hx) le_rfl (by norm_num)]
    refine Eq.trans ?_ ((g.vertex_eq_vertex_iff (t, a) c).2 ha)
    refine congrArg (fun y => Quot.mk _ (Sigma.mk t y)) (Subtype.ext ?_)
    funext e
    change coneScale a 0 x e = (Pi.single a 1 : Fin 4 → ℝ) e
    rw [coneScale_apply]
    ring
  have hback : ∀ a : L × unitInterval, (a.2 : ℝ) ≠ 0 → stretchSpace g (1 / a.2) (F a) = a.1 := by
    rintro ⟨z, s⟩ (hs : (s : ℝ) ≠ 0)
    obtain ⟨t, a, x, ha, hx, h⟩ := hrep z
    have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 hs.symm
    change stretchSpace g (1 / s) (stretchSpace g s z.1) = z.1
    have h1 := one_sub_coneScale a s x
    rw [show (x : Fin 4 → ℝ) a = 2 / 3 from hx] at h1
    have h2 : 1 / (s : ℝ) * (1 - coneScale a s x a) = 1 / 3 := by
      rw [h1]
      field_simp
      norm_num
    rw [← h, stretchSpace_mk g t x (hgt hx) s.2.1 (by rw [hx]; linarith [s.2.2]),
      stretchSpace_mk g t ⟨coneScale a s x, _⟩ (a := a)
        (show 1 / 2 < coneScale a s x a by linarith [s.2.2]) (by positivity)
        (h2.le.trans (by norm_num))]
    refine congrArg (fun y => Quot.mk _ (Sigma.mk t y)) (Subtype.ext ?_)
    change coneScale a (1 / s) (coneScale a s x) = x
    rw [coneScale_coneScale, one_div_mul_cancel hs, coneScale_one]
  -- the cone
  let G : ClosedCone L → N := Quot.lift (fun a => ⟨F a, by
    change 2 / 3 ≤ g.rootHeight S (F a)
    rw [hheight]
    linarith [a.2.2.2]⟩) fun a b h => Subtype.ext (by
      obtain ⟨z, s⟩ := a
      obtain ⟨w, r⟩ := b
      obtain ⟨rfl, rfl⟩ : s = 0 ∧ r = 0 := h
      exact (hzero z).trans (hzero w).symm)
  have hG : Continuous G := continuous_quot_lift _ (hF.subtype_mk _)
  have hinj : Function.Injective G := by
    refine Quot.ind fun a => Quot.ind fun b h => ?_
    have h' : F a = F b := congrArg Subtype.val h
    have hs : (a.2 : ℝ) = b.2 := by
      have := hheight a
      rw [h', hheight b] at this
      linarith
    by_cases h0 : (a.2 : ℝ) = 0
    · exact Quot.sound ⟨Subtype.ext h0, Subtype.ext (hs.symm.trans h0)⟩
    · refine congrArg _ (Prod.ext (Subtype.ext ?_) (Subtype.ext hs))
      rw [← hback a h0, ← hback b (hs ▸ h0), h', hs]
  have hsurj : Function.Surjective G := by
    rintro ⟨z, hz⟩
    obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep z
    change 2 / 3 ≤ g.pieceHeight S ⟨t, y⟩ at hz
    obtain ⟨a, ha, hy⟩ := exists_coord_eq_pieceHeight g S (p := ⟨t, y⟩) (by linarith)
    rw [← hy] at hz
    change 2 / 3 ≤ y a at hz
    have hy1 := stdSimplex.le_one y a
    rcases hy1.eq_or_lt with h1 | h1
    · obtain ⟨w, hw⟩ := (isConnected_rootHeight g c).nonempty
      refine ⟨Quot.mk _ (⟨w, hw⟩, 0), Subtype.ext ((hzero _).trans ?_)⟩
      refine ((g.vertex_eq_vertex_iff (t, a) c).2 ha).symm.trans ?_
      exact congrArg (fun x => Quot.mk _ (Sigma.mk t x))
        (Subtype.ext (eq_single_of_apply_eq_one h1).symm)
    · have hs0 : 0 < 3 * (1 - y a) := by linarith
      have hq : 1 / (3 * (1 - y a)) * (1 - y a) = 1 / 3 := by
        have : 1 - y a ≠ 0 := by linarith
        field_simp
      let x : stdSimplex ℝ (Fin 4) := ⟨coneScale a (1 / (3 * (1 - y a))) y,
        coneScale_mem y.2 (by positivity) (hq.le.trans (by norm_num))⟩
      have hx : x a = 2 / 3 := by
        have := one_sub_coneScale a (1 / (3 * (1 - y a))) y
        rw [show (1 : ℝ) / (3 * (1 - y a)) * (1 - (y : Fin 4 → ℝ) a) = 1 / 3 from hq] at this
        change coneScale a _ y a = _
        linarith
      let s : unitInterval := ⟨3 * (1 - y a), hs0.le, by linarith⟩
      refine ⟨Quot.mk _ (⟨Quot.mk _ ⟨t, x⟩, (cutTriangle_subset_iff g S _ _).2 ha ⟨x, hx, rfl⟩⟩, s),
        Subtype.ext ?_⟩
      refine (stretchSpace_mk g t x (hgt hx) s.2.1 (by rw [hx]; linarith [s.2.2])).trans ?_
      refine congrArg (fun x => Quot.mk _ (Sigma.mk t x)) (Subtype.ext ?_)
      change coneScale a (3 * (1 - y a)) (coneScale a (1 / (3 * (1 - y a))) y) = y
      rw [coneScale_coneScale, mul_one_div_cancel hs0.ne', coneScale_one]
  obtain ⟨w, hw⟩ := (isConnected_rootHeight g c).nonempty
  refine IsConeNeighborhood.of_homeomorph ?_
    (hG.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hinj, hsurj⟩)) ⟨w, hw⟩ (hzero _)
  refine Filter.mem_of_superset ((isOpen_lt continuous_const (g.continuous_rootHeight S)).mem_nhds
    (show (2 : ℝ) / 3 < g.rootHeight S (g.vertex c.1 c.2) from ?_))
    fun z (hz : 2 / 3 < g.rootHeight S z) => hz.le
  rw [g.rootHeight_vertex S c, if_pos (mem_singleton _)]
  norm_num

/-- **A triangulated space is a pseudo 3-manifold.**  Away from the vertices it is a 3-manifold,
because its singular points are vertices, and a vertex has a cone over a closed surface as a
neighbourhood. -/
theorem isPseudoThreeManifold_of_singularTriangulation {M : Type*} [TopologicalSpace M]
    (T : SingularTriangulation M) : IsPseudoThreeManifold M := by
  intro p
  by_cases hp : IsConeSingularPoint p
  · obtain ⟨t, a, rfl⟩ := T.isVertex_of_singular p hp
    have hL := TetrahedralGluing.Checks.isClosedManifold_of_isNormalSurface
      (isNormalSurface_rootHeight T.gluing {T.gluing.cornerClass (t, a)})
    exact ⟨_, inferInstance, hL.chartedSpace, hL.compactSpace, hL.t2Space,
      isConnected_iff_connectedSpace.1 (isConnected_rootHeight T.gluing (t, a)), _,
      (isConeNeighborhood_vertex T.gluing (t, a)).image T.homeo.isOpenEmbedding⟩
  · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    exact ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, inferInstance, inferInstance,
      inferInstance, inferInstance, connectedSpace_sphere_three, not_not.1 hp⟩

end FurtherNotions.VertexCone
