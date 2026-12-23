import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Double covers of finite polyhedra

A mod 2 cocycle `c` on the edges of a finite simplicial complex `K` in a vector space `E` gives a
complex in `E × (V × ZMod 2 → ℝ)`, `V` a finite set holding the vertices: a face is a face of `K`
with a sheet at each vertex, the sheets at the ends of an edge differing by `c`. The first
projection is a double covering, piecewise linearly invertible near each point, and the linear
involution that exchanges the sheets is its deck transformation.
-/

open Set Topology Geometry
open scoped Classical

noncomputable section

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A chart is carried back along a piecewise-affine homeomorphism between relatively open parts of
two sets. -/
theorem IsPLChartOn.transfer {n : ℕ} [NeZero n] {X W : Set E} {X' W' U' : Set F} {g : E → F}
    {h : F → E} {f : F → Fin n → ℝ} (hW : IsOpen W) (hW' : IsOpen W')
    (hg : IsPiecewiseAffineOn g (X ∩ W)) (hh : ContinuousOn h (X' ∩ W'))
    (hgm : MapsTo g (X ∩ W) (X' ∩ W')) (hhm : MapsTo h (X' ∩ W') (X ∩ W))
    (hhg : LeftInvOn h g (X ∩ W)) (hgh : LeftInvOn g h (X' ∩ W')) (hf : IsPLChartOn n X' U' f) :
    ∃ U, IsPLChartOn n X U (f ∘ g) ∧ X ∩ U = X ∩ W ∩ g ⁻¹' U' := by
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hg.1 U' hf.isOpen
  have hU : X ∩ (W ∩ O) = X ∩ W ∩ g ⁻¹' U' := by
    rw [inter_comm (X ∩ W), hOeq, inter_comm O, inter_assoc]
  refine ⟨W ∩ O, ?_, hU⟩
  have hmaps : MapsTo g (X ∩ (W ∩ O)) (X' ∩ U') := fun x hx ↦ by
    rw [hU] at hx
    exact ⟨(hgm hx.1).1, hx.2⟩
  have himage : g '' (X ∩ (W ∩ O)) = X' ∩ U' ∩ W' := by
    rw [hU]
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨(hgm hx.1).1, hx.2⟩, (hgm hx.1).2⟩
    · refine ⟨h y, ⟨hhm ⟨hy.1.1, hy.2⟩, ?_⟩, hgh ⟨hy.1.1, hy.2⟩⟩
      show g (h y) ∈ U'
      rw [hgh ⟨hy.1.1, hy.2⟩]
      exact hy.1.2
  refine ⟨hW.inter hO, hf.isPiecewiseAffineOn.comp (hg.mono fun x hx ↦ ⟨hx.1, hx.2.1⟩) hmaps,
    ?_, ?_⟩
  · have hsub : X' ∩ (U' ∩ W') ⊆ X' ∩ U' := fun y hy ↦ ⟨hy.1, hy.2.1⟩
    let G : ↥(X ∩ (W ∩ O)) → ↥(X' ∩ (U' ∩ W')) := fun x ↦ ⟨g x, by
      have := himage.subset ⟨x, x.2, rfl⟩
      exact ⟨this.1.1, this.1.2, this.2⟩⟩
    let H : ↥(X' ∩ (U' ∩ W')) → ↥(X ∩ (W ∩ O)) := fun y ↦ ⟨h y, by
      rw [hU]
      refine ⟨hhm ⟨y.2.1, y.2.2.2⟩, ?_⟩
      show g (h y) ∈ U'
      rw [hgh ⟨y.2.1, y.2.2.2⟩]
      exact y.2.2.1⟩
    have hG : IsEmbedding G :=
      Function.LeftInverse.isEmbedding (f := H) (fun x ↦ Subtype.ext (hhg ⟨x.2.1, x.2.2.1⟩))
        ((hh.mono fun y hy ↦ ⟨hy.1, hy.2.2⟩).domRestrict.subtype_mk _)
        (((hg.1).mono fun x hx ↦ ⟨hx.1, hx.2.1⟩).domRestrict.subtype_mk _)
    exact (hf.isEmbedding.comp (IsEmbedding.inclusion hsub)).comp hG
  · obtain ⟨W₀, hW₀, hW₀eq⟩ := hf.exists_isOpen
    obtain ⟨O₂, hO₂, hO₂eq⟩ :=
      hf.isEmbedding.isInducing.isOpen_iff.1 (hW'.preimage continuous_subtype_val)
    refine ⟨O₂ ∩ W₀, hO₂.inter hW₀, ?_⟩
    rw [image_comp, himage, inter_assoc O₂, ← hW₀eq]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : (⟨x, hx.1⟩ : ↥(X' ∩ U')) ∈ (X' ∩ U').domRestrict f ⁻¹' O₂ := by
        rw [hO₂eq]; exact hx.2
      exact ⟨this, x, hx.1, rfl⟩
    · rintro ⟨hy, x, hx, rfl⟩
      have : (⟨x, hx⟩ : ↥(X' ∩ U')) ∈ (X' ∩ U').domRestrict f ⁻¹' O₂ := hy
      rw [hO₂eq] at this
      exact ⟨x, ⟨hx, this⟩, rfl⟩

/-- A mod 2 cocycle on the edges of a complex: on every face the values on the sides of each
triangle add up to zero. -/
def IsEdgeCocycle (K : SimplicialComplex ℝ E) (c : E → E → ZMod 2) : Prop :=
  ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, c x y + c y z = c x z

namespace IsEdgeCocycle

variable {K : SimplicialComplex ℝ E} {c : E → E → ZMod 2} (hc : IsEdgeCocycle K c) {s : Finset E}
  (hs : s ∈ K.faces) {x y : E}

include hc hs

/-- A cocycle vanishes on a vertex paired with itself. -/
theorem self_eq_zero (hx : x ∈ s) : c x x = 0 := by
  simpa using hc s hs x hx x hx x hx

end IsEdgeCocycle

namespace DoubleCover

variable (V : Finset E)

/-- The vertex over `v` in the sheet `i`. -/
def liftVertex (v : E) (i : ZMod 2) : E × (V × ZMod 2 → ℝ) :=
  (v, fun q ↦ if (q.1 : E) = v ∧ q.2 = i then 1 else 0)

/-- The face over `s` whose vertex over `v` lies in the sheet `i`. -/
def liftFace (c : E → E → ZMod 2) (s : Finset E) (v : E) (i : ZMod 2) :
    Finset (E × (V × ZMod 2 → ℝ)) :=
  s.image fun u ↦ liftVertex V u (i + c v u)

/-- The linear involution that exchanges the sheets. -/
def deck : (E × (V × ZMod 2 → ℝ)) ≃L[ℝ] E × (V × ZMod 2 → ℝ) :=
  (ContinuousLinearEquiv.refl ℝ E).prodCongr
    (LinearEquiv.funCongrLeft ℝ ℝ
      ((Equiv.refl V).prodCongr (Equiv.addRight (1 : ZMod 2)))).toContinuousLinearEquiv

/-- The deck transformation keeps the point below. -/
@[simp]
theorem fst_deck (z : E × (V × ZMod 2 → ℝ)) : (deck V z).1 = z.1 := rfl

/-- The deck transformation permutes the weights by the sheet shift. -/
@[simp]
theorem snd_deck (z : E × (V × ZMod 2 → ℝ)) (q : V × ZMod 2) :
    (deck V z).2 q = z.2 (q.1, q.2 + 1) := rfl

/-- The deck transformation is an involution. -/
@[simp]
theorem deck_deck (z : E × (V × ZMod 2 → ℝ)) : deck V (deck V z) = z := by
  refine Prod.ext rfl (funext fun q ↦ ?_)
  simp [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl]

/-- The deck transformation changes the sheet of a vertex. -/
@[simp]
theorem deck_liftVertex (v : E) (i : ZMod 2) :
    deck V (liftVertex V v i) = liftVertex V v (i + 1) := by
  refine Prod.ext rfl (funext fun q ↦ ?_)
  have : q.2 + 1 = i ↔ q.2 = i + 1 := by
    generalize q.2 = j
    revert i j; decide
  simp [liftVertex, this]

variable {V}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The lifted vertices over `V` are told apart by their second components. -/
theorem liftVertex_inj {u v : E} (hu : u ∈ V) {i j : ZMod 2}
    (h : liftVertex V u i = liftVertex V v j) : u = v ∧ i = j := by
  simpa [liftVertex] using congrArg (fun z ↦ z.2 (⟨u, hu⟩, i)) h

/-- A combination of lifted vertices lies over that of the vertices below. -/
theorem fst_sum (s : Finset E) (w : E → ℝ) (φ : E → ZMod 2) :
    (∑ u ∈ s, w u • liftVertex V u (φ u)).1 = ∑ u ∈ s, w u • u := by
  simp [Prod.fst_sum, liftVertex]

/-- The second component of a combination of lifted vertices holds the weights, in the sheets. -/
theorem snd_sum (s : Finset E) (w : E → ℝ) (φ : E → ZMod 2) (q : V × ZMod 2) :
    (∑ u ∈ s, w u • liftVertex V u (φ u)).2 q =
      if (q.1 : E) ∈ s ∧ φ q.1 = q.2 then w q.1 else 0 := by
  simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftVertex]
  by_cases hq : (q.1 : E) ∈ s
  · rw [Finset.sum_eq_single_of_mem (q.1 : E) hq fun b _ hb ↦ by simp [hb.symm]]
    simp [hq, eq_comm]
  · rw [if_neg fun h ↦ hq h.1]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have : (q.1 : E) ≠ b := fun h ↦ hq (h ▸ hb)
    simp [this]

/-- The first coordinate of a point in the hull of lifted vertices is the same combination of the
vertices below; the second one holds the weights. -/
theorem mem_convexHull_liftFace {s : Finset E} (hsV : s ⊆ V) {c : E → E → ZMod 2} {v : E}
    {i : ZMod 2} {z : E × (V × ZMod 2 → ℝ)} :
    z ∈ convexHull ℝ (liftFace V c s v i : Set (E × (V × ZMod 2 → ℝ))) ↔
      ∃ w : E → ℝ, (∀ u ∈ s, 0 ≤ w u) ∧ ∑ u ∈ s, w u = 1 ∧
        ∑ u ∈ s, w u • liftVertex V u (i + c v u) = z := by
  constructor
  · rw [Finset.mem_convexHull']
    rintro ⟨w, h0, h1, hz⟩
    have hinj : InjOn (fun u ↦ liftVertex V u (i + c v u)) s := fun a ha b _ h ↦
      (liftVertex_inj (hsV ha) h).1
    rw [liftFace, Finset.sum_image hinj] at h1 hz
    exact ⟨fun u ↦ w (liftVertex V u (i + c v u)),
      fun u hu ↦ h0 _ (Finset.mem_image_of_mem _ hu), h1, hz⟩
  · rintro ⟨w, h0, h1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem h0 h1 fun u hu ↦
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hu))

/-- Lifted vertices over `V` are affinely independent, all together. -/
theorem affineIndependent_liftVertex {W : Finset (E × (V × ZMod 2 → ℝ))}
    (hW : ∀ e ∈ W, ∃ v ∈ V, ∃ i, e = liftVertex V v i) :
    AffineIndependent ℝ ((↑) : W → E × (V × ZMod 2 → ℝ)) := by
  refine affineIndependent_iff.2 fun t w _ h e he ↦ ?_
  obtain ⟨v, hv, i, hvi⟩ := hW e e.2
  have h2 := congrArg (fun z ↦ z.2 (⟨v, hv⟩, i)) h
  simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Prod.snd_zero, Pi.zero_apply] at h2
  rw [Finset.sum_eq_single e] at h2
  · simpa [hvi, liftVertex] using h2
  · intro b _ hb
    obtain ⟨u, hu, j, huj⟩ := hW b b.2
    have : ¬(v = u ∧ i = j) := fun ⟨h₁, h₂⟩ ↦ hb (Subtype.ext (by rw [hvi, huj, h₁, h₂]))
    simp [huj, liftVertex, this]
  · exact fun h' ↦ absurd he h'

section Cocycle

variable {K : SimplicialComplex ℝ E} {c : E → E → ZMod 2} (hc : IsEdgeCocycle K c)

include hc in
/-- A part of a lifted face is a lifted face. -/
theorem exists_liftFace_of_subset {s : Finset E} (hs : s ∈ K.faces) {v : E} (hv : v ∈ s)
    (i : ZMod 2) {t : Finset (E × (V × ZMod 2 → ℝ))} (ht : t ⊆ liftFace V c s v i)
    (hne : t.Nonempty) :
    ∃ s' ∈ K.faces, ∃ u ∈ s', ∃ j, t = liftFace V c s' u j := by
  let s' := s.filter fun u ↦ liftVertex V u (i + c v u) ∈ t
  have hts : t = s'.image fun u ↦ liftVertex V u (i + c v u) := by
    ext e
    simp only [s', Finset.mem_image, Finset.mem_filter]
    refine ⟨fun he ↦ ?_, fun ⟨u, ⟨_, hu⟩, he⟩ ↦ he ▸ hu⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (ht he)
    exact ⟨u, ⟨hu, he⟩, rfl⟩
  have hs' : s'.Nonempty := (hts ▸ hne).of_image
  obtain ⟨u, hu⟩ := hs'
  have hus : u ∈ s := (Finset.mem_filter.1 hu).1
  refine ⟨s', K.down_closed hs (Finset.filter_subset _ _) ⟨u, hu⟩, u, hu, i + c v u,
    hts.trans (Finset.image_congr fun x hx ↦ ?_)⟩
  rw [add_assoc, hc s hs v hv u hus x (Finset.mem_filter.1 hx).1]

variable (V) in
/-- The double cover of a complex that a cocycle on its edges defines. -/
def complex (hV : ∀ s ∈ K.faces, s ⊆ V) :
    SimplicialComplex ℝ (E × (V × ZMod 2 → ℝ)) where
  faces := {t | ∃ s ∈ K.faces, ∃ v ∈ s, ∃ i, t = liftFace V c s v i}
  isRelLowerSet_faces := by
    rintro t ⟨s, hs, v, hv, i, rfl⟩
    exact ⟨⟨_, Finset.mem_image_of_mem _ hv⟩,
      fun t ht hne ↦ exists_liftFace_of_subset hc hs hv i ht hne⟩
  indep := by
    rintro t ⟨s, hs, v, hv, i, rfl⟩
    exact affineIndependent_liftVertex fun e he ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
      exact ⟨u, hV s hs hu, _, rfl⟩
  inter_subset_convexHull := by
    rintro _ _ ⟨s, hs, v, hv, i, rfl⟩ ⟨s', hs', v', hv', i', rfl⟩
    refine (AffineIndependent.convexHull_inter' (affineIndependent_liftVertex fun e he ↦ ?_)).ge
    rcases Finset.mem_union.1 he with he | he <;> obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
    exacts [⟨u, hV s hs hu, _, rfl⟩, ⟨u, hV s' hs' hu, _, rfl⟩]

variable (hV : ∀ s ∈ K.faces, s ⊆ V)

/-- A double cover of a finite complex is finite. -/
theorem finite_faces (hK : K.faces.Finite) : (complex V hc hV).faces.Finite := by
  refine (hK.biUnion fun s _ ↦ (s ×ˢ (Finset.univ : Finset (ZMod 2))).finite_toSet.image
    fun p ↦ liftFace V c s p.1 p.2).subset ?_
  rintro t ⟨s, hs, v, hv, i, rfl⟩
  exact mem_iUnion₂.2 ⟨s, hs, (v, i), by simp [hv], rfl⟩

/-- A point of the cover is a combination of lifted vertices; one of positive weight may fix the
sheets. -/
theorem exists_repr {z : E × (V × ZMod 2 → ℝ)} (hz : z ∈ (complex V hc hV).space) :
    ∃ s ∈ K.faces, ∃ v ∈ s, ∃ i, ∃ w : E → ℝ, (∀ u ∈ s, 0 ≤ w u) ∧ ∑ u ∈ s, w u = 1 ∧
      0 < w v ∧ ∑ u ∈ s, w u • liftVertex V u (i + c v u) = z := by
  obtain ⟨t, ⟨s, hs, v, hv, i, rfl⟩, hzt⟩ := SimplicialComplex.mem_space_iff.1 hz
  obtain ⟨w, h0, h1, rfl⟩ := (mem_convexHull_liftFace (hV s hs)).1 hzt
  obtain ⟨u, hu, hwu⟩ : ∃ u ∈ s, 0 < w u := by
    by_contra! h
    linarith [Finset.sum_nonpos h]
  refine ⟨s, hs, u, hu, i + c v u, w, h0, h1, hwu, Finset.sum_congr rfl fun x hx ↦ ?_⟩
  rw [add_assoc, hc s hs v hv u hu x hx]

omit hV in
/-- A combination of lifted vertices is recovered from the point below it by the map with those
values at the vertices. -/
theorem vertexMap_eq {s : Finset E} (hs : s ∈ K.faces) {w : E → ℝ} (h0 : ∀ u ∈ s, 0 ≤ w u)
    (h1 : ∑ u ∈ s, w u = 1) (v : E) (i : ZMod 2) :
    vertexMap K (fun u ↦ liftVertex V u (i + c v u)) (∑ u ∈ s, w u • u) =
      ∑ u ∈ s, w u • liftVertex V u (i + c v u) := by
  rw [vertexMap_eq_sum hs (Finset.mem_convexHull'.2 ⟨w, h0, h1, rfl⟩)]
  exact Finset.sum_congr rfl fun u hu ↦ by rw [bary_eq hs h0 h1, if_pos hu]

/-- The projection takes the cover into the complex. -/
theorem mapsTo_fst : MapsTo Prod.fst (complex V hc hV).space K.space := by
  intro z hz
  obtain ⟨s, hs, v, hv, i, w, h0, h1, -, rfl⟩ := exists_repr hc hV hz
  rw [fst_sum]
  exact SimplicialComplex.mem_space_iff.2 ⟨s, hs, Finset.mem_convexHull'.2 ⟨w, h0, h1, rfl⟩⟩

/-- A combination of lifted vertices of one face lies in the cover. -/
theorem sum_mem_space {s : Finset E} (hs : s ∈ K.faces) {v : E} (hv : v ∈ s) (i : ZMod 2)
    {w : E → ℝ} (h0 : ∀ u ∈ s, 0 ≤ w u) (h1 : ∑ u ∈ s, w u = 1) :
    ∑ u ∈ s, w u • liftVertex V u (i + c v u) ∈ (complex V hc hV).space :=
  SimplicialComplex.mem_space_iff.2 ⟨liftFace V c s v i, ⟨s, hs, v, hv, i, rfl⟩,
    (mem_convexHull_liftFace (hV s hs)).2 ⟨w, h0, h1, rfl⟩⟩

/-- The projection is onto. -/
theorem image_fst : Prod.fst '' (complex V hc hV).space = K.space := by
  refine (mapsTo_fst hc hV).image_subset.antisymm fun x hx ↦ ?_
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨w, h0, h1, rfl⟩ := Finset.mem_convexHull'.1 hxs
  obtain ⟨v, hv⟩ := SimplicialComplex.nonempty_of_mem_faces hs
  exact ⟨_, sum_mem_space hc hV hs hv 0 h0 h1, fst_sum ..⟩

/-- The deck transformation takes faces to faces. -/
theorem image_deck_mem_faces {t : Finset (E × (V × ZMod 2 → ℝ))}
    (ht : t ∈ (complex V hc hV).faces) : t.image (deck V) ∈ (complex V hc hV).faces := by
  obtain ⟨s, hs, v, hv, i, rfl⟩ := ht
  refine ⟨s, hs, v, hv, i + 1, ?_⟩
  rw [liftFace, Finset.image_image]
  exact Finset.image_congr fun u _ ↦ by simp [add_right_comm]

/-- The deck transformation moves every point of the cover. -/
theorem deck_ne {z : E × (V × ZMod 2 → ℝ)} (hz : z ∈ (complex V hc hV).space) :
    deck V z ≠ z := by
  obtain ⟨s, hs, v, hv, i, w, h0, h1, hwv, rfl⟩ := exists_repr hc hV hz
  intro h
  have h2 := congrArg (fun e ↦ e.2 (⟨v, hV s hs hv⟩, i)) h
  simp only [snd_deck, snd_sum, hc.self_eq_zero hs hv, add_zero, hv, true_and] at h2
  simp at h2
  linarith

/-- Two points of the cover over one point are equal or exchanged by the deck transformation. -/
theorem eq_or_eq_deck {z z' : E × (V × ZMod 2 → ℝ)} (hz : z ∈ (complex V hc hV).space)
    (hz' : z' ∈ (complex V hc hV).space) (h : z.1 = z'.1) : z' = z ∨ z' = deck V z := by
  obtain ⟨s, hs, v, hv, i, w, h0, h1, hwv, rfl⟩ := exists_repr hc hV hz
  obtain ⟨t, ht, v', hv', j, w', h0', h1', -, rfl⟩ := exists_repr hc hV hz'
  rw [fst_sum, fst_sum] at h
  have hvt : v ∈ t := by
    by_contra hvt
    have hb := bary_eq ht h0' h1' v
    rw [← h, bary_eq hs h0 h1, if_pos hv, if_neg hvt] at hb
    exact hwv.ne' hb
  have hre : ∑ u ∈ t, w' u • liftVertex V u (j + c v' u) =
      ∑ u ∈ t, w' u • liftVertex V u (j + c v' v + c v u) :=
    Finset.sum_congr rfl fun u hu ↦ by rw [add_assoc, hc t ht v' hv' v hvt u hu]
  have key : ∀ a b : ZMod 2, a = b ∨ a = b + 1 := by decide
  rw [hre]
  rcases key (j + c v' v) i with e | e <;> rw [e]
  · left
    rw [← vertexMap_eq ht h0' h1' v i, ← h, vertexMap_eq hs h0 h1 v i]
  · right
    rw [map_sum, ← vertexMap_eq ht h0' h1' v (i + 1), ← h, vertexMap_eq hs h0 h1 v (i + 1)]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, deck_liftVertex, add_right_comm]

variable [FiniteDimensional ℝ E] (hK : K.faces.Finite)

include hK in
/-- Near each of its points the cover projects piecewise linearly isomorphically onto a relatively
open part of the complex. -/
theorem exists_localInverse {y : E × (V × ZMod 2 → ℝ)} (hy : y ∈ (complex V hc hV).space) :
    ∃ (W' : Set (E × (V × ZMod 2 → ℝ))) (W : Set E) (h : E → E × (V × ZMod 2 → ℝ)),
      IsOpen W' ∧ IsOpen W ∧ y ∈ W' ∧
      MapsTo Prod.fst ((complex V hc hV).space ∩ W') (K.space ∩ W) ∧
      MapsTo h (K.space ∩ W) ((complex V hc hV).space ∩ W') ∧
      (∀ z ∈ (complex V hc hV).space ∩ W', h z.1 = z) ∧ (∀ x ∈ K.space ∩ W, (h x).1 = x) ∧
      IsPiecewiseAffineOn h (K.space ∩ W) := by
  obtain ⟨s₀, hs₀, v, hv, i, w₀, -, -, hw₀, rfl⟩ := exists_repr hc hV hy
  have hvV : v ∈ V := hV s₀ hs₀ hv
  have hbary : IsPiecewiseAffineOn (fun x ↦ bary K v x) K.space :=
    (isPiecewiseAffineOn_vertexMap hK _).congr fun x hx ↦ bary_eq_vertexMap v hx
  obtain ⟨W, hW, hWeq⟩ := continuousOn_iff'.1 hbary.1 (Ioi 0) isOpen_Ioi
  have hq : ∀ x ∈ K.space, x ∈ W ↔ 0 < bary K v x := fun x hx ↦
    ⟨fun h ↦ (hWeq.symm.subset ⟨h, hx⟩).1, fun h ↦ (hWeq.subset ⟨h, hx⟩).1⟩
  refine ⟨{z | 0 < z.2 (⟨v, hvV⟩, i)}, W, vertexMap K fun u ↦ liftVertex V u (i + c v u),
    isOpen_lt continuous_const ((continuous_apply _).comp continuous_snd), hW, ?_, ?_, ?_, ?_, ?_,
    (isPiecewiseAffineOn_vertexMap hK _).mono inter_subset_left⟩
  · simp only [mem_ofPred_eq, snd_sum, hc.self_eq_zero hs₀ hv, add_zero, hv, true_and, if_true]
    exact hw₀
  · rintro z ⟨hz, hzW⟩
    refine ⟨mapsTo_fst hc hV hz, (hq _ (mapsTo_fst hc hV hz)).2 ?_⟩
    obtain ⟨s, hs, u₀, hu₀, j, w, h0, h1, -, rfl⟩ := exists_repr hc hV hz
    simp only [mem_ofPred_eq, snd_sum] at hzW
    rw [fst_sum, bary_eq hs h0 h1]
    split_ifs at hzW with hp
    · rwa [if_pos hp.1]
    · exact absurd hzW (lt_irrefl 0)
  · rintro x ⟨hx, hxW⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨w, h0, h1, rfl⟩ := Finset.mem_convexHull'.1 hxs
    have hwv := (hq _ hx).1 hxW
    rw [bary_eq hs h0 h1] at hwv
    split_ifs at hwv with hvs
    · rw [vertexMap_eq hs h0 h1]
      refine ⟨sum_mem_space hc hV hs hvs i h0 h1, ?_⟩
      simp only [mem_ofPred_eq, snd_sum, hc.self_eq_zero hs hvs, add_zero, hvs, true_and, if_true]
      exact hwv
    · exact absurd hwv (lt_irrefl 0)
  · rintro z ⟨hz, hzW⟩
    obtain ⟨s, hs, u₀, hu₀, j, w, h0, h1, -, rfl⟩ := exists_repr hc hV hz
    simp only [mem_ofPred_eq, snd_sum] at hzW
    split_ifs at hzW with hp
    · rw [fst_sum, vertexMap_eq hs h0 h1]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← hp.2, add_assoc, hc s hs u₀ hu₀ v hp.1 u hu]
    · exact absurd hzW (lt_irrefl 0)
  · rintro x ⟨hx, -⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨w, h0, h1, rfl⟩ := Finset.mem_convexHull'.1 hxs
    rw [vertexMap_eq hs h0 h1, fst_sum]

include hK in
/-- The cover of a piecewise-linear manifold is one, and its boundary lies over the boundary. -/
theorem isPLManifoldSet_and_plBoundary {n : ℕ} [NeZero n] (hX : IsPLManifoldSet n K.space) :
    IsPLManifoldSet n (complex V hc hV).space ∧
      plBoundary n (complex V hc hV).space =
        (complex V hc hV).space ∩ Prod.fst ⁻¹' plBoundary n K.space := by
  have hfst : ∀ s, IsPiecewiseAffineOn (Prod.fst : E × (V × ZMod 2 → ℝ) → E) s := fun s ↦
    isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E (V × ZMod 2 → ℝ)).toContinuousAffineMap s
  refine ⟨fun y hy ↦ ?_, Subset.antisymm ?_ ?_⟩
  · obtain ⟨W', W, h, hW', hW, hyW, hm, hm', hl, hr, hh⟩ := exists_localInverse hc hV hK hy
    obtain ⟨U, f, hf, hxU⟩ := hX y.1 (mapsTo_fst hc hV hy)
    obtain ⟨U', hU', hU'eq⟩ := hf.transfer hW' hW (hfst _) hh.1 hm hm' hl hr
    exact ⟨U', _, hU', (hU'eq.symm.subset ⟨⟨hy, hyW⟩, hxU⟩).2⟩
  · rintro y ⟨hy, U', f, hf, hyU, hy0⟩
    obtain ⟨W', W, h, hW', hW, hyW, hm, hm', hl, hr, hh⟩ := exists_localInverse hc hV hK hy
    obtain ⟨U, hU, hUeq⟩ := hf.transfer hW hW' hh continuous_fst.continuousOn hm' hm hr hl
    have hx := hm ⟨hy, hyW⟩
    refine ⟨hy, hx.1, U, _, hU, (hUeq.symm.subset ⟨hx, ?_⟩).2, ?_⟩
    · show h y.1 ∈ U'
      rwa [hl y ⟨hy, hyW⟩]
    · show f (h y.1) 0 = 0
      rwa [hl y ⟨hy, hyW⟩]
  · rintro y ⟨hy, hx, U, f, hf, hxU, hx0⟩
    obtain ⟨W', W, h, hW', hW, hyW, hm, hm', hl, hr, hh⟩ := exists_localInverse hc hV hK hy
    obtain ⟨U', hU', hU'eq⟩ := hf.transfer hW' hW (hfst _) hh.1 hm hm' hl hr
    exact ⟨hy, U', _, hU', (hU'eq.symm.subset ⟨⟨hy, hyW⟩, hxU⟩).2, hx0⟩

include hK in
/-- The projection of a double cover of a finite complex is a covering map. -/
theorem isCoveringMap_restrict :
    IsCoveringMap ((mapsTo_fst hc hV).restrict Prod.fst (complex V hc hV).space K.space) := by
  have : CompactSpace (complex V hc hV).space := isCompact_iff_compactSpace.1
    ((finite_faces hc hV hK).isCompact_biUnion fun t _ ↦
      t.finite_toSet.isCompact_convexHull ℝ)
  refine isLocalHomeomorph_iff_isCoveringMap.1
    (isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun y ↦ ?_)
  obtain ⟨W', W, h, hW', hW, hyW, hm, hm', hl, hr, hh⟩ := exists_localInverse hc hV hK y.2
  refine ⟨Subtype.val ⁻¹' W', (hW'.preimage continuous_subtype_val).mem_nhds hyW, ?_⟩
  let e : (Subtype.val ⁻¹' W' : Set (complex V hc hV).space) ≃ₜ
      (Subtype.val ⁻¹' W : Set K.space) :=
    { toFun z := ⟨⟨z.1.1.1, (hm ⟨z.1.2, z.2⟩).1⟩, (hm ⟨z.1.2, z.2⟩).2⟩
      invFun x := ⟨⟨h x.1.1, (hm' ⟨x.1.2, x.2⟩).1⟩, (hm' ⟨x.1.2, x.2⟩).2⟩
      left_inv z := Subtype.ext (Subtype.ext (hl _ ⟨z.1.2, z.2⟩))
      right_inv x := Subtype.ext (Subtype.ext (hr _ ⟨x.1.2, x.2⟩))
      continuous_toFun := by fun_prop
      continuous_invFun := ((hh.1.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun x ↦ ⟨x.1.2, x.2⟩).subtype_mk
          fun x ↦ (hm' ⟨x.1.2, x.2⟩).1).subtype_mk _ }
  exact (hW.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

include hK in
/-- Two continuous lifts on a preconnected set which agree at one point agree. -/
theorem eqOn_of_fst_eq {G : Type*} [TopologicalSpace G] {C : Set G} (hC : IsPreconnected C)
    {f g : G → E × (V × ZMod 2 → ℝ)} (hf : ContinuousOn f C) (hg : ContinuousOn g C)
    (hfm : MapsTo f C (complex V hc hV).space) (hgm : MapsTo g C (complex V hc hV).space)
    (h : ∀ x ∈ C, (f x).1 = (g x).1) {a : G} (ha : a ∈ C) (hfg : f a = g a) : EqOn f g C := by
  have := Subtype.preconnectedSpace hC
  have := (isCoveringMap_restrict hc hV hK).eq_of_comp_eq (g₁ := hfm.restrict f C _)
    (g₂ := hgm.restrict g C _) (hf.mapsToRestrict hfm) (hg.mapsToRestrict hgm)
    (funext fun x ↦ Subtype.ext (h x x.2)) ⟨a, ha⟩ (Subtype.ext hfg)
  exact fun x hx ↦ congrArg Subtype.val (congrFun this ⟨x, hx⟩)

include hK in
/-- A piecewise-affine map of a convex set lifts to the cover, from any lift of one point. -/
theorem exists_lift {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {C : Set G}
    (hC : Convex ℝ C) {f : G → E} (hf : IsPiecewiseAffineOn f C) (hfm : MapsTo f C K.space)
    {a : G} (ha : a ∈ C) {e : E × (V × ZMod 2 → ℝ)} (he : e ∈ (complex V hc hV).space)
    (hea : e.1 = f a) :
    ∃ g : G → E × (V × ZMod 2 → ℝ), IsPiecewiseAffineOn g C ∧
      MapsTo g C (complex V hc hV).space ∧ (∀ x ∈ C, (g x).1 = f x) ∧ g a = e := by
  have := hC.contractibleSpace ⟨a, ha⟩
  have := hC.locallyPathConnectedSpace
  obtain ⟨F, ⟨hFa, hF⟩, -⟩ := (isCoveringMap_restrict hc hV hK).existsUnique_continuousMap_lifts
    ⟨hfm.restrict f C K.space, hf.1.mapsToRestrict hfm⟩ ⟨a, ha⟩ ⟨e, he⟩ (Subtype.ext hea)
  let g : G → E × (V × ZMod 2 → ℝ) := fun x ↦ if hx : x ∈ C then (F ⟨x, hx⟩).1 else e
  have hgval : ∀ x : C, g x = (F x).1 := fun x ↦ by simp [g, x.2]
  have hgm : MapsTo g C (complex V hc hV).space := fun x hx ↦ by
    rw [hgval ⟨x, hx⟩]
    exact (F _).2
  have hgf : ∀ x ∈ C, (g x).1 = f x := fun x hx ↦ by
    rw [hgval ⟨x, hx⟩]
    exact congrArg Subtype.val (congrFun hF ⟨x, hx⟩)
  have hgc : ContinuousOn g C := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp F.continuous).congr fun x ↦ (hgval x).symm
  refine ⟨g, isPiecewiseAffineOn_of_locally fun x hx ↦ ?_, hgm, hgf, ?_⟩
  · obtain ⟨W', W, h, hW', -, hyW, hm, -, hl, -, hh⟩ := exists_localInverse hc hV hK (hgm hx)
    obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hgc W' hW'
    have hsub : C ∩ O ⊆ C ∩ g ⁻¹' W' := by
      rw [inter_comm C, inter_comm C, hOeq]
    refine ⟨O, hO, (hOeq.subset ⟨hyW, hx⟩).1,
      (hh.comp (hf.mono inter_subset_left) fun y hy ↦ ?_).congr fun y hy ↦ ?_⟩
    · rw [← hgf y hy.1]
      exact hm ⟨hgm hy.1, (hsub hy).2⟩
    · show g y = h (f y)
      rw [← hgf y hy.1, hl _ ⟨hgm hy.1, (hsub hy).2⟩]
  · rw [hgval ⟨a, ha⟩, hFa]

include hK in
/-- A continuous section over a set makes the cocycle a coboundary on the faces inside that set. -/
theorem exists_coboundary_of_section {S : Set E} {σ : E → E × (V × ZMod 2 → ℝ)}
    (hσ : ContinuousOn σ S) (hσm : MapsTo σ S (complex V hc hV).space)
    (hσs : ∀ x ∈ S, (σ x).1 = x) :
    ∃ φ : E → ZMod 2, ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ S →
      ∀ x ∈ s, ∀ y ∈ s, c x y = φ x + φ y := by
  refine ⟨fun v ↦ if σ v = liftVertex V v 0 then 0 else 1, fun s hs hsS x hx y hy ↦ ?_⟩
  have hxS : x ∈ S := hsS (subset_convexHull ℝ _ hx)
  have hyS : y ∈ S := hsS (subset_convexHull ℝ _ hy)
  have hsingle : ∀ u ∈ s, ∀ i, liftVertex V u i ∈ (complex V hc hV).space := fun u hu i ↦ by
    have := sum_mem_space hc hV (K.down_closed hs (Finset.singleton_subset_iff.2 hu)
      (Finset.singleton_nonempty u)) (Finset.mem_singleton_self u) i (w := fun _ ↦ 1)
      (by simp) (by simp)
    simpa [hc.self_eq_zero hs hu] using this
  have hval : ∀ u ∈ s, u ∈ S → ∀ i,
      σ u = liftVertex V u i → i = if σ u = liftVertex V u 0 then (0 : ZMod 2) else 1 := by
    intro u hu _ i hi
    split_ifs with h
    · exact (liftVertex_inj (hV s hs hu) (hi.symm.trans h)).2
    · fin_cases i
      · exact absurd hi h
      · rfl
  obtain ⟨i, hi⟩ : ∃ i, σ x = liftVertex V x i := by
    rcases eq_or_eq_deck hc hV (hsingle x hx 0) (hσm hxS) (hσs x hxS).symm with h | h
    · exact ⟨0, h⟩
    · exact ⟨_, h.trans (deck_liftVertex ..)⟩
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hs)
    fun u ↦ liftVertex V u (i + c x u)
  have hgw : ∀ z ∈ convexHull ℝ (s : Set E),
      g z ∈ (complex V hc hV).space ∧ (g z).1 = z := by
    intro z hz
    obtain ⟨w, h0, h1, rfl⟩ := Finset.mem_convexHull'.1 hz
    rw [affine_sum_smul g h1, Finset.sum_congr rfl fun u hu ↦ by rw [hg u hu]]
    exact ⟨sum_mem_space hc hV hs hx i h0 h1, fst_sum ..⟩
  have heq := eqOn_of_fst_eq hc hV hK (convex_convexHull ℝ (s : Set E)).isPreconnected
    (hσ.mono hsS) g.continuous.continuousOn (fun z hz ↦ hσm (hsS hz)) (fun z hz ↦ (hgw z hz).1)
    (fun z hz ↦ by rw [hσs z (hsS hz), (hgw z hz).2]) (subset_convexHull ℝ _ hx)
    (by rw [hg x hx, hc.self_eq_zero hs hx, add_zero, hi])
  have hy' : σ y = liftVertex V y (i + c x y) :=
    (heq (subset_convexHull ℝ _ hy)).trans (hg y hy)
  dsimp only
  rw [← hval x hx hxS i hi, ← hval y hy hyS _ hy', ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end Cocycle

end DoubleCover

end Canon
