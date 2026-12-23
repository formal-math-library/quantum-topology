/-
Cutting a cusped hyperbolic 3-manifold with a boundary plane along a horotorus.
-/
import Canon.Lemmas.Hyperbolic.HorotorusDisc
import Canon.Lemmas.Hyperbolic.PicardCuspBasis
import Canon.Lemmas.Manifold3.BoundaryPlaneManifold
import Canon.Lemmas.Manifold3.BoundaryPlaneRetraction
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.Topology.ClosedEnd

/-!
# A hyperbolic piece next to a cut torus

Let `X` be a complete hyperbolic 3-manifold with two disjoint cusps. A boundary plane is attached
to `X` inside the first cusp, as in `Manifold3.exists_boundary_plane`, and the resulting space `M`
is cut along the horotorus of height two of the second cusp. The horotorus is a two-sided
incompressible torus; one of the two pieces is the end of the second cusp, a product of a torus
and a line, which is Seifert fibred; the interior of the other piece is homeomorphic to `X`, and
this piece contains the boundary plane, so it has no Seifert fibration.

## Main statements

* `Manifold3.exists_pieces_horotorus`: the two pieces.
* `Manifold3.nonempty_homeomorph_horotorus`, `Manifold3.isTwoSided_horotorus`,
  `Manifold3.isIncompressible_horotorus`: the horotorus is a two-sided incompressible torus.
* `Manifold3.exists_continuous_range_subset_horotorus_glued`: a disc with boundary on the
  horotorus can be replaced by a disc in the horotorus.
* `Manifold3.nonempty_seifertFibration_or_exists_completeStructure_horotorus`: every piece is
  Seifert fibred or its interior carries a complete hyperbolic structure with the volume of `X`.
* `Manifold3.isEmpty_seifertFibration_connectedComponentIn_compl_horotorus`: the piece of a point
  of the boundary plane has no Seifert fibration;
  `Manifold3.horotorus_subset_closure_connectedComponentIn`: this piece is next to the horotorus.
* `Hyperbolic.Picard.exists_isClosedEmbedding_isCuspHoroball_disjoint`: the orbit space of the
  congruence subgroup of level `2 + i` of the Picard group has two disjoint cusps.
-/

open Set Topology Function Matrix

namespace Manifold3

universe u

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The product of a torus and a line admits a Seifert fibration: it is an open subset of the
3-torus that is a union of circles of the third factor. -/
theorem nonempty_seifertFibration_torus_prod_real :
    Nonempty (SeifertFibration ((Circle × Circle) × ℝ)) := by
  have hj := TorusSlice.isOpenEmbedding_circle_exp_arctan
  set k : (Circle × Circle) × ℝ → (Circle × Circle) × Circle :=
    fun p => ((p.1.1, Circle.exp (Real.arctan p.2)), p.1.2) with hk
  have hke : IsEmbedding k :=
    (((Homeomorph.prodAssoc Circle Circle Circle).symm.isEmbedding.comp
      ((Homeomorph.refl Circle).prodCongr (Homeomorph.prodComm Circle Circle)).isEmbedding).comp
      (IsEmbedding.id.prodMap (IsEmbedding.id.prodMap hj.isEmbedding))).comp
      (Homeomorph.prodAssoc Circle Circle ℝ).isEmbedding
  set U : Set (Circle × Circle) :=
    univ ×ˢ range fun t : ℝ => Circle.exp (Real.arctan t) with hU
  have hUo : IsOpen U := isOpen_univ.prod hj.isOpen_range
  have hr : range k = Prod.fst ⁻¹' U := by
    ext ⟨⟨u, w⟩, v⟩
    constructor
    · rintro ⟨⟨⟨u', v'⟩, t⟩, h⟩
      have h1 : Circle.exp (Real.arctan t) = w :=
        congrArg (fun p : (Circle × Circle) × Circle => p.1.2) h
      exact ⟨mem_univ _, t, h1⟩
    · rintro ⟨-, t, ht⟩
      have ht' : Circle.exp (Real.arctan t) = w := ht
      exact ⟨((u, v), t), by rw [hk]; simp only [ht']⟩
  obtain ⟨F⟩ := nonempty_seifertFibration_preimage_fst hasDiscNhds_circle_prod_circle
    isOrientableManifold_torus3 hUo
  exact ⟨F.map (hke.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

variable {X : Type u} [TopologicalSpace X]

/-- The horotori of height two of a rank two cusp: the image of the closed horoball with
coordinate `g` is a closed end `(S¹ × S¹) × [1, ∞)` of `X`, open off its first level, whose level
two, whose levels from two on and whose levels above two are the images of the sets of the points
of height two, at least two and more than two in the coordinate `g`. -/
theorem exists_isClosedEmbedding_horotorus [T2Space X] (S : CompleteStructure X)
    {g : SpecialLinearGroup (Fin 2) ℂ} (hg : S.IsCuspHoroball g) :
    ∃ E : (Circle × Circle) × Ici (1 : ℝ) → X, IsClosedEmbedding E ∧
      IsOpen (E '' {q | 1 < (q.2 : ℝ)}) ∧ range E = S.proj '' closedHoroball g ∧
      E '' {q | (q.2 : ℝ) = 2} =
        S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2}) ∧
      E '' {q | 2 ≤ (q.2 : ℝ)} =
        S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | 2 ≤ p.t}) ∧
      E '' {q | 2 < (q.2 : ℝ)} =
        S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | 2 < p.t}) := by
  obtain ⟨E, hE, hJ⟩ := S.exists_isClosedEmbedding_of_isCuspHoroball hg
  refine ⟨E, hE, ?_, ?_, ?_, ?_, ?_⟩
  · have h : E '' {q | 1 < (q.2 : ℝ)} = S.proj '' horoball g := by
      rw [show {q : (Circle × Circle) × Ici (1 : ℝ) | 1 < (q.2 : ℝ)} =
        {q | (q.2 : ℝ) ∈ Ioi (1 : ℝ)} from rfl, hJ]
      congr 2
      ext p
      exact ⟨fun h => h.2, fun h => ⟨le_of_lt (show 1 < p.t from h), h⟩⟩
    rw [h]
    exact S.proj_isOpenMap _ (isOpen_horoball g)
  · have h := hJ univ
    rw [show {q : (Circle × Circle) × Ici (1 : ℝ) | (q.2 : ℝ) ∈ (univ : Set ℝ)} = univ from
      eq_univ_of_forall fun q => mem_univ _, image_univ] at h
    rw [h]
    congr 2
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  · rw [show {q : (Circle × Circle) × Ici (1 : ℝ) | (q.2 : ℝ) = 2} =
      {q | (q.2 : ℝ) ∈ ({2} : Set ℝ)} from rfl, hJ]
    congr 2
    ext p
    constructor
    · exact fun h => h.2
    · intro h
      have h' : p.t = 2 := h
      exact ⟨by rw [h']; norm_num, h⟩
  · rw [show {q : (Circle × Circle) × Ici (1 : ℝ) | 2 ≤ (q.2 : ℝ)} =
      {q | (q.2 : ℝ) ∈ Ici (2 : ℝ)} from rfl, hJ]
    congr 2
    ext p
    constructor
    · exact fun h => h.2
    · intro h
      have h' : 2 ≤ p.t := h
      exact ⟨by linarith, h⟩
  · rw [show {q : (Circle × Circle) × Ici (1 : ℝ) | 2 < (q.2 : ℝ)} =
      {q | (q.2 : ℝ) ∈ Ioi (2 : ℝ)} from rfl, hJ]
    congr 2
    ext p
    constructor
    · exact fun h => h.2
    · intro h
      have h' : 2 < p.t := h
      exact ⟨by linarith, h⟩

section Glued

variable [T2Space X] (S : CompleteStructure X) {G : Circle × Circle × Ici (1 : ℝ) → X}
  {g : SpecialLinearGroup (Fin 2) ℂ}

/-- The two pieces of a cusped hyperbolic manifold with a boundary plane, cut along a horotorus of
another cusp: the complement of the horotorus is the union of two disjoint connected open sets;
the first contains the boundary plane, and off the boundary it is homeomorphic to the hyperbolic
manifold; the second is the product of a torus and a line; and the horotorus lies in the closure
of the first. -/
theorem exists_pieces_horotorus (hG : IsClosedEmbedding G) (hg : S.IsCuspHoroball g)
    (hdisj : Disjoint (range G) (S.proj '' closedHoroball g)) :
    ∃ Q₁ Q₂ : Set (GluedSpace (cuspChart G) toHalfSpace),
      IsOpen Q₁ ∧ IsOpen Q₂ ∧ Disjoint Q₁ Q₂ ∧ IsConnected Q₁ ∧ IsConnected Q₂ ∧
      (GluedSpace.inl (cuspChart G) toHalfSpace ''
        (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2})))ᶜ = Q₁ ∪ Q₂ ∧
      TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace) ⊆ Q₁ ∧
      Nonempty (X ≃ₜ ↥(Q₁ \ TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace))) ∧
      Nonempty ((Circle × Circle) × ℝ ≃ₜ ↥Q₂) ∧
      GluedSpace.inl (cuspChart G) toHalfSpace ''
        (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2})) ⊆ closure Q₁ := by
  have ha := isOpenEmbedding_cuspChart S hG
  have hb := isOpenEmbedding_toHalfSpace
  have hX := S.boundary_eq_empty
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha hb
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha hb
  have hcircle : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hXc : ConnectedSpace X := S.connectedSpace
  obtain ⟨E, hE, hopen, hrange, hT, hC, hP⟩ := exists_isClosedEmbedding_horotorus S hg
  rw [← hT]
  set ι := GluedSpace.inl (cuspChart G) toHalfSpace with hι
  have hsnd : Continuous fun q : (Circle × Circle) × Ici (1 : ℝ) => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hCc : IsClosed (E '' {q | 2 ≤ (q.2 : ℝ)}) :=
    hE.isClosedMap _ (isClosed_le continuous_const hsnd)
  have hPo : IsOpen (E '' {q | 2 < (q.2 : ℝ)}) :=
    ClosedEnd.isOpen_image hE.isEmbedding hopen (isOpen_lt continuous_const hsnd)
      fun q hq => show (1 : ℝ) < q.2 from lt_trans one_lt_two hq
  have hPC : E '' {q | 2 < (q.2 : ℝ)} ⊆ E '' {q | 2 ≤ (q.2 : ℝ)} :=
    image_mono fun q hq => show (2 : ℝ) ≤ q.2 from le_of_lt hq
  have hTC : E '' {q | (q.2 : ℝ) = 2} ⊆ E '' {q | 2 ≤ (q.2 : ℝ)} :=
    image_mono fun q hq => show (2 : ℝ) ≤ q.2 from le_of_eq (Eq.symm hq)
  have hCa : ∀ x ∈ E '' {q | 2 ≤ (q.2 : ℝ)}, x ∉ range (cuspChart G) := by
    rintro x hx ⟨p, rfl⟩
    have h1 : cuspChart G p ∈ S.proj '' closedHoroball g := by
      rw [← hrange]
      exact image_subset_range _ _ hx
    exact disjoint_left.1 hdisj ⟨_, rfl⟩ h1
  have hinj := hinl.injective
  -- the first piece
  have hQ₁ : (ι '' (E '' {q | 2 ≤ (q.2 : ℝ)}))ᶜ =
      ι '' (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ ∪ range (GluedSpace.inr (cuspChart G) toHalfSpace) := by
    ext y
    constructor
    · intro hy
      rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨z, rfl⟩
      · exact Or.inl ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
      · exact Or.inr ⟨z, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨z, rfl⟩)
      · rintro ⟨x', hx', h⟩
        exact hx (hinj h ▸ hx')
      · rintro ⟨x, hx, h⟩
        obtain ⟨p, hp, -⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h
        exact hCa x hx ⟨p, hp.symm⟩
  obtain ⟨Φ, -⟩ := ClosedEnd.exists_homeomorph_compl hE hopen
  have hCcompl : IsConnected (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ := by
    have : ConnectedSpace ↥(E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ := Φ.surjective.connectedSpace Φ.continuous
    exact isConnected_iff_connectedSpace.2 this
  obtain ⟨e₂⟩ := ClosedEnd.nonempty_homeomorph_image_Ioi hE.isEmbedding
    (⟨2, mem_Ici.2 one_le_two⟩ : Ici (1 : ℝ))
  have he₂ : {q : (Circle × Circle) × Ici (1 : ℝ) |
      (((⟨2, mem_Ici.2 one_le_two⟩ : Ici (1 : ℝ)) : ℝ)) < (q.2 : ℝ)} = {q | 2 < (q.2 : ℝ)} := rfl
  rw [he₂] at e₂
  have hPconn : IsConnected (E '' {q | 2 < (q.2 : ℝ)}) := by
    have : ConnectedSpace ↥(E '' {q | 2 < (q.2 : ℝ)}) := e₂.surjective.connectedSpace e₂.continuous
    exact isConnected_iff_connectedSpace.2 this
  have hbd : (TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace))ᶜ = range ι :=
    compl_boundary_glued_halfSpace ha hX
  refine ⟨(ι '' (E '' {q | 2 ≤ (q.2 : ℝ)}))ᶜ, ι '' (E '' {q | 2 < (q.2 : ℝ)}), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQ₁]
    exact (hinl.isOpenMap _ hCc.isOpen_compl).union hinr.isOpen_range
  · exact hinl.isOpenMap _ hPo
  · exact disjoint_compl_left.mono_right (image_mono hPC)
  · rw [hQ₁]
    have p₀ : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
    refine IsConnected.union ⟨ι (cuspChart G p₀), ⟨cuspChart G p₀, ?_, rfl⟩, ⟨toHalfSpace p₀, ?_⟩⟩
      (hCcompl.image _ hinl.continuous.continuousOn) (isConnected_range hinr.continuous)
    · exact fun h => hCa _ h ⟨p₀, rfl⟩
    · exact (GluedSpace.inl_seam p₀).symm
  · exact hPconn.image _ hinl.continuous.continuousOn
  · ext y
    constructor
    · intro hy
      by_cases hyC : y ∈ ι '' (E '' {q | 2 ≤ (q.2 : ℝ)})
      · obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hyC
        rcases lt_or_eq_of_le (show (2 : ℝ) ≤ q.2 from hq) with h | h
        · exact Or.inr ⟨_, ⟨q, h, rfl⟩, rfl⟩
        · exact absurd ⟨_, ⟨q, h.symm, rfl⟩, rfl⟩ hy
      · exact Or.inl hyC
    · rintro (hy | ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
      · exact fun h => hy (image_mono hTC h)
      · rintro ⟨_, ⟨q', hq', rfl⟩, h⟩
        have h1 : q' = q := hE.injective (hinj h)
        rw [h1] at hq'
        exact lt_irrefl (2 : ℝ) (lt_of_lt_of_eq (show (2 : ℝ) < q.2 from hq) hq')
  · intro y hy hyC
    have h1 : y ∈ range ι := image_subset_range _ _ hyC
    rw [← hbd] at h1
    exact h1 hy
  · have hset : ι '' (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ =
        (ι '' (E '' {q | 2 ≤ (q.2 : ℝ)}))ᶜ \
          TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun ⟨x', hx', h⟩ => hx (hinj h ▸ hx'), ?_⟩
        have h1 : ι x ∈ range ι := ⟨x, rfl⟩
        rw [← hbd] at h1
        exact h1
      · rintro ⟨hy, hyb⟩
        have h1 : y ∈ range ι := by
          rw [← hbd]
          exact hyb
        obtain ⟨x, rfl⟩ := h1
        exact ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(Φ.trans (hinl.isEmbedding.homeomorphImage _)).trans (Homeomorph.setCongr hset)⟩
  · exact ⟨e₂.trans (hinl.isEmbedding.homeomorphImage _)⟩
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have hq2 : (q.2 : ℝ) = 2 := hq
    set f : ℝ → GluedSpace (cuspChart G) toHalfSpace :=
      fun t => ι (E (q.1, ⟨max 1 (2 - t), mem_Ici.2 (le_max_left _ _)⟩)) with hf
    have hfc : Continuous f :=
      hinl.continuous.comp (hE.continuous.comp (continuous_const.prodMk
        (Continuous.subtype_mk (continuous_const.max (continuous_const.sub continuous_id)) _)))
    have hf0 : f 0 = ι (E q) := by
      rw [hf]
      simp only
      congr 2
      refine Prod.ext rfl (Subtype.ext ?_)
      change max 1 (2 - 0) = (q.2 : ℝ)
      rw [hq2]
      norm_num
    rw [← hf0]
    refine map_mem_closure hfc (s := Ioo (0 : ℝ) 1) ?_ fun t ht => ?_
    · rw [closure_Ioo zero_ne_one]
      exact left_mem_Icc.2 zero_le_one
    · rintro ⟨_, ⟨q', hq', rfl⟩, h⟩
      have h1 : q' = (q.1, ⟨max 1 (2 - t), mem_Ici.2 (le_max_left _ _)⟩) := hE.injective (hinj h)
      rw [h1] at hq'
      have h2 : (2 : ℝ) ≤ max 1 (2 - t) := hq'
      have h3 : max 1 (2 - t) = 2 - t := max_eq_right (by linarith [ht.2])
      rw [h3] at h2
      linarith [ht.1]

/-- The horotorus of height two of a cusp, in a cusped hyperbolic manifold with a boundary plane
attached in another cusp, is a torus. -/
theorem nonempty_homeomorph_horotorus (hG : IsClosedEmbedding G) (hg : S.IsCuspHoroball g) :
    Nonempty (↥(GluedSpace.inl (cuspChart G) toHalfSpace ''
      (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2}))) ≃ₜ Circle × Circle) := by
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding
    (isOpenEmbedding_cuspChart S hG) isOpenEmbedding_toHalfSpace
  obtain ⟨E, hE, hopen, -, hT, -, -⟩ := exists_isClosedEmbedding_horotorus S hg
  rw [← hT, ← ClosedEnd.range_collar_zero, ← range_comp]
  exact ⟨((hinl.isEmbedding.comp ((ClosedEnd.isOpenEmbedding_collar hE.isEmbedding
    hopen).isEmbedding.comp (isEmbedding_prodMkLeft 0))).toHomeomorph).symm⟩

/-- The horotorus of height two of a cusp, in a cusped hyperbolic manifold with a boundary plane
attached in another cusp, is two-sided. -/
theorem isTwoSided_horotorus (hG : IsClosedEmbedding G) (hg : S.IsCuspHoroball g) :
    IsTwoSided (GluedSpace.inl (cuspChart G) toHalfSpace ''
      (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2}))) := by
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding
    (isOpenEmbedding_cuspChart S hG) isOpenEmbedding_toHalfSpace
  obtain ⟨E, hE, hopen, -, hT, -, -⟩ := exists_isClosedEmbedding_horotorus S hg
  rw [← hT, ← ClosedEnd.range_collar_zero, ← range_comp]
  exact isTwoSided_range_of_isOpenEmbedding_real
    (hinl.comp (ClosedEnd.isOpenEmbedding_collar hE.isEmbedding hopen))

/-- Discs with boundary on the horotorus of height two of a cusp, in a cusped hyperbolic manifold
with a boundary plane attached in a disjoint cusp: a continuous map of the closed disc that sends
the boundary circle into the horotorus agrees on the circle with a continuous map of the disc
into the horotorus. The disc is retracted into the hyperbolic manifold, where its boundary circle
bounds a disc in the horotorus. -/
theorem exists_continuous_range_subset_horotorus_glued (hG : IsClosedEmbedding G)
    (hg : S.IsCuspHoroball g) (hdisj : Disjoint (range G) (S.proj '' closedHoroball g))
    {d : Metric.closedBall (0 : ℂ) 1 → GluedSpace (cuspChart G) toHalfSpace} (hd : Continuous d)
    (hdT : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      d z ∈ GluedSpace.inl (cuspChart G) toHalfSpace ''
        (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2}))) :
    ∃ e : Metric.closedBall (0 : ℂ) 1 → GluedSpace (cuspChart G) toHalfSpace, Continuous e ∧
      range e ⊆ GluedSpace.inl (cuspChart G) toHalfSpace ''
        (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2})) ∧
      ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → e z = d z := by
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding
    (isOpenEmbedding_cuspChart S hG) isOpenEmbedding_toHalfSpace
  obtain ⟨ρ, hρc, hρ⟩ := exists_continuous_glued_halfSpace S hG
  have hTG : ∀ x ∈ S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2}),
      x ∉ range G := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hxG
    have hp' : p.t = 2 := hp
    exact disjoint_left.1 hdisj hxG ⟨_, ⟨p, show 1 ≤ p.t by rw [hp']; norm_num, rfl⟩, rfl⟩
  have hbdry : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ρ (d z) ∈ S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2}) ∧
        GluedSpace.inl (cuspChart G) toHalfSpace (ρ (d z)) = d z := by
    intro z hz
    obtain ⟨x, hx, hxd⟩ := hdT z hz
    rw [← hxd, hρ x (hTG x hx)]
    exact ⟨hx, rfl⟩
  obtain ⟨e, hec, her, hed⟩ := S.exists_continuous_range_subset_horotorus hg one_lt_two
    (hρc.comp hd) fun z hz => (hbdry z hz).1
  refine ⟨fun z => GluedSpace.inl (cuspChart G) toHalfSpace (e z), hinl.continuous.comp hec, ?_,
    fun z hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨e z, her ⟨z, rfl⟩, rfl⟩
  · change GluedSpace.inl (cuspChart G) toHalfSpace (e z) = d z
    rw [hed z hz]
    exact (hbdry z hz).2

/-- The horotorus of height two of a cusp, in a cusped hyperbolic manifold with a boundary plane
attached in a disjoint cusp, satisfies the loop condition of incompressibility in its homotopy
form: the boundary circle of a compressing disc is null-homotopic in the horotorus. -/
theorem isLoopContractible_horotorus (hG : IsClosedEmbedding G) (hg : S.IsCuspHoroball g)
    (hdisj : Disjoint (range G) (S.proj '' closedHoroball g)) :
    IsLoopContractible (GluedSpace.inl (cuspChart G) toHalfSpace ''
      (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2}))) := by
  intro d hd hdS
  refine exists_continuous_range_subset_horotorus_glued S hG hg hdisj hd.continuous fun z hz => ?_
  have hz' : z ∈ d ⁻¹' (GluedSpace.inl (cuspChart G) toHalfSpace ''
      (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2}))) := by
    rw [hdS]
    exact hz
  exact hz'

/-- The horotorus of height two of a cusp, in a cusped hyperbolic manifold with a boundary plane
attached in a disjoint cusp, is incompressible. -/
theorem isIncompressible_horotorus (hG : IsClosedEmbedding G) (hg : S.IsCuspHoroball g)
    (hdisj : Disjoint (range G) (S.proj '' closedHoroball g)) :
    IsIncompressible (GluedSpace.inl (cuspChart G) toHalfSpace ''
      (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2}))) :=
  (isLoopContractible_horotorus S hG hg hdisj).isIncompressible_of_torus
    (isTopologicalManifold_glued_cuspChart S hG) (nonempty_homeomorph_horotorus S hG hg)

/-- Every piece of a cusped hyperbolic manifold with a boundary plane, cut along a horotorus of
another cusp, is Seifert fibred or hyperbolic: its interior carries a complete hyperbolic
structure with the volume of the structure of the manifold. -/
theorem nonempty_seifertFibration_or_exists_completeStructure_horotorus
    (hG : IsClosedEmbedding G) (hg : S.IsCuspHoroball g)
    (hdisj : Disjoint (range G) (S.proj '' closedHoroball g))
    {x : GluedSpace (cuspChart G) toHalfSpace}
    (hx : x ∉ GluedSpace.inl (cuspChart G) toHalfSpace ''
      (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2}))) :
    Nonempty (SeifertFibration (connectedComponentIn (GluedSpace.inl (cuspChart G) toHalfSpace ''
      (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2})))ᶜ x)) ∨
      ∃ S' : CompleteStructure ↥(connectedComponentIn (GluedSpace.inl (cuspChart G) toHalfSpace ''
          (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2})))ᶜ x \
            TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace)),
        S'.volume = S.volume := by
  obtain ⟨Q₁, Q₂, hQ₁o, hQ₂o, hQd, hQ₁c, hQ₂c, hcompl, -, ⟨e₁⟩, ⟨e₂⟩, -⟩ :=
    exists_pieces_horotorus S hG hg hdisj
  have hx' : x ∈ Q₁ ∪ Q₂ := by
    rw [← hcompl]
    exact hx
  rw [hcompl]
  rcases hx' with h | h
  · right
    rw [ClosedEnd.connectedComponentIn_eq_of_mem hQ₁o hQ₂o hQd hQ₁c.isPreconnected h]
    exact ⟨S.transport e₁.symm, S.transport_volume e₁.symm⟩
  · left
    rw [union_comm,
      ClosedEnd.connectedComponentIn_eq_of_mem hQ₂o hQ₁o hQd.symm hQ₂c.isPreconnected h]
    obtain ⟨F⟩ := nonempty_seifertFibration_torus_prod_real
    exact ⟨F.map e₂⟩

/-- The piece of a point of the boundary plane, in a cusped hyperbolic manifold with a boundary
plane cut along a horotorus of another cusp, has no Seifert fibration: its boundary is the
plane. -/
theorem isEmpty_seifertFibration_connectedComponentIn_compl_horotorus
    (hG : IsClosedEmbedding G) (hg : S.IsCuspHoroball g)
    (hdisj : Disjoint (range G) (S.proj '' closedHoroball g))
    {x : GluedSpace (cuspChart G) toHalfSpace}
    (hx : x ∈ TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace)) :
    IsEmpty (SeifertFibration (connectedComponentIn (GluedSpace.inl (cuspChart G) toHalfSpace ''
      (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2})))ᶜ x)) := by
  have ha := isOpenEmbedding_cuspChart S hG
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha isOpenEmbedding_toHalfSpace
  obtain ⟨Q₁, Q₂, hQ₁o, hQ₂o, hQd, hQ₁c, -, hcompl, hbd, -, -, -⟩ :=
    exists_pieces_horotorus S hG hg hdisj
  rw [hcompl, ClosedEnd.connectedComponentIn_eq_of_mem hQ₁o hQ₂o hQd hQ₁c.isPreconnected (hbd hx)]
  obtain ⟨e₀⟩ := nonempty_homeomorph_boundary_halfSpace
  have e : ↥(TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace)) ≃ₜ ℂ :=
    (Homeomorph.setCongr (boundary_glued_halfSpace ha S.boundary_eq_empty)).trans
      ((hinr.isEmbedding.homeomorphImage _).symm.trans e₀)
  have hiff : ∀ y : ↥Q₁, y ∈ TopManifold.boundary 3 ↥Q₁ ↔
      (y : GluedSpace (cuspChart G) toHalfSpace) ∈
        TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace) := fun y =>
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding hQ₁o.isOpenEmbedding_subtypeVal y).symm
  have e' : ↥(TopManifold.boundary 3 ↥Q₁) ≃ₜ
      ↥(TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace)) :=
    { toFun := fun y => ⟨y.1.1, (hiff y.1).1 y.2⟩
      invFun := fun z => ⟨⟨z.1, hbd z.2⟩, (hiff _).2 z.2⟩
      left_inv := fun y => rfl
      right_inv := fun z => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact isEmpty_seifertFibration_of_homeomorph_boundary (e'.trans e)

/-- The piece of a point of the boundary plane, in a cusped hyperbolic manifold with a boundary
plane cut along a horotorus of another cusp, is next to the horotorus: its closure contains the
horotorus. -/
theorem horotorus_subset_closure_connectedComponentIn
    (hG : IsClosedEmbedding G) (hg : S.IsCuspHoroball g)
    (hdisj : Disjoint (range G) (S.proj '' closedHoroball g))
    {x : GluedSpace (cuspChart G) toHalfSpace}
    (hx : x ∈ TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace)) :
    GluedSpace.inl (cuspChart G) toHalfSpace ''
        (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2})) ⊆
      closure (connectedComponentIn (GluedSpace.inl (cuspChart G) toHalfSpace ''
        (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2})))ᶜ x) := by
  obtain ⟨Q₁, Q₂, hQ₁o, hQ₂o, hQd, hQ₁c, -, hcompl, hbd, -, -, hcl⟩ :=
    exists_pieces_horotorus S hG hg hdisj
  rw [hcompl, ClosedEnd.connectedComponentIn_eq_of_mem hQ₁o hQ₂o hQd hQ₁c.isPreconnected (hbd hx)]
  exact hcl

omit [T2Space X] in
include S in
/-- A cusped hyperbolic manifold with a boundary plane has boundary points. -/
theorem boundary_glued_halfSpace_nonempty (hG : IsClosedEmbedding G) :
    (TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace)).Nonempty := by
  rw [boundary_glued_halfSpace (isOpenEmbedding_cuspChart S hG) S.boundary_eq_empty,
    TopManifold.boundary_halfSpace]
  exact ⟨_, ⟨⟨0, le_rfl⟩, rfl, rfl⟩⟩

end Glued

end Manifold3

namespace Hyperbolic.Picard

open Hyperbolic.CompleteStructure

/-- The orbit space of the congruence subgroup of level `2 + i` of the Picard group is
Hausdorff. -/
theorem t2Space_quotient : T2Space (MulAction.orbitRel.Quotient isomGamma UpperHalfSpace) := by
  have h1 : IsIsometricSMul isomGamma UpperHalfSpace := ⟨fun γ => γ.1.isometry⟩
  have h2 : ProperlyDiscontinuousSMul isomGamma UpperHalfSpace :=
    properlyDiscontinuousSMul_of_finite_closedBall fun c r =>
      ((finite_closedBall_inter c r).preimage Subtype.val_injective.injOn).subset
        fun γ hγ => ⟨γ.2, hγ⟩
  infer_instance

/-- Two disjoint cusps of the orbit space of the congruence subgroup of level `2 + i` of the
Picard group: a closed embedding of `S¹ × S¹ × [1, ∞)` onto a cusp neighbourhood, and a closed
horoball that covers a rank two cusp whose image is disjoint from it. -/
theorem exists_isClosedEmbedding_isCuspHoroball_disjoint :
    ∃ (G : Circle × Circle × Ici (1 : ℝ) → MulAction.orbitRel.Quotient isomGamma UpperHalfSpace)
      (g : SpecialLinearGroup (Fin 2) ℂ), IsClosedEmbedding G ∧ picardModel.IsCuspHoroball g ∧
        Disjoint (range G) (picardModel.proj '' closedHoroball g) := by
  have := t2Space_quotient
  obtain ⟨g, a, b, hab, hm, hl, hsep, K, hK, hcov⟩ := exists_cusp_data
  obtain ⟨C, L, hC, hCd, -, -⟩ := picardModel.exists_isCuspNeighbourhood_of_cusps g a b
    isomMeridian isomLongitude hab hm hl hsep hK hcov
  obtain ⟨g₀, hg₀, hC₀⟩ := hC 0
  obtain ⟨g₁, hg₁, hC₁⟩ := hC 1
  obtain ⟨E, hE, hJ⟩ := picardModel.exists_isClosedEmbedding_of_isCuspHoroball hg₀
  refine ⟨fun q => E ((q.1, q.2.1), q.2.2), g₁,
    hE.comp (Homeomorph.prodAssoc Circle Circle (Ici (1 : ℝ))).symm.isClosedEmbedding, hg₁, ?_⟩
  have hr : (range fun q : Circle × Circle × Ici (1 : ℝ) => E ((q.1, q.2.1), q.2.2)) = C 0 := by
    have h := hJ univ
    rw [show {q : (Circle × Circle) × Ici (1 : ℝ) | (q.2 : ℝ) ∈ (univ : Set ℝ)} = univ from
      eq_univ_of_forall fun q => mem_univ _, image_univ] at h
    have h2 : (range fun q : Circle × Circle × Ici (1 : ℝ) => E ((q.1, q.2.1), q.2.2)) =
        range E := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨⟨⟨u, v⟩, t⟩, rfl⟩
        exact ⟨(u, v, t), rfl⟩
    rw [h2, h, hC₀]
    congr 2
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  rw [hr, ← hC₁]
  exact hCd (by decide : (0 : Fin 6) ≠ 1)

end Hyperbolic.Picard
