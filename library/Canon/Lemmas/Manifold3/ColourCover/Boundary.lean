/-
The boundary components of a colour cover.
-/
import Canon.Lemmas.Manifold3.ColourCover.Copy
import Canon.Lemmas.Manifold3.ColourCover.Squares

/-!
# The boundary components of a colour cover

The components of what the discs leave of the boundary are clopen in the closure of their union,
with disjoint closures, because an octant chart shows at most one of them at a point.  These
closures are squares and whole components.  Over a square lie four squares glued as a product of
two doubled intervals, which is a torus, and over a whole component lie four copies of it.  A
shaded disc is met by two different squares, so the boundary of the cover has two components with
points outside a given copy.

## Main results

* `Manifold3.ColourPattern.nonempty_homeomorph_torus_of_mem_boundary_cover`;
* `Manifold3.ColourPattern.exists_boundary_components_ne`.
-/

noncomputable section

open Set Topology TopManifold
open scoped unitInterval

namespace Manifold3.ColourPattern

variable {N : Type} [TopologicalSpace N]

/-- A point on the third side of an octant chart is a boundary point. -/
theorem mem_boundary_of_coord_two (hN : IsTopologicalManifold 3 N)
    {φ : OpenPartialHomeomorph N (EuclideanQuadrant 3)} {y : N} (hy : y ∈ φ.source)
    (h : (φ y).1 2 = 0) : y ∈ boundary 3 N :=
  (hN.mem_boundary_iff _).2 fun ⟨e, he⟩ => exists_coord_eq_zero_of_not_interior φ e hy he 2 h

variable (P : ColourPattern N)

/-- What the discs leave lies in the boundary. -/
theorem rest_subset_boundary (hN : IsTopologicalManifold 3 N) : P.rest ⊆ boundary 3 N := by
  intro x hx
  obtain ⟨φ, hφ, hxφ⟩ := P.exists_isColourChart x
  exact mem_boundary_of_coord_two hN hxφ ((mem_rest_iff hφ hN hxφ).1 hx)

/-- Near every point the boundary off the discs is preconnected. -/
theorem exists_nbhd_isPreconnected_offDiscs (hN : IsTopologicalManifold 3 N) (x : N) :
    ∃ U, IsOpen U ∧ x ∈ U ∧
      IsPreconnected (U ∩ (boundary 3 N \ (P.colourSet true ∪ P.colourSet false))) := by
  obtain ⟨φ, hφ, hx⟩ := P.exists_isColourChart x
  obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 φ.open_target
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO (φ x).1
    (show φ x ∈ Subtype.val ⁻¹' O from hOt ▸ φ.map_source hx)
  let D : Set (EuclideanQuadrant 3) := Subtype.val ⁻¹' Metric.ball (φ x).1 ρ
  have hDt : D ⊆ φ.target := fun z hz => hOt ▸ (hball hz : z ∈ Subtype.val ⁻¹' O)
  refine ⟨φ.source ∩ φ ⁻¹' D,
    φ.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_subtype_val),
    ⟨hx, Metric.mem_ball_self hρ⟩, ?_⟩
  let C : Set (EuclideanSpace ℝ (Fin 3)) :=
    Metric.ball (φ x).1 ρ ∩ ({z | z 2 = 0} ∩ ({z | 0 < z 0} ∩ {z | 0 < z 1}))
  have hC : IsPreconnected C := by
    refine ((convex_ball _ _).inter ((convex_hyperplane ?_ 0).inter
      ((convex_halfSpace_gt ?_ 0).inter (convex_halfSpace_gt ?_ 0)))).isPreconnected <;>
    exact IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl
  let S : Set (EuclideanQuadrant 3) := Subtype.val ⁻¹' C
  have hS : IsPreconnected S := by
    refine IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_
    rwa [image_preimage_eq_of_subset]
    exact fun z hz => ⟨⟨z, fun i => by
      fin_cases i
      exacts [hz.2.2.1.le, hz.2.2.2.le, hz.2.1.symm.le]⟩, rfl⟩
  have hSt : S ⊆ φ.target := fun z hz => hDt hz.1
  convert hS.image φ.symm (φ.continuousOn_symm.mono hSt) using 1
  ext y
  constructor
  · rintro ⟨⟨hy, hyD⟩, hyb, hyc⟩
    rw [mem_union, not_or] at hyc
    exact ⟨φ y, ⟨hyD, coord_two_eq_zero hφ hy hyb hyc.1 hyc.2,
      lt_of_le_of_ne ((φ y).2 0) fun h => hyc.1 ((hφ y hy true).2 h.symm),
      lt_of_le_of_ne ((φ y).2 1) fun h => hyc.2 ((hφ y hy false).2 h.symm)⟩, φ.left_inv hy⟩
  · rintro ⟨z, hz, rfl⟩
    have hs := φ.map_target (hSt hz)
    obtain ⟨hzb, h2, h0, h1⟩ := hz
    refine ⟨⟨hs, by rw [mem_preimage, φ.right_inv (hDt hzb)]; exact hzb⟩,
      mem_boundary_of_coord_two hN hs (by rw [φ.right_inv (hDt hzb)]; exact h2), ?_⟩
    rintro (h | h)
    · rw [hφ _ hs true, φ.right_inv (hDt hzb)] at h
      exact h0.ne' h
    · rw [hφ _ hs false, φ.right_inv (hDt hzb)] at h
      exact h1.ne' h

/-- The components of the rest are the closures of those of the boundary off the discs. -/
theorem connectedComponentIn_rest (hN : IsTopologicalManifold 3 N) {y : N}
    (hy : y ∈ boundary 3 N \ (P.colourSet true ∪ P.colourSet false)) :
    connectedComponentIn P.rest y =
      closure (connectedComponentIn (boundary 3 N \ (P.colourSet true ∪ P.colourSet false)) y) := by
  set E := boundary 3 N \ (P.colourSet true ∪ P.colourSet false)
  set K := connectedComponentIn E y
  have hKE : K ⊆ E := connectedComponentIn_subset E y
  have hyK : y ∈ closure K := subset_closure (mem_connectedComponentIn hy)
  have hKr : closure K ⊆ P.rest := closure_mono hKE
  refine Subset.antisymm ?_
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn hyK hKr)
  have hloc : ∀ z ∈ closure K, ∃ U, IsOpen U ∧ z ∈ U ∧ U ∩ P.rest ⊆ closure K := by
    intro z hz
    obtain ⟨U, hU, hzU, hUE⟩ := P.exists_nbhd_isPreconnected_offDiscs hN z
    obtain ⟨w, hwU, hwK⟩ := mem_closure_iff.1 hz U hU hzU
    have hsub : U ∩ E ⊆ K := by
      rw [show K = connectedComponentIn E w from connectedComponentIn_eq hwK]
      exact hUE.subset_connectedComponentIn ⟨hwU, hKE hwK⟩ inter_subset_right
    exact ⟨U, hU, hzU, (hU.inter_closure).trans (closure_mono hsub)⟩
  choose U hU hzU hUK using hloc
  intro z hz
  by_contra hzK
  have hyC := mem_connectedComponentIn (subset_closure hy : y ∈ P.rest)
  obtain ⟨w, hwC, hwO, hwK⟩ := isPreconnected_connectedComponentIn
    (⋃ z, ⋃ h : z ∈ closure K, U z h) (closure K)ᶜ
    (isOpen_iUnion fun z => isOpen_iUnion fun h => hU z h) isClosed_closure.isOpen_compl
    (fun z _ => (em (z ∈ closure K)).imp (fun h => mem_iUnion₂.2 ⟨z, h, hzU z h⟩) fun h => h)
    ⟨y, hyC, mem_iUnion₂.2 ⟨y, hyK, hzU y hyK⟩⟩ ⟨z, hz, hzK⟩
  obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 hwO
  exact hwK (hUK v hv ⟨hwv, connectedComponentIn_subset P.rest y hwC⟩)

/-- The open square of a square is a component of the boundary off the discs. -/
theorem connectedComponentIn_openSquare [T2Space N] {q : I × I → N} (hq : IsEmbedding q)
    (hb : range q ⊆ boundary 3 N)
    (hs : ∀ s, ((∃ f, P.colour f = true ∧ q s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
      ((∃ f, P.colour f = false ∧ q s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1))
    {s : I × I} (h1 : s.1 ∈ Ioo (0 : I) 1) (h2 : s.2 ∈ Ioo (0 : I) 1) :
    connectedComponentIn (boundary 3 N \ (P.colourSet true ∪ P.colourSet false)) (q s) =
      q '' (Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1) := by
  set E := boundary 3 N \ (P.colourSet true ∪ P.colourSet false)
  set A := q '' (Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1)
  have hmem : ∀ t : I, t ∈ Ioo (0 : I) 1 ↔ ¬(t = 0 ∨ t = 1) := fun t => by
    rw [not_or]
    exact ⟨fun h => ⟨h.1.ne', h.2.ne⟩, fun h =>
      ⟨unitInterval.pos_iff_ne_zero.2 h.1, unitInterval.lt_one_iff_ne_one.2 h.2⟩⟩
  have hAiff : ∀ t, q t ∈ E ↔ q t ∈ A := fun t => by
    rw [hq.injective.mem_set_image, mem_prod, hmem, hmem, ← (hs t).1, ← (hs t).2, ← mem_colourSet,
      ← mem_colourSet]
    exact ⟨fun h => ⟨fun e => h.2 (Or.inl e), fun e => h.2 (Or.inr e)⟩,
      fun h => ⟨hb ⟨t, rfl⟩, fun e => e.elim h.1 h.2⟩⟩
  have hAE : A ⊆ E := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hAiff t).2 (mem_image_of_mem q ht)
  have hAc : IsPreconnected A :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image q hq.continuous.continuousOn
  have hsA : q s ∈ A := mem_image_of_mem q ⟨h1, h2⟩
  -- by invariance of domain the open square is open off the discs
  have hloc : ∀ z ∈ A, ∃ U, IsOpen U ∧ z ∈ U ∧ U ∩ E ⊆ A := by
    intro z hz
    obtain ⟨φ, hφ, hzφ⟩ := P.exists_isColourChart z
    classical
    let Q : ℂ → N := fun w => q (projIcc 0 1 zero_le_one w.re, projIcc 0 1 zero_le_one w.im)
    have hQ : Continuous Q := hq.continuous.comp ((continuous_projIcc.comp
      Complex.continuous_re).prodMk (continuous_projIcc.comp Complex.continuous_im))
    let W : Set ℂ := {w | (0 < w.re ∧ w.re < 1) ∧ (0 < w.im ∧ w.im < 1)} ∩ Q ⁻¹' φ.source
    have hW : IsOpen W :=
      (((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))).inter (φ.open_source.preimage hQ)
    have hQA : ∀ w ∈ W, Q w ∈ A := fun w hw => mem_image_of_mem q
      ⟨by rw [projIcc_of_mem zero_le_one ⟨hw.1.1.1.le, hw.1.1.2.le⟩]; exact ⟨hw.1.1.1, hw.1.1.2⟩,
        by rw [projIcc_of_mem zero_le_one ⟨hw.1.2.1.le, hw.1.2.2.le⟩]; exact ⟨hw.1.2.1, hw.1.2.2⟩⟩
    have h2 : ∀ v ∈ φ.source, v ∈ E → (φ v).1 2 = 0 := fun v hv hvE =>
      coord_two_eq_zero hφ hv hvE.1 (fun h => hvE.2 (Or.inl h)) fun h => hvE.2 (Or.inr h)
    let π : EuclideanQuadrant 3 → ℂ := fun v => ⟨v.1 0, v.1 1⟩
    have hπ : Continuous π := (Complex.equivRealProdCLM.symm.continuous.comp
      (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).prodMk
        ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))).congr fun v => rfl
    have hinj : ∀ v ∈ φ.source ∩ E, ∀ v' ∈ φ.source ∩ E, π (φ v) = π (φ v') → v = v' :=
      fun v hv v' hv' h => φ.injOn hv.1 hv'.1 (by
        apply EuclideanQuadrant.ext
        ext i
        fin_cases i
        · exact congrArg Complex.re h
        · exact congrArg Complex.im h
        · exact (h2 v hv.1 hv.2).trans (h2 v' hv'.1 hv'.2).symm)
    have hWc : ContinuousOn (fun w => π (φ (Q w))) W :=
      hπ.comp_continuousOn (φ.continuousOn.comp hQ.continuousOn fun w hw => hw.2)
    have hWi : InjOn (fun w => π (φ (Q w))) W := fun w hw w' hw' h => by
      have h' := hq.injective (hinj _ ⟨hw.2, hAE (hQA w hw)⟩ _ ⟨hw'.2, hAE (hQA w' hw')⟩ h)
      rw [Prod.ext_iff, projIcc_of_mem zero_le_one ⟨hw.1.1.1.le, hw.1.1.2.le⟩,
        projIcc_of_mem zero_le_one ⟨hw.1.2.1.le, hw.1.2.2.le⟩,
        projIcc_of_mem zero_le_one ⟨hw'.1.1.1.le, hw'.1.1.2.le⟩,
        projIcc_of_mem zero_le_one ⟨hw'.1.2.1.le, hw'.1.2.2.le⟩] at h'
      exact Complex.ext (congrArg Subtype.val h'.1) (congrArg Subtype.val h'.2)
    refine ⟨φ.source ∩ φ ⁻¹' (π ⁻¹' ((fun w => π (φ (Q w))) '' W)),
      φ.isOpen_inter_preimage ((Brouwer.isOpen_image_of_injOn hW hWc hWi).preimage hπ),
      ⟨hzφ, ?_⟩, ?_⟩
    · obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hz
      have hQt : Q ⟨t.1, t.2⟩ = q t := by simp [Q]
      exact ⟨⟨t.1, t.2⟩, ⟨⟨⟨ht1.1, ht1.2⟩, ht2.1, ht2.2⟩,
        show Q _ ∈ φ.source from hQt.symm ▸ hzφ⟩, congrArg (fun v => π (φ v)) hQt⟩
    · rintro v ⟨⟨hv, w, hw, hwv⟩, hvE⟩
      exact hinj _ ⟨hw.2, hAE (hQA w hw)⟩ _ ⟨hv, hvE⟩ hwv ▸ hQA w hw
  choose U hU hzU hUA using hloc
  refine Subset.antisymm (fun z hz => ?_) (hAc.subset_connectedComponentIn hsA hAE)
  by_contra hzA
  have hzE := connectedComponentIn_subset E _ hz
  obtain ⟨w, hwC, hwO, hwq⟩ := isPreconnected_connectedComponentIn
    (⋃ z, ⋃ h : z ∈ A, U z h) (range q)ᶜ (isOpen_iUnion fun z => isOpen_iUnion fun h => hU z h)
    (isCompact_range hq.continuous).isClosed.isOpen_compl
    (fun v hv => (em (v ∈ A)).imp (fun h => mem_iUnion₂.2 ⟨v, h, hzU v h⟩) fun h hvq => by
      obtain ⟨t, rfl⟩ := hvq
      exact h ((hAiff t).1 (connectedComponentIn_subset E _ hv)))
    ⟨q s, mem_connectedComponentIn (hAE hsA), mem_iUnion₂.2 ⟨q s, hsA, hzU _ hsA⟩⟩
    ⟨z, hz, fun hzq => by
      obtain ⟨t, rfl⟩ := hzq
      exact hzA ((hAiff t).1 hzE)⟩
  obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 hwO
  exact hwq (image_subset_range q _ (hUA v hv ⟨hwv, connectedComponentIn_subset E _ hwC⟩))

/-- **The components of the rest**: a component of the boundary that the discs miss, or a
square. -/
theorem rest_component (hN : IsTopologicalManifold 3 N) [T2Space N] {x : N} (hx : x ∈ P.rest) :
    ((∀ f, Disjoint (connectedComponentIn (boundary 3 N) x) (P.face f)) ∧
      connectedComponentIn P.rest x = connectedComponentIn (boundary 3 N) x) ∨
    ∃ q : I × I → N, IsEmbedding q ∧ range q ⊆ boundary 3 N ∧
      (∀ s, ((∃ f, P.colour f = true ∧ q s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
        ((∃ f, P.colour f = false ∧ q s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1)) ∧
      connectedComponentIn P.rest x = range q := by
  set E := boundary 3 N \ (P.colourSet true ∪ P.colourSet false) with hE
  obtain ⟨U, hU, hxU, hUE⟩ := P.exists_nbhd_isPreconnected_offDiscs hN x
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hx U hU hxU
  have hxy : x ∈ closure (connectedComponentIn E y) :=
    closure_mono (hUE.subset_connectedComponentIn ⟨hyU, hy⟩ inter_subset_right)
      (hU.inter_closure ⟨hxU, hx⟩)
  have hK := P.connectedComponentIn_rest hN hy
  have hxR : connectedComponentIn P.rest x = connectedComponentIn P.rest y :=
    (connectedComponentIn_eq (hK ▸ hxy)).symm
  have hoff : ∀ f, y ∉ P.face f := fun f hf => hy.2 (by
    have := P.mem_colourSet.2 ⟨f, rfl, hf⟩
    cases h : P.colour f <;> rw [h] at this
    exacts [Or.inr this, Or.inl this])
  rcases P.exists_square y hy.1 hoff with hmiss | ⟨q, hq, hb, ⟨t, rfl⟩, hs⟩
  · left
    have hCE : connectedComponentIn (boundary 3 N) y ⊆ E := fun z hz =>
      ⟨connectedComponentIn_subset _ _ hz, fun h => h.elim
        (fun h => (P.mem_colourSet.1 h).elim fun f hf => (hmiss f).notMem_of_mem_left hz hf.2)
        fun h => (P.mem_colourSet.1 h).elim fun f hf => (hmiss f).notMem_of_mem_left hz hf.2⟩
    have hRC : connectedComponentIn P.rest y = connectedComponentIn (boundary 3 N) y := by
      refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (subset_closure hy))
        ((connectedComponentIn_subset _ _).trans (P.rest_subset_boundary hN))) ?_
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hy.1) (hCE.trans subset_closure)
    have hxC : connectedComponentIn (boundary 3 N) x = connectedComponentIn (boundary 3 N) y :=
      (connectedComponentIn_eq (hRC ▸ hK ▸ hxy)).symm
    exact ⟨hxC ▸ hmiss, by rw [hxR, hRC, hxC]⟩
  · right
    have hin : ∀ b (u : I), (∀ f, P.colour f = b → q t ∉ P.face f) →
        ((∃ f, P.colour f = b ∧ q t ∈ P.face f) ↔ u = 0 ∨ u = 1) → u ∈ Ioo (0 : I) 1 :=
      fun b u hno hiff => by
        have hu : ¬(u = 0 ∨ u = 1) := fun e => (hiff.2 e).elim fun f hf => hno f hf.1 hf.2
        rw [not_or] at hu
        exact ⟨unitInterval.pos_iff_ne_zero.2 hu.1, unitInterval.lt_one_iff_ne_one.2 hu.2⟩
    refine ⟨q, hq, hb, hs, ?_⟩
    rw [hxR, hK, P.connectedComponentIn_openSquare hq hb hs
      (hin true _ (fun f _ => hoff f) (hs t).1) (hin false _ (fun f _ => hoff f) (hs t).2)]
    refine Subset.antisymm ?_ ?_
    · exact closure_minimal (image_subset_range _ _) (isCompact_range hq.continuous).isClosed
    · rintro _ ⟨u, rfl⟩
      refine image_closure_subset_closure_image hq.continuous (mem_image_of_mem q ?_)
      rw [closure_prod_eq, closure_Ioo zero_ne_one]
      exact ⟨⟨u.1.2.1, u.1.2.2⟩, u.2.2.1, u.2.2.2⟩

/-- The height of a point of the circle. -/
private def height (u : Circle) : I :=
  ⟨(1 + (u : ℂ).re) / 2, by
    have h := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))
    constructor <;> linarith [h.1, h.2]⟩

/-- A height is an end exactly on the real line. -/
private theorem height_eq_iff (u : Circle) :
    height u = 0 ∨ height u = 1 ↔ (u : ℂ).im = 0 := by
  have h := Circle.normSq_coe u
  rw [Complex.normSq_apply] at h
  constructor
  · intro hu
    have : (u : ℂ).re * (u : ℂ).re = 1 := by
      rcases hu with e | e <;> have e' := congrArg Subtype.val e <;> simp [height] at e'
      · rw [show (u : ℂ).re = -1 by linarith]; norm_num
      · rw [show (u : ℂ).re = 1 by linarith]; norm_num
    exact mul_self_eq_zero.1 (by linarith)
  · intro hu
    rw [hu, mul_zero, add_zero] at h
    rcases mul_self_eq_one_iff.1 h with e | e
    · exact Or.inr (Subtype.ext (by simp [height, e]))
    · exact Or.inl (Subtype.ext (by simp [height, e]))

/-- Over a square the colour cover is a torus. -/
theorem exists_torus_over_square [T2Space N] {q : I × I → N} (hq : IsEmbedding q)
    (hs : ∀ s, ((∃ f, P.colour f = true ∧ q s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
      ((∃ f, P.colour f = false ∧ q s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1)) :
    ∃ g : C(Circle × Circle, P.Cover), IsEmbedding g ∧ range g = P.base ⁻¹' range q := by
  let part : Circle × Circle → Bool → Circle := fun p b => if b then p.1 else p.2
  let signOf : Circle × Circle → Bool → Bool := fun p b => decide ((part p b : ℂ).im < 0)
  let g : Circle × Circle → P.Cover := fun p =>
    Cover.mk P (q (height p.1, height p.2)) (signOf p)
  have hcol : ∀ p b, q (height p.1, height p.2) ∈ P.colourSet b ↔ (part p b : ℂ).im = 0 := by
    intro p b
    rw [mem_colourSet, ← height_eq_iff]
    cases b
    exacts [(hs _).2, (hs _).1]
  have heq : ∀ p (c : Bool → Bool), (∀ b, 0 ≤ sgn (c b) * (part p b : ℂ).im) →
      g p = Cover.mk P (q (height p.1, height p.2)) c := fun p c hc =>
    P.mk_eq_mk_iff.2 ⟨rfl, fun b hb => by
      have hne : (part p b : ℂ).im ≠ 0 := fun e => hb ((hcol p b).2 e)
      have := hc b
      rcases lt_or_gt_of_ne hne with h | h <;> cases hcb : c b <;>
        simp [sgn, hcb, signOf, h, h.not_gt] at this ⊢ <;> linarith⟩
  have hgc : Continuous g := by
    let K : (Bool → Bool) → Set (Circle × Circle) := fun c =>
      {p | ∀ b, 0 ≤ sgn (c b) * (part p b : ℂ).im}
    refine (locallyFinite_of_finite K).continuous
      (eq_univ_of_forall fun p => mem_iUnion.2 ⟨signOf p, fun b => ?_⟩) (fun c => ?_) fun c => ?_
    · by_cases h : (part p b : ℂ).im < 0
      · simp [sgn, signOf, h, h.le]
      · simp [sgn, signOf, h, not_lt.1 h]
    · simp only [K, ofPred_forall]
      refine isClosed_iInter fun b => isClosed_le continuous_const ?_
      cases b <;> simp only [part, Bool.false_eq_true, if_false, if_true] <;> fun_prop
    · refine ContinuousOn.congr (f := fun p => Cover.mk P (q (height p.1, height p.2)) c) ?_
        fun p hp => heq p c hp
      have hh : Continuous height := Continuous.subtype_mk (by fun_prop) _
      exact ((P.continuous_mk.comp (Continuous.prodMk (hq.continuous.comp
        ((hh.comp continuous_fst).prodMk (hh.comp continuous_snd))) continuous_const))).continuousOn
  have hgi : Function.Injective g := fun p p' h => by
    obtain ⟨hx, hsg⟩ := P.mk_eq_mk_iff.1 h
    have hh := hq.injective hx
    have key : ∀ b, height (part p b) = height (part p' b) → part p b = part p' b := fun b hb => by
      have hre : (part p b : ℂ).re = (part p' b : ℂ).re := by
        have := congrArg Subtype.val hb
        simp [height] at this
        linarith
      refine Circle.ext (Complex.ext hre ?_)
      by_cases h0 : (part p b : ℂ).im = 0
      · rw [h0, ((height_eq_iff _).1 (hb ▸ (height_eq_iff _).2 h0))]
      · have hsgn := hsg b fun e => h0 ((hcol p b).1 e)
        have h1 := Circle.normSq_coe (part p b)
        have h2 := Circle.normSq_coe (part p' b)
        rw [Complex.normSq_apply] at h1 h2
        rcases mul_self_eq_mul_self_iff.1
          (show (part p b : ℂ).im * (part p b : ℂ).im = (part p' b : ℂ).im * (part p' b : ℂ).im by
            rw [hre] at h1; linarith) with e | e
        · exact e
        · simp only [signOf, decide_eq_decide, e, neg_lt_zero] at hsgn
          rcases lt_trichotomy (part p' b : ℂ).im 0 with hl | hl | hl
          · exact absurd (hsgn.2 hl) hl.not_gt
          · rw [e, hl, neg_zero]
          · exact absurd (hsgn.1 hl) hl.not_gt
    exact Prod.ext (key true (congrArg Prod.fst hh)) (key false (congrArg Prod.snd hh))
  refine ⟨⟨g, hgc⟩, (hgc.isClosedEmbedding hgi).isEmbedding, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact mem_range_self _
  · intro z hz
    obtain ⟨x, c, rfl⟩ := P.exists_mk z
    obtain ⟨s, rfl⟩ := hz
    have hlift : ∀ (t : I) (b : Bool), ∃ u : Circle, height u = t ∧ 0 ≤ sgn b * (u : ℂ).im :=
      fun t b => by
        have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
        refine ⟨⟨⟨2 * t - 1, sgn b * Real.sqrt (1 - (2 * (t : ℝ) - 1) ^ 2)⟩,
          mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext (show (1 + (2 * (t : ℝ) - 1)) / 2 = t by
            ring), ?_⟩
        · rw [Complex.norm_def, Complex.normSq_mk, mul_mul_mul_comm, sgn_mul_self, one_mul,
            Real.mul_self_sqrt ht]
          rw [show (2 * (t : ℝ) - 1) * (2 * t - 1) + (1 - (2 * (t : ℝ) - 1) ^ 2) = 1 by ring,
            Real.sqrt_one]
        · show 0 ≤ sgn b * (sgn b * _)
          rw [← mul_assoc, sgn_mul_self, one_mul]
          exact Real.sqrt_nonneg _
    obtain ⟨u, hu, hu'⟩ := hlift s.1 (c true)
    obtain ⟨v, hv, hv'⟩ := hlift s.2 (c false)
    refine ⟨(u, v), (heq (u, v) c fun b => ?_).trans ?_⟩
    · cases b
      exacts [hv', hu']
    · simp [hu, hv]

/-- **Every boundary component of the colour cover is a torus** if every component that the discs
miss is one. -/
theorem nonempty_homeomorph_torus_of_mem_boundary_cover [CompactSpace N] [T2Space N]
    (hN : IsTopologicalManifold 3 N)
    (hmiss : ∀ x ∈ boundary 3 N,
      (∀ f, Disjoint (connectedComponentIn (boundary 3 N) x) (P.face f)) →
        Nonempty (connectedComponentIn (boundary 3 N) x ≃ₜ Circle × Circle))
    {z : P.Cover} (hz : z ∈ boundary 3 P.Cover) :
    Nonempty (connectedComponentIn (boundary 3 P.Cover) z ≃ₜ Circle × Circle) := by
  rw [P.boundary_cover hN] at hz ⊢
  have hdown : connectedComponentIn (P.base ⁻¹' P.rest) z ⊆
      P.base ⁻¹' connectedComponentIn P.rest (P.base z) := fun w hw =>
    (isPreconnected_connectedComponentIn.image _ P.continuous_base.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hz))
        (image_subset_iff.2 (connectedComponentIn_subset _ _)) (mem_image_of_mem _ hw)
  rcases P.rest_component hN hz with ⟨hd, hC⟩ | ⟨q, hq, -, hs, hC⟩
  · obtain ⟨e⟩ := hmiss _ (P.rest_subset_boundary hN hz) hd
    obtain ⟨x, c, rfl⟩ := P.exists_mk z
    rw [mem_preimage] at hz
    simp only [base_mk] at hd hC hdown hz e
    set C := connectedComponentIn (boundary 3 N) x
    have hCc : IsCompact C := by
      rw [← hC]
      exact (IsClosed.isCompact isClosed_closure).of_isClosed_subset
        (isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
          |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hz))
            (closure_minimal (connectedComponentIn_subset _ _) isClosed_closure)))
        (connectedComponentIn_subset _ _)
    have hxC : x ∈ C := mem_connectedComponentIn (P.rest_subset_boundary hN hz)
    have hoff : ∀ y ∈ C, ∀ b, y ∉ P.colourSet b := fun y hy b hb =>
      (P.mem_colourSet.1 hb).elim fun f hf => (hd f).notMem_of_mem_left hy hf.2
    have hup : connectedComponentIn (P.base ⁻¹' P.rest) (Cover.mk P x c) = P.copy c '' C := by
      refine Subset.antisymm (fun w hw => ?_) ?_
      · by_contra hwc
        obtain ⟨v, hv, hv1, hv2⟩ := isPreconnected_closed_iff.1
          (isPreconnected_connectedComponentIn (F := P.base ⁻¹' P.rest) (x := Cover.mk P x c))
          (P.copy c '' C) (⋃ d ∈ {d | d ≠ c}, P.copy d '' C)
          (hCc.image (P.copy c).continuous).isClosed
          ((toFinite _).isClosed_biUnion fun d _ => (hCc.image (P.copy d).continuous).isClosed)
          (fun v hv => by
            have hvC : P.base v ∈ C := hC ▸ hdown hv
            obtain ⟨y, d, rfl⟩ := P.exists_mk v
            rcases eq_or_ne d c with rfl | hne
            · exact Or.inl (mem_image_of_mem _ hvC)
            · exact Or.inr (mem_biUnion (show d ∈ {d | d ≠ c} from hne) (mem_image_of_mem _ hvC)))
          ⟨_, mem_connectedComponentIn (show Cover.mk P x c ∈ P.base ⁻¹' P.rest from hz),
            mem_image_of_mem _ hxC⟩
          ⟨w, hw, by
            have hwC : P.base w ∈ C := hC ▸ hdown hw
            obtain ⟨y, d, rfl⟩ := P.exists_mk w
            refine mem_biUnion (show d ∈ {d | d ≠ c} from fun e => hwc ?_) (mem_image_of_mem _ hwC)
            exact e ▸ mem_image_of_mem _ hwC⟩
        obtain ⟨y, hy, rfl⟩ := hv1
        obtain ⟨d, hd', y', -, hyy⟩ := mem_iUnion₂.1 hv2
        obtain ⟨rfl, hdc⟩ := P.mk_eq_mk_iff.1 hyy
        exact hd' (funext fun b => hdc b (hoff y' hy b))
      · refine (isPreconnected_connectedComponentIn.image _
          (P.copy c).continuous.continuousOn).subset_connectedComponentIn
            (mem_image_of_mem _ hxC) (image_subset_iff.2 fun y hy => ?_)
        show y ∈ P.rest
        exact connectedComponentIn_subset P.rest x (hC.symm ▸ hy)
    exact ⟨(Homeomorph.setCongr hup).trans
      (((P.isEmbedding_copy c).homeomorphImage C).symm.trans e)⟩
  · obtain ⟨g, hg, hgr⟩ := P.exists_torus_over_square hq hs
    have hup : connectedComponentIn (P.base ⁻¹' P.rest) z = range g := by
      refine Subset.antisymm (hdown.trans (by rw [hgr, hC])) ?_
      refine (isPreconnected_range g.continuous).subset_connectedComponentIn ?_ ?_
      · rw [hgr, mem_preimage, ← hC]
        exact mem_connectedComponentIn hz
      · rw [hgr, ← hC]
        exact preimage_mono (connectedComponentIn_subset _ _)
    exact ⟨(Homeomorph.setCongr hup).trans hg.toHomeomorph.symm⟩

/-- A square has only one side on a given shaded disc, so two squares touch each shaded disc:
their middles lie in different components of the rest. -/
theorem exists_squares_ne [T2Space N] (hN : IsTopologicalManifold 3 N) {f : P.Face}
    (hf : P.colour f = true) :
    ∃ a ∈ P.rest, ∃ b ∈ P.rest, (∀ i, a ∉ P.colourSet i) ∧ (∀ i, b ∉ P.colourSet i) ∧
      connectedComponentIn P.rest a ≠ connectedComponentIn P.rest b := by
  obtain ⟨r, hr, hrf, hrim, hcoord⟩ := P.exists_rim hf
  have hmid : ∀ x ∈ range r, x ∉ P.colourSet false → ∃ q : I × I → N, IsEmbedding q ∧
      range q ⊆ boundary 3 N ∧
      (∀ s, ((∃ f, P.colour f = true ∧ q s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
        ((∃ f, P.colour f = false ∧ q s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1)) ∧
      x ∈ range q ∧ ∃ a ∈ P.rest, (∀ i, a ∉ P.colourSet i) ∧
        connectedComponentIn P.rest a = range q := by
    intro x hx hxp
    obtain ⟨φ, hφ, hxφ⟩ := P.exists_isColourChart x
    have hxr : x ∈ P.rest := (mem_rest_iff hφ hN hxφ).2 (hcoord x hx hxp φ hφ hxφ)
    rcases P.rest_component hN hxr with ⟨hd, -⟩ | ⟨q, hq, hb, hs, hC⟩
    · exact absurd (hrf hx) ((hd f).notMem_of_mem_left
        (mem_connectedComponentIn (P.rest_subset_boundary hN hxr)))
    refine ⟨q, hq, hb, hs, hC ▸ mem_connectedComponentIn hxr,
      q (⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩), ?_⟩
    have hend : ¬((⟨1 / 2, by norm_num⟩ : I) = 0 ∨ (⟨1 / 2, by norm_num⟩ : I) = 1) := by
      rintro (e | e) <;> have := congrArg Subtype.val e <;> norm_num at this
    have hmem : q (⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩) ∈
        connectedComponentIn P.rest x := hC ▸ mem_range_self _
    refine ⟨connectedComponentIn_subset _ _ hmem, fun i hi => ?_,
      by rw [← connectedComponentIn_eq hmem, hC]⟩
    rw [mem_colourSet] at hi
    cases i
    exacts [hend ((hs _).2.1 hi), hend ((hs _).1.1 hi)]
  have hconn : IsPreconnected (range r) := isPreconnected_range hr.continuous
  have hfin : ∀ T : Set P.Face, IsClosed (⋃ g ∈ T, P.face g) := fun T => by
    have := P.finite_face
    exact (toFinite T).isClosed_biUnion fun g _ => P.isClosed_face g
  -- some point of the rim is off the plain discs
  obtain ⟨x, hx, hxp⟩ : ∃ x ∈ range r, x ∉ P.colourSet false := by
    by_contra hall
    push Not at hall
    obtain ⟨g, hg, hsub⟩ := P.exists_face_of_isPreconnected hconn (mem_range_self 1) hall
    have hle : {h | P.colour h = false ∧ (P.face f ∩ P.face h).Nonempty} ⊆ {g} := by
      rintro h ⟨hh, y, hy, hy'⟩
      exact P.face_injective (hh.trans hg.symm) hy'
        (hsub (hrim y hy (Or.inl (P.mem_colourSet.2 ⟨h, hh, hy'⟩))))
    have := ncard_le_ncard hle (toFinite _)
    rw [P.ncard_shaded f hf, ncard_singleton] at this
    omega
  obtain ⟨q, hq, hb, hs, hxq, a, ha, hai, hCa⟩ := hmid x hx hxp
  obtain ⟨F, F', g, g', hF, hF', hg, hg', hFF, -, hL, hR, hB, hT⟩ :=
    P.exists_square_faces hq hb hs
  -- the square meets the rim off the plain discs in one side
  obtain ⟨y, hy, hyp, hyq⟩ : ∃ y ∈ range r, y ∉ P.colourSet false ∧ y ∉ range q := by
    by_contra hall
    push Not at hall
    have hthird : ∃ h, P.colour h = false ∧ (P.face f ∩ P.face h).Nonempty ∧ h ≠ g ∧ h ≠ g' := by
      by_contra hno
      push Not at hno
      have hsub : {h | P.colour h = false ∧ (P.face f ∩ P.face h).Nonempty} ⊆ {g, g'} :=
        fun h hh => (eq_or_ne h g).elim Or.inl fun e => Or.inr (hno h hh.1 hh.2 e)
      have h3 := ncard_le_ncard hsub (toFinite _)
      rw [P.ncard_shaded f hf] at h3
      exact absurd (h3.trans (ncard_insert_le g {g'})) (by simp)
    obtain ⟨h, hh, ⟨y, hy, hy'⟩, hne, hne'⟩ := hthird
    obtain ⟨w, hwr, hw1, hw2⟩ := isPreconnected_closed_iff.1 hconn (P.face h)
      (range q ∪ ⋃ u ∈ {u | u ≠ h ∧ P.colour u = false}, P.face u) (P.isClosed_face h)
      ((isCompact_range hq.continuous).isClosed.union (hfin _))
      (fun w hw => by
        by_cases hwp : w ∈ P.colourSet false
        · obtain ⟨u, hu, hwu⟩ := P.mem_colourSet.1 hwp
          rcases eq_or_ne u h with rfl | hn
          · exact Or.inl hwu
          · exact Or.inr (Or.inr
              (mem_biUnion (show u ∈ {u | u ≠ h ∧ P.colour u = false} from ⟨hn, hu⟩) hwu))
        · exact Or.inr (Or.inl (hall w hw hwp)))
      ⟨y, hrim y hy (Or.inl (P.mem_colourSet.2 ⟨h, hh, hy'⟩)), hy'⟩ ⟨x, hx, Or.inl hxq⟩
    rcases hw2 with ⟨s, rfl⟩ | hw2
    · rcases (hs s).2.1 ⟨h, hh, hw1⟩ with e | e
      · exact hne (P.face_injective (hh.trans hg.symm) hw1 ((Prod.ext rfl e : s = (s.1, 0)) ▸ hB s.1))
      · exact hne' (P.face_injective (hh.trans hg'.symm) hw1 ((Prod.ext rfl e : s = (s.1, 1)) ▸ hT s.1))
    · obtain ⟨u, ⟨hn, hu⟩, hwu⟩ := mem_iUnion₂.1 hw2
      exact hn (P.face_injective (hu.trans hh.symm) hwu hw1)
  obtain ⟨q', hq', -, -, hyq', b, hb', hbi, hCb⟩ := hmid y hy hyp
  exact ⟨a, ha, b, hb', hai, hbi, fun e => hyq (hCa ▸ e ▸ hCb.symm ▸ hyq')⟩

/-- **Two boundary components outside a copy**, if there is a shaded disc. -/
theorem exists_boundary_components_ne [T2Space N] (hN : IsTopologicalManifold 3 N) {f : P.Face}
    (hf : P.colour f = true) (c : Bool → Bool) :
    ∃ a ∈ boundary 3 P.Cover, ∃ b ∈ boundary 3 P.Cover,
      a ∈ closure (range (P.copy c))ᶜ ∧ b ∈ closure (range (P.copy c))ᶜ ∧
        connectedComponentIn (boundary 3 P.Cover) a ≠
          connectedComponentIn (boundary 3 P.Cover) b := by
  obtain ⟨x, hx, y, hy, hxi, hyi, hne⟩ := P.exists_squares_ne hN hf
  have hout : ∀ w, (∀ i, w ∉ P.colourSet i) →
      P.copy (fun i => !c i) w ∈ closure (range (P.copy c))ᶜ := fun w hw =>
    subset_closure fun ⟨v, hv⟩ => by
      obtain ⟨rfl, h⟩ := P.mk_eq_mk_iff.1 hv
      simpa using h true (hw true)
  have hmem : ∀ w ∈ P.rest, P.copy (fun i => !c i) w ∈ boundary 3 P.Cover := fun w hw => by
    rw [P.boundary_cover hN]
    exact hw
  refine ⟨_, hmem x hx, _, hmem y hy, hout x hxi, hout y hyi, fun e => hne ?_⟩
  have hy' : P.copy (fun i => !c i) y ∈
      connectedComponentIn (boundary 3 P.Cover) (P.copy (fun i => !c i) x) :=
    e ▸ mem_connectedComponentIn (hmem y hy)
  refine connectedComponentIn_eq ((isPreconnected_connectedComponentIn.image _
    P.continuous_base.continuousOn).subset_connectedComponentIn ⟨_,
      mem_connectedComponentIn (hmem x hx), rfl⟩ ?_ ⟨_, hy', rfl⟩)
  rw [image_subset_iff, ← P.boundary_cover hN]
  exact connectedComponentIn_subset _ _

end Manifold3.ColourPattern

end
