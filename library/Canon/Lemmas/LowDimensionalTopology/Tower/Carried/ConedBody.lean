/-
The tetrahedra of a coned gluing without apexes as labelled tetrahedra.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedGluing
import Canon.Lemmas.LowDimensionalTopology.Tower.ListedComplex
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Deck

/-!
# The body of a coned gluing

The tetrahedra of a coned gluing without an apex are the tetrahedra of the complex.  With the
vertices numbered they become labelled tetrahedra, which fill a set in the space of the weights
that the weighted sum carries homeomorphically onto the manifold.  A gluing of tetrahedra with
these labels that glues two of them across a face identifies the corners as the coned gluing does.

## Main results

* `LowDimensionalTopology.Tower.exists_conedBody`: the labels and the homeomorphism.
* `LowDimensionalTopology.Tower.vertexMap_eq_of_fold`: the corners across a face.
-/

open Finset Function Topology NormalSurfaces.Retriangulate
open Port (IsPLManifoldSet topFaces mem_topFaces exists_topFace_superset)

namespace LowDimensionalTopology.Tower

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space)

/-- A tetrahedron of the coned gluing is not glued to itself. -/
theorem conedGluing_partner_fst_ne (f : Fin (conedTets hK).card × Fin 4) :
    ((conedGluing hK hX).partner f).1 ≠ f.1 := fun h =>
  (conedGluing hK hX).partner_ne f ((isClosedFamily_conedTets hK hX).eq_of_faceSet_eq h
    ((isClosedFamily_conedTets hK hX).faceSet_mate f))

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The weighted sum of a placed point is the point in the tetrahedron of its labels. -/
theorem linearCombination_placeMap {σ : Type} {N : ℕ} (V : σ → Fin 4 → Fin N) (pos : Fin N → E)
    (s : σ) (z : Fin 4 → ℝ) :
    Fintype.linearCombination ℝ pos (placeMap V s z) =
      Fintype.linearCombination ℝ (pos ∘ V s) z := by
  simp [placeMap, map_sum, LinearMap.sum_apply, Fintype.linearCombination_apply, Function.comp_def]

/-- The weights of the labels of a placed point. -/
theorem placeMap_apply_label {σ : Type} {N : ℕ} {V : σ → Fin 4 → Fin N} {s : σ}
    (hV : Injective (V s)) (z : Fin 4 → ℝ) (b : Fin 4) : placeMap V s z (V s b) = z b := by
  simp [placeMap, LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply, hV.eq_iff]

omit [FiniteDimensional ℝ E] in
/-- Two points of two labelled faces of a complex with one weighted sum are equal. -/
theorem placeMap_eq_of_linearCombination {σ : Type} {N : ℕ} {V : σ → Fin 4 → Fin N}
    (hV : ∀ s, Injective (V s)) {pos : Fin N → E} (hpos : Injective pos)
    (hfaces : ∀ s, univ.image (pos ∘ V s) ∈ K.faces) {s u : σ} {z w : Fin 4 → ℝ}
    (hz : z ∈ stdSimplex ℝ (Fin 4)) (hw : w ∈ stdSimplex ℝ (Fin 4))
    (h : Fintype.linearCombination ℝ (pos ∘ V s) z = Fintype.linearCombination ℝ (pos ∘ V u) w) :
    placeMap V s z = placeMap V u w := by
  classical
  set S : σ → Finset E := fun r => univ.image (pos ∘ V r)
  set p := Fintype.linearCombination ℝ (pos ∘ V s) z with hp
  have hne : Nonempty (Fin N) := ⟨V s 0⟩
  -- the weights on a tetrahedron
  have key : ∀ r (y : Fin 4 → ℝ), y ∈ stdSimplex ℝ (Fin 4) →
      Fintype.linearCombination ℝ (pos ∘ V r) y = p →
      ∑ v ∈ S r, placeMap V r y (invFun pos v) = 1 ∧
        ∑ v ∈ S r, placeMap V r y (invFun pos v) • v = p := by
    intro r y hy hyp
    have hi : Injective (pos ∘ V r) := hpos.comp (hV r)
    simp only [S]
    rw [sum_image fun a _ b _ e => hi e, sum_image fun a _ b _ e => hi e]
    simp only [comp_apply, leftInverse_invFun hpos _, placeMap_apply_label (hV r)]
    exact ⟨hy.2, by rw [← hyp, Fintype.linearCombination_apply]; rfl⟩
  have hhull : ∀ r (y : Fin 4 → ℝ), y ∈ stdSimplex ℝ (Fin 4) →
      Fintype.linearCombination ℝ (pos ∘ V r) y = p → p ∈ convexHull ℝ (S r : Set E) := by
    intro r y hy hyp
    obtain ⟨h1, h2⟩ := key r y hy hyp
    exact Finset.mem_convexHull'.2 ⟨_, fun v hv => by
      obtain ⟨b, -, rfl⟩ := mem_image.1 hv
      rw [comp_apply, leftInverse_invFun hpos, placeMap_apply_label (hV r)]
      exact hy.1 b, h1, h2⟩
  have hI := K.inter_subset_convexHull (hfaces s) (hfaces u)
    ⟨hhull s z hz rfl, hhull u w hw h.symm⟩
  rw [← coe_inter] at hI
  obtain ⟨ω, -, hω1, hω2⟩ := Finset.mem_convexHull'.1 hI
  let W : E → ℝ := fun v => if v ∈ S s ∩ S u then ω v else 0
  have hW : ∀ r, S s ∩ S u ⊆ S r → ∀ y : Fin 4 → ℝ, y ∈ stdSimplex ℝ (Fin 4) →
      Fintype.linearCombination ℝ (pos ∘ V r) y = p → placeMap V r y = W ∘ pos := by
    intro r hr y hy hyp
    obtain ⟨h1, h2⟩ := key r y hy hyp
    have e1 : ∑ v ∈ S r, W v = 1 := (sum_subset hr fun v _ hv => if_neg hv).symm.trans
      ((sum_congr rfl fun v hv => if_pos hv).trans hω1)
    have e2 : ∑ v ∈ S r, W v • v = p :=
      (sum_subset hr fun v _ hv => by simp only [W, if_neg hv, zero_smul]).symm.trans
        ((sum_congr rfl fun v hv => by simp only [W, if_pos hv]).trans hω2)
    have e := weights_eq (K.indep (hfaces r)) (h1.trans e1.symm) (h2.trans e2.symm)
    funext k
    by_cases hk : ∃ b, V r b = k
    · obtain ⟨b, rfl⟩ := hk
      have := e _ (mem_image_of_mem (pos ∘ V r) (mem_univ b))
      rwa [comp_apply, leftInverse_invFun hpos] at this
    · push Not at hk
      rw [NormalSurfaces.Retriangulate.placeMap_apply_of_notMem r y hk, comp_apply]
      refine (if_neg fun hm => ?_).symm
      obtain ⟨b, -, hb⟩ := mem_image.1 (hr hm)
      exact hk b (hpos hb)
  rw [hW s inter_subset_left z hz rfl, hW u inter_subset_right w hw h.symm]

/-- **The tetrahedra without apexes, with numbered vertices, fill a copy of the manifold.** -/
theorem exists_conedBody :
    ∃ (m N : ℕ) (body : Fin m → Fin (conedTets hK).card) (pos : Fin N → E)
      (V : Fin m → Fin 4 → Fin N),
      Injective body ∧ Injective pos ∧ (∀ s, Injective (V s)) ∧
      (∀ s u, Set.range (V s) = Set.range (V u) → s = u) ∧
      (∀ s i, conedVertex hK hX (body s) i = some (pos (V s i))) ∧
      (∀ t, (∀ i, conedVertex hK hX t i ≠ none) → ∃ s, body s = t) ∧
      ∃ ψ : (⋃ s, (fun z : stdSimplex ℝ (Fin 4) => placeMap V s z) '' Set.univ :
          Set (Fin N → ℝ)) ≃ₜ K.space,
        ∀ x, (ψ x : E) = Fintype.linearCombination ℝ pos x.1 := by
  classical
  set hfam := isClosedFamily_conedTets hK hX
  let B := {t : Fin (conedTets hK).card // ∀ i, conedVertex hK hX t i ≠ none}
  let vs : Finset E := (topFaces hK 3).biUnion id
  let body : Fin (Fintype.card B) → Fin (conedTets hK).card := fun s =>
    ((Fintype.equivFin B).symm s).1
  have hbody : ∀ s i, ∃ k, conedVertex hK hX (body s) i = some ((vs.equivFin.symm k : E)) := by
    intro s i
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (((Fintype.equivFin B).symm s).2 i)
    obtain ⟨q, hq, hsub⟩ := exists_superset_eraseNone (hfam.member_mem (body s))
    have hav : a ∈ vs := mem_biUnion.2 ⟨q, hq, hsub ((mem_realVertices hK hX).2 ⟨i, ha⟩)⟩
    exact ⟨vs.equivFin ⟨a, hav⟩, by rw [Equiv.symm_apply_apply]; exact ha⟩
  choose V hVk using hbody
  let pos : Fin vs.card → E := fun k => vs.equivFin.symm k
  have hpos : Injective pos := Subtype.val_injective.comp vs.equivFin.symm.injective
  have hV : ∀ s, Injective (V s) := fun s i j h =>
    conedVertex_injective hK hX (body s) (by rw [hVk s i, hVk s j, h])
  have hS : ∀ s, univ.image (pos ∘ V s) = realVertices hK hX (body s) := fun s => by
    ext a
    simp only [mem_image, mem_univ, true_and, comp_apply, mem_realVertices hK hX, hVk s,
      Option.some.injEq]
    rfl
  have hbinj : Injective body := fun s u h =>
    (Fintype.equivFin B).symm.injective (Subtype.ext h)
  have hfull : ∀ t, (∀ i, conedVertex hK hX t i ≠ none) → ∃ s, body s = t := fun t ht =>
    ⟨Fintype.equivFin B ⟨t, ht⟩, by simp [body]⟩
  have hset : ∀ s u, Set.range (V s) = Set.range (V u) → s = u := fun s u h => by
    refine hbinj (hfam.member_injective (ext fun o => ?_))
    have hmem : ∀ r, o ∈ hfam.member (body r) ↔ ∃ i, some (pos (V r i)) = o := fun r =>
      ⟨fun ho => by
        obtain ⟨i, hi⟩ := hfam.exists_vtx_eq ho
        exact ⟨i, (hVk r i).symm.trans hi⟩,
      fun ⟨i, hi⟩ => hi ▸ (hVk r i) ▸ hfam.vtx_mem (body r) i⟩
    rw [hmem, hmem]
    constructor <;> rintro ⟨i, rfl⟩
    · obtain ⟨j, hj⟩ : V s i ∈ Set.range (V u) := h ▸ ⟨i, rfl⟩
      exact ⟨j, by rw [hj]⟩
    · obtain ⟨j, hj⟩ : V u i ∈ Set.range (V s) := h.symm ▸ ⟨i, rfl⟩
      exact ⟨j, by rw [hj]⟩
  refine ⟨_, vs.card, body, pos, V, hbinj, hpos, hV, hset, hVk, hfull, ?_⟩
  set X : Set (Fin vs.card → ℝ) :=
    ⋃ s, (fun z : stdSimplex ℝ (Fin 4) => placeMap V s z) '' Set.univ
  have hX' : ∀ x ∈ X, ∃ s, ∃ z ∈ stdSimplex ℝ (Fin 4), placeMap V s z = x := fun x hx => by
    obtain ⟨s, z, -, hz⟩ := Set.mem_iUnion.1 hx
    exact ⟨s, z.1, z.2, hz⟩
  have hfaces : ∀ s, univ.image (pos ∘ V s) ∈ K.faces := fun s =>
    hS s ▸ realVertices_mem_faces hK hX (body s)
  let L := Fintype.linearCombination ℝ pos
  have hmaps : ∀ x ∈ X, L x ∈ K.space := fun x hx => by
    obtain ⟨s, z, hz, rfl⟩ := hX' x hx
    refine K.convexHull_subset_space (hfaces s) ?_
    rw [linearCombination_placeMap, Fintype.linearCombination_apply]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hz.1 i) hz.2 fun i _ =>
      subset_convexHull ℝ _ (mem_image_of_mem _ (mem_univ i))
  let G : X → K.space := fun x => ⟨L x, hmaps x x.2⟩
  have hG : Continuous G :=
    (L.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  have hbij : Bijective G := by
    refine ⟨fun x y hxy => Subtype.ext ?_, fun ⟨p, hp⟩ => ?_⟩
    · obtain ⟨s, z, hz, hx⟩ := hX' x.1 x.2
      obtain ⟨u, w, hw, hy⟩ := hX' y.1 y.2
      rw [← hx, ← hy]
      refine placeMap_eq_of_linearCombination hV hpos hfaces hz hw ?_
      rw [← linearCombination_placeMap, ← linearCombination_placeMap, hx, hy]
      exact congrArg Subtype.val hxy
    · obtain ⟨r, hr, hpr⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hp
      obtain ⟨q, hq, hrq⟩ := exists_topFace_superset hK hX hr
      obtain ⟨t, ht⟩ := hfam.exists_member_eq (mem_coneFamily.2 (.inl ⟨q, hq, rfl⟩))
      obtain ⟨s, rfl⟩ := hfull t fun i hi => by
        have := hfam.vtx_mem t i
        rw [show hfam.vtx t i = none from hi, ht] at this
        simp at this
      have hsub : r ⊆ univ.image (pos ∘ V s) := fun a ha => by
        rw [hS, realVertices, ht]
        simpa using hrq ha
      obtain ⟨w, hw0, hw1, hw2⟩ := Finset.mem_convexHull'.1
        (convexHull_mono (coe_subset.2 hsub) hpr)
      have hi : Injective (pos ∘ V s) := hpos.comp (hV s)
      rw [sum_image fun a _ b _ e => hi e] at hw1 hw2
      let z : stdSimplex ℝ (Fin 4) := ⟨fun b => w (pos (V s b)),
        fun b => hw0 _ (mem_image_of_mem _ (mem_univ b)), hw1⟩
      refine ⟨⟨placeMap V s z, Set.mem_iUnion.2 ⟨s, z, trivial, rfl⟩⟩, Subtype.ext ?_⟩
      show L (placeMap V s z) = p
      rw [linearCombination_placeMap, Fintype.linearCombination_apply, ← hw2]
      rfl
  have : CompactSpace X := isCompact_iff_compactSpace.1 (isCompact_iUnion fun s =>
    isCompact_univ.image ((placeMap V s).continuous_of_finiteDimensional.comp
      continuous_subtype_val))
  exact ⟨(isHomeomorph_iff_continuous_bijective.2 ⟨hG, hbij⟩).homeomorph G, fun x => rfl⟩

/-- A gluing of labelled tetrahedra glues two of them across a face with the corners of one label:
the corners agree with those of another gluing that keeps the labels. -/
theorem vertexMap_eq_of_fold {τ σ : Type} {N : ℕ} {V : σ → Fin 4 → Fin N} {g : TetrahedralGluing τ}
    {X : Type*} (fold : g.space → X) (val : X → Fin N → ℝ) {t t' : τ} {s s' : σ} {a : Fin 4}
    (ht : ∀ z, val (fold (Quot.mk g.Glued ⟨t, z⟩)) = placeMap V s z)
    (ht' : ∀ z, val (fold (Quot.mk g.Glued ⟨t', z⟩)) = placeMap V s' z)
    (hpart : (g.partner (t, a)).1 = t') (hs' : Injective (V s')) {π : Equiv.Perm (Fin 4)}
    (hπ : ∀ b, b ≠ a → V s' (π b) = V s b) :
    g.vertexMap (t, a) = π ∧ g.partner (t, a) = (t', π a) := by
  have key : ∀ b, b ≠ a → g.vertexMap (t, a) b = π b := fun b hb => hs' (by
    rw [hπ b hb]
    let e : stdSimplex ℝ (Fin 4) := ⟨Pi.single b 1, single_mem_stdSimplex ℝ b⟩
    have hza : (e : Fin 4 → ℝ) a = 0 := Pi.single_eq_of_ne hb.symm _
    have h1 := congrArg (fun x => val (fold x))
      (NormalSurfaces.Haken.mk_gluedPoint (g := g) (f := (t, a)) hza)
    simp only [NormalSurfaces.Haken.gluedPoint, hpart, ht, ht'] at h1
    have h2 := congrFun h1 (V s' (g.vertexMap (t, a) b))
    have hsingle : placeMap V s (Pi.single b 1) = Pi.single (V s b) 1 := by
      funext k
      simp [placeMap, LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply, ite_apply]
    rw [placeMap_apply_label hs', show (e : Fin 4 → ℝ) = Pi.single b 1 from rfl, hsingle] at h2
    by_contra hne
    simp [e, hne] at h2)
  have hall : g.vertexMap (t, a) = π := Equiv.ext fun b => by
    rcases eq_or_ne b a with rfl | hb
    · obtain ⟨c, hc⟩ := (g.vertexMap (t, b)).surjective (π b)
      rcases eq_or_ne c b with rfl | hcb
      · exact hc
      · exact absurd (π.injective ((key c hcb).symm.trans hc)) hcb
    · exact key b hb
  exact ⟨hall, Prod.ext hpart ((g.vertexMap_self (t, a)).symm.trans (congrArg (· a) hall))⟩

end LowDimensionalTopology.Tower
