/-
The 2-skeleton of the 4-simplex as a simple polyhedron, and a triangulation of the vertex model.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Lemmas.Topology.PiecewiseLinear.SimpleModels
import Canon.Lemmas.Topology.SpineModels.Realisation

/-!
# The 2-skeleton of the 4-simplex

* `SpineModel.exists_weights`: the cone on the edges of a tetrahedron is the image of a complex,
  the weights of its points depending piecewise linearly on them.
* `SimplexSkeleton.skeleton`: the weights on five labels with at most three nonzero.
* `SimplexSkeleton.kind_skeleton`: its points are of the kinds of the three models.
-/

noncomputable section

namespace SpineModel

open Set Geometry Geometry.SimplicialComplex

/-- The abstract cone over the edges of a tetrahedron; `none` is the apex. -/
def coneEdges : PreAbstractSimplicialComplex (Option (Fin 4)) where
  faces := {s | s.Nonempty ∧ (s.erase none).card ≤ 2}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, (Finset.card_le_card (Finset.erase_subset_erase none hts)).trans hs.2⟩⟩

/-- The map of weights to the cone: the weights on the corners are read as coefficients. -/
def weightMap : (Option (Fin 4) →₀ ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Finsupp.linearCombination ℝ fun o => o.elim 0 tetrahedronCorner

/-- The value of the map of weights. -/
theorem weightMap_apply (y : Option (Fin 4) →₀ ℝ) :
    weightMap y = ∑ i : Fin 4, y (some i) • tetrahedronCorner i := by
  rw [weightMap, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  · simp [Fintype.sum_option]
  · exact fun o => zero_smul ℝ _

/-- The map of weights is injective on the cone. -/
theorem injOn_weightMap : InjOn weightMap (onFinsupp (𝕜 := ℝ) coneEdges).space := by
  intro y hy z hz h
  obtain ⟨y0, y1, -, hys⟩ := (mem_space_onFinsupp_iff_support _ y).1 hy
  obtain ⟨z0, z1, -, hzs⟩ := (mem_space_onFinsupp_iff_support _ z).1 hz
  have two : ∀ w : Option (Fin 4) →₀ ℝ, (w.support.erase none).card ≤ 2 →
      ∃ p q : Fin 4, p ≠ q ∧ w (some p) = 0 ∧ w (some q) = 0 := by
    intro w hw
    have hc : 2 ≤ (Finset.univ.filter fun i : Fin 4 => w (some i) = 0).card := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
        fun i : Fin 4 => w (some i) = 0
      have hne : (Finset.univ.filter fun i : Fin 4 => ¬w (some i) = 0).card ≤ 2 := by
        refine le_trans ?_ hw
        refine Finset.card_le_card_of_injOn some (fun i hi => ?_) (Option.some_injective _).injOn
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi
        simpa using hi
      simp only [Finset.card_univ, Fintype.card_fin] at hsplit
      omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega :
      1 < (Finset.univ.filter fun i : Fin 4 => w (some i) = 0).card)
    exact ⟨p, q, hpq, (Finset.mem_filter.1 hp).2, (Finset.mem_filter.1 hq).2⟩
  obtain ⟨p, -, -, hp, -⟩ := two y hys
  obtain ⟨q, -, -, hq, -⟩ := two z hzs
  rw [weightMap_apply, weightMap_apply] at h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp [Fin.sum_univ_four, tetrahedronCorner] at e0 e1 e2
  -- the differences of the weights of two corners agree, so the weights do
  have hd : ∀ i, y (some i) - z (some i) = y (some 0) - z (some 0) := by
    intro i; fin_cases i <;> simp <;> linarith
  have h0 : y (some 0) - z (some 0) = 0 := by
    have a := hd p
    have b := hd q
    linarith [y0 (some q), z0 (some p)]
  ext o
  cases o with
  | none =>
    have ey : y none + ∑ i, y (some i) = 1 :=
      (Fintype.sum_option _).symm.trans (sum_eq_one_of_mem_space_onFinsupp hy).2
    have ez : z none + ∑ i, z (some i) = 1 :=
      (Fintype.sum_option _).symm.trans (sum_eq_one_of_mem_space_onFinsupp hz).2
    have : ∀ i, y (some i) = z (some i) := fun i => by linarith [hd i]
    simp only [this] at ey
    linarith
  | some i => linarith [hd i]

/-- The triangulated cone. -/
def coneComplex : SimplicialComplex ℝ (Fin 3 → ℝ) :=
  (onFinsupp (𝕜 := ℝ) coneEdges).imageOfInjOn weightMap injOn_weightMap

/-- The polyhedron of the triangulated cone is the vertex model. -/
theorem space_coneComplex : coneComplex.space = vertexCone := by
  rw [coneComplex, space_imageOfInjOn]
  ext x
  simp only [vertexCone, mem_iUnion, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs, h0, h1, hz⟩ := (mem_space_onFinsupp _ y).1 hy
    obtain ⟨i, j, hij, hsub⟩ : ∃ i j, i ≠ j ∧ s ⊆ {none, some i, some j} :=
      (by decide : ∀ s : Finset (Option (Fin 4)), (s.erase none).card ≤ 2 →
        ∃ i j, i ≠ j ∧ s ⊆ {none, some i, some j}) s hs.2
    refine ⟨i, j, hij, ?_⟩
    have hval : weightMap y = ∑ o ∈ ({none, some i, some j} : Finset _),
        y o • (Option.elim o 0 tetrahedronCorner) := by
      rw [weightMap_apply]
      refine (Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ _) fun o _ ho => by
        rw [hz o fun h => ho (hsub h), zero_smul]).symm)
      rw [Fintype.sum_option]
      simp
    rw [hval]
    refine (convex_convexHull ℝ _).sum_mem (fun o _ => h0 o) ?_ fun o ho => ?_
    · rw [← Finset.sum_subset hsub fun o _ ho => hz o ho, h1]
    · refine subset_convexHull ℝ _ ?_
      rcases (by simpa using ho : o = none ∨ o = some i ∨ o = some j) with rfl | rfl | rfl <;> simp
  · rintro ⟨i, j, hij, hx⟩
    have hco : ({0, tetrahedronCorner i, tetrahedronCorner j} : Set (Fin 3 → ℝ)) =
        weightMap '' ↑(({none, some i, some j} : Finset _).image fun o => Finsupp.single o (1 : ℝ)) := by
      simp [image_insert_eq, weightMap]
    rw [hco, ← LinearMap.image_convexHull] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    refine ⟨y, ?_, hyx⟩
    have hf : ({none, some i, some j} : Finset _) ∈ coneEdges.faces := ⟨by simp, (by decide :
      ∀ i j : Fin 4, (({none, some i, some j} : Finset (Option (Fin 4))).erase none).card ≤ 2) i j⟩
    exact convexHull_subset_space ((image_single_mem_faces_onFinsupp coneEdges _).2 hf) hy

/-- The weights of the points of the vertex model: a left inverse of the map of weights that is
affine on the triangles of the cone. -/
theorem exists_weights : ∃ Λ : (Fin 3 → ℝ) → Option (Fin 4) → ℝ,
    (∀ x ∈ vertexCone, (∀ o, 0 ≤ Λ x o) ∧ ∑ o, Λ x o = 1 ∧
      ∑ i : Fin 4, Λ x (some i) • tetrahedronCorner i = x ∧
      ∃ i j : Fin 4, ∀ k, k ≠ i → k ≠ j → Λ x (some k) = 0) ∧
    (∀ y : Option (Fin 4) → ℝ, (∀ o, 0 ≤ y o) → ∑ o, y o = 1 →
      (∃ i j : Fin 4, ∀ k, k ≠ i → k ≠ j → y (some k) = 0) →
      ∑ i : Fin 4, y (some i) • tetrahedronCorner i ∈ vertexCone ∧
      Λ (∑ i : Fin 4, y (some i) • tetrahedronCorner i) = y) ∧
    coneComplex.faces.Finite ∧
    ∀ σ ∈ coneComplex.faces, ∃ g : (Fin 3 → ℝ) →ᵃ[ℝ] (Option (Fin 4) → ℝ),
      EqOn Λ g (convexHull ℝ (σ : Set (Fin 3 → ℝ))) := by
  classical
  set S := (onFinsupp (𝕜 := ℝ) coneEdges).space with hS
  let inv := Function.invFunOn weightMap S
  refine ⟨fun x => ⇑(inv x), fun x hx => ?_, fun y h0 h1 h2 => ?_, ?_, fun σ hσ => ?_⟩
  · rw [← space_coneComplex, coneComplex, space_imageOfInjOn] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have he : inv (weightMap y) = y := injOn_weightMap.leftInvOn_invFunOn hy
    obtain ⟨s, hs, h0, h1, hz⟩ := (mem_space_onFinsupp _ y).1 hy
    obtain ⟨i, j, -, hsub⟩ : ∃ i j, i ≠ j ∧ s ⊆ {none, some i, some j} :=
      (by decide : ∀ s : Finset (Option (Fin 4)), (s.erase none).card ≤ 2 →
        ∃ i j, i ≠ j ∧ s ⊆ {none, some i, some j}) s hs.2
    simp only [he]
    refine ⟨h0, ?_, (weightMap_apply y).symm, i, j, fun k hki hkj => hz _ fun h => ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ s) fun o _ ho => hz o ho, h1]
    · simpa [hki, hkj] using hsub h
  · obtain ⟨i, j, hij⟩ := h2
    let z : Option (Fin 4) →₀ ℝ := Finsupp.equivFunOnFinite.symm y
    have hz : z ∈ S := (mem_space_onFinsupp _ z).2 ⟨{none, some i, some j}, ⟨by simp,
      (by decide : ∀ i j : Fin 4,
        (({none, some i, some j} : Finset (Option (Fin 4))).erase none).card ≤ 2) i j⟩, h0, ?_,
      fun o ho => ?_⟩
    · have hv : weightMap z = ∑ i : Fin 4, y (some i) • tetrahedronCorner i := by
        rw [weightMap_apply]; rfl
      refine ⟨?_, ?_⟩
      · rw [← hv, ← space_coneComplex, coneComplex, space_imageOfInjOn]
        exact mem_image_of_mem _ hz
      · rw [← hv]
        show ⇑(inv (weightMap z)) = y
        rw [show inv (weightMap z) = z from injOn_weightMap.leftInvOn_invFunOn hz]
        rfl
    · refine (Finset.sum_subset (Finset.subset_univ _) fun o _ ho => ?_).trans h1
      cases o with
      | none => simp at ho
      | some k =>
        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, not_or] at ho
        exact hij k ho.2.1 ho.2.2
    · cases o with
      | none => simp at ho
      | some k =>
        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, not_or] at ho
        exact hij k ho.2.1 ho.2.2
  · exact finite_faces_imageOfInjOn _ _ _ (finite_faces_onFinsupp _)
  · obtain ⟨t, ht, rfl⟩ := (mem_faces_imageOfInjOn _ _ _).1 hσ
    obtain ⟨g, hg⟩ := (convex_convexHull ℝ (t : Set _)).exists_affineMap_leftInverse_of_injOn
      weightMap (injOn_weightMap.mono (convexHull_subset_space ht))
    refine ⟨(Finsupp.lcoeFun : (Option (Fin 4) →₀ ℝ) →ₗ[ℝ] _).toAffineMap.comp g, fun x hx => ?_⟩
    rw [Finset.coe_image, ← LinearMap.image_convexHull] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have he : inv (weightMap y) = y :=
      injOn_weightMap.leftInvOn_invFunOn (convexHull_subset_space ht hy)
    simp [he, hg y hy]

end SpineModel

namespace SimplexSkeleton

open Set Geometry Geometry.SimplicialComplex SpineModel

/-- The 2-skeleton of the 4-simplex: weights on five labels, at most three of them nonzero. -/
def skeleton : Set (Fin 5 → ℝ) :=
  {z | (∀ m, 0 ≤ z m) ∧ ∑ m, z m = 1 ∧
    ∃ a b c : Fin 5, ∀ m, m ≠ a → m ≠ b → m ≠ c → z m = 0}

open Topology

/-- The abstract 2-skeleton. -/
def skeletonFaces : PreAbstractSimplicialComplex (Fin 5) where
  faces := {s | s.Nonempty ∧ s.card ≤ 3}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, (Finset.card_le_card hts).trans hs.2⟩⟩

/-- The 2-skeleton is a compact polyhedron. -/
theorem isCompactPolyhedron_skeleton : IsCompactPolyhedron skeleton := by
  refine ⟨SpineModels.realise skeletonFaces, SpineModels.finite_faces_realise _, ?_⟩
  ext z
  rw [SpineModels.mem_space_realise_iff]
  constructor
  · rintro ⟨h0, h1, -, hc⟩
    obtain ⟨a, b, c, habc⟩ := (by decide : ∀ s : Finset (Fin 5), s.card ≤ 3 →
      ∃ a b c : Fin 5, ∀ m, m ≠ a → m ≠ b → m ≠ c → m ∉ s) _ hc
    exact ⟨h0, h1, a, b, c, fun m ha hb hc => by simpa using habc m ha hb hc⟩
  · rintro ⟨h0, h1, a, b, c, habc⟩
    refine ⟨h0, h1, ?_, le_trans (Finset.card_le_card (t := {a, b, c}) fun m hm => ?_)
      Finset.card_le_three⟩
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      rw [Finset.sum_eq_zero fun m hm => not_not.1 (h hm)] at h1
      exact zero_ne_one h1
    · by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact (Finset.mem_filter.1 hm).2 (habc m h.1 h.2.1 h.2.2)

/-- Neighbourhoods of a point of the skeleton, by coordinates. -/
theorem mem_nhdsWithin_skeleton {z : Fin 5 → ℝ} {Y : Set (Fin 5 → ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ w ∈ skeleton, (∀ m, |w m - z m| < δ) → w ∈ Y) : Y ∈ 𝓝[skeleton] z := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ),
    self_mem_nhdsWithin] with w hw hwX
  refine h w hwX fun m => ?_
  rw [← Real.dist_eq]
  exact lt_of_le_of_lt (dist_le_pi_dist w z m) hw

/-- A vertex of the skeleton is of the vertex kind. -/
theorem kind_vertex (i : Fin 5) : IsPLPointOfKind skeleton vertexCone (Pi.single i (1 : ℝ)) := by
  obtain ⟨Λ, hΛ, hinv, hfin, haff⟩ := exists_weights
  let f : (Fin 3 → ℝ) → Fin 5 → ℝ := fun x => Fin.insertNth i
    (1 - 1 / 2 * ∑ l : Fin 4, Λ x (some l)) fun l => 1 / 2 * Λ x (some l)
  have fi : ∀ x, f x i = 1 - 1 / 2 * ∑ l : Fin 4, Λ x (some l) := fun x =>
    Fin.insertNth_apply_same (α := fun _ => ℝ) i _ _
  have fl : ∀ x l, f x (i.succAbove l) = 1 / 2 * Λ x (some l) := fun x l =>
    Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i _ _ l
  have hle : ∀ x ∈ vertexCone, ∑ l : Fin 4, Λ x (some l) ≤ 1 := fun x hx => by
    linarith [(hΛ x hx).2.1, (hΛ x hx).1 none,
      Fintype.sum_option (fun o => Λ x o)]
  refine ⟨f, isPLEmbeddingOn_of_cells coneComplex hfin space_coneComplex ?_ fun σ hσ => ?_,
    ?_, ?_, ?_⟩
  · intro x hx y hy h
    have e : ∀ l : Fin 4, Λ x (some l) = Λ y (some l) := fun l => by
      have := congrFun h (i.succAbove l)
      rw [fl, fl] at this
      linarith
    rw [← (hΛ x hx).2.2.1, ← (hΛ y hy).2.2.1]
    exact Finset.sum_congr rfl fun l _ => by rw [e l]
  · obtain ⟨g, hg⟩ := haff σ hσ
    let L : (Option (Fin 4) → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) := LinearMap.pi
      (Fin.insertNth (α := fun _ => (Option (Fin 4) → ℝ) →ₗ[ℝ] ℝ) i
        ((-(1 / 2) : ℝ) • ∑ l : Fin 4, LinearMap.proj (some l))
        fun l => (1 / 2 : ℝ) • LinearMap.proj (some l))
    refine ⟨(L.toAffineMap + AffineMap.const ℝ (Option (Fin 4) → ℝ)
      (Pi.single i (1 : ℝ) : Fin 5 → ℝ)).comp g, fun x hx => ?_⟩
    funext m
    induction m using Fin.succAboveCases i with
    | x => simp [fi, L, hg hx]; ring
    | p l => simp [fl, L, hg hx, (Fin.succAbove_ne i l)]
  · have h := (hinv (fun o => if o = none then 1 else 0) (fun o => by split_ifs <;> norm_num)
      (by simp) ⟨0, 0, fun k _ _ => by simp⟩).2
    simp at h
    funext m
    induction m using Fin.succAboveCases i with
    | x => simp [fi, h]
    | p l => simp [fl, h, (Fin.succAbove_ne i l)]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, q, hpq⟩ := (hΛ x hx).2.2.2
    refine ⟨fun m => ?_, ?_, i, i.succAbove p, i.succAbove q, fun m => ?_⟩
    · induction m using Fin.succAboveCases i with
      | x => rw [fi]; linarith [hle x hx]
      | p l => rw [fl]; linarith [(hΛ x hx).1 (some l)]
    · rw [Fin.sum_univ_succAbove _ i, fi]
      simp only [fl, ← Finset.mul_sum]
      ring
    · induction m using Fin.succAboveCases i with
      | x => exact fun h => absurd rfl h
      | p l =>
        intro _ hp hq
        rw [fl, hpq l (fun h => hp (h ▸ rfl)) (fun h => hq (h ▸ rfl)), mul_zero]
  · refine mem_nhdsWithin_skeleton (δ := 1 / 2) (by norm_num) fun w hw hwz => ?_
    have hwi : 1 / 2 < w i := by
      have := abs_lt.1 (hwz i)
      simp at this
      linarith
    have hs := hw.2.1
    rw [Fin.sum_univ_succAbove _ i] at hs
    let y : Option (Fin 4) → ℝ := fun o =>
      o.elim (1 - 2 * ∑ l : Fin 4, w (i.succAbove l)) fun l => 2 * w (i.succAbove l)
    have hy : ∃ p q : Fin 4, ∀ k, k ≠ p → k ≠ q → y (some k) = 0 := by
      obtain ⟨a, b, c, habc⟩ := hw.2.2
      obtain ⟨p, q, hpq⟩ := (by decide : ∀ i a b c : Fin 5, i = a ∨ i = b ∨ i = c →
        ∃ p q : Fin 4, ∀ k, k ≠ p → k ≠ q →
          i.succAbove k ≠ a ∧ i.succAbove k ≠ b ∧ i.succAbove k ≠ c) i a b c (by
            by_contra! h
            linarith [habc i h.1 h.2.1 h.2.2])
      exact ⟨p, q, fun k hp hq => by
        simp [y, habc _ (hpq k hp hq).1 (hpq k hp hq).2.1 (hpq k hp hq).2.2]⟩
    obtain ⟨hmem, hval⟩ := hinv y (fun o => by
      cases o with
      | none => simp only [y, Option.elim]; linarith
      | some l => exact mul_nonneg zero_le_two (hw.1 _))
      (by simp [y, Fintype.sum_option, Finset.mul_sum]) hy
    refine ⟨_, hmem, ?_⟩
    funext m
    induction m using Fin.succAboveCases i with
    | x => rw [fi, hval]; simp [y, ← Finset.mul_sum]; linarith
    | p l => rw [fl, hval]; simp [y]

/-- An inner point of an edge of the skeleton is of the triple line kind. -/
theorem kind_edge {z : Fin 5 → ℝ} {i j : Fin 5} (hij : i ≠ j) (hi : 0 < z i) (hj : 0 < z j)
    (hz : z i + z j = 1) (hrest : ∀ m, m ≠ i → m ≠ j → z m = 0) :
    IsPLPointOfKind skeleton tripleLine z := by
  classical
  set K := ((Finset.univ : Finset (Fin 5)).erase i).erase j with hK
  have hcardK : K.card = 3 := by
    rw [hK, Finset.card_erase_of_mem (by simp [hij.symm]), Finset.card_erase_of_mem (by simp)]
    simp
  let k : Fin 3 → Fin 5 := K.orderEmbOfFin hcardK
  have hki : Function.Injective k := (K.orderEmbOfFin hcardK).injective
  have hk : ∀ l, k l ≠ i ∧ k l ≠ j := fun l => by
    have := K.orderEmbOfFin_mem hcardK l
    simp only [hK, Finset.mem_erase] at this
    exact ⟨this.2.1, this.1⟩
  have hcov : ∀ m, m ≠ i → m ≠ j → ∃ l, k l = m := fun m h h' => by
    have hm : m ∈ (K : Set (Fin 5)) := by simp [hK, h, h']
    rwa [← K.range_orderEmbOfFin hcardK] at hm
  set ε := min (z i) (z j) / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hεi : 2 * ε ≤ z i := by rw [hε]; linarith [min_le_left (z i) (z j)]
  have hεj : 2 * ε ≤ z j := by rw [hε]; linarith [min_le_right (z i) (z j)]
  let d : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x => ![max (x 1) 0, max (x 2) 0, max (-(x 1)) 0]
  let f : (Fin 3 → ℝ) → Fin 5 → ℝ := fun x => z + (ε * x 0) • (Pi.single i 1 - Pi.single j 1) +
    ∑ l, (ε * d x l) • (Pi.single (k l) 1 - (1 / 2 : ℝ) • (Pi.single i 1 + Pi.single j 1))
  have fi : ∀ x, f x i = z i + ε * x 0 - ε / 2 * ∑ l, d x l := fun x => by
    simp [f, hij, fun l => (hk l).1.symm, Finset.mul_sum]
    simp [Fin.sum_univ_three]; ring
  have fj : ∀ x, f x j = z j - ε * x 0 - ε / 2 * ∑ l, d x l := fun x => by
    simp [f, hij.symm, fun l => (hk l).2.symm, Finset.mul_sum]
    simp [Fin.sum_univ_three]; ring
  have fk : ∀ x l, f x (k l) = ε * d x l := fun x l => by
    have e : ∀ l', (Pi.single (k l') (1 : ℝ) : Fin 5 → ℝ) (k l) = if l' = l then 1 else 0 := by
      intro l'
      rcases eq_or_ne l' l with rfl | h
      · simp
      · simp [h, hki.ne h.symm]
    simp [f, (hk l).1, (hk l).2, e, hrest _ (hk l).1 (hk l).2]
  have hdval : ∀ (t s : ℝ) (w : Fin 3), 0 ≤ s → d (t • ![1, 0, 0] + s • wingEnd w) w = s ∧
      ∀ l, l ≠ w → d (t • ![1, 0, 0] + s • wingEnd w) l = 0 := by
    intro t s w hs
    refine ⟨?_, fun l hl => ?_⟩
    · fin_cases w <;> simp [d, wingEnd, hs]
    · fin_cases w <;> fin_cases l <;> simp_all [d, wingEnd]
  have hd : ∀ x ∈ tripleLine, ∃ (t : ℝ) (w : Fin 3) (s : ℝ), |t| ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧ x 0 = t ∧
      x = t • ![1, 0, 0] + s • wingEnd w ∧ d x w = s ∧ ∀ l, l ≠ w → d x l = 0 := by
    rintro _ ⟨t, w, s, ht, hs0, hs1, rfl⟩
    exact ⟨t, w, s, ht, hs0, hs1, by fin_cases w <;> simp [wingEnd], rfl, hdval t s w hs0⟩
  have hsum : ∀ x ∈ tripleLine, 0 ≤ ∑ l, d x l ∧ ∑ l, d x l ≤ 1 := fun x hx => by
    obtain ⟨t, w, s, -, hs0, hs1, -, -, hw, hl⟩ := hd x hx
    rw [Finset.sum_eq_single w (fun l _ h => hl l h) (by simp), hw]
    exact ⟨hs0, hs1⟩
  let l1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  let l2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
  obtain ⟨T, hT, hsp, hsign⟩ : ∃ T : SimplicialComplex ℝ (Fin 3 → ℝ), T.faces.Finite ∧
      T.space = tripleLine ∧ ∀ σ ∈ T.faces, ∀ ℓ ∈ ({l1.toAffineMap, l2.toAffineMap} : Set _),
        (∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)), 0 ≤ ℓ x) ∨
          (∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)), ℓ x ≤ 0) := by
    obtain ⟨T, hT, hsp⟩ := isCompactPolyhedron_wings.1
    obtain ⟨T', hT', hsp', -, hsign⟩ := exists_subdivision_sign_of_finite T hT
      (toFinite ({l1.toAffineMap, l2.toAffineMap} : Set _))
    exact ⟨T', hT', hsp'.trans hsp, hsign⟩
  refine ⟨f, isPLEmbeddingOn_of_cells T hT hsp ?_ fun σ hσ => ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    obtain ⟨t, w, s, -, hs0, -, hx0, rfl, hw, hl⟩ := hd x hx
    obtain ⟨t', w', s', -, hs0', -, hy0, rfl, hw', hl'⟩ := hd y hy
    have e : ∀ l, d (t • ![1, 0, 0] + s • wingEnd w) l = d (t' • ![1, 0, 0] + s' • wingEnd w') l :=
      fun l => by
        have := congrFun h (k l)
        rw [fk, fk] at this
        exact mul_left_cancel₀ hε0.ne' this
    have ht : t = t' := by
      have := congrFun h i
      rw [fi, fi, Finset.sum_congr rfl fun l _ => e l, hx0, hy0] at this
      exact mul_left_cancel₀ hε0.ne' (by linarith)
    rw [ht]
    congr 1
    rcases eq_or_ne w w' with rfl | hne
    · rw [← hw, ← hw', e w]
    · have a := e w
      rw [hw, hl' w hne] at a
      have b := e w'
      rw [hw', hl w' hne.symm] at b
      simp [a, ← b]
  · obtain ⟨a, ha⟩ : ∃ g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)),
        max (x 1) 0 = g x ∧ max (-(x 1)) 0 = (g - l1) x :=
      (hsign σ hσ _ (Or.inl rfl)).elim (fun h => ⟨l1, fun x hx => by
        have : 0 ≤ x 1 := h x hx
        simp [l1, this]⟩) fun h => ⟨0, fun x hx => by
        have : x 1 ≤ 0 := h x hx
        simp [l1, this]⟩
    obtain ⟨b, hb⟩ : ∃ g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)),
        max (x 2) 0 = g x :=
      (hsign σ hσ _ (Or.inr rfl)).elim (fun h => ⟨l2, fun x hx => by
        have : 0 ≤ x 2 := h x hx
        simp [l2, this]⟩) fun h => ⟨0, fun x hx => by
        have : x 2 ≤ 0 := h x hx
        simp [this]⟩
    let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
      (ε • LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight
          (Pi.single i (1 : ℝ) - Pi.single j 1 : Fin 5 → ℝ) +
        ∑ l, (ε • ![a, b, a - l1] l).smulRight
          (Pi.single (k l) (1 : ℝ) - (1 / 2 : ℝ) • (Pi.single i 1 + Pi.single j 1) : Fin 5 → ℝ)
    refine ⟨L.toAffineMap + AffineMap.const ℝ _ z, fun x hx => ?_⟩
    have e : ∀ l, d x l = ![a, b, a - l1] l x := fun l => by
      fin_cases l
      exacts [(ha x hx).1, hb x hx, (ha x hx).2]
    simp only [f, L, e, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
      LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      LinearMap.sum_apply, AffineMap.const_apply, smul_eq_mul]
    abel
  · simp [f, d, Fin.sum_univ_three]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, w, s, ht, hs0, hs1, hx0, -, hw, hl⟩ := hd x hx
    have hS := hsum x hx
    have ht' := abs_le.1 ht
    refine ⟨fun m => ?_, ?_, i, j, k w, fun m hmi hmj hmw => ?_⟩
    · rcases eq_or_ne m i with rfl | hmi
      · rw [fi]; nlinarith
      rcases eq_or_ne m j with rfl | hmj
      · rw [fj]; nlinarith
      obtain ⟨l, rfl⟩ := hcov m hmi hmj
      rw [fk]
      refine mul_nonneg hε0.le ?_
      rcases eq_or_ne l w with rfl | h
      · rw [hw]; exact hs0
      · rw [hl l h]
    · rw [← Finset.sum_subset (s₁ := {i, j, k w}) (Finset.subset_univ _) fun m _ hm => ?_]
      · rw [Finset.sum_insert (by simp [hij, (hk w).1.symm]),
          Finset.sum_pair (hk w).2.symm, fi, fj, fk, hw,
          Finset.sum_eq_single w (fun l _ h => hl l h) (by simp), hw]
        linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        obtain ⟨l, rfl⟩ := hcov m hm.1 hm.2.1
        rw [fk, hl l fun h => hm.2.2 (h ▸ rfl), mul_zero]
    · obtain ⟨l, rfl⟩ := hcov m hmi hmj
      rw [fk, hl l fun h => hmw (h ▸ rfl), mul_zero]
  · refine mem_nhdsWithin_skeleton (δ := ε / 4) (by positivity) fun w hw hwz => ?_
    have hwi : 0 < w i := by linarith [(abs_lt.1 (hwz i)).1]
    have hwj : 0 < w j := by linarith [(abs_lt.1 (hwz j)).1]
    obtain ⟨q, hq⟩ : ∃ q, ∀ l, l ≠ q → w (k l) = 0 := by
      obtain ⟨a, b, c, habc⟩ := hw.2.2
      by_contra! hcon
      obtain ⟨l, -, hl⟩ := hcon 0
      obtain ⟨l', hl'l, hl'⟩ := hcon l
      have hsub : ({i, j, k l, k l'} : Finset (Fin 5)) ⊆ {a, b, c} := by
        intro m hm
        by_contra h
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
        have h0 := habc m h.1 h.2.1 h.2.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        exacts [hwi.ne' h0, hwj.ne' h0, hl h0, hl' h0]
      have h4 : ({i, j, k l, k l'} : Finset (Fin 5)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, (hk l).1.symm, (hk l').1.symm]),
          Finset.card_insert_of_notMem (by simp [(hk l).2.symm, (hk l').2.symm]),
          Finset.card_pair (hki.ne hl'l.symm)]
      have := (Finset.card_le_card hsub).trans Finset.card_le_three
      omega
    have hwq := hw.1 (k q)
    have hdq := abs_lt.1 (hwz (k q))
    rw [hrest _ (hk q).1 (hk q).2] at hdq
    set t := (w i - z i + w (k q) / 2) / ε with ht
    set x : Fin 3 → ℝ := t • ![1, 0, 0] + (w (k q) / ε) • wingEnd q with hx
    have hxm : x ∈ tripleLine := by
      refine ⟨t, q, _, ?_, div_nonneg hwq hε0.le, (div_le_one hε0).2 (by linarith), rfl⟩
      have := abs_lt.1 (hwz i)
      rw [ht, abs_div, abs_of_pos hε0, div_le_one hε0, abs_le]
      constructor <;> linarith
    have hdx : d x q = w (k q) / ε ∧ ∀ l, l ≠ q → d x l = 0 :=
      hdval t _ q (div_nonneg hwq hε0.le)
    have hdsum : ∑ l, d x l = w (k q) / ε := by
      rw [Finset.sum_eq_single q (fun l _ h => hdx.2 l h) (by simp), hdx.1]
    have hx0 : x 0 = t := by rw [hx]; fin_cases q <;> simp [wingEnd]
    refine ⟨x, hxm, ?_⟩
    funext m
    rcases eq_or_ne m i with rfl | hmi
    · rw [fi, hdsum, hx0, ht]; field_simp; ring
    rcases eq_or_ne m j with rfl | hmj
    · rw [fj, hdsum, hx0, ht]
      have hsw : w i + w m + w (k q) = 1 := by
        have e : ∑ l, w l = w i + w m + w (k q) := by
          rw [← Finset.sum_subset (s₁ := {i, m, k q}) (Finset.subset_univ _) fun l _ hl => ?_]
          · rw [Finset.sum_insert (by simp [hij, (hk q).1.symm]),
              Finset.sum_insert (by simp [(hk q).2.symm]), Finset.sum_singleton, add_assoc]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            obtain ⟨l', rfl⟩ := hcov l hl.1 hl.2.1
            exact hq l' fun h => hl.2.2 (h ▸ rfl)
        rw [← e]; exact hw.2.1
      field_simp
      linarith
    obtain ⟨l, rfl⟩ := hcov m hmi hmj
    rw [fk]
    rcases eq_or_ne l q with rfl | h
    · rw [hdx.1]; field_simp
    · rw [hdx.2 l h, mul_zero, hq l h]

/-- An inner point of a triangle of the skeleton is of the disc kind. -/
theorem kind_triangle {z : Fin 5 → ℝ} {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 0 < z i) (hj : 0 < z j) (hk : 0 < z k) (hz : z i + z j + z k = 1)
    (hrest : ∀ m, m ≠ i → m ≠ j → m ≠ k → z m = 0) : IsPLPointOfKind skeleton disc z := by
  classical
  set ε := min (z i) (min (z j) (z k)) / 3 with hε
  have hε0 : 0 < ε := by positivity
  have hεi : 3 * ε ≤ z i := by rw [hε]; linarith [min_le_left (z i) (min (z j) (z k))]
  have hεj : 3 * ε ≤ z j := by
    rw [hε]; linarith [min_le_right (z i) (min (z j) (z k)), min_le_left (z j) (z k)]
  have hεk : 3 * ε ≤ z k := by
    rw [hε]; linarith [min_le_right (z i) (min (z j) (z k)), min_le_right (z j) (z k)]
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    (ε • LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight
        (Pi.single i (1 : ℝ) - Pi.single k 1 : Fin 5 → ℝ) +
      (ε • LinearMap.proj 1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight
        (Pi.single j (1 : ℝ) - Pi.single k 1 : Fin 5 → ℝ)
  let A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 5 → ℝ) := L.toAffineMap + AffineMap.const ℝ _ z
  have ai : ∀ x, A x i = z i + ε * x 0 := fun x => by simp [A, L, hij, hik]; ring
  have aj : ∀ x, A x j = z j + ε * x 1 := fun x => by simp [A, L, hij.symm, hjk]; ring
  have ak : ∀ x, A x k = z k - ε * x 0 - ε * x 1 := fun x => by
    simp [A, L, hik.symm, hjk.symm]; ring
  have am : ∀ x m, m ≠ i → m ≠ j → m ≠ k → A x m = 0 := fun x m h1 h2 h3 => by
    simp [A, L, h1, h2, h3, hrest m h1 h2 h3]
  have hsum3 : ∀ w : Fin 5 → ℝ, (∀ m, m ≠ i → m ≠ j → m ≠ k → w m = 0) →
      ∑ m, w m = w i + w j + w k := fun w hw => by
    rw [← Finset.sum_subset (s₁ := {i, j, k}) (Finset.subset_univ _) fun l _ hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact hw l hl.1 hl.2.1 hl.2.2]
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
      Finset.sum_singleton, add_assoc]
  refine ⟨A, isPLEmbeddingOn_affine (disc_eq_Icc ▸ isCompactPolyhedron_Icc _ _) A ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    have e0 := congrFun h i
    have e1 := congrFun h j
    rw [ai, ai] at e0
    rw [aj, aj] at e1
    ext m
    fin_cases m
    · show x 0 = y 0
      exact mul_left_cancel₀ hε0.ne' (by linarith)
    · show x 1 = y 1
      exact mul_left_cancel₀ hε0.ne' (by linarith)
    · exact hx.1.trans hy.1.symm
  · simp [A, L]
  · rintro _ ⟨x, ⟨-, h0, h1⟩, rfl⟩
    rw [abs_le] at h0 h1
    refine ⟨fun m => ?_, ?_, i, j, k, am x⟩
    · rcases eq_or_ne m i with rfl | a
      · rw [ai]; nlinarith
      rcases eq_or_ne m j with rfl | b
      · rw [aj]; nlinarith
      rcases eq_or_ne m k with rfl | c
      · rw [ak]; nlinarith
      · rw [am x m a b c]
    · rw [hsum3 _ (am x), ai, aj, ak]; linarith
  · refine mem_nhdsWithin_skeleton hε0 fun w hw hwz => ?_
    have pi' := abs_lt.1 (hwz i)
    have pj := abs_lt.1 (hwz j)
    have pk := abs_lt.1 (hwz k)
    have hw0 : ∀ m, m ≠ i → m ≠ j → m ≠ k → w m = 0 := by
      obtain ⟨a, b, c, habc⟩ := hw.2.2
      intro m h1 h2 h3
      have hsub : ({i, j, k} : Finset (Fin 5)) ⊆ {a, b, c} := by
        intro l hl
        by_contra h
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
        have h0 := habc l h.1 h.2.1 h.2.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> linarith
      have heq := Finset.eq_of_subset_of_card_le hsub (Finset.card_le_three.trans
        (by rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]))
      refine habc m (fun h => ?_) (fun h => ?_) fun h => ?_
      all_goals
        have hm : m ∈ ({i, j, k} : Finset (Fin 5)) := heq ▸ by simp [h]
        simp [h1, h2, h3] at hm
    refine ⟨![(w i - z i) / ε, (w j - z j) / ε, 0], ⟨by simp, ?_, ?_⟩, ?_⟩
    · simpa [abs_div, abs_of_pos hε0, div_le_one hε0] using (hwz i).le
    · simpa [abs_div, abs_of_pos hε0, div_le_one hε0] using (hwz j).le
    · funext m
      rcases eq_or_ne m i with rfl | a
      · rw [ai]; simp [mul_div_cancel₀ _ hε0.ne']
      rcases eq_or_ne m j with rfl | b
      · rw [aj]; simp [mul_div_cancel₀ _ hε0.ne']
      rcases eq_or_ne m k with rfl | c
      · rw [ak]
        simp [mul_div_cancel₀ _ hε0.ne']
        linarith [hsum3 w hw0, hw.2.1]
      · rw [am _ m a b c, hw0 m a b c]

/-- Every point of the skeleton is of the kind of one of the three models. -/
theorem kind_skeleton {z : Fin 5 → ℝ} (hz : z ∈ skeleton) :
    IsPLPointOfKind skeleton disc z ∨ IsPLPointOfKind skeleton tripleLine z ∨
      IsPLPointOfKind skeleton vertexCone z := by
  classical
  obtain ⟨h0, h1, a, b, c, habc⟩ := hz
  set S := Finset.univ.filter fun m => z m ≠ 0 with hS
  have hpos : ∀ m ∈ S, 0 < z m := fun m hm =>
    lt_of_le_of_ne (h0 m) (Ne.symm (Finset.mem_filter.1 hm).2)
  have hzero : ∀ m, m ∉ S → z m = 0 := fun m hm => by simpa [hS] using hm
  have hsum : ∑ m ∈ S, z m = 1 := by
    rw [hS, Finset.sum_filter_ne_zero, h1]
  have hcard : S.card ≤ 3 := le_trans (Finset.card_le_card (t := {a, b, c}) fun m hm => by
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact (Finset.mem_filter.1 hm).2 (habc m h.1 h.2.1 h.2.2)) Finset.card_le_three
  have hne : S.card ≠ 0 := fun h => by
    rw [Finset.card_eq_zero.1 h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  interval_cases hc : S.card
  · exact absurd rfl hne
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hc
    have : z = Pi.single i 1 := by
      funext m
      rcases eq_or_ne m i with rfl | h
      · rw [hi, Finset.sum_singleton] at hsum; simp [hsum]
      · simp [h, hzero m (by simp [hi, h])]
    exact this ▸ .inr (.inr (kind_vertex i))
  · obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.1 hc
    rw [he, Finset.sum_pair hij] at hsum
    exact .inr (.inl (kind_edge hij (hpos i (by simp [he])) (hpos j (by simp [he])) hsum
      fun m h h' => hzero m (by simp [he, h, h'])))
  · obtain ⟨i, j, k, hij, hik, hjk, he⟩ := Finset.card_eq_three.1 hc
    rw [he, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, ← add_assoc] at hsum
    exact .inl (kind_triangle hij hik hjk (hpos i (by simp [he])) (hpos j (by simp [he]))
      (hpos k (by simp [he])) hsum fun m h h' h'' => hzero m (by simp [he, h, h', h'']))

end SimplexSkeleton
