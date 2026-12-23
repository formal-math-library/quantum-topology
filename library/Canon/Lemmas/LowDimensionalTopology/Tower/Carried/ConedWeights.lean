/-
The coned space as a complex of weights, below the apexes.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedCollapse
import Canon.Lemmas.LowDimensionalTopology.Tower.Frustum
import Canon.Lemmas.NormalSurface.Skeleton.Descent

/-!
# Weights on the coned space

A point of the coned gluing has a weight at each vertex of the complex and one at the name of the
apexes.  Below weight one at the apexes the weights determine the point, since the tetrahedra at
the vertices of its support are joined through triangles there.  So a truncation of the coned space
is carried by a bijection onto that of a complex on the names of the vertices.

* `LowDimensionalTopology.Tower.vertexWeights`: the weights.
* `LowDimensionalTopology.Tower.bijOn_vertexWeights`: **the weights are coordinates below the apexes**.
-/

open Finset Function Port.TriangleSurface NormalSurface
open Port (IsPLManifoldSet topFaces mem_topFaces)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space)

/-- The vertices of the tetrahedra of the complex. -/
def complexVertices : Finset E :=
  (topFaces hK 3).biUnion id

/-- The number of a vertex; the apexes come last. -/
def vertexNumber (v : Option E) : Fin ((complexVertices hK).card + 1) :=
  v.elim (Fin.last _) fun a =>
    if h : a ∈ complexVertices hK then ((complexVertices hK).equivFin ⟨a, h⟩).castSucc
    else Fin.last _

/-- The position of a numbered vertex. -/
def vertexPosition : Fin ((complexVertices hK).card + 1) → E :=
  Fin.lastCases 0 fun j => ((complexVertices hK).equivFin.symm j).1

/-- The names of vertices as a complex: the faces of the coned tetrahedra and the single names. -/
def nameComplex : AbstractSimplicialComplex (Fin ((complexVertices hK).card + 1)) where
  faces := {s | s.Nonempty ∧
    ((∃ m ∈ conedTets hK, s ⊆ m.image (vertexNumber hK)) ∨ ∃ v, s = {v})}
  isRelLowerSet_faces := fun {s} hs => ⟨hs.1, fun u hu hne => ⟨hne, by
    rcases hs.2 with ⟨m, hm, h⟩ | ⟨v, rfl⟩
    · exact .inl ⟨m, hm, (show u ⊆ s from hu).trans h⟩
    · exact .inr ⟨v, (Finset.subset_singleton_iff.1 hu).resolve_left hne.ne_empty⟩⟩⟩
  singleton_mem v := ⟨singleton_nonempty v, .inr ⟨v, rfl⟩⟩

omit [FiniteDimensional ℝ E] in
/-- The apexes are last. -/
theorem vertexNumber_none : vertexNumber hK none = Fin.last _ := rfl

omit [FiniteDimensional ℝ E] in
/-- A vertex is at the position of its number. -/
theorem vertexPosition_vertexNumber {a : E} (ha : a ∈ complexVertices hK) :
    vertexPosition hK (vertexNumber hK (some a)) = a := by
  simp [vertexNumber, ha, vertexPosition]

omit [FiniteDimensional ℝ E] in
/-- The real vertices of a member are vertices of the complex. -/
theorem mem_complexVertices {m : Finset (Option E)} (hm : m ∈ conedTets hK) {a : E}
    (ha : some a ∈ m) : a ∈ complexVertices hK := by
  obtain ⟨q, hq, hsub⟩ := exists_superset_eraseNone hm
  exact mem_biUnion.2 ⟨q, hq, hsub (mem_eraseNone.2 ha)⟩

omit [FiniteDimensional ℝ E] in
/-- Names in members have different numbers. -/
theorem vertexNumber_inj {m m' : Finset (Option E)} (hm : m ∈ conedTets hK)
    (hm' : m' ∈ conedTets hK) {v w : Option E} (hv : v ∈ m) (hw : w ∈ m')
    (h : vertexNumber hK v = vertexNumber hK w) : v = w := by
  cases v <;> cases w
  · rfl
  · rw [vertexNumber_none, vertexNumber, Option.elim, dif_pos (mem_complexVertices hK hm' hw)] at h
    exact absurd h.symm (Fin.castSucc_lt_last _).ne
  · rw [vertexNumber_none, vertexNumber, Option.elim, dif_pos (mem_complexVertices hK hm hv)] at h
    exact absurd h (Fin.castSucc_lt_last _).ne
  · have := congrArg (vertexPosition hK) h
    rwa [vertexPosition_vertexNumber hK (mem_complexVertices hK hm hv),
      vertexPosition_vertexNumber hK (mem_complexVertices hK hm' hw), ← Option.some_inj] at this

/-- The weights at the numbers of the labels of a tetrahedron. -/
def cornerWeights (t : Fin (conedTets hK).card) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin ((complexVertices hK).card + 1) → ℝ) :=
  ∑ i, (LinearMap.proj i).smulRight (Pi.single (vertexNumber hK (conedVertex hK hX t i)) 1)

/-- The labels of a tetrahedron have different numbers. -/
theorem vertexNumber_conedVertex_injective (t : Fin (conedTets hK).card) :
    Injective fun i => vertexNumber hK (conedVertex hK hX t i) := fun i j h =>
  conedVertex_injective hK hX t
    (vertexNumber_inj hK ((isClosedFamily_conedTets hK hX).member_mem t)
      ((isClosedFamily_conedTets hK hX).member_mem t)
      ((isClosedFamily_conedTets hK hX).vtx_mem t i)
      ((isClosedFamily_conedTets hK hX).vtx_mem t j) h)

/-- The weight at the number of a label. -/
theorem cornerWeights_apply_vertexNumber (t : Fin (conedTets hK).card) (y : Fin 4 → ℝ)
    (i : Fin 4) : cornerWeights hK hX t y (vertexNumber hK (conedVertex hK hX t i)) = y i := by
  simp only [cornerWeights, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_eq_single i (fun j _ hj => by
    rw [Pi.single_eq_of_ne fun e => hj (vertexNumber_conedVertex_injective hK hX t e).symm,
      mul_zero]) (by simp)]
  simp

/-- Other numbers have no weight. -/
theorem cornerWeights_apply_eq_zero {t : Fin (conedTets hK).card} {y : Fin 4 → ℝ}
    {v : Fin ((complexVertices hK).card + 1)}
    (hv : ∀ i, vertexNumber hK (conedVertex hK hX t i) = v → y i = 0) :
    cornerWeights hK hX t y v = 0 := by
  simp only [cornerWeights, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_eq_zero fun i _ => ?_
  rcases eq_or_ne (vertexNumber hK (conedVertex hK hX t i)) v with e | e
  · rw [hv i e, zero_mul]
  · rw [Pi.single_eq_of_ne e.symm, mul_zero]

/-- The weights of a point of the coned space. -/
def vertexWeights : (conedGluing hK hX).space → Fin ((complexVertices hK).card + 1) → ℝ :=
  vertexSum hK hX fun v => Pi.single (vertexNumber hK v) 1

/-- In a tetrahedron the weights are those of its labels. -/
theorem vertexWeights_mk (p : Σ _ : Fin (conedTets hK).card, stdSimplex ℝ (Fin 4)) :
    vertexWeights hK hX (Quot.mk _ p) = cornerWeights hK hX p.1 p.2 := by
  simp only [cornerWeights, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  rfl

/-- The weights depend continuously on the point. -/
theorem continuous_vertexWeights : Continuous (vertexWeights hK hX) :=
  continuous_vertexSum hK hX _

/-- The weight at the last number is that at the apexes. -/
theorem vertexWeights_last (z : (conedGluing hK hX).space) :
    vertexWeights hK hX z (Fin.last _) = apexWeight hK hX z := by
  induction z using Quot.inductionOn with | _ p => ?_
  show (∑ i, (p.2 : Fin 4 → ℝ) i • (Pi.single (vertexNumber hK (conedVertex hK hX p.1 i)) 1 :
    Fin ((complexVertices hK).card + 1) → ℝ)) (Fin.last _) =
      ∑ i, (p.2 : Fin 4 → ℝ) i • (conedVertex hK hX p.1 i).elim (1 : ℝ) fun _ => 0
  rw [Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply]
  cases h : conedVertex hK hX p.1 i with
  | none => simp [vertexNumber_none]
  | some a =>
    have ha : a ∈ complexVertices hK :=
      mem_complexVertices hK ((isClosedFamily_conedTets hK hX).member_mem p.1)
        (h ▸ (isClosedFamily_conedTets hK hX).vtx_mem p.1 i)
    simp [vertexNumber, ha, (Fin.castSucc_lt_last _).ne']

/-- **The weights are coordinates below the apexes.** -/
theorem bijOn_vertexWeights {b : ℝ} (hb1 : b < 1) :
    Set.BijOn (vertexWeights hK hX) {z | apexWeight hK hX z ≤ b}
      (truncation (nameComplex hK) {Fin.last _} b) := by
  have hfam := isClosedFamily_conedTets hK hX
  refine ⟨?_, ?_, ?_⟩
  · refine fun z => Quot.inductionOn z fun ⟨t, y⟩ hy => ⟨mem_stdRealization_iff.2
      ⟨(hfam.member t).image (vertexNumber hK), ⟨(card_pos.1 ((hfam.card_eq _
        (hfam.member_mem t)).symm ▸ (by norm_num))).image _, .inl ⟨_, hfam.member_mem t,
          subset_rfl⟩⟩, fun v => ?_, ?_, fun v hv => ?_⟩, fun a ha => by
      rw [mem_singleton.1 ha]; exact (vertexWeights_last hK hX _).trans_le hy⟩
    · show 0 ≤ cornerWeights hK hX t y v
      by_cases h : ∃ i, vertexNumber hK (conedVertex hK hX t i) = v
      · obtain ⟨i, rfl⟩ := h
        rw [cornerWeights_apply_vertexNumber]
        exact y.2.1 i
      · rw [cornerWeights_apply_eq_zero hK hX fun i e => absurd ⟨i, e⟩ h]
    · show ∑ v, cornerWeights hK hX t y v = 1
      rw [← sum_subset (subset_univ (univ.image fun i => vertexNumber hK (conedVertex hK hX t i)))
        fun v _ hv => cornerWeights_apply_eq_zero hK hX fun i e =>
          absurd (mem_image.2 ⟨i, mem_univ i, e⟩) hv,
        sum_image fun i _ j _ e => vertexNumber_conedVertex_injective hK hX t e]
      exact (sum_congr rfl fun i _ => cornerWeights_apply_vertexNumber hK hX t y i).trans y.2.2
    · exact cornerWeights_apply_eq_zero hK hX fun i e =>
        absurd (mem_image.2 ⟨_, hfam.vtx_mem t i, e⟩) hv
  · intro z hz z' hz' he
    induction z using Quot.inductionOn with | _ p => ?_
    induction z' using Quot.inductionOn with | _ p' => ?_
    obtain ⟨t, y⟩ := p
    obtain ⟨t', y'⟩ := p'
    change cornerWeights hK hX t y = cornerWeights hK hX t' y' at he
    -- the names with weight are in both members
    set c := (hfam.member t).filter fun v => cornerWeights hK hX t y (vertexNumber hK v) ≠ 0
      with hcdef
    have hc : c ⊆ hfam.member t := filter_subset _ _
    have hc' : c ⊆ hfam.member t' := fun v hv => by
      obtain ⟨hvm, hne⟩ := mem_filter.1 hv
      rw [he] at hne
      by_contra hnot
      exact hne (cornerWeights_apply_eq_zero hK hX fun i e => absurd
        (vertexNumber_inj hK (hfam.member_mem t') (hfam.member_mem t) (hfam.vtx_mem t' i) hvm e ▸
          hfam.vtx_mem t' i) hnot)
    -- each member joined to the first through triangles there has a name of the point
    suffices hreach : Relation.ReflTransGen (hfam.FaceStep c) t t' by
      suffices ∀ u, Relation.ReflTransGen (hfam.FaceStep c) t u → ∃ w : stdSimplex ℝ (Fin 4),
          (Quot.mk (conedGluing hK hX).Glued ⟨u, w⟩) = Quot.mk _ ⟨t, y⟩ by
        obtain ⟨w, hw⟩ := this t' hreach
        rw [← hw]
        have hww : cornerWeights hK hX t' w = cornerWeights hK hX t' y' :=
          (congrArg (vertexWeights hK hX) hw).trans he
        refine congrArg (fun w : stdSimplex ℝ (Fin 4) =>
          (Quot.mk _ ⟨t', w⟩ : (conedGluing hK hX).space)) (DFunLike.ext w y' fun i => ?_)
        have := congrFun hww (vertexNumber hK (conedVertex hK hX t' i))
        rwa [cornerWeights_apply_vertexNumber, cornerWeights_apply_vertexNumber] at this
      intro u hu
      induction hu with
      | refl => exact ⟨y, rfl⟩
      | @tail u u' _ hstep ih =>
        obtain ⟨w, hw⟩ := ih
        obtain ⟨f, rfl, rfl, hcf⟩ := hstep
        have hww : cornerWeights hK hX f.1 w = cornerWeights hK hX t y :=
          congrArg (vertexWeights hK hX) hw
        have hw0 : (w : Fin 4 → ℝ) f.2 = 0 := by
          by_contra hne
          rw [← cornerWeights_apply_vertexNumber hK hX f.1 (w : Fin 4 → ℝ) f.2, hww] at hne
          obtain ⟨i, hi⟩ : ∃ i, vertexNumber hK (conedVertex hK hX t i) =
              vertexNumber hK (conedVertex hK hX f.1 f.2) := by
            by_contra h
            exact hne (cornerWeights_apply_eq_zero hK hX fun i e => absurd ⟨i, e⟩ h)
          have hmem : conedVertex hK hX f.1 f.2 ∈ c := by
            have heq : conedVertex hK hX t i = conedVertex hK hX f.1 f.2 :=
              vertexNumber_inj hK (hfam.member_mem t) (hfam.member_mem f.1) (hfam.vtx_mem t i)
                (hfam.vtx_mem f.1 f.2) hi
            rw [← heq]
            exact mem_filter.2 ⟨hfam.vtx_mem t i, hi.symm ▸ hne⟩
          exact hfam.vtx_mem_faceSet.1 (hcf hmem) rfl
        exact ⟨permPoint ((conedGluing hK hX).vertexMap f) w,
          (Quot.sound (((conedGluing hK hX).glued_iff _ _).2 ⟨f.2, hw0, rfl, rfl⟩)).symm.trans hw⟩
    -- some real name has weight
    have hex : ∃ a, some a ∈ c := by
      by_contra h
      have hall : ∀ i, conedVertex hK hX t i ≠ none → (y : Fin 4 → ℝ) i = 0 := fun i hi => by
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hi
        by_contra hne
        exact h ⟨a, mem_filter.2 ⟨ha ▸ hfam.vtx_mem t i, by
          rwa [← ha, cornerWeights_apply_vertexNumber]⟩⟩
      by_cases hn : ∃ i, conedVertex hK hX t i = none
      · obtain ⟨i, hi⟩ := hn
        have h1 : (y : Fin 4 → ℝ) i = 1 := by
          refine (sum_eq_single i (fun j _ hj => hall j fun e => hj ?_) (by simp)).symm.trans y.2.2
          exact conedVertex_injective hK hX t (e.trans hi.symm)
        refine absurd (le_trans (le_of_eq ?_) hz) hb1.not_ge
        rw [← vertexWeights_last, ← h1, ← cornerWeights_apply_vertexNumber hK hX t
          (y : Fin 4 → ℝ) i, hi, vertexNumber_none, vertexWeights_mk]
      · exact one_ne_zero (y.2.2.symm.trans (sum_eq_zero fun i _ => hall i fun e => hn ⟨i, e⟩))
    obtain ⟨a, ha⟩ := hex
    rcases le_or_gt 3 c.card with h3 | h3
    · rcases eq_or_ne t t' with rfl | hne
      · exact .refl
      · have hle : c.card ≤ 4 := hfam.card_eq _ (hfam.member_mem t) ▸ card_le_card hc
        rcases hle.eq_or_lt with h4 | h4
        · refine absurd (hfam.member_injective ((eq_of_subset_of_card_le hc ?_).symm.trans
            (eq_of_subset_of_card_le hc' ?_))) hne <;>
            rw [h4, hfam.card_eq _ (hfam.member_mem _)]
        · exact .single (hfam.faceStep_of_common hne (by omega) subset_rfl hc hc')
    by_cases hn : none ∈ c
    · have hcc : c = {none, some a} := (eq_of_subset_of_card_le (insert_subset hn
        (singleton_subset_iff.2 ha)) (by rw [card_pair (by simp)]; omega)).symm
      rw [hcc]
      exact reflTransGen_faceStep_apex (isConeBase_topFaces hK hX) (hc hn) (hc ha) (hc' hn)
        (hc' ha)
    · have hcm : (eraseNone c).map Embedding.some = c := by
        rw [map_some_eraseNone, erase_eq_of_notMem hn]
      rw [← hcm]
      exact reflTransGen_faceStep_edge (isConeBase_topFaces hK hX) ⟨a, mem_eraseNone.2 ha⟩
        (by rw [← card_map Embedding.some, hcm]; omega) (hcm.symm ▸ hc) (hcm.symm ▸ hc')
  · rintro x ⟨hx, hxb⟩
    obtain ⟨F, hF, hnn, hsum, hz⟩ := mem_stdRealization_iff.1 hx
    obtain ⟨m, hm, hsub⟩ : ∃ m ∈ conedTets hK, F ⊆ m.image (vertexNumber hK) := by
      rcases hF.2 with h | ⟨v, rfl⟩
      · exact h
      induction v using Fin.lastCases with
      | last =>
        have h1 : x (Fin.last _) = 1 :=
          (sum_eq_single _ (fun j _ hj => hz j (by simpa using hj)) (by simp)).symm.trans hsum
        exact absurd (h1 ▸ hxb _ (mem_singleton_self _)) hb1.not_ge
      | cast j =>
        obtain ⟨q, hq, haq⟩ := mem_biUnion.1 ((complexVertices hK).equivFin.symm j).2
        refine ⟨q.map Embedding.some, mem_coneFamily.2 (.inl ⟨q, hq, rfl⟩),
          singleton_subset_iff.2 (mem_image.2
            ⟨some ((complexVertices hK).equivFin.symm j).1, mem_map_of_mem _ haq, ?_⟩)⟩
        simp [vertexNumber]
    obtain ⟨t, rfl⟩ := hfam.exists_member_eq hm
    have hout : ∀ v ∉ univ.image fun i => vertexNumber hK (conedVertex hK hX t i), x v = 0 :=
      fun v hv => hz v fun hvF => by
        obtain ⟨w, hw, rfl⟩ := mem_image.1 (hsub hvF)
        obtain ⟨i, rfl⟩ := hfam.exists_vtx_eq hw
        exact hv (mem_image.2 ⟨i, mem_univ i, rfl⟩)
    let y : stdSimplex ℝ (Fin 4) := ⟨fun i => x (vertexNumber hK (conedVertex hK hX t i)),
      fun i => hnn _, by
        rw [← sum_image (f := x) fun i _ j _ e => vertexNumber_conedVertex_injective hK hX t e,
          sum_subset (subset_univ _) fun v _ hv => hout v hv, hsum]⟩
    have hw : cornerWeights hK hX t y = x := funext fun v => by
      by_cases h : ∃ i, vertexNumber hK (conedVertex hK hX t i) = v
      · obtain ⟨i, rfl⟩ := h
        exact cornerWeights_apply_vertexNumber hK hX t _ i
      · rw [cornerWeights_apply_eq_zero hK hX fun i e => absurd ⟨i, e⟩ h, hout v (by simpa using h)]
    refine ⟨Quot.mk _ ⟨t, y⟩, ?_, (vertexWeights_mk hK hX _).trans hw⟩
    show apexWeight hK hX _ ≤ b
    rw [← vertexWeights_last, vertexWeights_mk, hw]
    exact hxb _ (mem_singleton_self _)

end LowDimensionalTopology.Tower
