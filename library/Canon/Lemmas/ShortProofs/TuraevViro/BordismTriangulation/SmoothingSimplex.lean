/-
Moving the points of the open tetrahedra of a finite complex.
-/
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.StdSimplexMap
import Canon.Triangulation.PositiveOrdering
import Mathlib.Topology.LocallyFinite

/-!
# Moving the points of the open tetrahedra

In a finite complex without simplices of more than four vertices the open tetrahedra are open and
are parametrised by the open simplex of space in any order of their vertices.  Homeomorphisms of
space which are the identity outside that simplex, one for every ordered tetrahedron, give a
homeomorphism of the realisation which rests on all the other points.

## Main results

* `ShortProofs.TuraevViroExtended.isOpenEmbedding_simplexPoint`
* `ShortProofs.TuraevViroExtended.exists_homeomorph_openCells`
-/

open Set Function Filter Topology TriangulationB AbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : Fin 4 → Fin n)

/-- The coordinates of a point at the last three of four vertices. -/
def coordinates (z : Fin n → ℝ) : E3 :=
  WithLp.toLp 2 fun i => z (s i.succ)

/-- The affine extension of the parametrisation of a tetrahedron to space. -/
def affinePoint (t : E3) : Fin n → ℝ :=
  FunOnFinite.linearMap ℝ ℝ s (Fin.cons (1 - ∑ i, t i) fun i => t i)

theorem continuous_coordinates : Continuous (coordinates s) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)

theorem continuous_affinePoint : Continuous (affinePoint s) := by
  refine (FunOnFinite.linearMap ℝ ℝ s).continuous_of_finiteDimensional.comp
    (continuous_pi fun j => ?_)
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero]
    fun_prop
  · simp only [Fin.cons_succ]
    fun_prop

variable {s}

theorem affinePoint_apply (hs : Injective s) (t : E3) (j : Fin 4) :
    affinePoint s t (s j) = (Fin.cons (1 - ∑ i, t i) fun i => t i : Fin 4 → ℝ) j := by
  classical
  rw [affinePoint, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single j]
  · exact fun q hq hne => absurd (hs (Finset.mem_filter.1 hq).2) hne
  · simp

theorem coordinates_affinePoint (hs : Injective s) (t : E3) :
    coordinates s (affinePoint s t) = t :=
  PiLp.ext fun i => (affinePoint_apply hs t i.succ).trans (Fin.cons_succ _ _ i)

theorem affinePoint_coordinates (hs : Injective s) {z : Fin n → ℝ}
    (hz : z ∈ closedFace (Finset.univ.image s)) : affinePoint s (coordinates s z) = z := by
  classical
  funext k
  by_cases hk : ∃ j, s j = k
  · obtain ⟨j, rfl⟩ := hk
    rw [affinePoint_apply hs]
    refine Fin.cases ?_ (fun i => by simp [coordinates]) j
    have h : ∑ j, z (s j) = 1 :=
      (Fintype.sum_of_injective s hs _ z (fun i hi => hz.2 i (by simpa using hi))
        fun _ => rfl).trans hz.1.2
    rw [Fin.sum_univ_succ] at h
    simp [coordinates]
    linarith
  · rw [affinePoint, FunOnFinite.linearMap_apply_apply, hz.2 k (by simpa using hk)]
    refine Finset.sum_eq_zero fun j hj => absurd ⟨j, (Finset.mem_filter.1 hj).2⟩ hk

variable (s) in
/-- The points of a realisation with weight at all of four vertices. -/
def openCell : Set K.stdRealization :=
  {z | ∀ j, 0 < (z : Fin n → ℝ) (s j)}

theorem isOpen_openCell : IsOpen (openCell K s) := by
  rw [openCell, ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val)

/-- The point of a tetrahedron with given barycentric coordinates. -/
def simplexPoint (hs : Finset.univ.image s ∈ K.faces) (t : openSimplex 3) : K.stdRealization :=
  ⟨stdSimplex.map s (barycentric t),
    K.map_mem_realization s hs (fun j => Finset.mem_image_of_mem s (Finset.mem_univ j))
      (barycentric t)⟩

theorem coe_simplexPoint (hs : Finset.univ.image s ∈ K.faces) (t : openSimplex 3) :
    (simplexPoint K hs t : Fin n → ℝ) = affinePoint s t.1 := rfl

theorem simplexPoint_mem_openCell (hi : Injective s) (hs : Finset.univ.image s ∈ K.faces)
    (t : openSimplex 3) : simplexPoint K hs t ∈ openCell K s := fun j => by
  rw [coe_simplexPoint, affinePoint_apply hi]
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa using t.2.2
  · simpa using t.2.1 i

section Dimension

variable (hK : ∀ a ∈ K.faces, a.card ≤ 4) {K}
include hK

/-- A point with weight at four vertices lies in the face of these four and in no other. -/
theorem eq_image_of_mem_openCell (hs : Injective s) {z : K.stdRealization}
    (hz : z ∈ openCell K s) {a : Finset (Fin n)} (ha : a ∈ K.faces)
    (hza : (z : Fin n → ℝ) ∈ closedFace a) : Finset.univ.image s = a := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
    exact by_contra fun h => (hz j).ne' (hza.2 _ h)
  · rw [Finset.card_image_of_injective _ hs]
    simpa using hK a ha

theorem mem_closedFace_of_mem_openCell (hs : Injective s) {z : K.stdRealization}
    (hz : z ∈ openCell K s) : (z : Fin n → ℝ) ∈ closedFace (Finset.univ.image s) := by
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 z.2
  rwa [eq_image_of_mem_openCell hK hs hz ha hza]

theorem coordinates_mem_openSimplex (hs : Injective s) {z : K.stdRealization}
    (hz : z ∈ openCell K s) : coordinates s (z : Fin n → ℝ) ∈ openSimplex 3 := by
  have he := congrFun (affinePoint_coordinates hs (mem_closedFace_of_mem_openCell hK hs hz))
  refine ⟨fun i => hz i.succ, sub_pos.1 ?_⟩
  have h0 := he (s 0)
  rw [affinePoint_apply hs, Fin.cons_zero] at h0
  rw [h0]
  exact hz 0

theorem simplexPoint_coordinates (hi : Injective s) (hs : Finset.univ.image s ∈ K.faces)
    {z : K.stdRealization} (hz : z ∈ openCell K s) :
    simplexPoint K hs ⟨_, coordinates_mem_openSimplex hK hi hz⟩ = z :=
  Subtype.ext (affinePoint_coordinates hi (mem_closedFace_of_mem_openCell hK hi hz))

/-- An open tetrahedron in any order of its vertices is an open copy of the open simplex. -/
theorem isOpenEmbedding_simplexPoint (hi : Injective s) (hs : Finset.univ.image s ∈ K.faces) :
    IsOpenEmbedding (simplexPoint K hs) := by
  let e : openSimplex 3 ≃ₜ openCell K s :=
    { toFun := fun t => ⟨simplexPoint K hs t, simplexPoint_mem_openCell K hi hs t⟩
      invFun := fun z => ⟨_, coordinates_mem_openSimplex hK hi z.2⟩
      left_inv := fun t => Subtype.ext (coordinates_affinePoint hi t.1)
      right_inv := fun z => Subtype.ext (simplexPoint_coordinates hK hi hs z.2)
      continuous_toFun := (((continuous_affinePoint s).comp continuous_subtype_val).subtype_mk
        _).subtype_mk _
      continuous_invFun := ((continuous_coordinates s).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  exact (isOpen_openCell K).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

end Dimension

variable {K}

/-- Homeomorphisms of space which are the identity outside the open simplex, one for every
ordered tetrahedron, move the points of a realisation to a homeomorphism which rests outside the
open tetrahedra. -/
theorem exists_homeomorph_openCells (hK : ∀ a ∈ K.faces, a.card ≤ 4)
    (v : {a : Finset (Fin n) // a ∈ K.faces ∧ a.card = 4} → Fin 4 → Fin n)
    (hv : ∀ a, Injective (v a)) (hva : ∀ a, Finset.univ.image (v a) = a.1)
    (τ : {a : Finset (Fin n) // a ∈ K.faces ∧ a.card = 4} → E3 ≃ₜ E3)
    (hτ : ∀ a, EqOn (τ a) id ((openSimplex 3 : Set E3))ᶜ) :
    ∃ Φ : K.stdRealization ≃ₜ K.stdRealization,
      (∀ z, (∀ a, z ∉ openCell K (v a)) → Φ z = z) ∧
      ∀ a (hs : Finset.univ.image (v a) ∈ K.faces) (t : openSimplex 3),
        (Φ (simplexPoint K hs t) : Fin n → ℝ) = affinePoint (v a) (τ a t.1) := by
  classical
  have hmaps : ∀ (τ : E3 ≃ₜ E3), EqOn τ id ((openSimplex 3 : Set E3))ᶜ →
      ∀ y ∈ openSimplex 3, τ y ∈ openSimplex 3 := fun τ hτ y hy => by
    by_contra h
    have h2 : τ (τ y) = τ y := hτ h
    exact h (by rwa [τ.injective h2])
  have hface : ∀ a, Finset.univ.image (v a) ∈ K.faces := fun a => (hva a).symm ▸ a.2.1
  have huniq : ∀ {a b} {z : K.stdRealization}, z ∈ openCell K (v a) → z ∈ openCell K (v b) →
      a = b := fun {a b z} ha hb => Subtype.ext <| by
    rw [← hva a, ← hva b]
    exact eq_image_of_mem_openCell hK (hv a) ha (hface b)
      (mem_closedFace_of_mem_openCell hK (hv b) hb)
  -- a family gives a continuous map which rests outside the cells
  have key : ∀ τ : {a : Finset (Fin n) // a ∈ K.faces ∧ a.card = 4} → E3 ≃ₜ E3,
      (∀ a, EqOn (τ a) id ((openSimplex 3 : Set E3))ᶜ) →
      ∃ f : K.stdRealization → K.stdRealization, Continuous f ∧
        (∀ z, (∀ a, z ∉ openCell K (v a)) → f z = z) ∧
        ∀ a z, z ∈ openCell K (v a) → f z ∈ openCell K (v a) ∧
          coordinates (v a) (f z : Fin n → ℝ) = τ a (coordinates (v a) (z : Fin n → ℝ)) := by
    intro τ hτ
    let f : K.stdRealization → K.stdRealization := fun z =>
      if h : ∃ a, z ∈ openCell K (v a) then
        simplexPoint K (hface h.choose) ⟨_, hmaps _ (hτ h.choose) _
          (coordinates_mem_openSimplex hK (hv _) h.choose_spec)⟩
      else z
    have hf : ∀ a z (hz : z ∈ openCell K (v a)), f z = simplexPoint K (hface a) ⟨_,
        hmaps _ (hτ a) _ (coordinates_mem_openSimplex hK (hv a) hz)⟩ := fun a z hz => by
      have h : ∃ a, z ∈ openCell K (v a) := ⟨a, hz⟩
      obtain rfl : h.choose = a := huniq h.choose_spec hz
      exact dif_pos h
    have hf' : ∀ z, (∀ a, z ∉ openCell K (v a)) → f z = z := fun z hz =>
      dif_neg fun ⟨a, ha⟩ => hz a ha
    refine ⟨f, ?_, hf', fun a z hz => ?_⟩
    · refine LocallyFinite.continuous (f := fun b : K.faces =>
        {z : K.stdRealization | (z : Fin n → ℝ) ∈ closedFace b.1}) (locallyFinite_of_finite _) ?_
        (fun b => (isClosed_closedFace b.1).preimage continuous_subtype_val) fun b => ?_
      · refine eq_univ_of_forall fun z => ?_
        obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 z.2
        exact mem_iUnion.2 ⟨⟨b, hb⟩, hzb⟩
      · by_cases hb : b.1.card = 4
        · let a : {a : Finset (Fin n) // a ∈ K.faces ∧ a.card = 4} := ⟨b.1, b.2, hb⟩
          rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
          refine ((continuous_affinePoint (v a)).comp ((τ a).continuous.comp
            ((continuous_coordinates (v a)).comp continuous_subtype_val))).continuousOn.congr ?_
          intro z hz
          have hz' : (z : Fin n → ℝ) ∈ closedFace (Finset.univ.image (v a)) := by rwa [hva a]
          by_cases hcell : z ∈ openCell K (v a)
          · exact congrArg Subtype.val (hf a z hcell)
          · have hout : coordinates (v a) (z : Fin n → ℝ) ∉ openSimplex 3 := fun h => hcell <| by
              have h2 := simplexPoint_mem_openCell K (hv a) (hface a) ⟨_, h⟩
              rwa [show simplexPoint K (hface a) ⟨_, h⟩ = z from
                Subtype.ext (affinePoint_coordinates (hv a) hz')] at h2
            show (f z : Fin n → ℝ) = affinePoint (v a) (τ a (coordinates (v a) z.1))
            rw [hτ a hout, id, affinePoint_coordinates (hv a) hz', hf' z fun c hc => hcell ?_]
            obtain rfl : c = a := Subtype.ext
              ((hva c).symm.trans (eq_image_of_mem_openCell hK (hv c) hc b.2 hz))
            exact hc
        · refine continuousOn_id.congr fun z hz => hf' z fun c hc => hb ?_
          rw [← eq_image_of_mem_openCell hK (hv c) hc b.2 hz, hva c]
          exact c.2.2
    · rw [hf a z hz]
      exact ⟨simplexPoint_mem_openCell K (hv a) (hface a) _,
        coordinates_affinePoint (hv a) _⟩
  obtain ⟨f, hfc, hf', hf⟩ := key τ hτ
  obtain ⟨g, hgc, hg', hg⟩ := key (fun a => (τ a).symm) fun a y hy => by
    have h : τ a y = y := hτ a hy
    exact (τ a).injective (by simp [h])
  have hinv : ∀ (τ τ' : {a : Finset (Fin n) // a ∈ K.faces ∧ a.card = 4} → E3 ≃ₜ E3)
      (f g : K.stdRealization → K.stdRealization),
      (∀ z, (∀ a, z ∉ openCell K (v a)) → f z = z) →
      (∀ a z, z ∈ openCell K (v a) → f z ∈ openCell K (v a) ∧
        coordinates (v a) (f z : Fin n → ℝ) = τ a (coordinates (v a) (z : Fin n → ℝ))) →
      (∀ z, (∀ a, z ∉ openCell K (v a)) → g z = z) →
      (∀ a z, z ∈ openCell K (v a) → g z ∈ openCell K (v a) ∧
        coordinates (v a) (g z : Fin n → ℝ) = τ' a (coordinates (v a) (z : Fin n → ℝ))) →
      (∀ a y, τ' a (τ a y) = y) → LeftInverse g f := by
    intro τ τ' f g hf' hf hg' hg h z
    by_cases hz : ∃ a, z ∈ openCell K (v a)
    · obtain ⟨a, ha⟩ := hz
      obtain ⟨h1, h2⟩ := hf a z ha
      obtain ⟨h3, h4⟩ := hg a _ h1
      rw [h2, h] at h4
      refine Subtype.ext ?_
      rw [← affinePoint_coordinates (hv a) (mem_closedFace_of_mem_openCell hK (hv a) h3), h4,
        affinePoint_coordinates (hv a) (mem_closedFace_of_mem_openCell hK (hv a) ha)]
    · push Not at hz
      rw [hf' z hz, hg' z hz]
  refine ⟨⟨⟨f, g, hinv _ _ f g hf' hf hg' hg fun a => (τ a).symm_apply_apply,
    hinv _ _ g f hg' hg hf' hf fun a => (τ a).apply_symm_apply⟩, hfc, hgc⟩, hf',
    fun a hs t => ?_⟩
  obtain ⟨h1, h2⟩ := hf a _ (simplexPoint_mem_openCell K (hv a) hs t)
  show (f (simplexPoint K hs t) : Fin n → ℝ) = _
  rw [← affinePoint_coordinates (hv a) (mem_closedFace_of_mem_openCell hK (hv a) h1), h2,
    coe_simplexPoint, coordinates_affinePoint (hv a)]

end ShortProofs.TuraevViroExtended
