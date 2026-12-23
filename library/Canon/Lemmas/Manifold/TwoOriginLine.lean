import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The line with two origins

`TwoOriginLine` is the space obtained from two copies of the real line by identifying each
non-zero number with its twin: a line with its origin doubled.

* The two copies (`TwoOriginLine.copy`) are open subsets that cover it, each a copy of the line
  (`TwoOriginLine.sheetDiffeomorph`, `TwoOriginLine.sheet_sup_sheet`); they meet in the line
  without its origin, which is not connected.
* With the inverses of the two copies as charts it is a smooth manifold modelled on `ℝ¹`.
* It has no good cover (`TwoOriginLine.not_exists_goodCover`): in a finite cover by open
  subsets, a member through the first origin and a member through the second one meet in a
  non-empty set that is either not Hausdorff or not connected, so not a copy of the line.

It is the standard example of a smooth "manifold", short of the Hausdorff axiom, that is covered
by two copies of `ℝ¹` and still has no finite good cover.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

/-- The equivalence relation on two copies of the line `ℝ¹` that identifies each point of
non-zero coordinate with its twin. -/
def twoOriginLineSetoid : Setoid (EuclideanSpace ℝ (Fin 1) × Bool) where
  r p q := p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1.ofLp 0 ≠ 0)
  iseqv :=
    ⟨fun _ => ⟨rfl, Or.inl rfl⟩,
      fun {p q} h => ⟨h.1.symm, h.2.imp Eq.symm fun hne => h.1 ▸ hne⟩,
      fun {p q r} h h' => ⟨h.1.trans h'.1, by
        rcases h.2 with h2 | h2
        · rcases h'.2 with h3 | h3
          · exact Or.inl (h2.trans h3)
          · exact Or.inr (h.1 ▸ h3)
        · exact Or.inr h2⟩⟩

/-- The line with two origins: two copies of the line `ℝ¹` glued along the non-zero numbers. -/
def TwoOriginLine : Type :=
  Quotient twoOriginLineSetoid

namespace TwoOriginLine

/-- The quotient topology on the line with two origins. -/
instance : TopologicalSpace TwoOriginLine :=
  inferInstanceAs (TopologicalSpace (Quotient twoOriginLineSetoid))

/-- The copy of index `k` of the line in the line with two origins. -/
def copy (k : Bool) (x : EuclideanSpace ℝ (Fin 1)) : TwoOriginLine :=
  Quotient.mk twoOriginLineSetoid (x, k)

/-- Two points of the copies agree in the line with two origins exactly when they are the same
number and lie in the same copy or are not zero. -/
theorem copy_eq_copy_iff {k l : Bool} {x y : EuclideanSpace ℝ (Fin 1)} :
    copy k x = copy l y ↔ x = y ∧ (k = l ∨ x.ofLp 0 ≠ 0) :=
  Quotient.eq (r := twoOriginLineSetoid)

/-- Each copy of the line is a continuous map into the line with two origins. -/
theorem continuous_copy (k : Bool) : Continuous (copy k) :=
  continuous_quotient_mk'.comp (Continuous.prodMk_left k)

/-- Each copy of the line is an injective map into the line with two origins. -/
theorem copy_injective (k : Bool) : Function.Injective (copy k) := fun _ _ h =>
  (copy_eq_copy_iff.mp h).1

/-- Every point lies in one of the two copies. -/
theorem exists_copy_eq (p : TwoOriginLine) : ∃ k x, copy k x = p := by
  induction p using Quotient.inductionOn with
  | _ a => exact ⟨a.2, a.1, rfl⟩

/-- The number under a point of the line with two origins. -/
def coord : TwoOriginLine → EuclideanSpace ℝ (Fin 1) :=
  Quotient.lift Prod.fst fun _ _ h => h.1

/-- The number under the point `copy k x` is `x`. -/
@[simp]
theorem coord_copy (k : Bool) (x : EuclideanSpace ℝ (Fin 1)) : coord (copy k x) = x :=
  rfl

/-- The number under a point depends continuously on the point. -/
theorem continuous_coord : Continuous coord :=
  continuous_fst.quotient_lift _

/-- The two copies are open embeddings. -/
theorem isOpenEmbedding_copy (k : Bool) : IsOpenEmbedding (copy k) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_copy k)
    (copy_injective k) fun U hU => ?_
  change IsOpen (Quotient.mk twoOriginLineSetoid ⁻¹' (copy k '' U))
  have h : Quotient.mk twoOriginLineSetoid ⁻¹' (copy k '' U) =
      U ×ˢ {k} ∪ (U ∩ {x | x.ofLp 0 ≠ 0}) ×ˢ univ := by
    ext ⟨y, b⟩
    simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_inter_iff,
      mem_ofPred_eq, mem_univ, and_true]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨rfl, h2⟩ := copy_eq_copy_iff.mp h
      rcases h2 with h2 | h2
      · exact Or.inl ⟨hx, h2.symm⟩
      · exact Or.inr ⟨hx, h2⟩
    · rintro (⟨hy, rfl⟩ | ⟨hy, hne⟩)
      · exact ⟨y, hy, rfl⟩
      · exact ⟨y, hy, copy_eq_copy_iff.mpr ⟨rfl, Or.inr hne⟩⟩
  rw [h]
  exact (hU.prod (isOpen_discrete _)).union
    ((hU.inter (isOpen_ne_fun (by fun_prop) continuous_const)).prod isOpen_univ)

/-- The two origins are different points. -/
theorem copy_false_zero_ne : copy false 0 ≠ copy true 0 := fun h => by
  have := (copy_eq_copy_iff.mp h).2
  simp at this

/-- The points over `0` are the two origins. -/
theorem eq_origin_of_coord_eq_zero {p : TwoOriginLine} (hp : (coord p).ofLp 0 = 0) :
    p = copy false 0 ∨ p = copy true 0 := by
  obtain ⟨k, x, rfl⟩ := exists_copy_eq p
  have hx : x = 0 := by
    ext i
    rw [Fin.eq_zero i]
    exact hp
  subst hx
  cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- An open set through the first origin and an open set through the second one have common
points on both sides of the origins. -/
theorem exists_neg_pos_mem {V₀ V₁ : Set TwoOriginLine} (hV₀ : IsOpen V₀) (hV₁ : IsOpen V₁)
    (h0 : copy false 0 ∈ V₀) (h1 : copy true 0 ∈ V₁) :
    ∃ p q, p ∈ V₀ ∩ V₁ ∧ q ∈ V₀ ∩ V₁ ∧ (coord p).ofLp 0 < 0 ∧ 0 < (coord q).ofLp 0 := by
  have hW : IsOpen (copy false ⁻¹' V₀ ∩ copy true ⁻¹' V₁) :=
    (hV₀.preimage (continuous_copy false)).inter (hV₁.preimage (continuous_copy true))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW 0 ⟨h0, h1⟩
  have key : ∀ t : ℝ, |t| < ε → t ≠ 0 →
      copy false (EuclideanSpace.single (0 : Fin 1) t) ∈ V₀ ∩ V₁ := by
    intro t ht ht0
    have hy : EuclideanSpace.single (0 : Fin 1) t ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ε := by
      rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs]
      exact ht
    obtain ⟨hy0, hy1⟩ := hball hy
    have h2 : copy false (EuclideanSpace.single (0 : Fin 1) t) =
        copy true (EuclideanSpace.single (0 : Fin 1) t) :=
      copy_eq_copy_iff.mpr ⟨rfl, Or.inr (by simpa using ht0)⟩
    exact ⟨hy0, by rw [h2]; exact hy1⟩
  refine ⟨_, _, key (-(ε / 2)) ?_ (by linarith), key (ε / 2) ?_ (by linarith), ?_, ?_⟩
  · rw [abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  · rw [abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  · simpa using half_pos hε
  · simpa using half_pos hε

/-- The two origins cannot be separated: the line with two origins is not Hausdorff. -/
theorem not_t2Space : ¬ T2Space TwoOriginLine := by
  intro h
  obtain ⟨V₀, V₁, hV₀, hV₁, h0, h1, hd⟩ := t2_separation copy_false_zero_ne
  obtain ⟨p, -, hp, -⟩ := exists_neg_pos_mem hV₀ hV₁ h0 h1
  exact disjoint_left.mp hd hp.1 hp.2

/-- The chart of index `k`: the inverse of the copy of index `k` of the line. -/
def chart (k : Bool) : OpenPartialHomeomorph TwoOriginLine (EuclideanSpace ℝ (Fin 1)) :=
  ((isOpenEmbedding_copy k).toOpenPartialHomeomorph (copy k)).symm

/-- The chart of index `k` is defined on the copy of index `k` of the line. -/
@[simp]
theorem chart_source (k : Bool) : (chart k).source = range (copy k) := by
  simp [chart]

/-- The chart of index `k` takes every value: its target is the whole line. -/
@[simp]
theorem chart_target (k : Bool) : (chart k).target = univ := by
  simp [chart]

/-- The inverse of the chart of index `k` is the copy of index `k` of the line. -/
@[simp]
theorem chart_symm_apply (k : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    (chart k).symm x = copy k x :=
  rfl

/-- On the copy of index `k`, the chart of index `k` reads off the number under a point. -/
theorem chart_apply_of_mem {k : Bool} {p : TwoOriginLine} (hp : p ∈ range (copy k)) :
    chart k p = coord p := by
  obtain ⟨x, rfl⟩ := hp
  exact (isOpenEmbedding_copy k).toOpenPartialHomeomorph_left_inv (copy k)

/-- The line with two origins is covered by the charts inverse to its two copies of the line. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) TwoOriginLine where
  atlas := range chart
  chartAt p := open Classical in if p ∈ range (copy false) then chart false else chart true
  mem_chart_source p := by
    split_ifs with h
    · simpa using h
    · obtain ⟨k, x, rfl⟩ := exists_copy_eq p
      cases k
      · exact (h (mem_range_self x)).elim
      · simp
  chart_mem_atlas p := by
    split_ifs
    · exact mem_range_self false
    · exact mem_range_self true

/-- Each of the two charts belongs to the atlas of the line with two origins. -/
theorem chart_mem_atlas (k : Bool) : chart k ∈ atlas (EuclideanSpace ℝ (Fin 1)) TwoOriginLine :=
  mem_range_self k

/-- The two charts change into each other by the identity of the line without its origin: the
line with two origins is a smooth manifold. -/
instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ TwoOriginLine := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
  refine contDiffOn_id.congr fun x hx => ?_
  have hx' : copy k x ∈ range (copy l) := by simpa using hx
  simp [chart_apply_of_mem hx']

/-! ### The cover by the two copies -/

/-- Each copy of the line is a smooth map into the line with two origins. -/
theorem contMDiff_copy (k : Bool) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (copy k) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) (n := ∞)
    (IsManifold.subset_maximalAtlas (chart_mem_atlas k))
  rw [chart_target, contMDiffOn_univ] at h
  exact h

/-- The number under a point is a smooth function on each copy of the line. -/
theorem contMDiffOn_coord (k : Bool) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ coord
      (range (copy k)) := by
  have h := contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) (n := ∞)
    (IsManifold.subset_maximalAtlas (chart_mem_atlas k))
  rw [chart_source] at h
  exact h.congr fun p hp => (chart_apply_of_mem hp).symm

/-- The copy of index `k` of the line, as an open subset of the line with two origins. -/
def sheet (k : Bool) : TopologicalSpace.Opens TwoOriginLine :=
  ⟨range (copy k), (isOpenEmbedding_copy k).isOpen_range⟩

/-- The two copies of the line cover the line with two origins. -/
theorem sheet_sup_sheet : sheet false ⊔ sheet true = ⊤ := by
  refine eq_top_iff.2 fun p _ => ?_
  obtain ⟨k, x, rfl⟩ := exists_copy_eq p
  cases k
  · exact Or.inl (mem_range_self x)
  · exact Or.inr (mem_range_self x)

/-- Each copy of the line in the line with two origins is diffeomorphic to the line. -/
def sheetDiffeomorph (k : Bool) :
    sheet k ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))⟯
      EuclideanSpace ℝ (Fin 1) where
  toFun p := coord p.1
  invFun x := ⟨copy k x, mem_range_self x⟩
  left_inv := by rintro ⟨_, x, rfl⟩; rfl
  right_inv _ := rfl
  contMDiff_toFun := (contMDiffOn_coord k).comp_contMDiff contMDiff_subtype_val fun p => p.2
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_copy k)

/-! ### No good cover -/

/-- An open subset that is a copy of the line does not hold both origins: it is Hausdorff. -/
theorem not_mem_of_homeomorph {U : TopologicalSpace.Opens TwoOriginLine}
    (e : U ≃ₜ EuclideanSpace ℝ (Fin 1)) (h0 : copy false 0 ∈ U) : copy true 0 ∉ U := by
  intro h1
  have : T2Space U := e.symm.t2Space
  have hne : (⟨copy false 0, h0⟩ : U) ≠ ⟨copy true 0, h1⟩ := fun h =>
    copy_false_zero_ne (congrArg Subtype.val h)
  obtain ⟨V₀, V₁, hV₀, hV₁, m0, m1, hd⟩ := t2_separation hne
  obtain ⟨p, -, hp, -⟩ := exists_neg_pos_mem (U.isOpen.isOpenMap_subtype_val _ hV₀)
    (U.isOpen.isOpenMap_subtype_val _ hV₁) ⟨_, m0, rfl⟩ ⟨_, m1, rfl⟩
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hp
  have hab : a = b := Subtype.ext (ha'.trans hb'.symm)
  subst hab
  exact disjoint_left.mp hd ha hb

/-- The line with two origins has no good cover, already in the topological sense: no finite
family of open subsets covers it in such a way that every non-empty intersection of members is
homeomorphic to the line. -/
theorem not_exists_goodCover :
    ¬ ∃ (ι : Type) (_ : Fintype ι) (U : ι → TopologicalSpace.Opens TwoOriginLine), iSup U = ⊤ ∧
      ∀ S : Finset ι, S.Nonempty →
        ((S.inf U : TopologicalSpace.Opens TwoOriginLine) : Set TwoOriginLine).Nonempty →
          Nonempty ((S.inf U : TopologicalSpace.Opens TwoOriginLine) ≃ₜ
            EuclideanSpace ℝ (Fin 1)) := by
  classical
  rintro ⟨ι, _, U, hU, hP⟩
  have hmem : ∀ p : TwoOriginLine, ∃ i, p ∈ U i := fun p =>
    TopologicalSpace.Opens.mem_iSup.1 (hU ▸ TopologicalSpace.Opens.mem_top p)
  have hone : ∀ i, (U i : Set TwoOriginLine).Nonempty →
      Nonempty (U i ≃ₜ EuclideanSpace ℝ (Fin 1)) := fun i hi => by
    have h := hP {i} (Finset.singleton_nonempty i) (by rw [Finset.inf_singleton]; exact hi)
    rwa [Finset.inf_singleton] at h
  obtain ⟨i, hi⟩ := hmem (copy false 0)
  obtain ⟨j, hj⟩ := hmem (copy true 0)
  obtain ⟨ei⟩ := hone i ⟨_, hi⟩
  obtain ⟨ej⟩ := hone j ⟨_, hj⟩
  have hi' : copy true 0 ∉ U i := not_mem_of_homeomorph ei hi
  obtain ⟨p, q, hp, hq, hp0, hq0⟩ := exists_neg_pos_mem (U i).isOpen (U j).isOpen hi hj
  have hS : ({i, j} : Finset ι).inf U = U i ⊓ U j := by
    rw [Finset.inf_insert, Finset.inf_singleton]
  obtain ⟨e⟩ := hP {i, j} (Finset.insert_nonempty i {j}) (by rw [hS]; exact ⟨p, hp⟩)
  rw [hS] at e
  have hpre : IsPreconnected ((U i ⊓ U j : TopologicalSpace.Opens TwoOriginLine) :
      Set TwoOriginLine) := by
    have h1 : IsPreconnected (range (Subtype.val ∘ e.symm)) :=
      isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
    rwa [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_val] at h1
  have hsub : ((U i ⊓ U j : TopologicalSpace.Opens TwoOriginLine) : Set TwoOriginLine) ⊆
      {r | (coord r).ofLp 0 < 0} ∪ {r | 0 < (coord r).ofLp 0} := by
    intro r hr
    rcases lt_trichotomy ((coord r).ofLp 0) 0 with h | h | h
    · exact Or.inl h
    · rcases eq_origin_of_coord_eq_zero h with rfl | rfl
      · exact absurd hj (not_mem_of_homeomorph ej hr.2)
      · exact absurd hr.1 hi'
    · exact Or.inr h
  have hc : Continuous fun r : TwoOriginLine => (coord r).ofLp 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.comp
      continuous_coord
  obtain ⟨r, -, hr1, hr2⟩ := hpre _ _ (isOpen_lt hc continuous_const)
    (isOpen_lt continuous_const hc) hsub ⟨p, hp, hp0⟩ ⟨q, hq, hq0⟩
  exact lt_asymm (show (coord r).ofLp 0 < 0 from hr1) hr2

end TwoOriginLine
