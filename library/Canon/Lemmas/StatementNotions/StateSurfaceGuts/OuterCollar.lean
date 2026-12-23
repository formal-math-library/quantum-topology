/-
Bicollars from an annulus and the collar of the edges of the rest.
-/
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Prolonging an annulus beyond its edges

Let a space be the union of a closed set `P` and of an annulus `C × [-1, 1]` that meets `P` in its
edges.  If the edges have a collar in `P`, the annulus is prolonged by the collar to an open
embedding of `C × ℝ`.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_prolonged_annulus`
-/

open Set Filter Topology

noncomputable section

namespace StatementNotions.StateSurfaceGuts

variable {B C : Type*} [TopologicalSpace B] [T2Space B] [TopologicalSpace C] [CompactSpace C]

/-- An injective continuous map of `C × ℝ` that carries large bands to open sets is an open
embedding. -/
theorem isOpenEmbedding_of_isOpen_band {a : C × ℝ → B} (ha : Continuous a)
    (hi : Function.Injective a) (hO : ∀ R > 1, IsOpen (a '' (univ ×ˢ Ioo (-R) R))) :
    IsOpenEmbedding a := by
  refine .of_continuous_injective_isOpenMap ha hi fun U hU => ?_
  have key : a '' U = ⋃ R ∈ Ioi (1 : ℝ),
      a '' (univ ×ˢ Ioo (-R) R) \ a '' ((univ ×ˢ Icc (-R) R) \ U) := by
    ext b
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨c, x⟩, hx, rfl⟩
      refine ⟨|x| + 2, by simp only [mem_Ioi]; linarith [abs_nonneg x],
        ⟨(c, x), ⟨trivial, ?_⟩, rfl⟩, ?_⟩
      · exact abs_lt.1 (by linarith)
      · rintro ⟨z, hz, e⟩
        exact hz.2 (hi e ▸ hx)
    · rintro ⟨R, -, ⟨z, hz, rfl⟩, hn⟩
      refine ⟨z, not_not.1 fun hU' => hn ⟨z, ⟨⟨trivial, Ioo_subset_Icc_self hz.2⟩, hU'⟩, rfl⟩, rfl⟩
  rw [key]
  exact isOpen_biUnion fun R hR => (hO R hR).sdiff
    ((((isCompact_univ.prod isCompact_Icc).diff hU).image ha).isClosed)

/-- The height in the collar of a coordinate beyond the edges. -/
private def outerHeight (x : ℝ) : Ico (0 : ℝ) 1 :=
  ⟨1 - (max |x| 1)⁻¹, sub_nonneg.2 (inv_le_one_of_one_le₀ (le_max_right _ _)),
    sub_lt_self _ (inv_pos.2 (one_pos.trans_le (le_max_right _ _)))⟩

private theorem outerHeight_of_le {x : ℝ} (hx : |x| ≤ 1) : outerHeight x = ⟨0, by simp⟩ :=
  Subtype.ext (by simp [outerHeight, max_eq_right hx])

private theorem outerHeight_lt_iff {x y : ℝ} (hx : 1 ≤ |x|) (hy : 1 ≤ |y|) :
    outerHeight x < outerHeight y ↔ |x| < |y| := by
  show 1 - (max |x| 1)⁻¹ < 1 - (max |y| 1)⁻¹ ↔ _
  rw [max_eq_left hx, max_eq_left hy, sub_lt_sub_iff_left,
    inv_lt_inv₀ (one_pos.trans_le hy) (one_pos.trans_le hx)]

private theorem continuous_outerHeight : Continuous outerHeight := by
  refine Continuous.subtype_mk (continuous_const.sub (Continuous.inv₀ (by fun_prop) fun x => ?_)) _
  exact (one_pos.trans_le (le_max_right _ _)).ne'

/-- **Prolonging an annulus.** -/
theorem exists_prolonged_annulus {P : Set B} (hP : IsClosed P) {A : C × Icc (-1 : ℝ) 1 → B}
    (hA : Continuous A) (hAi : Function.Injective A) (hcov : ∀ b, b ∈ P ∨ b ∈ range A)
    (hAP : ∀ a, A a ∈ P ↔ |(a.2 : ℝ)| = 1) {k : {b : P // (b : B) ∈ range A} × Ico (0 : ℝ) 1 → P}
    (hk : IsOpenEmbedding k) (hk0 : ∀ b, k (b, ⟨0, by simp⟩) = b.1) :
    ∃ a : C × ℝ → B, IsOpenEmbedding a ∧ ∀ z : C × Icc (-1 : ℝ) 1, a (z.1, z.2) = A z := by
  let base : C × ℝ → B := fun z => A (z.1, projIcc (-1) 1 (by norm_num) z.2)
  have hbase : Continuous base := hA.comp
    (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have hproj : ∀ x : ℝ, 1 ≤ |x| → |(projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ)| = 1 := fun x hx => by
    rcases le_abs.1 hx with h | h
    · rw [projIcc_of_right_le _ h]
      simp
    · rw [projIcc_of_le_left _ (by linarith)]
      simp
  have hout : ∀ z : C × ℝ, 1 ≤ |z.2| → base z ∈ P := fun z hz => (hAP _).2 (hproj _ hz)
  classical
  let a : C × ℝ → B := fun z => if h : 1 ≤ |z.2| then
    k (⟨⟨base z, hout z h⟩, mem_range_self _⟩, outerHeight z.2) else base z
  have hin : ∀ z : C × ℝ, |z.2| ≤ 1 → a z = base z := fun z hz => by
    by_cases h : 1 ≤ |z.2|
    · simp only [a, dif_pos h, outerHeight_of_le hz, hk0]
    · exact dif_neg h
  have hk' : ∀ z : C × ℝ, ∀ h : 1 ≤ |z.2|,
      a z = k (⟨⟨base z, hout z h⟩, mem_range_self _⟩, outerHeight z.2) := fun z h => dif_pos h
  have ha : Continuous a := by
    have h : {z : C × ℝ | 1 ≤ |z.2|} ∪ {z | |z.2| ≤ 1} = univ :=
      eq_univ_of_forall fun z => le_total (1 : ℝ) |z.2|
    rw [← continuousOn_univ, ← h]
    refine ContinuousOn.union_of_isClosed ?_ (hbase.continuousOn.congr hin)
      (isClosed_le continuous_const (by fun_prop)) (isClosed_le (by fun_prop) continuous_const)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (hk.continuous.comp (Continuous.prodMk
      (((hbase.comp continuous_subtype_val).subtype_mk fun z => hout z.1 z.2).subtype_mk
        fun z => mem_range_self _) (continuous_outerHeight.comp
          (continuous_snd.comp continuous_subtype_val))))).congr fun z => ?_
    exact (hk' z.1 z.2).symm
  have hP' : ∀ z : C × ℝ, a z ∈ P ↔ 1 ≤ |z.2| := fun z => by
    by_cases h : 1 ≤ |z.2|
    · rw [hk' z h]
      exact ⟨fun _ => h, fun _ => (k _).2⟩
    · rw [hin z (not_le.1 h).le]
      have hz : z.2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 (not_le.1 h).le
      rw [hAP]
      simp only [projIcc_of_mem _ hz]
      exact ⟨fun h => h.ge, fun h' => absurd h' h⟩
  have hi : Function.Injective a := by
    intro z z' e
    by_cases h : 1 ≤ |z.2|
    · have h' : 1 ≤ |z'.2| := (hP' z').1 (e ▸ (hP' z).2 h)
      rw [hk' z h, hk' z' h'] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hk.injective (Subtype.ext e))
      obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (hAi (congrArg (fun b => b.1.1) e1))
      refine Prod.ext e3 ?_
      have e5 : |z.2| = |z'.2| := le_antisymm
        (not_lt.1 fun hlt => ((outerHeight_lt_iff h' h).2 hlt).ne e2.symm)
        (not_lt.1 fun hlt => ((outerHeight_lt_iff h h').2 hlt).ne e2)
      rcases abs_eq_abs.1 e5 with e6 | e6
      · exact e6
      · have e7 : (projIcc (-1 : ℝ) 1 (by norm_num) z.2 : ℝ) =
          projIcc (-1 : ℝ) 1 (by norm_num) z'.2 := congrArg Subtype.val e4
        rcases le_abs.1 h with h0 | h0
        · rw [projIcc_of_right_le _ h0, projIcc_of_le_left _ (by linarith)] at e7
          norm_num at e7
        · rw [projIcc_of_le_left _ (by linarith), projIcc_of_right_le _ (by linarith)] at e7
          norm_num at e7
    · have h' : ¬ 1 ≤ |z'.2| := fun h' => h ((hP' z).1 (e ▸ (hP' z').2 h'))
      rw [hin z (not_le.1 h).le, hin z' (not_le.1 h').le] at e
      obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (hAi e)
      simp only [projIcc_of_mem _ (abs_le.1 (not_le.1 h).le),
        projIcc_of_mem _ (abs_le.1 (not_le.1 h').le)] at e4
      exact Prod.ext e3 (congrArg Subtype.val e4)
  refine ⟨a, isOpenEmbedding_of_isOpen_band ha hi fun R hR => ?_, fun z => ?_⟩
  · have hR0 : |R| = R := abs_of_pos (one_pos.trans hR)
    have hO : IsOpen (k '' {q | q.2 < outerHeight R}) :=
      hk.isOpenMap _ (isOpen_lt continuous_snd continuous_const)
    convert (hP.isClosedEmbedding_subtypeVal.isClosedMap _ hO.isClosed_compl).isOpen_compl using 1
    ext b
    constructor
    · rintro ⟨z, ⟨-, hz⟩, rfl⟩ ⟨b, hb, e⟩
      have h : 1 ≤ |z.2| := (hP' z).1 (e ▸ b.2)
      rw [hk' z h] at e
      refine hb ⟨_, ?_, (Subtype.ext e).symm⟩
      exact (outerHeight_lt_iff h (hR.le.trans hR0.ge)).2 ((abs_lt.2 hz).trans_eq hR0.symm)
    · intro hb
      by_cases hbP : b ∈ P
      · obtain ⟨⟨⟨⟨b', h0⟩, hb'⟩, r⟩, hr, e⟩ :=
          not_not.1 fun h => hb ⟨⟨b, hbP⟩, h, rfl⟩
        obtain ⟨⟨c, y⟩, hcy : A (c, y) = b'⟩ := id hb'
        subst hcy
        have hy : |(y : ℝ)| = 1 := (hAP _).1 h0
        have hr1 : 0 < 1 - (r : ℝ) := sub_pos.2 r.2.2
        have ht : 1 ≤ (1 - (r : ℝ))⁻¹ := (one_le_inv₀ hr1).2 (by linarith [r.2.1])
        set x : ℝ := y * (1 - (r : ℝ))⁻¹ with hx
        have hx' : |x| = (1 - (r : ℝ))⁻¹ := by
          rw [hx, abs_mul, hy, one_mul, abs_of_pos (inv_pos.2 hr1)]
        have hxr : outerHeight x = r := Subtype.ext <| by
          show 1 - (max |x| 1)⁻¹ = r
          rw [hx', max_eq_left ht, inv_inv, sub_sub_cancel]
        have hxy : projIcc (-1 : ℝ) 1 (by norm_num) x = y := by
          rcases (abs_eq zero_le_one).1 hy with h | h
          · rw [projIcc_of_right_le _ (by rw [hx, h, one_mul]; exact ht)]
            exact Subtype.ext h.symm
          · rw [projIcc_of_le_left _ (by rw [hx, h]; linarith)]
            exact Subtype.ext h.symm
        have h1 : 1 ≤ |x| := ht.trans hx'.ge
        refine ⟨(c, x), ⟨trivial, abs_lt.1 ?_⟩, ?_⟩
        · exact ((outerHeight_lt_iff h1 (hR.le.trans hR0.ge)).1 (hxr ▸ hr)).trans_eq hR0
        · rw [hk' _ h1]
          refine (congrArg (fun q => (k q : B)) ?_).trans (congrArg Subtype.val e)
          exact Prod.ext (Subtype.ext (Subtype.ext (congrArg (fun y => A (c, y)) hxy))) hxr
      · obtain ⟨⟨c, y⟩, rfl⟩ := (hcov b).resolve_left hbP
        refine ⟨(c, y), ⟨trivial, by linarith [y.2.1], by linarith [y.2.2]⟩, ?_⟩
        rw [hin (c, y) (abs_le.2 y.2)]
        exact congrArg A (Prod.ext rfl (projIcc_val (by norm_num) y))
  · rw [hin (z.1, z.2) (abs_le.2 z.2.2)]
    exact congrArg A (Prod.ext rfl (projIcc_val (by norm_num) z.2))

end StatementNotions.StateSurfaceGuts
