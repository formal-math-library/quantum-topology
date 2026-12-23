/-
Inclusion and exclusion for the Euler characteristics of closed sets.
-/
import Canon.Lemmas.RealAlgebraic.Homology
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Mathlib.Analysis.Complex.Tietze

/-!
# The Euler characteristic of a union of two compact neighbourhood retracts

Let `A`, `B` and `A ∩ B` be compact neighbourhood retracts of a finite-dimensional real normed
space. The double mapping cylinder of `A ← A ∩ B → B` projects onto `A ∪ B` by a homotopy
equivalence, and two open sets cover it, so `χ(A ∪ B) + χ(A ∩ B) = χ(A) + χ(B)`.

## Main results

* `SkeinStructure.PlaneCurve.exists_retraction_cylinder`: the homotopy extension property of a
  pair of compact neighbourhood retracts.
* `SkeinStructure.PlaneCurve.eulerCharacteristic_union_add_inter`: inclusion and exclusion;
  `eulerCharacteristic_union_add_inter_of_finite` when only one of the two sets is known to be a
  neighbourhood retract.
-/

open Set Topology AlgebraicTopology RealAlgebraic
open scoped ContinuousMap

universe u

namespace SkeinStructure.PlaneCurve

variable {E : Type u}

section Segments

variable [TopologicalSpace E]

/-- A part of a subspace of `E × ℝ` that contains the segments from its points to the height `c`
and lies over `A`, all of whose points it contains at that height, is homotopy equivalent to
`A`. -/
theorem nonempty_homotopyEquiv_of_segments {Y : Set (E × ℝ)} (Q : Set Y) (A : Set E) (c : ℝ)
    (h₁ : ∀ p ∈ Q, (p : E × ℝ).1 ∈ A) (h₂ : ∀ x ∈ A, ∃ p ∈ Q, (p : E × ℝ) = (x, c))
    (h₃ : ∀ p ∈ Q, ∀ τ ∈ Icc (0 : ℝ) 1,
      ∃ q ∈ Q, (q : E × ℝ) = ((p : E × ℝ).1, (1 - τ) * (p : E × ℝ).2 + τ * c)) :
    Nonempty (Q ≃ₕ A) := by
  have hc : ∀ x ∈ A, ∃ h : (x, c) ∈ Y, (⟨(x, c), h⟩ : Y) ∈ Q := fun x hx => by
    obtain ⟨⟨p, hp⟩, hpQ, rfl⟩ := h₂ x hx
    exact ⟨hp, hpQ⟩
  have hs : ∀ p ∈ Q, ∀ τ ∈ Icc (0 : ℝ) 1,
      ∃ h : ((p : E × ℝ).1, (1 - τ) * (p : E × ℝ).2 + τ * c) ∈ Y, (⟨_, h⟩ : Y) ∈ Q :=
    fun p hp τ hτ => by
      obtain ⟨⟨q, hq⟩, hqQ, h⟩ := h₃ p hp τ hτ
      dsimp only at h
      subst h
      exact ⟨hq, hqQ⟩
  let down : C(Q, A) := ⟨fun p => ⟨(p : E × ℝ).1, h₁ _ p.2⟩, by fun_prop⟩
  let inv : C(A, Q) := ⟨fun x => ⟨⟨((x : E), c), (hc x x.2).1⟩, (hc x x.2).2⟩, by fun_prop⟩
  refine ⟨⟨down, inv, ⟨ContinuousMap.Homotopy.symm ?_⟩, ?_⟩⟩
  · exact
      { toFun := fun z => ⟨⟨_, (hs _ z.2.2 _ z.1.2).1⟩, (hs _ z.2.2 _ z.1.2).2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun p => by
          apply Subtype.ext
          apply Subtype.ext
          simp
        map_one_left := fun p => by
          apply Subtype.ext
          apply Subtype.ext
          simp [down, inv] }
  · exact ContinuousMap.Homotopic.refl _

end Segments

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The product of a neighbourhood retract with a height, or with an interval of heights, is a
neighbourhood retract. -/
theorem isNbhdRetract_prod_Icc {A : Set E} (hA : IsNbhdRetract A) {a b : ℝ} (hab : a ≤ b) :
    IsNbhdRetract (A ×ˢ Icc a b) := by
  obtain ⟨U, hU, hAU, r, hr, hrm, hrid⟩ := hA
  refine ⟨U ×ˢ univ, hU.prod isOpen_univ, prod_mono hAU (subset_univ _),
    fun p => (r p.1, (projIcc a b hab p.2 : ℝ)), ?_, fun p hp => ⟨hrm hp.1, (projIcc a b hab _).2⟩,
    fun p hp => Prod.ext (hrid hp.1) ?_⟩
  · exact (hr.comp continuousOn_fst fun p hp => hp.1).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).continuousOn
  · exact congrArg Subtype.val (projIcc_of_mem hab hp.2)

/-- **Homotopy extension.** For compact neighbourhood retracts `C ⊆ B` the cylinder of `B`
retracts onto the union of its bottom and the cylinder of `C`. -/
theorem exists_retraction_cylinder {B C : Set E} (hB : IsCompact B) (hC : IsClosed C)
    (hCB : C ⊆ B) (hrB : IsNbhdRetract B) (hrC : IsNbhdRetract C) :
    ∃ R : E × ℝ → E × ℝ, ContinuousOn R (B ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo R (B ×ˢ Icc (0 : ℝ) 1) (B ×ˢ Icc 0 0 ∪ C ×ˢ Icc 0 1) ∧
      EqOn R id (B ×ˢ Icc 0 0 ∪ C ×ˢ Icc 0 1) := by
  have : TietzeExtension.{u, u} (E × ℝ) := TietzeExtension.of_tvs ℝ
  set K := B ×ˢ Icc (0 : ℝ) 0 ∪ C ×ˢ Icc (0 : ℝ) 1
  have hK : IsNbhdRetract K := by
    refine IsNbhdRetract.union (hB.isClosed.prod isClosed_Icc) (hC.prod isClosed_Icc)
      (isNbhdRetract_prod_Icc hrB le_rfl) (isNbhdRetract_prod_Icc hrC zero_le_one) ?_
    rw [prod_inter_prod, inter_eq_self_of_subset_right hCB,
      inter_eq_self_of_subset_left (Icc_subset_Icc le_rfl zero_le_one)]
    exact isNbhdRetract_prod_Icc hrC le_rfl
  obtain ⟨W, hW, hKW, r, hr, hrm, hrid⟩ := hK
  set F := Prod.fst '' ((B ×ˢ Icc (0 : ℝ) 1) \ W)
  have hF : IsClosed F := (((hB.prod isCompact_Icc).diff hW).image continuous_fst).isClosed
  have hFC : Disjoint F C := by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨x, s⟩, ⟨hp, hpW⟩, rfl⟩ hx
    exact hpW (hKW (Or.inr ⟨hx, hp.2⟩))
  obtain ⟨l, hl₀, hl₁, hl⟩ := exists_continuous_zero_one_of_isClosed hF hC hFC
  have hW' : MapsTo (fun p : E × ℝ => (p.1, p.2 * l p.1)) (B ×ˢ Icc (0 : ℝ) 1) W := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    by_cases h : x ∈ F
    · refine hKW (Or.inl ⟨hx, ?_⟩)
      simp [hl₀ h]
    · by_contra hn
      exact h ⟨(x, s * l x), ⟨⟨hx, mul_nonneg hs.1 (hl x).1, mul_le_one₀ hs.2 (hl x).1 (hl x).2⟩,
        hn⟩, rfl⟩
  refine ⟨fun p => r (p.1, p.2 * l p.1), hr.comp (by fun_prop) hW', fun p hp => hrm (hW' hp), ?_⟩
  rintro ⟨x, s⟩ (⟨hx, hs⟩ | ⟨hx, hs⟩)
  · obtain rfl : s = 0 := by simpa using hs
    show r (x, 0 * l x) = (x, 0)
    rw [zero_mul]
    exact hrid (Or.inl ⟨hx, hs⟩)
  · show r (x, s * l x) = (x, s)
    rw [hl₁ hx, Pi.one_apply, mul_one]
    exact hrid (Or.inr ⟨hx, hs⟩)

/-- The double mapping cylinder of `A ← A ∩ B → B`. -/
def doubleCylinder (A B : Set E) : Set (E × ℝ) :=
  A ×ˢ Icc 0 0 ∪ ((A ∩ B) ×ˢ Icc 0 1 ∪ B ×ˢ Icc 1 1)

/-- The double mapping cylinder of compact neighbourhood retracts is homotopy equivalent to
their union. -/
theorem nonempty_homotopyEquiv_doubleCylinder {A B : Set E} (hA : IsCompact A)
    (hB : IsCompact B) (hrB : IsNbhdRetract B) (hrC : IsNbhdRetract (A ∩ B)) :
    Nonempty (doubleCylinder A B ≃ₕ ↥(A ∪ B)) := by
  classical
  obtain ⟨R, hR, hRm, hRid⟩ := exists_retraction_cylinder hB (hA.isClosed.inter hB.isClosed)
    inter_subset_right hrB hrC
  set Y := doubleCylinder A B
  have hYA : ∀ p ∈ Y, p.1 ∈ A → p.1 ∈ A ∩ B ∧ p.2 ∈ Icc (0 : ℝ) 1 ∨ p.2 = 0 := by
    rintro p (hp | hp | hp) hpA
    · exact Or.inr (le_antisymm hp.2.2 hp.2.1)
    · exact Or.inl hp
    · exact Or.inl ⟨⟨hpA, hp.1⟩, zero_le_one.trans hp.2.1, hp.2.2⟩
  have hYB : ∀ p ∈ Y, p.1 ∉ A → p.1 ∈ B ∧ p.2 = 1 := by
    rintro p (hp | hp | hp) hpA
    · exact absurd hp.1 hpA
    · exact absurd hp.1.1 hpA
    · exact ⟨hp.1, le_antisymm hp.2.2 hp.2.1⟩
  have hflip : ∀ q : E × ℝ, q ∈ B ×ˢ Icc (0 : ℝ) 0 ∪ (A ∩ B) ×ˢ Icc 0 1 → (q.1, 1 - q.2) ∈ Y := by
    rintro q (⟨hq, h⟩ | ⟨hq, h⟩)
    · exact Or.inr (Or.inr ⟨hq, by linarith [h.2], by linarith [h.1]⟩)
    · exact Or.inr (Or.inl ⟨hq, by linarith [h.2], by linarith [h.1]⟩)
  -- the homotopy from the identity of the cylinder
  let H : ℝ × (E × ℝ) → E × ℝ := fun z =>
    if z.2.1 ∈ A then (z.2.1, min z.2.2 (1 - z.1))
    else ((R (z.2.1, z.1)).1, 1 - (R (z.2.1, z.1)).2)
  have hHm : MapsTo H (Icc (0 : ℝ) 1 ×ˢ Y) Y := by
    rintro ⟨τ, p⟩ ⟨hτ, hp⟩
    by_cases h : p.1 ∈ A
    · simp only [H, if_pos h]
      rcases hYA p hp h with ⟨hC, hs⟩ | hs
      · exact Or.inr (Or.inl ⟨hC, le_min hs.1 (by linarith [hτ.2]), min_le_of_left_le hs.2⟩)
      · refine Or.inl ⟨h, ?_⟩
        simp [hs, hτ.2]
    · simp only [H, if_neg h]
      exact hflip _ (hRm ⟨(hYB p hp h).1, hτ⟩)
  have hHA : EqOn H (fun z => (z.2.1, min z.2.2 (1 - z.1)))
      ((Icc (0 : ℝ) 1 ×ˢ Y) ∩ {z | z.2.1 ∈ A}) := fun z hz => if_pos hz.2
  have hHB : EqOn H (fun z => ((R (z.2.1, z.1)).1, 1 - (R (z.2.1, z.1)).2))
      (Icc (0 : ℝ) 1 ×ˢ (B ×ˢ Icc 1 1)) := by
    rintro ⟨τ, x, s⟩ ⟨hτ, hx, hs⟩
    obtain rfl : s = 1 := le_antisymm hs.2 hs.1
    by_cases h : x ∈ A
    · simp only [H, if_pos h]
      rw [hRid (x := (x, τ)) (Or.inr ⟨⟨h, hx⟩, hτ⟩)]
      simp [hτ.1]
    · simp only [H, if_neg h]
  have hHc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Y) := by
    have hY : IsClosed Y :=
      (hA.isClosed.prod isClosed_Icc).union (((hA.isClosed.inter hB.isClosed).prod
        isClosed_Icc).union (hB.isClosed.prod isClosed_Icc))
    refine (ContinuousOn.union_of_isClosed ((by fun_prop : ContinuousOn _ _).congr hHA)
      (ContinuousOn.congr ?_ hHB)
      ((isClosed_Icc.prod hY).inter (hA.isClosed.preimage (by fun_prop)))
      (isClosed_Icc.prod (hB.isClosed.prod isClosed_Icc))).mono ?_
    · have h : ContinuousOn (fun z : ℝ × (E × ℝ) => R (z.2.1, z.1))
          (Icc (0 : ℝ) 1 ×ˢ (B ×ˢ Icc 1 1)) :=
        hR.comp (by fun_prop) fun z hz => ⟨hz.2.1, hz.1⟩
      exact (continuousOn_fst.comp h (mapsTo_univ _ _)).prodMk
        (continuousOn_const.sub (continuousOn_snd.comp h (mapsTo_univ _ _)))
    · rintro ⟨τ, p⟩ ⟨hτ, hp⟩
      by_cases h : p.1 ∈ A
      · exact Or.inl ⟨⟨hτ, hp⟩, h⟩
      · exact Or.inr ⟨hτ, (hYB p hp h).1, (hYB p hp h).2.ge, (hYB p hp h).2.le⟩
  -- the inverse
  let lev : E → E × ℝ := fun x => if x ∈ A then (x, 0) else (x, 1)
  have hlev : ∀ x ∈ A ∪ B, lev x ∈ Y := fun x hx => by
    by_cases h : x ∈ A
    · simp only [lev, if_pos h]
      exact Or.inl ⟨h, left_mem_Icc.2 le_rfl⟩
    · simp only [lev, if_neg h]
      exact Or.inr (Or.inr ⟨hx.resolve_left h, left_mem_Icc.2 le_rfl⟩)
  have hlev₁ : ∀ x, (lev x).1 = x := fun x => by
    by_cases h : x ∈ A <;> simp [lev, h]
  let G : ℝ × E → E × ℝ := fun z => H (z.1, lev z.2)
  have hGA : EqOn G (fun z => (z.2, min 0 (1 - z.1))) (Icc (0 : ℝ) 1 ×ˢ A) := fun z hz => by
    simp only [G, H, lev, if_pos hz.2]
  have hGB : EqOn (fun z => (G z).1) (fun z => (R (z.2, z.1)).1) (Icc (0 : ℝ) 1 ×ˢ B) := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    by_cases h : x ∈ A
    · simp only [G, H, lev, if_pos h]
      exact (congrArg Prod.fst (hRid (x := (x, τ)) (Or.inr ⟨⟨h, hx⟩, hτ⟩))).symm
    · simp only [G, H, lev, if_neg h]
  have hGm : MapsTo G (Icc (0 : ℝ) 1 ×ˢ (A ∪ B)) Y := fun z hz => hHm ⟨hz.1, hlev _ hz.2⟩
  have hYX : ∀ p ∈ Y, p.1 ∈ A ∪ B := by
    rintro p (hp | hp | hp)
    exacts [Or.inl hp.1, Or.inl hp.1.1, Or.inr hp.1]
  have hG₁c : ContinuousOn (fun x => G (1, x)) (A ∪ B) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA.isClosed hB.isClosed
    · exact ((by fun_prop : Continuous fun x : E => (x, min (0 : ℝ) (1 - 1))).continuousOn).congr
        fun x hx => hGA ⟨right_mem_Icc.2 zero_le_one, hx⟩
    · have h : ContinuousOn (fun x : E => R (x, 1)) B :=
        hR.comp (by fun_prop) fun x hx => ⟨hx, right_mem_Icc.2 zero_le_one⟩
      have h2 : ContinuousOn (fun x : E => ((R (x, 1)).1, 1 - (R (x, 1)).2)) B :=
        (continuousOn_fst.comp h (mapsTo_univ _ _)).prodMk
          (continuousOn_const.sub (continuousOn_snd.comp h (mapsTo_univ _ _)))
      refine h2.congr fun x hx => ?_
      refine (Eq.trans ?_
        (hHB (x := (1, x, 1)) ⟨right_mem_Icc.2 zero_le_one, hx, left_mem_Icc.2 le_rfl⟩))
      by_cases h' : x ∈ A <;> simp [G, H, lev, h']
  have hGc : ContinuousOn (fun z => (G z).1) (Icc (0 : ℝ) 1 ×ˢ (A ∪ B)) := by
    rw [prod_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hA.isClosed)
      (isClosed_Icc.prod hB.isClosed)
    · exact continuousOn_snd.congr fun z hz => congrArg Prod.fst (hGA hz)
    · refine (continuousOn_fst.comp (hR.comp (by fun_prop) fun z hz => ⟨hz.2, hz.1⟩)
        (mapsTo_univ _ _)).congr hGB
  let π : C(Y, ↥(A ∪ B)) := ⟨fun p => ⟨(p : E × ℝ).1, hYX _ p.2⟩, by fun_prop⟩
  let g : C(↥(A ∪ B), Y) := ⟨fun x => ⟨G (1, x), hGm ⟨right_mem_Icc.2 zero_le_one, x.2⟩⟩,
    (hG₁c.domRestrict.congr fun x => rfl).subtype_mk _⟩
  refine ⟨⟨π, g, ⟨ContinuousMap.Homotopy.symm ?_⟩, ⟨ContinuousMap.Homotopy.symm ?_⟩⟩⟩
  · exact
      { toFun := fun z => ⟨H (z.1, z.2), hHm ⟨z.1.2, z.2.2⟩⟩
        continuous_toFun := (hHc.comp_continuous (by fun_prop) fun z => ⟨z.1.2, z.2.2⟩).subtype_mk _
        map_zero_left := fun p => by
          apply Subtype.ext
          by_cases h : (p : E × ℝ).1 ∈ A
          · rcases hYA p p.2 h with ⟨-, hs⟩ | hs
            · simp [H, h, hs.2]
            · simp [H, h, hs, Prod.ext_iff]
          · obtain ⟨hx, hs⟩ := hYB p p.2 h
            simp only [H, if_neg h, Icc.coe_zero]
            rw [hRid (x := ((p : E × ℝ).1, (0 : ℝ))) (Or.inl ⟨hx, left_mem_Icc.2 le_rfl⟩)]
            simp [← hs]
        map_one_left := fun p => by
          apply Subtype.ext
          by_cases h : (p : E × ℝ).1 ∈ A
          · have hs : 0 ≤ (p : E × ℝ).2 := by
              rcases hYA p p.2 h with ⟨-, hs⟩ | hs
              exacts [hs.1, hs.ge]
            simp [H, G, lev, π, g, h, hs]
          · simp [H, G, lev, π, g, h] }
  · exact
      { toFun := fun z => ⟨(G (z.1, z.2)).1, hYX _ (hGm ⟨z.1.2, z.2.2⟩)⟩
        continuous_toFun := (hGc.comp_continuous (by fun_prop) fun z => ⟨z.1.2, z.2.2⟩).subtype_mk _
        map_zero_left := fun x => by
          apply Subtype.ext
          by_cases h : (x : E) ∈ A
          · simp [H, G, lev, h]
          · simp only [G, H, lev, if_neg h, Icc.coe_zero]
            rw [hRid (x := ((x : E), (0 : ℝ))) (Or.inl ⟨x.2.resolve_left h, left_mem_Icc.2 le_rfl⟩)]
            rfl
        map_one_left := fun x => rfl }

omit [FiniteDimensional ℝ E] in
/-- The homology of a compact neighbourhood retract is of finite type. -/
theorem exists_isHomologyFinite_of_isNbhdRetract {K : Set E} (hK : IsCompact K)
    (hr : IsNbhdRetract K) : ∃ N, IsHomologyFinite K N := by
  obtain ⟨U, hU, hKU, r, hr, hrm, hrid⟩ := hr
  exact exists_isHomologyFinite_of_retraction hK hU hKU
    ⟨fun p => ⟨r p, hrm p.2⟩, hr.domRestrict.subtype_mk _⟩ fun p => Subtype.ext (hrid p.2)

/-- **Inclusion and exclusion** for a compact set with homology of finite type and a compact
neighbourhood retract that meet in a neighbourhood retract. -/
theorem eulerCharacteristic_union_add_inter_of_finite {A B : Set E} (hA : IsCompact A)
    (hB : IsCompact B) (hfA : ∃ N, IsHomologyFinite A N) (hrB : IsNbhdRetract B)
    (hrC : IsNbhdRetract (A ∩ B)) :
    (∃ N, IsHomologyFinite ↥(A ∪ B) N) ∧
      eulerCharacteristic ↥(A ∪ B) + eulerCharacteristic ↥(A ∩ B) =
        eulerCharacteristic A + eulerCharacteristic B := by
  obtain ⟨a, ha⟩ := hfA
  obtain ⟨b, hb⟩ := exists_isHomologyFinite_of_isNbhdRetract hB hrB
  obtain ⟨c, hc⟩ := exists_isHomologyFinite_of_isNbhdRetract (hA.inter hB) hrC
  obtain ⟨e⟩ := nonempty_homotopyEquiv_doubleCylinder hA hB hrB hrC
  set Y := doubleCylinder A B
  set U : Set Y := {p | (p : E × ℝ).2 < 2 / 3} with hUdef
  set V : Set Y := {p | 1 / 3 < (p : E × ℝ).2} with hVdef
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hVo : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨eU⟩ := nonempty_homotopyEquiv_of_segments U A 0
    (fun p hp => by
      rcases p.2 with h | h | h
      · exact h.1
      · exact h.1.1
      · exact absurd hp (by simp only [hUdef, mem_ofPred_eq]; linarith [h.2.1]))
    (fun x hx => ⟨⟨(x, 0), Or.inl ⟨hx, left_mem_Icc.2 le_rfl⟩⟩, by norm_num [hUdef], rfl⟩)
    (fun p hp τ hτ => by
      simp only [hUdef, mem_ofPred_eq] at hp
      refine ⟨⟨_, ?_⟩, ?_, rfl⟩
      · rcases p.2 with h | h | h
        · exact Or.inl ⟨h.1, by simp [le_antisymm h.2.2 h.2.1]⟩
        · exact Or.inr (Or.inl ⟨h.1,
            by nlinarith [hτ.1, hτ.2, h.2.1], by nlinarith [hτ.1, hτ.2, h.2.1, h.2.2]⟩)
        · linarith [h.2.1]
      · rcases p.2 with h | h | h <;> simp only [hUdef, mem_ofPred_eq] <;>
          nlinarith [hτ.1, hτ.2, h.2.1, h.2.2])
  obtain ⟨eV⟩ := nonempty_homotopyEquiv_of_segments V B 1
    (fun p hp => by
      rcases p.2 with h | h | h
      · exact absurd hp (by simp only [hVdef, mem_ofPred_eq]; linarith [h.2.2])
      · exact h.1.2
      · exact h.1)
    (fun x hx => ⟨⟨(x, 1), Or.inr (Or.inr ⟨hx, left_mem_Icc.2 le_rfl⟩)⟩, by norm_num [hVdef],
      rfl⟩)
    (fun p hp τ hτ => by
      simp only [hVdef, mem_ofPred_eq] at hp
      refine ⟨⟨_, ?_⟩, ?_, rfl⟩
      · rcases p.2 with h | h | h
        · linarith [h.2.2]
        · exact Or.inr (Or.inl ⟨h.1,
            by nlinarith [hτ.1, hτ.2, h.2.1], by nlinarith [hτ.1, hτ.2, h.2.1, h.2.2]⟩)
        · exact Or.inr (Or.inr ⟨h.1, by simp [le_antisymm h.2.2 h.2.1]⟩)
      · simp only [hVdef, mem_ofPred_eq]
        rcases hτ.1.eq_or_lt with rfl | hpos
        · simpa using hp
        · nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) (sub_nonneg.2 hp.le), hpos])
  obtain ⟨eI⟩ := nonempty_homotopyEquiv_of_segments (U ∩ V) (A ∩ B) (1 / 2)
    (fun p hp => by
      simp only [hUdef, hVdef, mem_inter_iff, mem_ofPred_eq] at hp
      rcases p.2 with h | h | h
      · linarith [h.2.2]
      · exact h.1
      · linarith [h.2.1])
    (fun x hx => ⟨⟨(x, 1 / 2), Or.inr (Or.inl ⟨hx, by norm_num, by norm_num⟩)⟩,
      by norm_num [hUdef, hVdef], rfl⟩)
    (fun p hp τ hτ => by
      simp only [hUdef, hVdef, mem_inter_iff, mem_ofPred_eq] at hp
      refine ⟨⟨_, ?_⟩, ?_, rfl⟩
      · rcases p.2 with h | h | h
        · linarith [h.2.2]
        · exact Or.inr (Or.inl ⟨h.1,
            by nlinarith [hτ.1, hτ.2, hp.2], by nlinarith [hτ.1, hτ.2, hp.1]⟩)
        · linarith [h.2.1]
      · simp only [hUdef, hVdef, mem_inter_iff, mem_ofPred_eq]
        constructor <;> nlinarith [hτ.1, hτ.2, hp.1, hp.2])
  obtain ⟨h₁, h₂⟩ := IsHomologyFinite.of_cover U V
    (by
      rw [hUo.interior_eq, hVo.interior_eq, eq_univ_iff_forall]
      exact fun p => (lt_or_ge (p : E × ℝ).2 (2 / 3)).imp_right fun h => by
        simp only [hVdef, mem_ofPred_eq]
        linarith)
    ((ha.mono (le_max_left a (max b c))).of_homotopyEquiv eU)
    ((hb.mono (le_max_of_le_right (le_max_left b c))).of_homotopyEquiv eV)
    ((hc.mono (le_max_of_le_right (le_max_right b c))).of_homotopyEquiv eI)
  refine ⟨⟨_, h₁.of_homotopyEquiv e.symm⟩, ?_⟩
  rw [← eulerCharacteristic_eq_of_homotopyEquiv e, h₂,
    eulerCharacteristic_eq_of_homotopyEquiv eU, eulerCharacteristic_eq_of_homotopyEquiv eV,
    eulerCharacteristic_eq_of_homotopyEquiv eI]
  ring

/-- **Inclusion and exclusion for compact neighbourhood retracts.** -/
theorem eulerCharacteristic_union_add_inter {A B : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (hrA : IsNbhdRetract A) (hrB : IsNbhdRetract B) (hrC : IsNbhdRetract (A ∩ B)) :
    (∃ N, IsHomologyFinite ↥(A ∪ B) N) ∧
      eulerCharacteristic ↥(A ∪ B) + eulerCharacteristic ↥(A ∩ B) =
        eulerCharacteristic A + eulerCharacteristic B :=
  eulerCharacteristic_union_add_inter_of_finite hA hB
    (exists_isHomologyFinite_of_isNbhdRetract hA hrA) hrB hrC

end SkeinStructure.PlaneCurve
