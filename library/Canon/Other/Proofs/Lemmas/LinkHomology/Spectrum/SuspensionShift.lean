import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CohomologyShift
import Canon.Other.Proofs.LinkHomology.Spectrum.Desuspension
import Mathlib.Topology.Algebra.Order.Field

/-!
# The suspension isomorphism modulo two

For a well-pointed space the `N`-fold reduced suspension is well-pointed, and its cohomology
modulo two is that of the space moved up by `N` degrees, with the same second Steenrod squares.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon.ModTwoCochain

open Canon.LinkHomology

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P] {N : ℕ}

/-- The lower collar of the interval. -/
def lowCollar : Set I := {u | (u : ℝ) < 1 / 3}

/-- The upper collar of the interval. -/
def highCollar : Set I := {u | 2 / 3 < (u : ℝ)}

theorem isOpen_lowCollar : IsOpen lowCollar :=
  isOpen_lt continuous_subtype_val continuous_const

theorem isOpen_highCollar : IsOpen highCollar :=
  isOpen_lt continuous_const continuous_subtype_val

/-- The time clamped to the interval. -/
def clamp (s : ℝ) : ℝ := max 0 (min s 1)

theorem clamp_mem (s : ℝ) : 0 ≤ clamp s ∧ clamp s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

@[fun_prop]
theorem continuous_clamp : Continuous clamp := by
  unfold clamp; fun_prop

/-- The homotopy of the interval that pushes both collars onto the end points. -/
def squeeze : C(I × ℝ, I) :=
  ⟨fun z => Set.projIcc 0 1 zero_le_one
      (((z.1 : ℝ) - clamp z.2 / 3) / (1 - 2 * clamp z.2 / 3)), by
    refine continuous_projIcc.comp ?_
    refine Continuous.div₀ (by fun_prop) (by fun_prop) fun z => ?_
    have := clamp_mem z.2
    linarith⟩

theorem squeeze_pos (s : ℝ) : 0 < 1 - 2 * clamp s / 3 := by
  have := clamp_mem s
  linarith

theorem squeeze_zero (u : I) : squeeze (u, 0) = u := by
  show Set.projIcc (0 : ℝ) 1 zero_le_one (((u : ℝ) - clamp 0 / 3) / (1 - 2 * clamp 0 / 3)) = u
  rw [show clamp 0 = 0 by simp [clamp]]
  simp [Set.projIcc_of_mem (zero_le_one : (0 : ℝ) ≤ 1) u.2]

theorem squeeze_end {u : I} (h : u = 0 ∨ u = 1) (s : ℝ) : squeeze (u, s) = u := by
  have hp := squeeze_pos s
  have hc := clamp_mem s
  rcases h with rfl | rfl
  · refine Set.projIcc_of_le_left (zero_le_one : (0 : ℝ) ≤ 1) ?_
    rw [div_le_iff₀ hp]
    simp only [Icc.coe_zero]
    linarith
  · refine Set.projIcc_of_right_le (zero_le_one : (0 : ℝ) ≤ 1) ?_
    rw [le_div_iff₀ hp]
    simp only [Icc.coe_one]
    linarith

theorem squeeze_low {u : I} (h : u ∈ lowCollar) (s : ℝ) : squeeze (u, s) ∈ lowCollar := by
  have hp := squeeze_pos s
  have hc := clamp_mem s
  change (u : ℝ) < 1 / 3 at h
  show max (0 : ℝ) (min 1 (((u : ℝ) - clamp s / 3) / (1 - 2 * clamp s / 3))) < 1 / 3
  refine max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) ?_)
  rw [div_lt_iff₀ hp]
  linarith

theorem squeeze_high {u : I} (h : u ∈ highCollar) (s : ℝ) : squeeze (u, s) ∈ highCollar := by
  have hp := squeeze_pos s
  have hc := clamp_mem s
  change 2 / 3 < (u : ℝ) at h
  show 2 / 3 < max (0 : ℝ) (min 1 (((u : ℝ) - clamp s / 3) / (1 - 2 * clamp s / 3)))
  refine lt_of_lt_of_le (lt_min (by norm_num) ?_) (le_max_right _ _)
  rw [lt_div_iff₀ hp]
  linarith

theorem squeeze_one_of_mem {u : I} (h : u ∈ lowCollar ∪ highCollar) :
    squeeze (u, 1) = 0 ∨ squeeze (u, 1) = 1 := by
  have h1 : clamp 1 = 1 := by simp [clamp]
  rcases h with h | h
  · left
    refine Set.projIcc_of_le_left (zero_le_one : (0 : ℝ) ≤ 1) ?_
    change (u : ℝ) < 1 / 3 at h
    rw [h1, div_le_iff₀ (by norm_num)]
    linarith
  · right
    refine Set.projIcc_of_right_le (zero_le_one : (0 : ℝ) ≤ 1) ?_
    change 2 / 3 < (u : ℝ) at h
    rw [h1, le_div_iff₀ (by norm_num)]
    linarith

/-- The homotopy of the interval that pushes it onto its lower end. -/
def shrinkDown : C((P × I) × ℝ, P × I) :=
  ⟨fun z => (z.1.1, ⟨(z.1.2 : ℝ) * (1 - clamp z.2), mul_nonneg z.1.2.2.1 (by
      linarith [(clamp_mem z.2).2]), by
      refine mul_le_one₀ z.1.2.2.2 (by linarith [(clamp_mem z.2).2]) ?_
      linarith [(clamp_mem z.2).1]⟩), by fun_prop⟩

/-- An open set of the cylinder over an open set, with both collars: one degree up. -/
theorem isShift_cylinder {U : Set P} (hU : IsOpen U) :
    IsShift {(U ×ˢ univ ∪ univ ×ˢ (lowCollar ∪ highCollar) : Set (P × I))} {U} 1 := by
  let M : Set (P × I) := U ×ˢ univ ∪ univ ×ˢ lowCollar
  let B : Set (P × I) := univ ×ˢ highCollar
  have hM : ∀ n, IsAcyclic {M} n := fun n => by
    refine isAcyclic_of_deformation shrinkDown (fun z => ?_) (fun z => Or.inr ⟨trivial, ?_⟩) ?_ n
    · exact Prod.ext rfl (Subtype.ext (by simp [shrinkDown, clamp]))
    · rintro ⟨⟨p, u⟩, s⟩ ⟨(⟨hp, -⟩ | ⟨-, hu⟩), -⟩
      · exact Or.inl ⟨hp, trivial⟩
      · refine Or.inr ⟨trivial, show (u : ℝ) * (1 - clamp s) < 1 / 3 from lt_of_le_of_lt ?_ hu⟩
        exact mul_le_of_le_one_right u.2.1 (by linarith [(clamp_mem s).1])
    · show (z.2 : ℝ) * (1 - clamp 1) < 1 / 3
      simp [clamp]
  have hfam : IsShift {M, B} {(U ×ˢ univ ∪ univ ×ˢ (lowCollar ∪ highCollar) : Set (P × I))} 0 := by
    refine (isClassIso_union ?_ ?_).isShift
    · rintro A (rfl | rfl)
      · exact (hU.prod isOpen_univ).union (isOpen_univ.prod isOpen_lowCollar)
      · exact isOpen_univ.prod isOpen_highCollar
    · rw [Set.sUnion_pair, Set.union_assoc, Set.prod_union]
  let π : C(B, P) := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  have hone : (1 : I) ∈ highCollar := by show (2 : ℝ) / 3 < ((1 : I) : ℝ); simp; norm_num
  let ι : C(P, B) := ⟨fun p => ⟨(p, 1), trivial, hone⟩, by fun_prop⟩
  let K : C(B × ℝ, B) :=
    ⟨fun z => ⟨(z.1.1.1, ⟨(z.1.1.2 : ℝ) + clamp z.2 * (1 - z.1.1.2),
        add_nonneg z.1.1.2.2.1 (mul_nonneg (clamp_mem z.2).1 (by linarith [z.1.1.2.2.2])), by
        nlinarith [z.1.1.2.2.2, (clamp_mem z.2).2]⟩), trivial, by
          show (2 : ℝ) / 3 < (z.1.1.2 : ℝ) + clamp z.2 * (1 - z.1.1.2)
          have h : (2 : ℝ) / 3 < (z.1.1.2 : ℝ) := z.1.2.2
          nlinarith [z.1.1.2.2.2, (clamp_mem z.2).1]⟩, by fun_prop⟩
  have hMB : ∀ z : B, z.1 ∈ M ↔ z.1.1 ∈ U := fun z => by
    refine ⟨fun h => h.elim (fun h => h.1) fun h => ?_, fun h => Or.inl ⟨h, trivial⟩⟩
    exact absurd (lt_trans (h.2 : (z.1.2 : ℝ) < 1 / 3) (by norm_num : (1 : ℝ) / 3 < 2 / 3))
      (not_lt.2 (le_of_lt (z.2.2 : (2 : ℝ) / 3 < (z.1.2 : ℝ))))
  have hB : IsShift {(Subtype.val ⁻¹' M : Set B)} {U} 0 := by
    refine (isClassIso_of_homotopyInverse (φ := π) (ψ := ι)
      (mapsFamily_singleton fun z hz => (hMB z).1 hz)
      (mapsFamily_singleton fun p hp => (hMB (ι p)).2 hp) K (fun z => ?_) (fun z => ?_) ?_
      (constHomotopy P) (fun _ => rfl) (fun _ => rfl) fun A hA => ⟨A, hA, fun z hz => hz.1⟩).isShift
    · exact Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [K, clamp])))
    · exact Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [K, ι, π, clamp])))
    · intro A hA
      refine ⟨A, hA, ?_⟩
      obtain rfl : A = Subtype.val ⁻¹' M := hA
      rintro ⟨z, s⟩ ⟨hz, -⟩
      exact (hMB (K (z, s))).2 ((hMB z).1 hz)
  exact hfam.symm.trans ((isShift_connecting hM).trans hB)

/-- The part of a cube over a space that is sent to a neighbourhood of the base point. -/
def cubeNhd (W : Set X) (N : ℕ) : Set (X × (Fin N → I)) :=
  {z | z.1 ∈ W ∨ ∃ i, z.2 i ∈ lowCollar ∪ highCollar}

theorem isOpen_cubeNhd {W : Set X} (hW : IsOpen W) (N : ℕ) : IsOpen (cubeNhd W N) :=
  by
  rw [show cubeNhd W N = Prod.fst ⁻¹' W ∪ ⋃ i, (fun z : X × (Fin N → I) => z.2 i) ⁻¹'
      (lowCollar ∪ highCollar) by ext z; simp [cubeNhd]]
  exact (hW.preimage continuous_fst).union (isOpen_iUnion fun i =>
    (isOpen_lowCollar.union isOpen_highCollar).preimage
      ((continuous_apply i).comp continuous_snd))

/-- The cube over a space: `N` degrees up. -/
theorem isShift_cubeNhd {W : Set X} (hW : IsOpen W) :
    ∀ N, IsShift {cubeNhd W N} {W} N
  | 0 => by
    refine (isClassIso_homeomorph (Homeomorph.prodUnique X (Fin 0 → I)) ?_).isShift
    ext z
    simp [cubeNhd]
  | N + 1 => by
    let e : (X × (Fin (N + 1) → I)) ≃ₜ (X × (Fin N → I)) × I :=
      { toFun := fun z => ((z.1, Fin.init z.2), z.2 (Fin.last N))
        invFun := fun w => (w.1.1, Fin.snoc w.1.2 w.2)
        left_inv := fun z => Prod.ext rfl (Fin.snoc_init_self z.2)
        right_inv := fun w => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := continuous_fst.fst.prodMk (continuous_pi (Fin.lastCases
          (by simpa using continuous_snd) fun i => by
            simpa [Function.comp_def] using (continuous_apply i).comp continuous_fst.snd)) }
    have he : e ⁻¹' (cubeNhd W N ×ˢ univ ∪ univ ×ˢ (lowCollar ∪ highCollar)) =
        cubeNhd W (N + 1) := by
      ext z
      simp [e, cubeNhd, Fin.exists_fin_succ', Fin.init, or_assoc]
    have h := ((isClassIso_homeomorph e he).isShift.trans
      (isShift_cylinder (isOpen_cubeNhd hW N))).trans (isShift_cubeNhd hW N)
    exact h

/-- The quotient map of a reduced suspension, with the cube and the extra point. -/
def suspensionProj (N : ℕ) (X : Type) [TopologicalSpace X] (x₀ : X) :
    C((X × (Fin N → I)) ⊕ PUnit.{1}, IteratedSuspension N X x₀) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

/-- A point of the cube over the space that is collapsed. -/
def IsCollapsed (x₀ : X) (z : X × (Fin N → I)) : Prop :=
  z.1 = x₀ ∨ ∃ i, z.2 i = 0 ∨ z.2 i = 1

open Classical in
/-- The point of a suspension with the collapsed part sent to the extra point. -/
def suspensionForm (x₀ : X) : (X × (Fin N → I)) ⊕ PUnit.{1} → (X × (Fin N → I)) ⊕ PUnit.{1}
  | .inl z => if IsCollapsed x₀ z then .inr PUnit.unit else .inl z
  | .inr u => .inr u

theorem suspensionForm_eq {x₀ : X} {a b : (X × (Fin N → I)) ⊕ PUnit.{1}}
    (h : suspensionProj N X x₀ a = suspensionProj N X x₀ b) :
    suspensionForm x₀ a = suspensionForm x₀ b :=
  congrArg (Quot.lift (suspensionForm x₀) fun _ _ ⟨z, ha, hb, hz⟩ => by
    subst ha hb
    exact if_pos hz) h

theorem suspensionProj_eq_base_iff {x₀ : X} (z : X × (Fin N → I)) :
    suspensionProj N X x₀ (.inl z) = IteratedSuspension.base N X x₀ ↔ IsCollapsed x₀ z := by
  refine ⟨fun h => ?_, fun h => Quot.sound ⟨z, rfl, rfl, h⟩⟩
  by_contra hne
  have := suspensionForm_eq (b := .inr PUnit.unit) h
  simp [suspensionForm, hne] at this

/-- The suspension of a well-pointed space is well-pointed and has its cohomology `N` degrees
higher, with the same squares. -/
theorem suspension_shift {x₀ : X} (h : IsWellPointed X x₀) (N : ℕ) :
    IsShift ({{IteratedSuspension.base N X x₀}} : Set (Set (IteratedSuspension N X x₀)))
      ({{x₀}} : Set (Set X)) N ∧
    IsWellPointed (IteratedSuspension N X x₀) (IteratedSuspension.base N X x₀) := by
  obtain ⟨hclosed, W, h₁, hW, hxW, hH0, hHx, hHW, hH1⟩ := h
  let q := suspensionProj N X x₀
  let U : Set ((X × (Fin N → I)) ⊕ PUnit.{1}) := Sum.inl '' cubeNhd W N ∪ Set.range Sum.inr
  have hK : q ⁻¹' {IteratedSuspension.base N X x₀} =
      Sum.inl '' {z | IsCollapsed x₀ z} ∪ Set.range Sum.inr := by
    ext (z | u)
    · simp [q, suspensionProj_eq_base_iff]
    · exact iff_of_true rfl (Or.inr ⟨u, rfl⟩)
  let G : C(((X × (Fin N → I)) ⊕ PUnit.{1}) × ℝ, (X × (Fin N → I)) ⊕ PUnit.{1}) :=
    ⟨fun w => Sum.map (fun z => (h₁ (z.1, w.2), fun i => squeeze (z.2 i, w.2))) id w.1, by
      refine (Homeomorph.sumProdDistrib.symm.isQuotientMap.continuous_iff).2 ?_
      refine continuous_sum_dom.2 ⟨continuous_inl.comp ?_, continuous_inr.comp continuous_fst⟩
      fun_prop⟩
  have hnear : {z : X × (Fin N → I) | IsCollapsed x₀ z} ⊆ cubeNhd W N := by
    rintro z (hz | ⟨i, hi⟩)
    · exact Or.inl (hz ▸ hxW)
    · refine Or.inr ⟨i, hi.elim (fun h => Or.inl ?_) fun h => Or.inr ?_⟩ <;> rw [h]
      · show ((0 : I) : ℝ) < 1 / 3; simp
      · show (2 : ℝ) / 3 < ((1 : I) : ℝ); simp; norm_num
  have hres := collapse (q := q) isQuotientMap_quot_mk (U := U)
    (((isOpenMap_inl _ (isOpen_cubeNhd hW N))).union isOpen_range_inr)
    (by
      rw [hK]
      refine (IsClosedEmbedding.inl.isClosedMap _ ?_).union IsClosedEmbedding.inr.isClosed_range
      rw [show {z : X × (Fin N → I) | IsCollapsed x₀ z} = Prod.fst ⁻¹' {x₀} ∪
          {z : X × (Fin N → I) | ∃ i, z.2 i = 0 ∨ z.2 i = 1} by ext z; simp [IsCollapsed]]
      refine (hclosed.preimage continuous_fst).union ?_
      simp only [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun i =>
        (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const).union
          (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const))
    (by rw [hK]; exact Set.union_subset_union (Set.image_mono hnear) subset_rfl)
    (fun a b he hne => by
      have h' := suspensionForm_eq he
      have ha : ∀ c, q c ≠ IteratedSuspension.base N X x₀ → suspensionForm x₀ c = c := by
        rintro (z | u) hc
        · exact if_neg fun hz => hc ((suspensionProj_eq_base_iff z).2 hz)
        · rfl
      rwa [ha a hne, ha b (he ▸ hne)] at h')
    G (fun w => by
      rcases w with z | u
      · show Sum.inl (_, _) = Sum.inl z
        rw [hH0, show (fun i => squeeze (z.2 i, (0 : ℝ))) = z.2 from
          funext fun i => squeeze_zero _]
      · rfl)
    (fun w t hw => by
      rcases w with z | u
      · rw [suspensionProj_eq_base_iff] at hw
        refine (suspensionProj_eq_base_iff _).2 (hw.imp (fun hz => ?_) fun ⟨i, hi⟩ => ⟨i, ?_⟩)
        · show h₁ (z.1, t) = x₀
          rw [hz]; exact hHx t
        · show squeeze (z.2 i, t) = 0 ∨ squeeze (z.2 i, t) = 1
          rwa [squeeze_end hi]
      · rfl)
    (by
      rintro ⟨w, t⟩ ⟨(⟨z, hz, rfl⟩ | ⟨u, rfl⟩), -⟩
      · exact Or.inl ⟨_, Or.imp (fun hw : z.1 ∈ W => hHW ⟨hw, trivial⟩) (fun ⟨i, hi⟩ =>
          ⟨i, hi.imp (fun h => squeeze_low h t) fun h => squeeze_high h t⟩) hz, rfl⟩
      · exact Or.inr ⟨u, rfl⟩)
    (by
      rintro w (⟨z, hz, rfl⟩ | ⟨u, rfl⟩)
      · exact (suspensionProj_eq_base_iff _).2 (Or.imp (fun hw : z.1 ∈ W => hH1 _ hw)
          (fun ⟨i, hi⟩ => ⟨i, squeeze_one_of_mem hi⟩) hz)
      · rfl)
  refine ⟨?_, hres.2⟩
  let R : Set ((X × (Fin N → I)) ⊕ PUnit.{1}) := Set.range Sum.inl
  let e : X × (Fin N → I) ≃ₜ R := IsEmbedding.inl.toHomeomorph
  have he : e ⁻¹' (Subtype.val ⁻¹' U) = cubeNhd W N := by
    ext z
    show Sum.inl z ∈ U ↔ _
    simp [U]
  have hexc := (isClassIso_excision
    (((isOpenMap_inl _ (isOpen_cubeNhd hW N))).union isOpen_range_inr : IsOpen U)
    (isOpen_range_inl : IsOpen R) (Set.eq_univ_of_forall fun w => by
      rcases w with z | u
      · exact Or.inr ⟨z, rfl⟩
      · exact Or.inl (Or.inr ⟨u, rfl⟩))).isShift
  have h := ((hres.1.trans (hexc.symm.trans (isClassIso_homeomorph e he).isShift.symm)).trans
    (isShift_cubeNhd hW N)).trans (isClassIso_neighbourhood hxW h₁ hH0 hHx hHW hH1).isShift.symm
  simpa using h

end Canon.ModTwoCochain

end
