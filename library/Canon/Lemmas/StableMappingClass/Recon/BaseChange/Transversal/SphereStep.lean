/-
The push-forward with the new point on the first side, at a sphere in the node.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Labels
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.Maps
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.SectionProduct
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Separating
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.TransportFamily
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetLifts
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Dilaton

/-!
# One side of a sphere in a node

A class at a separating node, with a new point on the first side, is pushed forward and restricted
to the curves with the new point on a sphere in the node, which are glued from the other side by a
section.  By base change for the two types of node the result is minus the class times `ψ` of the
second side, and times that of the first side too where the sides are of one type, plus the curves
whose first side ends in a tail of the type of the second side, where that has no points.

## Main definitions

* `StableMappingClass.Recon.newPointLabel`: the labels with the new point on the first side, which
  comes second.
* `StableMappingClass.Recon.spherePair`: the family of classes at these labels.
* `StableMappingClass.Recon.sphereSplit`: their split.

## Main results

* `pullback_middleSphere_glueSepLeft`: the restriction.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n g₁ n₁ g₂ n₂ : ℕ}

/-- The labels of a node with a new point on the first side, that side coming second. -/
def newPointLabel (hn : n₁ + n₂ = n) : Fin n₂ ⊕ Fin (n₁ + 1) ≃ Fin (n + 1) :=
  addPoint ((Equiv.sumComm _ _).trans (blockLabel hn))

/-- The gluing at these labels is the gluing with a new point on the first side. -/
theorem labelGlue_newPointLabel (hg : g₁ + g₂ = g) (hg' : g₂ + g₁ = g) (hn : n₁ + n₂ = n) :
    labelGlue M hg' (newPointLabel hn) = (glueSepLeft M hg hn).comp
      (ContinuousMap.prodSwap.comp ((ContinuousMap.id (M.space g₂ (n₂ + 1))).prodMap
        (M.relabel (g := g₁)
          (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom)) := by
  subst hn
  set E : Fin (n₁ + 1) ⊕ Fin n₂ ≃ Fin (n₁ + n₂ + 1) :=
    (Equiv.sumComm _ _).trans (newPointLabel (rfl : n₁ + n₂ = n₁ + n₂))
  have h : n₁ + 1 + n₂ = n₁ + n₂ + 1 := by omega
  have hc : ∀ x, Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last (n₁ + n₂)) (E x) = blockLabel h x := by
    rintro (i | i)
    · induction i using Fin.lastCases with
      | last =>
        rw [show E (Sum.inl (Fin.last n₁)) = Fin.last (n₁ + n₂) from addPoint_inr_last _]
        exact cycleIcc_block_last h
      | cast j =>
        rw [show E (Sum.inl j.castSucc) = (Fin.castAdd n₂ j).castSucc from
          (addPoint_inr_castSucc _ _).trans (congrArg Fin.castSucc (Fin.ext rfl))]
        exact cycleIcc_block_castAdd h j
    · rw [show E (Sum.inr i) = (Fin.natAdd n₁ i).castSucc from
        (addPoint_inl_apply _ _).trans (congrArg Fin.castSucc (Fin.ext rfl))]
      exact cycleIcc_block_natAdd h i
  have hp : labelPerm E = (Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last (n₁ + n₂)))⁻¹ := by
    refine Equiv.ext fun j => ?_
    obtain ⟨x, rfl⟩ := (blockLabel h).surjective j
    rw [← hc x, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hc x]
    exact congrArg E ((blockLabel h).symm_apply_apply x)
  have e : labelGlue M hg' (newPointLabel (rfl : n₁ + n₂ = n₁ + n₂)) =
      (labelGlue M hg E).comp ContinuousMap.prodSwap := by
    rw [← labelGlue_swap M hg hg' E]
    exact congrArg _ (Equiv.ext fun x => by cases x <;> rfl)
  rw [e, labelGlue, hp]
  refine ContinuousMap.ext fun ⟨x, y⟩ => ?_
  refine congrArg (M.relabel (g := g) _).hom (congrArg (M.glueSep hg h).hom (Prod.ext ?_ rfl))
  show y = (M.relabel (g := g₁) _).hom ((M.relabel (g := g₁) _).hom y)
  rw [relabel_relabel, Equiv.swap_mul_self, relabel_one_apply]

variable (M) in
/-- The family carried from a class `y` read with the new point on the first side. -/
def spherePair (hg' : g₂ + g₁ = g) (hn : n₁ + n₂ = n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (y : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))) :
    ∀ k₁ m₁ k₂ m₂, k₁ + k₂ = g → (Fin m₁ ⊕ Fin m₂ ≃ Fin (n + 1)) →
      ComplexCohomology (M.space k₁ (m₁ + 1) × M.space k₂ (m₂ + 1)) :=
  transportFamily hg' (newPointLabel hn) (ComplexCohomology.pullback
    ((ContinuousMap.id _).prodMap (forgetPenultimate M h₁))
    (ComplexCohomology.pullback ContinuousMap.prodSwap y))

variable {Y : ∀ g₁ n₁ g₂ n₂, g₁ + g₂ = g → (Fin n₁ ⊕ Fin n₂ ≃ Fin n) →
  ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}

/-- Adding a point commutes with permuting the sides. -/
theorem addPoint_sumCongr_trans (σ : Equiv.Perm (Fin n₁)) (σ' : Equiv.Perm (Fin n₂))
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    addPoint ((σ.sumCongr σ').trans e) = (σ.sumCongr (extendPerm σ')).trans (addPoint e) := by
  refine Equiv.ext fun x => ?_
  rcases x with i | i
  · simp [addPoint_inl_apply]
  · induction i using Fin.lastCases with
    | last =>
      rw [addPoint_inr_last, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        show extendPerm σ' (Fin.last n₂) = Fin.last n₂ from extendPerm_last σ', addPoint_inr_last]
    | cast j =>
      rw [addPoint_inr_castSucc, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        show extendPerm σ' j.castSucc = (σ' j).castSucc from extendPerm_castSucc σ' j,
        addPoint_inr_castSucc]

/-- Forgetting the point before the last commutes with relabelling those before it. -/
theorem forgetPenultimate_comp_relabel (hM : M.IsDeligneMumford) {m : ℕ}
    (h : 2 < 2 * g + (m + 1)) (σ : Equiv.Perm (Fin m)) :
    (forgetPenultimate M h).comp (M.relabel (g := g) (extendPerm (extendPerm σ))).hom =
      (M.relabel (g := g) (extendPerm σ)).hom.comp (forgetPenultimate M h) := by
  have hc : Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) * extendPerm (extendPerm σ) =
      extendPerm (extendPerm σ) * Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) := by
    rw [Equiv.mul_swap_eq_swap_mul, extendPerm_last, extendPerm_castSucc, extendPerm_last]
  refine ContinuousMap.ext fun x => ?_
  show M.forget h ((M.relabel (g := g) _).hom ((M.relabel (g := g) (extendPerm (extendPerm σ))).hom
    x)) = (M.relabel (g := g) (extendPerm σ)).hom (M.forget h ((M.relabel (g := g) _).hom x))
  rw [relabel_relabel, hc, ← relabel_relabel]
  exact DFunLike.congr_fun (forget_comp_relabel_extendPerm hM h (extendPerm σ)) _

/-- **The values of the family**: the classes of `Y` with the new point forgotten. -/
theorem spherePair_addPoint (hM : M.IsDeligneMumford) (hY : IsPairFamily M Y) (hg : g₁ + g₂ = g)
    (hg' : g₂ + g₁ = g) (hn : n₁ + n₂ = n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) {k₁ m₁ k₂ m₂ : ℕ} (hk : k₁ + k₂ = g)
    (e : Fin m₁ ⊕ Fin m₂ ≃ Fin n) (hk₁ : k₁ = g₂) (hm : m₁ = n₂)
    (he : ∀ i, ∃ j, e (.inl i) = blockLabel hn (.inr j)) (hs : 2 < 2 * k₂ + (m₂ + 1)) :
    spherePair M hg' hn h₁ (Y g₁ n₁ g₂ n₂ hg (blockLabel hn)) k₁ m₁ k₂ (m₂ + 1) hk (addPoint e) =
      ComplexCohomology.pullback ((ContinuousMap.id _).prodMap (forgetPenultimate M hs))
        (Y k₁ m₁ k₂ m₂ hk e) := by
  obtain rfl : k₂ = g₁ := by omega
  obtain rfl : m₂ = n₁ := by have := card_labels e; omega
  subst hk₁ hm
  obtain ⟨σ, σ', rfl⟩ := exists_sumCongr_trans e ((Equiv.sumComm _ _).trans (blockLabel hn))
    fun i => by
      obtain ⟨j, hj⟩ := he i
      exact ⟨j, hj⟩
  rw [addPoint_sumCongr_trans, spherePair, ← newPointLabel,
    transportFamily_sumCongr (Nat.succ_ne_zero n), ← hY.swap _ _ _ _ hg hk (blockLabel hn) h₁ h₂,
    hY.sumCongr _ _ _ _ hk _ h₂ h₁, ComplexCohomology.pullback, ComplexCohomology.pullback,
    ComplexCohomology.pullback, singularCohomologyRingMap_map, singularCohomologyRingMap_map]
  refine congrArg (fun f : C(_, _) => singularCohomologyRingMap ℂ f _)
    (ContinuousMap.ext fun x => Prod.ext rfl ?_)
  exact DFunLike.congr_fun (forgetPenultimate_comp_relabel hM h₁ σ') x.2

/-- The sphere in a node is glued by the section at the point joined. -/
theorem middleSphere_eq (hM : M.IsDeligneMumford) (pt : M.space 0 3) :
    middleSphere M (rfl : g₁ + g₂ = g₁ + g₂) (rfl : n₁ + n₂ = n₁ + n₂) pt =
      (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl
        (rfl : n₁ + (n₂ + 1) = n₁ + (n₂ + 1))).hom.comp
        ((ContinuousMap.id _).prodMap (sectionMap M (Fin.last n₂) pt)) := by
  have := subsingleton_space_zero_three hM
  rw [← glueSepRight_comp_sectionMap hM, glueSepRight]
  refine ContinuousMap.ext fun ⟨x, y⟩ => congrArg (M.glueSep _ _).hom (Prod.ext rfl ?_)
  exact DFunLike.congr_fun (relabel_swap_comp_sectionMap_last pt) y

/-- The split of the labels with the new point on the first side. -/
def sphereSplit (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    Split (g₁ + g₂) (n₁ + (n₂ + 1)) :=
  Split.ofLabel (Nat.add_comm g₂ g₁)
    (newPointLabel rfl : Fin n₂ ⊕ Fin (n₁ + 1) ≃ Fin (n₁ + (n₂ + 1))) h₂ (by omega)

section Splits

variable (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))

/-- The first side has the points of the second block. -/
theorem castSucc_natAdd_mem_sphereSplit (j : Fin n₂) :
    Fin.natAdd n₁ j.castSucc ∈ (sphereSplit h₁ h₂).legs :=
  Finset.mem_map.2 ⟨j, Finset.mem_univ _,
    (addPoint_inl_apply _ _).trans (Fin.ext (by simp [blockLabel]))⟩

/-- The first side has only those. -/
theorem notMem_sphereSplit {i : Fin (n₁ + (n₂ + 1))}
    (hi : (i : ℕ) < n₁ ∨ (i : ℕ) = n₁ + n₂) : i ∉ (sphereSplit h₁ h₂).legs := fun h => by
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
  have e : ((newPointLabel (rfl : n₁ + n₂ = n₁ + n₂) (.inl j)) : ℕ) = n₁ + j :=
    (congrArg Fin.val (addPoint_inl_apply _ _)).trans (by simp [blockLabel])
  change ((newPointLabel (rfl : n₁ + n₂ = n₁ + n₂) (.inl j)) : ℕ) < n₁ ∨
    ((newPointLabel (rfl : n₁ + n₂ = n₁ + n₂) (.inl j)) : ℕ) = n₁ + n₂ at hi
  omega

/-- The split of the new point is not the exchange of that of the blocks. -/
theorem sphereSplit_swap_ne (h₂' : 2 < 2 * g₂ + (n₂ + 1 + 1)) :
    (sphereSplit h₁ h₂).swap ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂' := fun h => by
  have hm := congrArg (fun x : Split _ _ => Fin.natAdd n₁ (Fin.last n₂) ∈ x.legs) h
  simp only [Split.swap, Finset.mem_compl, Split.ofLabel, Finset.mem_map] at hm
  obtain ⟨j, -, hj⟩ := hm.mp (notMem_sphereSplit h₁ h₂ (.inr rfl))
  have := congrArg Fin.val hj
  simp [blockLabel] at this
  omega

/-- It is that of the blocks only where the sides are of one type and without points. -/
theorem sphereSplit_eq_iff (h₂' : 2 < 2 * g₂ + (n₂ + 1 + 1)) :
    sphereSplit h₁ h₂ = Split.ofLabel rfl (blockLabel rfl) h₁ h₂' ↔
      g₁ = g₂ ∧ n₁ = 0 ∧ n₂ = 0 := by
  constructor
  · intro h
    refine ⟨(congrArg Split.genusFst h).symm, Nat.eq_zero_of_not_pos fun hn => ?_,
      Nat.eq_zero_of_not_pos fun hn => ?_⟩
    · refine notMem_sphereSplit h₁ h₂ (i := Fin.castAdd (n₂ + 1) ⟨0, hn⟩) (.inl hn) (h ▸ ?_)
      exact Finset.mem_map.2 ⟨⟨0, hn⟩, Finset.mem_univ _, Fin.ext (by simp [blockLabel])⟩
    · have hm := castSucc_natAdd_mem_sphereSplit h₁ h₂ ⟨0, hn⟩
      rw [h] at hm
      obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hm
      have := congrArg Fin.val hj
      simp [blockLabel] at this
      omega
  · rintro ⟨rfl, rfl, rfl⟩
    exact Split.ext' rfl fun i =>
      ⟨fun h => by obtain ⟨j, -⟩ := Finset.mem_map.1 h; exact j.elim0,
        fun h => by obtain ⟨j, -⟩ := Finset.mem_map.1 h; exact j.elim0⟩

/-- A refinement of the first block has not the exchanged split. -/
theorem extendLeft_ne_sphereSplit_swap (h₂' : 2 < 2 * g₂ + (n₂ + 1 + 1))
    (t : LegSplit g₁ n₁ 0 1) : t.extendLeft h₂' ≠ (sphereSplit h₁ h₂).swap := fun h => by
  have hm : Fin.natAdd n₁ (Fin.last n₂) ∈ (t.extendLeft h₂').legs :=
    h ▸ Finset.mem_compl.2 (notMem_sphereSplit h₁ h₂ (.inr rfl))
  obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hm
  have := congrArg Fin.val hj
  simp [blockLeft_inl] at this
  omega

/-- A refinement of the first block has the split where it is a tail of the type of the second
side, which has no points. -/
theorem extendLeft_eq_sphereSplit_iff (h₂' : 2 < 2 * g₂ + (n₂ + 1 + 1))
    (t : LegSplit g₁ n₁ 0 1) : t.extendLeft h₂' = sphereSplit h₁ h₂ ↔
      t.genusFst = g₂ ∧ t.legs = ∅ ∧ n₂ = 0 := by
  constructor
  · intro h
    refine ⟨congrArg Split.genusFst h, Finset.eq_empty_of_forall_notMem fun j hj => ?_,
      Nat.eq_zero_of_not_pos fun hn => ?_⟩
    · refine notMem_sphereSplit h₁ h₂ (i := Fin.castAdd (n₂ + 1) j) (.inl j.2) (h ▸ ?_)
      rw [LegSplit.extendLeft, Split.mem_legs_ofLabel]
      obtain ⟨i | i, rfl⟩ := t.label.surjective j
      · rw [← blockLeft_inl, Equiv.symm_apply_apply]; rfl
      · exact absurd ((t.isLeft_label_symm _).2 hj) (by simp)
    · have hm := castSucc_natAdd_mem_sphereSplit h₁ h₂ ⟨0, hn⟩
      rw [← h] at hm
      obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hm
      have := congrArg Fin.val hj
      simp [blockLeft_inl] at this
      omega
  · rintro ⟨hg, hl, rfl⟩
    refine Split.ext' hg fun i => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, -⟩ := Finset.mem_map.1 h
      exact absurd (Finset.orderEmbOfFin_mem t.legs rfl j)
        (Finset.eq_empty_iff_forall_notMem.1 hl _)
    · obtain ⟨j, -⟩ := Finset.mem_map.1 h
      exact j.elim0

/-- The points of a refinement of the second block. -/
theorem natAdd_mem_extendRight_iff (t : LegSplit g₂ (n₂ + 1) 0 1) (i : Fin (n₁ + (n₂ + 1))) :
    i ∈ (t.extendRight h₁).legs ↔ ∃ j ∈ t.legs, Fin.natAdd n₁ j = i := by
  constructor
  · intro h
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 h
    exact ⟨t.label (.inl l), Finset.orderEmbOfFin_mem t.legs rfl l, (blockRight_inl _ _ _).symm⟩
  · rintro ⟨j, hj, rfl⟩
    rw [LegSplit.extendRight, Split.mem_legs_ofLabel]
    obtain ⟨l | l, rfl⟩ := t.label.surjective j
    · rw [← blockRight_inl, Equiv.symm_apply_apply]; rfl
    · exact absurd ((t.isLeft_label_symm _).2 hj) (by simp)

/-- The refinement of the second block with the split: the sphere. -/
theorem extendRight_eq_sphereSplit_iff (t : LegSplit g₂ (n₂ + 1) 0 1) :
    t.extendRight h₁ = sphereSplit h₁ h₂ ↔
      t.genusFst = g₂ ∧ t.legs = Finset.univ.map Fin.castSuccEmb := by
  constructor
  · intro h
    refine ⟨congrArg Split.genusFst h, Finset.ext fun j => ?_⟩
    induction j using Fin.lastCases with
    | last =>
      refine iff_of_false (fun hj => notMem_sphereSplit h₁ h₂
        (i := Fin.natAdd n₁ (Fin.last n₂)) (.inr rfl) ?_) (by simp)
      rw [← h, natAdd_mem_extendRight_iff]
      exact ⟨_, hj, rfl⟩
    | cast k =>
      refine iff_of_true ?_ (by simp)
      have hm := castSucc_natAdd_mem_sphereSplit h₁ h₂ k
      rw [← h, natAdd_mem_extendRight_iff] at hm
      obtain ⟨j, hj, e⟩ := hm
      rwa [← (Fin.natAdd_injective _ _ e)]
  · rintro ⟨hg, hl⟩
    refine Split.ext' hg fun i => ?_
    rw [natAdd_mem_extendRight_iff, hl]
    refine ⟨fun ⟨j, hj, hi⟩ => ?_, fun hi => ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hj
      exact hi ▸ castSucc_natAdd_mem_sphereSplit h₁ h₂ k
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi
      exact ⟨k.castSucc, by simp,
        ((addPoint_inl_apply _ _).trans (Fin.ext (by simp [blockLabel]))).symm⟩

/-- The refinements of the second block with the exchanged split: tails with the new point. -/
theorem eq_tail_of_extendRight_eq_sphereSplit_swap (t : LegSplit g₂ (n₂ + 1) 0 1)
    (h : t.extendRight h₁ = (sphereSplit h₁ h₂).swap) : t.legs = {Fin.last n₂} := by
  refine Finset.ext fun j => ?_
  rw [Finset.mem_singleton]
  induction j using Fin.lastCases with
  | last =>
    refine iff_of_true ?_ rfl
    have hm : Fin.natAdd n₁ (Fin.last n₂) ∈ (t.extendRight h₁).legs :=
      h ▸ Finset.mem_compl.2 (notMem_sphereSplit h₁ h₂ (.inr rfl))
    rw [natAdd_mem_extendRight_iff] at hm
    obtain ⟨j, hj, e⟩ := hm
    rwa [← (Fin.natAdd_injective _ _ e)]
  | cast k =>
    refine iff_of_false (fun hj => ?_) (Fin.castSucc_lt_last k).ne
    have hm : Fin.natAdd n₁ k.castSucc ∈ (sphereSplit h₁ h₂).swap.legs :=
      h ▸ (natAdd_mem_extendRight_iff h₁ t _).2 ⟨_, hj, rfl⟩
    exact Finset.mem_compl.1 hm (castSucc_natAdd_mem_sphereSplit h₁ h₂ k)

end Splits

section Pieces

variable {Y : ∀ k₁ m₁ k₂ m₂, k₁ + k₂ = g₁ + g₂ → (Fin m₁ ⊕ Fin m₂ ≃ Fin (n₁ + n₂)) →
    ComplexCohomology (M.space k₁ (m₁ + 1) × M.space k₂ (m₂ + 1))}
  (hM : M.IsDeligneMumford) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
  (pt : M.space 0 3)

include hM h₁ h₂

/-- A tail of the type of the second side, at the sphere. -/
theorem pullback_sectionMap_left (hY : IsPairFamily M Y) (t : LegSplit g₁ n₁ 0 1)
    (ht : t.genusFst = g₂ ∧ t.legs = ∅ ∧ n₂ = 0)
    {γ : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2))}
    {δ : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}
    (hγ : IsPushforward ((labelGlue M t.genus_eq (addPoint t.label)).prodMap (ContinuousMap.id _))
      (leftTripleIntegral M t.genusFst (t.legs.card + 1) t.genusSnd (t.legsᶜ.card + 1 + 1)
        g₂ (n₂ + 2))
      (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 2))
      (ComplexCohomology.pullback
        (((ContinuousMap.id _).prodMap
            (glueSepLeft M (n₁ := t.legsᶜ.card) (n₂ := n₂ + 1)
              (rfl : t.genusSnd + g₂ = t.genusSnd + g₂) rfl)).comp
          ⟨Homeomorph.prodAssoc _ _ _, (Homeomorph.prodAssoc _ _ _).continuous⟩)
        (spherePair M (Nat.add_comm g₂ g₁) (rfl : n₁ + n₂ = n₁ + n₂) h₁
          (Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)) t.genusFst t.legs.card (t.genusSnd + g₂)
          (t.legsᶜ.card + (n₂ + 1)) (by rw [← Nat.add_assoc, t.genus_eq])
          (blockLeft t.label (n₂ + 1)))) γ)
    (hδ : IsPushforward ((labelGlue M t.genus_eq (addPoint t.label)).prodMap (ContinuousMap.id _))
      (leftTripleIntegral M t.genusFst (t.legs.card + 1) t.genusSnd (t.legsᶜ.card + 1 + 1)
        g₂ (n₂ + 1))
      (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (ComplexCohomology.pullback
        (((ContinuousMap.id _).prodMap
            (glueSepLeft M (n₁ := t.legsᶜ.card) (n₂ := n₂)
              (rfl : t.genusSnd + g₂ = t.genusSnd + g₂) rfl)).comp
          ⟨Homeomorph.prodAssoc _ _ _, (Homeomorph.prodAssoc _ _ _).continuous⟩)
        (Y t.genusFst t.legs.card (t.genusSnd + g₂) (t.legsᶜ.card + n₂)
          (by rw [← Nat.add_assoc, t.genus_eq]) (blockLeft t.label n₂))) δ) :
    ComplexCohomology.pullback ((ContinuousMap.id _).prodMap (sectionMap M (Fin.last n₂) pt)) γ =
      δ := by
  have := subsingleton_space_zero_three hM
  have s₁ := t.stable_fst
  have s₂ := t.stable_snd
  have hl : t.legs.card = n₂ := by rw [ht.2.1, ht.2.2]; rfl
  have hsnd : 2 < 2 * (t.genusSnd + g₂) + (t.legsᶜ.card + n₂ + 1) := by omega
  have h := isPushforward_pullback_id_prodMap hM t.genus_eq (addPoint t.label) s₁ s₂ (by omega) h₂
    (sectionMap M (Fin.last n₂) pt) hγ
  refine IsPushforward.unique (fun _ => eq_zero_of_pairIntegral_mul hM h₁ h₂) ?_ hδ
  convert h using 1
  erw [show blockLeft t.label (n₂ + 1) = addPoint (blockLeft t.label n₂) from ?_,
    spherePair_addPoint hM hY rfl (Nat.add_comm g₂ g₁) rfl h₁ h₂ _ _ ht.1 hl
      (fun i => (Fin.cast (ht.2.1 ▸ Finset.card_empty) i).elim0) hsnd]
  · simp only [ComplexCohomology.pullback, singularCohomologyRingMap_map]
    refine congrArg (fun f : C(_, _) => singularCohomologyRingMap ℂ f _)
      (ContinuousMap.ext fun ⟨⟨a, b⟩, c⟩ => Prod.ext rfl (Eq.symm ?_))
    refine (DFunLike.congr_fun (forgetPenultimate_glueSepLeft M hM
      (forgetGlueFacts_of_isDeligneMumford hM).toRelabelFacts
      (rfl : t.genusSnd + g₂ = t.genusSnd + g₂)
      (rfl : t.legsᶜ.card + n₂ = t.legsᶜ.card + n₂)
      (rfl : t.legsᶜ.card + (n₂ + 1) = t.legsᶜ.card + n₂ + 1) hsnd h₂) _).trans ?_
    refine congrArg (fun z => glueSepLeft M rfl rfl (b, z)) ?_
    show M.forget h₂ ((M.relabel (g := g₂) _).hom (sectionMap M (Fin.last n₂) pt c)) = c
    exact (congrArg (M.forget h₂)
      (DFunLike.congr_fun (relabel_swap_comp_sectionMap_last pt) c)).trans
      (DFunLike.congr_fun (forget_comp_sectionMap hM h₂ (Fin.last n₂) pt) c)
  · refine Equiv.ext fun x => ?_
    rcases x with i | i
    · rw [blockLeft_inl, addPoint_inl_apply, blockLeft_inl]
      rfl
    · induction i using Fin.addCases with
      | left j =>
        rw [blockLeft_inr_castAdd, show Fin.castAdd (n₂ + 1) j = (Fin.castAdd n₂ j).castSucc from
          Fin.ext rfl, addPoint_inr_castSucc, blockLeft_inr_castAdd]
        rfl
      | right k =>
        induction k using Fin.lastCases with
        | last =>
          rw [blockLeft_inr_natAdd, show Fin.natAdd t.legsᶜ.card (Fin.last n₂) =
            Fin.last (t.legsᶜ.card + n₂) from Fin.ext rfl, addPoint_inr_last]
          exact Fin.ext rfl
        | cast k =>
          rw [blockLeft_inr_natAdd, show Fin.natAdd t.legsᶜ.card k.castSucc =
            (Fin.natAdd t.legsᶜ.card k).castSucc from Fin.ext rfl, addPoint_inr_castSucc,
            blockLeft_inr_natAdd]
          exact Fin.ext rfl

/-- The sphere itself: the self-intersection of the section. -/
theorem pullback_sectionMap_self (hY : IsPairFamily M Y) {k₁ m₁ k₂ m₂ : ℕ} (hk : k₁ + k₂ = g₂)
    (e : Fin m₁ ⊕ Fin m₂ ≃ Fin (n₂ + 1)) (hk₁ : k₁ = g₂) (hm : m₁ = n₂)
    (he : ∀ i, (e (.inl i) : ℕ) = i)
    {γ : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2))}
    (hγ : IsPushforward ((ContinuousMap.id _).prodMap (labelGlue M hk (addPoint e)))
      (rightTripleIntegral M g₁ (n₁ + 1) k₁ (m₁ + 1) k₂ (m₂ + 1 + 1))
      (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 2))
      (ComplexCohomology.pullback
        ((((ContinuousMap.id _).prodMap
            (glueSepRight M (n₁ := n₁) (n₂ := m₂)
              (rfl : g₁ + k₂ = g₁ + k₂) rfl))).comp
          ⟨fun x : M.space g₁ (n₁ + 1) × (M.space k₁ (m₁ + 1) × M.space k₂ (m₂ + 2)) =>
              (x.2.1, x.1, x.2.2),
            (continuous_fst.comp continuous_snd).prodMk
              (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩)
        (spherePair M (Nat.add_comm g₂ g₁) (rfl : n₁ + n₂ = n₁ + n₂) h₁
          (Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)) k₁ m₁ (g₁ + k₂) (n₁ + m₂)
          (by rw [Nat.add_left_comm, hk]) (blockRight n₁ e))) γ) :
    ComplexCohomology.pullback ((ContinuousMap.id _).prodMap (sectionMap M (Fin.last n₂) pt)) γ =
      -(pullSnd (M.psiClass (Fin.last n₂)) * Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)) := by
  have := subsingleton_space_zero_three hM
  obtain rfl : k₂ = 0 := by omega
  obtain rfl : m₂ = 1 := by have := card_labels e; omega
  subst hk₁ hm
  obtain rfl : e = blockLabel rfl := by
    refine Equiv.ext fun x => ?_
    rcases x with i | i
    · exact Fin.ext (by simp [blockLabel, he i])
    · by_contra hne
      obtain ⟨j | j, hj⟩ := (blockLabel (rfl : m₁ + 1 = m₁ + 1)).surjective (e (.inr i))
      · exact Sum.inr_ne_inl (e.injective (a₂ := Sum.inl j) (hj.symm.trans
          (Fin.ext (by simp [blockLabel, he j]))))
      · exact hne (hj.symm.trans (congrArg _ (congrArg Sum.inr (Subsingleton.elim j i))))
  have hE : blockRight n₁ (blockLabel (rfl : m₁ + 1 = m₁ + 1)) =
      addPoint ((Equiv.sumComm _ _).trans (blockLabel (rfl : n₁ + m₁ = n₁ + m₁))) := by
    refine Equiv.ext fun x => ?_
    rcases x with i | i
    · rw [blockRight_inl, addPoint_inl_apply]
      exact Fin.ext (by simp [blockLabel])
    · induction i using Fin.addCases with
      | left j =>
        rw [blockRight_inr_castAdd, show Fin.castAdd 1 j = j.castSucc from rfl,
          addPoint_inr_castSucc]
        exact Fin.ext (by simp [blockLabel])
      | right k =>
        rw [blockRight_inr_natAdd, natAdd_one_eq_last, addPoint_inr_last]
        exact Fin.ext (by simp [blockLabel, Subsingleton.elim k 0])
  erw [hE, spherePair_addPoint hM hY rfl (Nat.add_comm _ g₁) rfl h₁ h₂ _ _ rfl rfl
    (fun i => ⟨i, rfl⟩) h₁, hY.swap _ _ _ _ rfl (Nat.add_comm _ g₁) (blockLabel rfl) h₁ h₂] at hγ
  set y := Y g₁ n₁ k₁ m₁ rfl (blockLabel rfl)
  refine pullback_prodMap_sectionMap_of_isPushforward hM h₁ h₂ pt fun c => ?_
  rw [hγ c, ← rightTripleIntegral_pullback_fst hM h₁ h₂ (y * _),
    map_mul (ComplexCohomology.pullback ((ContinuousMap.id _).prodMap ContinuousMap.fst))]
  simp only [ComplexCohomology.pullback, singularCohomologyRingMap_map]
  congr 2
  · refine congrArg (fun f : C(_, _) => singularCohomologyRingMap ℂ f y)
      (ContinuousMap.ext fun ⟨x, w₁, w₂⟩ => Prod.ext ?_ rfl)
    show M.forget h₁ ((M.relabel (g := g₁) _).hom
      (M.glueSep (g₂ := 0) (n₁ := n₁) (n₂ := 2) (Nat.add_zero g₁) rfl
        (x, (M.relabel (g := 0) _).hom w₂))) = x
    rw [Subsingleton.elim ((M.relabel (g := 0) _).hom w₂) pt,
      show M.glueSep (g₂ := 0) (n₁ := n₁) (n₂ := 2) (Nat.add_zero g₁) rfl (x, pt) =
        sectionMap M (g := g₁) (Fin.last n₁) pt x from ?_]
    · exact (congrArg (M.forget h₁)
        (DFunLike.congr_fun (relabel_swap_comp_sectionMap_last pt) x)).trans
        (DFunLike.congr_fun (forget_comp_sectionMap hM h₁ (Fin.last n₁) pt) x)
    · rw [sectionMap_eq, Equiv.swap_self, ← Equiv.Perm.one_def, extendPerm_one, M.relabel_one,
        M.relabel_one]
      rfl
  · refine congrArg (fun f : C(_, _) => singularCohomologyRingMap ℂ f c)
      (ContinuousMap.ext fun ⟨x, w₁, w₂⟩ => Prod.ext rfl ?_)
    show labelGlue M _ (addPoint (blockLabel _)) (w₁, w₂) = sectionMap M (Fin.last m₁) pt w₁
    rw [show addPoint (blockLabel (rfl : m₁ + 1 = m₁ + 1)) =
        blockLabel (rfl : m₁ + 2 = m₁ + 2) from ?_, labelGlue_blockLabel, sectionMap_eq,
      Equiv.swap_self, ← Equiv.Perm.one_def, extendPerm_one, M.relabel_one, M.relabel_one]
    · exact congrArg (M.glueSep _ _).hom (Prod.ext rfl (Subsingleton.elim _ _))
    · refine Equiv.ext fun x => ?_
      rcases x with i | i
      · rw [addPoint_inl_apply]; exact Fin.ext (by simp [blockLabel])
      · induction i using Fin.lastCases with
        | last => rw [addPoint_inr_last]; exact Fin.ext (by simp [blockLabel])
        | cast j => rw [addPoint_inr_castSucc]; exact Fin.ext (by simp [blockLabel])

/-- A tail with the new point: it misses the sphere. -/
theorem pullback_sectionMap_tail (hψ : PsiGluingFacts M) (hF : ForgetFacts M) {k₁ m₁ k₂ m₂ : ℕ}
    (hk : k₁ + k₂ = g₂) (e : Fin m₁ ⊕ Fin m₂ ≃ Fin (n₂ + 1))
    (hm : m₁ = 1) (he : ∀ i, e (.inl i) = Fin.last n₂) (hs₁ : 2 < 2 * k₁ + 1)
    (hs₂ : 2 < 2 * k₂ + (m₂ + 2))
    {a : ComplexCohomology (M.space g₁ (n₁ + 1) ×
      (M.space k₁ (m₁ + 1) × M.space k₂ (m₂ + 1 + 1)))}
    {γ : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2))}
    (hγ : IsPushforward ((ContinuousMap.id _).prodMap (labelGlue M hk (addPoint e)))
      (rightTripleIntegral M g₁ (n₁ + 1) k₁ (m₁ + 1) k₂ (m₂ + 1 + 1))
      (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 2)) a γ) :
    ComplexCohomology.pullback ((ContinuousMap.id _).prodMap (sectionMap M (Fin.last n₂) pt)) γ =
      0 := by
  have := subsingleton_space_zero_three hM
  subst hm
  refine pullback_prodMap_sectionMap_eq_zero hM h₁ h₂ pt (fun D hD => ?_) hγ
  rw [pullback_prodMap_pullSnd]
  have hR := (forgetGlueFacts_of_isDeligneMumford hM).toRelabelFacts
  let e'' : Fin (m₂ + 1) ⊕ Fin 0 ≃ Fin (n₂ + 1) :=
    (Equiv.sumEmpty _ _).trans (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans e))
  have hlast : e'' (.inl (Fin.last m₂)) = Fin.last n₂ := by
    rw [← he 0]
    simp [e'', show Fin.last m₂ = Fin.natAdd m₂ (0 : Fin 1) from Fin.ext rfl,
      finSumFinEquiv_symm_apply_natAdd]
  have hE : (addPoint e).trans (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1))) =
      (Equiv.sumComm _ _).trans (addPoint e'') := by
    refine Equiv.ext fun x => ?_
    rcases x with i | i
    · obtain rfl := Subsingleton.elim i 0
      rw [Equiv.trans_apply, addPoint_inl_apply, he]
      exact (Equiv.swap_apply_left _ _).trans (addPoint_inr_last e'').symm
    · induction i using Fin.lastCases with
      | last =>
        rw [Equiv.trans_apply, addPoint_inr_last, Equiv.swap_apply_right]
        exact (congrArg Fin.castSucc hlast.symm).trans (addPoint_inl_apply e'' _).symm
      | cast j =>
        rw [Equiv.trans_apply, addPoint_inr_castSucc, Equiv.swap_apply_of_ne_of_ne]
        · refine Eq.trans ?_ (addPoint_inl_apply e'' j.castSucc).symm
          simp [e'', show j.castSucc = Fin.castAdd 1 j from rfl,
            finSumFinEquiv_symm_apply_castAdd]
        · intro hj
          have := e.injective ((Fin.castSucc_injective _ hj).trans (he 0).symm)
          exact Sum.inr_ne_inl this
        · exact (Fin.castSucc_lt_last _).ne
  have hL : ComplexCohomology.pullback (labelGlue M hk (addPoint e)) D =
      ComplexCohomology.pullback
        (ContinuousMap.prodSwap : C(M.space k₁ (1 + 1) × M.space k₂ (m₂ + 1 + 1), _))
        (ComplexCohomology.pullback
          (labelGlue M (show k₂ + k₁ = g₂ by omega) (addPoint e'')) D) := by
    conv_lhs => rw [← pullback_relabel_sectionClass_last hR h₂
      (fun _ => eq_zero_of_integral_mul hM (by omega)) pt hD]
    rw [singularCohomologyRingMap_map, relabel_comp_labelGlue, hE,
      labelGlue_swap M (show k₂ + k₁ = g₂ by omega) hk, ← singularCohomologyRingMap_map]
  rw [hL, pullback_labelGlue_sectionClass_eq_zero hM hψ hF (forgetGlueFacts_of_isDeligneMumford hM)
    _ e'' (Fin.last m₂) hlast (by omega) (by omega) pt hD, map_zero, map_zero]

open scoped Classical in
/-- **The term of the sphere itself**: the split of the first side meets it only where the sides
are of one type, and then gives `ψ` of the first side. -/
theorem pullback_sectionMap_psiTerm (hψ : PsiGluingFacts M) (hY : IsPairFamily M Y)
    (h₂' : 2 < 2 * g₂ + (n₂ + 1 + 1)) :
    -(if sphereSplit h₁ h₂ = Split.ofLabel rfl (blockLabel rfl) h₁ h₂' then 1 else 0 : ℂ) •
        ComplexCohomology.pullback
          ((ContinuousMap.id (M.space g₁ (n₁ + 1))).prodMap
            (sectionMap M (g := g₂) (Fin.last n₂) pt))
          ((pullFst (M.psiClass (Fin.last n₁)) + pullSnd (M.psiClass (Fin.last (n₂ + 1)))) *
            spherePair M (Nat.add_comm g₂ g₁) (rfl : n₁ + n₂ = n₁ + n₂) h₁
              (Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)) g₁ n₁ g₂ (n₂ + 1) rfl (blockLabel rfl)) =
      -((if g₁ = g₂ ∧ n₁ = 0 ∧ n₂ = 0 then 1 else 0 : ℂ) •
        (pullFst (M.psiClass (Fin.last n₁)) * Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl))) := by
  have := subsingleton_space_zero_three hM
  have hg' : g₂ + g₁ = g₁ + g₂ := Nat.add_comm _ _
  set y := Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)
  rw [if_congr (sphereSplit_eq_iff h₁ h₂ h₂') rfl rfl, neg_smul]
  refine congrArg Neg.neg ?_
  by_cases hsym : g₁ = g₂ ∧ n₁ = 0 ∧ n₂ = 0
  · obtain ⟨hg, hn₁, hn₂⟩ := hsym
    rw [if_pos ⟨hg, hn₁, hn₂⟩, one_smul, one_smul,
      show blockLabel (rfl : n₁ + (n₂ + 1) = n₁ + (n₂ + 1)) =
        addPoint (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)) from Equiv.ext fun x => ?_]
    · rw [show spherePair M hg' (rfl : n₁ + n₂ = n₁ + n₂) h₁ y g₁ n₁ g₂ (n₂ + 1) rfl
              (addPoint (blockLabel rfl)) =
          ComplexCohomology.pullback
            ((ContinuousMap.id _).prodMap (forgetPenultimate M h₂)) y from
        spherePair_addPoint hM hY rfl hg' rfl h₁ h₂ rfl (blockLabel rfl) hg (by omega)
          (fun i => absurd i.2 (by omega)) h₂]
      rw [map_mul, map_add, pullback_prodMap_pullFst, pullback_prodMap_pullSnd,
        pullback_sectionMap_psiClass_last hψ h₂, map_zero, add_zero,
        ComplexCohomology.pullback, singularCohomologyRingMap_id, AlgHom.id_apply]
      refine congrArg (_ * ·) (exists_pullback_eq_of_leftInverse ?_ y)
      refine ContinuousMap.ext fun x => Prod.ext rfl ?_
      exact (congrArg (M.forget h₂)
        (DFunLike.congr_fun (relabel_swap_comp_sectionMap_last pt) x.2)).trans
        (DFunLike.congr_fun (forget_comp_sectionMap hM h₂ (Fin.last n₂) pt) x.2)
    · rcases x with i | i
      · rw [addPoint_inl_apply]; exact Fin.ext (by simp [blockLabel])
      · induction i using Fin.lastCases with
        | last => rw [addPoint_inr_last]; exact Fin.ext (by simp [blockLabel])
        | cast j => rw [addPoint_inr_castSucc]; exact Fin.ext (by simp [blockLabel])
  · rw [if_neg hsym, zero_smul, zero_smul]

open scoped Classical in
/-- **The push-forward with the new point on the first side, at the sphere**: minus the class times
`ψ` of the second side, and times that of the first side too where the sides are of one type, plus
the tails of the type of the second side. -/
theorem pullback_middleSphere_glueSepLeft (hψ : PsiGluingFacts M) (hF : ForgetFacts M)
    (hY : IsPairFamily M Y)
    (hpieces : HasSepSepPieces M h₁ (by omega) (sphereSplit h₁ h₂))
    {βl : ComplexCohomology (M.space (g₁ + g₂) (n₁ + n₂ + 1))}
    (hl : IsPushforward (glueSepLeft M rfl rfl) (pairIntegral M g₁ (n₁ + 2) g₂ (n₂ + 1))
      (M.integral (g₁ + g₂) (n₁ + n₂ + 1))
      (ComplexCohomology.pullback ((M.forget h₁).prodMap (ContinuousMap.id _))
        (Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl))) βl)
    {δ : LegSplit g₁ n₁ 0 1 → ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}
    (hδ : ∀ t : LegSplit g₁ n₁ 0 1, IsPushforward
      ((labelGlue M t.genus_eq (addPoint t.label)).prodMap (ContinuousMap.id _))
      (leftTripleIntegral M t.genusFst (t.legs.card + 1) t.genusSnd (t.legsᶜ.card + 1 + 1)
        g₂ (n₂ + 1))
      (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (ComplexCohomology.pullback
        (((ContinuousMap.id _).prodMap
            (glueSepLeft M (n₁ := t.legsᶜ.card) (n₂ := n₂)
              (rfl : t.genusSnd + g₂ = t.genusSnd + g₂) rfl)).comp
          ⟨Homeomorph.prodAssoc _ _ _, (Homeomorph.prodAssoc _ _ _).continuous⟩)
        (Y t.genusFst t.legs.card (t.genusSnd + g₂) (t.legsᶜ.card + n₂)
          (by rw [← Nat.add_assoc, t.genus_eq]) (blockLeft t.label n₂))) (δ t)) :
    ComplexCohomology.pullback (middleSphere M rfl rfl pt) βl =
      -((if g₁ = g₂ ∧ n₁ = 0 ∧ n₂ = 0 then 1 else 0 : ℂ) •
          (pullFst (M.psiClass (Fin.last n₁)) * Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)) +
        pullSnd (M.psiClass (Fin.last n₂)) * Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)) +
      ∑ t : LegSplit g₁ n₁ 0 1,
        (if t.genusFst = g₂ ∧ t.legs = ∅ ∧ n₂ = 0 then 1 else 0 : ℂ) • δ t := by
  have := subsingleton_space_zero_three hM
  set y := Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl) with hy
  have h₂' : 2 < 2 * g₂ + (n₂ + 1 + 1) := by omega
  have hg' : g₂ + g₁ = g₁ + g₂ := Nat.add_comm _ _
  let Y' := spherePair M hg' (rfl : n₁ + n₂ = n₁ + n₂) h₁ y
  have hY' : IsPairFamily M Y' := isPairFamily_transportFamily (Nat.succ_ne_zero _)
  -- the push-forward is that of the split
  have e₀ : Y' g₂ n₂ g₁ (n₁ + 1) hg' (newPointLabel rfl) = ComplexCohomology.pullback
      ((ContinuousMap.id _).prodMap (forgetPenultimate M h₁))
      (ComplexCohomology.pullback ContinuousMap.prodSwap y) := by
    conv_lhs => rw [show newPointLabel (rfl : n₁ + n₂ = n₁ + n₂) =
      ((1 : Equiv.Perm (Fin n₂)).sumCongr (1 : Equiv.Perm (Fin (n₁ + 1)))).trans
        (newPointLabel rfl) from Equiv.ext fun x => by cases x <;> rfl]
    exact (transportFamily_sumCongr (Nat.succ_ne_zero _) _ _).trans (pullback_prodMap_relabel_one _)
  have hβ : IsPushforward (labelGlue M hg' (newPointLabel rfl))
      (pairIntegral M g₂ (n₂ + 1) g₁ (n₁ + 1 + 1)) (M.integral (g₁ + g₂) (n₁ + n₂ + 1))
      (Y' g₂ n₂ g₁ (n₁ + 1) hg' (newPointLabel rfl)) βl := by
    rw [e₀, labelGlue_newPointLabel rfl hg' rfl]
    convert IsPushforward.comp_of_integral_eq (I' := pairIntegral M g₂ (n₂ + 1) g₁ (n₁ + 1 + 1))
      (h := ContinuousMap.prodSwap.comp ((ContinuousMap.id (M.space g₂ (n₂ + 1))).prodMap
        (M.relabel (g := g₁)
          (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom))
      (fun x => ?_) hl using 1
    · simp only [ComplexCohomology.pullback, singularCohomologyRingMap_map]
      rfl
    · rw [ComplexCohomology.pullback, ← singularCohomologyRingMap_map]
      have hr := pairIntegral_relabel_space hM g₂ (n₂ + 1) g₁ (n₁ + 1 + 1) h₂ (by omega) 1
        (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))
      rw [M.relabel_one] at hr
      exact (hr _).trans (pairIntegral_swap_space hM _ _ _ _ h₂ (by omega) x)
  have hsplit := hY'.splitPush_eq hM hg' (newPointLabel rfl) h₂ (by omega) hβ
  -- the pieces of the split
  have hs : 2 < 2 * g₁ + (n₁ + 1) := h₁
  choose P₁ hP₁ using fun t : LegSplit g₁ n₁ 0 1 => exists_linearPush_pair hM
    (n₁ := n₁ + 1) hs (n₂ := n₂ + 1 + 1) h₂'
    ((labelGlue M t.genus_eq (addPoint t.label)).prodMap
      (ContinuousMap.id (M.space g₂ (n₂ + 1 + 1))))
    (leftTripleIntegral M t.genusFst (t.legs.card + 1) t.genusSnd (t.legsᶜ.card + 1 + 1)
      g₂ (n₂ + 1 + 1))
  choose P₂ hP₂ using fun t : LegSplit g₂ (n₂ + 1) 0 1 => exists_linearPush_pair hM
    (n₁ := n₁ + 1) hs (n₂ := n₂ + 1 + 1) h₂'
    ((ContinuousMap.id (M.space g₁ (n₁ + 1))).prodMap
      (labelGlue M t.genus_eq (addPoint t.label)))
    (rightTripleIntegral M g₁ (n₁ + 1) t.genusFst (t.legs.card + 1) t.genusSnd
      (t.legsᶜ.card + 1 + 1))
  have key := hpieces Y' hY' _ _ (fun t => hP₁ t _) (fun t => hP₂ t _)
  rw [middleSphere_eq hM pt, ← singularCohomologyRingMap_map]
  rw [show βl = splitPush M (sphereSplit h₁ h₂) _ from hsplit.symm]
  erw [key]
  simp only [map_add, map_sum, map_smul]
  rw [if_neg (sphereSplit_swap_ne h₁ h₂ h₂'), add_zero]
  set σ := ComplexCohomology.pullback
    ((ContinuousMap.id (M.space g₁ (n₁ + 1))).prodMap (sectionMap M (g := g₂) (Fin.last n₂) pt))
  have hmain : -(if sphereSplit h₁ h₂ = Split.ofLabel rfl (blockLabel rfl) h₁ h₂' then 1 else 0 :
      ℂ) • σ ((pullFst (M.psiClass (Fin.last n₁)) + pullSnd (M.psiClass (Fin.last (n₂ + 1)))) *
        Y' g₁ n₁ g₂ (n₂ + 1) rfl (blockLabel rfl)) =
      -((if g₁ = g₂ ∧ n₁ = 0 ∧ n₂ = 0 then 1 else 0 : ℂ) •
        (pullFst (M.psiClass (Fin.last n₁)) * y)) :=
    pullback_sectionMap_psiTerm hM h₁ h₂ pt hψ hY h₂'
  rw [neg_add]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) hmain ?_) ?_).trans (add_right_comm _ _ _)
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [if_congr (extendLeft_eq_sphereSplit_iff h₁ h₂ h₂' t) rfl rfl,
      if_neg (extendLeft_ne_sphereSplit_swap h₁ h₂ h₂' t), add_zero]
    by_cases ht : t.genusFst = g₂ ∧ t.legs = ∅ ∧ n₂ = 0
    · rw [if_pos ht, one_smul, one_smul]
      exact pullback_sectionMap_left hM h₁ h₂ pt hY t ht (hP₁ t _) (hδ t)
    · rw [if_neg ht, zero_smul, zero_smul]
  · let t₀ : LegSplit g₂ (n₂ + 1) 0 1 :=
      { genusFst := g₂
        genusSnd := 0
        legs := Finset.univ.map Fin.castSuccEmb
        genus_eq := rfl
        stable_fst := by simp; omega
        stable_snd := by
          rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin,
            Fintype.card_fin]
          omega }
    refine (Finset.sum_eq_single t₀ (fun t _ ht => ?_) (by simp)).trans ?_
    · rw [if_neg (c := t.extendRight h₁ = sphereSplit h₁ h₂) fun h => ht ?_, zero_add]
      · by_cases hsw : t.extendRight h₁ = (sphereSplit h₁ h₂).swap
        · have hlegs := eq_tail_of_extendRight_eq_sphereSplit_swap h₁ h₂ t hsw
          have hc : t.legs.card = 1 := by rw [hlegs]; rfl
          rw [if_pos hsw, one_smul]
          refine pullback_sectionMap_tail hM h₁ h₂ pt hψ hF t.genus_eq t.label hc (fun i => ?_)
            (by have := t.stable_fst; omega) (by have := t.stable_snd; omega) (hP₂ t _)
          exact Finset.mem_singleton.1 (hlegs ▸ Finset.orderEmbOfFin_mem t.legs rfl i)
        · rw [if_neg hsw, zero_smul]
      · obtain ⟨hg, hlegs⟩ := (extendRight_eq_sphereSplit_iff h₁ h₂ t).1 h
        exact LegSplit.ext hg (by have := t.genus_eq; show t.genusSnd = 0; omega) hlegs
    · have e : t₀.extendRight h₁ = sphereSplit h₁ h₂ :=
        (extendRight_eq_sphereSplit_iff h₁ h₂ t₀).2 ⟨rfl, rfl⟩
      have hne : t₀.extendRight h₁ ≠ (sphereSplit h₁ h₂).swap := fun h => by
        have hm : Fin.last n₂ ∈ t₀.legs := by
          rw [eq_tail_of_extendRight_eq_sphereSplit_swap h₁ h₂ t₀ h]
          exact Finset.mem_singleton_self _
        simp [t₀] at hm
      rw [if_pos e, if_neg hne, add_zero, one_smul]
      refine pullback_sectionMap_self hM h₁ h₂ pt hY t₀.genus_eq t₀.label rfl (by simp [t₀])
        (fun i => ?_) (hP₂ t₀ _)
      have hmono : StrictMono fun k : Fin t₀.legs.card =>
          (Fin.cast (by simp [t₀]) k : Fin n₂).castSucc := fun a b hab => hab
      exact congrArg Fin.val
        (congrFun (Finset.orderEmbOfFin_unique rfl (fun k => by simp [t₀]) hmono) i).symm


end Pieces

end StableMappingClass.Recon
