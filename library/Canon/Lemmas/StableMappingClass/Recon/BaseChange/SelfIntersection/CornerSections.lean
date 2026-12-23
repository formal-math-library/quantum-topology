/-
The corners at two points pulled back along the section at one of them.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.BranchCorners
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Separating
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetLifts
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Dilaton

/-!
# The corners pulled back along a section

Along the section at one of the two points the new node crosses the other corners transversally,
and they become the corners of the curves without the new point.  The corner which is that node
itself contributes twice the cotangent class at the point, with the opposite sign.

Route: the base changes of separating against either gluing, applied to the gluing of the sphere.

## Main results

* `forget_cornerLoop_section`, `forget_cornerSplit_section`: forgetting the new point
  after a transversal piece.
* `pullback_sectionMap_branchCorners`: the corners along the section.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g g' m : ℕ}

/-- The section at the last point glues the sphere there. -/
theorem sectionMap_last (pt : M.space 0 3) :
    sectionMap M (g := g) (Fin.last m) pt = glueSphere M g m pt := by
  rw [sectionMap_eq, Equiv.swap_self, ← Equiv.Perm.one_def,
    show extendPerm (1 : Equiv.Perm (Fin (m + 1))) = 1 by simp [extendPerm, Equiv.Perm.one_def],
    M.relabel_one, M.relabel_one]
  rfl

/-- Forgetting the sphere glued at the last point. -/
theorem forget_glueSphere_apply (hM : M.IsDeligneMumford) (hs : 2 < 2 * g + (m + 1))
    (pt : M.space 0 3) (x : M.space g (m + 1)) :
    M.forget hs (glueSphere M g m pt x) = x := by
  have := subsingleton_space_zero_three hM
  rw [← sectionMap_last]
  exact DFunLike.congr_fun (forget_comp_sectionMap hM hs _ pt) x

/-- The labels of a loop through the branches of a section and another point. -/
theorem cornerExchange_mul_labelPerm (c : Fin m) :
    cornerExchange (n := m + 2) (Fin.last m).castSucc c.castSucc.castSucc *
        labelPerm (addPairLeft (blockLabel (rfl : m + 2 = m + 2))) =
      Fin.cycleIcc (Fin.last (m + 1)).castSucc.castSucc (Fin.last (m + 3)) *
        extendPerm (cornerExchange (Fin.last m) c.castSucc *
          Fin.cycleIcc (Fin.last m).castSucc.castSucc (Fin.last (m + 2))) := by
  have hsw : ∀ {k : ℕ} (a b x : Fin k), (Equiv.swap a b x : ℕ) =
      if (x : ℕ) = a then (b : ℕ) else if (x : ℕ) = b then (a : ℕ) else x := fun a b x => by
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> rfl
  have hcyc : ∀ {k : ℕ} (j x : Fin (k + 1)), (Fin.cycleIcc j (Fin.last k) x : ℕ) =
      if x = Fin.last k then (j : ℕ) else if (x : ℕ) < j then (x : ℕ) else x + 1 := fun j x => by
    split_ifs with hx hlt
    · rw [hx, Fin.cycleIcc_of_last (Fin.le_last j)]
    · rw [cycleIcc_apply_val _ _ _ (Fin.lt_last_iff_ne_last.2 hx), if_pos hlt]
    · rw [cycleIcc_apply_val _ _ _ (Fin.lt_last_iff_ne_last.2 hx), if_neg hlt]
  have hl : ∀ i : Fin (m + 2 + 2),
      (labelPerm (addPairLeft (blockLabel (rfl : m + 2 = m + 2))) i : ℕ) =
        if (i : ℕ) < m then (i : ℕ) else if (i : ℕ) < m + 2 then i + 2 else i - 2 := fun i => by
    obtain ⟨k, rfl⟩ := (finSumFinEquiv (m := m + 2) (n := 2)).surjective i
    rw [show labelPerm (addPairLeft (blockLabel (rfl : m + 2 = m + 2))) (finSumFinEquiv k) =
      addPairLeft (blockLabel rfl) k from
        congrArg (addPairLeft (blockLabel rfl)) (finSumFinEquiv.symm_apply_apply k)]
    rcases k with k | k
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · rw [addPairLeft_castAdd]; simp [blockLabel]
      · rw [addPairLeft_natAdd]; simp [show (k : ℕ) < 2 from k.isLt]; omega
    · rw [addPairLeft_inr]; simp [blockLabel]; split_ifs <;> omega
  have := c.isLt
  have hE : ∀ j : Fin (m + 2 + 2),
      (cornerExchange (n := m + 2) (Fin.last m).castSucc c.castSucc.castSucc j : ℕ) =
        if (j : ℕ) = m then m + 2 else if (j : ℕ) = m + 2 then m
        else if (j : ℕ) = c then m + 3 else if (j : ℕ) = m + 3 then (c : ℕ) else j := fun j => by
    simp only [cornerExchange, Equiv.Perm.mul_apply, hsw, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> omega
  have hP : ∀ j : Fin (m + 2 + 1), ((cornerExchange (Fin.last m) c.castSucc *
      Fin.cycleIcc (Fin.last m).castSucc.castSucc (Fin.last (m + 2))) j : ℕ) =
        if (j : ℕ) = m + 2 then m + 1 else if (j : ℕ) = m + 1 then (c : ℕ)
        else if (j : ℕ) = c then m + 2 else j := fun j => by
    have hj := hcyc (Fin.last m).castSucc.castSucc j
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at hj
    simp only [cornerExchange, Equiv.Perm.mul_apply, hsw, Fin.val_castSucc, Fin.val_last]
    rw [hj]
    have := j.isLt
    split_ifs <;> omega
  refine Equiv.ext fun i => Fin.ext ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hE, hl, hcyc]
  induction i using Fin.lastCases with
  | last =>
    rw [extendPerm_last]
    simp only [Fin.val_last, Fin.val_castSucc]
    split_ifs <;> omega
  | cast i =>
    rw [extendPerm_castSucc, if_neg (Fin.castSucc_lt_last _).ne, Fin.val_castSucc,
      Fin.val_castSucc, hP, Fin.val_castSucc, Fin.val_castSucc, Fin.val_last]
    have := i.isLt
    split_ifs <;> omega

/-- **A loop at the branches of a section**: forgetting the new point gives the loop at the two
points. -/
theorem forget_cornerLoop_section (hM : M.IsDeligneMumford) (h : g' + 1 = g)
    (hs : 2 < 2 * g + (m + 1)) (hs' : 2 < 2 * g' + (m + 3)) (c : Fin m) (pt : M.space 0 3)
    (x : M.space g' (m + 1 + 2)) :
    M.forget hs (cornerLoop M (n := m + 2) (Fin.last m).castSucc c.castSucc.castSucc h
        (labelGlue M (Nat.add_zero g') (addPairLeft (blockLabel (rfl : m + 2 = m + 2)))
          (M.relabel (Fin.cycleIcc (Fin.last m).castSucc.castSucc (Fin.last (m + 2)))⁻¹ x, pt))) =
      cornerLoop M (n := m + 1) (Fin.last m) c.castSucc h x := by
  set p := cornerExchange (Fin.last m) c.castSucc *
    Fin.cycleIcc (Fin.last m).castSucc.castSucc (Fin.last (m + 2))
  set y := M.relabel (g := g') (Fin.cycleIcc (Fin.last m).castSucc.castSucc (Fin.last (m + 2)))⁻¹ x
  show M.forget hs (M.glueNonsep (n := m + 2) h
    (M.relabel _ (M.relabel _ (glueSphere M g' (m + 2) pt y)))) = _
  rw [relabel_relabel, cornerExchange_mul_labelPerm, ← relabel_relabel]
  refine (DFunLike.congr_fun (forget_comp_glueNonsepNew M hM h hs hs') _).trans ?_
  refine congrArg (M.glueNonsep (n := m + 1) h) ?_
  refine (DFunLike.congr_fun (forget_comp_relabel_extendPerm hM hs' p) _).trans ?_
  show M.relabel p (M.forget hs' (glueSphere M g' (m + 2) pt y)) = _
  rw [forget_glueSphere_apply hM hs', relabel_relabel, mul_inv_cancel_right]

/-- The labels of the second side of a corner at the sphere of a section. -/
theorem swap_mul_cycleIcc_inv (k : ℕ) :
    Equiv.swap (Fin.natAdd k (0 : Fin 2)).castSucc (Fin.last (k + 2)) *
        (Fin.cycleIcc (⟨k, by omega⟩ : Fin (k + 2 + 1)) (Fin.last (k + 2)))⁻¹ =
      Equiv.swap (Fin.last (k + 1)).castSucc (Fin.last (k + 2)) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Equiv.ext fun i => Fin.ext ?_
  rw [Equiv.Perm.mul_apply]
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.cycleIcc_of_last (Fin.le_last _)]
    simp [Equiv.swap_apply_def, Fin.ext_iff]
  | cast i =>
    simp only [Equiv.swap_apply_def, Fin.ext_iff, cycleIcc_apply_val _ _ _
      (Fin.castSucc_lt_last i), Fin.val_castSucc, Fin.val_last, Fin.val_natAdd, Fin.val_zero]
    have := i.isLt
    split_ifs <;> simp_all [cycleIcc_apply_val _ _ _ (Fin.castSucc_lt_last i)]
    omega

/-- The third block of two points is two new points. -/
theorem blockLeft_two {a b : ℕ} (l : Fin a ⊕ Fin b ≃ Fin m) :
    blockLeft l 2 = addPoint (addPoint l) := by
  refine Equiv.ext fun i => ?_
  rcases i with i | i
  · rw [blockLeft_inl, addPoint_inl_apply, addPoint_inl_apply]
    exact Fin.ext rfl
  · induction i using Fin.lastCases with
    | last =>
      rw [addPoint_inr_last, show Fin.last (b + 1) = Fin.natAdd b (1 : Fin 2) from Fin.ext rfl,
        blockLeft_inr_natAdd]
      exact Fin.ext rfl
    | cast i =>
      rw [addPoint_inr_castSucc]
      induction i using Fin.lastCases with
      | last =>
        rw [addPoint_inr_last,
          show (Fin.last b).castSucc = Fin.natAdd b (0 : Fin 2) from Fin.ext rfl,
          blockLeft_inr_natAdd]
        exact Fin.ext rfl
      | cast i =>
        rw [addPoint_inr_castSucc,
          show i.castSucc.castSucc = Fin.castAdd 2 i from Fin.ext rfl, blockLeft_inr_castAdd]
        exact Fin.ext rfl

/-- **A separating node beside the node of a section**: forgetting the new point gives the corner
at the two points. -/
theorem forget_cornerSplit_section (hM : M.IsDeligneMumford)
    (hs : 2 < 2 * g + (m + 1)) (t : LegSplit g m 0 1) (k : Fin t.legs.card) (pt : M.space 0 3)
    (x₁ : M.space t.genusFst (t.legs.card + 1))
    (x₂ : M.space t.genusSnd (t.legsᶜ.card + 1 + 1)) :
    M.forget hs (cornerSplit M (show t.genusFst + (t.genusSnd + 0) = g from t.genus_eq)
        (blockLeft t.label 2) k (Fin.natAdd t.legsᶜ.card (0 : Fin 2))
        (x₁, glueSepLeft M (n₁ := t.legsᶜ.card) (n₂ := 2) rfl rfl (x₂, pt))) =
      cornerSplit M t.genus_eq (addPoint t.label) k (Fin.last t.legsᶜ.card) (x₁, x₂) := by
  have hsnd : 2 < 2 * t.genusSnd + (t.legsᶜ.card + 1 + 1) := t.stable_snd
  let y := glueSphere M t.genusSnd (t.legsᶜ.card + 1) pt (M.relabel (g := t.genusSnd)
    (Equiv.swap (Fin.last t.legsᶜ.card).castSucc (Fin.last (t.legsᶜ.card + 1))) x₂)
  have hy : M.relabel
      (Equiv.swap (Fin.natAdd t.legsᶜ.card (0 : Fin 2)).castSucc (Fin.last (t.legsᶜ.card + 2)))
        (glueSepLeft M (n₁ := t.legsᶜ.card) (n₂ := 2)
          (rfl : t.genusSnd + 0 = t.genusSnd + 0) rfl (x₂, pt)) =
      M.relabel (g := t.genusSnd) (Equiv.swap (Fin.last (t.legsᶜ.card + 1)).castSucc
        (Fin.last (t.legsᶜ.card + 2))) y :=
    (relabel_relabel _ _ _).trans (congrArg (fun σ => M.relabel (g := t.genusSnd) σ y)
      (swap_mul_cycleIcc_inv t.legsᶜ.card))
  have key := DFunLike.congr_fun (GluingCalculus.forget_comp_labelGlue_addPoint
    (forgetGlueFacts_of_isDeligneMumford hM) t.genus_eq (addPoint t.label) hs t.stable_fst hsnd)
    (M.relabel (Equiv.swap k.castSucc (Fin.last _)) x₁, y)
  simp only [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, Prod.map_apply,
    ContinuousMap.id_apply, M.relabel_one, forget_glueSphere_apply hM hsnd, y] at key
  show M.forget hs (labelGlue M _ (blockLeft t.label 2) (_, M.relabel _ _)) = _
  rw [blockLeft_two]
  refine Eq.trans ?_ key
  exact congrArg (fun z => M.forget hs (labelGlue M _ _ (M.relabel _ x₁, z))) hy

/-- A class on a product with a point is that of its slice. -/
theorem eq_pullFst_slice {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] [Subsingleton Y]
    (p : Y) (a : ComplexCohomology (X × Y)) :
    a = pullFst (Y := Y) (ComplexCohomology.pullback
      ((ContinuousMap.id X).prodMk (ContinuousMap.const X p)) a) * pullSnd (X := X) 1 := by
  rw [map_one, mul_one]
  show a = ComplexCohomology.pullback (ContinuousMap.fst : C(X × Y, X)) _
  rw [singularCohomologyRingMap_map, show ((ContinuousMap.id X).prodMk
    (ContinuousMap.const X p)).comp ContinuousMap.fst = ContinuousMap.id (X × Y) from
      ContinuousMap.ext fun x => Prod.ext rfl (Subsingleton.elim _ _),
    singularCohomologyRingMap_id]
  rfl

/-- The slice of a class of the first factor. -/
theorem pullback_slice_pullFst {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] (p : Y)
    (a : ComplexCohomology X) :
    ComplexCohomology.pullback ((ContinuousMap.id X).prodMk (ContinuousMap.const X p))
      (pullFst (Y := Y) a * pullSnd (X := X) 1) = a := by
  rw [map_one, mul_one]
  show ComplexCohomology.pullback _
    (ComplexCohomology.pullback (ContinuousMap.fst : C(X × Y, X)) a) = a
  rw [singularCohomologyRingMap_map, show (ContinuousMap.fst : C(X × Y, X)).comp
    ((ContinuousMap.id X).prodMk (ContinuousMap.const X p)) = ContinuousMap.id X from rfl,
    singularCohomologyRingMap_id]
  rfl

variable (hM : M.IsDeligneMumford) (C : GluingPushFacts M) (H : IntersectionFacts M)
include hM

/-- The loops through the two points along the section at the last. -/
theorem pullback_glueSphere_loops (hSN : SepNonsepPieces M) (hs : 2 < 2 * g + (m + 1))
    (c : Fin m) (pt : M.space 0 3) (y : ComplexCohomology (M.space g (m + 1)))
    (z : {z : Fin g // (z : ℕ) + 1 = g}) :
    ComplexCohomology.pullback (glueSphere M g m pt)
        (loopPush M (n := m + 2) z.2 (ComplexCohomology.pullback
          (cornerLoop M (Fin.last m).castSucc c.castSucc.castSucc z.2)
          (ComplexCohomology.pullback (M.forget hs) y))) =
      loopPush M (n := m + 1) z.2
        (ComplexCohomology.pullback (cornerLoop M (Fin.last m) c.castSucc z.2) y) := by
  have : Subsingleton (M.space 0 (2 + 1)) := subsingleton_space_zero_three hM
  have hz := z.2
  have hs' : 2 < 2 * (z.1 : ℕ) + (m + 1 + 2) := by omega
  have key := hSN (z.1 : ℕ) g m 0 2 z.2 hs (by omega)
    (ComplexCohomology.pullback (cornerLoop M (Fin.last m).castSucc c.castSucc.castSucc z.2)
      (ComplexCohomology.pullback (M.forget hs) y))
    (fun z₁ => pullFst (loopPush M (n := m + 1) z₁.2
      (ComplexCohomology.pullback (cornerLoop M (Fin.last m) c.castSucc z₁.2) y)) * pullSnd 1)
    (fun z₁ => z₁.1.elim0) (fun z₁ => ?_) (fun z₁ => z₁.1.elim0)
  · rw [glueSphere, ← singularCohomologyRingMap_map]
    refine (congrArg _ key).trans ?_
    rw [Fintype.sum_eq_single z fun z₁ hne => (hne (Subtype.ext (Fin.ext (by
      have := z₁.2; omega)))).elim, Finset.sum_eq_zero fun z₁ _ => z₁.1.elim0, add_zero]
    exact pullback_slice_pullFst pt _
  · obtain rfl : z₁ = z := Subtype.ext (Fin.ext (by have := z₁.2; omega))
    have key' : ∀ B : C(M.space (z₁.1 : ℕ) (m + 1 + 2) × M.space 0 (2 + 1),
        M.space (z₁.1 : ℕ) (m + 2 + 2)),
        (∀ x, M.forget hs (cornerLoop M (Fin.last m).castSucc c.castSucc.castSucc z₁.2 (B (x, pt)))
          = cornerLoop M (Fin.last m) c.castSucc z₁.2 x) →
        IsPushforward ((M.glueNonsep (n := m + 1) z₁.2).hom.prodMap (ContinuousMap.id _))
          (pairIntegral M (z₁.1 : ℕ) (m + 1 + 2) 0 (2 + 1)) (pairIntegral M g (m + 1) 0 (2 + 1))
          (ComplexCohomology.pullback B (ComplexCohomology.pullback
            (cornerLoop M (Fin.last m).castSucc c.castSucc.castSucc z₁.2)
            (ComplexCohomology.pullback (M.forget hs) y)))
          (pullFst (loopPush M (n := m + 1) z₁.2 (ComplexCohomology.pullback
            (cornerLoop M (Fin.last m) c.castSucc z₁.2) y)) * pullSnd 1) := fun B hB => by
      have e : ComplexCohomology.pullback
          ((ContinuousMap.id (M.space (z₁.1 : ℕ) (m + 1 + 2))).prodMk
            (ContinuousMap.const (M.space (z₁.1 : ℕ) (m + 1 + 2)) (pt : M.space 0 (2 + 1))))
          (ComplexCohomology.pullback B (ComplexCohomology.pullback
            (cornerLoop M (Fin.last m).castSucc c.castSucc.castSucc z₁.2)
            (ComplexCohomology.pullback (M.forget hs) y))) =
          ComplexCohomology.pullback (cornerLoop M (Fin.last m) c.castSucc z₁.2) y := by
        simp only [singularCohomologyRingMap_map]
        exact congrArg (fun f => ComplexCohomology.pullback f y) (ContinuousMap.ext hB)
      rw [eq_pullFst_slice pt (ComplexCohomology.pullback B _), e]
      exact isPushforward_loopPush_prod hM z₁.2 hs' (by omega) _ _
    exact key' _ fun x => forget_cornerLoop_section hM z₁.2 hs hs' c pt x

include C H

/-- **The corners along the section at the last point.** -/
theorem pullback_glueSphere_branchCorners (hSN : SepNonsepPieces M) (hSS : SepSepPieces M)
    (hs : 2 < 2 * g + (m + 1)) (c : Fin m) (pt : M.space 0 3)
    (y : ComplexCohomology (M.space g (m + 1))) :
    ComplexCohomology.pullback (glueSphere M g m pt)
        (branchCorners M (Fin.last m).castSucc c.castSucc.castSucc
          (ComplexCohomology.pullback (M.forget hs) y)) =
      branchCorners M (Fin.last m) c.castSucc y - (2 : ℂ) • (M.psiClass (Fin.last m) *
        ComplexCohomology.pullback
          (M.relabel (g := g) (Equiv.swap c.castSucc (Fin.last m))).hom y) := by
  have : Subsingleton (M.space 0 3) := subsingleton_space_zero_three hM
  have : Subsingleton (M.space 0 (2 + 1)) := subsingleton_space_zero_three hM
  set w := ComplexCohomology.pullback (M.forget hs) y with hw
  let Y := branchFamily M (g := g + 0) (Fin.last m).castSucc c.castSucc.castSucc w
  have hY : IsPairFamily M Y := isPairFamily_branchFamily _ _ _
  have key := glueSep_labelPush_of_pieces hM hSS g m 0 2 hs (by omega) Y hY Unit
    (fun _ => Finset.univ)
    (fun t _ => branchFamily M (Fin.last m) c.castSucc y t.genusFst t.legs.card t.genusSnd
      (t.legsᶜ.card + 1) t.genus_eq (addPoint t.label))
    (fun _ _ => 1) (fun _ => ∅) (fun _ _ => 0) (fun _ _ => 0) (fun t => ?_) (fun t => ?_)
  · rw [branchCorners, branchCorners, map_add, map_sum,
      C.sum_splitPush_addOne H (isPairFamily_branchFamily (Fin.last m) c.castSucc y),
      add_sub_assoc]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun z _ => pullback_glueSphere_loops hM hSN hs c pt y z) ?_
    rw [glueSphere, ← singularCohomologyRingMap_map]
    refine (congrArg _ key).trans ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.sum_empty,
      Finset.sum_const_zero, smul_zero, add_zero, psiClass_eq_zero_of_subsingleton, map_zero]
    have hmid : ComplexCohomology.pullback ((ContinuousMap.id (M.space g (m + 1))).prodMk
          (ContinuousMap.const _ pt)) (Y g m 0 2 rfl (blockLabel rfl)) =
        ComplexCohomology.pullback
          (M.relabel (g := g) (Equiv.swap c.castSucc (Fin.last m))).hom y := by
      simp only [Y, branchFamily,
        show (blockLabel (rfl : m + 2 = m + 2)).symm (Fin.last m).castSucc = .inr 0 from
          (Equiv.symm_apply_eq _).2 (Fin.ext rfl),
        show (blockLabel (rfl : m + 2 = m + 2)).symm c.castSucc.castSucc = .inl c from
          (Equiv.symm_apply_eq _).2 (Fin.ext rfl)]
      rw [hw, singularCohomologyRingMap_map, singularCohomologyRingMap_map]
      refine congrArg (fun f => ComplexCohomology.pullback f y) (ContinuousMap.ext fun x => ?_)
      rw [cornerSplit, labelGlue_blockLabel]
      show M.forget hs (M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl
        (M.relabel _ x, M.relabel _ pt)) = _
      rw [Subsingleton.elim (M.relabel (g := 0) (_ : Equiv.Perm (Fin 3)) pt) pt]
      exact forget_glueSphere_apply hM hs pt _
    rw [map_add, map_smul, map_smul, map_mul, map_sum, hmid, singularCohomologyRingMap_map,
      show (ContinuousMap.fst : C(M.space g (m + 1) × M.space 0 (2 + 1), M.space g (m + 1))).comp
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ pt)) = ContinuousMap.id _ from rfl,
      ComplexCohomology.pullback, singularCohomologyRingMap_id]
    simp only [pullback_slice_pullFst, AlgHom.id_apply]
    module
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [eq_pullFst_slice pt (ComplexCohomology.pullback _ _)]
    refine congrArg (fun a => pullFst a * pullSnd 1) ?_
    have hu : (blockLeft t.label 2).symm (Fin.last m).castSucc =
        .inr (Fin.natAdd t.legsᶜ.card (0 : Fin 2)) :=
      (Equiv.symm_apply_eq _).2 ((blockLeft_inr_natAdd t.label 2 0).trans (Fin.ext rfl)).symm
    have hu' : (addPoint t.label).symm (Fin.last m) = .inr (Fin.last _) :=
      (Equiv.symm_apply_eq _).2 (addPoint_inr_last t.label).symm
    simp only [Y, branchFamily, hu, hu']
    obtain ⟨k | k, rfl⟩ := t.label.surjective c
    · simp only [
        show (blockLeft t.label 2).symm (t.label (.inl k)).castSucc.castSucc = .inl k from
          (Equiv.symm_apply_eq _).2 ((blockLeft_inl t.label 2 k).trans (Fin.ext rfl)).symm,
        show (addPoint t.label).symm (t.label (.inl k)).castSucc = .inl k from
          (Equiv.symm_apply_eq _).2 (addPoint_inl_apply t.label k).symm,
        hw, singularCohomologyRingMap_map]
      exact congrArg (fun f => ComplexCohomology.pullback f y) (ContinuousMap.ext fun x =>
        forget_cornerSplit_section hM hs t k pt x.1 x.2)
    · simp only [
        show (blockLeft t.label 2).symm (t.label (.inr k)).castSucc.castSucc =
            .inr (Fin.castAdd 2 k) from
          (Equiv.symm_apply_eq _).2
            ((blockLeft_inr_castAdd t.label 2 k).trans (Fin.ext rfl)).symm,
        show (addPoint t.label).symm (t.label (.inr k)).castSucc = .inr k.castSucc from
          (Equiv.symm_apply_eq _).2 (addPoint_inr_castSucc t.label k).symm, map_zero]
  · have := t.genus_eq
    have := t.stable_fst
    have := t.stable_snd
    have := Finset.card_add_card_compl t.legs
    rw [Fintype.card_fin] at this
    omega

/-- **The corners at two points along the section at one of them.** -/
theorem pullback_sectionMap_branchCorners (hSN : SepNonsepPieces M) (hSS : SepSepPieces M)
    (hs : 2 < 2 * g + (m + 1)) {i j : Fin (m + 1)} (hji : j ≠ i) (pt : M.space 0 3)
    (y : ComplexCohomology (M.space g (m + 1))) :
    ComplexCohomology.pullback (sectionMap M i pt)
        (branchCorners M i.castSucc j.castSucc (ComplexCohomology.pullback (M.forget hs) y)) =
      branchCorners M i j y - (2 : ℂ) • (M.psiClass i *
        ComplexCohomology.pullback (M.relabel (g := g) (Equiv.swap j i)).hom y) := by
  have : Subsingleton (M.space 0 3) := subsingleton_space_zero_three hM
  set σ := Equiv.swap i (Fin.last m) with hσ
  obtain ⟨c, hc⟩ : ∃ c : Fin m, σ j = c.castSucc :=
    ⟨(σ j).castPred fun hl => hji (σ.injective (hl.trans (Equiv.swap_apply_left i _).symm)),
      (Fin.castSucc_castPred _ _).symm⟩
  have hj : σ c.castSucc = j := by rw [← hc, hσ, Equiv.swap_apply_self]
  have hi : σ (Fin.last m) = i := Equiv.swap_apply_right i _
  have hσσ : σ.symm = σ := Equiv.symm_swap i _
  rw [sectionMap_eq, ← singularCohomologyRingMap_map,
    C.pullback_relabel_branchCorners H (by omega) (extendPerm σ),
    (Equiv.symm_apply_eq _).2 (show i.castSucc = extendPerm σ (Fin.last m).castSucc by
      rw [extendPerm_castSucc, hi]),
    (Equiv.symm_apply_eq _).2 (show j.castSucc = extendPerm σ c.castSucc.castSucc by
      rw [extendPerm_castSucc, hj]),
    singularCohomologyRingMap_map, forget_comp_relabel_extendPerm hM hs σ,
    ← singularCohomologyRingMap_map, ← singularCohomologyRingMap_map,
    pullback_glueSphere_branchCorners hM C H hSN hSS hs c pt, map_sub, map_smul, map_mul,
    C.pullback_relabel_branchCorners H hs σ, C.relabel g (m + 1) hs σ, hσσ, hi, hj]
  simp only [singularCohomologyRingMap_map, relabel_hom_comp]
  rw [hσ, Equiv.swap_mul_self, M.relabel_one]
  refine congrArg₂ (fun a b => a - (2 : ℂ) • (M.psiClass i * b)) ?_ ?_
  · rw [TopCat.hom_id, singularCohomologyRingMap_id]
    rfl
  · refine congrArg (fun τ => ComplexCohomology.pullback (M.relabel (g := g) τ).hom y) ?_
    rw [← hσ, ← hj, ← hi, Equiv.swap_apply_apply]
    simp [hσ, mul_assoc]

end StableMappingClass.Recon
