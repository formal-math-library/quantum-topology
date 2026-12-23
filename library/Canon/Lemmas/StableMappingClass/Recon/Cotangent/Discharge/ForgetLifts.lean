/-
Forgetting another point of a glued curve.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetSquare
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Kappa
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.SectionLaws

/-!
# Forgetting another point of a glued curve

A point of one of the curves is forgotten after gluing as before it, and with a new point on either
curve the two squares so obtained commute: by the laws of relabelling and gluing each comes down to
an identity of permutations, a transposition conjugated.  Forgetting the point before the last has
a right inverse, so its pullback is injective.

## Main results

* `StableMappingClass.Recon.forget_glueSep_right`, `forget_glueSep_left`, `forget_glueNonsep`:
  forgetting after gluing.
* `StableMappingClass.Recon.forgetPenultimate_glueSepRight`,
  `forgetPenultimate_glueSepLeft`, `forgetPenultimate_relabel_glueSepLeft`,
  `forgetPenultimate_relabel_glueSepRight`, `forgetPenultimate_glueNonsepNew`: the squares with a
  new point.
* `StableMappingClass.Recon.isPushforward_forget_relabel`: push-forward commutes with relabelling.
-/

open AlgebraicTopology Function ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g g' n g₁ n₁ g₂ n₂ : ℕ}

/-- Two relabellings of a point. -/
theorem relabel_relabel {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : M.space g n) :
    (M.relabel (g := g) σ).hom ((M.relabel (g := g) τ).hom x) =
      (M.relabel (g := g) (σ * τ)).hom x :=
  DFunLike.congr_fun (relabel_hom_comp σ τ) x

/-- Relabelling by one does nothing. -/
theorem relabel_one_apply {n : ℕ} (x : M.space g n) :
    (M.relabel (g := g) (1 : Equiv.Perm (Fin n))).hom x = x := by
  rw [M.relabel_one]
  rfl

/-- Relabelling a pair before gluing. -/
theorem glueSep_relabel_apply (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (σ₁ : Equiv.Perm (Fin n₁))
    (σ₂ : Equiv.Perm (Fin n₂)) (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)) :
    M.glueSep h h' ((M.relabel (g := g₁) (extendPerm σ₁)).hom x,
        (M.relabel (g := g₂) (extendPerm σ₂)).hom y) =
      (M.relabel (g := g) ((finSumFinEquiv.trans (finCongr h')).permCongr
        (σ₁.sumCongr σ₂))).hom (M.glueSep h h' (x, y)) :=
  DFunLike.congr_fun (congrArg TopCat.Hom.hom (M.relabel_glueSep h h' σ₁ σ₂)) (x, y)

/-- Relabelling the marks before non-separating gluing. -/
theorem glueNonsep_relabel_apply (h : g' + 1 = g) (σ : Equiv.Perm (Fin n))
    (x : M.space g' (n + 2)) :
    M.glueNonsep h ((M.relabel (g := g')
        (finSumFinEquiv.permCongr (σ.sumCongr (1 : Equiv.Perm (Fin 2))))).hom x) =
      (M.relabel (g := g) σ).hom (M.glueNonsep h x) :=
  DFunLike.congr_fun (congrArg TopCat.Hom.hom (M.relabel_glueNonsep h σ)) x

/-- The extension of one is one. -/
theorem extendPerm_one {n : ℕ} : extendPerm (1 : Equiv.Perm (Fin n)) = 1 := by
  refine Equiv.ext fun i => ?_
  induction i using Fin.lastCases with
  | last => rw [extendPerm_last]; rfl
  | cast i => rw [extendPerm_castSucc]; rfl

/-- A transposition of two points of the second block. -/
theorem permCongr_sumCongr_swap (h' : n₁ + n₂ = n) (a b : Fin n₂) :
    (finSumFinEquiv.trans (finCongr h')).permCongr ((1 : Equiv.Perm (Fin n₁)).sumCongr
        (Equiv.swap a b)) =
      Equiv.swap (Fin.cast h' (Fin.natAdd n₁ a)) (Fin.cast h' (Fin.natAdd n₁ b)) := by
  rw [Equiv.Perm.sumCongr_one_swap]
  exact Equiv.symm_trans_swap_trans _ _ _

/-- A transposition of two points of the first block. -/
theorem permCongr_swap_sumCongr (h' : n₁ + n₂ = n) (a b : Fin n₁) :
    (finSumFinEquiv.trans (finCongr h')).permCongr
        ((Equiv.swap a b).sumCongr (1 : Equiv.Perm (Fin n₂))) =
      Equiv.swap (Fin.cast h' (Fin.castAdd n₂ a)) (Fin.cast h' (Fin.castAdd n₂ b)) := by
  rw [Equiv.Perm.sumCongr_swap_one]
  exact Equiv.symm_trans_swap_trans _ _ _

/-- A transposition of two marks beside the two points of a node. -/
theorem permCongr_swap_node {n : ℕ} (a b : Fin n) :
    finSumFinEquiv.permCongr ((Equiv.swap a b).sumCongr (1 : Equiv.Perm (Fin 2))) =
      Equiv.swap a.castSucc.castSucc b.castSucc.castSucc := by
  rw [Equiv.Perm.sumCongr_swap_one]
  exact Equiv.symm_trans_swap_trans _ _ _

/-- The cycle to the last point, and on to one more. -/
theorem cycleIcc_castSucc_last (p : Fin (n + 1)) :
    Fin.cycleIcc p.castSucc (Fin.last (n + 1)) =
      extendPerm (Fin.cycleIcc p (Fin.last n)) *
        Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) := by
  refine Equiv.ext fun k => ?_
  rw [Equiv.Perm.mul_apply]
  induction k using Fin.lastCases with
  | last =>
    rw [Fin.cycleIcc_of_last (Fin.le_last _), Equiv.swap_apply_right, extendPerm_castSucc,
      Fin.cycleIcc_of_last (Fin.le_last _)]
  | cast k =>
    rcases (Fin.le_last k).lt_or_eq with hk | rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hk.ne (Fin.castSucc_inj.1 h))
          (Fin.castSucc_ne_last k), extendPerm_castSucc]
      rcases lt_or_ge k p with h | h
      · rw [Fin.cycleIcc_of_lt h, Fin.cycleIcc_of_lt (Fin.castSucc_lt_castSucc_iff.2 h)]
      · rw [Fin.cycleIcc_of_ge_of_lt h hk,
          Fin.cycleIcc_of_ge_of_lt (Fin.castSucc_le_castSucc_iff.2 h) (Fin.castSucc_lt_last k)]
        ext
        rw [Fin.val_castSucc, Fin.val_add_one_of_lt hk,
          Fin.val_add_one_of_lt (Fin.castSucc_lt_last k), Fin.val_castSucc]
    · rw [Equiv.swap_apply_left, extendPerm_last,
        Fin.cycleIcc_of_ge_of_lt (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last p))
          (Fin.castSucc_lt_last _)]
      ext
      rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last _), Fin.val_castSucc, Fin.val_last,
        Fin.val_last]

/-- The inverse cycles, likewise. -/
theorem swap_mul_extendPerm_cycleIcc_inv (p : Fin (n + 1)) :
    Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) *
        extendPerm (Fin.cycleIcc p (Fin.last n))⁻¹ =
      (Fin.cycleIcc p.castSucc (Fin.last (n + 1)))⁻¹ := by
  rw [cycleIcc_castSucc_last, mul_inv_rev, Equiv.swap_inv]
  rfl

variable (M) (hM : M.IsDeligneMumford)
include hM

/-- **Forgetting the last point of the second curve** after gluing. -/
theorem forget_glueSep_right (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (h'' : n₁ + (n₂ + 1) = n + 1)
    (hs : 2 < 2 * g + n) (hs₂ : 2 < 2 * g₂ + (n₂ + 1)) (x : M.space g₁ (n₁ + 1))
    (y : M.space g₂ (n₂ + 2)) :
    M.forget hs (M.glueSep h h'' (x, y)) =
      M.glueSep h h' (x, forgetPenultimate M hs₂ y) := by
  have e := DFunLike.congr_fun (forget_comp_glueSepRight M hM h h' hs hs₂)
    (x, (M.relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom y)
  refine Eq.trans ?_ e
  show _ = M.forget hs (M.glueSep h h'' (x, _))
  rw [show (M.relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom
      ((M.relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom y) = y by
    rw [relabel_relabel, Equiv.swap_mul_self, relabel_one_apply]]

/-- **Forgetting the last point of the first curve** after gluing. -/
theorem forget_glueSep_left (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (h'' : n₁ + 1 + n₂ = n + 1)
    (hs : 2 < 2 * g + n) (hs₁ : 2 < 2 * g₁ + (n₁ + 1)) (x : M.space g₁ (n₁ + 2))
    (y : M.space g₂ (n₂ + 1)) :
    M.forget hs ((M.relabel (g := g) (Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last n))⁻¹).hom
        (M.glueSep h h'' (x, y))) =
      M.glueSep h h' (forgetPenultimate M hs₁ x, y) := by
  have e := DFunLike.congr_fun (forget_comp_glueSepLeft M hM h h' hs hs₁)
    ((M.relabel (g := g₁) (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom x, y)
  refine Eq.trans ?_ e
  show _ = M.forget hs ((M.relabel (g := g) _).hom (M.glueSep h h'' (_, y)))
  rw [show (M.relabel (g := g₁) (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom
      ((M.relabel (g := g₁) (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom x) = x by
    rw [relabel_relabel, Equiv.swap_mul_self, relabel_one_apply]]

/-- **Forgetting the last point** after non-separating gluing. -/
theorem forget_glueNonsep (h : g' + 1 = g) (hs : 2 < 2 * g + n) (hs' : 2 < 2 * g' + (n + 2))
    (x : M.space g' (n + 3)) :
    M.forget hs (M.glueNonsep (n := n + 1) h x) =
      M.glueNonsep h (M.forget hs' ((M.relabel (g := g')
        (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))⁻¹).hom x)) := by
  have e := DFunLike.congr_fun (forget_comp_glueNonsepNew M hM h hs hs')
    ((M.relabel (g := g') (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))⁻¹).hom x)
  refine Eq.trans ?_ e
  show _ = M.forget hs (M.glueNonsep h _)
  rw [relabel_relabel, mul_inv_cancel, relabel_one_apply]

omit hM in
/-- Forgetting the point before the last commutes with relabelling the others. -/
theorem forget_relabel_apply (hR : RelabelFacts M) (hs : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n))
    (x : M.space g (n + 1)) :
    M.forget hs ((M.relabel (g := g) (extendPerm σ)).hom x) =
      (M.relabel (g := g) σ).hom (M.forget hs x) :=
  DFunLike.congr_fun (hR.forget_relabel g n hs σ) x

/-- **The new point and the forgotten one on the second curve.** -/
theorem forgetPenultimate_glueSepRight (hR : RelabelFacts M) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (h'' : n₁ + (n₂ + 1) = n + 1) (hs : 2 < 2 * g + (n + 1))
    (hs₂ : 2 < 2 * g₂ + (n₂ + 2)) :
    (forgetPenultimate M hs).comp (glueSepRight M h h'') =
      (glueSepRight M h h').comp ((ContinuousMap.id _).prodMap ((forgetPenultimate M hs₂).comp
        (M.relabel (g := g₂)
          (extendPerm (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1))))).hom)) := by
  refine ContinuousMap.ext fun ⟨x, y⟩ => ?_
  set a := Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1))
  set u := Equiv.swap (Fin.last (n₂ + 1)).castSucc (Fin.last (n₂ + 2))
  have h2 : n₁ + (n₂ + 2) = n + 2 := by omega
  have hblock : (finSumFinEquiv.trans (finCongr h2)).permCongr
      ((1 : Equiv.Perm (Fin n₁)).sumCongr a) =
        Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) := by
    rw [permCongr_sumCongr_swap]
    congr 1 <;> ext <;> simp <;> omega
  have key : u * extendPerm a * u = extendPerm a * u * extendPerm a := by
    rw [show extendPerm a = Equiv.swap (Fin.last n₂).castSucc.castSucc
      (Fin.last (n₂ + 1)).castSucc from extendPerm_swap _ _]
    rw [Equiv.swap_mul_swap_mul_swap (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
      Equiv.swap_comm (Fin.last n₂).castSucc.castSucc (Fin.last (n₂ + 1)).castSucc,
      show u = Equiv.swap (Fin.last (n₂ + 2)) (Fin.last (n₂ + 1)).castSucc from Equiv.swap_comm _ _,
      Equiv.swap_mul_swap_mul_swap (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    exact Equiv.swap_comm _ _
  show M.forget hs ((M.relabel (g := g) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom
      (M.glueSep (n₁ := n₁) (n₂ := n₂ + 2) h h2 (x, (M.relabel (g := g₂) u).hom y))) =
    M.glueSep h h'' (x, (M.relabel (g := g₂) a).hom (M.forget hs₂ ((M.relabel (g := g₂) u).hom
      ((M.relabel (g := g₂) (extendPerm a)).hom y))))
  rw [← hblock, ← glueSep_relabel_apply, extendPerm_one, relabel_one_apply,
    forget_glueSep_right M hM h h'' h2 hs hs₂, ← forget_relabel_apply M hR hs₂]
  simp only [relabel_relabel, ← mul_assoc]
  refine congrArg (fun z => M.glueSep h h'' (x, z)) ?_
  show M.forget hs₂ ((M.relabel (g := g₂) u).hom
      ((M.relabel (g := g₂) (extendPerm a * u)).hom y)) = _
  rw [relabel_relabel, ← mul_assoc, key]

/-- **The new point on the first curve, the forgotten one on the second.** -/
theorem forgetPenultimate_glueSepLeft (hR : RelabelFacts M) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (h'' : n₁ + (n₂ + 1) = n + 1) (hs : 2 < 2 * g + (n + 1))
    (hs₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    (forgetPenultimate M hs).comp (glueSepLeft M h h'') =
      (glueSepLeft M h h').comp
        ((ContinuousMap.id _).prodMap (forgetPenultimate M hs₂)) := by
  refine ContinuousMap.ext fun ⟨x, y⟩ => ?_
  set p : Fin (n + 1) := ⟨n₁, by omega⟩
  show M.forget hs ((M.relabel (g := g) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom
      ((M.relabel (g := g) (Fin.cycleIcc p.castSucc (Fin.last (n + 1)))⁻¹).hom
        (M.glueSep (n₁ := n₁ + 1) (n₂ := n₂ + 1) h (by omega : n₁ + 1 + (n₂ + 1) = n + 2)
          ((M.relabel (g := g₁) _).hom x, y)))) =
    (M.relabel (g := g) (Fin.cycleIcc p (Fin.last n))⁻¹).hom
      (M.glueSep h (by omega : n₁ + 1 + n₂ = n + 1)
        ((M.relabel (g := g₁) _).hom x, forgetPenultimate M hs₂ y))
  rw [← forget_glueSep_right M hM h (by omega : n₁ + 1 + n₂ = n + 1)
      (by omega : n₁ + 1 + (n₂ + 1) = n + 2) hs hs₂, ← forget_relabel_apply M hR hs,
    relabel_relabel,
    ← swap_mul_extendPerm_cycleIcc_inv, ← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- **The new point and the forgotten one on the first curve.** -/
theorem forgetPenultimate_relabel_glueSepLeft (hR : RelabelFacts M) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (h'' : n₁ + 1 + n₂ = n + 1) (hs : 2 < 2 * g + (n + 1))
    (hs₁ : 2 < 2 * g₁ + (n₁ + 2)) :
    ((forgetPenultimate M hs).comp (M.relabel (g := g)
        (extendPerm (Fin.cycleIcc (⟨n₁, by omega⟩ : Fin (n + 1)) (Fin.last n))⁻¹)).hom).comp
          (glueSepLeft M h h'') =
      (glueSepLeft M h h').comp (((forgetPenultimate M hs₁).comp
        (M.relabel (g := g₁)
          (extendPerm (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1))))).hom).prodMap
            (ContinuousMap.id _)) := by
  refine ContinuousMap.ext fun ⟨x, y⟩ => ?_
  set p : Fin (n + 1) := ⟨n₁, by omega⟩
  set q : Fin (n + 2) := ⟨n₁ + 1, by omega⟩
  set a := Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1))
  set u := Equiv.swap (Fin.last (n₁ + 1)).castSucc (Fin.last (n₁ + 2))
  set c := Fin.cycleIcc p (Fin.last n)
  set c' := Fin.cycleIcc q (Fin.last (n + 1))
  have h2 : n₁ + 2 + n₂ = n + 2 := by omega
  have hblock : (finSumFinEquiv.trans (finCongr h2)).permCongr
      (a.sumCongr (1 : Equiv.Perm (Fin n₂))) = Equiv.swap p.castSucc q := by
    rw [permCongr_swap_sumCongr]
    congr 1
  have key : u * extendPerm a * u = extendPerm a * u * extendPerm a := by
    rw [show extendPerm a = Equiv.swap (Fin.last n₁).castSucc.castSucc
      (Fin.last (n₁ + 1)).castSucc from extendPerm_swap _ _]
    rw [Equiv.swap_mul_swap_mul_swap (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
      Equiv.swap_comm (Fin.last n₁).castSucc.castSucc (Fin.last (n₁ + 1)).castSucc,
      show u = Equiv.swap (Fin.last (n₁ + 2)) (Fin.last (n₁ + 1)).castSucc from Equiv.swap_comm _ _,
      Equiv.swap_mul_swap_mul_swap (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    exact Equiv.swap_comm _ _
  have hc : (extendPerm c⁻¹ * c'⁻¹) * Equiv.swap p.castSucc q =
      Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) * (extendPerm c⁻¹ * c'⁻¹) := by
    rw [Equiv.mul_swap_eq_swap_mul]
    congr 2
    · rw [Equiv.Perm.mul_apply, show c'⁻¹ p.castSucc = p.castSucc from
        Equiv.Perm.inv_eq_iff_eq.2 (Fin.cycleIcc_of_lt (Nat.lt_succ_self n₁)).symm,
        extendPerm_castSucc, show c⁻¹ p = Fin.last n from
        Equiv.Perm.inv_eq_iff_eq.2 (Fin.cycleIcc_of_last (Fin.le_last _)).symm]
    · rw [Equiv.Perm.mul_apply, show c'⁻¹ q = Fin.last (n + 1) from
        Equiv.Perm.inv_eq_iff_eq.2 (Fin.cycleIcc_of_last (Fin.le_last _)).symm, extendPerm_last]
  show M.forget hs ((M.relabel (g := g) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom
      ((M.relabel (g := g) (extendPerm c⁻¹)).hom ((M.relabel (g := g) c'⁻¹).hom
        (M.glueSep (n₁ := n₁ + 2) (n₂ := n₂) h h2 ((M.relabel (g := g₁) u).hom x, y))))) =
    (M.relabel (g := g) c⁻¹).hom (M.glueSep h h''
      ((M.relabel (g := g₁) a).hom (M.forget hs₁ ((M.relabel (g := g₁) u).hom
        ((M.relabel (g := g₁) (extendPerm a)).hom x))), y))
  rw [← forget_relabel_apply M hR hs₁,
    show (M.relabel (g := g₁) (extendPerm a)).hom ((M.relabel (g := g₁) u).hom
        ((M.relabel (g := g₁) (extendPerm a)).hom x)) =
      (M.relabel (g := g₁) u).hom ((M.relabel (g := g₁) (extendPerm a)).hom
        ((M.relabel (g := g₁) u).hom x)) by simp only [relabel_relabel, ← mul_assoc, key]]
  show _ = (M.relabel (g := g) c⁻¹).hom (M.glueSep h h''
    (forgetPenultimate M hs₁ ((M.relabel (g := g₁) (extendPerm a)).hom
      ((M.relabel (g := g₁) u).hom x)), y))
  rw [← forget_glueSep_left M hM h h'' h2 hs hs₁, ← forget_relabel_apply M hR hs,
    ← relabel_one_apply (g := g₂) y, ← extendPerm_one, glueSep_relabel_apply, hblock,
    extendPerm_one, relabel_one_apply]
  simp only [relabel_relabel]
  rw [← mul_assoc (extendPerm c⁻¹), hc]

/-- **The new point on the second curve, the forgotten one on the first.** -/
theorem forgetPenultimate_relabel_glueSepRight (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (h'' : n₁ + 1 + n₂ = n + 1) (hs : 2 < 2 * g + (n + 1))
    (hs₁ : 2 < 2 * g₁ + (n₁ + 1)) :
    ((forgetPenultimate M hs).comp (M.relabel (g := g)
        (extendPerm (Fin.cycleIcc (⟨n₁, by omega⟩ : Fin (n + 1)) (Fin.last n))⁻¹)).hom).comp
          (glueSepRight M h h'') =
      (glueSepRight M h h').comp
        ((forgetPenultimate M hs₁).prodMap (ContinuousMap.id _)) := by
  refine ContinuousMap.ext fun ⟨x, y⟩ => ?_
  set p : Fin (n + 1) := ⟨n₁, by omega⟩
  show M.forget hs ((M.relabel (g := g) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom
      ((M.relabel (g := g) (extendPerm (Fin.cycleIcc p (Fin.last n))⁻¹)).hom
        (M.glueSep (n₁ := n₁ + 1) (n₂ := n₂ + 1) h (by omega : n₁ + 1 + (n₂ + 1) = n + 2)
          (x, (M.relabel (g := g₂) _).hom y)))) =
    M.glueSep h (by omega : n₁ + (n₂ + 1) = n + 1)
      (forgetPenultimate M hs₁ x, (M.relabel (g := g₂) _).hom y)
  rw [← forget_glueSep_left M hM h (by omega : n₁ + (n₂ + 1) = n + 1)
      (by omega : n₁ + 1 + (n₂ + 1) = n + 2) hs hs₁, relabel_relabel,
    swap_mul_extendPerm_cycleIcc_inv]
  rfl

/-- **The new point and the forgotten one beside a non-separating node.** -/
theorem forgetPenultimate_glueNonsepNew (hR : RelabelFacts M) (h : g' + 1 = g)
    (hs : 2 < 2 * g + (n + 1)) (hs' : 2 < 2 * g' + (n + 3)) :
    (forgetPenultimate M hs).comp (glueNonsepNew M (n := n + 1) h) =
      (glueNonsepNew M (n := n) h).comp ((forgetPenultimate M hs').comp
        (M.relabel (g := g') (extendPerm
          (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))⁻¹)).hom) := by
  refine ContinuousMap.ext fun x => ?_
  set cy := Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))
  set cy' := Fin.cycleIcc (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 3))
  set a := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  set v := Equiv.swap (Fin.last (n + 2)).castSucc (Fin.last (n + 3))
  have key : cy'⁻¹ * (finSumFinEquiv.permCongr (a.sumCongr (1 : Equiv.Perm (Fin 2)))) * cy' =
      extendPerm cy * v * extendPerm cy⁻¹ := by
    rw [permCongr_swap_node, mul_assoc, Equiv.swap_mul_eq_mul_swap, ← mul_assoc, inv_mul_cancel,
      one_mul, Equiv.mul_swap_eq_swap_mul, mul_assoc, show extendPerm cy⁻¹ = (extendPerm cy)⁻¹ from
      rfl, mul_inv_cancel, mul_one, extendPerm_castSucc, extendPerm_last,
      show cy (Fin.last (n + 2)) = (Fin.last n).castSucc.castSucc from
        Fin.cycleIcc_of_last (Fin.le_last _),
      show cy'⁻¹ (Fin.last (n + 1)).castSucc.castSucc = Fin.last (n + 3) from
        Equiv.Perm.inv_eq_iff_eq.2 (Fin.cycleIcc_of_last (Fin.le_last _)).symm,
      show cy'⁻¹ (Fin.last n).castSucc.castSucc.castSucc = (Fin.last n).castSucc.castSucc.castSucc
        from Equiv.Perm.inv_eq_iff_eq.2
          (Fin.cycleIcc_of_lt (show n < n + 1 from Nat.lt_succ_self n)).symm]
  show M.forget hs ((M.relabel (g := g) a).hom
      (M.glueNonsep (g' := g') (n := n + 2) h ((M.relabel (g := g') cy').hom x))) =
    M.glueNonsep (g' := g') (n := n + 1) h ((M.relabel (g := g') cy).hom (M.forget hs'
      ((M.relabel (g := g') v).hom ((M.relabel (g := g') (extendPerm cy⁻¹)).hom x))))
  rw [← glueNonsep_relabel_apply, forget_glueNonsep M hM h hs hs', ← forget_relabel_apply M hR hs']
  simp only [relabel_relabel, ← mul_assoc]
  rw [key]

omit hM in
/-- **Push-forward by forgetting commutes with relabelling.** -/
theorem isPushforward_forget_relabel (hR : RelabelFacts M) (hs : 2 < 2 * g + n)
    (σ : Equiv.Perm (Fin n)) {a : ComplexCohomology (M.space g (n + 1))}
    {b : ComplexCohomology (M.space g n)}
    (hab : IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n) a b) :
    IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n)
      (ComplexCohomology.pullback (M.relabel (g := g) (extendPerm σ)).hom a)
      (ComplexCohomology.pullback (M.relabel (g := g) σ).hom b) := fun c => by
  have e : ∀ z, ComplexCohomology.pullback (M.forget hs)
      (ComplexCohomology.pullback (M.relabel (g := g) σ).hom z) =
        ComplexCohomology.pullback (M.relabel (g := g) (extendPerm σ)).hom
          (ComplexCohomology.pullback (M.forget hs) z) := fun z => by
    rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map, hR.forget_relabel g n hs σ]
  rw [← pullback_relabel_inv σ c, e, ← map_mul, ← map_mul,
    hR.integral_relabel g (n + 1) (by omega), hR.integral_relabel g n hs, hab]

omit hM in
/-- A map with a right inverse has injective pullback. -/
theorem pullback_injective_of_rightInverse {X Y : Type 1} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {s : C(Y, X)} (hfs : f.comp s = ContinuousMap.id Y) :
    Injective (ComplexCohomology.pullback f) := fun a b hab => by
  have := congrArg (ComplexCohomology.pullback s) hab
  rwa [singularCohomologyRingMap_map, singularCohomologyRingMap_map, hfs,
    singularCohomologyRingMap_id] at this

/-- Forgetting the point before the last has a right inverse. -/
theorem exists_forgetPenultimate_rightInverse (hs : 2 < 2 * g + (n + 1)) (pt : M.space 0 3) :
    ∃ s : C(M.space g (n + 1), M.space g (n + 2)),
      (forgetPenultimate M hs).comp s = ContinuousMap.id _ :=
  have := subsingleton_space_zero_three hM
  ⟨(M.relabel (g := g) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom.comp
      (sectionMap M (Fin.last n) pt), ContinuousMap.ext fun x => by
    show M.forget hs ((M.relabel (g := g) _).hom ((M.relabel (g := g) _).hom
      (sectionMap M (Fin.last n) pt x))) = x
    rw [relabel_relabel, Equiv.swap_mul_self, relabel_one_apply]
    exact DFunLike.congr_fun (forget_comp_sectionMap hM hs (Fin.last n) pt) x⟩

end StableMappingClass.Recon
