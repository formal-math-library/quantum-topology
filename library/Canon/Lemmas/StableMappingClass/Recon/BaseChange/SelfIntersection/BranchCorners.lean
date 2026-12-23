/-
The curves with two nodes through two marked points.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Labels
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.SectionLaws

/-!
# The corners at two branches

Where a curve with two marked points `u`, `v` has a node whose branches take their places, the
class pushed forward from that node is a corner at `u`, `v`: a loop, or a node separating the two
points.  The sum of the corners is symmetric in the two points, natural in the labels, and for the
last two points it is the sum over the curves with two non-separating nodes and twice those with
two nodes which disconnect together.

## Main definitions

* `StableMappingClass.Recon.cornerExchange`, `cornerLoop`, `cornerSplit`: the points and the
  branches exchanged.
* `StableMappingClass.Recon.branchFamily`, `branchCorners`: the classes at separating nodes and
  the sum of all corners.

## Main results

* `GluingPushFacts.branchCorners_comm`, `GluingPushFacts.pullback_relabel_branchCorners`.
* `GluingPushFacts.branchCorners_eq_pieces`: the corners at the last two points.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1}) {g g' g₁ g₂ n n₁ n₂ : ℕ}

/-- Two points change places with two further ones. -/
def cornerExchange (u v : Fin n) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap u.castSucc.castSucc (Fin.last n).castSucc *
    Equiv.swap v.castSucc.castSucc (Fin.last (n + 1))

/-- A loop glued at two points, its branches in their places. -/
def cornerLoop (u v : Fin n) (h : g' + 1 = g) : C(M.space g' (n + 2), M.space g n) :=
  (M.glueNonsep (n := n) h).hom.comp (M.relabel (g := g') (cornerExchange u v)).hom

/-- A separating node glued at a point of either side, its branches in their places. -/
def cornerSplit (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (a : Fin n₁) (b : Fin n₂) :
    C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g n) :=
  (labelGlue M hg e).comp
    ((M.relabel (g := g₁) (Equiv.swap a.castSucc (Fin.last n₁))).hom.prodMap
      (M.relabel (g := g₂) (Equiv.swap b.castSucc (Fin.last n₂))).hom)

/-- The class of a corner at a separating node, where it separates the two points. -/
def branchFamily (u v : Fin n) (w : ComplexCohomology (M.space g n)) (g₁ n₁ g₂ n₂ : ℕ)
    (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :=
  match e.symm u, e.symm v with
  | .inl a, .inr b => ComplexCohomology.pullback (cornerSplit M hg e a b) w
  | .inr b, .inl a => ComplexCohomology.pullback (cornerSplit M hg e a b) w
  | _, _ => 0

/-- **The corners at two points.** -/
def branchCorners (u v : Fin n) (w : ComplexCohomology (M.space g n)) :
    ComplexCohomology (M.space g n) :=
  ∑ z : {z : Fin g // (z : ℕ) + 1 = g},
      loopPush M (n := n) z.2 (ComplexCohomology.pullback (cornerLoop M u v z.2) w) +
    ∑ s : Split g n, splitPush M s (branchFamily M u v w s.genusFst s.legs.card s.genusSnd
      s.legsᶜ.card s.genus_eq (splitLabel s))

variable {M}

/-- The class at a node does not know the order of the points. -/
theorem branchFamily_comm (u v : Fin n) (w : ComplexCohomology (M.space g n)) :
    branchFamily M u v w g₁ n₁ g₂ n₂ = branchFamily M v u w g₁ n₁ g₂ n₂ := by
  funext hg e
  simp only [branchFamily]
  rcases e.symm u with a | a <;> rcases e.symm v with b | b <;> rfl

/-- **The classes at separating nodes are natural in the labels.** -/
theorem isPairFamily_branchFamily (u v : Fin n) (w : ComplexCohomology (M.space g n)) :
    IsPairFamily M (branchFamily M u v w) where
  sumCongr g₁ n₁ g₂ n₂ hg e h₁ h₂ σ₁ σ₂ := by
    have hswap : ∀ {k : ℕ} (σ : Equiv.Perm (Fin k)) (a : Fin k),
        extendPerm σ * Equiv.swap (σ.symm a).castSucc (Fin.last k) =
          Equiv.swap a.castSucc (Fin.last k) * extendPerm σ := fun {k} σ a => by
      rw [Equiv.mul_swap_eq_swap_mul, extendPerm_last, extendPerm_castSucc,
        Equiv.apply_symm_apply]
    have key : ∀ (a : Fin n₁) (b : Fin n₂),
        cornerSplit M hg ((σ₁.sumCongr σ₂).trans e) (σ₁.symm a) (σ₂.symm b) =
          (cornerSplit M hg e a b).comp ((M.relabel (g := g₁) (extendPerm σ₁)).hom.prodMap
            (M.relabel (g := g₂) (extendPerm σ₂)).hom) := fun a b => by
      rw [cornerSplit, cornerSplit, labelGlue_sumCongr, ContinuousMap.comp_assoc,
        ContinuousMap.comp_assoc]
      refine congrArg (labelGlue M hg e).comp (ContinuousMap.ext fun x => Prod.ext ?_ ?_)
      · exact DFunLike.congr_fun (((relabel_hom_comp _ _).trans
          (congrArg (fun τ => (M.relabel (g := g₁) τ).hom) (hswap σ₁ a))).trans
            (relabel_hom_comp _ _).symm) x.1
      · exact DFunLike.congr_fun (((relabel_hom_comp _ _).trans
          (congrArg (fun τ => (M.relabel (g := g₂) τ).hom) (hswap σ₂ b))).trans
            (relabel_hom_comp _ _).symm) x.2
    simp only [branchFamily, Equiv.symm_trans_apply]
    rcases e.symm u with a | a <;> rcases e.symm v with b | b <;>
      simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, map_zero,
        key, singularCohomologyRingMap_map]
  swap g₁ n₁ g₂ n₂ hg hg' e h₁ h₂ := by
    have key : ∀ (a : Fin n₁) (b : Fin n₂), cornerSplit M hg' ((Equiv.sumComm _ _).trans e) b a =
        (cornerSplit M hg e a b).comp ContinuousMap.prodSwap := fun a b => by
      rw [cornerSplit, cornerSplit, labelGlue_swap M hg hg', ContinuousMap.comp_assoc,
        ContinuousMap.comp_assoc]
      rfl
    simp only [branchFamily, Equiv.symm_trans_apply]
    rcases e.symm u with a | a <;> rcases e.symm v with b | b <;>
      simp only [Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, map_zero,
        key, singularCohomologyRingMap_map]

/-- The class at a node under a relabelling of the curve. -/
theorem branchFamily_relabel (u v : Fin n) (w : ComplexCohomology (M.space g n))
    (σ : Equiv.Perm (Fin n)) (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    branchFamily M (σ.symm u) (σ.symm v)
        (ComplexCohomology.pullback (M.relabel (g := g) σ).hom w) g₁ n₁ g₂ n₂ hg
        (e.trans σ.symm) =
      branchFamily M u v w g₁ n₁ g₂ n₂ hg e := by
  have key : ∀ (a : Fin n₁) (b : Fin n₂), (M.relabel (g := g) σ).hom.comp
      (cornerSplit M hg (e.trans σ.symm) a b) = cornerSplit M hg e a b := fun a b => by
    rw [cornerSplit, cornerSplit, ← ContinuousMap.comp_assoc, relabel_comp_labelGlue]
    congr 3
    exact Equiv.ext fun x => σ.apply_symm_apply (e x)
  simp only [branchFamily, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rcases e.symm u with a | a <;> rcases e.symm v with b | b <;>
    simp only [singularCohomologyRingMap_map, key]

/-- The exchange under a relabelling of the curve. -/
theorem cornerExchange_relabel {u v : Fin n} (σ : Equiv.Perm (Fin n)) :
    finSumFinEquiv.permCongr (σ.sumCongr (1 : Equiv.Perm (Fin 2))) *
        cornerExchange (σ.symm u) (σ.symm v) =
      cornerExchange u v * finSumFinEquiv.permCongr (σ.sumCongr (1 : Equiv.Perm (Fin 2))) := by
  set τ := finSumFinEquiv.permCongr (σ.sumCongr (1 : Equiv.Perm (Fin 2))) with hτ
  have h : ∀ i : Fin n, τ i.castSucc.castSucc = (σ i).castSucc.castSucc := fun i => by
    rw [hτ, show i.castSucc.castSucc = Fin.castAdd 2 i from Fin.ext rfl,
      show (σ i).castSucc.castSucc = Fin.castAdd 2 (σ i) from Fin.ext rfl]
    simp [Equiv.permCongr_apply]
  have h' : ∀ j : Fin 2, τ (Fin.natAdd n j) = Fin.natAdd n j := fun j => by
    simp [hτ, Equiv.permCongr_apply]
  have h₀ : τ (Fin.last n).castSucc = (Fin.last n).castSucc := by
    rw [show (Fin.last n).castSucc = Fin.natAdd n (0 : Fin 2) from Fin.ext rfl, h']
  have h₁ : τ (Fin.last (n + 1)) = Fin.last (n + 1) := by
    rw [show Fin.last (n + 1) = Fin.natAdd n (1 : Fin 2) from Fin.ext rfl, h']
  rw [cornerExchange, cornerExchange, ← mul_assoc, Equiv.mul_swap_eq_swap_mul τ, mul_assoc,
    Equiv.mul_swap_eq_swap_mul τ, h, h, h₀, h₁, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    mul_assoc]

/-- The exchange with the points in the other order. -/
theorem cornerExchange_comm {u v : Fin n} (huv : u ≠ v) :
    cornerExchange v u = Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) *
      cornerExchange u v * Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) := by
  set τ := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  rw [cornerExchange, cornerExchange, ← mul_assoc, Equiv.mul_swap_eq_swap_mul τ, mul_assoc _ τ,
    Equiv.mul_swap_eq_swap_mul τ, mul_assoc, mul_assoc, Equiv.swap_mul_self, mul_one,
    swap_last_castSucc, swap_last_castSucc, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have := u.isLt
  rw [Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne] <;>
    simp [Fin.ext_iff, Fin.val_ne_of_ne huv] <;> omega

/-- The exchange at the last two points is the exchange of the pairs. -/
theorem cornerExchange_last :
    cornerExchange (Fin.last n).castSucc (Fin.last (n + 1)) = pairExchange n := by
  simp only [cornerExchange, pairExchange]
  congr 2

namespace GluingPushFacts

variable (C : GluingPushFacts M) (H : IntersectionFacts M)
include C H

/-- **The corners do not know the order of the points.** -/
theorem branchCorners_comm (hs : 2 < 2 * g + n) {u v : Fin n} (huv : u ≠ v)
    (w : ComplexCohomology (M.space g n)) :
    branchCorners M v u w = branchCorners M u v w := by
  rw [branchCorners, branchCorners]
  refine congrArg₂ (· + ·) (sum_congr rfl fun z _ => ?_)
    (sum_congr rfl fun s _ => by rw [branchFamily_comm])
  set τ := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  have hz : 2 < 2 * (z.1 : ℕ) + (n + 2) := by have := z.2; omega
  have hτ : (M.glueNonsep (n := n) z.2).hom.comp (M.relabel (g := (z.1 : ℕ)) τ).hom =
      (M.glueNonsep (n := n) z.2).hom :=
    congrArg (fun f => TopCat.Hom.hom f) (M.glueNonsep_swap (n := n) z.2)
  have hcl : cornerLoop M v u z.2 = (cornerLoop M u v z.2).comp
      (M.relabel (g := (z.1 : ℕ)) τ).hom := by
    rw [cornerLoop, cornerLoop, ContinuousMap.comp_assoc, relabel_hom_comp,
      cornerExchange_comm huv, mul_assoc τ, ← relabel_hom_comp τ, ← ContinuousMap.comp_assoc, hτ]
  rw [hcl, ← singularCohomologyRingMap_map]
  refine IsPushforward.unique (H.eq_zero_of_integral_mul g n hs)
    (C.isPushforward_loopPush z.2 hz _) ?_
  rw [← hτ]
  exact IsPushforward.comp_of_integral_eq (C.integral_relabel _ _ hz τ)
    (C.isPushforward_loopPush z.2 hz _)

/-- **The corners are natural in the labels.** -/
theorem pullback_relabel_branchCorners (hs : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)) (u v : Fin n)
    (w : ComplexCohomology (M.space g n)) :
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (branchCorners M u v w) =
      branchCorners M (σ.symm u) (σ.symm v)
        (ComplexCohomology.pullback (M.relabel (g := g) σ).hom w) := by
  rw [branchCorners, branchCorners, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun z _ => ?_) ?_
  · rw [C.pullback_relabel_loopPush H z.2 (by have := z.2; omega) σ]
    refine congrArg (loopPush M z.2) ?_
    simp only [singularCohomologyRingMap_map]
    refine congrArg (fun f => ComplexCohomology.pullback f w) ?_
    have hnat := congrArg (fun f => TopCat.Hom.hom f) (M.relabel_glueNonsep (n := n) z.2 σ)
    rw [cornerLoop, cornerLoop, ContinuousMap.comp_assoc, relabel_hom_comp,
      ← cornerExchange_relabel, ← relabel_hom_comp, ← ContinuousMap.comp_assoc,
      ← ContinuousMap.comp_assoc]
    exact congrArg (fun f : C(_, _) => f.comp _) hnat
  · let T : Split g n → Split g n := fun s =>
      Split.ofLabel s.genus_eq ((splitLabel s).trans σ.symm) s.stable_fst s.stable_snd
    have hT : Function.Bijective T := by
      refine Finite.injective_iff_bijective.1 fun s t hst => Split.ext' ?_ fun i => ?_
      · exact (congrArg Split.genusFst hst :)
      · have hl := Finset.ext_iff.1 (congrArg Split.legs hst) (σ.symm i)
        simp only [T, Split.mem_legs_ofLabel, Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.apply_symm_apply, isLeft_splitLabel_symm] at hl
        exact hl
    refine Fintype.sum_bijective T hT _ _ fun s => ?_
    rw [splitPush_eq_labelPush,
      C.pullback_relabel_labelPush H s.genus_eq (splitLabel s) s.stable_fst s.stable_snd σ,
      ← branchFamily_relabel u v w σ s.genus_eq (splitLabel s)]
    exact C.labelPush_eq_splitPush H (isPairFamily_branchFamily _ _ _) _ _ s.stable_fst
      s.stable_snd

/-- **The corners at the last two points**: the curves with two non-separating nodes and twice
those with two nodes which disconnect together. -/
theorem branchCorners_eq_pieces (h : g' + 1 = g) (hs : 2 < 2 * g' + (n + 2))
    (y : ComplexCohomology (M.space g' (n + 2)))
    (γ₁ : {z : Fin g' // (z : ℕ) + 1 = g'} → ComplexCohomology (M.space g' (n + 2)))
    (γ₂ : LegSplit g' n 1 1 → ComplexCohomology (M.space g' (n + 2)))
    (hγ₁ : ∀ z : {z : Fin g' // (z : ℕ) + 1 = g'}, IsPushforward (M.glueNonsep (n := n + 2) z.2).hom
      (M.integral (z.1 : ℕ) (n + 2 + 2)) (M.integral g' (n + 2))
      (ComplexCohomology.pullback ((M.glueNonsep (n := n + 2) z.2).hom.comp
        (M.relabel (g := (z.1 : ℕ)) (pairExchange n)).hom) y) (γ₁ z))
    (hγ₂ : ∀ t : LegSplit g' n 1 1, IsPushforward (labelGlue M t.genus_eq (splitPair t.label))
      (pairIntegral M t.genusFst (t.legs.card + 1 + 1) t.genusSnd (t.legsᶜ.card + 1 + 1))
      (M.integral g' (n + 2))
      (ComplexCohomology.pullback ((labelGlue M t.genus_eq (splitPair t.label)).comp
        ((M.relabel (g := t.genusFst)
            (Equiv.swap (Fin.last t.legs.card).castSucc (Fin.last (t.legs.card + 1)))).hom.prodMap
          (M.relabel (g := t.genusSnd)
            (Equiv.swap (Fin.last t.legsᶜ.card).castSucc
              (Fin.last (t.legsᶜ.card + 1)))).hom)) y) (γ₂ t)) :
    branchCorners M (Fin.last n).castSucc (Fin.last (n + 1)) y =
      ∑ z, γ₁ z + (2 : ℂ) • ∑ t, γ₂ t := by
  rw [branchCorners, C.sum_splitPush_addTwo H (isPairFamily_branchFamily _ _ _) h]
  have huniq := H.eq_zero_of_integral_mul g' (n + 2) hs
  refine congrArg₂ (· + ·) (sum_congr rfl fun z _ => ?_) ?_
  · refine IsPushforward.unique huniq (C.isPushforward_loopPush z.2 (by have := z.2; omega) _) ?_
    rw [cornerLoop, cornerExchange_last]
    exact hγ₁ z
  · rw [sum_eq_zero fun s _ => ?_, zero_add]
    · refine congrArg _ (sum_congr rfl fun t _ => ?_)
      refine IsPushforward.unique huniq
        (C.isPushforward_labelPush t.genus_eq (splitPair t.label) t.stable_fst t.stable_snd _) ?_
      simp only [branchFamily, (Equiv.symm_apply_eq _).2 (splitPair_inl_last t.label).symm,
        (Equiv.symm_apply_eq _).2 (splitPair_inr_last t.label).symm]
      exact hγ₂ t
    · have hl : ∀ {a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n),
          (∃ i j, (addPairLeft e).symm (Fin.last n).castSucc = .inl i ∧
            (addPairLeft e).symm (Fin.last (n + 1)) = .inl j) ∧
          ∃ i j, (addPairRight e).symm (Fin.last n).castSucc = .inr i ∧
            (addPairRight e).symm (Fin.last (n + 1)) = .inr j := fun e =>
        ⟨⟨_, _, (Equiv.symm_apply_eq _).2 (addPairLeft_inl_castSucc_last e).symm,
          (Equiv.symm_apply_eq _).2 (addPairLeft_inl_last e).symm⟩,
        _, _, (Equiv.symm_apply_eq _).2 (addPairRight_inr_castSucc_last e).symm,
          (Equiv.symm_apply_eq _).2 (addPairRight_inr_last e).symm⟩
      obtain ⟨⟨i, j, hi, hj⟩, k, l, hk, hl⟩ := hl (splitLabel s)
      simp only [branchFamily, hi, hj, hk, hl, map_zero, sum_const_zero, add_zero]

end GluingPushFacts

end StableMappingClass.Recon
