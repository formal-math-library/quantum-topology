/-
Separating against separating for the splits of the type of the blocks.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.ForgetPush
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.SphereStep
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ForgetData
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.GluingBaseChange

/-!
# Separating against separating for the split of the blocks

A separating gluing is forgetting a point after inserting a sphere in the node.  So the pull-back
along it of its own push-forward is the restriction to that sphere of the push-forwards with the
new point on either side, and these are base changes for splits of another type with one point
more.  So base change for the splits of other types gives it for every split.

Route: the self-intersection formula for a gluing is derived from that for sections and base
change with a further point, in place of the normal bundle of a boundary stratum.

## Main results

* `hasSepSepPieces_swap`: a split and its exchange have the same pieces.
* `hasSepSepPieces_self`: the split of the blocks, from those with one point more.
* `sepSepPieces_of_other`: every split, from the splits of another type.
* `forgetSepBaseChange_of_sectionBaseChange`: its input on forgetting, from that of sections.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n g₁ n₁ g₂ n₂ : ℕ}

/-- The exchange of two blocks of labels. -/
def blockExchange {a b N : ℕ} (h : a + b = N) (h' : b + a = N) : Equiv.Perm (Fin N) :=
  (blockLabel h).symm.trans ((Equiv.sumComm _ _).trans (blockLabel h'))

/-- The gluing with the new point on the first side, with the blocks exchanged. -/
theorem relabel_comp_glueSepLeft {G N k l : ℕ} (hG : g₁ + k = G) (hG' : k + g₁ = G)
    (hN : n₁ + l = N) (hN' : l + n₁ = N) :
    (M.relabel (g := G) (extendPerm (blockExchange hN' hN))).hom.comp (glueSepLeft M hG' hN') =
      (glueSepRight M hG hN).comp ContinuousMap.prodSwap := by
  have hL := labelGlue_newPointLabel (M := M) hG' hG hN'
  have hR : (M.relabel (g := G) (extendPerm (blockExchange hN' hN))).hom.comp
      (labelGlue M hG (newPointLabel hN')) =
      (M.glueSep (n₁ := n₁) (n₂ := l + 1) hG (by omega)).hom := by
    rw [relabel_comp_labelGlue, ← labelGlue_blockLabel]
    refine congrArg _ (Equiv.ext fun x => ?_)
    rcases x with i | i
    · rw [Equiv.trans_apply, newPointLabel, addPoint_inl_apply]
      exact (extendPerm_castSucc _ _).trans (Fin.ext (by simp [blockExchange, blockLabel]))
    · induction i using Fin.lastCases with
      | last =>
        rw [Equiv.trans_apply, newPointLabel, addPoint_inr_last]
        exact (extendPerm_last _).trans (Fin.ext (by simp [blockLabel]; omega))
      | cast j =>
        rw [Equiv.trans_apply, newPointLabel, addPoint_inr_castSucc]
        exact (extendPerm_castSucc _ _).trans (Fin.ext (by simp [blockExchange, blockLabel]))
  refine ContinuousMap.ext fun ⟨z, x⟩ => ?_
  refine Eq.trans (congrArg (M.relabel (g := G) _).hom ?_) (DFunLike.congr_fun hR
    (x, (M.relabel (g := k) (Equiv.swap (Fin.last l).castSucc (Fin.last (l + 1)))).hom z))
  rw [DFunLike.congr_fun hL _]
  refine congrArg (glueSepLeft M hG' hN') (Prod.ext ?_ rfl)
  show z = (M.relabel (g := k) _).hom ((M.relabel (g := k) _).hom z)
  rw [relabel_relabel, Equiv.swap_mul_self, relabel_one_apply]

variable {Y : ∀ k₁ m₁ k₂ m₂, k₁ + k₂ = g → (Fin m₁ ⊕ Fin m₂ ≃ Fin n) →
    ComplexCohomology (M.space k₁ (m₁ + 1) × M.space k₂ (m₂ + 1))}

/-- A class at a node beside a block, read with the block on the other side. -/
theorem IsPairFamily.pullback_glueSepLeft_eq (hY : IsPairFamily M Y) {a m k l G N G' N' : ℕ}
    (hG : g₁ + k = G) (hN : n₁ + l = N) (hG' : k + g₁ = G') (hN' : l + n₁ = N')
    (hs : 2 < 2 * a + (m + 1)) (hs' : 2 < 2 * G + (N + 1)) (ha : a + G = g) (ha' : a + G' = g)
    (e : Fin m ⊕ Fin N ≃ Fin n) (e' : Fin m ⊕ Fin N' ≃ Fin n)
    (he₁ : ∀ i, e' (.inl i) = e (.inl i))
    (he₂ : ∀ x, e' (.inr (blockLabel hN' x)) = e (.inr (blockLabel hN x.swap))) :
    ComplexCohomology.pullback
        (((ContinuousMap.id _).prodMap (glueSepLeft M hG' hN')).comp
          ⟨Homeomorph.prodAssoc _ _ _, (Homeomorph.prodAssoc _ _ _).continuous⟩)
        (Y a m G' N' ha' e') =
      ComplexCohomology.pullback ContinuousMap.prodSwap (ComplexCohomology.pullback
        (((ContinuousMap.id _).prodMap (glueSepRight M hG hN)).comp
          ⟨fun x : M.space g₁ (n₁ + 1) × (M.space a (m + 1) × M.space k (l + 2)) =>
              (x.2.1, x.1, x.2.2),
            (continuous_fst.comp continuous_snd).prodMk
              (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩)
        (Y a m G N ha e)) := by
  obtain rfl : G' = G := by omega
  obtain rfl : N' = N := by omega
  obtain rfl : e' = ((1 : Equiv.Perm (Fin m)).sumCongr (blockExchange hN' hN)).trans e := by
    refine Equiv.ext fun x => ?_
    rcases x with i | i
    · exact he₁ i
    · obtain ⟨x, rfl⟩ := (blockLabel hN').surjective i
      rw [he₂]
      simp [blockExchange]
  rw [hY.sumCongr a m G' N' ha e hs hs', show extendPerm (1 : Equiv.Perm (Fin m)) = 1 from
    Equiv.ext fun i => by simp [extendPerm, Equiv.Perm.one_def], M.relabel_one,
    ComplexCohomology.pullback, ComplexCohomology.pullback, ComplexCohomology.pullback,
    ComplexCohomology.pullback, singularCohomologyRingMap_map, singularCohomologyRingMap_map]
  refine congrArg (fun f : C(_, _) => singularCohomologyRingMap ℂ f _)
    (ContinuousMap.ext fun ⟨⟨x, z⟩, w⟩ => Prod.ext rfl ?_)
  exact DFunLike.congr_fun (relabel_comp_glueSepLeft (M := M) hG hG' hN hN') (z, w)

/-- The push-forward of a split and that of its exchange agree on a family. -/
theorem IsPairFamily.splitPush_swap (hM : M.IsDeligneMumford) (hY : IsPairFamily M Y)
    (s : Split g n) :
    splitPush M s.swap (Y s.genusSnd s.swap.legs.card s.genusFst s.swap.legsᶜ.card
      s.swap.genus_eq (splitLabel s.swap)) =
      splitPush M s (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq
        (splitLabel s)) := by
  have h₁ := s.stable_fst
  have h₂ := s.stable_snd
  have hg' : s.genusSnd + s.genusFst = g := s.swap.genus_eq
  have hs : Split.ofLabel hg' ((Equiv.sumComm _ _).trans (splitLabel s)) h₂ h₁ =
      s.swap := Split.ext' rfl fun i => by
    rw [Split.mem_legs_ofLabel, isLeft_sumComm_trans_symm, Bool.not_eq_true',
      ← Bool.not_eq_true, isLeft_splitLabel_symm]
    exact Finset.mem_compl.symm
  have hβ := isPushforward_pushMap
    (exists_labelPush_space hM g n _ _ _ _ s.genus_eq (splitLabel s) h₁ h₂)
    (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s))
  have key : IsPushforward (labelGlue M hg' ((Equiv.sumComm _ _).trans (splitLabel s)))
      (pairIntegral M s.genusSnd (s.legsᶜ.card + 1) s.genusFst (s.legs.card + 1)) (M.integral g n)
      (Y s.genusSnd s.legsᶜ.card s.genusFst s.legs.card hg'
        ((Equiv.sumComm _ _).trans (splitLabel s)))
      (splitPush M s (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq
        (splitLabel s))) := by
    rw [hY.swap _ _ _ _ s.genus_eq hg' (splitLabel s) h₁ h₂,
      labelGlue_swap M s.genus_eq hg', splitPush_eq_labelPush]
    exact IsPushforward.comp_of_integral_eq
      (pairIntegral_swap_space hM _ _ _ _ h₂ h₁) hβ
  refine Eq.trans ?_ (hY.splitPush_eq hM hg' _ h₂ h₁ key)
  exact (congrArg (fun x : Split g n => splitPush M x (Y x.genusFst x.legs.card x.genusSnd
    x.legsᶜ.card x.genus_eq (splitLabel x))) hs).symm

open scoped Classical in
/-- **A split and its exchange have the same pieces.** -/
theorem hasSepSepPieces_swap (hM : M.IsDeligneMumford) {h₁ : 2 < 2 * g₁ + (n₁ + 1)}
    {h₂ : 2 < 2 * g₂ + (n₂ + 1)} {s : Split (g₁ + g₂) (n₁ + n₂)}
    (h : HasSepSepPieces M h₁ h₂ s) : HasSepSepPieces M h₁ h₂ s.swap :=
  fun Y hY γ₁ γ₂ hγ₁ hγ₂ => by
  refine (congrArg _ (hY.splitPush_swap hM s)).trans ((h Y hY γ₁ γ₂ hγ₁ hγ₂).trans ?_)
  simp only [Split.swap_swap]
  congr 1
  · congr 1
    · rw [add_comm (ite (s = _) _ _ : ℂ)]
    · exact Finset.sum_congr rfl fun t _ => by rw [add_comm (ite (_ = s) _ _ : ℂ)]
  · exact Finset.sum_congr rfl fun t _ => by rw [add_comm (ite (_ = s) _ _ : ℂ)]

open scoped Classical in
/-- **The push-forward with the new point on the second side, at the sphere.** -/
theorem pullback_middleSphere_glueSepRight (hM : M.IsDeligneMumford) (hψ : PsiGluingFacts M)
    (hF : ForgetFacts M) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (pt : M.space 0 3)
    {Y : ∀ k₁ m₁ k₂ m₂, k₁ + k₂ = g₁ + g₂ → (Fin m₁ ⊕ Fin m₂ ≃ Fin (n₁ + n₂)) →
      ComplexCohomology (M.space k₁ (m₁ + 1) × M.space k₂ (m₂ + 1))}
    (hY : IsPairFamily M Y)
    (hpieces : HasSepSepPieces M h₂ (by omega) (sphereSplit h₂ h₁))
    {βr : ComplexCohomology (M.space (g₁ + g₂) (n₁ + n₂ + 1))}
    (hr : IsPushforward (glueSepRight M rfl rfl) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 2))
      (M.integral (g₁ + g₂) (n₁ + n₂ + 1))
      (ComplexCohomology.pullback ((ContinuousMap.id _).prodMap (M.forget h₂))
        (Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl))) βr)
    {γ : LegSplit g₂ n₂ 0 1 → ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}
    (hγ : ∀ t : LegSplit g₂ n₂ 0 1, IsPushforward
      ((ContinuousMap.id _).prodMap (labelGlue M t.genus_eq (addPoint t.label)))
      (rightTripleIntegral M g₁ (n₁ + 1) t.genusFst (t.legs.card + 1) t.genusSnd
        (t.legsᶜ.card + 1 + 1))
      (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (ComplexCohomology.pullback
        ((((ContinuousMap.id _).prodMap
            (glueSepRight M (n₁ := n₁) (n₂ := t.legsᶜ.card)
              (rfl : g₁ + t.genusSnd = g₁ + t.genusSnd) rfl))).comp
          ⟨fun x : M.space g₁ (n₁ + 1) ×
              (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 2)) =>
              (x.2.1, x.1, x.2.2),
            (continuous_fst.comp continuous_snd).prodMk
              (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩)
        (Y t.genusFst t.legs.card (g₁ + t.genusSnd) (n₁ + t.legsᶜ.card)
          (by rw [Nat.add_left_comm, t.genus_eq]) (blockRight n₁ t.label))) (γ t)) :
    ComplexCohomology.pullback (middleSphere M rfl rfl pt) βr =
      -((if g₂ = g₁ ∧ n₂ = 0 ∧ n₁ = 0 then 1 else 0 : ℂ) •
          (pullSnd (M.psiClass (Fin.last n₂)) * Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)) +
        pullFst (M.psiClass (Fin.last n₁)) * Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)) +
      ∑ t : LegSplit g₂ n₂ 0 1,
        (if t.genusFst = g₁ ∧ t.legs = ∅ ∧ n₁ = 0 then 1 else 0 : ℂ) • γ t := by
  set π := (blockLabel (rfl : n₂ + n₁ = n₂ + n₁)).symm.trans
    ((Equiv.sumComm _ _).trans (blockLabel (rfl : n₁ + n₂ = n₁ + n₂))) with hπ
  let Y' := relabelFamily (Nat.add_comm g₂ g₁) π Y
  have hY' : IsPairFamily M Y' := hY.relabelFamily (Nat.add_comm g₂ g₁) π
  set y := Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)
  have ey : Y' g₂ n₂ g₁ n₁ rfl (blockLabel rfl) =
      ComplexCohomology.pullback ContinuousMap.prodSwap y := by
    refine Eq.trans ?_ (hY.swap g₁ n₁ g₂ n₂ rfl (Nat.add_comm g₂ g₁) (blockLabel rfl) h₁ h₂)
    exact congrArg (Y g₂ n₂ g₁ n₁ _) (Equiv.ext fun x => by simp [hπ])
  -- the pieces of the mirrored family
  let δ := fun t : LegSplit g₂ n₂ 0 1 => ComplexCohomology.pullback
    (ContinuousMap.prodSwap : C(M.space g₂ (n₂ + 1) × M.space g₁ (n₁ + 1), _)) (γ t)
  have hδ : ∀ t : LegSplit g₂ n₂ 0 1, IsPushforward
      ((labelGlue M t.genus_eq (addPoint t.label)).prodMap (ContinuousMap.id _))
      (leftTripleIntegral M t.genusFst (t.legs.card + 1) t.genusSnd (t.legsᶜ.card + 1 + 1)
        g₁ (n₁ + 1))
      (pairIntegral M g₂ (n₂ + 1) g₁ (n₁ + 1))
      (ComplexCohomology.pullback
        (((ContinuousMap.id _).prodMap
            (glueSepLeft M (n₁ := t.legsᶜ.card) (n₂ := n₁)
              (rfl : t.genusSnd + g₁ = t.genusSnd + g₁) rfl)).comp
          ⟨Homeomorph.prodAssoc _ _ _, (Homeomorph.prodAssoc _ _ _).continuous⟩)
        (Y' t.genusFst t.legs.card (t.genusSnd + g₁) (t.legsᶜ.card + n₁)
          (by rw [← Nat.add_assoc, t.genus_eq]) (blockLeft t.label n₁))) (δ t) := by
    intro t
    have s₁ := t.stable_fst
    have s₂ := t.stable_snd
    have h₀ := IsPushforward.comp_of_integral_eq
      (fun x => leftTripleIntegral_prodSwap hM (by omega : 2 < 2 * t.genusFst + (t.legs.card + 1))
        h₁ x) (hγ t)
    have h := IsPushforward.pullback_of_inverse
      (r := (ContinuousMap.prodSwap :
        C(M.space g₂ (n₂ + 1) × M.space g₁ (n₁ + 1), M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))))
      (r' := ContinuousMap.prodSwap) (ContinuousMap.ext fun _ => rfl)
      (pairIntegral_swap_space hM _ _ _ _ h₂ h₁) h₀
    refine Eq.subst (motive := fun a => IsPushforward _ _ _ a _) (Eq.symm ?_) h
    refine hY.pullback_glueSepLeft_eq rfl rfl rfl rfl s₁ (by omega) _ _ _ _ (fun i => ?_)
      fun x => ?_
    · rw [Equiv.trans_apply, blockLeft_inl, blockRight_inl]
      exact Fin.ext (by simp [hπ, blockLabel])
    · rcases x with j | j
      · rw [Equiv.trans_apply,
          show blockLabel (rfl : t.legsᶜ.card + n₁ = t.legsᶜ.card + n₁) (.inl j) =
            Fin.castAdd n₁ j from Fin.ext (by simp [blockLabel]), blockLeft_inr_castAdd,
          show blockLabel (rfl : n₁ + t.legsᶜ.card = n₁ + t.legsᶜ.card) (Sum.inl j).swap =
            Fin.natAdd n₁ j from Fin.ext (by simp [blockLabel]), blockRight_inr_natAdd]
        exact Fin.ext (by simp [hπ, blockLabel])
      · rw [Equiv.trans_apply,
          show blockLabel (rfl : t.legsᶜ.card + n₁ = t.legsᶜ.card + n₁) (.inr j) =
            Fin.natAdd t.legsᶜ.card j from Fin.ext (by simp [blockLabel]), blockLeft_inr_natAdd,
          show blockLabel (rfl : n₁ + t.legsᶜ.card = n₁ + t.legsᶜ.card) (Sum.inr j).swap =
            Fin.castAdd _ j from Fin.ext (by simp [blockLabel]), blockRight_inr_castAdd]
        exact Fin.ext (by simp [hπ, blockLabel])
  have key : ∀ {G N : ℕ} (hG : g₂ + g₁ = G) (hN : n₂ + n₁ = N)
      (b : ComplexCohomology (M.space G (N + 1))),
      IsPushforward (glueSepLeft M hG hN) (pairIntegral M g₂ (n₂ + 2) g₁ (n₁ + 1))
        (M.integral G (N + 1)) (ComplexCohomology.pullback
          ((M.forget h₂).prodMap (ContinuousMap.id _))
          (Y' g₂ n₂ g₁ n₁ rfl (blockLabel rfl))) b →
      ComplexCohomology.pullback (middleSphere M hG hN pt) b =
        -((if g₂ = g₁ ∧ n₂ = 0 ∧ n₁ = 0 then 1 else 0 : ℂ) •
            (pullFst (M.psiClass (Fin.last n₂)) * Y' g₂ n₂ g₁ n₁ rfl (blockLabel rfl)) +
          pullSnd (M.psiClass (Fin.last n₁)) * Y' g₂ n₂ g₁ n₁ rfl (blockLabel rfl)) +
        ∑ t : LegSplit g₂ n₂ 0 1,
          (if t.genusFst = g₁ ∧ t.legs = ∅ ∧ n₁ = 0 then 1 else 0 : ℂ) • δ t := by
    rintro G N rfl rfl b hb
    exact pullback_middleSphere_glueSepLeft hM h₂ h₁ pt hψ hF hY' hpieces hb hδ
  -- the push-forward read from the other side
  have hG : g₂ + g₁ = g₁ + g₂ := Nat.add_comm _ _
  have hN : n₂ + n₁ = n₁ + n₂ := Nat.add_comm _ _
  set R := (M.relabel (g := g₁ + g₂) (extendPerm (blockExchange hN rfl))).hom with hR
  have hc := relabel_comp_glueSepLeft (M := M) rfl hG rfl hN
  have hb := IsPushforward.pullback_of_inverse (r := R)
    (relabel_comp_inv (extendPerm (blockExchange hN rfl)))
    (integral_pullback_relabel hM (by omega) _)
    (IsPushforward.comp_of_integral_eq (h := ContinuousMap.prodSwap)
      (pairIntegral_swap_space hM g₂ (n₂ + 2) g₁ (n₁ + 1) (by omega) h₁) hr)
  rw [← hc, ← ContinuousMap.comp_assoc, relabel_comp_inv, ContinuousMap.id_comp] at hb
  have hW : middleSphere M rfl rfl pt = (R.comp (middleSphere M hG hN pt)).comp
      (ContinuousMap.prodSwap : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), _)) := by
    rw [← glueSepRight_comp_sectionMap hM rfl rfl pt, middleSphere, ← ContinuousMap.comp_assoc R,
      hR, hc]
    rfl
  have e := key hG hN (ComplexCohomology.pullback R βr) (by
    refine Eq.subst (motive := fun a => IsPushforward _ _ _ a _) ?_ hb
    rw [ey]
    simp only [ComplexCohomology.pullback, singularCohomologyRingMap_map]
    rfl)
  rw [hW, ← singularCohomologyRingMap_map, ← singularCohomologyRingMap_map]
  erw [e]
  rw [ey]
  have hS : ∀ x : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)),
      ComplexCohomology.pullback ContinuousMap.prodSwap
        (ComplexCohomology.pullback ContinuousMap.prodSwap x) = x := pullback_prodSwap_prodSwap
  have hf : ∀ a : ComplexCohomology (M.space g₂ (n₂ + 1)), ComplexCohomology.pullback
      ContinuousMap.prodSwap (pullFst a : ComplexCohomology (_ × M.space g₁ (n₁ + 1))) =
        pullSnd a :=
    fun a => singularCohomologyRingMap_map ℂ _ _ _
  have hs' : ∀ a : ComplexCohomology (M.space g₁ (n₁ + 1)), ComplexCohomology.pullback
      ContinuousMap.prodSwap (pullSnd a : ComplexCohomology (M.space g₂ (n₂ + 1) × _)) =
        pullFst a :=
    fun a => singularCohomologyRingMap_map ℂ _ _ _
  simp only [map_add, map_neg, map_smul, map_sum, map_mul, δ, hS, hf, hs']

section Blocks

variable (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))

/-- The split of the blocks is its exchange only where they are of one type and without points. -/
theorem swap_blockSplit_eq_iff :
    (Split.ofLabel rfl (blockLabel rfl) h₁ h₂).swap = Split.ofLabel rfl (blockLabel rfl) h₁ h₂ ↔
      g₁ = g₂ ∧ n₁ = 0 ∧ n₂ = 0 := by
  constructor
  · intro h
    refine ⟨(congrArg Split.genusFst h).symm, ?_⟩
    by_contra hne
    obtain ⟨i⟩ : Nonempty (Fin (n₁ + n₂)) := ⟨⟨0, by omega⟩⟩
    have hi := congrArg (fun x : Split _ _ => i ∈ x.legs) h
    simp only [Split.swap, Finset.mem_compl, eq_iff_iff] at hi
    exact iff_not_self hi.symm
  · rintro ⟨rfl, rfl, rfl⟩
    exact Split.ext' rfl fun i => i.elim0

open scoped Classical in
/-- The refinements of the first block with the split of the blocks or its exchange are the tails
of the type of the second block, where that has no points. -/
theorem extendLeft_blockSplit_coefficient (t : LegSplit g₁ n₁ 0 1) :
    ((if t.extendLeft h₂ = Split.ofLabel rfl (blockLabel rfl) h₁ h₂ then 1 else 0) +
        (if t.extendLeft h₂ = (Split.ofLabel rfl (blockLabel rfl) h₁ h₂).swap then 1 else 0) : ℂ) =
      if t.genusFst = g₂ ∧ t.legs = ∅ ∧ n₂ = 0 then 1 else 0 := by
  set B := Split.ofLabel rfl (blockLabel rfl) h₁ h₂ with hB
  rw [if_neg (c := t.extendLeft h₂ = B), zero_add]
  · refine if_congr ⟨fun h => ?_, fun ⟨hg, he, hn⟩ => ?_⟩ rfl rfl
    · refine ⟨congrArg Split.genusFst h, Finset.eq_empty_of_forall_notMem fun j hj => ?_,
        Nat.eq_zero_of_not_pos fun hn => ?_⟩
      · obtain ⟨l | l, rfl⟩ := t.label.surjective j
        · have hm : Fin.castAdd n₂ (t.label (.inl l)) ∈ B.swap.legs := by
            rw [← h, ← blockLeft_inl]
            exact Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩
          exact Finset.mem_compl.1 hm (Finset.mem_map.2 ⟨t.label (.inl l), Finset.mem_univ _,
            Fin.ext (by simp [blockLabel])⟩)
        · exact absurd ((t.isLeft_label_symm _).2 hj) (by simp)
      · have hm : Fin.natAdd n₁ (⟨0, hn⟩ : Fin n₂) ∈ (t.extendLeft h₂).legs := by
          rw [h]
          refine Finset.mem_compl.2 fun hb => ?_
          obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hb
          have := congrArg Fin.val hj
          simp [blockLabel] at this
          omega
        obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hm
        have := congrArg Fin.val hj
        simp [blockLeft_inl] at this
        omega
    · subst hn
      refine Split.ext' hg fun i => ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨j, -⟩ := Finset.mem_map.1 h
        exact absurd (Finset.orderEmbOfFin_mem t.legs rfl j)
          (Finset.eq_empty_iff_forall_notMem.1 he _)
      · exact absurd (Finset.mem_map.2 ⟨(⟨i, i.2⟩ : Fin n₁), Finset.mem_univ _,
          Fin.ext rfl⟩) (Finset.mem_compl.1 h)
  · intro h
    have hcard := congrArg (fun x : Split _ _ => x.legs.card) h
    have hg := congrArg Split.genusFst h
    simp [LegSplit.extendLeft, Split.ofLabel, B] at hcard hg
    have := t.genus_eq
    have := t.stable_snd
    have := Finset.card_add_card_compl t.legs
    rw [Fintype.card_fin] at this
    omega

open scoped Classical in
/-- The refinements of the second block with the split of the blocks or its exchange are the tails
of the type of the first block, where that has no points. -/
theorem extendRight_blockSplit_coefficient (t : LegSplit g₂ n₂ 0 1) :
    ((if t.extendRight h₁ = Split.ofLabel rfl (blockLabel rfl) h₁ h₂ then 1 else 0) +
        (if t.extendRight h₁ = (Split.ofLabel rfl (blockLabel rfl) h₁ h₂).swap then 1 else 0) : ℂ) =
      if t.genusFst = g₁ ∧ t.legs = ∅ ∧ n₁ = 0 then 1 else 0 := by
  set B := Split.ofLabel rfl (blockLabel rfl) h₁ h₂ with hB
  rw [if_neg (c := t.extendRight h₁ = B.swap), add_zero]
  · refine if_congr ⟨fun h => ?_, fun ⟨hg, he, hn⟩ => ?_⟩ rfl rfl
    · refine ⟨congrArg Split.genusFst h, Finset.eq_empty_of_forall_notMem fun j hj => ?_,
        Nat.eq_zero_of_not_pos fun hn => ?_⟩
      · obtain ⟨l | l, rfl⟩ := t.label.surjective j
        · have hm : Fin.natAdd n₁ (t.label (.inl l)) ∈ B.legs := by
            rw [← h, ← blockRight_inl]
            exact Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩
          obtain ⟨k, -, hk⟩ := Finset.mem_map.1 hm
          have := congrArg Fin.val hk
          simp [blockLabel] at this
          omega
        · exact absurd ((t.isLeft_label_symm _).2 hj) (by simp)
      · have hm : Fin.castAdd n₂ (⟨0, hn⟩ : Fin n₁) ∈ (t.extendRight h₁).legs := by
          rw [h]
          exact Finset.mem_map.2 ⟨⟨0, hn⟩, Finset.mem_univ _, Fin.ext (by simp [blockLabel])⟩
        obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hm
        have := congrArg Fin.val hj
        simp [blockRight_inl] at this
        omega
    · refine Split.ext' hg fun i => ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨j, -⟩ := Finset.mem_map.1 h
        exact absurd (Finset.orderEmbOfFin_mem t.legs rfl j)
          (Finset.eq_empty_iff_forall_notMem.1 he _)
      · obtain ⟨j, -⟩ := Finset.mem_map.1 h
        exact absurd j.2 (by omega)
  · intro h
    have hcard := congrArg (fun x : Split _ _ => x.legs.card) h
    have hg := congrArg Split.genusFst h
    simp [LegSplit.extendRight, Split.ofLabel, Split.swap, B, Finset.card_compl] at hcard hg
    have := t.genus_eq
    have := t.stable_snd
    have := Finset.card_add_card_compl t.legs
    rw [Fintype.card_fin] at this
    omega

end Blocks

open scoped Classical in
/-- **The self-intersection of a separating gluing**, from the pieces with one point more. -/
theorem hasSepSepPieces_self (hM : M.IsDeligneMumford) (hψ : PsiGluingFacts M) (hF : ForgetFacts M)
    (hB : ForgetSepBaseChange M) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (hl : HasSepSepPieces M h₁ (by omega) (sphereSplit h₁ h₂))
    (hr : HasSepSepPieces M h₂ (by omega) (sphereSplit h₂ h₁)) :
    HasSepSepPieces M h₁ h₂ (Split.ofLabel rfl (blockLabel rfl) h₁ h₂) :=
  fun Y hY γ₁ γ₂ hγ₁ hγ₂ => by
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  have hs : 2 < 2 * (g₁ + g₂) + (n₁ + n₂) := by omega
  obtain ⟨β, hβ⟩ := exists_isPushforward_space hM hs
    (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)).hom
    (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1)) (Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl))
  obtain ⟨βl, hβl⟩ := exists_isPushforward_space hM (g := g₁ + g₂) (n := n₁ + n₂ + 1) (by omega)
    (glueSepLeft M rfl rfl) (pairIntegral M g₁ (n₁ + 2) g₂ (n₂ + 1))
    (ComplexCohomology.pullback ((M.forget h₁).prodMap (ContinuousMap.id _))
      (Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)))
  obtain ⟨βr, hβr⟩ := exists_isPushforward_space hM (g := g₁ + g₂) (n := n₁ + n₂ + 1) (by omega)
    (glueSepRight M rfl rfl) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 2))
    (ComplexCohomology.pullback ((ContinuousMap.id _).prodMap (M.forget h₂))
      (Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)))
  refine (congrArg _ (hY.splitPush_eq hM rfl (blockLabel rfl) h₁ h₂
    (by rwa [labelGlue_blockLabel]))).trans ?_
  rw [← forget_comp_middleSphere hM rfl rfl hs h₁ pt, ← singularCohomologyRingMap_map,
    pullback_forget_eq_add hM hB hs h₁ h₂ hβ hβl hβr, map_add,
    pullback_middleSphere_glueSepLeft hM h₁ h₂ pt hψ hF hY hl hβl hγ₁,
    pullback_middleSphere_glueSepRight hM hψ hF h₁ h₂ pt hY hr hβr hγ₂]
  set B := Split.ofLabel rfl (blockLabel rfl) h₁ h₂
  set y := Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)
  simp only [B, extendLeft_blockSplit_coefficient, extendRight_blockSplit_coefficient, if_true]
  rw [if_congr (swap_blockSplit_eq_iff h₁ h₂) rfl rfl,
    if_congr (show (g₂ = g₁ ∧ n₂ = 0 ∧ n₁ = 0) ↔ (g₁ = g₂ ∧ n₁ = 0 ∧ n₂ = 0) from
      ⟨fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩, fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩⟩) rfl rfl]
  rw [add_mul, neg_smul, add_smul, one_smul, smul_add]
  rw [show ComplexCohomology.pullback
      (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
      (M.psiClass (Fin.last n₁)) =
      (pullFst (M.psiClass (Fin.last n₁)) :
        ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))) from rfl,
    show ComplexCohomology.pullback
      (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
      (M.psiClass (Fin.last n₂)) =
      (pullSnd (M.psiClass (Fin.last n₂)) :
        ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))) from rfl]
  abel

/-- **Separating against separating for every split**, from the splits of another type. -/
theorem sepSepPieces_of_other (hM : M.IsDeligneMumford) (hψ : PsiGluingFacts M)
    (hF : ForgetFacts M) (hB : ForgetSepBaseChange M)
    (hother : ∀ g₁ n₁ g₂ n₂ (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
      (s : Split (g₁ + g₂) (n₁ + n₂)), s ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂ →
      s.swap ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂ → HasSepSepPieces M h₁ h₂ s) :
    SepSepPieces M := by
  have hasym : ∀ {a i b j : ℕ} (u : 2 < 2 * a + (i + 1)) (v : 2 < 2 * b + (j + 1))
      (v' : 2 < 2 * b + (j + 1 + 1)), ¬(a = b ∧ i = 0 ∧ j = 0) →
      HasSepSepPieces M u v' (sphereSplit u v) := fun {a i b j} u v v' h =>
    hother a i b (j + 1) u v' _ (fun e => h ((sphereSplit_eq_iff u v v').1 e))
      (sphereSplit_swap_ne u v v')
  have hsphere : ∀ {a i b j : ℕ} (u : 2 < 2 * a + (i + 1)) (v : 2 < 2 * b + (j + 1))
      (v' : 2 < 2 * b + (j + 1 + 1)), HasSepSepPieces M u v' (sphereSplit u v) :=
    fun {a i b j} u v v' => by
    by_cases h : a = b ∧ i = 0 ∧ j = 0
    · rw [(sphereSplit_eq_iff u v v').2 h]
      exact hasSepSepPieces_self hM hψ hF hB u v'
        (hasym u v' _ fun h' => Nat.succ_ne_zero j h'.2.2)
        (hasym v' u _ fun h' => Nat.succ_ne_zero j h'.2.1)
    · exact hasym u v v' h
  intro g₁ n₁ g₂ n₂ h₁ h₂ s
  by_cases h : s = Split.ofLabel rfl (blockLabel rfl) h₁ h₂
  · exact h ▸ hasSepSepPieces_self hM hψ hF hB h₁ h₂ (hsphere h₁ h₂ _) (hsphere h₂ h₁ _)
  · by_cases h' : s.swap = Split.ofLabel rfl (blockLabel rfl) h₁ h₂
    · rw [← s.swap_swap, h']
      exact hasSepSepPieces_swap hM
        (hasSepSepPieces_self hM hψ hF hB h₁ h₂ (hsphere h₁ h₂ _) (hsphere h₂ h₁ _))
    · exact hother g₁ n₁ g₂ n₂ h₁ h₂ s h h'

/-- Base change of forgetting and separating gluing, from that of sections. -/
theorem forgetSepBaseChange_of_sectionBaseChange (hM : M.IsDeligneMumford)
    (hS : SectionBaseChange M) (hF : ForgetFacts M) : ForgetSepBaseChange M :=
  fun g₁ n₁ g₂ n₂ hs hs₁ hs₂ α β c₁ c₂ hαβ e₁ e₂ =>
    pullback_glueSep_of_isPushforward hM hS hF.baseChange _ _ g₁ n₁ g₂ n₂ rfl rfl hs hs₁ hs₂
      α β c₁ c₂ hαβ e₁ e₂

end StableMappingClass.Recon
