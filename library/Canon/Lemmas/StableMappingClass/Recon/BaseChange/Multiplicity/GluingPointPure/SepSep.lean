/-
Test germs for a separating gluing against a split of another type.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPointGeneral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingWeights
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Sheet
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.SepSepOther

/-!
# A separating gluing against a split of another type

A general smooth point of a piece is a transversal point: over it the curve has two separating
nodes, one for each gluing, and no other piece comes there.  So every piece has a test germ with
scalar one and the base change of such a split holds.

## Main results

* `StableMappingClass.Recon.exists_gluingPresentation_sepPiece`: a piece glues along two joins.
* `StableMappingClass.Recon.hasUnitTest_sepPiece`: the test germ of a piece.
* `StableMappingClass.Recon.hasSepSepPieces_of_ne`: the base change.
-/

open Set Function Topology Filter
open AlgebraicTopology StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

attribute [local instance] FamilyAtlases.leftFintype FamilyAtlases.rightFintype

variable {M : ModuliIntersectionData.{1}} [∀ g n, T2Space (M.space g n)]
  [∀ g n, CompactSpace (M.space g n)] {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (he : IsGluingHomeomorph M e) (A : FamilyAtlases M e) {g₁ n₁ g₂ n₂ : ℕ}
  {h₁ : 2 < 2 * g₁ + (n₁ + 1)} {h₂ : 2 < 2 * g₂ + (n₂ + 1)}
  {s : Split (g₁ + g₂) (n₁ + n₂)}

include he in
/-- **A piece is glued along two joins.** -/
theorem exists_gluingPresentation_sepPiece {m : ℕ}
    (hm : m + 2 = 3 * (g₁ + g₂) + (n₁ + n₂) - 3) (i : SepPiece h₁ h₂ s)
    (f : C(sepPieceSpace M i, M.space (g₁ + g₂) (n₁ + n₂)))
    (hf : ∀ z, f z =
      M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂) (sepPieceGlue M i z)) :
    ∃ Q : GluingPresentation (e (g₁ + g₂) (n₁ + n₂)) (sepPieceWeight A i) (sepPieceChart A hm i) f,
      Q.joins.ncard = 2 := by
  have hsep := isGluingPattern_sep (fun b => cond b g₂ g₁) (fun b => cond b n₂ n₁)
    (rfl : g₁ + g₂ = g₁ + g₂) (rfl : n₁ + n₂ = n₁ + n₂)
  match i with
  | .inl ⟨⟨t, b⟩, ht⟩ =>
    let gs : FamilyAtlases.LeftIndex → ℕ := fun p => Bool.rec
      (motive := fun b => cond b Unit Bool → ℕ) (fun u => cond u t.genusSnd t.genusFst)
      (fun _ => g₂) p.1 p.2
    let ns : FamilyAtlases.LeftIndex → ℕ := fun p => Bool.rec
      (motive := fun b => cond b Unit Bool → ℕ)
      (fun u => cond u (t.legsᶜ.card + 1) t.legs.card + 1) (fun _ => n₂ + 1) p.1 p.2
    have hst : ∀ v, 2 < 2 * gs v + ns v := by
      rintro ⟨_ | _, u⟩
      · cases u
        exacts [t.stable_fst, t.stable_snd]
      · exact h₂
    refine (exists_gluingPresentation_comp_bool (eY := e (g₁ + g₂) (n₁ + n₂)) (f := f)
      (gs := gs) (ns := ns) (μ := fun b => cond b Unit Bool) (Equiv.refl _) hsep
      ((isGluingPattern_sep (fun u => cond u t.genusSnd t.genusFst)
        (fun u => cond u (t.legsᶜ.card + 1) t.legs.card) t.genus_eq
        (card_labels (addPoint t.label))).permLeg (labelPerm (addPoint t.label)))
      (isGluingPattern_relabel g₂ (1 : Equiv.Perm (Fin (n₂ + 1))))
      (A.classProduct_left (gs := gs) (ns := ns) hst (sepPiece_dim (h₁ := h₁) (h₂ := h₂) (s := s)
        (.inl ⟨(t, b), ht⟩) hm))
      fun w => ?_).imp fun Q hQ => hQ.trans ?_
    · refine (congrArg (e (g₁ + g₂) (n₁ + n₂)) (hf _)).trans ?_
      refine Eq.trans (congrArg (e (g₁ + g₂) (n₁ + n₂)) (congrArg
        (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)) (Prod.ext ?_ ?_)))
        (he.glueSep_eq_glueMap (rfl : g₁ + g₂ = g₁ + g₂) (rfl : n₁ + n₂ = n₁ + n₂) _)
      · exact (e g₁ (n₁ + 1)).eq_symm_apply.2 (he.labelGlue_eq_glueMap t.genus_eq
          (addPoint t.label) fun u => w ⟨false, u⟩)
      · exact congrArg (e g₂ (n₂ + 1)).symm (glueMap_relabel_one fun u => w ⟨true, u⟩).symm
    · exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (ncard_singleton _) (ncard_empty _))
        (ncard_singleton _)
  | .inr ⟨⟨t, b⟩, ht⟩ =>
    let gs : FamilyAtlases.RightIndex → ℕ := fun p => Bool.rec
      (motive := fun b => cond b Bool Unit → ℕ) (fun _ => g₁)
      (fun u => cond u t.genusSnd t.genusFst) p.1 p.2
    let ns : FamilyAtlases.RightIndex → ℕ := fun p => Bool.rec
      (motive := fun b => cond b Bool Unit → ℕ) (fun _ => n₁ + 1)
      (fun u => cond u (t.legsᶜ.card + 1) t.legs.card + 1) p.1 p.2
    have hst : ∀ v, 2 < 2 * gs v + ns v := by
      rintro ⟨_ | _, u⟩
      · exact h₁
      · cases u
        exacts [t.stable_fst, t.stable_snd]
    refine (exists_gluingPresentation_comp_bool (eY := e (g₁ + g₂) (n₁ + n₂)) (f := f)
      (gs := gs) (ns := ns) (μ := fun b => cond b Bool Unit) (Equiv.refl _) hsep
      (isGluingPattern_relabel g₁ (1 : Equiv.Perm (Fin (n₁ + 1))))
      ((isGluingPattern_sep (fun u => cond u t.genusSnd t.genusFst)
        (fun u => cond u (t.legsᶜ.card + 1) t.legs.card) t.genus_eq
        (card_labels (addPoint t.label))).permLeg (labelPerm (addPoint t.label)))
      (A.classProduct_right (gs := gs) (ns := ns) hst (sepPiece_dim (h₁ := h₁) (h₂ := h₂) (s := s)
        (.inr ⟨(t, b), ht⟩) hm))
      fun w => ?_).imp fun Q hQ => hQ.trans ?_
    · refine (congrArg (e (g₁ + g₂) (n₁ + n₂)) (hf _)).trans ?_
      refine Eq.trans (congrArg (e (g₁ + g₂) (n₁ + n₂)) (congrArg
        (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)) (Prod.ext ?_ ?_)))
        (he.glueSep_eq_glueMap (rfl : g₁ + g₂ = g₁ + g₂) (rfl : n₁ + n₂ = n₁ + n₂) _)
      · exact congrArg (e g₁ (n₁ + 1)).symm (glueMap_relabel_one fun u => w ⟨false, u⟩).symm
      · exact (e g₂ (n₂ + 1)).eq_symm_apply.2 (he.labelGlue_eq_glueMap t.genus_eq
          (addPoint t.label) fun u => w ⟨true, u⟩)
    · exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (ncard_empty _) (ncard_singleton _))
        (ncard_singleton _)

include he in
omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
/-- A piece lies over curves with two nodes or more. -/
private theorem two_le_moduliNodes_sepPiece (i : SepPiece h₁ h₂ s) (z : sepPieceSpace M i) :
    2 ≤ moduliNodes (e (g₁ + g₂) (n₁ + n₂) (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl
      (rfl : n₁ + n₂ = n₁ + n₂) (sepPieceGlue M i z))) := by
  match i, z with
  | .inl i, z =>
    rw [he.moduliNodes_glueSep, sepPieceGlue]
    erw [he.moduliNodes_labelGlue]
    omega
  | .inr i, z =>
    rw [he.moduliNodes_glueSep, sepPieceGlue]
    erw [he.moduliNodes_labelGlue]
    omega

include he in
omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
/-- Every piece has general points over curves with two nodes. -/
private theorem exists_general_sepPiece (i : SepPiece h₁ h₂ s) [hne : Nonempty (sepPieceSpace M i)]
    {d : ℕ} {wY : M.space (g₁ + g₂) (n₁ + n₂) → ℕ}
    {cY : M.space (g₁ + g₂) (n₁ + n₂) → OrbifoldChart d (M.space (g₁ + g₂) (n₁ + n₂))}
    (hY : IsOrbifoldAtlas wY cY) (r : C(sepPieceSpace M i, M.space (g₁ + g₂) (n₁ + n₂))) :
    ∃ z, moduliNodes (e (g₁ + g₂) (n₁ + n₂) (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl
      (rfl : n₁ + n₂ = n₁ + n₂) (sepPieceGlue M i z))) = 2 ∧
        ∀ᶠ z' in 𝓝 z, wY (r z') = wY (r z) := by
  have hd := fun g n => dense_smoothLocus M e g n
  have ho := fun g n => isOpen_smoothLocus M e g n
  match i, hne, r with
  | .inl i, hne, r =>
    obtain ⟨z, ⟨-, ⟨⟨h₁', h₂'⟩, h₃'⟩⟩, hc⟩ :=
      exists_general_mem hY r isOpen_univ univ_nonempty (((ho _ _).prod (ho _ _)).prod (ho _ _))
        (((hd _ _).prod (hd _ _)).prod (hd g₂ (n₂ + 1)))
    refine ⟨z, ?_, hc⟩
    rw [he.moduliNodes_glueSep, sepPieceGlue]
    erw [he.moduliNodes_labelGlue]
    simp only [smoothLocus, mem_ofPred_eq] at h₁' h₂' h₃'
    erw [h₁', h₂', h₃']
  | .inr i, hne, r =>
    obtain ⟨z, ⟨-, ⟨h₁', ⟨h₂', h₃'⟩⟩⟩, hc⟩ :=
      exists_general_mem hY r isOpen_univ univ_nonempty ((ho _ _).prod ((ho _ _).prod (ho _ _)))
        ((hd g₁ (n₁ + 1)).prod ((hd _ _).prod (hd _ _)))
    refine ⟨z, ?_, hc⟩
    rw [he.moduliNodes_glueSep, sepPieceGlue]
    erw [he.moduliNodes_labelGlue]
    simp only [smoothLocus, mem_ofPred_eq] at h₁' h₂' h₃'
    erw [h₁', h₂', h₃']

include he in
/-- **The test germ of a piece.** -/
theorem hasUnitTest_sepPiece (hM : M.IsDeligneMumford)
    (hsB : s ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂)
    (hsB' : s.swap ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂) {m : ℕ}
    (hm : m + 2 = 3 * (g₁ + g₂) + (n₁ + n₂) - 3)
    {η : ∀ i : SepPiece h₁ h₂ s, C(sepPieceSpace M i,
      M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1))}
    (hη : IsSepPieceMap M η) (i : SepPiece h₁ h₂ s) :
    HasUnitTest (A.isAtlas_pairChart (g₁ := g₁) (n₁ := n₁ + 1) (g₂ := g₂) (n₂ := n₂ + 1) rfl)
      (A.isAtlas (g₁ + g₂) (n₁ + n₂))
      (A.isAtlas_pairChart (g₁ := s.genusFst) (n₁ := s.legs.card + 1) (g₂ := s.genusSnd)
        (n₂ := s.legsᶜ.card + 1) rfl)
      (fun j => isAtlas_sepPieceChart A hm j)
      (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)).hom (splitGlue M s)
      (fun j => (η j).prodMk (sepPieceGlue M j))
      (threeNodeSet (e (g₁ + g₂) (n₁ + n₂))
        (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)).hom) i := by
  have hs := s.genus_eq
  have hs₁ := s.stable_fst
  have hs₂ := s.stable_snd
  have hs₃ := s.card_add_card_compl
  have hgn : 2 < 2 * (g₁ + g₂) + (n₁ + n₂) := by omega
  have := connectedSpace_space hM h₁
  have := connectedSpace_space hM h₂
  have := connectedSpace_space hM hgn
  have := connectedSpace_space hM s.stable_fst
  have := connectedSpace_space hM s.stable_snd
  have hne : Nonempty (sepPieceSpace M i) := by
    obtain ⟨⟨t, b⟩, ht⟩ | ⟨⟨t, b⟩, ht⟩ := i <;>
    · have := (connectedSpace_space hM (g := t.genusFst) (n := t.legs.card + 1)
        t.stable_fst).toNonempty
      have := (connectedSpace_space hM (g := t.genusSnd) (n := t.legsᶜ.card + 1 + 1)
        t.stable_snd).toNonempty
      exact inferInstanceAs (Nonempty (_ × _))
  obtain ⟨z, h2, hconst⟩ := exists_general_sepPiece he i (A.isAtlas (g₁ + g₂) (n₁ + n₂))
    ((splitGlue M s).comp (η i))
  have hcomm : ∀ j z', splitGlue M s (η j z') =
      M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂) (sepPieceGlue M j z') :=
    fun j z' => (glueSep_sepPieceGlue he hη j z').symm
  obtain ⟨Q, hQ⟩ := exists_gluingPresentation_sepPiece he A hm i ((splitGlue M s).comp (η i))
    (hcomm i)
  let F : GluingPresentation (e (g₁ + g₂) (n₁ + n₂))
      (A.pairWeight s.genusFst (s.legs.card + 1) s.genusSnd (s.legsᶜ.card + 1)) (A.pairChart rfl)
      (splitGlue M s) :=
    A.labelPresentation he s.genus_eq (splitLabel s) s.stable_fst s.stable_snd rfl
  let G : GluingPresentation (e (g₁ + g₂) (n₁ + n₂))
      (A.pairWeight g₁ (n₁ + 1) g₂ (n₂ + 1)) (A.pairChart rfl)
      (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)).hom :=
    A.sepPresentation he rfl rfl h₁ h₂ rfl
  have h2' : moduliNodes (e _ _ (splitGlue M s (η i z))) = 2 :=
    (congrArg (fun y => moduliNodes (e _ _ y)) (hcomm i z)).trans h2
  have hfib : ∀ᶠ w : (M.space s.genusFst (s.legs.card + 1) ×
      M.space s.genusSnd (s.legsᶜ.card + 1)) × (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) in
      𝓝 (η i z, sepPieceGlue M i z), splitGlue M s w.1 =
        (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)).hom w.2 →
        2 ≤ moduliNodes (e _ _ (splitGlue M s w.1)) :=
    Eventually.of_forall fun w hw => by
      obtain ⟨j, z', -, hj⟩ := exists_sepPiece_of_eq he hη hsB hsB' hw.symm
      rw [hw, ← hj]
      exact two_le_moduliNodes_sepPiece he j z'
  have hlt := h2.trans_lt (Nat.lt_succ_self 2)
  obtain ⟨T⟩ := exists_transversalPoint_of_gluingPresentations hgn
    (show 3 * s.genusFst + (s.legs.card + 1) - 3 + (3 * s.genusSnd + (s.legsᶜ.card + 1) - 3) + 1 =
      3 * (g₁ + g₂) + (n₁ + n₂) - 3 by omega)
    (show 3 * g₁ + (n₁ + 1) - 3 + (3 * g₂ + (n₂ + 1) - 3) + 1 =
      3 * (g₁ + g₂) + (n₁ + n₂) - 3 by omega) hm (A.isChartOf _ _ hgn) F G Q
    (ncard_singleton _) (ncard_singleton _) hQ (fun z' => (hcomm i z').symm) h2' hconst hfib
    (fun z' hz' hz'' => eq_of_heq (Sigma.mk.inj_iff.1
      (sepPiece_eq_of_eq he hη i i z z' hlt hz' hz'')).2)
    (weight_mul_weight_eq_of_separating hgn (A.isChartOf _ _ hgn) (F := F) (G := G) (Q := Q)
      (ncard_singleton _) (ncard_singleton _) hQ (fun z' => (hcomm i z').symm) h2' hfib
      (Or.inl (inferInstanceAs (Nontrivial Bool))))
  exact T.hasUnitTest (A.isAtlas_pairChart rfl) (A.isAtlas _ _) (A.isAtlas_pairChart rfl)
    (fun j => isAtlas_sepPieceChart A hm j) (by omega) (by omega) (hcomm i)
    (isClosed_threeNodeSet _ _ hgn) (fun h => hlt.not_ge h) fun j hj z' h => hj
      (congrArg Sigma.fst (sepPiece_eq_of_eq he hη i j z z' hlt (congrArg Prod.fst h)
        (congrArg Prod.snd h)))

include he A in
/-- **A separating gluing against a split of another type.** -/
theorem hasSepSepPieces_of_ne (hM : M.IsDeligneMumford)
    (hsB : s ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂)
    (hsB' : s.swap ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂) :
    HasSepSepPieces M h₁ h₂ s :=
  hasSepSepPieces_of_familyAtlases he A hM hsB hsB' fun _ hm _ hη =>
    hasUnitTest_sepPiece he A hM hsB hsB' hm hη

end StableMappingClass.Recon
