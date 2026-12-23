/-
The middle cut of two spheres in a node is no corner of itself.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Labels
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.Deformation
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.NonsepNonsep

/-!
# The corners away from the middle

At the cut between two spheres in a node, with either order of the branches, no node joins the
components of the two new points and the branches lie one on each.  So the cut of the same curve
at one of its nodes is never such a cut: a curve with two nodes whose cut at one of them is the
middle cut has another cut at the other.

## Main definitions

* `StableMappingClass.Recon.IsMiddle`: the middle cut, with either order of the branches.

## Main results

* `sides_of_middleLift`, `not_isMiddle_of_node_mem`: the two facts on a presentation.
* `not_isMiddle_glueNonsep`, `not_isMiddle_labelGlue`: the pieces.
* `not_isMiddle_cornerSnd`: at most one cut of a point of a corner family is the middle one.
* `relabel_swap_middleLift_ne`: the two orders differ.
-/

open Function Set Topology AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g' n : ℕ}

variable (M) in
/-- The cut between the spheres, with the branches in either order. -/
def IsMiddle (pt : M.space 0 3) (z : M.space g' (n + 2 + 2)) : Prop :=
  ∃ x : M.space g' (n + 2), z = middleLift M pt x ∨
    z = M.relabel (Equiv.swap (Fin.last (n + 2)).castSucc (Fin.last (n + 2 + 1)))
      (middleLift M pt x)

/-- **The sides of the middle cut**: no node joins the components of the new points and the
branches lie one on each. -/
theorem sides_of_middleLift
    {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hr : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel σ x) = relabelMap g σ (e g n x))
    (hsec : ∀ (g m : ℕ) (i : Fin (m + 1)) (pt : M.space 0 3) (x : M.space g (m + 1)),
      e g (m + 2) (sectionMap M i pt x) = moduliSection g i (e 0 3 pt) (e g (m + 1) x))
    {pt : M.space 0 3} {z : M.space g' (n + 2 + 2)} (hz : IsMiddle M pt z)
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {A : StableNodalCurve g' (n + 4)} {P : Set (Sym2 X)} {m : Fin (n + 4) → X}
    (hA : e g' (n + 4) z = .mk A) (pA : IsPresented A P m) :
    (∀ r s, s(r, s) ∈ P → r ∈ connectedComponent (m (Fin.last n).castSucc.castSucc.castSucc) →
        s ∉ connectedComponent (m (Fin.last (n + 1)).castSucc.castSucc)) ∧
      ((m (Fin.last (n + 2)).castSucc ∈
            connectedComponent (m (Fin.last n).castSucc.castSucc.castSucc) ∧
          m (Fin.last (n + 3)) ∈ connectedComponent (m (Fin.last (n + 1)).castSucc.castSucc)) ∨
        (m (Fin.last (n + 3)) ∈
            connectedComponent (m (Fin.last n).castSucc.castSucc.castSucc) ∧
          m (Fin.last (n + 2)).castSucc ∈
            connectedComponent (m (Fin.last (n + 1)).castSucc.castSucc))) := by
  obtain ⟨x, hz⟩ := hz
  obtain ⟨S, hS, hSc, -⟩ := exists_threePointedSphere
  have := subsingleton_moduli_zero_three
  have hq : e 0 3 pt = .mk S := Subsingleton.elim _ _
  obtain ⟨C, hC⟩ := exists_mk_eq (e g' (n + 2) x)
  obtain ⟨D₀, l₀, q₀⟩ := exists_presented_lift_middle (C := C) hS
  obtain ⟨D₁, l₁, q₁⟩ := exists_presented_relabelMap q₀ (pairExchange n)
  have hmid : e g' (n + 2 + 2) (middleLift M pt x) = .mk D₁ := by
    show e g' (n + 4) (M.relabel _ (sectionMap M _ pt (sectionMap M _ pt x))) = _
    rw [hr, hsec, hsec, hq, ← hC, l₀, l₁]
  have hno : ∀ (P₀ : Set (Sym2 ((C.carrier ⊕ S.carrier) ⊕ S.carrier))),
      P₀ = Sym2.map (fun x => Sum.inl (Sum.inl x)) '' C.nodePairs ∪
        {s(Sum.inl (Sum.inl (C.mark (Fin.last n).castSucc)), Sum.inl (Sum.inr (S.mark 2))),
          s(Sum.inl (Sum.inl (C.mark (Fin.last (n + 1)))), Sum.inr (S.mark 2))} →
      ∀ r s, s(r, s) ∈ P₀ → r ∈ connectedComponent (Sum.inl (Sum.inr (S.mark 1))) →
        s ∉ connectedComponent (Sum.inr (S.mark 1)) := by
    rintro P₀ rfl r s hrs hr hs
    rw [← image_connectedComponent_eq IsOpenEmbedding.inl isClosed_range_inl,
      ← image_connectedComponent_eq IsOpenEmbedding.inr isClosed_range_inr, ← image_comp] at hr
    rw [← image_connectedComponent_eq IsOpenEmbedding.inr isClosed_range_inr] at hs
    obtain ⟨a, -, rfl⟩ := hr
    obtain ⟨b, -, rfl⟩ := hs
    rcases hrs with ⟨w, -, hw⟩ | hrs
    · obtain ⟨c, -, hc⟩ := Sym2.mem_map.1 (hw.symm ▸ Sym2.mem_mk_right _ _ :
        (Sum.inr b : (C.carrier ⊕ S.carrier) ⊕ S.carrier) ∈
          Sym2.map (fun x => Sum.inl (Sum.inl x)) w)
      exact Sum.inl_ne_inr hc
    · simp at hrs
  have hside : S.mark 0 ∈ connectedComponent (S.mark 1) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  have h₁ : Sum.inl (Sum.inr (S.mark 0)) ∈ connectedComponent
      (Sum.inl (Sum.inr (S.mark 1)) : (C.carrier ⊕ S.carrier) ⊕ S.carrier) := by
    rw [← image_connectedComponent_eq IsOpenEmbedding.inl isClosed_range_inl,
      ← image_connectedComponent_eq IsOpenEmbedding.inr isClosed_range_inr, ← image_comp]
    exact mem_image_of_mem _ hside
  have h₂ : Sum.inr (S.mark 0) ∈ connectedComponent
      (Sum.inr (S.mark 1) : (C.carrier ⊕ S.carrier) ⊕ S.carrier) := by
    rw [← image_connectedComponent_eq IsOpenEmbedding.inr isClosed_range_inr]
    exact mem_image_of_mem _ hside
  -- it suffices to see this on one presentation
  have transfer : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
      {D : StableNodalCurve g' (n + 4)} {Q : Set (Sym2 Y)} {k : Fin (n + 4) → Y},
      IsPresented D Q k → StableNodalCurve.Moduli.mk D = .mk A →
      ∃ f : RiemannSurface.Biholomorph Y X, Sym2.map f.toEquiv '' Q = P ∧
        (∀ j, f.toEquiv (k j) = m j) ∧ ∀ a j, f.toEquiv a ∈ connectedComponent (m j) ↔
          a ∈ connectedComponent (k j) := by
    intro Y _ _ _ D Q k hD hDA
    obtain ⟨f, hf, hfm⟩ := exists_biholomorph_of_presented hD pA hDA
    refine ⟨f, hf, hfm, fun a j => ?_⟩
    rw [← hfm j, ← image_connectedComponent_eq (φ := f.toEquiv)
      (biholHomeomorph f).isOpenEmbedding
      (by rw [f.toEquiv.surjective.range_eq]; exact isClosed_univ),
      f.toEquiv.injective.mem_set_image]
  rcases hz with rfl | rfl
  · obtain ⟨f, hf, hfm, hcc⟩ := transfer q₁ (hmid.symm.trans hA)
    refine ⟨fun r s hrs hr hs => ?_, Or.inl ⟨?_, ?_⟩⟩
    · obtain ⟨r, rfl⟩ := f.toEquiv.surjective r
      obtain ⟨s, rfl⟩ := f.toEquiv.surjective s
      rw [← hf, show s(f.toEquiv r, f.toEquiv s) = Sym2.map f.toEquiv s(r, s) from rfl,
        (Sym2.map.injective f.toEquiv.injective).mem_set_image] at hrs
      rw [hcc, pairExchange_symm_zero] at hr
      rw [hcc, pairExchange_symm_one] at hs
      simp only [liftMarks, Fin.snoc_castSucc, Fin.snoc_last] at hr hs
      exact hno _ rfl r s hrs hr hs
    · rw [← hfm (Fin.last (n + 2)).castSucc, hcc, pairExchange_symm_two, pairExchange_symm_zero]
      simpa [liftMarks] using h₁
    · rw [← hfm (Fin.last (n + 3)), hcc, pairExchange_symm_three, pairExchange_symm_one]
      simpa [liftMarks] using h₂
  · obtain ⟨D₂, l₂, q₂⟩ := exists_presented_relabelMap q₁
      (Equiv.swap (Fin.last (n + 2)).castSucc (Fin.last (n + 3)))
    have hU : Equiv.swap (Fin.last (n + 2)).castSucc (Fin.last (n + 3))
        (Fin.last n).castSucc.castSucc.castSucc = (Fin.last n).castSucc.castSucc.castSucc :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hV : Equiv.swap (Fin.last (n + 2)).castSucc (Fin.last (n + 3))
        (Fin.last (n + 1)).castSucc.castSucc = (Fin.last (n + 1)).castSucc.castSucc :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    obtain ⟨f, hf, hfm, hcc⟩ := transfer q₂
      ((l₂.symm.trans ((congrArg _ hmid.symm).trans (hr _ _ _ _).symm)).trans hA)
    refine ⟨fun r s hrs hr hs => ?_, Or.inr ⟨?_, ?_⟩⟩
    · obtain ⟨r, rfl⟩ := f.toEquiv.surjective r
      obtain ⟨s, rfl⟩ := f.toEquiv.surjective s
      rw [← hf, show s(f.toEquiv r, f.toEquiv s) = Sym2.map f.toEquiv s(r, s) from rfl,
        (Sym2.map.injective f.toEquiv.injective).mem_set_image] at hrs
      rw [hcc, Equiv.symm_swap, hU, pairExchange_symm_zero] at hr
      rw [hcc, Equiv.symm_swap, hV, pairExchange_symm_one] at hs
      simp only [liftMarks, Fin.snoc_castSucc, Fin.snoc_last] at hr hs
      exact hno _ rfl r s hrs hr hs
    · rw [← hfm (Fin.last (n + 3)), hcc, Equiv.symm_swap, Equiv.swap_apply_right, hU,
        pairExchange_symm_two, pairExchange_symm_zero]
      simpa [liftMarks] using h₁
    · rw [← hfm (Fin.last (n + 2)).castSucc, hcc, Equiv.symm_swap, Equiv.swap_apply_left, hV,
        pairExchange_symm_three, pairExchange_symm_one]
      simpa [liftMarks] using h₂

/-- **The cut at a node of a middle cut is no middle cut.** -/
theorem not_isMiddle_of_node_mem
    {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hr : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel σ x) = relabelMap g σ (e g n x))
    (hsec : ∀ (g m : ℕ) (i : Fin (m + 1)) (pt : M.space 0 3) (x : M.space g (m + 1)),
      e g (m + 2) (sectionMap M i pt x) = moduliSection g i (e 0 3 pt) (e g (m + 1) x))
    {pt : M.space 0 3} {a b : M.space g' (n + 2 + 2)} (ha : IsMiddle M pt a)
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {A B : StableNodalCurve g' (n + 4)} {P Q : Set (Sym2 X)} {m k : Fin (n + 4) → X}
    (hA : e g' (n + 4) a = .mk A) (pA : IsPresented A P m)
    (hB : e g' (n + 4) b = .mk B) (pB : IsPresented B Q k)
    (hU : k (Fin.last n).castSucc.castSucc.castSucc = m (Fin.last n).castSucc.castSucc.castSucc)
    (hV : k (Fin.last (n + 1)).castSucc.castSucc = m (Fin.last (n + 1)).castSucc.castSucc)
    (hnode : s(k (Fin.last (n + 2)).castSucc, k (Fin.last (n + 3))) ∈ P) :
    ¬IsMiddle M pt b := fun hb => by
  obtain ⟨hno, -⟩ := sides_of_middleLift hr hsec ha hA pA
  obtain ⟨-, h⟩ := sides_of_middleLift hr hsec hb hB pB
  rw [hU, hV] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [hno _ _ hnode h₁ h₂, hno _ _ (Sym2.eq_swap ▸ hnode) h₁ h₂]

/-- **A loop through the middle cut leaves it.** -/
theorem not_isMiddle_glueNonsep (hM : M.IsDeligneMumford) {g'' : ℕ} (h : g'' + 1 = g')
    {pt : M.space 0 3} {w : M.space g'' (n + 2 + 2 + 2)}
    (hw : IsMiddle M pt (M.glueNonsep (n := n + 2 + 2) h w)) :
    ¬IsMiddle M pt (M.glueNonsep (n := n + 2 + 2) h (M.relabel (pairExchange (n + 2)) w)) := by
  obtain ⟨e, hr, -, hn, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  obtain ⟨W, hW⟩ := exists_mk_eq (e g'' (n + 2 + 2 + 2) w)
  obtain ⟨A, lA, pA⟩ := exists_presented_glueNonsepMap (n := n + 2 + 2) (isPresented_self W) h
  obtain ⟨W', lW, pW⟩ := exists_presented_relabelMap (isPresented_self W) (pairExchange (n + 2))
  obtain ⟨B, lB, pB⟩ := exists_presented_glueNonsepMap (n := n + 2 + 2) pW h
  have hA : e g' (n + 2 + 2) (M.glueNonsep (n := n + 2 + 2) h w) = .mk A := by rw [hn, ← hW, lA]
  have hB : e g' (n + 2 + 2)
      (M.glueNonsep (n := n + 2 + 2) h (M.relabel (pairExchange (n + 2)) w)) = .mk B := by
    rw [hn, hr, ← hW, lW, lB]
  refine not_isMiddle_of_node_mem hr hsec hw hA pA hB pB ?_ ?_ (Or.inr ?_)
  · exact congrArg W.mark (pairExchange_symm_apply (n := n + 2) (Fin.last n).castSucc)
  · exact congrArg W.mark (pairExchange_symm_apply (n := n + 2) (Fin.last (n + 1)))
  · rw [mem_singleton_iff]
    exact congrArg₂ (fun i j => s(W.mark i, W.mark j)) (pairExchange_symm_zero (n := n + 2))
      (pairExchange_symm_one (n := n + 2))

/-- **A separating pair through the middle cut leaves it.** -/
theorem not_isMiddle_labelGlue (hM : M.IsDeligneMumford) {g₁ g₂ a b : ℕ} (hg : g₁ + g₂ = g')
    (l : Fin a ⊕ Fin b ≃ Fin (n + 2)) {pt : M.space 0 3}
    {w : M.space g₁ (a + 1 + 1) × M.space g₂ (b + 1 + 1)}
    (hw : IsMiddle M pt (labelGlue M hg (splitPair l) w)) :
    ¬IsMiddle M pt (labelGlue M hg (splitPair l)
      (M.relabel (g := g₁) (Equiv.swap (Fin.last a).castSucc (Fin.last (a + 1))) w.1,
        M.relabel (g := g₂) (Equiv.swap (Fin.last b).castSucc (Fin.last (b + 1))) w.2)) := by
  obtain ⟨e, hr, hs, -, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  obtain ⟨W₁, hW₁⟩ := exists_mk_eq (e g₁ (a + 1 + 1) w.1)
  obtain ⟨W₂, hW₂⟩ := exists_mk_eq (e g₂ (b + 1 + 1) w.2)
  obtain ⟨A₀, lA₀, pA₀⟩ := exists_presented_glueSepMap (isPresented_self W₁) (isPresented_self W₂)
    hg (card_labels (splitPair l))
  obtain ⟨A, lA, pA⟩ := exists_presented_relabelMap pA₀ (labelPerm (splitPair l))
  obtain ⟨W₁', lW₁, pW₁⟩ := exists_presented_relabelMap (isPresented_self W₁)
    (Equiv.swap (Fin.last a).castSucc (Fin.last (a + 1)))
  obtain ⟨W₂', lW₂, pW₂⟩ := exists_presented_relabelMap (isPresented_self W₂)
    (Equiv.swap (Fin.last b).castSucc (Fin.last (b + 1)))
  obtain ⟨B₀, lB₀, pB₀⟩ := exists_presented_glueSepMap pW₁ pW₂ hg (card_labels (splitPair l))
  obtain ⟨B, lB, pB⟩ := exists_presented_relabelMap pB₀ (labelPerm (splitPair l))
  have hA : e g' (n + 2 + 2) (labelGlue M hg (splitPair l) w) = .mk A := by
    show e g' (n + 2 + 2) (M.relabel _ (M.glueSep hg _ (w.1, w.2))) = _
    rw [hr, hs, ← hW₁, ← hW₂, lA₀, lA]
  have hB : e g' (n + 2 + 2) (labelGlue M hg (splitPair l)
      (M.relabel (g := g₁) (Equiv.swap (Fin.last a).castSucc (Fin.last (a + 1))) w.1,
        M.relabel (g := g₂) (Equiv.swap (Fin.last b).castSucc (Fin.last (b + 1))) w.2)) =
      .mk B := by
    show e g' (n + 2 + 2) (M.relabel _ (M.glueSep hg _ (_, _))) = _
    rw [hr, hs, hr, hr, ← hW₁, ← hW₂, lW₁, lW₂, lB₀, lB]
  have hlab : ∀ i, finSumFinEquiv.symm (Fin.cast (card_labels (splitPair l)).symm
      ((labelPerm (splitPair l)).symm i)) = (splitPair l).symm i := fun i => by
    simp [labelPerm]
  have hold : ∀ i : Fin (n + 2), ∀ t, l t = i →
      (splitPair l).symm i.castSucc.castSucc = t.map Fin.castSucc Fin.castSucc := by
    rintro _ t rfl
    rw [Equiv.symm_apply_eq]
    rcases t with t | t <;> simp [splitPair_inl_castSucc, splitPair_inr_castSucc]
  have hA' : (splitPair l).symm (Fin.last (n + 2)).castSucc = Sum.inl (Fin.last a) := by
    rw [Equiv.symm_apply_eq, splitPair_inl_last]
  have hB' : (splitPair l).symm (Fin.last (n + 2 + 1)) = Sum.inr (Fin.last b) := by
    rw [Equiv.symm_apply_eq, splitPair_inr_last]
  have hsame : ∀ i : Fin (n + 2),
      Sum.elim (fun j => Sum.inl (W₁.mark ((Equiv.swap (Fin.last a).castSucc
          (Fin.last (a + 1))).symm j.castSucc)))
        (fun j => Sum.inr (W₂.mark ((Equiv.swap (Fin.last b).castSucc
          (Fin.last (b + 1))).symm j.castSucc))) ((splitPair l).symm i.castSucc.castSucc) =
      (Sum.elim (fun j => Sum.inl (W₁.mark j.castSucc)) (fun j => Sum.inr (W₂.mark j.castSucc))
        ((splitPair l).symm i.castSucc.castSucc) : W₁.carrier ⊕ W₂.carrier) := fun i => by
    obtain ⟨t, rfl⟩ := l.surjective i
    rw [hold _ t rfl]
    rcases t with t | t <;> simp [swap_last_castSucc]
  refine not_isMiddle_of_node_mem hr hsec hw hA pA hB pB ?_ ?_ (Or.inr ?_)
  · simp only [hlab]
    exact hsame (Fin.last n).castSucc
  · simp only [hlab]
    exact hsame (Fin.last (n + 1))
  · simp only [hlab, hA', hB', Sum.elim_inl, Sum.elim_inr, Equiv.symm_swap]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    rfl

/-- The exchanged middle cut is one. -/
theorem IsMiddle.exchangeLast {pt : M.space 0 3} {z : M.space g' (n + 2 + 2)}
    (hz : IsMiddle M pt (exchangeLast M g' (n + 2) z)) : IsMiddle M pt z := by
  obtain ⟨x, hz | hz⟩ := hz
  · exact ⟨x, .inr ((exchangeLast_exchangeLast M z).symm.trans (congrArg _ hz))⟩
  · refine ⟨x, .inl ?_⟩
    exact (exchangeLast_exchangeLast M z).symm.trans
      ((congrArg _ hz).trans (exchangeLast_exchangeLast M _))

/-- **At most one cut of a point of a corner family is the middle cut.** -/
theorem not_isMiddle_cornerSnd (hM : M.IsDeligneMumford) {pt : M.space 0 3}
    (i : CornerIndex g' (n + 2)) (w : CornerSpace M g' (n + 2) i)
    (hw : IsMiddle M pt (cornerFst M g' (n + 2) i w)) :
    ¬IsMiddle M pt (cornerSnd M g' (n + 2) i w) := by
  rcases i with z | ⟨t, b⟩
  · exact not_isMiddle_glueNonsep hM z.2 hw
  · cases b
    · exact not_isMiddle_labelGlue hM t.genus_eq t.label hw
    · exact fun h => not_isMiddle_labelGlue hM t.genus_eq t.label hw h.exchangeLast

/-- **The two orders of the middle cut differ.** -/
theorem relabel_swap_middleLift_ne (hM : M.IsDeligneMumford) (pt : M.space 0 3)
    (x y : M.space g' (n + 2)) :
    M.relabel (Equiv.swap (Fin.last (n + 2)).castSucc (Fin.last (n + 2 + 1)))
      (middleLift M pt x) ≠ middleLift M pt y := by
  intro h
  obtain ⟨e, hr, -, -, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  obtain ⟨S, hS, -, -⟩ := exists_threePointedSphere
  have := subsingleton_moduli_zero_three
  have hq : e 0 3 pt = .mk S := Subsingleton.elim _ _
  have hB : branchExchangeMap M (middleCut M pt x) = middleCut M pt y :=
    (relabel_pairExchange_pairExchange _).symm.trans ((congrArg (M.relabel (pairExchange n))
      ((relabel_swap_pairExchange _).symm.trans h)).trans (relabel_pairExchange_pairExchange _))
  have hne := middleCut_mem_nearMiddle hsec pt y
  rw [← hB] at hne
  obtain ⟨C, hC⟩ := exists_mk_eq (e g' (n + 2) x)
  obtain ⟨D, l, p⟩ := exists_presented_lift_middle (C := C) hS
  obtain ⟨D', l', p'⟩ := exists_presented_relabelMap p (Equiv.swap
    (Fin.last n).castSucc.castSucc.castSucc (Fin.last (n + 1)).castSucc.castSucc)
  rw [show e g' (n + 4) (branchExchangeMap M (middleCut M pt x)) = .mk D' by
    show e g' (n + 4) (M.relabel _ (sectionMap M _ pt (sectionMap M _ pt x))) = _
    rw [hr, hsec, hsec, hq, ← hC, l, l']] at hne
  have h1 := (mk_mem_sameComponentSet_iff p').1 hne.1
  simp only [Equiv.symm_swap, Equiv.swap_apply_left] at h1
  rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])] at h1
  simp only [liftMarks, Fin.snoc_castSucc, Fin.snoc_last] at h1
  rw [← image_connectedComponent_eq IsOpenEmbedding.inl isClosed_range_inl] at h1
  obtain ⟨_, -, hs⟩ := h1
  exact Sum.inl_ne_inr hs

end StableMappingClass.Recon
