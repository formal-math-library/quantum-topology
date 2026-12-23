import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MatchedBlocks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Relabel

/-!
# Capping and giving birth to a circle, state by state

If the states of one block are those of another with one further circle, capping that circle and
giving birth to it in every state are matrices between the blocks. With the signs of the outer
states they anticommute with the outer edges, and they are one-sided inverses of the edges that
split the circle off and merge it.
-/

namespace Canon

open BarNatan CategoryTheory

namespace BarNatan.UndottedCob

variable (k : Type*) [CommRing k] {n : ℕ} (S : Smoothing n) (x : S.Circle ⊕ Fin n)

/-- The morphism that caps one further circle. -/
noncomputable abbrev cap : (⟨S.addCircles Unit⟩ : UndottedCob k n) ⟶ ⟨S⟩ :=
  ofCobordism (Cobordism.capOff S Unit) (Cobordism.isUndotted_capOff S Unit)

/-- The morphism that gives birth to one further circle. -/
noncomputable abbrev cup : (⟨S⟩ : UndottedCob k n) ⟶ ⟨S.addCircles Unit⟩ :=
  ofCobordism (Cobordism.cupOn S Unit) (Cobordism.isUndotted_cupOn S Unit)

/-- The morphism that merges one further circle into a curve. -/
noncomputable abbrev merge : (⟨S.addCircles Unit⟩ : UndottedCob k n) ⟶ ⟨S⟩ :=
  ofCobordism (Cobordism.mergeAt S x) (Cobordism.isUndotted_mergeAt S x)

/-- The morphism that splits one further circle off a curve. -/
noncomputable abbrev split : (⟨S⟩ : UndottedCob k n) ⟶ ⟨S.addCircles Unit⟩ :=
  ofCobordism (Cobordism.splitAt S x) (Cobordism.isUndotted_splitAt S x)

variable {k S} {T : Smoothing n} {g : Cobordism S T} (hg : g.IsUndotted)

theorem addCircles_comp_cap :
    ofCobordism (X := (⟨S.addCircles Unit⟩ : UndottedCob k n)) (Y := ⟨T.addCircles Unit⟩)
        (g.addCircles Unit) (isUndotted_addCircles hg Unit) ≫ cap k T =
      cap k S ≫ ofCobordism (X := (⟨S⟩ : UndottedCob k n)) (Y := ⟨T⟩) g hg := by
  rw [ofCobordism_comp, ofCobordism_comp]
  exact Subtype.ext (congrArg (localClass _) (Cobordism.addCircles_comp_capOff g Unit))

theorem comp_cup :
    ofCobordism (X := (⟨S⟩ : UndottedCob k n)) (Y := ⟨T⟩) g hg ≫ cup k T =
      cup k S ≫ ofCobordism (X := (⟨S.addCircles Unit⟩ : UndottedCob k n))
        (Y := ⟨T.addCircles Unit⟩) (g.addCircles Unit) (isUndotted_addCircles hg Unit) := by
  rw [ofCobordism_comp, ofCobordism_comp]
  exact Subtype.ext (congrArg (localClass _) (Cobordism.comp_cupOn g Unit))

theorem addCircles_comp_merge {x : S.Circle ⊕ Fin n} {x' : T.Circle ⊕ Fin n}
    (h : SameComponent g.components (Sum.map id Sum.inr x : Atom S T) (Sum.inr x')) :
    ofCobordism (X := (⟨S.addCircles Unit⟩ : UndottedCob k n)) (Y := ⟨T.addCircles Unit⟩)
        (g.addCircles Unit) (isUndotted_addCircles hg Unit) ≫ merge k T x' =
      merge k S x ≫ ofCobordism (X := (⟨S⟩ : UndottedCob k n)) (Y := ⟨T⟩) g hg := by
  rw [ofCobordism_comp, ofCobordism_comp]
  exact Subtype.ext (congrArg (localClass _) (Cobordism.addCircles_comp_mergeAt g h))

theorem comp_split {x : S.Circle ⊕ Fin n} {x' : T.Circle ⊕ Fin n}
    (h : SameComponent g.components (Sum.map id Sum.inr x : Atom S T) (Sum.inr x')) :
    ofCobordism (X := (⟨S⟩ : UndottedCob k n)) (Y := ⟨T⟩) g hg ≫ split k T x' =
      split k S x ≫ ofCobordism (X := (⟨S.addCircles Unit⟩ : UndottedCob k n))
        (Y := ⟨T.addCircles Unit⟩) (g.addCircles Unit) (isUndotted_addCircles hg Unit) := by
  rw [ofCobordism_comp, ofCobordism_comp]
  exact Subtype.ext (congrArg (localClass _) (Cobordism.comp_splitAt g h))

end BarNatan.UndottedCob

namespace UnorientedVirtualTangleDiagram

open BarNatan.UndottedCob

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {σ τ τ₀ τ₁ : Finset (Fin D.numCrossings)}
  {k : Type*} [CommRing k]

namespace LocalMatch

/-- Outer edges beside the further circle, renamed back. -/
theorem addCircles_comp_iso_inv (M : LocalMatch D D o o σ τ Unit) (hD : D.IsPlanar) {B : Finset O}
    {i : O} (hi : i ∉ B) :
    ofCobordism ((stateSaddle hD (joinState_covBy_insert M.outer' hi)).addCircles Unit)
        (isUndotted_addCircles (isUndotted_stateSaddle hD _) Unit) ≫
        (M.iso (k := k) hD hD (insert i B)).inv =
      (M.iso hD hD B).inv ≫ outerSaddle hD M.outer B hi := by
  rw [Iso.comp_inv_eq, Category.assoc, M.outerSaddle_comp_iso hD hD hi, Iso.inv_hom_id_assoc]

variable (k)

/-- Caps the further circle in each state, with the signs of the outer states times that of `m`. -/
noncomputable def capBlock (M : LocalMatch D D o o σ τ Unit) (hD : D.IsPlanar) (m : ℕ) :
    blockStates o k hD σ ⟶ blockStates o k hD τ :=
  Mat_.diagonal fun B => ((-1) ^ (B.card + m) : k) • ((M.iso hD hD B).hom ≫ cap k _)

/-- Gives birth to the further circle in each state, with the signs of the outer states times
that of `m`. -/
noncomputable def cupBlock (M : LocalMatch D D o o σ τ Unit) (hD : D.IsPlanar) (m : ℕ) :
    blockStates o k hD τ ⟶ blockStates o k hD σ :=
  Mat_.diagonal fun B => ((-1) ^ (B.card + m) : k) • (cup k _ ≫ (M.iso hD hD B).inv)

variable {k}

theorem capBlock_anticomm (M : LocalMatch D D o o σ τ Unit) (hD : D.IsPlanar) (m : ℕ) :
    blockEntry o k hD σ σ ≫ M.capBlock k hD m + M.capBlock k hD m ≫ blockEntry o k hD τ τ = 0 :=
  blockEntry_anticomm M.outer M.outer' (fun B i hi => by
    rw [← Category.assoc, M.outerSaddle_comp_iso hD hD hi, Category.assoc, Category.assoc]
    exact congrArg _ (addCircles_comp_cap (isUndotted_stateSaddle hD _))) m

theorem cupBlock_anticomm (M : LocalMatch D D o o σ τ Unit) (hD : D.IsPlanar) (m : ℕ) :
    blockEntry o k hD τ τ ≫ M.cupBlock k hD m + M.cupBlock k hD m ≫ blockEntry o k hD σ σ = 0 :=
  blockEntry_anticomm M.outer' M.outer (fun B i hi => by
    rw [← Category.assoc, show outerSaddle hD M.outer' B hi ≫ cup k _ = _
      from comp_cup (isUndotted_stateSaddle hD _), Category.assoc, M.addCircles_comp_iso_inv hD hi,
      Category.assoc]) m

open Sum in
/-- Two states that a third one exceeds by the same circle are isomorphic, alike for both. -/
theorem exists_iso_of_same_circle (M₀ : LocalMatch D D o o σ τ₀ Unit)
    (M₁ : LocalMatch D D o o σ τ₁ Unit)
    (h : M₀.circles.symm (inr ()) = M₁.circles.symm (inr ())) (hD : D.IsPlanar) (B : Finset O)
    (x : (stateSmoothing hD (D.joinState o τ₀ B)).Circle ⊕ Fin b) :
    ∃ (Q : (⟨stateSmoothing hD (D.joinState o τ₀ B)⟩ : UndottedCob k b) ≅
        ⟨stateSmoothing hD (D.joinState o τ₁ B)⟩) (x' : _),
      (M₀.iso hD hD B).hom ≫ cap k _ = (M₁.iso hD hD B).hom ≫ cap k _ ≫ Q.inv ∧
        split k _ x ≫ (M₀.iso hD hD B).inv =
          Q.hom ≫ split k _ x' ≫ (M₁.iso hD hD B).inv := by
  revert x
  set A₀ := stateSmoothing hD (D.joinState o τ₀ B)
  set A₁ := stateSmoothing hD (D.joinState o τ₁ B)
  intro x
  let δ : A₀.Circle ⊕ Unit ≃ A₁.Circle ⊕ Unit :=
    (M₀.circleEquiv hD hD B).symm.trans (M₁.circleEquiv hD hD B)
  have hδ : δ (inr ()) = inr () := by
    have h₀ := M₀.circleEquiv_local hD hD B (M₀.circles.symm (inr ()))
    have h₁ := M₁.circleEquiv_local hD hD B (M₀.circles.symm (inr ()))
    rw [Equiv.apply_symm_apply] at h₀
    rw [h, Equiv.apply_symm_apply] at h₁
    show M₁.circleEquiv hD hD B ((M₀.circleEquiv hD hD B).symm (inr ())) = _
    rw [← show M₀.circleEquiv hD hD B _ = inr () from h₀, Equiv.symm_apply_apply, h]
    exact h₁
  let E := (Equiv.optionEquivSumPUnit A₀.Circle).trans
    (δ.trans (Equiv.optionEquivSumPUnit A₁.Circle).symm)
  let ψ := E.removeNone
  have hψ : ψ.sumCongr (Equiv.refl Unit) = δ := by
    ext (a | ⟨⟩)
    · rcases hb : δ (inl a) with c | ⟨⟩
      · have hE : E (some a) = some c := by simp [E, hb]
        have := Equiv.removeNone_some E ⟨c, hE⟩
        rw [hE] at this
        simp [ψ, Option.some_injective _ this]
      · exact absurd (δ.injective (hb.trans hδ.symm)) inl_ne_inr
    · exact hδ.symm
  have hm : A₁.matching = A₀.matching :=
    (M₁.matching_eq hD hD B).trans (M₀.matching_eq hD hD B).symm
  let g := Cobordism.relabel ψ hm
  have hg := isUndotted_relabel ψ hm
  let gC : (⟨A₀.addCircles Unit⟩ : UndottedCob k b) ⟶ ⟨A₁.addCircles Unit⟩ :=
    ofCobordism (g.addCircles Unit) (isUndotted_addCircles hg Unit)
  let Q : (⟨A₀⟩ : UndottedCob k b) ≅ ⟨A₁⟩ := relabelIso ψ hm
  have hR : (M₁.iso (k := k) hD hD B).hom = (M₀.iso hD hD B).hom ≫ gC := by
    refine Eq.trans ?_ (ofCobordism_comp _ _ (isUndotted_relabel _ _) _).symm
    refine Subtype.ext (congrArg (localClass _) ?_)
    rw [show g.addCircles Unit = _ from Cobordism.relabel_addCircles ψ hm Unit,
      Cobordism.relabel_comp_relabel]
    congr 1
    rw [hψ]
    ext z
    simp [δ]
  refine ⟨Q, Sum.map ψ id x, ?_, ?_⟩
  · have hc : gC ≫ cap k A₁ = cap k A₀ ≫ Q.hom := addCircles_comp_cap hg
    rw [hR, Category.assoc, reassoc_of% hc, Iso.hom_inv_id, Category.comp_id]
  · have hs : Q.hom ≫ split k A₁ (Sum.map ψ id x) = split k A₀ x ≫ gC := by
      refine comp_split hg ?_
      rcases x with c | i
      · exact ⟨_, Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _
          (Finset.mem_univ c)))), by simp [Cobordism.cylinder, atomMap],
          by simp [Cobordism.cylinder, atomMap]⟩
      · exact Cobordism.sameComponent_self _ _
    have hinv : gC ≫ (M₁.iso (k := k) hD hD B).inv = (M₀.iso hD hD B).inv := by
      rw [Iso.comp_inv_eq, hR, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hs, hinv]


theorem cupBlock_comp_capBlock (M₀ : LocalMatch D D o o σ τ₀ Unit)
    (M₁ : LocalMatch D D o o σ τ₁ Unit)
    (h : M₀.circles.symm (.inr ()) = M₁.circles.symm (.inr ())) (hD : D.IsPlanar) (m m' : ℕ)
    (x : ∀ B, (stateSmoothing hD (D.joinState o τ₀ B)).Circle ⊕ Fin b) :
    M₁.cupBlock k hD m ≫ M₀.capBlock k hD m' = 0 := by
  simp only [capBlock, cupBlock, Mat_.diagonal_comp_diagonal]
  refine (congrArg Mat_.diagonal (funext fun B => ?_)).trans Mat_.diagonal_zero
  obtain ⟨Q, x', e, -⟩ := M₀.exists_iso_of_same_circle (k := k) M₁ h hD B (x B)
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, e, Iso.inv_hom_id_assoc,
    reassoc_of% (cupOn_capOff _), Limits.zero_comp, smul_zero]

end LocalMatch

theorem neg_one_pow_mul_self (k : Type*) [CommRing k] (n : ℕ) :
    (-1 : k) ^ n * (-1) ^ n = 1 := by
  rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

variable {c : Fin D.numCrossings} {hD : D.IsPlanar}

/-- The edge that splits the further circle off. -/
theorem LocalMatch.blockEntry_eq_split (M : LocalMatch D D o o (insert c σ) σ Unit)
    (hc : ∀ i, o i ≠ c) (hcσ : c ∉ σ) {x : D.Place}
    (hedge : ∀ B (h : D.joinState o σ B ⋖ D.joinState o (insert c σ) B),
      (stateSaddle hD h).comp (M.relabel hD hD B) =
        Cobordism.splitAt _ (stateAtom hD (D.joinState o σ B) x)) :
    blockEntry o k hD σ (insert c σ) = Mat_.diagonal fun B =>
      ((-1) ^ (B.card + (σ.filter fun l => l < c).card) : k) •
        (split k _ (stateAtom hD (D.joinState o σ B) x) ≫ (M.iso hD hD B).inv) := by
  have hcov : ∀ B, D.joinState o σ B ⋖ D.joinState o (insert c σ) B := fun B => by
    rw [joinState_insert_local]
    exact Finset.covBy_insert ((mem_joinState_of_local hc).not.2 hcσ)
  rw [blockEntry_local hD M.outer' hc hcσ hcov]
  refine congrArg Mat_.diagonal (funext fun B => congrArg _ ((Iso.eq_comp_inv _).2 ?_))
  exact (ofCobordism_comp _ (M.relabel hD hD B) _ (isUndotted_relabel _ _)).trans
    (Subtype.ext (congrArg (localClass _) (hedge B (hcov B))))

/-- The edge that merges the further circle. -/
theorem LocalMatch.blockEntry_eq_merge (M : LocalMatch D D o o σ (insert c σ) Unit)
    (hc : ∀ i, o i ≠ c) (hcσ : c ∉ σ) {x : D.Place}
    (hedge : ∀ B (h : D.joinState o σ B ⋖ D.joinState o (insert c σ) B), stateSaddle hD h =
      (M.relabel hD hD B).comp
        (Cobordism.mergeAt _ (stateAtom hD (D.joinState o (insert c σ) B) x))) :
    blockEntry o k hD σ (insert c σ) = Mat_.diagonal fun B =>
      ((-1) ^ (B.card + (σ.filter fun l => l < c).card) : k) •
        ((M.iso hD hD B).hom ≫ merge k _ (stateAtom hD (D.joinState o (insert c σ) B) x)) := by
  have hcov : ∀ B, D.joinState o σ B ⋖ D.joinState o (insert c σ) B := fun B => by
    rw [joinState_insert_local]
    exact Finset.covBy_insert ((mem_joinState_of_local hc).not.2 hcσ)
  rw [blockEntry_local hD M.outer hc hcσ hcov]
  refine congrArg Mat_.diagonal (funext fun B => congrArg _ ?_)
  exact (Subtype.ext (congrArg (localClass _) (hedge B (hcov B)))).trans
    (ofCobordism_comp (M.relabel hD hD B) _ (isUndotted_relabel _ _) _).symm

theorem LocalMatch.split_comp_capBlock (M : LocalMatch D D o o σ τ Unit) (m : ℕ)
    (x : ∀ B, (stateSmoothing hD (D.joinState o τ B)).Circle ⊕ Fin b) :
    (Mat_.diagonal fun B => ((-1) ^ (B.card + m) : k) • (split k _ (x B) ≫ (M.iso hD hD B).inv) :
        blockStates o k hD τ ⟶ blockStates o k hD σ) ≫ M.capBlock k hD m = 𝟙 _ := by
  simp only [capBlock, Mat_.diagonal_comp_diagonal, Linear.smul_comp, Linear.comp_smul, smul_smul,
    neg_one_pow_mul_self, one_smul, Category.assoc, Iso.inv_hom_id_assoc, splitAt_capOff]
  exact Mat_.diagonal_id _

theorem LocalMatch.cupBlock_comp_merge (M : LocalMatch D D o o σ τ Unit) (m : ℕ)
    (x : ∀ B, (stateSmoothing hD (D.joinState o τ B)).Circle ⊕ Fin b) :
    M.cupBlock k hD m ≫ (Mat_.diagonal fun B =>
        ((-1) ^ (B.card + m) : k) • ((M.iso hD hD B).hom ≫ merge k _ (x B)) :
        blockStates o k hD σ ⟶ blockStates o k hD τ) = 𝟙 _ := by
  simp only [cupBlock, Mat_.diagonal_comp_diagonal, Linear.smul_comp, Linear.comp_smul, smul_smul,
    neg_one_pow_mul_self, one_smul, Category.assoc, Iso.inv_hom_id_assoc, cupOn_mergeAt]
  exact Mat_.diagonal_id _

end UnorientedVirtualTangleDiagram

end Canon
