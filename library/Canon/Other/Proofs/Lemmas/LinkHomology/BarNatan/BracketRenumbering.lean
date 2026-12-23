import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BracketListing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SingleEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateRenumbering

/-!
# The bracket does not see the numbering of the crossings

Renumbering the crossings changes the sign of an edge by the change of the number of inverted
pairs in its two states, so the brackets are isomorphic complexes.
-/

namespace CategoryTheory.Mat_

variable {C : Type*} [Category C] [Preadditive C]

/-- Isomorphisms of the summands give an isomorphism of formal direct sums, a diagonal matrix. -/
theorem exists_diagonal (M : Mat_ C) (Y : M.ι → C) (F : ∀ i, M.X i ≅ Y i) :
    ∃ f : M ≅ (⟨M.ι, Y⟩ : Mat_ C),
      (∀ i, f.hom i i = (F i).hom) ∧ ∀ i j : M.ι, i ≠ j → f.hom i j = 0 := by
  classical
  let H : M ⟶ (⟨M.ι, Y⟩ : Mat_ C) := fun i (j : M.ι) =>
    if h : i = j then (F i).hom ≫ eqToHom (congrArg Y h) else 0
  let G : (⟨M.ι, Y⟩ : Mat_ C) ⟶ M := fun (i : M.ι) j =>
    if h : i = j then (F i).inv ≫ eqToHom (congrArg M.X h) else 0
  refine ⟨⟨H, G, ?_, ?_⟩, fun i => by simp [H], fun i j h => dif_neg h⟩
  · refine hom_ext _ _ fun (i j : M.ι) => ?_
    refine (comp_apply H G i j).trans ?_
    refine (Finset.sum_eq_single i
      (fun z _ hz => by simp [H, G, Ne.symm hz]) fun h => absurd (Finset.mem_univ _) h).trans ?_
    by_cases h : i = j
    · subst h; simp [H, G]
    · simp [H, G, h, id_apply_of_ne _ _ _ h]
  · refine hom_ext _ _ fun (i j : M.ι) => ?_
    refine (comp_apply G H i j).trans ?_
    refine (Finset.sum_eq_single i
      (fun z _ hz => by simp [H, G, Ne.symm hz]) fun h => absurd (Finset.mem_univ _) h).trans ?_
    by_cases h : i = j
    · subst h; simp [H, G]
    · simp [H, G, h]

/-- Two complexes of columns whose entries correspond under isomorphisms of their summands are
isomorphic, by diagonal matrices. -/
theorem exists_iso_of_iso {ι : ℤ → Type} [∀ r, Fintype (ι r)] (X Y : ∀ r, ι r → C)
    (d : ∀ r, (⟨ι r, X r⟩ : Mat_ C) ⟶ ⟨ι (r + 1), X (r + 1)⟩)
    (d' : ∀ r, (⟨ι r, Y r⟩ : Mat_ C) ⟶ ⟨ι (r + 1), Y (r + 1)⟩)
    (hd : ∀ r, d r ≫ d (r + 1) = 0) (hd' : ∀ r, d' r ≫ d' (r + 1) = 0)
    (F : ∀ r i, X r i ≅ Y r i)
    (h : ∀ r i j, (F r i).hom ≫ d' r i j = d r i j ≫ (F (r + 1) j).hom) :
    ∃ e : CochainComplex.of (fun r => (⟨ι r, X r⟩ : Mat_ C)) d hd ≅
        CochainComplex.of (fun r => (⟨ι r, Y r⟩ : Mat_ C)) d' hd',
      (∀ r i, e.hom.f r i i = (F r i).hom) ∧
        ∀ r (i j : ι r), i ≠ j → e.hom.f r i j = 0 := by
  classical
  have hex := fun r => exists_diagonal (⟨ι r, X r⟩ : Mat_ C) (Y r) (F r)
  choose f hdiag hoff using hex
  refine ⟨HomologicalComplex.Hom.isoOfComponents f ?_, hdiag, hoff⟩
  rintro r _ (rfl : r + 1 = _)
  simp only [CochainComplex.of_d]
  refine hom_ext _ _ fun i j => ?_
  refine (comp_apply _ _ i j).trans (Eq.trans ?_ (comp_apply _ _ i j).symm)
  rw [Finset.sum_eq_single i
      (fun z _ hz => by rw [hoff r i z (Ne.symm hz), Limits.zero_comp])
      (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single j
      (fun z _ hz => by rw [hoff (r + 1) z j hz, Limits.comp_zero])
      (fun h => absurd (Finset.mem_univ _) h), hdiag, hdiag]
  exact h r i j

/-- Two complexes of columns whose entries correspond under isomorphisms of their summands are
isomorphic. -/
theorem nonempty_of_iso {ι : ℤ → Type} [∀ r, Fintype (ι r)] (X Y : ∀ r, ι r → C)
    (d : ∀ r, (⟨ι r, X r⟩ : Mat_ C) ⟶ ⟨ι (r + 1), X (r + 1)⟩)
    (d' : ∀ r, (⟨ι r, Y r⟩ : Mat_ C) ⟶ ⟨ι (r + 1), Y (r + 1)⟩)
    (hd : ∀ r, d r ≫ d (r + 1) = 0) (hd' : ∀ r, d' r ≫ d' (r + 1) = 0)
    (F : ∀ r i, X r i ≅ Y r i)
    (h : ∀ r i j, (F r i).hom ≫ d' r i j = d r i j ≫ (F (r + 1) j).hom) :
    Nonempty (CochainComplex.of (fun r => (⟨ι r, X r⟩ : Mat_ C)) d hd ≅
      CochainComplex.of (fun r => (⟨ι r, Y r⟩ : Mat_ C)) d' hd') :=
  let ⟨e, _⟩ := exists_iso_of_iso X Y d d' hd hd' F h
  ⟨e⟩

end CategoryTheory.Mat_

namespace Canon

open BarNatan CategoryTheory

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b} {k : Type*} [CommRing k]

/-- The pairs of crossings of a state whose order a renumbering reverses. -/
def invertedPairs (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (B : Finset (Fin D.numCrossings)) : ℕ :=
  ((B ×ˢ B).filter fun x => x.1 < x.2 ∧ e x.2 < e x.1).card

theorem even_invertedPairs_insert (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    {B : Finset (Fin D.numCrossings)} {a : Fin D.numCrossings} (ha : a ∉ B) :
    Even (invertedPairs e B + ((B.map e.toEmbedding).filter fun c => c < e a).card +
      ((B.filter fun c => c < a).card + invertedPairs e (insert a B))) := by
  have h₁ : invertedPairs e (insert a B) = invertedPairs e B +
      ((B.filter fun c => c < a ∧ e a < e c).card +
        (B.filter fun c => a < c ∧ e c < e a).card) := by
    simp only [invertedPairs, Finset.card_filter, Finset.sum_product, Finset.sum_insert ha,
      Finset.sum_add_distrib]
    simp
    omega
  have h₂ : ((B.map e.toEmbedding).filter fun c => c < e a).card =
      (B.filter fun c => c < a ∧ e c < e a).card + (B.filter fun c => a < c ∧ e c < e a).card := by
    rw [Finset.filter_map, Finset.card_map, ← Finset.card_union_of_disjoint]
    · congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_union, Function.comp_apply, Equiv.coe_toEmbedding]
      refine ⟨fun ⟨hc, h⟩ => ?_, ?_⟩
      · rcases lt_or_gt_of_ne (show c ≠ a from fun h' => ha (h' ▸ hc)) with h' | h'
        exacts [.inl ⟨hc, h', h⟩, .inr ⟨hc, h', h⟩]
      · rintro (⟨hc, -, h⟩ | ⟨hc, -, h⟩) <;> exact ⟨hc, h⟩
    · exact Finset.disjoint_filter.2 fun c _ h h' => h.1.asymm h'.1
  have h₃ : (B.filter fun c => c < a).card =
      (B.filter fun c => c < a ∧ e c < e a).card + (B.filter fun c => c < a ∧ e a < e c).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hc, h⟩ => ?_, ?_⟩
      · rcases lt_or_gt_of_ne (show e c ≠ e a from fun h' => ha (e.injective h' ▸ hc)) with h' | h'
        exacts [.inl ⟨hc, h, h'⟩, .inr ⟨hc, h, h'⟩]
      · rintro (⟨hc, h, -⟩ | ⟨hc, h, -⟩) <;> exact ⟨hc, h⟩
    · exact Finset.disjoint_filter.2 fun c _ h h' => h.2.asymm h'.2
  exact ⟨invertedPairs e B + (B.filter fun c => c < a ∧ e c < e a).card +
    ((B.filter fun c => c < a ∧ e a < e c).card + (B.filter fun c => a < c ∧ e c < e a).card),
    by omega⟩

theorem smul_ofCobordism_comp {X Y Z : UndottedCob k b} (x y : k)
    (f : Cobordism X.smoothing Y.smoothing) (g : Cobordism Y.smoothing Z.smoothing)
    (hf : f.IsUndotted) (hg : g.IsUndotted) :
    (x • UndottedCob.ofCobordism f hf) ≫ (y • UndottedCob.ofCobordism g hg) =
      ((x * y) • UndottedCob.ofCobordism (f.comp g) (hf.comp hg) : X ⟶ Z) := by
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, UndottedCob.ofCobordism_comp]

variable {e : Fin D.numCrossings ≃ Fin D'.numCrossings}

/-- The renaming cylinders of a state, with the sign of its inverted pairs. -/
noncomputable def renumberState (k : Type*) [CommRing k] (he : IsRenumbering e)
    (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (B : Finset (Fin D.numCrossings)) :
    (⟨stateSmoothing hD B⟩ : UndottedCob k b) ≅
      ⟨stateSmoothing hD' (B.map e.toEmbedding)⟩ where
  hom := ((-1) ^ invertedPairs e B : k) • UndottedCob.ofCobordism
    (Cobordism.relabel (renumberCircle e he φ hD hD' B) (he.matching_eq hD hD' B))
    fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
      exact Cobordism.isUndotted_id _ q hq
  inv := ((-1) ^ invertedPairs e B : k) • UndottedCob.ofCobordism
    (Cobordism.relabel (renumberCircle e he φ hD hD' B).symm (he.matching_eq hD hD' B).symm)
    fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
      exact Cobordism.isUndotted_id _ q hq
  hom_inv_id := by
    refine (smul_ofCobordism_comp _ _ _ _ _ _).trans ?_
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
    refine (one_smul k _).trans ?_
    exact Subtype.ext (congrArg (localClass _) (Cobordism.relabel_comp_symm _ _))
  inv_hom_id := by
    refine (smul_ofCobordism_comp _ _ _ _ _ _).trans ?_
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
    refine (one_smul k _).trans ?_
    exact Subtype.ext (congrArg (localClass _)
      (Cobordism.relabel_comp_symm (renumberCircle e he φ hD hD' B).symm
        (he.matching_eq hD hD' B).symm))

theorem renumberState_comp_edgeEntry (he : IsRenumbering e)
    (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (B B' : Finset (Fin D.numCrossings)) :
    (renumberState k he φ hD hD' B).hom ≫
        edgeEntry k hD' (B.map e.toEmbedding) (B'.map e.toEmbedding) =
      edgeEntry k hD B B' ≫ (renumberState k he φ hD hD' B').hom := by
  classical
  by_cases h : B ⋖ B'
  · obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
    have ha' : e a ∉ B.map e.toEmbedding := by simpa using ha
    have hmap : (insert a B).map e.toEmbedding = insert (e a) (B.map e.toEmbedding) :=
      Finset.map_insert _ _ _
    have h' : B.map e.toEmbedding ⋖ (insert a B).map e.toEmbedding :=
      hmap ▸ Finset.covBy_insert ha'
    rw [edgeEntry_eq hD h (Finset.insert_sdiff_cancel ha),
      edgeEntry_eq hD' h' (a := e a) (by rw [hmap, Finset.insert_sdiff_cancel ha'])]
    have hcob := Cobordism.relabel_comp_eq (renumberCircle e he φ hD hD' B)
      (he.matching_eq hD hD' B) (renumberCircle e he φ hD hD' (insert a B))
      (he.matching_eq hD hD' (insert a B)) (stateSaddle hD h) (stateSaddle hD' h')
      (he.sweepComponents_eq φ hD hD' (stateSaddle hD h) rfl)
    refine (smul_ofCobordism_comp _ _ _ _ _ _).trans
      (Eq.trans ?_ (smul_ofCobordism_comp _ _ _ _ _ _).symm)
    refine Subtype.ext ?_
    show (_ : k) • localClass (localRelations k) _ = (_ : k) • localClass (localRelations k) _
    refine (congrArg (fun f => (_ : k) • localClass (localRelations k) f) hcob).trans ?_
    rw [← pow_add, ← pow_add]
    congr 1
    refine neg_one_pow_congr ?_
    have := even_invertedPairs_insert e ha
    simp only [Nat.even_add] at this ⊢
    tauto
  · have h' : ¬ B.map e.toEmbedding ⋖ B'.map e.toEmbedding := fun h' => h <| by
      obtain ⟨c, hc, hB'⟩ := Finset.covBy_iff_exists_insert.1 h'
      obtain ⟨a, rfl⟩ := e.surjective c
      refine Finset.covBy_iff_exists_insert.2 ⟨a, by simpa using hc, ?_⟩
      apply Finset.map_injective e.toEmbedding
      rw [Finset.map_insert]
      exact hB'
    rw [edgeEntry_of_not_covBy h, edgeEntry_of_not_covBy h', Limits.comp_zero, Limits.zero_comp]

end UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

open UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {k : Type*} [CommRing k]

/-- A renumbering of the crossings that keeps their signs keeps the negative crossings. -/
theorem numNegative_eq_of_renumber (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c) : D'.numNegative = D.numNegative := by
  rw [numNegative, numNegative, ← Finset.card_map e.toEmbedding]
  congr 1
  ext c
  obtain ⟨c, rfl⟩ := e.surjective c
  simp [hsign]

/-- The states in a degree, renumbered. -/
def renumberLayer (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c) (r : ℤ) : D.Layer r ≃ D'.Layer r :=
  (Equiv.finsetCongr e).subtypeEquiv fun B => by
    simp [Equiv.finsetCongr_apply, numNegative_eq_of_renumber e hsign]

/-- A renumbering gives an isomorphism of the brackets, the signed renaming cylinder at each
state. -/
theorem exists_renumberIso {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (he : IsRenumbering (D := D.toUnorientedVirtualTangleDiagram)
      (D' := D'.toUnorientedVirtualTangleDiagram) e)
    (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
    (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c) (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    ∃ g : D.bracket k hD ≅ D'.bracket k hD',
      (∀ r (B : D.Layer r), g.hom.f r B (renumberLayer e hsign r B) =
        (renumberState k he φ hD hD' B.1).hom) ∧
      ∀ r (B : D.Layer r) B', B' ≠ renumberLayer e hsign r B → g.hom.f r B B' = 0 := by
  classical
  obtain ⟨g, hg, hg0⟩ := exists_bracketAlong_iso (k := k) hD' (renumberLayer e hsign)
  obtain ⟨g', hg', hg'0⟩ :
      ∃ g' : D.bracket k hD ≅ D'.bracketAlong k hD' (renumberLayer e hsign),
        (∀ r i, g'.hom.f r i i = (renumberState k he φ hD hD' i.1).hom) ∧
          ∀ r (i j : D.Layer r), i ≠ j → g'.hom.f r i j = 0 :=
    Mat_.exists_iso_of_iso (ι := fun r => D.Layer r)
      (fun r i => (⟨stateSmoothing hD i.1⟩ : UndottedCob k b))
      (fun r i => ⟨stateSmoothing hD' (renumberLayer e hsign r i).1⟩)
      (fun r i j => edgeEntry k hD i.1 j.1)
      (fun r i j => edgeEntry k hD' (renumberLayer e hsign r i).1
        (renumberLayer e hsign (r + 1) j).1)
      (fun r => Mat_.hom_ext _ _ fun i j => (Mat_.comp_apply _ _ i j).trans
        (sum_edgeEntry_comp hD (fun _ => Equiv.refl _) i j))
      (fun r => Mat_.hom_ext _ _ fun i j => (Mat_.comp_apply _ _ i j).trans
        (sum_edgeEntry_comp hD' (renumberLayer e hsign) (renumberLayer e hsign r i)
          (renumberLayer e hsign (r + 1 + 1) j)))
      (fun r i => renumberState k he φ hD hD' i.1)
      fun r i j => renumberState_comp_edgeEntry he φ hD hD' i.1 j.1
  refine ⟨g' ≪≫ g, fun r B => ?_, fun r B B' hB => ?_⟩
  · refine (entry_comp (g'.hom.f r) (g.hom.f r) B B _ fun z hz => hg'0 r B z hz.symm).trans ?_
    exact (congrArg₂ (· ≫ ·) (hg' r B) (hg r B)).trans (Category.comp_id _)
  · refine (entry_comp (g'.hom.f r) (g.hom.f r) B B _ fun z hz => hg'0 r B z hz.symm).trans ?_
    exact (congrArg (_ ≫ ·) (hg0 r B B' hB)).trans Limits.comp_zero

/-- The bracket does not depend on how the crossings are numbered. -/
theorem IsIso.nonempty_bracket_iso (h : D.IsIso D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    Nonempty (D.bracket k hD ≅ D'.bracket k hD') := by
  obtain ⟨hfree, -, e, hsign, hedge⟩ := h
  obtain ⟨g, -⟩ := exists_renumberIso (k := k) hedge (finCongr hfree) hsign hD hD'
  exact ⟨g⟩

end VirtualTangleDiagram

end Canon
