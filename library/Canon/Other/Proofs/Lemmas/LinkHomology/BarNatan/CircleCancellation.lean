import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleBlocks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.HomogeneousMatrix

/-!
# Cancelling a circle at one crossing

A code that has, at one crossing, one smoothing equal to the states of a second code and the other
equal to them with one further circle, joined by the saddle at a curve of the second code, has the
bracket of the second code up to a homotopy equivalence, of degree one if the circle is merged and
minus one if it is split off.
-/

namespace Canon

open BarNatan CategoryTheory

namespace VirtualTangleDiagram

open UnorientedVirtualTangleDiagram BarNatan.UndottedCob

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {σ : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
  {σ' : Finset (Fin D'.numCrossings)} {k : Type*} [CommRing k]

/-- Such a circle gives a retraction onto the states of the second code, which caps the circle
and includes by the split less its merge and birth. -/
theorem exists_retraction_of_merge (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hc : ∀ i, o i ≠ c) (hcσ : c ∉ σ)
    (hsplit : Function.Bijective fun x : (_ : Bool) × Finset O =>
      D.joinState o (bif x.1 then insert c σ else σ) x.2)
    (hwhole : Function.Bijective fun x : (_ : Unit) × Finset O => D'.joinState o' σ' x.2)
    (hdeg : (σ.card : ℤ) - D.numNegative = σ'.card - D'.numNegative)
    (M : LocalMatch D.toUnorientedVirtualTangleDiagram D.toUnorientedVirtualTangleDiagram o o
      σ (insert c σ) Unit)
    (N : LocalMatch D.toUnorientedVirtualTangleDiagram D'.toUnorientedVirtualTangleDiagram o o'
      (insert c σ) σ' Empty)
    (x₀ : D.Place)
    (hedge : ∀ B (h : D.joinState o σ B ⋖ D.joinState o (insert c σ) B),
      stateSaddle hD h = (M.relabel hD hD B).comp
      (Cobordism.mergeAt _ (stateAtom hD (D.joinState o (insert c σ) B) x₀))) :
    ∃ T : DeformationRetraction (edgeMatrix k hD) (edgeMatrix k hD'),
      T.f = ((stateSplitting (loc := fun a => bif a then insert c σ else σ) k hD hsplit).π false ≫
          Mat_.diagonal fun B => (M.iso (k := k) hD hD B).hom ≫ cap k _) ≫
        (matchedBlockIso k hD hD' N hwhole).hom ∧
      T.g = (matchedBlockIso k hD hD' N hwhole).inv ≫
        ((Mat_.diagonal fun B =>
            split k _ (stateAtom hD (D.joinState o (insert c σ) B) x₀) ≫ (M.iso hD hD B).inv) -
          (Mat_.diagonal fun B =>
              split k _ (stateAtom hD (D.joinState o (insert c σ) B) x₀) ≫ (M.iso hD hD B).inv) ≫
            blockEntry o k hD σ (insert c σ) ≫ M.cupBlock k hD (σ.filter fun l => l < c).card) ≫
          (stateSplitting (loc := fun a => bif a then insert c σ else σ) k hD hsplit).ι false ∧
      Mat_.SupportedIn D.stateDegree D'.stateDegree 0 T.f ∧
      Mat_.SupportedIn D'.stateDegree D.stateDegree 0 T.g ∧
      Mat_.SupportedIn D.stateDegree D.stateDegree (-1) T.h := by
  have hσ := M.outer
  have hτ := M.outer'
  let R := fun B => M.iso (k := k) hD hD B
  let x := fun B => stateAtom hD (D.joinState o (insert c σ) B) x₀
  let loc : Bool → Finset (Fin D.numCrossings) := fun a => bif a then insert c σ else σ
  let V := stateSplitting (loc := loc) k hD hsplit
  have hne : σ ≠ insert c σ := fun h => hcσ (h ▸ Finset.mem_insert_self c σ)
  let m := (σ.filter fun l => l < c).card
  let s : blockStates o k hD (insert c σ) ⟶ blockStates o k hD σ :=
    Mat_.diagonal fun B => split k _ (x B) ≫ (R B).inv
  let ε : blockStates o k hD σ ⟶ blockStates o k hD (insert c σ) :=
    Mat_.diagonal fun B => (R B).hom ≫ cap k _
  let η : blockStates o k hD (insert c σ) ⟶ blockStates o k hD σ :=
    M.cupBlock k hD m
  have hft : blockEntry o k hD σ (insert c σ) = Mat_.diagonal
      fun B => ((-1) ^ (B.card + m) : k) • ((R B).hom ≫ merge k _ (x B)) :=
    M.blockEntry_eq_merge hc hcσ hedge
  have hd : edgeMatrix k hD ≫ edgeMatrix k hD = 0 := edgeMatrix_comp_self hD
  have hmε : ε ≫ s ≫ blockEntry o k hD σ (insert c σ) ≫ η = Mat_.diagonal fun B =>
      (R B).hom ≫ (cap k _ ≫ split k _ (x B) ≫ merge k _ (x B) ≫ cup k _) ≫ (R B).inv := by
    rw [hft]
    simp only [s, ε, η, LocalMatch.cupBlock, Mat_.diagonal_comp_diagonal]
    refine congrArg Mat_.diagonal (funext fun B => ?_)
    simp [R, smul_smul, neg_one_pow_mul_self]
  let T : DeformationRetraction (edgeMatrix k hD) (blockEntry o k hD (insert c σ) (insert c σ)) :=
    DeformationRetraction.ofSplitEpi V (edgeMatrix k hD) (stateSplitting_total hD hsplit)
      (by
        rw [stateSplitting_entry]
        exact blockEntry_eq_zero hD hτ hσ hne.symm fun h =>
          not_le_of_gt h.lt (Finset.subset_insert c σ))
      (blockEntry o k hD (insert c σ) (insert c σ)) s ε η hd
      (by
        rw [stateSplitting_entry]
        exact blockEntry_comp_diagonal hτ hσ fun B i hi => by
          rw [← Category.assoc, show outerSaddle hD hτ B hi ≫ split k _ (x (insert i B)) = _
            from comp_split (isUndotted_stateSaddle hD _) (sameComponent_stateSaddle hD _ x₀),
            Category.assoc,
            M.addCircles_comp_iso_inv hD hi, Category.assoc])
      (by
        rw [stateSplitting_entry]
        exact blockEntry_comp_diagonal hσ hτ fun B i hi => by
          rw [← Category.assoc, M.outerSaddle_comp_iso hD hD hi, Category.assoc, Category.assoc]
          exact congrArg _ (addCircles_comp_cap (isUndotted_stateSaddle hD _)))
      (by
        rw [stateSplitting_entry, stateSplitting_entry]
        exact M.cupBlock_anticomm hD m)
      (by
        simp only [s, ε, Mat_.diagonal_comp_diagonal, Category.assoc, Iso.inv_hom_id_assoc,
          splitAt_capOff]
        exact Mat_.diagonal_id _)
      (by
        rw [stateSplitting_entry]
        show η ≫ blockEntry o k hD σ (insert c σ) = _
        rw [hft]
        exact M.cupBlock_comp_merge m x)
      (by
        simp only [η, ε, R, LocalMatch.cupBlock, Mat_.diagonal_comp_diagonal, Linear.smul_comp,
          Category.assoc, Iso.inv_hom_id_assoc, cupOn_capOff, smul_zero]
        exact Mat_.diagonal_zero)
      (by
        simp only [V, stateSplitting_entry]
        show ε ≫ s + blockEntry o k hD σ (insert c σ) ≫ η -
          ε ≫ s ≫ blockEntry o k hD σ (insert c σ) ≫ η = _
        rw [hmε, hft]
        simp only [s, ε, η, LocalMatch.cupBlock, Mat_.diagonal_comp_diagonal, Mat_.diagonal_add,
          Mat_.diagonal_sub]
        refine (congrArg Mat_.diagonal (funext fun B => ?_)).trans (Mat_.diagonal_id _)
        simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, neg_one_pow_mul_self,
          one_smul, Category.assoc]
        have key := congrArg (fun F => (R B).hom ≫ F ≫ (R B).inv)
          (circle_resolution (k := k) (stateSmoothing hD (D.joinState o (insert c σ) B)) (x B)
            (x B))
        simp only [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.add_comp,
          Preadditive.comp_add, Category.assoc, Category.id_comp, Iso.hom_inv_id] at key
        exact key)
  have hdegj : ∀ B, D.stateDegree (D.joinState o σ B) = D'.stateDegree (D'.joinState o' σ' B) :=
    fun B => by simp only [stateDegree, card_joinState hσ, card_joinState N.outer']; omega
  let dY : Finset O → ℤ := fun B => D'.stateDegree (D'.joinState o' σ' B)
  let dV : Bool → Finset O → ℤ := fun a B => D.stateDegree (D.joinState o (loc a) B)
  have hπ : ∀ a, Mat_.SupportedIn D.stateDegree (dV a) 0 (V.π a) :=
    supportedIn_stateSplitting_π hD hsplit D.stateDegree
  have hι : ∀ a, Mat_.SupportedIn (dV a) D.stateDegree 0 (V.ι a) :=
    supportedIn_stateSplitting_ι hD hsplit D.stateDegree
  have hft' : Mat_.SupportedIn (dV false) (dV true) 1 (blockEntry o k hD σ (insert c σ)) := by
    rw [hft]
    exact Mat_.supportedIn_diagonal _ fun B => by
      show D.stateDegree (D.joinState o _ B) = D.stateDegree (D.joinState o _ B) + _
      simp only [loc, cond_true, cond_false, stateDegree, card_joinState hτ, card_joinState hσ,
        Finset.card_insert_of_notMem hcσ]
      omega
  have hη' : Mat_.SupportedIn (dV true) (dV false) (-1) η :=
    Mat_.supportedIn_diagonal _ fun B => by
      show D.stateDegree (D.joinState o _ B) = D.stateDegree (D.joinState o _ B) + _
      simp only [loc, cond_true, cond_false, stateDegree, card_joinState hτ, card_joinState hσ,
        Finset.card_insert_of_notMem hcσ]
      omega
  have hs' : Mat_.SupportedIn dY (dV false) 0 s :=
    Mat_.supportedIn_diagonal _ fun B => (hdegj B).trans (add_zero _).symm
  have hf : Mat_.SupportedIn D.stateDegree dY 0 (V.π false ≫ ε) :=
    (hπ false).comp (deg' := dV false) (deg'' := dY)
      (Mat_.supportedIn_diagonal _ fun B => ((add_zero _).trans (hdegj B)).symm) (add_zero 0)
  have hg : Mat_.SupportedIn dY D.stateDegree 0
      ((s - s ≫ blockEntry o k hD σ (insert c σ) ≫ η) ≫ V.ι false) :=
    (hs'.sub (hs'.comp (hft'.comp hη' (k := 0) (by norm_num)) (add_zero 0))).comp
      (hι false) (add_zero 0)
  have hh : Mat_.SupportedIn D.stateDegree D.stateDegree (-1) (V.π true ≫ η ≫ V.ι false) :=
    (hπ true).comp (hη'.comp (hι false) (add_zero (-1))) (zero_add (-1))
  have hg' : Mat_.SupportedIn dY D.stateDegree 0 T.g := by
    show Mat_.SupportedIn dY D.stateDegree 0
      ((s - s ≫ V.entry (edgeMatrix k hD) false true ≫ η) ≫ V.ι false)
    rw [stateSplitting_entry]
    exact hg
  obtain ⟨h₁, h₂, h₃⟩ := supportedIn_matchedRetraction hD' N hwhole T hf hg' hh
  refine ⟨matchedRetraction hD' N hwhole T, rfl, ?_, h₁, h₂, h₃⟩
  refine congrArg ((matchedBlockIso k hD hD' N hwhole).inv ≫ ·) ?_
  show (s - s ≫ V.entry (edgeMatrix k hD) false true ≫ η) ≫ V.ι false = _
  rw [stateSplitting_entry]
  rfl

/-- A circle beside the `0`-smoothing at a crossing, merged by the edge there, cancels: the
equivalence caps the circle. -/
theorem exists_homotopyEquiv_of_merge (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hc : ∀ i, o i ≠ c) (hcσ : c ∉ σ)
    (hsplit : Function.Bijective fun x : (_ : Bool) × Finset O =>
      D.joinState o (bif x.1 then insert c σ else σ) x.2)
    (hwhole : Function.Bijective fun x : (_ : Unit) × Finset O => D'.joinState o' σ' x.2)
    (hdeg : (σ.card : ℤ) - D.numNegative = σ'.card - D'.numNegative)
    (M : LocalMatch D.toUnorientedVirtualTangleDiagram D.toUnorientedVirtualTangleDiagram o o
      σ (insert c σ) Unit)
    (N : LocalMatch D.toUnorientedVirtualTangleDiagram D'.toUnorientedVirtualTangleDiagram o o'
      (insert c σ) σ' Empty)
    (x₀ : D.Place)
    (hedge : ∀ B (h : D.joinState o σ B ⋖ D.joinState o (insert c σ) B),
      stateSaddle hD h = (M.relabel hD hD B).comp
      (Cobordism.mergeAt _ (stateAtom hD (D.joinState o (insert c σ) B) x₀))) :
    ∃ e : HomotopyEquiv (D.bracket k hD) (D'.bracket k hD'),
      IsHomogeneousMap 1 e.hom ∧ IsHomogeneousMap (-1) e.inv ∧
      ∀ r (i : D.Layer r) (j : D'.Layer r), e.hom.f r i j =
        (((stateSplitting (loc := fun a => bif a then insert c σ else σ) k hD hsplit).π false ≫
            Mat_.diagonal fun B => (M.iso (k := k) hD hD B).hom ≫ cap k _) ≫
          (matchedBlockIso k hD hD' N hwhole).hom) i.1 j.1 := by
  obtain ⟨T, hf, hg, h₁, h₂, h₃⟩ :=
    exists_retraction_of_merge (k := k) hD hD' hc hcσ hsplit hwhole hdeg M N x₀ hedge
  have hV := isHomogeneousMatrix_stateSplitting (k := k)
    (loc := fun a => bif a then insert c σ else σ) hD hsplit
  have hI := isHomogeneousMatrix_matchedBlockIso (k := k) hD hD' N hwhole
  have hR : ∀ B, (M.iso (k := k) hD hD B).hom ∈ homDegree k 0 _ _ ∧
      (M.iso (k := k) hD hD B).inv ∈ homDegree k 0 _ _ := fun B => relabelIso_mem_homDegree _ _
  have hε : IsHomogeneousMatrix 1 (Mat_.diagonal fun B =>
      (M.iso (k := k) hD hD B).hom ≫ cap k _) := diagonal_mem_homDegree fun B =>
    zero_add (1 : ℤ) ▸ comp_mem_homDegree (hR B).1 (cap_mem_homDegree _)
  have hs : IsHomogeneousMatrix (-1) (Mat_.diagonal fun B =>
      split k _ (stateAtom hD (D.joinState o (insert c σ) B) x₀) ≫
        (M.iso (k := k) hD hD B).inv) := diagonal_mem_homDegree fun B =>
    add_zero (-1 : ℤ) ▸ comp_mem_homDegree (split_mem_homDegree _ _) (hR B).2
  suffices IsHomogeneousMatrix 1 T.f ∧ IsHomogeneousMatrix (-1) T.g by
    obtain ⟨e, he, he', he₁, -⟩ :=
      exists_homotopyEquiv_of_retraction hD hD' T h₁ h₂ h₃ this.1 this.2
    exact ⟨e, he, he', fun r i j => by rw [he₁, hf]⟩
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact ((hV false).1.comp_eq (c := 1) hε).comp_eq hI.1
  · rw [hg]
    exact hI.2.comp_eq ((hs.sub (hs.comp_eq (c := -1) ((isHomogeneousMatrix_blockEntry hD _ _)
      |>.comp_eq (c := 0) (M.isHomogeneousMatrix_cupBlock hD _)))).comp_eq (c := -1) (hV false).2)

/-- Such a circle gives a retraction onto the states of the second code, which includes by the
birth of the circle and projects by the merge less the cap and its edge. -/
theorem exists_retraction_of_split (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hc : ∀ i, o i ≠ c) (hcσ : c ∉ σ)
    (hsplit : Function.Bijective fun x : (_ : Bool) × Finset O =>
      D.joinState o (bif x.1 then insert c σ else σ) x.2)
    (hwhole : Function.Bijective fun x : (_ : Unit) × Finset O => D'.joinState o' σ' x.2)
    (hdeg : (σ.card : ℤ) + 1 - D.numNegative = σ'.card - D'.numNegative)
    (M : LocalMatch D.toUnorientedVirtualTangleDiagram D.toUnorientedVirtualTangleDiagram o o
      (insert c σ) σ Unit)
    (N : LocalMatch D.toUnorientedVirtualTangleDiagram D'.toUnorientedVirtualTangleDiagram o o'
      σ σ' Empty)
    (x₀ : D.Place)
    (hedge : ∀ B (h : D.joinState o σ B ⋖ D.joinState o (insert c σ) B),
      (stateSaddle hD h).comp (M.relabel hD hD B) =
      Cobordism.splitAt _ (stateAtom hD (D.joinState o σ B) x₀)) :
    ∃ T : DeformationRetraction (edgeMatrix k hD) (edgeMatrix k hD'),
      T.f = ((stateSplitting (loc := fun a => bif a then insert c σ else σ) k hD hsplit).π true ≫
          ((Mat_.diagonal fun B =>
              (M.iso hD hD B).hom ≫ merge k _ (stateAtom hD (D.joinState o σ B) x₀)) -
            M.capBlock k hD (σ.filter fun l => l < c).card ≫ blockEntry o k hD σ (insert c σ) ≫
              Mat_.diagonal fun B =>
                (M.iso hD hD B).hom ≫ merge k _ (stateAtom hD (D.joinState o σ B) x₀))) ≫
        (matchedBlockIso k hD hD' N hwhole).hom ∧
      T.g = (matchedBlockIso k hD hD' N hwhole).inv ≫
        (Mat_.diagonal fun B => cup k _ ≫ (M.iso (k := k) hD hD B).inv) ≫
          (stateSplitting (loc := fun a => bif a then insert c σ else σ) k hD hsplit).ι true ∧
      Mat_.SupportedIn D.stateDegree D'.stateDegree 0 T.f ∧
      Mat_.SupportedIn D'.stateDegree D.stateDegree 0 T.g ∧
      Mat_.SupportedIn D.stateDegree D.stateDegree (-1) T.h := by
  have hσ := M.outer'
  have hτ := M.outer
  let R := fun B => M.iso (k := k) hD hD B
  let x := fun B => stateAtom hD (D.joinState o σ B) x₀
  let loc : Bool → Finset (Fin D.numCrossings) := fun a => bif a then insert c σ else σ
  let V := stateSplitting (loc := loc) k hD hsplit
  have hne : σ ≠ insert c σ := fun h => hcσ (h ▸ Finset.mem_insert_self c σ)
  let j := (σ.filter fun l => l < c).card
  let ε : blockStates o k hD (insert c σ) ⟶ blockStates o k hD σ := M.capBlock k hD j
  let m : blockStates o k hD (insert c σ) ⟶ blockStates o k hD σ :=
    Mat_.diagonal fun B => (R B).hom ≫ merge k _ (x B)
  let η : blockStates o k hD σ ⟶ blockStates o k hD (insert c σ) :=
    Mat_.diagonal fun B => cup k _ ≫ (R B).inv
  have hft : blockEntry o k hD σ (insert c σ) = Mat_.diagonal
      fun B => ((-1) ^ (B.card + j) : k) • (split k _ (x B) ≫ (R B).inv) :=
    M.blockEntry_eq_split hc hcσ hedge
  have hd : edgeMatrix k hD ≫ edgeMatrix k hD = 0 := edgeMatrix_comp_self hD
  let T : DeformationRetraction (edgeMatrix k hD) (blockEntry o k hD σ σ) :=
    DeformationRetraction.ofSplitMono V (edgeMatrix k hD) (stateSplitting_total hD hsplit)
      (by
        rw [stateSplitting_entry]
        exact blockEntry_eq_zero hD hτ hσ hne.symm fun h =>
          not_le_of_gt h.lt (Finset.subset_insert c σ))
      (blockEntry o k hD σ σ) ε m η hd
      (by
        rw [stateSplitting_entry]
        exact blockEntry_comp_diagonal hτ hσ fun B i hi => by
          rw [← Category.assoc, M.outerSaddle_comp_iso hD hD hi, Category.assoc, Category.assoc]
          exact congrArg _ (addCircles_comp_merge (isUndotted_stateSaddle hD _)
            (sameComponent_stateSaddle hD _ x₀)))
      (by
        rw [stateSplitting_entry]
        exact blockEntry_comp_diagonal hσ hτ fun B i hi => by
          rw [← Category.assoc, show outerSaddle hD hσ B hi ≫ cup k _ = _
            from comp_cup (isUndotted_stateSaddle hD _), Category.assoc,
            M.addCircles_comp_iso_inv hD hi, Category.assoc])
      (by
        rw [stateSplitting_entry, stateSplitting_entry]
        exact M.capBlock_anticomm hD j)
      (by
        rw [stateSplitting_entry]
        show blockEntry o k hD σ (insert c σ) ≫ ε = _
        rw [hft]
        exact M.split_comp_capBlock j x)
      (by
        simp only [η, m, Mat_.diagonal_comp_diagonal, Category.assoc, Iso.inv_hom_id_assoc,
          cupOn_mergeAt]
        exact Mat_.diagonal_id _)
      (by
        simp only [η, ε, R, LocalMatch.capBlock, Mat_.diagonal_comp_diagonal, Linear.comp_smul,
          Category.assoc, Iso.inv_hom_id_assoc, cupOn_capOff, smul_zero]
        exact Mat_.diagonal_zero)
      (by
        simp only [V, stateSplitting_entry]
        show ε ≫ blockEntry o k hD σ (insert c σ) + m ≫ η -
          ε ≫ blockEntry o k hD σ (insert c σ) ≫ m ≫ η = _
        rw [hft]
        simp only [ε, m, η, LocalMatch.capBlock, Mat_.diagonal_comp_diagonal, Mat_.diagonal_add,
          Mat_.diagonal_sub]
        refine (congrArg Mat_.diagonal (funext fun B => ?_)).trans (Mat_.diagonal_id _)
        simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, neg_one_pow_mul_self,
          one_smul, Category.assoc,
          Iso.inv_hom_id_assoc]
        have key := congrArg (fun F => (R B).hom ≫ F ≫ (R B).inv)
          (circle_resolution (k := k) (stateSmoothing hD (D.joinState o σ B)) (x B) (x B))
        simp only [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.add_comp,
          Preadditive.comp_add, Category.assoc, Category.id_comp, Iso.hom_inv_id] at key
        exact key)
  let dY : Finset O → ℤ := fun B => D'.stateDegree (D'.joinState o' σ' B)
  let dV : Bool → Finset O → ℤ := fun a B => D.stateDegree (D.joinState o (loc a) B)
  have hdegj : ∀ B, dV true B = dY B ∧ dV false B = dY B - 1 := fun B => by
    simp only [dV, dY, loc, cond_true, cond_false, stateDegree, card_joinState hτ,
      card_joinState hσ, card_joinState N.outer', Finset.card_insert_of_notMem hcσ]
    omega
  have hπ : ∀ a, Mat_.SupportedIn D.stateDegree (dV a) 0 (V.π a) :=
    supportedIn_stateSplitting_π hD hsplit D.stateDegree
  have hι : ∀ a, Mat_.SupportedIn (dV a) D.stateDegree 0 (V.ι a) :=
    supportedIn_stateSplitting_ι hD hsplit D.stateDegree
  have hft' : Mat_.SupportedIn (dV false) (dV true) 1 (blockEntry o k hD σ (insert c σ)) := by
    rw [hft]
    exact Mat_.supportedIn_diagonal _ fun B => by linarith [hdegj B]
  have hε' : Mat_.SupportedIn (dV true) (dV false) (-1) ε :=
    Mat_.supportedIn_diagonal _ fun B => by linarith [hdegj B]
  have hm' : Mat_.SupportedIn (dV true) dY 0 m :=
    Mat_.supportedIn_diagonal _ fun B => by linarith [hdegj B]
  have hm₀ : Mat_.SupportedIn (M := blockStates o k hD (insert c σ)) (dV true) dY 0
      (m - ε ≫ blockEntry o k hD σ (insert c σ) ≫ m) :=
    hm'.sub (hε'.comp (hft'.comp hm' (add_zero 1)) (by norm_num))
  have hf : Mat_.SupportedIn D.stateDegree dY 0
      (V.π true ≫ (m - ε ≫ blockEntry o k hD σ (insert c σ) ≫ m)) :=
    (hπ true).comp hm₀ (add_zero 0)
  have hg : Mat_.SupportedIn dY D.stateDegree 0 (η ≫ V.ι true) :=
    Mat_.SupportedIn.comp (deg' := dV true)
      (Mat_.supportedIn_diagonal _ fun B => by linarith [hdegj B]) (hι true) (add_zero 0)
  have hh : Mat_.SupportedIn D.stateDegree D.stateDegree (-1) (V.π true ≫ ε ≫ V.ι false) :=
    (hπ true).comp (hε'.comp (hι false) (add_zero (-1))) (zero_add (-1))
  have hf' : Mat_.SupportedIn D.stateDegree dY 0 T.f := by
    show Mat_.SupportedIn D.stateDegree dY 0
      (V.π true ≫ (m - ε ≫ V.entry (edgeMatrix k hD) false true ≫ m))
    rw [stateSplitting_entry]
    exact hf
  obtain ⟨h₁, h₂, h₃⟩ := supportedIn_matchedRetraction hD' N hwhole T hf' hg hh
  refine ⟨matchedRetraction hD' N hwhole T, ?_, rfl, h₁, h₂, h₃⟩
  refine congrArg (· ≫ (matchedBlockIso k hD hD' N hwhole).hom) ?_
  show V.π true ≫ (m - ε ≫ V.entry (edgeMatrix k hD) false true ≫ m) = _
  rw [stateSplitting_entry]
  rfl

/-- A circle beside the `1`-smoothing at a crossing, split off by the edge there, cancels: the
inverse gives birth to the circle and is split exactly. -/
theorem exists_homotopyEquiv_of_split (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hc : ∀ i, o i ≠ c) (hcσ : c ∉ σ)
    (hsplit : Function.Bijective fun x : (_ : Bool) × Finset O =>
      D.joinState o (bif x.1 then insert c σ else σ) x.2)
    (hwhole : Function.Bijective fun x : (_ : Unit) × Finset O => D'.joinState o' σ' x.2)
    (hdeg : (σ.card : ℤ) + 1 - D.numNegative = σ'.card - D'.numNegative)
    (M : LocalMatch D.toUnorientedVirtualTangleDiagram D.toUnorientedVirtualTangleDiagram o o
      (insert c σ) σ Unit)
    (N : LocalMatch D.toUnorientedVirtualTangleDiagram D'.toUnorientedVirtualTangleDiagram o o'
      σ σ' Empty)
    (x₀ : D.Place)
    (hedge : ∀ B (h : D.joinState o σ B ⋖ D.joinState o (insert c σ) B),
      (stateSaddle hD h).comp (M.relabel hD hD B) =
      Cobordism.splitAt _ (stateAtom hD (D.joinState o σ B) x₀)) :
    ∃ e : HomotopyEquiv (D.bracket k hD) (D'.bracket k hD'),
      IsHomogeneousMap (-1) e.hom ∧ IsHomogeneousMap 1 e.inv ∧
      (∀ r (i : D'.Layer r) (j : D.Layer r), e.inv.f r i j =
        ((matchedBlockIso k hD hD' N hwhole).inv ≫
          (Mat_.diagonal fun B => cup k _ ≫ (M.iso (k := k) hD hD B).inv) ≫
            (stateSplitting (loc := fun a => bif a then insert c σ else σ) k hD hsplit).ι true)
              i.1 j.1) ∧
      e.inv ≫ e.hom = 𝟙 _ := by
  obtain ⟨T, hf, hg, h₁, h₂, h₃⟩ :=
    exists_retraction_of_split (k := k) hD hD' hc hcσ hsplit hwhole hdeg M N x₀ hedge
  have hV := isHomogeneousMatrix_stateSplitting (k := k)
    (loc := fun a => bif a then insert c σ else σ) hD hsplit
  have hI := isHomogeneousMatrix_matchedBlockIso (k := k) hD hD' N hwhole
  have hR : ∀ B, (M.iso (k := k) hD hD B).hom ∈ homDegree k 0 _ _ ∧
      (M.iso (k := k) hD hD B).inv ∈ homDegree k 0 _ _ := fun B => relabelIso_mem_homDegree _ _
  have hη : IsHomogeneousMatrix 1 (Mat_.diagonal fun B =>
      cup k _ ≫ (M.iso (k := k) hD hD B).inv) := diagonal_mem_homDegree fun B =>
    add_zero (1 : ℤ) ▸ comp_mem_homDegree (cup_mem_homDegree _) (hR B).2
  have hm : IsHomogeneousMatrix (-1) (Mat_.diagonal fun B =>
      (M.iso (k := k) hD hD B).hom ≫ merge k _ (stateAtom hD (D.joinState o σ B) x₀)) :=
    diagonal_mem_homDegree fun B =>
      zero_add (-1 : ℤ) ▸ comp_mem_homDegree (hR B).1 (merge_mem_homDegree _ _)
  suffices IsHomogeneousMatrix (-1) T.f ∧ IsHomogeneousMatrix 1 T.g by
    obtain ⟨e, he, he', -, he₂, he₃⟩ := exists_homotopyEquiv_of_retraction hD hD' T h₁ h₂ h₃
      this.1 (show IsHomogeneousMatrix (- -1) T.g from (neg_neg (1 : ℤ)).symm ▸ this.2)
    exact ⟨e, he, by rwa [neg_neg] at he', fun r i j => by rw [he₂, hg], he₃⟩
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact ((hV true).1.comp_eq (c := -1) (hm.sub ((M.isHomogeneousMatrix_capBlock hD _).comp_eq
      ((isHomogeneousMatrix_blockEntry hD _ _).comp_eq (c := -2) hm)))).comp_eq hI.1
  · rw [hg]
    exact hI.2.comp_eq (hη.comp_eq (c := 1) (hV true).2)

end VirtualTangleDiagram

end Canon
