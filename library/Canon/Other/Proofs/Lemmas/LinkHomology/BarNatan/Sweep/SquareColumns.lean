import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SquareRows

/-!
# The columns of the cancellation of the square of a triangle

The inclusion of the middle state of the square is the identity on that state and, into the state
with the small circle, a saddle followed by the birth of the circle. Where the third corner is
closed by the `1`-smoothing, the inclusion of a common retract can be corrected so that these
columns determine it.

## Main results

* `IsTriangleMove.squareInclusion_comp_π`: the columns of the inclusion;
* `VirtualTangleDiagram.exists_filtered_inclusion`: the inclusion of a common retract that they
  determine.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram.IsTriangleMove

open BarNatan CategoryTheory Triangle

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4} {F : D.Place ≃ D'.Place}
  {ρ : Fin D.numCrossings ≃ Fin D'.numCrossings} {ε : Bool} {k : Type*} [CommRing k]
  (hm : IsTriangleMove ε o o' v base v' base' F ρ) (hD : D.IsPlanar)

include hm

omit [Fintype O] [LinearOrder O] in
/-- Opening the second corner of the middle state. -/
theorem covBy_second : triangleState v base false (true, false) ⋖
      triangleState v base false (true, true) ∧
    triangleState v base false (true, true) \ triangleState v base false (true, false) = {v 1} :=
  covBy_triangleState (by decide) (by simp [hm.mem_iff]) (by simp [hm.mem_iff])

/-- The saddle and the birth of the small circle, from the middle state to the one with the
circle. -/
def birthCircle (k : Type*) [CommRing k] (B : Finset O) :
    (⟨stateSmoothing hD (D.joinState o (triangleState v base false (true, false)) B)⟩ :
      UndottedCob k b) ⟶
      ⟨stateSmoothing hD (D.joinState o (triangleState v base false (false, true)) B)⟩ :=
  localSaddle k hD (hm.not_mem _ _) hm.covBy_second.1 B ≫ UndottedCob.cup k _ ≫
    ((hm.isCuts.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).iso hD hD B).inv

/-- The columns of the inclusion of the middle state, when the third corner comes last in the
order. -/
theorem squareInclusion_comp_π
    (hord : ∀ l ∈ triangleState v base false (false, false), v 0 < l ∧ v 1 < l) :
    hm.squareInclusion hD k ≫ (layerStates o k hD (triangleState v base false)).π (true, false) =
        𝟙 _ ∧
      hm.squareInclusion hD k ≫
          (layerStates o k hD (triangleState v base false)).π (false, true) =
        Mat_.diagonal (hm.birthCircle hD k) ∧
      ∀ q : Bool × Bool, q.1 = q.2 →
        hm.squareInclusion hD k ≫ (layerStates o k hD (triangleState v base false)).π q = 0 := by
  have hne : ∀ {q q' : Bool × Bool}, q ≠ q' →
      (layerStates o k hD (triangleState v base false)).ι q ≫
        (layerStates o k hD (triangleState v base false)).π q' = 0 := fun h =>
    Limits.Bicone.ι_comp_π_of_ne h
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · rw [squareInclusion, Preadditive.sub_comp, Limits.bicone_ι_π_self, Category.assoc,
      Category.assoc, hne (q := (false, true)) (q' := (true, false)) (by decide),
      Limits.comp_zero, Limits.comp_zero, sub_zero]
  · rw [squareInclusion, Preadditive.sub_comp, hne (by decide), zero_sub, Category.assoc,
      Category.assoc, Limits.bicone_ι_π_self, Category.comp_id,
      blockEntry_covBy hD (hm.not_mem _ _) (hm.not_mem _ _) hm.covBy_second.1 hm.covBy_second.2,
      LocalMatch.cupBlock, Mat_.diagonal_comp_diagonal]
    have hodd : Odd (((triangleState v base false (true, false)).filter fun l => l < v 1).card +
        ((triangleState v base false (false, true)).filter fun l => l < v 0).card) := by
      have hs := hm.triangleState_eq_squareState
      have e₁ : triangleState v base false (true, false) =
          insert (v 0) (triangleState v base false (false, false)) := congrFun hs (true, false)
      have e₂ : triangleState v base false (false, true) =
          insert (v 1) (triangleState v base false (false, false)) := congrFun hs (false, true)
      rw [e₁, e₂, Finset.filter_insert, Finset.filter_insert,
        Finset.filter_eq_empty_iff.2 fun l hl => (hord l hl).1.not_gt,
        Finset.filter_eq_empty_iff.2 fun l hl => (hord l hl).2.not_gt]
      rcases lt_or_gt_of_ne (v.injective.ne (by decide : (0 : Fin 3) ≠ 1)) with h | h <;>
        simp [h, h.not_gt]
    refine neg_eq_iff_add_eq_zero.2 ((Mat_.diagonal_add _ _).trans
      ((congrArg Mat_.diagonal (funext fun B => ?_)).trans Mat_.diagonal_zero))
    simp only [birthCircle, Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add]
    rw [Odd.neg_one_pow, neg_one_smul, neg_add_cancel]
    rw [Nat.odd_iff] at hodd ⊢
    omega
  · rw [squareInclusion, Preadditive.sub_comp, hne (by obtain ⟨_ | _, _ | _⟩ := q <;> simp_all),
      Category.assoc, Category.assoc, hne (q := (false, true)) (q' := q)
        (by obtain ⟨_ | _, _ | _⟩ := q <;> simp_all),
      Limits.comp_zero, Limits.comp_zero, sub_zero]

/-- The edges out of a block of the other layer keep the outer state. -/
theorem comp_layerEntry_comp_π_apply_eq_zero {N : Mat_ (UndottedCob k b)}
    (G : N ⟶ (layerStates o k hD (triangleState v base true)).pt) {A : N.ι} {B : Finset O}
    (hG : ∀ a, (G ≫ (layerStates o k hD (triangleState v base true)).π a) A B = 0)
    (q : Bool × Bool) :
    (G ≫ layerEntry o k hD (triangleState v base true) (triangleState v base false) ≫
      (layerStates o k hD (triangleState v base false)).π q) A B = 0 := by
  rw [Limits.Bicone.eq_sum_comp_ι (b := layerStates o k hD (triangleState v base true))
    (Mat_.sigmaBicone_total _) G, Preadditive.sum_comp]
  refine (Mat_.sum_apply (M := N) (N := blockStates o k hD (triangleState v base false q))
    _ _ A B).trans (Finset.sum_eq_zero fun a _ => ?_)
  rw [Category.assoc, ι_layerEntry_π]
  refine (Mat_.comp_apply_of_unique_right _ _ B fun B' hB' => ?_).trans ?_
  · refine blockEntry_apply_of_ne hD (hm.not_mem _ _) (hm.not_mem _ _) (fun e => ?_) hB'
    have h := (hm.mem_iff (i := true) (q := a)).2.2
    rw [e, hm.mem_iff.2.2] at h
    revert h
    cases decide ((base 2 : ℕ) % 2 = 0) <;> simp
  · exact (congrArg (· ≫ _) (hG a)).trans Limits.zero_comp

/-- The homotopy of the square keeps the outer state. -/
theorem comp_squareHomotopy_comp_π_apply_eq_zero {N : Mat_ (UndottedCob k b)}
    (G : N ⟶ (layerStates o k hD (triangleState v base false)).pt) {A : N.ι} {B : Finset O}
    (hG : ∀ a, (G ≫ (layerStates o k hD (triangleState v base false)).π a) A B = 0)
    (q : Bool × Bool) :
    (G ≫ hm.squareHomotopy hD k ≫ (layerStates o k hD (triangleState v base false)).π q) A B =
      0 := by
  rw [squareHomotopy, Preadditive.add_comp, Preadditive.comp_add]
  refine (Mat_.add_apply (M := N) (N := blockStates o k hD (triangleState v base false q))
    _ _ A B).trans ?_
  have hz : ∀ (r a : Bool × Bool)
      (φ : ∀ B, (⟨stateSmoothing hD (D.joinState o (triangleState v base false r) B)⟩ :
        UndottedCob k b) ⟶ ⟨stateSmoothing hD (D.joinState o (triangleState v base false a) B)⟩),
      (G ≫ ((layerStates o k hD (triangleState v base false)).π r ≫ Mat_.diagonal φ ≫
        (layerStates o k hD (triangleState v base false)).ι a) ≫
          (layerStates o k hD (triangleState v base false)).π q) A B = 0 := by
    intro r a φ
    by_cases h : a = q
    · subst h
      simp only [Category.assoc, Limits.bicone_ι_π_self, Category.comp_id]
      rw [← Category.assoc]
      exact (Mat_.comp_diagonal φ _ A B).trans
        ((congrArg (· ≫ φ B) (hG r)).trans Limits.zero_comp)
    · simp only [Category.assoc]
      rw [Limits.Bicone.ι_comp_π_of_ne (b := layerStates o k hD (triangleState v base false)) h]
      simp only [Limits.comp_zero]
      rfl
  exact (congrArg₂ (· + ·) (hz _ _ _) (hz _ _ _)).trans (add_zero _)

end Canon.UnorientedVirtualTangleDiagram.IsTriangleMove

namespace Canon.VirtualTangleDiagram

open UnorientedVirtualTangleDiagram BarNatan CategoryTheory

variable {b : ℕ} {D : VirtualTangleDiagram b} {D' : UnorientedVirtualTangleDiagram b}
  {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {F : D.toUnorientedVirtualTangleDiagram.Place ≃ D'.Place}
  {ρ : Fin D.numCrossings ≃ Fin D'.numCrossings} {ε : Bool} {k : Type*} [CommRing k]

/-- Where the third corner is closed by the `1`-smoothing, an inclusion of degree zero of a
retract given by the columns at the kept layer and at the middle state: into the states of that
layer it is given by their columns and, up to the part that raises the third corner, into those of
the square by the column of the middle state followed by the inclusion of the square. -/
theorem exists_filtered_inclusion
    (hm : IsTriangleMove (D := D.toUnorientedVirtualTangleDiagram) ε o o' v base v' base' F ρ)
    (hD : D.IsPlanar) (h2 : (base 2 : ℕ) % 2 = 1) {Z : Mat_ (UndottedCob k b)} {dZ : Z ⟶ Z}
    {deg : Z.ι → ℤ} (R : DeformationRetraction (edgeMatrix k hD) dZ)
    (hRs : Mat_.SupportedIn deg D.stateDegree 0 R.g) (hRh : IsHomogeneousMatrix 0 R.g)
    {X : Z ⟶ (layerStates o k hD (triangleState v base true)).pt}
    {Y : Z ⟶ blockStates o k hD (triangleState v base false (true, false))}
    (hX : R.f ≫ X = (layeredSplitting
      (L := fun j => triangleState v base (Equiv.swap false true j)) k hD
      (hm.bijective_triangleState (Equiv.swap false true))).π false)
    (hY : R.f ≫ Y = (layeredSplitting
      (L := fun j => triangleState v base (Equiv.swap false true j)) k hD
        (hm.bijective_triangleState (Equiv.swap false true))).π true ≫ hm.squareProjection hD k)
    {P : (layerStates o k hD (triangleState v base true)).pt ⟶ Z}
    {Q : blockStates o k hD (triangleState v base false (true, false)) ⟶ Z}
    (hPQ : X ≫ P + Y ≫ Q = 𝟙 Z) :
    ∃ i : Z ⟶ allStates k hD,
      dZ ≫ i = i ≫ edgeMatrix k hD ∧ i ≫ R.f = 𝟙 Z ∧
      Mat_.SupportedIn deg D.stateDegree 0 i ∧ IsHomogeneousMatrix 0 i ∧
      i ≫ (layeredSplitting (L := fun j => triangleState v base (Equiv.swap false true j)) k hD
        (hm.bijective_triangleState (Equiv.swap false true))).π false = X ∧
      ∀ (N : Mat_ (UndottedCob k b)) (g : N ⟶ Z) (q : Bool × Bool) (A : N.ι) (B : Finset O),
        (∀ a, (g ≫ X ≫ (layerStates o k hD (triangleState v base true)).π a) A B = 0) →
        (g ≫ i ≫ (layeredSplitting (L := fun j => triangleState v base (Equiv.swap false true j))
            k hD (hm.bijective_triangleState (Equiv.swap false true))).π true ≫
          (layerStates o k hD (triangleState v base false)).π q :
            N ⟶ blockStates o k hD (triangleState v base false q)) A B =
          (g ≫ Y ≫ hm.squareInclusion hD k ≫
            (layerStates o k hD (triangleState v base false)).π q) A B := by
  let L : Bool → Bool × Bool → Finset (Fin D.numCrossings) := fun j =>
    triangleState v base (Equiv.swap false true j)
  have hbij := hm.bijective_triangleState (Equiv.swap false true)
  let B₀ := layeredSplitting (L := L) k hD hbij
  have hb : ∀ i j, B₀.entry (edgeMatrix k hD) i j = layerEntry o k hD (L i) (L j) :=
    layeredSplitting_entry (L := L) hD hbij
  have hz : B₀.entry (edgeMatrix k hD) true false = 0 :=
    (hb _ _).trans (hm.layerEntry_eq_zero hD (i := false) (by simp [h2]))
  have ht := layeredSplitting_total (L := L) hD hbij (k := k)
  obtain ⟨T, ⟨hg, hf, hh⟩, -, -, hT, -, -, hh₁⟩ := hm.exists_square_retraction (k := k) hD
    (B₀.entry (edgeMatrix k hD) true true)
    (Limits.Bicone.entry_self_comp_self ht hz (edgeMatrix_comp_self hD) true) (hb _ _)
  obtain ⟨i, hc, hif, hi₁, hi₀, hi⟩ := DeformationRetraction.exists_corrected_inclusion B₀
    (edgeMatrix k hD) ht hz (edgeMatrix_comp_self hD) T R hX (by rw [hf]; exact hY) hPQ
  have hsupp := supportedIn_layeredSplitting (k := k) (L := L) hD hbij D.stateDegree true
  have hhom := isHomogeneousMatrix_layeredSplitting (k := k) (L := L) hD hbij true
  refine ⟨i, hc, hif, ?_, ?_, hi₁, fun N g q A B hC => ?_⟩
  · have hh' : Mat_.SupportedIn D.stateDegree D.stateDegree (-1)
        (B₀.π true ≫ T.h ≫ B₀.ι true) :=
      hsupp.1.comp ((hT D.numNegative).supported_h.comp hsupp.2 (add_zero (-1))) (zero_add (-1))
    rw [hi]
    exact hRs.sub (hRs.comp (((supportedIn_edgeMatrix hD _).comp hh' (add_neg_cancel 1)).add
      (hh'.comp (supportedIn_edgeMatrix hD _) (neg_add_cancel 1))) (add_zero 0))
  · have hh' : IsHomogeneousMatrix 1 (B₀.π true ≫ T.h ≫ B₀.ι true) :=
      hhom.1.comp_eq (c := 1) (hh₁.comp_eq (c := 1) hhom.2)
    rw [hi]
    exact hRh.sub (hRh.comp_eq (c := 0) (((isHomogeneousMatrix_edgeMatrix hD).comp_eq (c := 0)
      hh').add (hh'.comp_eq (c := 0) (isHomogeneousMatrix_edgeMatrix hD))))
  · have e : g ≫ i ≫ B₀.π true ≫ (layerStates o k hD (L true)).π q =
        g ≫ Y ≫ hm.squareInclusion hD k ≫ (layerStates o k hD (L true)).π q -
          (g ≫ X ≫ layerEntry o k hD (L false) (L true)) ≫ hm.squareHomotopy hD k ≫
            (layerStates o k hD (L true)).π q := by
      rw [reassoc_of% hi₀, hg, hh, hb]
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
      have gen : ∀ {U V W W' W'' : Mat_ (UndottedCob k b)} (g : U ⟶ V) (x : V ⟶ W) (e : W ⟶ W')
          (h : W' ⟶ W'') {Q : Mat_ (UndottedCob k b)} (π : W'' ⟶ Q),
          g ≫ (x ≫ e ≫ h) ≫ π = g ≫ (x ≫ e) ≫ h ≫ π := fun g x e h _ π => by
        simp only [Category.assoc]
      exact congrArg₂ (· - ·) (congrArg (g ≫ ·) (Category.assoc _ _ _)) (gen _ _ _ _ _)
    refine (congrFun (congrFun e A) B).trans ?_
    refine Eq.trans (congrArg (_ - ·)
      (hm.comp_squareHomotopy_comp_π_apply_eq_zero hD _ (fun a => ?_) q)) (sub_zero _)
    refine (congrFun (congrFun ?_ A) B).trans
      (hm.comp_layerEntry_comp_π_apply_eq_zero hD (g ≫ X) (fun a => ?_) a)
    · have gen : ∀ {U V W W' Q : Mat_ (UndottedCob k b)} (g : U ⟶ V) (x : V ⟶ W) (e : W ⟶ W')
          (π : W' ⟶ Q), (g ≫ x ≫ e) ≫ π = (g ≫ x) ≫ e ≫ π := fun g x e π => by
        simp only [Category.assoc]
      exact gen _ _ _ _
    · exact (congrFun (congrFun (Category.assoc _ _ _) A) B).trans (hC a)

end Canon.VirtualTangleDiagram
