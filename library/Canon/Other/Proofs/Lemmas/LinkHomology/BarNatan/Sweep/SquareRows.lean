import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.CorrectedRetraction
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TriangleInvariance

/-!
# The rows of the cancellation of the square of a triangle

The projection to the middle state of the square is the identity on that state and, on the state
with the small circle, the death of the circle followed by a saddle, negated; its homotopy and the
edges between blocks of different states at the corners keep the outer state.

## Main results

* `IsTriangleMove.ι_comp_squareProjection`: the rows of the projection;
* `IsTriangleMove.squareHomotopy_comp_layerEntry_apply_eq_zero`: the homotopy followed by the edges
  to the other layer keeps the outer states;
* `VirtualTangleDiagram.exists_filtered_projection`: the projection onto a common retract that
  these rows determine.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan CategoryTheory

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {k : Type*} [CommRing k]

/-- Edges between blocks of two local states keep the outer state. -/
theorem blockEntry_apply_of_ne (hD : D.IsPlanar) {σ τ : Finset (Fin D.numCrossings)}
    (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ) (hne : σ ≠ τ) {B B' : Finset O} (h : B ≠ B') :
    blockEntry o k hD σ τ B B' = 0 := by
  rw [blockEntry, edgeEntry_of_not_covBy fun hc => h (covBy_joinState_local hσ hτ hne hc).1,
    smul_zero]

namespace IsTriangleMove

open Triangle

variable {D' : UnorientedVirtualTangleDiagram b} {o' : O ↪ Fin D'.numCrossings}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4} {F : D.Place ≃ D'.Place}
  {ρ : Fin D.numCrossings ≃ Fin D'.numCrossings} {ε : Bool}
  (hm : IsTriangleMove ε o o' v base v' base' F ρ) (hD : D.IsPlanar)

include hm

omit [Fintype O] [LinearOrder O] in
/-- Opening the first corner of the square. -/
theorem covBy_first : triangleState v base false (false, false) ⋖
      triangleState v base false (true, false) ∧
    triangleState v base false (true, false) \ triangleState v base false (false, false) =
      {v 0} :=
  covBy_triangleState (by decide) (by simp [hm.mem_iff]) (by simp [hm.mem_iff])

/-- The death of the small circle and the saddle, from the state with the circle to the middle
one. -/
def collapseCircle (k : Type*) [CommRing k] (B : Finset O) :
    (⟨stateSmoothing hD (D.joinState o (triangleState v base false (false, true)) B)⟩ :
      UndottedCob k b) ⟶
      ⟨stateSmoothing hD (D.joinState o (triangleState v base false (true, false)) B)⟩ :=
  ((hm.isCuts.2.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).iso hD hD B).hom ≫
    UndottedCob.cap k _ ≫ localSaddle k hD (hm.not_mem _ _) hm.covBy_first.1 B

/-- The rows of the projection to the middle state, when the third corner comes last in the
order. -/
theorem ι_comp_squareProjection
    (hord : ∀ l ∈ triangleState v base false (false, false), v 0 < l ∧ v 1 < l) :
    (layerStates o k hD (triangleState v base false)).ι (true, false) ≫ hm.squareProjection hD k =
        𝟙 _ ∧
      (layerStates o k hD (triangleState v base false)).ι (false, true) ≫
          hm.squareProjection hD k = -Mat_.diagonal (hm.collapseCircle hD k) ∧
      ∀ q : Bool × Bool, q.1 = q.2 →
        (layerStates o k hD (triangleState v base false)).ι q ≫ hm.squareProjection hD k = 0 := by
  have hne : ∀ {q q' : Bool × Bool}, q ≠ q' →
      (layerStates o k hD (triangleState v base false)).ι q ≫
        (layerStates o k hD (triangleState v base false)).π q' = 0 := fun h =>
    Limits.Bicone.ι_comp_π_of_ne h
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · rw [squareProjection, Preadditive.comp_sub, Limits.bicone_ι_π_self,
      reassoc_of% hne (q := (true, false)) (q' := (false, true)) (by decide), Limits.zero_comp,
      sub_zero]
  · rw [squareProjection, Preadditive.comp_sub, hne (by decide), zero_sub]
    simp only [Limits.bicone_ι_π_self_assoc]
    refine congrArg Neg.neg ?_
    rw [blockEntry_covBy hD (hm.not_mem _ _) (hm.not_mem _ _) hm.covBy_first.1 hm.covBy_first.2,
      LocalMatch.capBlock, Mat_.diagonal_comp_diagonal]
    refine congrArg Mat_.diagonal (funext fun B => ?_)
    rw [Finset.filter_eq_empty_iff.2 fun l hl => (hord l hl).2.not_gt,
      Finset.filter_eq_empty_iff.2 fun l hl => (hord l hl).1.not_gt]
    simp [collapseCircle, Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add]
  · rw [squareProjection, Preadditive.comp_sub, hne (by obtain ⟨_ | _, _ | _⟩ := q <;> simp_all),
      reassoc_of% hne (q := q) (q' := (false, true))
        (by obtain ⟨_ | _, _ | _⟩ := q <;> simp_all),
      Limits.zero_comp, sub_zero]

/-- The edges into a block of the other layer keep the outer state. -/
theorem ι_comp_layerEntry_comp_apply_eq_zero {N : Mat_ (UndottedCob k b)}
    (G : (layerStates o k hD (triangleState v base true)).pt ⟶ N) {B : Finset O} {C : N.ι}
    (hG : ∀ a, ((layerStates o k hD (triangleState v base true)).ι a ≫ G) B C = 0)
    (q : Bool × Bool) :
    ((layerStates o k hD (triangleState v base false)).ι q ≫
        layerEntry o k hD (triangleState v base false) (triangleState v base true) ≫ G) B C =
      0 := by
  rw [← Category.assoc, Limits.Bicone.eq_sum_comp_ι (b := layerStates o k hD
    (triangleState v base true)) (Mat_.sigmaBicone_total _) (_ ≫ layerEntry o k hD _ _),
    Preadditive.sum_comp]
  refine (Mat_.sum_apply (M := blockStates o k hD (triangleState v base false q)) (N := N)
    _ _ B C).trans (Finset.sum_eq_zero fun a _ => ?_)
  simp only [Category.assoc]
  rw [← Category.assoc (layerEntry o k hD _ _), ← Category.assoc, ι_layerEntry_π]
  refine (Mat_.comp_apply_of_unique_left _ _ B fun B' hB' => ?_).trans ?_
  · refine blockEntry_apply_of_ne hD (hm.not_mem _ _) (hm.not_mem _ _) (fun e => ?_) hB'.symm
    have h := (hm.mem_iff (i := false) (q := q)).2.2
    rw [e, hm.mem_iff.2.2] at h
    revert h
    cases decide ((base 2 : ℕ) % 2 = 0) <;> simp
  · exact (congrArg (_ ≫ ·) (hG a)).trans Limits.comp_zero

/-- The homotopy of the square followed by the edges into the other layer keeps the outer
state. -/
theorem squareHomotopy_comp_layerEntry_apply_eq_zero {N : Mat_ (UndottedCob k b)}
    (G : (layerStates o k hD (triangleState v base true)).pt ⟶ N) {B : Finset O} {C : N.ι}
    (hG : ∀ a, ((layerStates o k hD (triangleState v base true)).ι a ≫ G) B C = 0)
    (q : Bool × Bool) :
    ((layerStates o k hD (triangleState v base false)).ι q ≫ hm.squareHomotopy hD k ≫
        layerEntry o k hD (triangleState v base false) (triangleState v base true) ≫ G) B C =
      0 := by
  have key := hm.ι_comp_layerEntry_comp_apply_eq_zero hD G hG
  rw [squareHomotopy, Preadditive.add_comp, Preadditive.comp_add]
  refine (Mat_.add_apply (M := blockStates o k hD (triangleState v base false q)) (N := N)
    _ _ B C).trans ?_
  have hz : ∀ (r a : Bool × Bool)
      (φ : ∀ B, (⟨stateSmoothing hD (D.joinState o (triangleState v base false r) B)⟩ :
        UndottedCob k b) ⟶ ⟨stateSmoothing hD (D.joinState o (triangleState v base false a) B)⟩),
      ((layerStates o k hD (triangleState v base false)).ι q ≫
        ((layerStates o k hD (triangleState v base false)).π r ≫ Mat_.diagonal φ ≫
          (layerStates o k hD (triangleState v base false)).ι a) ≫
            layerEntry o k hD (triangleState v base false) (triangleState v base true) ≫ G) B C =
        0 := by
    intro r a φ
    by_cases h : q = r
    · subst h
      simp only [Category.assoc, Limits.bicone_ι_π_self_assoc]
      exact (Mat_.diagonal_comp φ _ B C).trans ((congrArg (φ B ≫ ·) (key a)).trans
        Limits.comp_zero)
    · simp only [Category.assoc]
      rw [reassoc_of% Limits.Bicone.ι_comp_π_of_ne (b := layerStates o k hD
        (triangleState v base false)) h, Limits.zero_comp]
      rfl
  exact (congrArg₂ (· + ·) (hz _ _ _) (hz _ _ _)).trans (add_zero _)

end IsTriangleMove

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.VirtualTangleDiagram

open UnorientedVirtualTangleDiagram BarNatan CategoryTheory

variable {b : ℕ} {D : VirtualTangleDiagram b} {D' : UnorientedVirtualTangleDiagram b}
  {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {F : D.toUnorientedVirtualTangleDiagram.Place ≃ D'.Place}
  {ρ : Fin D.numCrossings ≃ Fin D'.numCrossings} {ε : Bool} {k : Type*} [CommRing k]

/-- Where the third corner is closed by the `0`-smoothing, a projection of degree zero onto a
retract given by the rows at the kept layer and at the middle state: it sends the states of that
layer by their rows and, up to the part that raises the third corner, those of the square by the
projection of the square followed by the row of the middle state. -/
theorem exists_filtered_projection
    (hm : IsTriangleMove (D := D.toUnorientedVirtualTangleDiagram) ε o o' v base v' base' F ρ)
    (hD : D.IsPlanar) (h2 : (base 2 : ℕ) % 2 = 0) {Z : Mat_ (UndottedCob k b)} {dZ : Z ⟶ Z}
    {deg : Z.ι → ℤ} (R : DeformationRetraction (edgeMatrix k hD) dZ)
    (hRs : Mat_.SupportedIn D.stateDegree deg 0 R.f) (hRh : IsHomogeneousMatrix 0 R.f)
    {X : (layerStates o k hD (triangleState v base true)).pt ⟶ Z}
    {Y : blockStates o k hD (triangleState v base false (true, false)) ⟶ Z}
    (hX : X ≫ R.g = (layeredSplitting (L := fun j => triangleState v base j) k hD
      (hm.bijective_triangleState (Equiv.refl Bool))).ι true)
    (hY : Y ≫ R.g = hm.squareInclusion hD k ≫
      (layeredSplitting (L := fun j => triangleState v base j) k hD
        (hm.bijective_triangleState (Equiv.refl Bool))).ι false)
    {P : Z ⟶ (layerStates o k hD (triangleState v base true)).pt}
    {Q : Z ⟶ blockStates o k hD (triangleState v base false (true, false))}
    (hPQ : P ≫ X + Q ≫ Y = 𝟙 Z) :
    ∃ p : allStates k hD ⟶ Z,
      edgeMatrix k hD ≫ p = p ≫ dZ ∧ R.g ≫ p = 𝟙 Z ∧
      Mat_.SupportedIn D.stateDegree deg 0 p ∧ IsHomogeneousMatrix 0 p ∧
      (∀ q, ((layerStates o k hD (triangleState v base true)).ι q ≫
          (layeredSplitting (L := fun j => triangleState v base j) k hD
            (hm.bijective_triangleState (Equiv.refl Bool))).ι true :
          blockStates o k hD (triangleState v base true q) ⟶ allStates k hD) ≫ p =
        (layerStates o k hD (triangleState v base true)).ι q ≫ X) ∧
      ∀ (N : Mat_ (UndottedCob k b)) (g : Z ⟶ N) (q : Bool × Bool) (B : Finset O) (C : N.ι),
        (∀ a, ((layerStates o k hD (triangleState v base true)).ι a ≫ X ≫ g) B C = 0) →
        (((layerStates o k hD (triangleState v base false)).ι q ≫
          (layeredSplitting (L := fun j => triangleState v base j) k hD
            (hm.bijective_triangleState (Equiv.refl Bool))).ι false :
          blockStates o k hD (triangleState v base false q) ⟶ allStates k hD) ≫ p ≫ g) B C =
          ((layerStates o k hD (triangleState v base false)).ι q ≫ hm.squareProjection hD k ≫
            Y ≫ g) B C := by
  let L : Bool → Bool × Bool → Finset (Fin D.numCrossings) := fun j => triangleState v base j
  have hbij := hm.bijective_triangleState (Equiv.refl Bool)
  let B₀ := layeredSplitting (L := L) k hD hbij
  have hb : ∀ i j, B₀.entry (edgeMatrix k hD) i j = layerEntry o k hD (L i) (L j) :=
    layeredSplitting_entry (L := L) hD hbij
  have hz : B₀.entry (edgeMatrix k hD) true false = 0 :=
    (hb _ _).trans (hm.layerEntry_eq_zero hD (i := true) (by simp [h2]))
  have ht := layeredSplitting_total (L := L) hD hbij (k := k)
  obtain ⟨T, ⟨hg, hf, hh⟩, -, -, hT, -, -, hh₁⟩ := hm.exists_square_retraction (k := k) hD
    (B₀.entry (edgeMatrix k hD) false false)
    (Limits.Bicone.entry_self_comp_self ht hz (edgeMatrix_comp_self hD) false) (hb _ _)
  obtain ⟨p, hc, hgp, hp₁, hp₀, hp⟩ := DeformationRetraction.exists_corrected_projection B₀
    (edgeMatrix k hD) ht hz (edgeMatrix_comp_self hD) T R hX (by rw [hg]; exact hY) hPQ
  have hsupp := supportedIn_layeredSplitting (k := k) (L := L) hD hbij D.stateDegree false
  have hhom := isHomogeneousMatrix_layeredSplitting (k := k) (L := L) hD hbij false
  refine ⟨p, hc, hgp, ?_, ?_,
    fun q => (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hp₁), fun N g q B C hC => ?_⟩
  · have hh' : Mat_.SupportedIn D.stateDegree D.stateDegree (-1)
        (B₀.π false ≫ T.h ≫ B₀.ι false) :=
      hsupp.1.comp ((hT D.numNegative).supported_h.comp hsupp.2 (add_zero (-1))) (zero_add (-1))
    rw [hp]
    exact hRs.sub ((((supportedIn_edgeMatrix hD _).comp hh' (add_neg_cancel 1)).add
      (hh'.comp (supportedIn_edgeMatrix hD _) (neg_add_cancel 1))).comp hRs (add_zero 0))
  · have hh' : IsHomogeneousMatrix 1 (B₀.π false ≫ T.h ≫ B₀.ι false) :=
      hhom.1.comp_eq (c := 1) (hh₁.comp_eq (c := 1) hhom.2)
    rw [hp]
    exact hRh.sub ((((isHomogeneousMatrix_edgeMatrix hD).comp_eq (c := 0) hh').add
      (hh'.comp_eq (c := 0) (isHomogeneousMatrix_edgeMatrix hD))).comp_eq (c := 0) hRh)
  · have e : (layerStates o k hD (L false)).ι q ≫ B₀.ι false ≫ p ≫ g =
        (layerStates o k hD (L false)).ι q ≫ hm.squareProjection hD k ≫ Y ≫ g -
          (layerStates o k hD (L false)).ι q ≫ hm.squareHomotopy hD k ≫
            layerEntry o k hD (L false) (L true) ≫ X ≫ g := by
      rw [reassoc_of% hp₀, hf, hh, hb]
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
    refine (congrFun (congrFun ((Category.assoc _ _ _).trans e) B) C).trans ?_
    refine Eq.trans (congrArg (_ - ·)
      (hm.squareHomotopy_comp_layerEntry_apply_eq_zero hD (X ≫ g) hC q)) (sub_zero _)

end Canon.VirtualTangleDiagram
