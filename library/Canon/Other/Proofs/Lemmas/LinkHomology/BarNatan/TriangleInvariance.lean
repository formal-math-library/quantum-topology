import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BlockMatrix
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.HomogeneousMatrix
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TriangleEdges

/-!
# The bracket does not see a slid triangle

All states are split into the two layers by the smoothing of the third corner, so the bracket is
a cone. Cancelling the square in the layer with the small circle retracts it, for a triangle and
for the slid one, onto one cone: the middle state and the other layer.
-/

namespace Canon

open BarNatan CategoryTheory

namespace UnorientedVirtualTangleDiagram

/-- Restricting a map out of two summands given by its rows to one of them leaves that row. -/
theorem ι_comp_rows {C : Type*} [Category C] [Preadditive C] {G : Bool → C}
    (W : Limits.Bicone G) {X : C} (a : G false ⟶ X) (c : G true ⟶ X) :
    W.ι false ≫ (W.π false ≫ a + W.π true ≫ c) = a ∧
      W.ι true ≫ (W.π false ≫ a + W.π true ≫ c) = c := by
  constructor <;>
    simp [reassoc_of% Limits.Bicone.ι_comp_π_of_ne (b := W) (show true ≠ false by decide),
      reassoc_of% Limits.Bicone.ι_comp_π_of_ne (b := W) (show false ≠ true by decide)]

/-- Projecting a map into two summands given by its columns to one of them leaves that column. -/
theorem columns_comp_π {C : Type*} [Category C] [Preadditive C] {G : Bool → C}
    (W : Limits.Bicone G) {X Y Z : C} (x : X ⟶ Y) (y : X ⟶ Z) (a : Y ⟶ G false)
    (c : Z ⟶ G true) :
    (x ≫ a ≫ W.ι false + y ≫ c ≫ W.ι true) ≫ W.π false = x ≫ a ∧
      (x ≫ a ≫ W.ι false + y ≫ c ≫ W.ι true) ≫ W.π true = y ≫ c := by
  constructor <;>
    simp [Limits.Bicone.ι_comp_π_of_ne (b := W) (show true ≠ false by decide),
      Limits.Bicone.ι_comp_π_of_ne (b := W) (show false ≠ true by decide)]

section Layers

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  (o : O ↪ Fin D.numCrossings) {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
  [DecidableEq κ'] (k : Type*) [CommRing k] (hD : D.IsPlanar)
  (loc : κ → Finset (Fin D.numCrossings)) (loc' : κ' → Finset (Fin D.numCrossings))

/-- Some blocks side by side. -/
noncomputable abbrev layerStates : Limits.Bicone fun a => blockStates o k hD (loc a) :=
  Mat_.sigmaBicone fun a => blockStates o k hD (loc a)

/-- The edges between two lists of blocks. -/
noncomputable def layerEntry :
    (layerStates o k hD loc).pt ⟶ (layerStates o k hD loc').pt :=
  fun x y => blockEntry o k hD (loc x.1) (loc' y.1) x.2 y.2

theorem ι_layerEntry_π (a : κ) (a' : κ') :
    (layerStates o k hD loc).ι a ≫ layerEntry o k hD loc loc' ≫ (layerStates o k hD loc').π a' =
      blockEntry o k hD (loc a) (loc' a') :=
  Mat_.hom_ext _ _ fun B B' =>
    Mat_.sigmaBicone_ι_comp_π_apply _ _ (layerEntry o k hD loc loc') a a' B B'

variable {o k} {L : Bool → κ → Finset (Fin D.numCrossings)}
  (h : Function.Bijective fun x : (_ : Bool) × (_ : κ) × Finset O =>
    D.joinState o (L x.1 x.2.1) x.2.2)

variable (k) in
/-- All states as the sum of two lists of blocks. -/
noncomputable def layeredSplitting :
    Limits.Bicone fun j => (layerStates o k hD (L j)).pt :=
  Mat_.splitting (allStates k hD) (Equiv.ofBijective _ h)
    (fun j x => (⟨stateSmoothing hD (D.joinState o (L j x.1) x.2)⟩ : UndottedCob k b))
    fun x => negOnePowIso _ (blockSign o (L x.1 x.2.1) x.2.2)

theorem layeredSplitting_total :
    ∑ j, (layeredSplitting k hD h).π j ≫ (layeredSplitting k hD h).ι j =
      𝟙 (layeredSplitting k hD h).pt :=
  Mat_.splitting_total _ _ _ _

theorem layeredSplitting_entry (j j' : Bool) :
    (layeredSplitting k hD h).entry (edgeMatrix k hD) j j' = layerEntry o k hD (L j) (L j') := by
  refine Mat_.hom_ext _ _ fun x y => (Mat_.splitting_entry _ _ _ _ _ _ _ _ _).trans ?_
  simp [layerEntry, blockEntry, edgeMatrix, smul_smul, ← pow_add, add_comm]

theorem supportedIn_layeredSplitting (deg : Finset (Fin D.numCrossings) → ℤ) (j : Bool) :
    Mat_.SupportedIn deg (fun x : (_ : κ) × Finset O => deg (D.joinState o (L j x.1) x.2)) 0
        ((layeredSplitting k hD h).π j) ∧
      Mat_.SupportedIn (fun x : (_ : κ) × Finset O => deg (D.joinState o (L j x.1) x.2)) deg 0
        ((layeredSplitting k hD h).ι j) :=
  ⟨Mat_.supportedIn_splitting_π (deg := deg)
      (deg' := fun j (x : (_ : κ) × Finset O) => deg (D.joinState o (L j x.1) x.2))
      (allStates k hD) _ _ _ j
      fun _ => (add_zero _).symm,
    Mat_.supportedIn_splitting_ι (deg := deg)
      (deg' := fun j (x : (_ : κ) × Finset O) => deg (D.joinState o (L j x.1) x.2))
      (allStates k hD) _ _ _ j
      fun _ => (add_zero _).symm⟩

omit [LinearOrder O] in
theorem supportedIn_layerStates (deg : Finset (Fin D.numCrossings) → ℤ) (a : κ) :
    Mat_.SupportedIn (fun x : (_ : κ) × Finset O => deg (D.joinState o (loc x.1) x.2))
        (fun B => deg (D.joinState o (loc a) B)) 0 ((layerStates o k hD loc).π a) ∧
      Mat_.SupportedIn (fun B => deg (D.joinState o (loc a) B))
        (fun x : (_ : κ) × Finset O => deg (D.joinState o (loc x.1) x.2)) 0
        ((layerStates o k hD loc).ι a) :=
  Mat_.supportedIn_sigmaBicone (fun a => blockStates o k hD (loc a))
    (fun a B => deg (D.joinState o (loc a) B)) a

end Layers

section Degree

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O]
  {o : O ↪ Fin D.numCrossings} {κ : Type} [Fintype κ] [DecidableEq κ] {k : Type*} [CommRing k]

/-- Projecting to a list of blocks and including it have degree zero. -/
theorem isHomogeneousMatrix_layeredSplitting [LinearOrder O] (hD : D.IsPlanar)
    {L : Bool → κ → Finset (Fin D.numCrossings)}
    (h : Function.Bijective fun x : (_ : Bool) × (_ : κ) × Finset O =>
      D.joinState o (L x.1 x.2.1) x.2.2) (j : Bool) :
    IsHomogeneousMatrix 0 ((layeredSplitting k hD h).π j) ∧
      IsHomogeneousMatrix 0 ((layeredSplitting k hD h).ι j) := by
  unfold layeredSplitting
  refine isHomogeneousMatrix_splitting (allStates k hD) (Equiv.ofBijective _ h)
    (fun j x => (⟨stateSmoothing hD (D.joinState o (L j x.1) x.2)⟩ : UndottedCob k b))
    (fun x => negOnePowIso _ (blockSign o (L x.1 x.2.1) x.2.2)) (fun x => ⟨?_, ?_⟩) j
  · rw [negOnePowIso_hom]
    exact Submodule.smul_mem _ _ (UndottedCob.id_mem_homDegree _)
  · rw [negOnePowIso_inv]
    exact Submodule.smul_mem _ _ (UndottedCob.id_mem_homDegree _)

end Degree

namespace IsTriangleMove

open Triangle

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4} {F : D.Place ≃ D'.Place}
  {ρ : Fin D.numCrossings ≃ Fin D'.numCrossings} {ε : Bool} {k : Type*} [CommRing k]
  (hm : IsTriangleMove ε o o' v base v' base' F ρ)

include hm

omit [Fintype O] [LinearOrder O] in
theorem mem_of_not_outer {L : Finset (Fin D.numCrossings)} (hL : ∀ i, o i ∉ L) {x}
    (hx : x ∈ L) : ∃ j, v j = x := by
  by_contra h
  obtain ⟨i, rfl⟩ := (hm.slide.frame.exists_outer_iff x).2 fun hx' => h (by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hx'
    exact ⟨j, rfl⟩)
  exact hL i hx

omit [Fintype O] [LinearOrder O] in
/-- The states split by the smoothing of the third corner and those of the others. -/
theorem bijective_triangleState (f : Bool ≃ Bool) :
    Function.Bijective fun x : (_ : Bool) × (_ : Bool × Bool) × Finset O =>
      D.joinState o (triangleState v base (f x.1) x.2.1) x.2.2 := by
  refine (UnorientedVirtualTangleDiagram.bijective_joinState (o := o)
    (loc := fun z : Bool × Bool × Bool => triangleState v base (f z.1) z.2)
    (fun _ => hm.not_mem _ _) (fun z z' h => ?_) fun L hL => ?_).comp
    (f := fun x : (_ : Bool) × (_ : Bool × Bool) × Finset O =>
      (⟨(x.1, x.2.1), x.2.2⟩ : (_ : Bool × Bool × Bool) × Finset O))
    ⟨fun x y h => by
      obtain ⟨i, q, B⟩ := x
      obtain ⟨i', q', B'⟩ := y
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rfl, fun ⟨⟨i, q⟩, B⟩ => ⟨⟨i, q, B⟩, rfl⟩⟩
  · have h₂ := (hm.mem_iff (i := f z.1) (q := z.2)).2.2
    rw [show triangleState v base (f z.1) z.2 = triangleState v base (f z'.1) z'.2 from h,
      hm.mem_iff.2.2] at h₂
    have e : f z.1 = f z'.1 := by
      revert h₂
      cases f z.1 <;> cases f z'.1 <;> cases decide ((base 2 : ℕ) % 2 = 0) <;> simp
    refine Prod.ext (f.injective e) ?_
    dsimp only at h
    rw [e] at h
    exact hm.triangleState_inj h
  · refine ⟨(f.symm (if v 2 ∈ L then decide ((base 2 : ℕ) % 2 = 0)
      else !decide ((base 2 : ℕ) % 2 = 0)), decide (v 0 ∈ L), decide (v 1 ∈ L)),
      Finset.ext fun x => ?_⟩
    by_cases hx : ∃ j, v j = x
    · obtain ⟨j, rfl⟩ := hx
      obtain ⟨h₀, h₁, h₂⟩ := hm.mem_iff (q := (decide (v 0 ∈ L), decide (v 1 ∈ L)))
        (i := if v 2 ∈ L then decide ((base 2 : ℕ) % 2 = 0)
          else !decide ((base 2 : ℕ) % 2 = 0))
      simp only [Equiv.apply_symm_apply]
      obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
      · rw [h₀]; simp
      · rw [h₁]; simp
      · rw [h₂]
        by_cases h : v 2 ∈ L <;> simp [h]
    · refine iff_of_false (fun h => hx ?_) fun h => hx (hm.mem_of_not_outer hL h)
      obtain ⟨j, -, e⟩ := Finset.mem_map.1 h
      exact ⟨j, e⟩

omit [Fintype O] [LinearOrder O] in
theorem triangleState_eq_squareState :
    (triangleState v base false : Bool × Bool → _) =
      squareState (triangleState v base false (false, false)) (v 1) (v 0) := by
  funext q
  ext x
  have h₀ := fun q => (hm.mem_iff (i := false) (q := q)).1
  have h₁ := fun q => (hm.mem_iff (i := false) (q := q)).2.1
  have h₂ := fun q => (hm.mem_iff (i := false) (q := q)).2.2
  by_cases hx : ∃ j, v j = x
  · obtain ⟨j, rfl⟩ := hx
    obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j <;>
      rcases q with ⟨_ | _, _ | _⟩ <;> simp [squareState, h₀, h₁, h₂]
  · have hn : ∀ q, x ∉ triangleState v base false q := fun q h => hx (by
      obtain ⟨j, -, e⟩ := Finset.mem_map.1 h
      exact ⟨j, e⟩)
    have hne : ∀ j, x ≠ v j := fun j e => hx ⟨j, e.symm⟩
    rcases q with ⟨_ | _, _ | _⟩ <;> simp [squareState, hn, hne]

omit [Fintype O] [LinearOrder O] in
theorem card_triangleState (i : Bool) (q : Bool × Bool) :
    (triangleState v' base' i q).card = (triangleState v base i q).card := by
  simp only [triangleState, Finset.card_map]
  congr 1
  ext j
  obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j <;>
    simp [hm.first.1, hm.first.2, hm.second.1, hm.second.2, hm.third]

variable (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- No edge leaves the layer in which the third corner is smoothed to `1` for the other one. -/
theorem layerEntry_eq_zero {i : Bool} (hi : i = decide ((base 2 : ℕ) % 2 = 0)) :
    layerEntry o k hD (triangleState v base i) (triangleState v base (!i)) = 0 := by
  refine Mat_.hom_ext _ _ fun x y => ?_
  have hz : blockEntry o k hD (triangleState v base i x.1) (triangleState v base (!i) y.1) = 0 := by
    have hmem : v 2 ∈ triangleState v base i x.1 := hm.mem_iff.2.2.2 hi
    have hnot : v 2 ∉ triangleState v base (!i) y.1 := fun h => by
      have h' := hm.mem_iff.2.2.1 h
      subst hi
      simp at h'
    exact blockEntry_eq_zero hD (hm.not_mem _ _) (hm.not_mem _ _) (fun e => hnot (e ▸ hmem))
      fun hc => hnot (hc.le hmem)
  exact congrFun (congrFun hz x.2) y.2

/-- The inclusion of the middle state after cancelling the square, among all states of its
layer: the state itself less the saddle followed by the birth of the small circle. -/
noncomputable def squareInclusion (k : Type*) [CommRing k] :
    blockStates o k hD (triangleState v base false (true, false)) ⟶
      (layerStates o k hD (triangleState v base false)).pt :=
  (layerStates o k hD (triangleState v base false)).ι (true, false) -
    blockEntry o k hD (triangleState v base false (true, false))
        (triangleState v base false (true, true)) ≫
      (hm.isCuts.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).cupBlock k hD
          ((triangleState v base false (false, true)).filter fun l => l < v 0).card ≫
        (layerStates o k hD (triangleState v base false)).ι (false, true)

/-- The projection to the middle state after cancelling the square: the state itself less the
death of the small circle followed by the saddle. -/
noncomputable def squareProjection (k : Type*) [CommRing k] :
    (layerStates o k hD (triangleState v base false)).pt ⟶
      blockStates o k hD (triangleState v base false (true, false)) :=
  (layerStates o k hD (triangleState v base false)).π (true, false) -
    (layerStates o k hD (triangleState v base false)).π (false, true) ≫
      (hm.isCuts.2.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).capBlock k hD
          ((triangleState v base false (false, false)).filter fun l => l < v 1).card ≫
        blockEntry o k hD (triangleState v base false (false, false))
          (triangleState v base false (true, false))

/-- The homotopy that cancels the square: the death and the birth of the small circle. -/
noncomputable def squareHomotopy (k : Type*) [CommRing k] :
    (layerStates o k hD (triangleState v base false)).pt ⟶
      (layerStates o k hD (triangleState v base false)).pt :=
  (layerStates o k hD (triangleState v base false)).π (false, true) ≫
      (hm.isCuts.2.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).capBlock k hD
          ((triangleState v base false (false, false)).filter fun l => l < v 1).card ≫
        (layerStates o k hD (triangleState v base false)).ι (false, false) +
    (layerStates o k hD (triangleState v base false)).π (true, true) ≫
      (hm.isCuts.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).cupBlock k hD
          ((triangleState v base false (false, true)).filter fun l => l < v 0).card ≫
        (layerStates o k hD (triangleState v base false)).ι (false, true)

/-- The square retracts onto its middle state. -/
theorem exists_square_retraction (dd : (layerStates o k hD (triangleState v base false)).pt ⟶ _)
    (hdd : dd ≫ dd = 0) (hdd' : dd = layerEntry o k hD _ _) :
    ∃ T : DeformationRetraction dd (blockEntry o k hD (triangleState v base false (true, false))
        (triangleState v base false (true, false))),
      (T.g = hm.squareInclusion hD k ∧ T.f = hm.squareProjection hD k ∧
        T.h = hm.squareHomotopy hD k) ∧
      (∀ q, T.g ≫ layerEntry o k hD (triangleState v base false) (triangleState v base true) ≫
          (layerStates o k hD (triangleState v base true)).π q = hm.intoLayer hD k q) ∧
      (∀ q, (layerStates o k hD (triangleState v base true)).ι q ≫
          layerEntry o k hD (triangleState v base true) (triangleState v base false) ≫ T.f =
            hm.fromLayer hD k q) ∧
      (∀ p : ℤ, Mat_.IsHomogeneous
        (fun x : (_ : Bool × Bool) × Finset O =>
          ((D.joinState o (triangleState v base false x.1) x.2).card : ℤ) - p)
        (fun B => ((D.joinState o (triangleState v base false (true, false)) B).card : ℤ) - p)
        T) ∧
      IsHomogeneousMatrix 0 T.f ∧ IsHomogeneousMatrix 0 T.g ∧ IsHomogeneousMatrix 1 T.h := by
  subst hdd'
  let V := layerStates o k hD (triangleState v base false)
  have hne : ∀ i j : Fin 3, i ≠ j → v i ≠ v j := fun i j h e => h (v.injective e)
  have hout : ∀ j a, o a ≠ v j := fun j a e =>
    (hm.slide.frame.exists_outer_iff _).1 ⟨a, e⟩ (Finset.mem_map_of_mem v (Finset.mem_univ j))
  obtain ⟨T, hf, hg, hh⟩ := exists_retraction_of_isCut (hm.triangleState_eq_squareState)
    (hne 1 0 (by decide)) (by simp [hm.mem_iff]) (by simp [hm.mem_iff])
    (fun a i => hm.not_mem false a i) (hout 1) (hout 0) hm.isCuts.2.1 hm.isCuts.1 V
    (layerEntry o k hD _ _) (Mat_.sigmaBicone_total _) hdd (ι_layerEntry_π o k hD _ _)
  have hV := isHomogeneousMatrix_sigmaBicone
    (fun a => blockStates o k hD (triangleState v base false a))
  have hcap := (hm.isCuts.2.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _))
    |>.isHomogeneousMatrix_capBlock (k := k) hD
      ((triangleState v base false (false, false)).filter fun l => l < v 1).card
  have hcup := (hm.isCuts.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _))
    |>.isHomogeneousMatrix_cupBlock (k := k) hD
      ((triangleState v base false (false, true)).filter fun l => l < v 0).card
  have hbl := fun a a' => isHomogeneousMatrix_blockEntry (o := o) (k := k) hD
    (triangleState v base false a) (triangleState v base false a')
  refine ⟨T, ⟨hg, hf, hh⟩, fun q => ?_, fun q => ?_, fun p => ?_, ?_, ?_, ?_⟩
  · rw [hg, Preadditive.sub_comp, intoLayer]
    simp only [Category.assoc, V, ι_layerEntry_π]
  · rw [hf, Preadditive.comp_sub, Preadditive.comp_sub, fromLayer]
    simp only [V, ι_layerEntry_π]
    rw [← ι_layerEntry_π o k hD (triangleState v base true) (triangleState v base false) q
      (false, true)]
    simp only [Category.assoc]
  · have hπ := fun a => (supportedIn_layerStates (o := o) (k := k) hD (triangleState v base false)
      (fun S => (S.card : ℤ) - p) a).1
    have hι := fun a => (supportedIn_layerStates (o := o) (k := k) hD (triangleState v base false)
      (fun S => (S.card : ℤ) - p) a).2
    have hbE := fun a a' => supportedIn_blockEntry (o := o) (k := k) hD
      (triangleState v base false a) (triangleState v base false a') p
    have hcard : ∀ a, ∀ B, ((D.joinState o (triangleState v base false a) B).card : ℤ) =
        B.card + (squareState (triangleState v base false (false, false)) (v 1) (v 0) a).card :=
      fun a B => by
        rw [card_joinState (hm.not_mem _ _), ← hm.triangleState_eq_squareState, Nat.cast_add]
    have hc : v 1 ∉ triangleState v base false (false, false) := by simp [hm.mem_iff]
    have hd : v 0 ∉ triangleState v base false (false, false) := by simp [hm.mem_iff]
    have hε : Mat_.SupportedIn
        (fun B => ((D.joinState o (triangleState v base false (false, true)) B).card : ℤ) - p)
        (fun B => ((D.joinState o (triangleState v base false (false, false)) B).card : ℤ) - p) (-1)
        ((hm.isCuts.2.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).capBlock k hD
          ((triangleState v base false (false, false)).filter fun l => l < v 1).card) :=
      Mat_.supportedIn_diagonal _ fun B => by
        rw [hcard, hcard]
        simp [squareState, hc]
        omega
    have hη : Mat_.SupportedIn
        (fun B => ((D.joinState o (triangleState v base false (true, true)) B).card : ℤ) - p)
        (fun B => ((D.joinState o (triangleState v base false (false, true)) B).card : ℤ) - p) (-1)
        ((hm.isCuts.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).cupBlock k hD
          ((triangleState v base false (false, true)).filter fun l => l < v 0).card) :=
      Mat_.supportedIn_diagonal _ fun B => by
        rw [hcard, hcard]
        simp [squareState, hc, hd, hne 0 1 (by decide)]
        omega
    constructor
    · rw [hf]
      exact (hπ _).sub ((hπ _).comp (hε.comp (hbE _ _) (neg_add_cancel 1)) (add_zero 0))
    · rw [hg]
      exact (hι _).sub ((hbE _ _).comp (hη.comp (hι _) (add_zero (-1))) (add_neg_cancel 1))
    · rw [hh]
      exact ((hπ _).comp (hε.comp (hι _) (add_zero (-1))) (zero_add (-1))).add
        ((hπ _).comp (hη.comp (hι _) (add_zero (-1))) (zero_add (-1)))
  · rw [hf]
    exact (hV _).1.sub ((hV _).1.comp_eq (hcap.comp_eq (c := 0) (hbl _ _)))
  · rw [hg]
    exact (hV _).2.sub ((hbl _ _).comp_eq (hcup.comp_eq (c := 1) (hV _).2))
  · rw [hh]
    exact ((hV _).1.comp_eq (hcap.comp_eq (c := 1) (hV _).2)).add
      ((hV _).1.comp_eq (hcup.comp_eq (c := 1) (hV _).2))

/-- The exchange of the layers. -/
noncomputable def layersIso (k : Type*) [CommRing k] :
    (layerStates o k hD (triangleState v base true)).pt ≅
      (layerStates o' k hD' (triangleState v' base' true)).pt :=
  Limits.Bicone.isoOfEquiv (Mat_.sigmaBicone_total _) (Mat_.sigmaBicone_total _)
    (Equiv.prodComm Bool Bool) fun q => hm.layerIso hD hD' k q

/-- The exchange of the layers has degree zero. -/
theorem isHomogeneousMatrix_layersIso :
    IsHomogeneousMatrix 0 (hm.layersIso hD hD' k).hom ∧
      IsHomogeneousMatrix 0 (hm.layersIso hD hD' k).inv := by
  have hl := isHomogeneousMatrix_sigmaBicone
    (fun a => blockStates o k hD (triangleState v base true a))
  have hl' := isHomogeneousMatrix_sigmaBicone
    (fun a => blockStates o' k hD' (triangleState v' base' true a))
  have hs : ∀ q, IsHomogeneousMatrix 0 (hm.layerIso hD hD' k q).hom ∧
      IsHomogeneousMatrix 0 (hm.layerIso hD hD' k q).inv := fun q =>
    (hm.layerEquiv q).localMatch.isHomogeneousMatrix_signedIso hD hD' _
  exact ⟨IsHomogeneousMatrix.sum (d := 0) Finset.univ fun q _ =>
      (hl q).1.comp_eq (c := 0) ((hs q).1.comp_eq (c := 0) (hl' _).2),
    IsHomogeneousMatrix.sum (d := 0) Finset.univ fun q _ =>
      (hl' _).1.comp_eq (c := 0) ((hs q).2.comp_eq (c := 0) (hl q).2)⟩

theorem layerEntry_comp_layersIso :
    layerEntry o k hD (triangleState v base true) (triangleState v base true) ≫
        (hm.layersIso hD hD' k).hom =
      (hm.layersIso hD hD' k).hom ≫
        layerEntry o' k hD' (triangleState v' base' true) (triangleState v' base' true) :=
  Limits.Bicone.comp_isoOfEquiv_hom _ _ _ _ _ _ fun q q' => by
    simp only [Limits.Bicone.entry, ι_layerEntry_π]
    exact hm.blockEntry_comp_layerIso hD hD' q q'

theorem supportedIn_layersIso {p p' : ℤ} (hp : p' = p) :
    Mat_.SupportedIn
        (fun x : (_ : Bool × Bool) × Finset O =>
          ((D.joinState o (triangleState v base true x.1) x.2).card : ℤ) - p)
        (fun x : (_ : Bool × Bool) × Finset O =>
          ((D'.joinState o' (triangleState v' base' true x.1) x.2).card : ℤ) - p') 0
        (hm.layersIso hD hD' k).hom ∧
      Mat_.SupportedIn
        (fun x : (_ : Bool × Bool) × Finset O =>
          ((D'.joinState o' (triangleState v' base' true x.1) x.2).card : ℤ) - p')
        (fun x : (_ : Bool × Bool) × Finset O =>
          ((D.joinState o (triangleState v base true x.1) x.2).card : ℤ) - p) 0
        (hm.layersIso hD hD' k).inv := by
  subst hp
  have hcard : ∀ (q : Bool × Bool) B,
      ((D'.joinState o' (triangleState v' base' true q.swap) B).card : ℤ) =
        (D.joinState o (triangleState v base true q) B).card := fun q B => by
    rw [card_joinState (hm.not_mem' _ _), card_joinState (hm.not_mem _ _),
      ← hm.map_triangleState, Finset.card_map]
  constructor
  · show Mat_.SupportedIn (M := (layerStates o k hD (triangleState v base true)).pt)
      (N := (layerStates o' k hD' (triangleState v' base' true)).pt) _ _ 0
      (∑ q, (layerStates o k hD (triangleState v base true)).π q ≫
        (hm.layerIso hD hD' k q).hom ≫
          (layerStates o' k hD' (triangleState v' base' true)).ι (Equiv.prodComm Bool Bool q))
    refine Mat_.SupportedIn.sum fun q _ =>
      (supportedIn_layerStates (o := o) (k := k) hD (triangleState v base true)
        (fun S => (S.card : ℤ) - p') q).1.comp (Mat_.SupportedIn.comp ?_
        (supportedIn_layerStates (o := o') (k := k) hD' (triangleState v' base' true)
          (fun S => (S.card : ℤ) - p') _).2 (add_zero 0)) (add_zero 0)
    exact Mat_.supportedIn_diagonal _ fun B => by rw [hcard, add_zero]
  · show Mat_.SupportedIn (M := (layerStates o' k hD' (triangleState v' base' true)).pt)
      (N := (layerStates o k hD (triangleState v base true)).pt) _ _ 0
      (∑ q, (layerStates o' k hD' (triangleState v' base' true)).π (Equiv.prodComm Bool Bool q) ≫
        (hm.layerIso hD hD' k q).inv ≫
          (layerStates o k hD (triangleState v base true)).ι q)
    refine Mat_.SupportedIn.sum fun q _ =>
      (supportedIn_layerStates (o := o') (k := k) hD' (triangleState v' base' true)
        (fun S => (S.card : ℤ) - p') _).1.comp (Mat_.SupportedIn.comp ?_
        (supportedIn_layerStates (o := o) (k := k) hD (triangleState v base true)
          (fun S => (S.card : ℤ) - p') q).2 (add_zero 0)) (add_zero 0)
    exact Mat_.supportedIn_diagonal _ fun B => by
      rw [show Equiv.prodComm Bool Bool q = q.swap from rfl, hcard, add_zero]

theorem supportedIn_middleIso {p p' : ℤ} (hp : p' = p) :
    Mat_.SupportedIn
        (fun B => ((D.joinState o (triangleState v base false (true, false)) B).card : ℤ) - p)
        (fun B => ((D'.joinState o' (triangleState v' base' false (true, false)) B).card : ℤ) - p')
        0 (hm.middleIso hD hD' k).hom ∧
      Mat_.SupportedIn
        (fun B => ((D'.joinState o' (triangleState v' base' false (true, false)) B).card : ℤ) - p')
        (fun B => ((D.joinState o (triangleState v base false (true, false)) B).card : ℤ) - p)
        0 (hm.middleIso hD hD' k).inv := by
  subst hp
  have hcard : ∀ B, ((D'.joinState o' (triangleState v' base' false (true, false)) B).card : ℤ) =
      (D.joinState o (triangleState v base false (true, false)) B).card := fun B => by
    rw [card_joinState (hm.not_mem' _ _), card_joinState (hm.not_mem _ _), hm.card_triangleState]
  exact ⟨Mat_.supportedIn_diagonal _ fun B => by rw [hcard, add_zero],
    Mat_.supportedIn_diagonal _ fun B => by rw [hcard, add_zero]⟩

end IsTriangleMove

end UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

open UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {F : D.Place ≃ D'.Place} {ρ : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {ε : Bool} {k : Type*} [CommRing k]

section

variable (hm : IsTriangleMove (D := D.toUnorientedVirtualTangleDiagram)
    (D' := D'.toUnorientedVirtualTangleDiagram) ε o o' v base v' base' F ρ)
  (hD : D.IsPlanar) (hD' : D'.IsPlanar) (hn : D'.numNegative = D.numNegative)

include hm hn

/-- Retractions of the states of both codes onto one matrix, of degree zero, for which the rows of
the inclusions are those of the unchanged layer and of the square. -/
theorem exists_common_retraction_even (h2 : (base 2 : ℕ) % 2 = 0) :
    ∃ (Z : Mat_ (UndottedCob k b)) (dZ : Z ⟶ Z) (deg : Z.ι → ℤ)
      (R : DeformationRetraction (edgeMatrix k hD) dZ)
      (R' : DeformationRetraction (edgeMatrix k hD') dZ),
      (Mat_.IsHomogeneous D.stateDegree deg R ∧ Mat_.IsHomogeneous D'.stateDegree deg R') ∧
      ((IsHomogeneousMatrix 0 R.f ∧ IsHomogeneousMatrix 0 R.g) ∧
        (IsHomogeneousMatrix 0 R'.f ∧ IsHomogeneousMatrix 0 R'.g)) ∧
      ∃ X Y, (X ≫ R.g =
          (layeredSplitting (L := fun j => triangleState v base j) k hD
            (hm.bijective_triangleState (Equiv.refl Bool))).ι true ∧
        X ≫ R'.g = (hm.layersIso hD hD' k).hom ≫
          (layeredSplitting (L := fun j => triangleState v' base' j) k hD'
            (hm.symm.bijective_triangleState (Equiv.refl Bool))).ι true) ∧
      (Y ≫ R.g = hm.squareInclusion hD k ≫
          (layeredSplitting (L := fun j => triangleState v base j) k hD
            (hm.bijective_triangleState (Equiv.refl Bool))).ι false ∧
        Y ≫ R'.g = (hm.middleIso hD hD' k).hom ≫ hm.symm.squareInclusion hD' k ≫
          (layeredSplitting (L := fun j => triangleState v' base' j) k hD'
            (hm.symm.bijective_triangleState (Equiv.refl Bool))).ι false) ∧
      ∃ P Q, P ≫ X + Q ≫ Y = 𝟙 Z := by
  let L : Bool → Bool × Bool → Finset (Fin D.numCrossings) := fun j => triangleState v base j
  let L' : Bool → Bool × Bool → Finset (Fin D'.numCrossings) := fun j => triangleState v' base' j
  have hbij := hm.bijective_triangleState (Equiv.refl Bool)
  have hbij' := hm.symm.bijective_triangleState (Equiv.refl Bool)
  let b := layeredSplitting (L := L) k hD hbij
  let b' := layeredSplitting (L := L') k hD' hbij'
  have hb : ∀ i j, b.entry (edgeMatrix k hD) i j = layerEntry o k hD (L i) (L j) :=
    layeredSplitting_entry (L := L) hD hbij
  have hb' : ∀ i j, b'.entry (edgeMatrix k hD') i j = layerEntry o' k hD' (L' i) (L' j) :=
    layeredSplitting_entry (L := L') hD' hbij'
  have hz : b.entry (edgeMatrix k hD) true false = 0 :=
    (hb _ _).trans (hm.layerEntry_eq_zero hD (i := true) (by simp [h2]))
  have hz' : b'.entry (edgeMatrix k hD') true false = 0 :=
    (hb' _ _).trans (hm.symm.layerEntry_eq_zero hD' (i := true) (by simp [hm.third.trans h2]))
  let Λ := layerStates o k hD (L true)
  let M := blockStates o k hD (triangleState v base false (true, false))
  let G : Bool → Mat_ (UndottedCob k _) := fun j => bif j then Λ.pt else M
  let ψ : M ⟶ Λ.pt := ∑ q, hm.intoLayer hD k q ≫ Λ.ι q
  let E : ∀ i j, G i ⟶ G j
    | false, false => blockEntry o k hD _ _
    | false, true => ψ
    | true, false => 0
    | true, true => layerEntry o k hD (L true) (L true)
  let W := Mat_.sigmaBicone G
  have hW := Limits.Bicone.entry_matrix (b := W) E
  let dF : ∀ j, (G j).ι → ℤ := fun j =>
    match j with
    | false => fun B => D.stateDegree (D.joinState o (triangleState v base false (true, false)) B)
    | true => fun x => D.stateDegree (D.joinState o (L true x.1) x.2)
  let degZ : W.pt.ι → ℤ := fun x => dF x.1 x.2
  have hWπ : ∀ j, Mat_.SupportedIn degZ (dF j) 0 (W.π j) ∧ Mat_.SupportedIn (dF j) degZ 0 (W.ι j) :=
    Mat_.supportedIn_sigmaBicone G dF
  have hbt := layeredSplitting_total (L := L) hD hbij (k := k)
  have hbt' := layeredSplitting_total (L := L') hD' hbij' (k := k)
  obtain ⟨T, ⟨hTg', -⟩, hTg, -, hT, hTf₀, hTg₀, hTh₁⟩ := hm.exists_square_retraction (k := k) hD
    (b.entry (edgeMatrix k hD) false false)
    (Limits.Bicone.entry_self_comp_self hbt hz (edgeMatrix_comp_self hD) false) (hb _ _)
  obtain ⟨T', ⟨hT'g', -⟩, hT'g, -, hT', hT'f₀, hT'g₀, hT'h₁⟩ := hm.symm.exists_square_retraction
      (k := k) hD'
    (b'.entry (edgeMatrix k hD') false false)
    (Limits.Bicone.entry_self_comp_self hbt' hz' (edgeMatrix_comp_self hD') false) (hb' _ _)
  let μ := hm.middleIso hD hD' k
  let θ := hm.layersIso hD hD' k
  have hμ : blockEntry o' k hD' (triangleState v' base' false (true, false))
        (triangleState v' base' false (true, false)) ≫ μ.inv =
      μ.inv ≫ W.entry (W.matrix E) false false := by
    rw [hW, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hm.middleEquiv.localMatch.blockEntry_comp_signedIso hD hD' _).symm
  let r := T.trans (DeformationRetraction.ofIso (Iso.refl M)
    (show _ ≫ 𝟙 M = 𝟙 M ≫ W.entry (W.matrix E) false false by
      rw [hW, Category.comp_id, Category.id_comp]))
  let r' := T'.trans (DeformationRetraction.ofIso μ.symm hμ)
  have hψ : r.g ≫ b.entry (edgeMatrix k hD) false true ≫ (Iso.refl Λ.pt).hom =
      W.entry (W.matrix E) false true := by
    refine Eq.trans ?_ (hW false true).symm
    rw [hb false true]
    show (𝟙 M ≫ T.g) ≫ layerEntry o k hD _ _ ≫ 𝟙 _ = ψ
    rw [Category.id_comp, Category.comp_id]
    exact (Limits.Bicone.eq_sum_comp_ι (Mat_.sigmaBicone_total _) _).trans
      (Finset.sum_congr rfl fun q _ =>
        congrArg (· ≫ Λ.ι q) ((Category.assoc _ _ _).trans (hTg q)))
  have hψ' : r'.g ≫ b'.entry (edgeMatrix k hD') false true ≫ θ.symm.hom =
      W.entry (W.matrix E) false true := by
    refine Eq.trans ?_ (hW false true).symm
    rw [hb' false true]
    show (μ.hom ≫ T'.g) ≫ layerEntry o' k hD' _ _ ≫ θ.inv = ψ
    rw [← cancel_mono θ.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ψ, Preadditive.sum_comp]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun q _ => (congrArg (hm.intoLayer hD k q ≫ ·)
      (Limits.Bicone.ι_comp_isoOfEquiv_hom _ _ _ _ q)).symm)
    refine (Limits.Bicone.eq_sum_comp_ι (Mat_.sigmaBicone_total _) _).trans
      (((Equiv.prodComm Bool Bool).sum_comp _).symm.trans (Finset.sum_congr rfl fun q _ => ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ _) ?_
    rw [Category.assoc, Category.assoc]
    exact (congrArg (μ.hom ≫ ·) (hT'g q.swap)).trans (hm.middleIso_comp_intoLayer hD hD' h2 q).symm
  have he : b.entry (edgeMatrix k hD) true true ≫ (Iso.refl Λ.pt).hom =
      (Iso.refl Λ.pt).hom ≫ W.entry (W.matrix E) true true := by
    rw [hW, hb]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have he' : b'.entry (edgeMatrix k hD') true true ≫ θ.symm.hom =
      θ.symm.hom ≫ W.entry (W.matrix E) true true := by
    rw [hW, hb', Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hm.layerEntry_comp_layersIso hD hD').symm
  have hp : ∀ j : Bool, Mat_.SupportedIn D.stateDegree
      (fun x : (_ : Bool × Bool) × Finset O =>
        ((D.joinState o (L j x.1) x.2).card : ℤ) - D.numNegative) 0 (b.π j) := fun j =>
    (supportedIn_layeredSplitting (L := L) hD hbij _ j).1
  have hι := fun j => (supportedIn_layeredSplitting (k := k) (L := L) hD hbij D.stateDegree j).2
  have hp' := fun j =>
    (supportedIn_layeredSplitting (k := k) (L := L') hD' hbij' D'.stateDegree j).1
  have hι' := fun j =>
    (supportedIn_layeredSplitting (k := k) (L := L') hD' hbij' D'.stateDegree j).2
  have hbd := isHomogeneousMatrix_layeredSplitting (k := k) (L := L) hD hbij
  have hbd' := isHomogeneousMatrix_layeredSplitting (k := k) (L := L') hD' hbij'
  have hWd := isHomogeneousMatrix_sigmaBicone G
  have hμd : IsHomogeneousMatrix 0 μ.hom ∧ IsHomogeneousMatrix 0 μ.inv :=
    hm.middleEquiv.localMatch.isHomogeneousMatrix_signedIso hD hD' _
  have hθd := hm.isHomogeneousMatrix_layersIso hD hD' (k := k)
  refine ⟨W.pt, W.matrix E, degZ,
    DeformationRetraction.coneSource b (edgeMatrix k hD) hbt hz W (W.matrix E)
      (Mat_.sigmaBicone_total G) (hW true false) (edgeMatrix_comp_self hD) (Iso.refl Λ.pt) he r hψ,
    DeformationRetraction.coneSource b' (edgeMatrix k hD') hbt' hz' W (W.matrix E)
      (Mat_.sigmaBicone_total G) (hW true false) (edgeMatrix_comp_self hD') θ.symm he' r' hψ',
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact Mat_.isHomogeneous_coneSource (δG := dF) hp hι (fun j => (hWπ j).1) (fun j => (hWπ j).2)
      (supportedIn_edgeMatrix hD _)
      ((hT D.numNegative).trans (Mat_.isHomogeneous_ofIso _ Mat_.supportedIn_id
        Mat_.supportedIn_id)) Mat_.supportedIn_id Mat_.supportedIn_id
  · have hn' : (D'.numNegative : ℤ) = D.numNegative := by rw [hn]
    exact Mat_.isHomogeneous_coneSource (δG := dF) hp' hι' (fun j => (hWπ j).1)
      (fun j => (hWπ j).2) (supportedIn_edgeMatrix hD' _)
      ((hT' D'.numNegative).trans (Mat_.isHomogeneous_ofIso _
        (hm.supportedIn_middleIso hD hD' hn').2 (hm.supportedIn_middleIso hD hD' hn').1))
      (hm.supportedIn_layersIso hD hD' hn').2 (hm.supportedIn_layersIso hD hD' hn').1
  · exact isHomogeneousMatrix_coneSource (fun a => (hbd a).1) (fun a => (hbd a).2)
      (fun a => (hWd a).1) (fun a => (hWd a).2) (isHomogeneousMatrix_edgeMatrix hD)
      (hTf₀.comp_eq (isHomogeneousMatrix_id _)) ((isHomogeneousMatrix_id _).comp_eq hTg₀)
      (hTh₁.add (hTf₀.comp_eq (c := 1) (IsHomogeneousMatrix.comp_eq (d := 1) (c := 1)
        (fun _ _ => Submodule.zero_mem _) hTg₀)))
      (isHomogeneousMatrix_id _) (isHomogeneousMatrix_id _)
  · exact isHomogeneousMatrix_coneSource (fun a => (hbd' a).1) (fun a => (hbd' a).2)
      (fun a => (hWd a).1) (fun a => (hWd a).2) (isHomogeneousMatrix_edgeMatrix hD')
      (hT'f₀.comp_eq hμd.2) (hμd.1.comp_eq hT'g₀)
      (hT'h₁.add (hT'f₀.comp_eq (c := 1) (IsHomogeneousMatrix.comp_eq (d := 1) (c := 1)
        (fun _ _ => Submodule.zero_mem _) hT'g₀))) hθd.2 hθd.1
  · refine ⟨W.ι true, W.ι false,
      ⟨((ι_comp_rows W _ _).2).trans (Category.id_comp _), (ι_comp_rows W _ _).2⟩,
      ⟨((ι_comp_rows W _ _).1).trans ?_, ((ι_comp_rows W _ _).1).trans ?_⟩,
      W.π true, W.π false, (Fintype.sum_bool _).symm.trans (Mat_.sigmaBicone_total G)⟩
    · show (𝟙 M ≫ T.g) ≫ b.ι false = _
      rw [Category.id_comp, hTg']
    · show (μ.hom ≫ T'.g) ≫ b'.ι false = _
      rw [Category.assoc, hT'g']

theorem exists_homotopyEquiv_of_triangle_even (h2 : (base 2 : ℕ) % 2 = 0) :
    ∃ f : HomotopyEquiv (D.bracket k hD) (D'.bracket k hD'),
      IsHomogeneousMap 0 f.hom ∧ IsHomogeneousMap 0 f.inv :=
  let ⟨_, _, _, R, R', hR, h, _⟩ := exists_common_retraction_even (k := k) hm hD hD' hn h2
  (exists_homotopyEquiv_of_common_retraction hD hD' R R' hR.1 hR.2 h.1 h.2).imp fun _ h =>
    ⟨h.1, h.2.1⟩

/-- Retractions of the states of both codes onto one matrix, of degree zero, for which the columns
of the projections are those of the unchanged layer and of the square. -/
theorem exists_common_retraction_odd (h2 : (base 2 : ℕ) % 2 = 1) :
    ∃ (Z : Mat_ (UndottedCob k b)) (dZ : Z ⟶ Z) (deg : Z.ι → ℤ)
      (R : DeformationRetraction (edgeMatrix k hD) dZ)
      (R' : DeformationRetraction (edgeMatrix k hD') dZ),
      (Mat_.IsHomogeneous D.stateDegree deg R ∧ Mat_.IsHomogeneous D'.stateDegree deg R') ∧
      ((IsHomogeneousMatrix 0 R.f ∧ IsHomogeneousMatrix 0 R.g) ∧
        (IsHomogeneousMatrix 0 R'.f ∧ IsHomogeneousMatrix 0 R'.g)) ∧
      ∃ X Y, (R.f ≫ X =
          (layeredSplitting (L := fun j => triangleState v base (Equiv.swap false true j)) k hD
            (hm.bijective_triangleState (Equiv.swap false true))).π false ∧
        R'.f ≫ X = (layeredSplitting
            (L := fun j => triangleState v' base' (Equiv.swap false true j))
          k hD' (hm.symm.bijective_triangleState (Equiv.swap false true))).π false ≫
            (hm.layersIso hD hD' k).inv) ∧
      (R.f ≫ Y =
          (layeredSplitting (L := fun j => triangleState v base (Equiv.swap false true j)) k hD
            (hm.bijective_triangleState (Equiv.swap false true))).π true ≫
            hm.squareProjection hD k ∧
        R'.f ≫ Y = (layeredSplitting
            (L := fun j => triangleState v' base' (Equiv.swap false true j))
          k hD' (hm.symm.bijective_triangleState (Equiv.swap false true))).π true ≫
            hm.symm.squareProjection hD' k ≫ (hm.middleIso hD hD' k).inv) ∧
      ∃ P Q, X ≫ P + Y ≫ Q = 𝟙 Z := by
  let L : Bool → Bool × Bool → Finset (Fin D.numCrossings) := fun j =>
    triangleState v base (Equiv.swap false true j)
  let L' : Bool → Bool × Bool → Finset (Fin D'.numCrossings) := fun j =>
    triangleState v' base' (Equiv.swap false true j)
  have hbij := hm.bijective_triangleState (Equiv.swap false true)
  have hbij' := hm.symm.bijective_triangleState (Equiv.swap false true)
  let b := layeredSplitting (L := L) k hD hbij
  let b' := layeredSplitting (L := L') k hD' hbij'
  have hb : ∀ i j, b.entry (edgeMatrix k hD) i j = layerEntry o k hD (L i) (L j) :=
    layeredSplitting_entry (L := L) hD hbij
  have hb' : ∀ i j, b'.entry (edgeMatrix k hD') i j = layerEntry o' k hD' (L' i) (L' j) :=
    layeredSplitting_entry (L := L') hD' hbij'
  have hz : b.entry (edgeMatrix k hD) true false = 0 :=
    (hb _ _).trans (hm.layerEntry_eq_zero hD (i := false) (by simp [h2]))
  have hz' : b'.entry (edgeMatrix k hD') true false = 0 :=
    (hb' _ _).trans (hm.symm.layerEntry_eq_zero hD' (i := false) (by simp [hm.third.trans h2]))
  let Λ := layerStates o k hD (L false)
  let M := blockStates o k hD (triangleState v base false (true, false))
  let G : Bool → Mat_ (UndottedCob k _) := fun j => bif j then M else Λ.pt
  let ψ : Λ.pt ⟶ M := ∑ q, Λ.π q ≫ hm.fromLayer hD k q
  let E : ∀ i j, G i ⟶ G j
    | true, true => blockEntry o k hD _ _
    | false, true => ψ
    | true, false => 0
    | false, false => layerEntry o k hD (L false) (L false)
  let W := Mat_.sigmaBicone G
  have hW := Limits.Bicone.entry_matrix (b := W) E
  let dF : ∀ j, (G j).ι → ℤ := fun j =>
    match j with
    | true => fun B => D.stateDegree (D.joinState o (triangleState v base false (true, false)) B)
    | false => fun x => D.stateDegree (D.joinState o (L false x.1) x.2)
  let degZ : W.pt.ι → ℤ := fun x => dF x.1 x.2
  have hWπ : ∀ j, Mat_.SupportedIn degZ (dF j) 0 (W.π j) ∧ Mat_.SupportedIn (dF j) degZ 0 (W.ι j) :=
    Mat_.supportedIn_sigmaBicone G dF
  have hbt := layeredSplitting_total (L := L) hD hbij (k := k)
  have hbt' := layeredSplitting_total (L := L') hD' hbij' (k := k)
  obtain ⟨T, ⟨-, hTf', -⟩, -, hTf, hT, hTf₀, hTg₀, hTh₁⟩ := hm.exists_square_retraction (k := k) hD
    (b.entry (edgeMatrix k hD) true true)
    (Limits.Bicone.entry_self_comp_self hbt hz (edgeMatrix_comp_self hD) true) (hb _ _)
  obtain ⟨T', ⟨-, hT'f', -⟩, -, hT'f, hT', hT'f₀, hT'g₀, hT'h₁⟩ := hm.symm.exists_square_retraction
      (k := k) hD'
    (b'.entry (edgeMatrix k hD') true true)
    (Limits.Bicone.entry_self_comp_self hbt' hz' (edgeMatrix_comp_self hD') true) (hb' _ _)
  let μ := hm.middleIso hD hD' k
  let θ := hm.layersIso hD hD' k
  have hμ : blockEntry o' k hD' (triangleState v' base' false (true, false))
        (triangleState v' base' false (true, false)) ≫ μ.inv =
      μ.inv ≫ W.entry (W.matrix E) true true := by
    rw [hW, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hm.middleEquiv.localMatch.blockEntry_comp_signedIso hD hD' _).symm
  let r := T.trans (DeformationRetraction.ofIso (Iso.refl M)
    (show _ ≫ 𝟙 M = 𝟙 M ≫ W.entry (W.matrix E) true true by
      rw [hW, Category.comp_id, Category.id_comp]))
  let r' := T'.trans (DeformationRetraction.ofIso μ.symm hμ)
  have hψ : (Iso.refl Λ.pt).inv ≫ b.entry (edgeMatrix k hD) false true ≫ r.f =
      W.entry (W.matrix E) false true := by
    refine Eq.trans ?_ (hW false true).symm
    rw [hb false true]
    show 𝟙 Λ.pt ≫ layerEntry o k hD _ _ ≫ T.f ≫ 𝟙 M = ψ
    rw [Category.id_comp, Category.comp_id]
    exact (Limits.Bicone.eq_sum_π_comp (Mat_.sigmaBicone_total _) _).trans
      (Finset.sum_congr rfl fun q _ => congrArg (Λ.π q ≫ ·) (hTf q))
  have hψ' : θ.symm.inv ≫ b'.entry (edgeMatrix k hD') false true ≫ r'.f =
      W.entry (W.matrix E) false true := by
    refine Eq.trans ?_ (hW false true).symm
    rw [hb' false true]
    show θ.hom ≫ layerEntry o' k hD' _ _ ≫ T'.f ≫ μ.inv = ψ
    refine (cancel_mono μ.hom).1 ?_
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ψ]
    refine Eq.trans ?_ (Preadditive.sum_comp _ _ _).symm
    refine ((congrArg (θ.hom ≫ ·) (Limits.Bicone.eq_sum_π_comp (Mat_.sigmaBicone_total _) _)).trans
      (Preadditive.comp_sum _ _ _)).trans ?_
    refine ((Equiv.prodComm Bool Bool).sum_comp _).symm.trans (Finset.sum_congr rfl fun q _ => ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (Limits.Bicone.isoOfEquiv_hom_comp_π _ _ _ _ q)).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).trans (congrArg (Λ.π q ≫ ·) ?_)
    exact (congrArg _ (hT'f q.swap)).trans (hm.fromLayer_comp_middleIso hD hD' h2 q).symm
  have he : b.entry (edgeMatrix k hD) false false ≫ (Iso.refl Λ.pt).hom =
      (Iso.refl Λ.pt).hom ≫ W.entry (W.matrix E) false false := by
    rw [hW, hb]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hθ : layerEntry o' k hD' (triangleState v' base' true) (triangleState v' base' true) ≫
      θ.inv =
      θ.inv ≫ layerEntry o k hD (triangleState v base true) (triangleState v base true) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hm.layerEntry_comp_layersIso hD hD').symm
  have he' : b'.entry (edgeMatrix k hD') false false ≫ θ.symm.hom =
      θ.symm.hom ≫ W.entry (W.matrix E) false false :=
    (congrArg (· ≫ θ.inv) (hb' false false)).trans
      (hθ.trans (congrArg (θ.inv ≫ ·) (hW false false).symm))
  have hp : ∀ j : Bool, Mat_.SupportedIn D.stateDegree
      (fun x : (_ : Bool × Bool) × Finset O =>
        ((D.joinState o (L j x.1) x.2).card : ℤ) - D.numNegative) 0 (b.π j) := fun j =>
    (supportedIn_layeredSplitting (L := L) hD hbij _ j).1
  have hι := fun j => (supportedIn_layeredSplitting (k := k) (L := L) hD hbij D.stateDegree j).2
  have hp' := fun j =>
    (supportedIn_layeredSplitting (k := k) (L := L') hD' hbij' D'.stateDegree j).1
  have hι' := fun j =>
    (supportedIn_layeredSplitting (k := k) (L := L') hD' hbij' D'.stateDegree j).2
  have hbd := isHomogeneousMatrix_layeredSplitting (k := k) (L := L) hD hbij
  have hbd' := isHomogeneousMatrix_layeredSplitting (k := k) (L := L') hD' hbij'
  have hWd := isHomogeneousMatrix_sigmaBicone G
  have hμd : IsHomogeneousMatrix 0 μ.hom ∧ IsHomogeneousMatrix 0 μ.inv :=
    hm.middleEquiv.localMatch.isHomogeneousMatrix_signedIso hD hD' _
  have hθd := hm.isHomogeneousMatrix_layersIso hD hD' (k := k)
  refine ⟨W.pt, W.matrix E, degZ,
    DeformationRetraction.coneTarget b (edgeMatrix k hD) hbt hz W (W.matrix E)
      (Mat_.sigmaBicone_total G) (hW true false) (edgeMatrix_comp_self hD) (Iso.refl Λ.pt) he r hψ,
    DeformationRetraction.coneTarget b' (edgeMatrix k hD') hbt' hz' W (W.matrix E)
      (Mat_.sigmaBicone_total G) (hW true false) (edgeMatrix_comp_self hD') θ.symm he' r' hψ',
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact Mat_.isHomogeneous_coneTarget (δG := dF) hp hι (fun j => (hWπ j).1) (fun j => (hWπ j).2)
      (supportedIn_edgeMatrix hD _)
      ((hT D.numNegative).trans (Mat_.isHomogeneous_ofIso _ Mat_.supportedIn_id
        Mat_.supportedIn_id)) Mat_.supportedIn_id Mat_.supportedIn_id
  · have hn' : (D'.numNegative : ℤ) = D.numNegative := by rw [hn]
    exact Mat_.isHomogeneous_coneTarget (δG := dF) hp' hι' (fun j => (hWπ j).1)
      (fun j => (hWπ j).2) (supportedIn_edgeMatrix hD' _)
      ((hT' D'.numNegative).trans (Mat_.isHomogeneous_ofIso _
        (hm.supportedIn_middleIso hD hD' hn').2 (hm.supportedIn_middleIso hD hD' hn').1))
      (hm.supportedIn_layersIso hD hD' hn').2 (hm.supportedIn_layersIso hD hD' hn').1
  · exact isHomogeneousMatrix_coneTarget (fun a => (hbd a).1) (fun a => (hbd a).2)
      (fun a => (hWd a).1) (fun a => (hWd a).2) (isHomogeneousMatrix_edgeMatrix hD)
      (hTf₀.comp_eq (isHomogeneousMatrix_id _)) ((isHomogeneousMatrix_id _).comp_eq hTg₀)
      (hTh₁.add (hTf₀.comp_eq (c := 1) (IsHomogeneousMatrix.comp_eq (d := 1) (c := 1)
        (fun _ _ => Submodule.zero_mem _) hTg₀)))
      (isHomogeneousMatrix_id _) (isHomogeneousMatrix_id _)
  · exact isHomogeneousMatrix_coneTarget (fun a => (hbd' a).1) (fun a => (hbd' a).2)
      (fun a => (hWd a).1) (fun a => (hWd a).2) (isHomogeneousMatrix_edgeMatrix hD')
      (hT'f₀.comp_eq hμd.2) (hμd.1.comp_eq hT'g₀)
      (hT'h₁.add (hT'f₀.comp_eq (c := 1) (IsHomogeneousMatrix.comp_eq (d := 1) (c := 1)
        (fun _ _ => Submodule.zero_mem _) hT'g₀))) hθd.2 hθd.1
  · refine ⟨W.π false, W.π true,
      ⟨((columns_comp_π W _ _ _ _).1).trans (Category.comp_id _), (columns_comp_π W _ _ _ _).1⟩,
      ⟨((columns_comp_π W _ _ _ _).2).trans ?_, ((columns_comp_π W _ _ _ _).2).trans ?_⟩,
      W.ι false, W.ι true,
      (add_comm _ _).trans ((Fintype.sum_bool _).symm.trans (Mat_.sigmaBicone_total G))⟩
    · show b.π true ≫ T.f ≫ 𝟙 M = _
      exact congrArg (b.π true ≫ ·) ((Category.comp_id _).trans hTf')
    · show b'.π true ≫ T'.f ≫ μ.inv = _
      rw [hT'f']

theorem exists_homotopyEquiv_of_triangle_odd (h2 : (base 2 : ℕ) % 2 = 1) :
    ∃ f : HomotopyEquiv (D.bracket k hD) (D'.bracket k hD'),
      IsHomogeneousMap 0 f.hom ∧ IsHomogeneousMap 0 f.inv :=
  let ⟨_, _, _, R, R', hR, h, _⟩ := exists_common_retraction_odd (k := k) hm hD hD' hn h2
  (exists_homotopyEquiv_of_common_retraction hD hD' R R' hR.1 hR.2 h.1 h.2).imp fun _ h =>
    ⟨h.1, h.2.1⟩

end

/-- Sliding a triangle keeps the bracket up to a homotopy equivalence of degree zero. -/
theorem IsReidemeisterThree.exists_homotopyEquiv {D D' : VirtualTangleDiagram b}
    (h : D.IsReidemeisterThree D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    ∃ f : HomotopyEquiv (D.bracket k hD) (D'.bracket k hD'),
      IsHomogeneousMap 0 f.hom ∧ IsHomogeneousMap 0 f.inv := by
  obtain ⟨hfree, -, a, d, c, s, t, u, e, htri, hsign, hedge⟩ := h
  let o : {x : Fin D.numCrossings // x ≠ a ∧ x ≠ d ∧ x ≠ c} ↪ Fin D.numCrossings :=
    Function.Embedding.subtype _
  have ho : ∀ x, (∃ i, o i = x) ↔ x ≠ a ∧ x ≠ d ∧ x ≠ c :=
    fun x => ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  obtain ⟨-, -, -, -, -, -, hs, ht⟩ := id htri
  have key : ∀ q : Fin 4, ((q : ℕ) % 2 = 1 → ((q + 3 : Fin 4) : ℕ) % 2 = 0 ∧
      ((q + 1 : Fin 4) : ℕ) % 2 = 0) ∧ ((q + 2 : Fin 4) : ℕ) % 2 = (q : ℕ) % 2 := by decide
  have hm : IsTriangleMove (D := D.toUnorientedVirtualTangleDiagram)
      (D' := D'.toUnorientedVirtualTangleDiagram) false o (o.trans e.toEmbedding)
          htri.corner ![s + 3, t,
          u]
      (htri.corner.trans e.toEmbedding) ![s + 1, t + 2, u + 2]
      ((D.triangleSlide a d c s t u).trans
        ((e.prodCongr (Equiv.refl (Fin 4))).sumCongr (Equiv.refl (Fin b))))
      ((Equiv.swap a d).trans e) :=
    { slide := htri.isTriangleSlide e hfree.symm hedge ho
      first := (key s).1 hs
      second := ⟨ht, ((key t).2).trans ht⟩
      third := (key u).2
      map_corner := fun j => by
        obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j <;>
          simp [htri.corner_apply, Equiv.swap_apply_def, htri.2.1.symm,
            htri.2.2.1] }
  have hn : D'.numNegative = D.numNegative := by
    rw [numNegative, numNegative, ← Finset.card_map e.toEmbedding]
    congr 1
    ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    simp [hsign]
  rcases Nat.mod_two_eq_zero_or_one (u : ℕ) with hu | hu
  · exact exists_homotopyEquiv_of_triangle_even hm hD hD' hn hu
  · exact exists_homotopyEquiv_of_triangle_odd hm hD hD' hn hu

/-- Sliding a triangle keeps the bracket up to homotopy. -/
theorem IsReidemeisterThree.nonempty_bracket_iso {D D' : VirtualTangleDiagram b}
    (h : D.IsReidemeisterThree D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    Nonempty ((HomotopyCategory.quotient _ _).obj (D.bracket k hD) ≅
      (HomotopyCategory.quotient _ _).obj (D'.bracket k hD')) :=
  let ⟨f, _⟩ := h.exists_homotopyEquiv (k := k) hD hD'
  ⟨HomotopyCategory.isoOfHomotopyEquiv f⟩

end VirtualTangleDiagram

end Canon
