import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BendSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MirrorCap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MirrorCapping

/-!
# The mirror image of a tangle diagram has cappings

The two states of the code of one crossing are the two pairs of arcs, and with the other smoothing
at each crossing of the mirror image they mirror a state of the tangle. The caps are then cappings.

## Main results

* `Canon.BarNatan.isMirrorState_crossings`: the states outside mirror the state;
* `Canon.DrawnTangle.mirrorCapping`: the cappings.
-/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Canon

open BarNatan CategoryTheory Sum UnorientedVirtualTangleDiagram

theorem edge_crossingTangle (p : Bool) (j : Fin 4) :
    (crossingTangle p).edge (inl ((0 : Fin 1), j)) = inr j ∧
      (crossingTangle p).edge (inr j) = inl ((0 : Fin 1), j) := by
  constructor <;> fin_cases j <;> rfl

/-- Every place of the code of one crossing is joined to an end. -/
theorem exists_stateSetoid_crossingTangle (p : Bool)
    (C : Finset (Fin (crossingTangle p).numCrossings))
    (x : (crossingTangle p).Place) :
    ∃ j, (crossingTangle p).stateSetoid C x (inr j) := by
  rcases x with ⟨u, j⟩ | j
  · obtain rfl : u = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨j, .rel _ _ (.inl (edge_crossingTangle p j).1)⟩
  · exact ⟨j, .refl _⟩

theorem isEmpty_circle_crossingTangle (p : Bool)
    (C : Finset (Fin (crossingTangle p).numCrossings)) :
    IsEmpty (stateSmoothing (isPlanar_crossingTangle p) C).Circle := by
  refine ⟨?_⟩
  rintro (⟨K, hK⟩ | z)
  · obtain ⟨x, -, hx⟩ := mem_circleSet_iff.1 hK
    obtain ⟨j, hj⟩ := exists_stateSetoid_crossingTangle p C x
    exact hx j hj
  · exact Fin.elim0 (show Fin 0 from Fin.cast rfl z)

/-- The arcs of a state of one crossing join the slots as the smoothing does. -/
theorem arc_crossingTangle (p : Bool) (C : Finset (Fin (crossingTangle p).numCrossings))
    (j : Fin 4) :
    (stateSmoothing (isPlanar_crossingTangle p) C).arc j =
      if C.Nonempty then ![3, 2, 1, 0] j else ![1, 0, 3, 2] j := by
  refine (stateOtherEnd_eq_iff _ _).2 ((stateJoins_iff _ _).2 ⟨?_, ?_⟩)
  · split_ifs <;> fin_cases j <;> decide
  · have hstep : (crossingTangle p).smoothPartner C (inl ((0 : Fin 1), j)) = inl ((0 : Fin 1),
        if C.Nonempty then ![3, 2, 1, 0] j else ![1, 0, 3, 2] j) := by
      refine congrArg inl (Prod.ext rfl (if_congr ?_ rfl rfl))
      exact ⟨fun h => ⟨_, h⟩, fun ⟨u, hu⟩ => Subsingleton.elim (α := Fin 1) u 0 ▸ hu⟩
    exact .trans _ _ _ (.rel _ _ (.inl (edge_crossingTangle p j).2))
      (.trans _ _ _ (.rel _ _ (.inr hstep)) (.rel _ _ (.inl (edge_crossingTangle p _).1)))

namespace BarNatan

variable {b N : ℕ} {W : VirtualTangleDiagram b} {e : Fin W.numCrossings ≃ Fin N}
  {B : Finset (Fin W.numCrossings)}

/-- States of the crossings outside, smoothed to `1` where the state is smoothed to `0`, mirror
the state. -/
theorem isMirrorState_crossings (positive : Fin N → Bool)
    (C : ∀ y, Finset (Fin (crossingTangle (positive y)).numCrossings))
    (hC : ∀ x, (C (e x)).Nonempty ↔ x ∉ B) :
    IsMirrorState W e B fun y => stateSmoothing (isPlanar_crossingTangle (positive y)) (C y) where
  isEmpty y := isEmpty_circle_crossingTangle _ _
  arc x j := by
    rw [arc_crossingTangle]
    by_cases hx : x ∈ B
    · rw [if_neg fun h => (hC x).1 h hx, if_pos hx]
      fin_cases j <;> decide
    · rw [if_pos ((hC x).2 hx), if_neg hx]
      fin_cases j <;> decide

/-- The saddle at the mirror crossing, with product cobordisms at the others, mirrors the edge. -/
theorem isMirrorSaddle_crossings (positive : Fin N → Bool) {c : Fin N}
    (C' C : ∀ x, Finset (Fin (crossingTangle (positive x)).numCrossings))
    (hne : ∀ x, x ≠ c → C' x = C x) (hcov : C' c ⋖ C c)
    (F : ∀ x, Cobordism (stateSmoothing (isPlanar_crossingTangle (positive x)) (C' x))
      (stateSmoothing (isPlanar_crossingTangle (positive x)) (C x)))
    (hc : F c = stateSaddle (isPlanar_crossingTangle _) hcov)
    (hid : ∀ x, ∀ h : x ≠ c, F x = (hne x h) ▸ Cobordism.id _) :
    IsMirrorSaddle c F := by
  have hid' : ∀ x, x ≠ c → ∀ q ∈ (F x).components, q.dots = 0 ∧ q.degree = 0 ∧
      (ComponentData.walls q).Nonempty ∧ ∀ i ∈ ComponentData.walls q, ∀ j ∈ ComponentData.walls q,
        j = i ∨ j = (stateSmoothing (isPlanar_crossingTangle (positive x)) (C x)).arc i := by
    intro x hx
    rw [hid x hx]
    generalize hne x hx = h
    revert h
    generalize C x = Cx
    rintro rfl q hq
    rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hq
    · exact (isEmpty_circle_crossingTangle _ _).false i |>.elim
    have hw : ComponentData.walls (Cobordism.curtain
        (S := stateSmoothing (isPlanar_crossingTangle (positive x)) (C' x)) i) =
        {i, (stateSmoothing (isPlanar_crossingTangle (positive x)) (C' x)).arc i} := by
      ext; simp [ComponentData.walls, Cobordism.curtain]
    refine ⟨rfl, rfl, ⟨i, hw ▸ Finset.mem_insert_self _ _⟩, fun u hu v hv => ?_⟩
    rw [hw, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [Smoothing.arc_arc]
  obtain ⟨u, hu, hCu⟩ := Finset.covBy_iff_exists_insert.1 hcov
  have hu0 : u = ((0 : Fin 1) : Fin (crossingTangle (positive c)).numCrossings) :=
    Subsingleton.elim (α := Fin 1) _ _
  have hsd : C c \ C' c = {u} := by rw [← hCu, Finset.insert_sdiff_cancel hu]
  have hone : ∀ i j : Fin 4, (crossingTangle (positive c)).sweepSetoid (C' c) (C c)
      (inr i) (inl (u, j)) := fun i j =>
    Setoid.trans' _ ((le_sup_left : (crossingTangle (positive c)).stateSetoid (C' c) ≤ _)
      (.rel _ _ (.inl (hu0 ▸ (edge_crossingTangle _ i).2))))
      (sweepSetoid_slots (hsd ▸ Finset.mem_singleton_self u) i j)
  have hsaddle : (F c).components = {⟨Finset.univ, -1, 0⟩} := by
    have := isEmpty_circle_crossingTangle (positive c) (C' c)
    have := isEmpty_circle_crossingTangle (positive c) (C c)
    rw [hc]
    have hall : ∀ a, atomPiece (isPlanar_crossingTangle _) (C' c) (C c) a =
        inl ((crossingTangle (positive c)).sweepClass (C' c) (C c) {inl (u, (0 : Fin 4))}) := by
      rintro (a | a | i)
      · exact isEmptyElim a
      · exact isEmptyElim a
      · exact congrArg inl (sweepClass_singleton_eq_iff.2 (hone i 0))
    rw [show (stateSaddle _ hcov).components = sweepComponents _ (C' c) (C c) from rfl,
      sweepComponents, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_image.2 ⟨inr (inr 0), Finset.mem_univ _, hall _⟩, fun P hP => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hP
        exact hall a⟩, Finset.singleton_val, Multiset.map_singleton]
    refine congrArg (fun p => ({p} : Multiset _)) (ComponentData.ext (by simp [hall]) ?_ rfl)
    show -((((C c \ C' c).filter _).card : ℤ)) = -1
    rw [hsd, Finset.filter_singleton, if_pos (mem_sweepClass.2
      ⟨_, Finset.mem_singleton_self _, Setoid.refl' _ _⟩)]
    rfl
  constructor
  · intro x q hq
    rcases eq_or_ne x c with rfl | hx
    · rw [hsaddle, Multiset.mem_singleton] at hq
      exact hq ▸ rfl
    · exact (hid' x hx q hq).1
  · intro x q hq
    rcases eq_or_ne x c with rfl | hx
    · rw [hsaddle, Multiset.mem_singleton] at hq
      exact ⟨(0 : Fin 4), hq ▸ ComponentData.mem_walls.2 (Finset.mem_univ _)⟩
    · exact (hid' x hx q hq).2.2.1
  · rw [hsaddle, Multiset.map_singleton, Multiset.sum_singleton]
  · exact fun x hx q hq => (hid' x hx q hq).2.1
  · exact fun x hx q hq => (hid' x hx q hq).2.2.2

/-- A saddle slides over the cap, in `Cob³/l`. -/
theorem mirrorCap_comp_saddle {k : Type*} [CommRing k] (hW : W.IsPlanar)
    {A : ArcCode (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0} (hA : W.IsMirrorAlong e A)
    {B' : Finset (Fin W.numCrossings)} {E E' : Fin N → Smoothing 4}
    (hE : IsMirrorState W e B E) (hE' : IsMirrorState W e B' E') (h : B ⋖ B')
    {c : Fin W.numCrossings} (hc : B' \ B = {c}) {F : ∀ y, Cobordism (E' y) (E y)}
    (hF : IsMirrorSaddle (e c) F) :
    (mirrorCap (k := k) hW hA hE ≫ (A.cobFunctor k).map (mirrorHom
        (UndottedCob.ofCobordism (stateSaddle hW h) (isUndotted_stateSaddle hW h)) fun _ => 𝟙 _) :
      (⟨Smoothing.empty⟩ : UndottedCob k 0) ⟶
        (A.cobFunctor k).obj (mirrorObj k (stateSmoothing hW B') E)) =
      mirrorCap hW hA hE' ≫ (A.cobFunctor k).map
        (mirrorHom (𝟙 _) fun y => UndottedCob.ofCobordism (F y) (hF.isUndotted y)) := by
  refine Subtype.ext ((mirrorCap_comp_val hW hA hE _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (localComp (localClass (localRelations k)
    (bendCobordism hW A (stateSmoothing hW B') hA hE' (Cobordism.id _))))
    ((A.fillLocal_localClass (mirrorCobordisms (Cobordism.id _) F)).symm.trans
      (congrArg (A.fillLocal (localRelations k))
        (funext fun i => by refine Fin.cases ?_ (fun y => ?_) i <;> rfl))))
  exact (bendLinear_localClass hW A _ hA hE _ _).trans
    ((congrArg (localClass _) (bendCobordism_stateSaddle hW hA hE hE' h hc hF)).trans
      (localComp_localClass _ _).symm)

end BarNatan

namespace DrawnTangle

variable {b N : ℕ} (W : DrawnTangle b) (positive : Fin N → Bool)
  (e : Fin W.code.numCrossings ≃ Fin N)

theorem nonempty_twinState_iff (B : Finset (Fin W.code.numCrossings))
    (x : Fin W.code.numCrossings) :
    (W.twinState positive e B (e x)).Nonempty ↔ x ∉ B := by
  by_cases hx : x ∈ B
  · simp [twinState, hx]
  · simp only [twinState, Equiv.symm_apply_apply, hx, not_false_iff, iff_true]
    exact ⟨(0 : Fin 1), Finset.mem_univ _⟩

/-- Composing with a map along equalities of families. -/
theorem comp_map_eqToHom {ι : Type*} {C : ι → Type*} [∀ i, Category (C i)] {E : Type*}
    [Category E] (G : (∀ i, C i) ⥤ E) {X X' Y Y' : ∀ i, C i} (hX : X = X') (hY : Y = Y') {Z : E}
    (a : Z ⟶ G.obj X) (f : X ⟶ Y) (f' : X' ⟶ Y') (h : ∀ i, HEq (f i) (f' i)) :
    (a ≫ eqToHom (congrArg G.obj hX)) ≫ G.map f' =
      (a ≫ G.map f) ≫ eqToHom (congrArg G.obj hY) := by
  subst hX hY
  rw [show f' = f from funext fun i => (eq_of_heq (h i)).symm]
  simp

/-- The states outside, as smoothings. -/
abbrev twinSmoothing (B : Finset (Fin W.code.numCrossings)) (x : Fin N) :
    Smoothing 4 :=
  stateSmoothing (isPlanar_crossingTangle (positive x)) (W.twinState positive e B x)

theorem isMirrorState_twinSmoothing (B : Finset (Fin W.code.numCrossings)) :
    IsMirrorState W.code e B (W.twinSmoothing positive e B) :=
  isMirrorState_crossings positive _ (W.nonempty_twinState_iff positive e B)

theorem mirrorObjects_eq (B : Finset (Fin W.code.numCrossings)) :
    mirrorObj ℤ (stateSmoothing W.isPlanar B) (W.twinSmoothing positive e B) =
      W.mirrorObjects positive e B :=
  funext fun i => by refine Fin.cases ?_ (fun x => ?_) i <;> rfl

theorem besideObjects_eq (X : UndottedCob ℤ b) (B : Finset (Fin W.code.numCrossings)) :
    mirrorObj ℤ X.smoothing (W.twinSmoothing positive e B) =
      W.besideObjects positive e X B :=
  funext fun i => by refine Fin.cases ?_ (fun x => ?_) i <;> rfl

theorem heq_besideMap {X : UndottedCob ℤ b} {B : Finset (Fin W.code.numCrossings)}
    (u : (⟨stateSmoothing W.isPlanar B⟩ : UndottedCob ℤ b) ⟶ X) :
    ∀ i, HEq (mirrorHom (E := W.twinSmoothing positive e B) (T := X.smoothing) u (fun _ => 𝟙 _) i)
      (W.besideMap positive e u i) := by
  intro i
  unfold mirrorHom besideMap
  induction i using Fin.cases with
  | zero => exact HEq.refl u
  | succ x =>
    exact HEq.refl (𝟙 (⟨W.twinSmoothing positive e B x⟩ : UndottedCob ℤ 4))

variable {positive e} {A : ArcCode (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0}

/-- The capping of a state. -/
abbrev stateCap (hA : W.code.IsMirrorAlong e A) (B : Finset (Fin W.code.numCrossings)) :
    (⟨Smoothing.empty⟩ : UndottedCob ℤ 0) ⟶
      (A.cobFunctor ℤ).obj (W.mirrorObjects positive e B) :=
  mirrorCap W.isPlanar hA (W.isMirrorState_twinSmoothing positive e B) ≫
    eqToHom (congrArg (A.cobFunctor ℤ).obj (W.mirrorObjects_eq positive e B))

theorem bijective_stateCap_comp (hA : W.code.IsMirrorAlong e A)
    (B : Finset (Fin W.code.numCrossings)) (X : UndottedCob ℤ b) :
    Function.Bijective fun u : (⟨stateSmoothing W.isPlanar B⟩ : UndottedCob ℤ b) ⟶ X =>
      W.stateCap hA B ≫ (A.cobFunctor ℤ).map (W.besideMap positive e u) := by
  have hpost : Function.Bijective fun v : (⟨Smoothing.empty⟩ : UndottedCob ℤ 0) ⟶
      (A.cobFunctor ℤ).obj (mirrorObj ℤ X.smoothing (W.twinSmoothing positive e B)) =>
      v ≫ eqToHom (congrArg (A.cobFunctor ℤ).obj (W.besideObjects_eq positive e X B)) :=
    Function.bijective_iff_has_inverse.2
      ⟨fun v =>
          v ≫ eqToHom (congrArg (A.cobFunctor ℤ).obj (W.besideObjects_eq positive e X B)).symm,
        fun v => by simp, fun v => by simp⟩
  convert hpost.comp (bijective_mirrorCap_comp W.isPlanar hA
    (W.isMirrorState_twinSmoothing positive e B) X.smoothing) using 1
  funext u
  exact comp_map_eqToHom (A.cobFunctor ℤ) (W.mirrorObjects_eq positive e B)
    (W.besideObjects_eq positive e X B) _ (mirrorHom (T := X.smoothing) u fun _ => 𝟙 _) _
    (W.heq_besideMap positive e u)

/-- The crossings outside, with the saddle at the mirror of a crossing. -/
theorem exists_isMirrorSaddle {B : Finset (Fin W.code.numCrossings)}
    {c : Fin W.code.numCrossings} (hc : c ∉ B)
    (g : ∀ x, (⟨W.twinSmoothing positive e (insert c B) x⟩ : UndottedCob ℤ 4) ⟶
      ⟨W.twinSmoothing positive e B x⟩)
    (hg : g (e c) = edgeEntry ℤ (isPlanar_crossingTangle (positive (e c)))
      (W.twinState positive e (insert c B) (e c))
      (W.twinState positive e B (e c)))
    (hg' : ∀ x, x ≠ e c → ∀ h : W.twinState positive e (insert c B) x =
      W.twinState positive e B x, g x = eqToHom (congrArg (fun S => (⟨stateSmoothing
        (isPlanar_crossingTangle (positive x)) S⟩ : UndottedCob ℤ 4)) h)) :
    ∃ (F : ∀ x, Cobordism (W.twinSmoothing positive e (insert c B) x)
      (W.twinSmoothing positive e B x)) (hF : IsMirrorSaddle (e c) F),
      ∀ x, g x = UndottedCob.ofCobordism (F x) (hF.isUndotted x) := by
  have hne : ∀ x, x ≠ e c → W.twinState positive e (insert c B) x =
      W.twinState positive e B x := fun x hx => by
    have hx' : e.symm x ≠ c := fun h => hx ((e.symm_apply_eq).1 h)
    by_cases hxB : e.symm x ∈ B <;> simp [twinState, hxB, hx']
  have hin : W.twinState positive e (insert c B) (e c) = ∅ := by
    simp [twinState]
  have hout : W.twinState positive e B (e c) = Finset.univ := by
    simp [twinState, hc]
  have hins : insert ((0 : Fin 1) : Fin (crossingTangle (positive (e c))).numCrossings) ∅ =
      Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun u => Finset.mem_insert.2 (.inl (Subsingleton.elim
      (α := Fin 1) u 0))
  have hcov : W.twinState positive e (insert c B) (e c) ⋖
      W.twinState positive e B (e c) := by
    rw [hin, hout]
    exact Finset.covBy_iff_exists_insert.2 ⟨_, Finset.notMem_empty _, hins⟩
  let F : ∀ x, Cobordism (stateSmoothing (isPlanar_crossingTangle (positive x))
        (W.twinState positive e (insert c B) x))
      (stateSmoothing (isPlanar_crossingTangle (positive x))
        (W.twinState positive e B x)) := fun x =>
    if h : x = e c then h.symm ▸ stateSaddle (isPlanar_crossingTangle _) hcov
    else (hne x h) ▸ Cobordism.id _
  have hFc : F (e c) = stateSaddle (isPlanar_crossingTangle _) hcov := dif_pos rfl
  have hFne : ∀ x, ∀ h : x ≠ e c, F x = (hne x h) ▸ Cobordism.id _ := fun x h => dif_neg h
  refine ⟨F, isMirrorSaddle_crossings positive _ _ hne hcov F hFc hFne, fun x => ?_⟩
  by_cases hx : x = e c
  · subst hx
    refine hg.trans ((edgeEntry_eq (a := ((0 : Fin 1) :
      Fin (crossingTangle (positive (e c))).numCrossings)) _ hcov ?_).trans ?_)
    · rw [hin, hout, Finset.sdiff_empty]
      exact hins.symm
    · refine Eq.trans (congrArg (fun m : ℕ => (-1 : ℤ) ^ m • _) (Finset.card_eq_zero.2
        (Finset.filter_eq_empty_iff.2 fun u hu => absurd (hin ▸ hu) (Finset.notMem_empty u)))) ?_
      refine ((congrArg (· • _) (pow_zero (-1 : ℤ))).trans (one_smul ℤ _)).trans ?_
      exact Subtype.ext (congrArg (localClass _) hFc.symm)
  · refine (hg' x hx (hne x hx)).trans (Subtype.ext ?_)
    show _ = localClass _ (F x)
    rw [hFne x hx]
    generalize hne x hx = h
    revert h
    generalize W.twinState positive e B x = C
    rintro rfl
    rfl

theorem heq_mirrorHom_id {B B' : Finset (Fin W.code.numCrossings)}
    (g : W.mirrorObjects positive e B' ⟶
      W.besideObjects positive e ⟨stateSmoothing W.isPlanar B'⟩ B)
    (h₀ : g 0 = 𝟙 (⟨stateSmoothing W.isPlanar B'⟩ : UndottedCob ℤ b))
    (d : ∀ x, (⟨W.twinSmoothing positive e B' x⟩ : UndottedCob ℤ 4) ⟶
      ⟨W.twinSmoothing positive e B x⟩) (hd : ∀ x, g x.succ = d x) :
    ∀ i, HEq (mirrorHom (𝟙 (⟨stateSmoothing W.isPlanar B'⟩ : UndottedCob ℤ b)) d i) (g i) := by
  intro i
  induction i using Fin.cases with
  | zero =>
    exact HEq.trans (HEq.refl (𝟙 (⟨stateSmoothing W.isPlanar B'⟩ : UndottedCob ℤ b)))
      (heq_of_eq h₀).symm
  | succ x => exact HEq.trans (HEq.refl (d x)) (heq_of_eq (hd x)).symm

theorem stateCap_comp_saddle (hA : W.code.IsMirrorAlong e A)
    {B : Finset (Fin W.code.numCrossings)} {c : Fin W.code.numCrossings} (hc : c ∉ B)
    (g : W.mirrorObjects positive e (insert c B) ⟶
      W.besideObjects positive e ⟨stateSmoothing W.isPlanar (insert c B)⟩ B)
    (h₀ : g 0 = 𝟙 (⟨stateSmoothing W.isPlanar (insert c B)⟩ : UndottedCob ℤ b))
    (hg : g (e c).succ = edgeEntry ℤ (isPlanar_crossingTangle (positive (e c)))
      (W.twinState positive e (insert c B) (e c))
      (W.twinState positive e B (e c)))
    (hg' : ∀ x, x ≠ e c → ∀ h : W.twinState positive e (insert c B) x =
      W.twinState positive e B x, g x.succ = eqToHom (congrArg (fun S =>
        (⟨stateSmoothing (isPlanar_crossingTangle (positive x)) S⟩ : UndottedCob ℤ 4)) h)) :
    W.stateCap hA B ≫ (A.cobFunctor ℤ).map (W.besideMap positive e
        (UndottedCob.ofCobordism (stateSaddle W.isPlanar (Finset.covBy_insert hc))
          (isUndotted_stateSaddle W.isPlanar (Finset.covBy_insert hc)))) =
      W.stateCap hA (insert c B) ≫ (A.cobFunctor ℤ).map g := by
  obtain ⟨F, hF, hgF⟩ := W.exists_isMirrorSaddle hc (fun x => g x.succ) hg hg'
  refine (comp_map_eqToHom (A.cobFunctor ℤ) (W.mirrorObjects_eq positive e B)
      (W.besideObjects_eq positive e ⟨stateSmoothing W.isPlanar (insert c B)⟩ B)
      (mirrorCap W.isPlanar hA (W.isMirrorState_twinSmoothing positive e B))
      (mirrorHom (UndottedCob.ofCobordism (stateSaddle W.isPlanar (Finset.covBy_insert hc))
        (isUndotted_stateSaddle _ _)) fun _ => 𝟙 _)
      _ (W.heq_besideMap positive e _)).trans ?_
  refine (congrArg (· ≫ eqToHom _) (mirrorCap_comp_saddle W.isPlanar hA
    (W.isMirrorState_twinSmoothing positive e B)
    (W.isMirrorState_twinSmoothing positive e (insert c B))
    (Finset.covBy_insert hc) (Finset.insert_sdiff_cancel hc) hF)).trans ?_
  exact (comp_map_eqToHom (A.cobFunctor ℤ) (W.mirrorObjects_eq positive e (insert c B))
    (W.besideObjects_eq positive e ⟨stateSmoothing W.isPlanar (insert c B)⟩ B)
    (mirrorCap W.isPlanar hA (W.isMirrorState_twinSmoothing positive e (insert c B)))
    (mirrorHom (𝟙 _) fun y => UndottedCob.ofCobordism (F y) (hF.isUndotted y)) g
    (W.heq_mirrorHom_id g h₀ _ hgF)).symm

/-- The cappings of a tangle diagram and its mirror image. -/
def mirrorCapping (hA : W.code.IsMirrorAlong e A) :
    W.MirrorCapping positive e A where
  cap := W.stateCap hA
  bijective_bend := W.bijective_stateCap_comp hA
  dinatural _ _ hc := W.stateCap_comp_saddle hA hc

end DrawnTangle

end Canon
