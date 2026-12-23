import Canon.Lemmas.WFoam.Diagram
import Canon.Lemmas.WFoam.ArrowOnSkeleton
import Canon.WFoam.ArrowFoam

/-!
# The values of a homomorphic family on foam diagrams

A family of maps from the foams of every skeleton to sequences of classes of arrow diagrams
that commutes with the operations of a presented circuit algebra of foams has a value on every
generated foam diagram, the value on its class. This file follows this value through the
operations on diagrams: the action of a wiring diagram on no, one or two diagrams and the
auxiliary operations. A family need commute only with some of them: the expansions of orientable
foams commute with wenjugation on foams without caps only.

* `WFoamB.FoamValue.IsOpCompatible`: a family that commutes with the operations, with values
  in the classes of valid diagrams.
* `WFoamB.FoamValue.HasValue`: the sequence is the value of the family on the diagram.
* `WFoamB.FoamValue.isOpCompatible_wTF`, `WFoamB.FoamValue.isOpCompatible_wTFo`: a morphism
  from the w-tangled foams, or a family on the orientable w-tangled foams that commutes with
  the wiring diagrams and some auxiliary operations, is such a family.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The classes of the combinations of valid arrow diagrams. -/
noncomputable def validClasses : Submodule K (Raw K o) :=
  (Finsupp.supported K K {d : Diagram Unit | d.Valid}).map (mk K o)

/-- A combination of valid diagrams gives a class of valid diagrams. -/
theorem mk_mem_validClasses {c : Diagram Unit →₀ K} (hc : ∀ d ∈ c.support, d.Valid) :
    mk K o c ∈ validClasses K o :=
  Submodule.mem_map_of_mem hc

/-- Disjoint union with the empty diagram fixes the classes of valid diagrams. -/
theorem juxt_of_empty {x : Raw K o} (hx : x ∈ validClasses K o) :
    juxt K o x (of K o Diagram.empty) = x := by
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hx
  unfold of
  rw [juxt_mk]
  congr 1
  conv_lhs => rw [← c.sum_single]
  conv_rhs => rw [← c.sum_single]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [juxtLin_single_single_of_valid K (hc hd) Diagram.valid_empty, Diagram.juxt_empty, mul_one]

end ArrowSpace

namespace FoamValue

open ArrowSpace

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool} {K : Type*} [Field K] {o : Bool}
  (c : κ → (End ⊕ End ⊕ End) ⊕ Unit) (allowed : κ → Prop)

/-- A family of maps `Z` from the foams of every skeleton to sequences of classes of arrow
diagrams commutes with the operations: with the action of the wiring diagrams and, the
auxiliary operation `i` acting on arrow diagrams as `c i`, with the allowed auxiliary
operations; and its values are classes of valid diagrams. -/
structure IsOpCompatible
    (Z : ∀ β : (presentedSig M u G).Kind, (presented M u G).Obj β → ℕ → Raw K o) : Prop where
  /-- It commutes with the wiring diagrams. -/
  wire : ∀ (D : (Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) ×
      List (GenSkeleton M u G))
    (x : ∀ i : Fin D.2.length, (presented M u G).Obj (D.2.get i)),
      Z _ ((presented M u G).op (Sum.inl D) x) = ArrowSpace.wire K o D.1.2.2 fun i => Z _ (x i)
  /-- It commutes with the allowed auxiliary operations. -/
  aux : ∀ (i : κ × GenSkeleton M u G) (x : (presented M u G).Obj i.2) (m : ℕ), allowed i.1 →
    Z _ ((presented M u G).op (Sum.inr i) fun j => Fin.cases x (fun l => l.elim0) j) m =
      ArrowSpace.aux K o (c i.1) (Z _ x m)
  /-- Its values are classes of valid diagrams. -/
  valid : ∀ β x m, Z β x m ∈ validClasses K o

variable (Z : ∀ β : (presentedSig M u G).Kind, (presented M u G).Obj β → ℕ → Raw K o)

/-- The sequence `y` is the value of `Z` on the foam diagram `d`: the class of `d` is a foam,
and `y` is its image. -/
def HasValue (d : Diagram Bool) (y : ℕ → Raw K o) : Prop :=
  ∃ (β : (presentedSig M u G).Kind) (x : (presented M u G).Obj β),
    x.1 = Quot.mk _ d ∧ Z β x = y

variable {Z} {c} {allowed}

/-- Congruent diagrams have the same values. -/
theorem HasValue.congr {d d' : Diagram Bool} {y : ℕ → Raw K o} (h : HasValue Z d y)
    (hd : Cong M u d d') : HasValue Z d' y := by
  obtain ⟨β, x, hx, rfl⟩ := h
  exact ⟨β, x, hx.trans (Quot.sound hd), rfl⟩

/-- A diagram has only one value. -/
theorem HasValue.unique {d : Diagram Bool} {y y' : ℕ → Raw K o} (h : HasValue Z d y)
    (h' : HasValue Z d y') : y = y' := by
  obtain ⟨β, x, hx, rfl⟩ := h
  obtain ⟨β', x', hx', rfl⟩ := h'
  obtain rfl : β = β' :=
    Subtype.ext (x.2.2.symm.trans ((congrArg FoamClass.skeleton (hx.trans hx'.symm)).trans x'.2.2))
  obtain rfl : x = x' := Subtype.ext (hx.trans hx'.symm)
  rfl

/-- The value on a foam is the value on each of its diagrams. -/
theorem hasValue_of_eq {β : (presentedSig M u G).Kind} (x : (presented M u G).Obj β)
    {d : Diagram Bool} (hx : x.1 = Quot.mk _ d) : HasValue Z d (Z β x) :=
  ⟨β, x, hx, rfl⟩

/-- A generator has the value of its class. -/
theorem hasValue_gen (g : γ) :
    HasValue Z (G g) (Z _ (presentedGen M u G g).2) :=
  ⟨_, _, rfl, rfl⟩

/-- Every generated diagram has a value. -/
theorem exists_hasValue {d : Diagram Bool} (h : Generated G u d) : ∃ y, HasValue Z d y :=
  ⟨_, ⟨_, Quot.mk _ d, ⟨d, h, rfl⟩, rfl⟩, ⟨Quot.mk _ d, ⟨d, h, rfl⟩, rfl⟩, rfl, rfl⟩

variable (hZ : IsOpCompatible c allowed Z)

include hZ in
include hZ in
/-- The value of a wiring diagram without inputs on the empty diagram: it has no terms of
positive degree. -/
theorem hasValue_rewire_empty {out : List Bool} (D : WiringDiagram [] out) :
    HasValue Z (properOp (Diagram.rewire D) Diagram.empty)
      (fun m => if m = 0 then ArrowSpace.rewire K o D (of K o Diagram.empty) else 0) := by
  refine ⟨_, (presented M u G).op (Sum.inl (⟨[], out, D⟩, [])) fun i => i.elim0, rfl, ?_⟩
  refine (hZ.wire (⟨[], out, D⟩, []) _).trans ?_
  funext m
  unfold ArrowSpace.wire
  cases m with
  | zero => simp [ArrowSpace.juxtAll]
  | succ m => simp [ArrowSpace.juxtAll]

include hZ in
/-- The value of a wiring diagram with one input. -/
theorem HasValue.rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    {d : Diagram Bool} {y : ℕ → Raw K o} (h : HasValue Z d y) :
    HasValue Z (properOp (Diagram.rewire D) d) (fun m => ArrowSpace.rewire K o D (y m)) := by
  obtain ⟨β, x, hx, rfl⟩ := h
  refine ⟨_, (presented M u G).op (Sum.inl (⟨ins, out, D⟩, [β]))
    (fun i => Fin.cases (motive := fun i => (presented M u G).Obj ([β].get i)) x
      (fun l => l.elim0) i), ?_, ?_⟩
  · change FoamClass.rewire D (FoamClass.juxt x.1 (Quot.mk _ Diagram.empty)) = _
    rw [hx]
    change Quot.mk _ (properOp (Diagram.rewire D) (properJuxt d Diagram.empty)) = _
    rw [properJuxt_empty, properOp_proper]
  · refine (hZ.wire (⟨ins, out, D⟩, [β]) _).trans ?_
    funext m
    unfold ArrowSpace.wire
    refine (Finset.sum_congr (Finset.Nat.antidiagonalTuple_one m) fun _ _ => rfl).trans ?_
    refine (Finset.sum_singleton _ _).trans ?_
    change ArrowSpace.rewire K o D (juxt K o (Z β x m) (of K o Diagram.empty)) = _
    rw [juxt_of_empty K o (hZ.valid β x m)]

include hZ in
/-- The value of a wiring diagram with two inputs. -/
theorem HasValue.rewire_two {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) {d d' : Diagram Bool} {y y' : ℕ → Raw K o}
    (h : HasValue Z d y) (h' : HasValue Z d' y') :
    HasValue Z (properOp (Diagram.rewire D) (properJuxt d d'))
      (fun m => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        ArrowSpace.rewire K o D (juxt K o (y p.1) (y' p.2))) := by
  obtain ⟨β, x, hx, rfl⟩ := h
  obtain ⟨β', x', hx', rfl⟩ := h'
  refine ⟨_, (presented M u G).op (Sum.inl (⟨ins, out, D⟩, [β, β']))
    (fun i => Fin.cases (motive := fun i => (presented M u G).Obj ([β, β'].get i)) x
      (fun j => Fin.cases (motive := fun j => (presented M u G).Obj ([β, β'].get j.succ)) x'
        (fun l => l.elim0) j) i), ?_, ?_⟩
  · change FoamClass.rewire D
      (FoamClass.juxt x.1 (FoamClass.juxt x'.1 (Quot.mk _ Diagram.empty))) = _
    rw [hx, hx']
    change Quot.mk _ (properOp (Diagram.rewire D)
      (properJuxt d (properJuxt d' Diagram.empty))) = _
    rw [properJuxt_empty, properJuxt_proper_right]
  · refine (hZ.wire (⟨ins, out, D⟩, [β, β']) _).trans ?_
    funext m
    unfold ArrowSpace.wire
    refine (Finset.sum_congr (Finset.Nat.antidiagonalTuple_two m) fun _ _ => rfl).trans ?_
    refine (Finset.sum_map _ _ _).trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    change ArrowSpace.rewire K o D
      (juxt K o (Z β x p.1) (juxt K o (Z β' x' p.2) (of K o Diagram.empty))) = _
    rw [juxt_of_empty K o (hZ.valid β' x' p.2)]

include hZ in
/-- The value of an auxiliary operation. -/
theorem HasValue.aux (i : κ) (hi : allowed i) {d : Diagram Bool} {y : ℕ → Raw K o}
    (h : HasValue Z d y) :
    HasValue Z (properOp (u i) d) (fun m => ArrowSpace.aux K o (c i) (y m)) := by
  obtain ⟨β, x, hx, rfl⟩ := h
  refine ⟨_, (presented M u G).op (Sum.inr (i, β))
    fun j => Fin.cases x (fun l => l.elim0) j, ?_, ?_⟩
  · change FoamClass.aux i x.1 = _
    rw [hx]
    rfl
  · funext m
    exact hZ.aux (i, β) x m hi

/-- A morphism from the w-tangled foams to their arrow diagrams commutes with the operations. -/
theorem isOpCompatible_wTF {K : Type*} [Field K]
    {Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
    (hZ : AlgStructure.IsHom wTF (Asw K) Z) :
    IsOpCompatible (M := WRel) (u := foamAux) (G := foamGen) (K := K) (o := false) Sum.inl
      (fun _ => True) fun β x m => (Z β x m).1 where
  wire D x := funext fun m => congrArg Subtype.val (congrFun (hZ (Sum.inl D) x) m)
  aux i x m _ := congrArg Subtype.val (congrFun (hZ (Sum.inr i) _) m)
  valid β x m := by
    obtain ⟨c, hx, hc⟩ := exists_mk_eq_of_mem_part_false K β m (Z β x m).2
    exact hx ▸ mk_mem_validClasses K false fun d hd => (hc d hd).1

/-- A family on the orientable w-tangled foams that commutes with the wiring diagrams and with
the allowed auxiliary operations commutes with them. -/
theorem isOpCompatible_wTFo {K : Type*} [Field K]
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (allowed : (End ⊕ End ⊕ End) ⊕ Unit → Prop)
    (hZ : ∀ (β : oSkeletonSig.Op)
      (a : ∀ i : Fin (oSkeletonSig.dom β).length, wTFo.Obj ((oSkeletonSig.dom β).get i)),
      (∀ i s, β = Sum.inr (i, s) → allowed i) →
        Z (oSkeletonSig.cod β) (wTFo.op β a) = (Aswo K).op β (fun i => Z _ (a i))) :
    IsOpCompatible (M := ORel) (u := ofoamAux) (G := fun g => foamGen (Sum.inl g)) (K := K)
      (o := true) id allowed fun β x m => (Z β x m).1 where
  wire D x := funext fun m =>
    congrArg Subtype.val (congrFun (hZ (Sum.inl D) x fun _ _ e => absurd e Sum.inl_ne_inr) m)
  aux i x m hi := congrArg Subtype.val
    (congrFun (hZ (Sum.inr i) _ fun j s e => show allowed j by cases e; exact hi) m)
  valid β x m := by
    obtain ⟨c, hx, hc⟩ := exists_mk_eq_of_mem_part_true K β m (Z β x m).2
    exact hx ▸ mk_mem_validClasses K true fun d hd => (hc d hd).1

end FoamValue

end WFoamB
