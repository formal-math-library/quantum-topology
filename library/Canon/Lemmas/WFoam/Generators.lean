import Canon.Lemmas.WFoam.Diagram

/-!
# The generators of a presented circuit algebra

Every object of a circuit algebra presented by generators and relations arises from the generators
by the operations.  So every w-tangled foam is a composite of crossings, vertices, caps and wens.

## Main results

* `WFoamB.presented_induction`
* `WFoamB.wTF.induction` and `WFoamB.wTFo.induction`
-/

namespace WFoamB

open Diagram

variable {σ κ γ : Type} {M : Diagram σ → Diagram σ → Prop} {u : κ → Diagram σ → Diagram σ}
  {G : γ → Diagram σ}

/-- There is a wiring diagram without inputs that changes nothing. -/
theorem exists_rewire_eq (σ : Type) :
    ∃ D : WiringDiagram [] [], ∀ d : Diagram σ, rewire D d = d := by
  refine ⟨WiringDiagram.ofList [] 0 (by decide), fun d => ?_⟩
  have hM : (Mark.map fun c => c) = id := funext fun x => by rcases x with (_ | _) | _ <;> rfl
  have hE : (End.map (fun i => i) (fun v => v) fun c => c) = id :=
    funext fun x => by rcases x with _ | _ | _ <;> rfl
  have h : juxt empty d = d := by
    obtain ⟨_, _, _, _, _, _⟩ := d
    simp [juxt, empty, mk, ends, vertices, caps, strands, loops, chords, hM, hE]
    rfl
  unfold rewire
  split_ifs
  · exact h
  · rfl

/-- **The generators generate**: a property that holds for the generators of a presented circuit
algebra and passes from the inputs of each operation to its output holds for every object. -/
theorem presented_induction {P : ∀ α, (presented M u G).Obj α → Prop}
    (gen : ∀ g, P _ (presentedGen M u G g).2)
    (op : ∀ β a, (∀ i, P _ (a i)) → P _ ((presented M u G).op β a))
    {α : (presentedSig M u G).Kind} (x : (presented M u G).Obj α) : P α x := by
  obtain ⟨D, hD⟩ := exists_rewire_eq σ
  have tr {α β : (presentedSig M u G).Kind} (x : (presented M u G).Obj α)
      (y : (presented M u G).Obj β) (h : x.1 = y.1) (hx : P α x) : P β y := by
    obtain rfl : α = β :=
      Subtype.ext (x.2.2.symm.trans ((congrArg FoamClass.skeleton h).trans y.2.2))
    exact (Subtype.ext h : x = y) ▸ hx
  have hP (d : Diagram σ) : properOp (rewire D) d = d.proper := by simp [properOp, hD]
  obtain ⟨_, ⟨d, hd, rfl⟩, hs⟩ := x
  suffices H : ∃ (β : _) (y : (presented M u G).Obj β), y.1 = Quot.mk _ d ∧ P β y by
    obtain ⟨β, y, hy, h⟩ := H
    exact tr y _ hy h
  refine hd (fun d => ∃ (β : _) (y : (presented M u G).Obj β), y.1 = Quot.mk _ d ∧ P β y)
    (fun g => ⟨_, (presentedGen M u G g).2, rfl, gen g⟩) ?_ ?_ ?_ ?_
  · exact ⟨_, _, congrArg (Quot.mk _) ((hP empty).trans proper_empty),
      op (Sum.inl (⟨[], [], D⟩, [])) (fun i => i.elim0) fun i => i.elim0⟩
  · rintro a b ⟨α, x, hx, h⟩ ⟨β, y, hy, h'⟩
    refine ⟨_, _, ?_, op (Sum.inl (⟨[], [], D⟩, [α, β]))
      (fun | ⟨0, _⟩ => x | ⟨1, _⟩ => y) (fun | ⟨0, _⟩ => h | ⟨1, _⟩ => h')⟩
    change FoamClass.rewire D (FoamClass.juxt x.1 (FoamClass.juxt y.1 (Quot.mk _ empty))) = _
    rw [hx, hy]
    refine congrArg (Quot.mk _) ((hP _).trans ?_)
    rw [properJuxt_empty, properJuxt_proper_right, proper_of_valid (valid_properJuxt a b)]
  · rintro ins out W a ⟨α, x, hx, h⟩
    refine ⟨_, _, ?_, op (Sum.inl (⟨ins, out, W⟩, [α])) (fun | ⟨0, _⟩ => x) (fun | ⟨0, _⟩ => h)⟩
    change FoamClass.rewire W (FoamClass.juxt x.1 (Quot.mk _ empty)) = _
    rw [hx]
    refine congrArg (Quot.mk _) ?_
    rw [properJuxt_empty, properOp_proper]
  · rintro i a ⟨α, x, hx, h⟩
    refine ⟨_, _, ?_, op (Sum.inr (i, α)) (fun | ⟨0, _⟩ => x) (fun | ⟨0, _⟩ => h)⟩
    exact congrArg (FoamClass.aux i) hx

/-- **Every w-tangled foam is a composite of crossings, vertices, caps and wens**: a property that
holds for them and passes from the inputs of each operation to its output holds for every foam. -/
theorem wTF.induction {P : ∀ α, wTF.Obj α → Prop} (gen : ∀ g, P _ (wTF.gen g).2)
    (op : ∀ β a, (∀ i, P _ (a i)) → P _ (wTF.op β a)) {α : skeletonSig.Kind} (x : wTF.Obj α) :
    P α x :=
  presented_induction gen op x

/-- **Every orientable w-tangled foam is a composite of crossings, vertices and caps**: a property
that holds for them and passes from the inputs of each operation to its output holds for every
foam. -/
theorem wTFo.induction {P : ∀ α, wTFo.Obj α → Prop} (gen : ∀ g, P _ (wTFo.gen g).2)
    (op : ∀ β a, (∀ i, P _ (a i)) → P _ (wTFo.op β a)) {α : oSkeletonSig.Kind} (x : wTFo.Obj α) :
    P α x :=
  presented_induction gen op x

end WFoamB
