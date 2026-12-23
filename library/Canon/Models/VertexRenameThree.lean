import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space


namespace VertexRenameThree

open JacobiDiagram (HalfEdge)

def vrPerm (f : Equiv.Perm ℕ) (r : ℕ → Fin 3) : Equiv.Perm (HalfEdge (.twist 0) (Fin 3)) where
  toFun
    | .inner v k => .inner (f v) (k + r v)
    | .leg y n => .leg y n
    | .foot j t => .foot j t
  invFun
    | .inner v k => .inner (f.symm v) (k - r (f.symm v))
    | .leg y n => .leg y n
    | .foot j t => .foot j t
  left_inv := by
    rintro (_ | _ | _) <;> simp only [Equiv.symm_apply_apply, add_sub_cancel_right]
  right_inv := by
    rintro (_ | _ | _) <;> simp only [Equiv.apply_symm_apply, sub_add_cancel]

theorem isIso_of_vrPerm {D D' : JacobiDiagram (.twist 0) (Fin 3)} (f : Equiv.Perm ℕ)
    (r : ℕ → Fin 3) (h : JacobiDiagram.IsRelabel (vrPerm f r) D D') :
    JacobiDiagram.IsIso D D' :=
  ⟨vrPerm f r, h, fun v => ⟨f v, r v, fun _ => rfl⟩, fun _ n => ⟨n, rfl⟩,
    fun _ t => t, fun j => j.elim (fun i => i.elim0) (fun i => i.elim0), fun a => a.elim0,
    fun j => j.elim (fun i => i.elim0) (fun i => i.elim0)⟩

def pairOf (l : List (HalfEdge (.twist 0) (Fin 3) × HalfEdge (.twist 0) (Fin 3)))
    (e : HalfEdge (.twist 0) (Fin 3)) : HalfEdge (.twist 0) (Fin 3) :=
  match l.find? (·.1 = e) with
  | some x => x.2
  | none => match l.find? (·.2 = e) with
    | some x => x.1
    | none => e

def endsOf (l : List (HalfEdge (.twist 0) (Fin 3) × HalfEdge (.twist 0) (Fin 3))) :
    Finset (HalfEdge (.twist 0) (Fin 3)) :=
  (l.map Prod.fst ++ l.map Prod.snd).toFinset

theorem perm_three_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 2 * Equiv.swap 0 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 0 2 ∨
      σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 := by
  revert σ
  decide

end VertexRenameThree
