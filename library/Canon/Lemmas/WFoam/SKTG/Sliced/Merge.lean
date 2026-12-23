import Canon.Lemmas.WFoam.SKTG.Sliced.Around

/-!
# Crossings and vertices drawn together

Neighbouring crossings and vertices of a plane diagram are drawn together: the edges between them
are contracted.

## Main definitions

* `WFoamB.SKTG.Sliced.Drawn`: planar families of words in which every half-edge occurs once.

## Main results

* `WFoamB.SKTG.Sliced.Drawn.contract`, `WFoamB.SKTG.Sliced.Drawn.erase`.
* `WFoamB.SKTG.IsDiagram.drawn`: the words of a plane diagram.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram

variable {D : Type*} {σ : D → D} {C C' : List (List D)} {p q w w' : List D} {x y : D}

/-- A planar family of words in which every half-edge occurs once. -/
structure Drawn (σ : D → D) (C : List (List D)) : Prop where
  flat : Flat σ C
  nodup : C.flatten.Nodup
  invol : ∀ x ∈ C.flatten, σ (σ x) = x ∧ σ x ≠ x

theorem Drawn.perm (h : Drawn σ C) (hC : C.Perm C') : Drawn σ C' :=
  ⟨h.flat.mono (fun _ hw => .inr (hC.subset hw)) fun _ hw => .inr (hC.symm.subset hw),
    hC.flatten.nodup_iff.1 h.nodup, fun x hx => h.invol x (hC.flatten.symm.subset hx)⟩

theorem Drawn.rotate (h : Drawn σ (w :: C)) (hw : w ~r w') : Drawn σ (w' :: C) := by
  have hp : (w :: C).flatten.Perm (w' :: C).flatten := hw.perm.append_right _
  refine ⟨?_, hp.nodup_iff.1 h.nodup, fun x hx => h.invol x (hp.symm.subset hx)⟩
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.1 hw
  rw [List.rotate_eq_drop_append_take hn]
  exact Flat.rotate (by rw [List.take_append_drop]; exact h.flat)

/-- Two neighbours are drawn together. -/
theorem Drawn.contract (h : Drawn σ ((p ++ x :: q) :: (y :: w) :: C)) (hxy : σ x = y) :
    Drawn σ ((p ++ (w ++ q)) :: C) := by
  subst hxy
  have hp : ((p ++ x :: q) :: (σ x :: w) :: C).flatten.Perm
      (x :: σ x :: ((p ++ (w ++ q)) :: C).flatten) := by
    classical
    refine List.perm_iff_count.2 fun y => ?_
    simp only [List.flatten_cons, List.count_append, List.count_cons]
    omega
  have hn := hp.nodup_iff.1 h.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  have hi := fun y hy => h.invol y (hp.symm.subset hy)
  refine ⟨?_, hn.2.2, fun y hy => hi y (.tail _ (.tail _ hy))⟩
  rw [← List.append_assoc]
  refine h.flat.contract (hi x (by simp)).1 (hi x (by simp)).2 fun v hv y hy => ?_
  have hy' : y ∈ ((p ++ (w ++ q)) :: C).flatten := by
    rw [← List.append_assoc]
    exact List.mem_flatten_of_mem hv hy
  exact ⟨(hi y (.tail _ (.tail _ hy'))).1, fun e => hn.1.2 (e ▸ hy'), fun e => hn.2.1 (e ▸ hy')⟩

/-- A loop between neighbouring half-edges is drawn together with its vertex. -/
theorem Drawn.erase (h : Drawn σ ((p ++ x :: y :: q) :: C)) (hxy : σ x = y) :
    Drawn σ ((p ++ q) :: C) := by
  subst hxy
  have hp : ((p ++ x :: σ x :: q) :: C).flatten.Perm (x :: σ x :: ((p ++ q) :: C).flatten) := by
    classical
    refine List.perm_iff_count.2 fun y => ?_
    simp only [List.flatten_cons, List.count_append, List.count_cons]
    omega
  have hn := hp.nodup_iff.1 h.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  have hi := fun y hy => h.invol y (hp.symm.subset hy)
  refine ⟨?_, hn.2.2, fun y hy => hi y (.tail _ (.tail _ hy))⟩
  refine h.flat.erase (hi x (by simp)).1 (hi x (by simp)).2 fun v hv y hy => ?_
  have hy' := List.mem_flatten_of_mem hv hy
  exact ⟨(hi y (.tail _ (.tail _ hy'))).1, fun e => hn.1.2 (e ▸ hy'), fun e => hn.2.1 (e ▸ hy')⟩

/-- The places around the crossing `c`, counterclockwise from below on the left. The strand that
comes from the left passes at `o`, it runs upwards when `a` holds, and the other one when `b`
holds. -/
def corners (o a b : Bool) (c : ℕ) : List Port :=
  [.inl (pieceMark o c, !a), .inl (pieceMark (!o) c, !b), .inl (pieceMark o c, a),
    .inl (pieceMark (!o) c, b)]

theorem isRotated_corners (o a b : Bool) (c : ℕ) :
    aroundCrossing (o == (a == b)) c ~r corners o a b c := by
  cases o <;> cases a <;> cases b <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

end Sliced

open Sliced

theorem IsDiagram.drawn {d : Diagram Bool} (h : IsDiagram d) :
    Drawn (across d) (tangleEnds d :: around d) :=
  ⟨h.flat, h.isPlain.places_perm.nodup_iff.2 (nodup_ports d), fun _ hx =>
    (h.isPlain.across_mem (h.isPlain.places_perm.subset hx)).2⟩

end WFoamB.SKTG
