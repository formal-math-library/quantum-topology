import Canon.Lemmas.StrandChord.LiftsChoice

/-!
# Liftings to parallel copies of one strand

When all the strands `κ` lie over one strand, a set of chords lying over a raw chord set `T` is
given by the choice of a strand for every end point of `T`, and every choice occurs once.

* `StrandChord.Diagram.cablePoint`: the point over an end point of `T` on its chosen strand.
* `StrandChord.Diagram.sum_rawLifts_const`: a sum over the sets of chords lying over `T` is a sum
  over the maps from the end points of `T` to the strands.
-/

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ] [Inhabited κ]

/-- The point over `x` on the strand that `g` chooses for it: the height is kept. A point that
is not an end point of `T` is put on the default strand. -/
def cablePoint (T : Finset (Sym2 (ι × ℕ))) (g : {x // x ∈ Raw.points T} → κ) (x : ι × ℕ) :
    κ × ℕ :=
  (if h : x ∈ Raw.points T then g ⟨x, h⟩ else default, x.2)

omit [DecidableEq κ] [Fintype κ] in
/-- The point over an end point `x` of `T` lies on the strand that `g` chooses for `x`. -/
theorem cablePoint_fst (T : Finset (Sym2 (ι × ℕ))) (g : {x // x ∈ Raw.points T} → κ)
    {x : ι × ℕ} (hx : x ∈ Raw.points T) : (cablePoint T g x).1 = g ⟨x, hx⟩ := by
  unfold cablePoint
  rw [dif_pos hx]

variable [Subsingleton ι]

omit [DecidableEq κ] [Fintype κ] in
/-- On one strand a point is given by its height, so the points over different points are
different. -/
theorem cablePoint_injective (T : Finset (Sym2 (ι × ℕ))) (g : {x // x ∈ Raw.points T} → κ) :
    Function.Injective (cablePoint T g) := fun x y h => by
  have h2 : (cablePoint T g x).2 = (cablePoint T g y).2 := congrArg Prod.snd h
  exact Prod.ext (Subsingleton.elim _ _) h2

omit [Fintype κ] [Subsingleton ι] in
/-- The images of the chords of `T` are the chords of `T` with every end point moved to its
chosen strand. -/
theorem image_cablePoint (T : Finset (Sym2 (ι × ℕ))) (g : {x // x ∈ Raw.points T} → κ) :
    T.image (Sym2.map (cablePoint T g)) = moveEnds T g := by
  have hp : ∀ x : {x // x ∈ Raw.points T}, cablePoint T g x.1 = (g x, x.1.2) := fun x =>
    Prod.ext (cablePoint_fst T g x.2) rfl
  ext c
  rw [Finset.mem_image, mem_moveEnds]
  constructor
  · rintro ⟨d, hd, rfl⟩
    induction d using Sym2.ind with
    | _ x y =>
      have hx : x ∈ Raw.points T := Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_left x y⟩
      have hy : y ∈ Raw.points T := Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_right x y⟩
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hd, by rw [Sym2.map_mk, ← hp ⟨x, hx⟩, ← hp ⟨y, hy⟩]⟩
  · rintro ⟨x, y, hd, rfl⟩
    exact ⟨_, hd, by rw [Sym2.map_mk, hp, hp]⟩

/-- The chords of `T` with their end points moved to the strands chosen by `g` lie over `T`. -/
theorem image_cablePoint_mem_rawLifts (i₀ : ι) (T : Finset (Sym2 (ι × ℕ)))
    (g : {x // x ∈ Raw.points T} → κ) :
    T.image (Sym2.map (cablePoint T g)) ∈ rawLifts (fun _ : κ => some i₀) T :=
  image_cablePoint T g ▸ moveEnds_mem_rawLifts _ fun _ => congrArg some (Subsingleton.elim _ _)

/-- A sum over the sets of chords lying over a valid raw chord set on one strand, along the map
that puts all the strands `κ` over that strand, is a sum over the choices of a strand for every
end point. -/
theorem sum_rawLifts_const {M : Type*} [AddCommMonoid M] (i₀ : ι) {T : Finset (Sym2 (ι × ℕ))}
    (hT : Raw.IsValid T) (F : Finset (Sym2 (κ × ℕ)) → M) :
    ∑ S ∈ rawLifts (fun _ : κ => some i₀) T, F S =
      ∑ g : {x // x ∈ Raw.points T} → κ, F (T.image (Sym2.map (cablePoint T g))) := by
  let f : κ → Option ι := fun _ => some i₀
  have hg (g : {x // x ∈ Raw.points T} → κ) (x : {x // x ∈ Raw.points T}) :
      f (g x) = some x.1.1 := congrArg some (Subsingleton.elim _ _)
  simp only [image_cablePoint]
  refine (Finset.sum_bij (fun g _ => moveEnds T g) (fun g _ => moveEnds_mem_rawLifts f (hg g))
    (fun g _ g' _ h => eq_of_moveEnds_eq f (hg g) (hg g') h) (fun S hS => ?_) fun _ _ => rfl).symm
  obtain ⟨g, -, h⟩ := exists_moveEnds_eq f hT hS
  exact ⟨g, Finset.mem_univ g, h⟩

end Diagram

end StrandChord
