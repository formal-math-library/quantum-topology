/-
Every tangle diagram is a planar diagram with end points joined.
-/
import Canon.Lemmas.Links3.Tangle.BesideCode
import Canon.Lemmas.Links3.Tangle.CutOpen

/-!
# Cutting a tangle diagram open to a planar one

Every raw code of a tangle diagram can be cut open to a planar code: its crossings are placed side
by side, without any arcs between them.  A planar part of the diagram may be kept as it is.  So
every raw code arises from a planar code by joining end points.

## Main results

* `Published3.Links.TangleMoves.exists_isPiece`: any crossings of a diagram, side by side, form a
  planar part of the diagram.
* `Published3.Links.TangleMoves.IsPiece.exists_joinsVia_beside`: every raw code is a planar code
  with end points joined.
-/

open TangleB RawPD Diagram

namespace Published3.Links.TangleMoves

variable {a b k l : ℕ} {E : RawPD a b}

/-- **Two parts of a diagram, side by side**, are a part of the diagram. -/
theorem isPiece_beside {S : RawPD k 0} {T : RawPD l 0} {f : S.Crossing → E.Crossing}
    {r : S.Crossing → ZMod 4} {F : S.Dart → E.Dart} {f' : T.Crossing → E.Crossing}
    {r' : T.Crossing → ZMod 4} {F' : T.Dart → E.Dart} (h : IsPiece E S f r F)
    (h' : IsPiece E T f' r' F') (hf : ∀ x y, f x ≠ f' y)
    (hF : ∀ q q', F (Sum.inr q) ≠ F' (Sum.inr q')) :
    IsPiece E (beside S T) (Fin.append f f') (Fin.append r r')
      (fun u => Sum.elim F F' ((besideEquiv S T).symm u)) := by
  have hu (u : S.Dart ⊕ T.Dart) :
      Sum.elim F F' ((besideEquiv S T).symm (besideEquiv S T u)) = Sum.elim F F' u :=
    congrArg (Sum.elim F F') ((besideEquiv S T).symm_apply_apply u)
  have hinr (q : Fin (k + l) ⊕ Fin 0) :
      (∃ i, Sum.inr q = besideEquiv S T (Sum.inl (Sum.inr i))) ∨
        ∃ i, Sum.inr q = besideEquiv S T (Sum.inr (Sum.inr i)) := by
    rcases q with q | q
    · exact Fin.addCases (fun i => Or.inl ⟨Sum.inl i, rfl⟩) (fun i => Or.inr ⟨Sum.inl i, rfl⟩) q
    · exact q.elim0
  refine ⟨Fin.append_injective_iff.2 ⟨h.injective, h'.injective, hf⟩, ?_, fun u => ?_,
    fun q q' hq => ?_, fun q q' hq => ?_, ?_⟩
  · rintro ⟨x, i⟩
    refine Fin.addCases (fun x => ?_) (fun x => ?_) x
    · rw [Fin.append_left, Fin.append_left, ← h.apply_inl (x, i)]
      exact hu (Sum.inl (Sum.inl (x, i)))
    · rw [Fin.append_right, Fin.append_right, ← h'.apply_inl (x, i)]
      exact hu (Sum.inr (Sum.inl (x, i)))
  · obtain ⟨u, rfl⟩ := (besideEquiv S T).surjective u
    rw [edge_besideEquiv, hu, hu]
    rcases u with u | u
    · exact h.apply_edge u
    · exact h'.apply_edge u
  · rcases hinr q with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases hinr q' with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
      rw [hi, hj, hu, hu] at hq <;>
      apply Sum.inr_injective (α := (beside S T).Crossing × ZMod 4) <;> rw [hi, hj]
    · rw [h.inr_injective i j hq]
    · exact absurd hq (hF i j)
    · exact absurd hq.symm (hF j i)
    · rw [h'.inr_injective i j hq]
  · rcases hinr q with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rw [hi, edge_besideEquiv] at hq <;> rw [hi, hu]
    · rcases hj : S.edge (Sum.inr i) with j | j
      · rw [Sum.map_inl, hj] at hq
        exact absurd hq Sum.inl_ne_inr
      · exact h.apply_inr i j hj
    · rcases hj : T.edge (Sum.inr i) with j | j
      · rw [Sum.map_inr, hj] at hq
        exact absurd hq Sum.inl_ne_inr
      · exact h'.apply_inr i j hj
  · rintro ⟨x, i⟩
    refine Fin.addCases (fun x => ?_) (fun x => ?_) x
    · rw [Fin.append_left, Fin.append_left, ← h.isOver (x, i)]
      exact isOver_beside_left S T x i
    · rw [Fin.append_right, Fin.append_right, ← h'.isOver (x, i)]
      exact isOver_beside_right S T x i

/-- The end points of two parts without a common crossing have different labels, if all end points
of the first part are joined to crossings. -/
theorem IsPiece.inr_ne {S : RawPD k 0} {T : RawPD l 0} {f : S.Crossing → E.Crossing}
    {r : S.Crossing → ZMod 4} {F : S.Dart → E.Dart} {f' : T.Crossing → E.Crossing}
    {r' : T.Crossing → ZMod 4} {F' : T.Dart → E.Dart} (h : IsPiece E S f r F)
    (h' : IsPiece E T f' r' F') (hf : ∀ x y, f x ≠ f' y)
    (hS : ∀ q, ∃ x, S.edge (Sum.inr q) = Sum.inl x) (q : Fin k ⊕ Fin 0) (q' : Fin l ⊕ Fin 0) :
    F (Sum.inr q) ≠ F' (Sum.inr q') := by
  intro hq
  obtain ⟨x, hx⟩ := hS q
  have h₁ := h.apply_edge (Sum.inr q)
  rw [hx, h.apply_inl, hq, ← h'.apply_edge] at h₁
  rcases hy : T.edge (Sum.inr q') with y | y
  · rw [hy, h'.apply_inl] at h₁
    exact hf _ _ (congrArg Prod.fst (Sum.inl_injective h₁))
  · obtain ⟨p, hp⟩ := h'.apply_inr y q' (by rw [← hy, T.edge_edge])
    rw [hy, hp] at h₁
    exact Sum.inl_ne_inr h₁

/-! ### Small planar codes -/

/-- The code without crossings and end points, with `n` closed components. -/
def emptyCode (n : ℕ) : RawPD 0 0 where
  numCrossings := 0
  edge := id
  edge_edge := by decide
  edge_ne := by decide
  oddOver := Fin.elim0
  loops := n

/-- The code without crossings and end points is planar. -/
theorem isPlanar_emptyCode (n : ℕ) : (emptyCode n).IsPlanar := by
  change (emptyCode 0).IsPlanar
  decide

/-- The code of a single arc, whose two ends are the end points. -/
def capCode : RawPD 2 0 where
  numCrossings := 0
  edge := Sum.map id (Sum.map Fin.rev id)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := Fin.elim0
  loops := 0

/-- The code of a single arc is planar. -/
theorem isPlanar_capCode : capCode.IsPlanar := by
  decide

/-- The code of a single crossing, whose four ends are joined to the end points. -/
def crossingCode (o : Bool) : RawPD 4 0 where
  numCrossings := 1
  edge := Sum.elim (fun x => Sum.inr (Sum.inl x.2)) (Sum.elim (fun i => Sum.inl (0, i)) Fin.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver _ := o
  loops := 0

/-- The code of a single crossing is planar. -/
theorem isPlanar_crossingCode (o : Bool) : (crossingCode o).IsPlanar := by
  refine isPlanar_of_faces (F := Fin 4)
    (Sum.elim (fun x => x.2) (Sum.elim (fun i => i + 1) Fin.elim0)) (by revert o; decide)
    (by revert o; decide) fun z ⟨_, h⟩ => ?_
  let w (i : Fin 4) : ℤ := z (Sum.inl ((0 : Fin 1), i))
  have hw : ∑ i, w i = 0 := h (0 : Fin 1)
  rw [Fin.sum_univ_four] at hw
  have key (i : Fin 4) : w i = ![0, -w 0, -w 0 - w 1, w 3] i -
      ![0, -w 0, -w 0 - w 1, w 3] (i + 1) := by
    fin_cases i <;> simp
    omega
  refine ⟨![0, -w 0, -w 0 - w 1, w 3], ?_⟩
  rintro ⟨c, i⟩
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact key i

/-! ### Cutting a diagram open -/

/-- The empty code is a part of every diagram. -/
theorem isPiece_emptyCode (E : RawPD a b) (n : ℕ) :
    IsPiece E (emptyCode n) (fun x => x.elim0) (fun _ => 0)
      (Sum.elim (fun x => x.1.elim0) (Sum.elim Fin.elim0 Fin.elim0)) := by
  refine ⟨fun x => x.elim0, fun x => x.1.elim0, ?_, ?_, ?_, fun x => x.1.elim0⟩
  · rintro (x | x | x)
    exacts [x.1.elim0, x.elim0, x.elim0]
  · rintro (x | x)
    exacts [x.elim0, x.elim0]
  · rintro (x | x)
    exacts [x.elim0, x.elim0]

/-- A single crossing is a part of the diagram. -/
theorem isPiece_crossingCode (E : RawPD a b) (c : E.Crossing) :
    IsPiece E (crossingCode (E.oddOver c)) (fun _ => c) (fun _ => 0)
      (Sum.elim (fun x => Sum.inl (c, x.2)) (Sum.elim (fun i => E.edge (Sum.inl (c, i)))
        Fin.elim0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x y _ => Subsingleton.elim (α := Fin 1) x y
  · exact fun x => congrArg (fun i => Sum.inl (c, i)) (add_zero (M := ZMod 4) x.2).symm
  · rintro (x | x | x)
    exacts [rfl, (E.edge_edge _).symm, x.elim0]
  · rintro (x | x) (y | y) h
    · have h' := congrArg E.edge h
      exact congrArg Sum.inl (congrArg Prod.snd (Sum.inl_injective
        ((E.edge_edge _).symm.trans (h'.trans (E.edge_edge _)))))
    exacts [y.elim0, x.elim0, x.elim0]
  · rintro (x | x) y h
    exacts [absurd h Sum.inl_ne_inr, x.elim0]
  · exact fun x => congrArg (fun i => E.isOver (c, i)) (add_zero (M := ZMod 4) x.2).symm

/-- An arc between two end points is a part of the diagram. -/
theorem isPiece_capCode (E : RawPD a b) {p p' : Fin a ⊕ Fin b}
    (h : E.edge (Sum.inr p) = Sum.inr p') :
    IsPiece E capCode (fun x => x.elim0) (fun _ => 0)
      (Sum.elim (fun x => x.1.elim0) (Sum.elim (fun i => Sum.inr (![p, p'] i)) Fin.elim0)) := by
  have h' : E.edge (Sum.inr p') = Sum.inr p := by rw [← h, E.edge_edge]
  have hp : p ≠ p' := fun hp => E.edge_ne (Sum.inr p') (by rw [h', hp])
  refine ⟨fun x => x.elim0, fun x => x.1.elim0, ?_, ?_, ?_, fun x => x.1.elim0⟩
  · rintro (x | x | x)
    · exact x.1.elim0
    · fin_cases x
      exacts [h.symm, h'.symm]
    · exact x.elim0
  · rintro (x | x) (y | y) hxy
    · have hxy' := Sum.inr_injective hxy
      fin_cases x <;> fin_cases y
      exacts [rfl, absurd hxy' hp, absurd hxy'.symm hp, rfl]
    exacts [y.elim0, x.elim0, x.elim0]
  · rintro (x | x) y -
    exacts [⟨_, rfl⟩, x.elim0]

/-- The values of two families, one after the other. -/
theorem exists_append_eq {α : Type*} {m n : ℕ} {f : Fin m → α} {f' : Fin n → α} {y : α} :
    (∃ x, Fin.append f f' x = y) ↔ (∃ x, f x = y) ∨ ∃ x, f' x = y := by
  constructor
  · rintro ⟨x, rfl⟩
    refine Fin.addCases (fun x => ?_) (fun x => ?_) x
    · exact Or.inl ⟨x, (Fin.append_left f f' x).symm⟩
    · exact Or.inr ⟨x, (Fin.append_right f f' x).symm⟩
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    exacts [⟨_, Fin.append_left f f' x⟩, ⟨_, Fin.append_right f f' x⟩]

/-- **Any set of crossings of a diagram, side by side.**  There is a planar part of the diagram that
has exactly the crossings of the set `K`, all arcs between end points and all closed components
without crossings. -/
theorem exists_isPiece (E : RawPD a b) (K : Finset E.Crossing) :
    ∃ (m : ℕ) (T : RawPD m 0) (f : T.Crossing → E.Crossing) (r : T.Crossing → ZMod 4)
      (F : T.Dart → E.Dart), T.IsPlanar ∧ IsPiece E T f r F ∧ T.loops = E.loops ∧
        (∀ k, k ∈ K ↔ ∃ x, f x = k) ∧
        ∀ p p', E.edge (Sum.inr p) = Sum.inr p' → ∃ q, F (Sum.inr q) = Sum.inr p := by
  -- first the crossings
  have h₁ : ∃ (m : ℕ) (T : RawPD m 0) (f : T.Crossing → E.Crossing) (r : T.Crossing → ZMod 4)
      (F : T.Dart → E.Dart), T.IsPlanar ∧ IsPiece E T f r F ∧ T.loops = E.loops ∧
        ∀ k, k ∈ K ↔ ∃ x, f x = k := by
    induction K using Finset.induction_on with
    | empty =>
      exact ⟨0, _, _, _, _, isPlanar_emptyCode E.loops, isPiece_emptyCode E _, rfl,
        fun k => ⟨fun h => absurd h (Finset.notMem_empty k), fun ⟨x, _⟩ => x.elim0⟩⟩
    | insert c K hc ih =>
      obtain ⟨m, T, f, r, F, hT, h, hl, hf⟩ := ih
      have hcf (x : (crossingCode (E.oddOver c)).Crossing) (y : T.Crossing) : c ≠ f y :=
        fun h => hc ((hf c).2 ⟨y, h.symm⟩)
      refine ⟨_, _, _, _, _, isPlanar_beside (isPlanar_crossingCode (E.oddOver c)) hT,
        isPiece_beside (isPiece_crossingCode E c) h hcf
          ((isPiece_crossingCode E c).inr_ne h hcf ?_), (Nat.zero_add _).trans hl, fun k => ?_⟩
      · rintro (q | q)
        exacts [⟨_, rfl⟩, q.elim0]
      · rw [Finset.mem_insert, hf]
        exact Iff.trans (or_congr_left ⟨fun h => ⟨(0 : Fin 1), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩)
          exists_append_eq.symm
  -- then the arcs between end points
  have h₂ (H : Finset (Fin a ⊕ Fin b)) :
      ∃ (m : ℕ) (T : RawPD m 0) (f : T.Crossing → E.Crossing) (r : T.Crossing → ZMod 4)
      (F : T.Dart → E.Dart), T.IsPlanar ∧ IsPiece E T f r F ∧ T.loops = E.loops ∧
        (∀ k, k ∈ K ↔ ∃ x, f x = k) ∧
        ∀ p ∈ H, ∀ p', E.edge (Sum.inr p) = Sum.inr p' → ∃ q, F (Sum.inr q) = Sum.inr p := by
    induction H using Finset.induction_on with
    | empty =>
      obtain ⟨m, T, f, r, F, hT, h, hl, hf⟩ := h₁
      exact ⟨m, T, f, r, F, hT, h, hl, hf, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    | insert p H hp ih =>
      obtain ⟨m, T, f, r, F, hT, h, hl, hf, hF⟩ := ih
      by_cases hp' : ∀ p', E.edge (Sum.inr p) = Sum.inr p' → ∃ q, F (Sum.inr q) = Sum.inr p
      · refine ⟨m, T, f, r, F, hT, h, hl, hf, fun x hx => ?_⟩
        obtain rfl | hx := Finset.mem_insert.1 hx
        exacts [hp', hF x hx]
      push Not at hp'
      obtain ⟨p', hpp, hq⟩ := hp'
      have hcap := isPiece_capCode E hpp
      have hu (u : capCode.Dart ⊕ T.Dart) := congrArg (Sum.elim
        (Sum.elim (fun x => x.1.elim0) (Sum.elim (fun i => Sum.inr (![p, p'] i)) Fin.elim0)) F)
        ((besideEquiv capCode T).symm_apply_apply u)
      refine ⟨_, _, _, _, _, isPlanar_beside isPlanar_capCode hT,
        isPiece_beside hcap h (fun x => x.elim0) ?_, (Nat.zero_add _).trans hl, fun k => ?_, ?_⟩
      · rintro (i | i) q'
        · fin_cases i
          · exact (hq q').symm
          · intro h'
            have h'' := h.apply_edge (Sum.inr q')
            rw [← h', show E.edge _ = Sum.inr p by exact (hcap.apply_edge
              (Sum.inr (Sum.inl 1))).symm] at h''
            rcases hx : T.edge (Sum.inr q') with x | q''
            · rw [hx, h.apply_inl] at h''
              exact Sum.inl_ne_inr h''
            · rw [hx] at h''
              exact hq q'' h''
        · exact i.elim0
      · exact (hf k).trans (Iff.trans ⟨Or.inr, fun h => h.elim (fun ⟨x, _⟩ => x.elim0) id⟩
          exists_append_eq.symm)
      · intro x hx y hxy
        obtain rfl | hx := Finset.mem_insert.1 hx
        · exact ⟨_, hu (Sum.inl (Sum.inr (Sum.inl 0)))⟩
        · obtain ⟨q, hq⟩ := hF x hx y hxy
          rcases q with q | q
          exacts [⟨_, (hu (Sum.inr (Sum.inr (Sum.inl q)))).trans hq⟩, q.elim0]
  obtain ⟨m, T, f, r, F, hT, h, hl, hf, hF⟩ := h₂ Finset.univ
  exact ⟨m, T, f, r, F, hT, h, hl, hf, fun p => hF p (Finset.mem_univ p)⟩

/-- The directions of the strands of a diagram give directions of the strands of its parts. -/
def IsPiece.orientation {c d : ℕ} {D : RawPD c d} {f : D.Crossing → E.Crossing}
    {r : D.Crossing → ZMod 4} {F : D.Dart → E.Dart} (h : IsPiece E D f r F) (o : E.Orientation) :
    D.Orientation where
  out u := o.out (F u)
  out_edge u := by rw [h.apply_edge, o.out_edge]
  out_opp x := by
    rw [h.apply_inl, h.apply_inl, ← o.out_opp]
    exact congrArg (fun i => o.out (Sum.inl (f x.1, i))) (add_right_comm x.2 2 (r x.1))
  loopDir _ := true

/-- A code whose end points are joined to crossings is a part of the code `E` if its crossings are
crossings of `E` and its arcs between crossings are arcs of `E`. -/
theorem exists_isPiece_of_edge {S : RawPD k 0} {f : S.Crossing → E.Crossing}
    {r : S.Crossing → ZMod 4} (hf : Function.Injective f)
    (hS : ∀ q, ∃ x, S.edge (Sum.inr q) = Sum.inl x)
    (h : ∀ x y, S.edge (Sum.inl x) = Sum.inl y →
      E.edge (Sum.inl (f x.1, x.2 + r x.1)) = Sum.inl (f y.1, y.2 + r y.1))
    (ho : ∀ x : S.Crossing × ZMod 4, S.isOver x = E.isOver (f x.1, x.2 + r x.1)) :
    ∃ F, IsPiece E S f r F := by
  choose y hy using hS
  have hφ {x z : S.Crossing × ZMod 4} (h : (f x.1, x.2 + r x.1) = (f z.1, z.2 + r z.1)) :
      x = z := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨c, i⟩ := x
    obtain rfl : c = z.1 := hf h₁
    exact Prod.ext rfl (add_right_cancel (G := ZMod 4) h₂)
  refine ⟨Sum.elim (fun x => Sum.inl (f x.1, x.2 + r x.1))
    fun q => E.edge (Sum.inl (f (y q).1, (y q).2 + r (y q).1)), hf, fun _ => rfl, ?_, ?_, ?_, ho⟩
  · rintro (x | q)
    · rcases hx : S.edge (Sum.inl x) with z | q
      · exact (h x z hx).symm
      · have h' : y q = x := Sum.inl_injective ((hy q).symm.trans (by rw [← hx, S.edge_edge]))
        rw [Sum.elim_inr, h', Sum.elim_inl]
    · rw [hy, Sum.elim_inl, Sum.elim_inr, E.edge_edge]
  · intro q q' hq
    have h₁ := congrArg E.edge hq
    rw [Sum.elim_inr, Sum.elim_inr, E.edge_edge, E.edge_edge] at h₁
    have h₂ := congrArg S.edge ((hy q).trans ((congrArg Sum.inl (hφ (Sum.inl_injective h₁))).trans
      (hy q').symm))
    rw [S.edge_edge, S.edge_edge] at h₂
    exact Sum.inr_injective h₂
  · intro q q' hq
    exact absurd ((hy q).symm.trans hq) Sum.inl_ne_inr

/-- **Every diagram is a planar diagram with end points joined.**  A planar part `S` of the diagram
`E`, without closed components and with all end points joined to crossings, can be kept: next to it
there is a planar code `T`, and `E` arises from the two by joining end points. -/
theorem IsPiece.exists_joinsVia_beside {S : RawPD k 0} {f : S.Crossing → E.Crossing}
    {r : S.Crossing → ZMod 4} {F : S.Dart → E.Dart} (h : IsPiece E S f r F)
    (hS : ∀ q, ∃ x, S.edge (Sum.inr q) = Sum.inl x) (hl : S.loops = 0) (o : E.Orientation) :
    ∃ (m : ℕ) (T : RawPD m 0) (o' : (beside S T).Orientation)
      (L : List ((Fin (k + m) ⊕ Fin 0) × (Fin (k + m) ⊕ Fin 0)))
      (g : Fin a ⊕ Fin b → Fin (k + m) ⊕ Fin 0) (e : E.Crossing ≃ (beside S T).Crossing)
      (r' : E.Crossing → ZMod 4), T.IsPlanar ∧ (pairPoints L).Nodup ∧ Function.Injective g ∧
        (∀ q, q ∈ pairPoints L ↔ ∀ p, g p ≠ q) ∧ JoinsVia (beside S T) L g E e r' ∧
        (∀ u, o'.out (placeDart e r' g u) = o.out u) ∧
        ∀ x : S.Crossing × ZMod 4, (e (f x.1), x.2 + r x.1 + r' (f x.1)) =
          (Fin.castAdd T.numCrossings x.1, x.2) := by
  classical
  obtain ⟨m, T, f', r₁, F', hT, h', hl', hf', hF'⟩ :=
    exists_isPiece E (Finset.univ.filter fun c => ¬ ∃ x, f x = c)
  have hff' (x : S.Crossing) (y : T.Crossing) : f x ≠ f' y := fun hxy =>
    (Finset.mem_filter_univ (f' y)).1 ((hf' _).2 ⟨y, rfl⟩) ⟨x, hxy⟩
  have hP := isPiece_beside h h' hff' (h.inr_ne h' hff' hS)
  have hbij : Function.Bijective (Fin.append f f') := by
    refine ⟨hP.injective, fun c => exists_append_eq.2 ?_⟩
    by_cases hc : ∃ x, f x = c
    · exact Or.inl hc
    · exact Or.inr ((hf' c).1 ((Finset.mem_filter_univ c).2 hc))
  let e := Equiv.ofBijective _ hbij
  have he (x : S.Crossing) : e.symm (f x) = Fin.castAdd T.numCrossings x :=
    (Equiv.symm_apply_eq e).2 (Fin.append_left f f' x).symm
  have hl'' : E.loops = (beside S T).loops :=
    hl'.symm.trans ((Nat.zero_add _).symm.trans (congrArg (· + T.loops) hl.symm))
  have hinr (p : Fin a ⊕ Fin b) : ∃ q : Fin (k + m) ⊕ Fin 0,
      Sum.elim F F' ((besideEquiv S T).symm (Sum.inr q)) = Sum.inr p := by
    rcases hp : E.edge (Sum.inr p) with x | p'
    · obtain ⟨y, hy⟩ := hbij.2 x.1
      have h₁ := hP.apply_edge (Sum.inl (y, x.2 - Fin.append r r₁ y))
      rw [hP.apply_inl, hy, sub_add_cancel, ← hp, E.edge_edge] at h₁
      rcases hz : (beside S T).edge (Sum.inl (y, x.2 - Fin.append r r₁ y)) with z | q
      · rw [hz, hP.apply_inl] at h₁
        exact absurd h₁ Sum.inl_ne_inr
      · exact ⟨q, hz ▸ h₁⟩
    · obtain ⟨q, hq⟩ := hF' p p' hp
      rcases q with q | q
      · exact ⟨Sum.inl (Fin.natAdd k q), (congrArg (Sum.elim F F')
          ((besideEquiv S T).symm_apply_apply (Sum.inr (Sum.inr (Sum.inl q))))).trans hq⟩
      · exact q.elim0
  obtain ⟨L, g, hL, hg, hLg, hj, hF⟩ := IsPiece.exists_joinsVia (e := e) hP hinr hl''
  refine ⟨m, T, hP.orientation o, L, g, _, _, hT, hL, hg, hLg, hj, fun u => congrArg o.out (hF u),
    fun x => Prod.ext (he x.1) ?_⟩
  refine (congrArg (fun c => x.2 + r x.1 + -Fin.append r r₁ c) (he x.1)).trans ?_
  rw [Fin.append_left, add_neg_cancel_right]

end Published3.Links.TangleMoves
