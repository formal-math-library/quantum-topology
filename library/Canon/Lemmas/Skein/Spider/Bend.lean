/-
Lower ends of webs are bent up.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.Contains

/-!
# Lower ends of webs are bent up

The webs with given lower and upper ends are, up to isotopy, webs with upper ends only: the lower
ends are bent up on the left.

## Main results

* `Skein.PlanarWebSignature.exists_equiv_bend`: one lower end is bent up.
* `Skein.PlanarWebSignature.exists_equiv_bend_all`: all lower ends are bent up.
* `Skein.PlanarWebSignature.arcs_iff`: properties that pass to local pictures do not change.
-/

open PresentedBicategory FurtherTheory.G2Spider

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature} {c : S.Colour} {s t u : List S.Colour}

/-- Isotopic lists of slices give one class of webs. -/
theorem mk_eq_of_sliceIso [DecidableEq S.Colour] {d d' : S.Web s t}
    (h : SliceIso s (slicesOf d.1) (slicesOf d'.1)) :
    (Quot.mk _ d : S.WebClass s t) = Quot.mk _ d' := by
  have := h.class_eq (runs_slicesOf d.2) (runs_slicesOf d'.2)
  rwa [webOf_slicesOf, webOf_slicesOf] at this

/-- A web between further strands. -/
theorem isWeb_whiskLayers {d : List S.Layer} (h : S.IsWeb s t d) (l r : List S.Colour) :
    S.IsWeb (l ++ s ++ r) (l ++ t ++ r) (whiskLayers l r d) := by
  classical
  exact layersOf_shift l r h ▸ isWeb_layersOf (runs_shift (runs_slicesOf h) l r)

/-- The first lower end is bent up on the left. -/
def bend (d : S.Web (c :: u) t) : S.Web u (S.dual c :: t) :=
  ⟨([], .cup (S.dual c), u) :: whiskLayers [S.dual c] [] d.1, isDiag_cons_iff.2 ⟨rfl, rfl, rfl, by
    simpa [Piece.cod, S.dual_dual] using isWeb_whiskLayers d.2 [S.dual c] []⟩⟩

/-- The first upper end is bent down on the left. -/
def unbend (d : S.Web u (S.dual c :: t)) : S.Web (c :: u) t :=
  ⟨whiskLayers [c] [] d.1 ++ [([], .cap c, t)], by
    have := isWeb_whiskLayers d.2 [c] []
    simp only [List.append_nil, List.singleton_append] at this
    exact this.append (isDiag_cons_iff.2 ⟨rfl, rfl, rfl, isDiag_nil _ _⟩)⟩

/-- The slices of a web with a lower end bent up. -/
theorem slicesOf_bend (d : S.Web (c :: u) t) :
    slicesOf (bend d).1 = (0, .cup (S.dual c)) :: shift 1 (slicesOf d.1) :=
  congrArg (_ :: ·) (slicesOf_whiskLayers _ _ _)

/-- The slices of a web with an upper end bent down. -/
theorem slicesOf_unbend (d : S.Web u (S.dual c :: t)) :
    slicesOf (unbend d).1 = shift 1 (slicesOf d.1) ++ [(0, .cap c)] := by
  rw [unbend, slicesOf_append, slicesOf_whiskLayers]
  rfl

/-- A cup on the left. -/
theorem cupSlices_run [DecidableEq S.Colour] (c : S.Colour) (u : List S.Colour) :
    run u [(0, .cup (S.dual c))] = some (S.dual c :: c :: u) := by
  simpa [runs_cons, Piece.dom, Piece.cod, S.dual_dual] using step_append [] u (.cup (S.dual c))

/-- A lower end that is bent up and down again. -/
theorem mk_unbend_bend (d : S.Web (c :: u) t) :
    (Quot.mk _ (unbend (bend d)) : S.WebClass (c :: u) t) = Quot.mk _ d := by
  classical
  refine mk_eq_of_sliceIso ?_
  rw [slicesOf_unbend, slicesOf_bend]
  have h₁ := SliceIso.exchange_list (u := [c, S.dual c]) (a := [(0, .cap c)]) (u' := [])
    (by simp [runs_cons, step, Piece.dom, Piece.cod]) (runs_slicesOf d.2)
  have h₂ := h₁.append_left (w := c :: u) (p := [(1, .cup (S.dual c))])
    (by simpa [shift] using runs_shift (cupSlices_run c u) [c] [])
  have h₃ : SliceIso (c :: u) [(1, .cup (S.dual c)), (0, .cap c)] [] := by
    simpa [slicesOf, shift] using (SliceMove.mk [] u (.zigzagRight c)).iso
  have e : shift 1 ((0, .cup (S.dual c)) :: shift 1 (slicesOf d.1)) =
      (1, .cup (S.dual c)) :: shift 2 (slicesOf d.1) := congrArg (_ :: ·) (shift_shift 1 1 _)
  rw [e]
  exact (by simpa using h₂.symm : SliceIso _ _ _).trans (h₃.append_right (slicesOf d.1))

/-- An upper end that is bent down and up again. -/
theorem mk_bend_unbend (d : S.Web u (S.dual c :: t)) :
    (Quot.mk _ (bend (unbend d)) : S.WebClass u (S.dual c :: t)) = Quot.mk _ d := by
  classical
  refine mk_eq_of_sliceIso ?_
  rw [slicesOf_bend, slicesOf_unbend]
  have h₁ := SliceIso.exchange_list (u := []) (cupSlices_run c []) (runs_slicesOf d.2)
  have h₃ : SliceIso (S.dual c :: t) [(0, .cup (S.dual c)), (1, .cap c)] [] := by
    simpa [slicesOf, shift, S.dual_dual] using (SliceMove.mk [] t (.zigzagLeft (S.dual c))).iso
  have e : shift 1 (shift 1 (slicesOf d.1) ++ [(0, .cap c)]) =
      shift 2 (slicesOf d.1) ++ [(1, .cap c)] := by
    rw [shift_append, shift_shift]
    rfl
  rw [e]
  exact (h₁.append_right [(1, .cap c)]).trans (by simpa using h₃.append_left (runs_slicesOf d.2))

/-- **A lower end is bent up.** -/
theorem exists_equiv_bend (c : S.Colour) (u t : List S.Colour) :
    ∃ e : S.WebClass (c :: u) t ≃ S.WebClass u (S.dual c :: t),
      ∀ d : S.Web (c :: u) t, e (Quot.mk _ d) = Quot.mk _ (bend d) := by
  classical
  refine ⟨⟨Quot.lift (fun d => Quot.mk _ (bend d)) fun d d' h => mk_eq_of_sliceIso ?_,
    Quot.lift (fun d => Quot.mk _ (unbend d)) fun d d' h => mk_eq_of_sliceIso ?_,
    by rintro ⟨d⟩; exact mk_unbend_bend d, by rintro ⟨d⟩; exact mk_bend_unbend d⟩, fun _ => rfl⟩
  · have h' := (sliceIso_of_isotopic (.rel _ _ h)).shift [S.dual c] []
    rw [slicesOf_bend, slicesOf_bend]
    exact SliceIso.append_left (a := shift 1 (slicesOf d.1)) (b := shift 1 (slicesOf d'.1))
      (cupSlices_run c u) (by simpa using h')
  · have h' := (sliceIso_of_isotopic (.rel _ _ h)).shift [c] []
    rw [slicesOf_unbend, slicesOf_unbend]
    simpa using h'.append_right [(0, .cap c)]

/-- Arcs that bend the strands `u` to the left. -/
def arcs : List S.Colour → List S.Layer
  | [] => []
  | c :: u => arcs u ++ [((u.map S.dual).reverse, .cup (S.dual c), u)]

/-- **The lower ends are bent up.** The webs from `u` to `t` are, up to isotopy, the webs with upper
ends only, where the ends `u` are bent up on the left. -/
theorem exists_equiv_bend_all (u : List S.Colour) {t w : List S.Colour}
    (hw : (u.map S.dual).reverse ++ t = w) : ∃ e : S.WebClass u t ≃ S.WebClass [] w,
      ∀ d : S.Web u t, ∃ h, e (Quot.mk _ d) =
        Quot.mk _ ⟨arcs u ++ whiskLayers (u.map S.dual).reverse [] d.1, h⟩ := by
  induction u generalizing t with
  | nil =>
    obtain rfl : t = w := hw
    have h (d : S.Web [] t) : d.1 = arcs [] ++ whiskLayers [] [] d.1 := by simp [arcs, whiskLayers]
    exact ⟨.refl _, fun d => ⟨h d ▸ d.2, congrArg (Quot.mk _) (Subtype.ext (h d))⟩⟩
  | cons c u ih =>
    obtain ⟨e, he⟩ := exists_equiv_bend c u t
    obtain ⟨e', he'⟩ := ih (t := S.dual c :: t) (by simpa using hw)
    refine ⟨e.trans e', fun d => ?_⟩
    obtain ⟨h, he''⟩ := he' (bend d)
    have h₁ : arcs u ++ whiskLayers (u.map S.dual).reverse [] (bend d).1 =
        arcs (c :: u) ++ whiskLayers ((c :: u).map S.dual).reverse [] d.1 := by
      simp [arcs, bend, whiskLayers]
    exact ⟨h₁ ▸ h, (congrArg e' (he d)).trans (he''.trans (congrArg (Quot.mk _) (Subtype.ext h₁)))⟩

/-! ### Properties that pass to local pictures -/

variable {P : ∀ s t : List S.Colour, S.WebClass s t → Prop}

/-- A property that passes to local pictures does not change when a lower end is bent up. -/
theorem bend_iff (hP : ∀ {s t s' t' : List S.Colour} {d : S.Web s t} {d' : S.Web s' t'},
    P s t (Quot.mk _ d) → Contains d d' → P s' t' (Quot.mk _ d')) (d : S.Web (c :: u) t) :
    P _ _ (Quot.mk _ (bend d)) ↔ P _ _ (Quot.mk _ d) := by
  constructor
  · refine fun h => hP h ⟨[S.dual c], [], [([], .cup (S.dual c), u)], [], bend d, ?_, ?_, ?_,
      .refl _⟩
    · exact isDiag_cons_iff.2 ⟨rfl, rfl, rfl, by
        simpa [Piece.cod, S.dual_dual] using isDiag_nil _ _⟩
    · simpa using isDiag_nil _ _
    · simp [bend]
  · intro h
    rw [← mk_unbend_bend d] at h
    refine hP h ⟨[c], [], [], [([], .cap c, t)], unbend (bend d), ?_, ?_, ?_, .refl _⟩
    · simpa using isDiag_nil _ _
    · exact isDiag_cons_iff.2 ⟨rfl, rfl, by simp [Piece.dom], isDiag_nil _ _⟩
    · simp [unbend]

/-- **The lower ends are bent up.** A property that passes to local pictures does not change. -/
theorem arcs_iff (hP : ∀ {s t s' t' : List S.Colour} {d : S.Web s t} {d' : S.Web s' t'},
    P s t (Quot.mk _ d) → Contains d d' → P s' t' (Quot.mk _ d')) {w : List S.Colour}
    (hw : (s.map S.dual).reverse ++ t = w) (d : S.Web s t)
    (h : S.IsWeb [] w (arcs s ++ whiskLayers (s.map S.dual).reverse [] d.1)) :
    P _ _ (Quot.mk _ (⟨_, h⟩ : S.Web [] w)) ↔ P _ _ (Quot.mk _ d) := by
  induction s generalizing t with
  | nil =>
    obtain rfl : t = w := hw
    have e : (⟨_, h⟩ : S.Web [] t) = d := Subtype.ext (by simp [arcs, whiskLayers])
    rw [e]
  | cons c u ih =>
    have e : arcs u ++ whiskLayers (u.map S.dual).reverse [] (bend d).1 =
        arcs (c :: u) ++ whiskLayers ((c :: u).map S.dual).reverse [] d.1 := by
      simp [arcs, bend, whiskLayers]
    rw [← bend_iff hP d, ← ih (by simpa using hw) (bend d) (e ▸ h)]
    simp only [e]

end Skein.PlanarWebSignature
