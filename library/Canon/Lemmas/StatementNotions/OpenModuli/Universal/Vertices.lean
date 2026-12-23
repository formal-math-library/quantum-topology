/-
Chains of discs in the moduli of filling systems.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Feeding
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Flagged
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Agree

/-!
# The chains of discs

An oriented surface with a filling system is a chain of degree zero in the simplices. For discs with
at most three open boundaries and their standard orientation this chain depends only on the order of
the open boundaries, which can be read off from marks of the sides. The marks of composites are
those of the pieces.

## Main definitions

* `StatementNotions.OpenModuli.Universal.vertex`: the chain of a surface with a filling system.
* `StatementNotions.OpenModuli.Universal.IsVertex`: chains of discs with marked sides.

## Main results

* `StatementNotions.OpenModuli.Universal.IsVertex.between_comp`: a disc fed into a disc.
* `StatementNotions.OpenModuli.Universal.IsVertex.eq_of_le_two`
* `StatementNotions.OpenModuli.Universal.IsVertex.eq_of_marks`
-/

open CategoryTheory ChainFactorization Function

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open ChainDGCategory DGSymmetricMonoidalCategory OrientedCategory OrientedSimplicialSet
  OrientedPairing FlaggedFamily SurfaceFamily

variable {L : Type u} {V W : Type} {K : Type u} [CommRing K] {d : ℤ}

section Flags

variable {T : OrientationTheory L} {X Y Z Z' : ChainCategory (fillingFlags T) K d}

/-- The chain of a surface with a filling system. -/
def vertex (x : FlaggedFamily T X.boundary.1 Y.boundary.1 0 (Fin (0 + 1))) : X ⟶ Y :=
  chain K d (flagClass x)

/-- The chain of the opposite orientation. -/
theorem vertex_reverse (x : FlaggedFamily T X.boundary.1 Y.boundary.1 0 (Fin (0 + 1))) :
    (vertex x.reverse : X ⟶ Y) = ((d.negOnePow : ℤ) : K) • vertex x :=
  (congrArg (chain K d) (reverse_flagClass x).symm).trans (chain_reverse _)

/-- The degree of the chain of a surface. -/
theorem vertex_mem (x : FlaggedFamily T X.boundary.1 Y.boundary.1 0 (Fin (0 + 1))) :
    (vertex x : X ⟶ Y) ∈ homDeg X Y (d * T.degree x.surface) := by
  have h := chain_mem (K := K) (d := d) (flagClass (α := X.boundary) (β := Y.boundary) x)
  rwa [Nat.cast_zero, zero_add, degree_flagClass] at h

/-- Composites of chains of surfaces are chains of composites. -/
theorem exists_comp_vertex (x : FlaggedFamily T X.boundary.1 Y.boundary.1 0 (Fin (0 + 1)))
    (y : FlaggedFamily T Y.boundary.1 Z.boundary.1 0 (Fin (0 + 1))) :
    ∃ z i j, x.IsComposite y z i j ∧ vertex (X := X) (Y := Y) x ≫ vertex y = vertex (Y := Z) z := by
  obtain ⟨z, i, j, h⟩ := x.exists_isComposite y
  refine ⟨z, i, j, h, (cross_vertex_right _ _ _ (𝟙 _)).trans ?_⟩
  rw [op_id, ((fillingFlags T).hom _ _).simplices.map_id]
  exact congrArg _ (comp_flagClass h)

/-- Strips are chains of surfaces. -/
theorem exists_strips_eq_vertex (e : BoundaryIso X.boundary.1 Y.boundary.1) :
    ∃ s : FlaggedFamily T X.boundary.1 Y.boundary.1 0 (Fin (0 + 1)), s.IsStrip e ∧
      strips (X := X) (Y := Y) e = vertex s := by
  obtain ⟨s, hs⟩ := exists_isStrip T (Fin (0 + 1)) 0 e X.boundary.2
  exact ⟨s, hs, congrArg _ (strip_eq_flagClass (α := X.boundary) (β := Y.boundary) hs)⟩

/-- The chain of a surface beside strips. -/
theorem exists_tensorHom_vertex (x : FlaggedFamily T X.boundary.1 Y.boundary.1 0 (Fin (0 + 1))) :
    ∃ (s : FlaggedFamily T Z.boundary.1 Z.boundary.1 0 (Fin (0 + 1)))
      (u : FlaggedFamily T (Z.boundary.1.union X.boundary.1) (Z.boundary.1.union Y.boundary.1) 0
        (Fin (0 + 1))) (i : _) (j : _), s.IsStrip (.refl _) ∧ s.IsUnion x u i j ∧
          tensorHom (𝟙 Z) (vertex x) = vertex (X := tensorObj Z X) (Y := tensorObj Z Y) u := by
  obtain ⟨s, hs⟩ := exists_isStrip T (Fin (0 + 1)) 0 (.refl Z.boundary.1) Z.boundary.2
  obtain ⟨u, i, j, h⟩ := s.exists_isUnion x
  refine ⟨s, u, i, j, hs, h, (cross_vertex_right _ _ _ (𝟙 _)).trans ?_⟩
  rw [op_id, ((fillingFlags T).hom _ _).simplices.map_id]
  refine congrArg _ (Eq.trans ?_ (union_flagClass (α := Z.boundary) (α' := Z.boundary)
    (β := X.boundary) (β' := Y.boundary) h))
  rw [← strip_eq_flagClass (α := Z.boundary) (β := Z.boundary) hs]
  rfl

end Flags

section Discs

variable {X X' Y Y' Z R : ChainCategory (fillingFlags (orientationTheory L)) K d}
  {v v' w w' : ℕ → Bool → V}

/-- The marks of the sides of numbered incoming and outgoing boundaries. -/
def endMarks (v w : ℕ → Bool → V) {m n : ℕ} : Fin m ⊕ Fin n → Bool → V :=
  Sum.elim (fun i => v i) fun j => w j

/-- The marks of the incoming boundaries after a disc has been fed into the last one. -/
def fedMarks (m : ℕ) (v w : ℕ → Bool → V) (i : ℕ) : Bool → V := if i < m then w i else v (i - m)

/-- The marks of a disc into which a disc has been fed. -/
theorem elim_endMarks {α β γ δ : OpenClosedBoundary L}
    (k : Fin (γ.union α).numOpen ⊕ Fin δ.numOpen) :
    (fedEnds α β γ δ k).elim (endMarks v v') (endMarks w w') =
      endMarks (fedMarks γ.numOpen v w) w' k := by
  rcases k with k | k
  · unfold fedEnds endMarks fedMarks
    dsimp only [Sum.elim_inl]
    split_ifs <;> rfl
  · rfl

/-- The chain of a disc with its standard orientation. -/
def IsVertex (v w : ℕ → Bool → V) (f : X ⟶ Y) : Prop :=
  ∃ x : FlaggedFamily (orientationTheory L) X.boundary.1 Y.boundary.1 0 (Fin (0 + 1)),
    x.IsDisc (endMarks v w) ∧ f = vertex x

namespace IsVertex

/-- Strips glued to the incoming boundaries. -/
theorem strips_comp {f : X ⟶ Y} (hf : IsVertex v w f)
    (e : BoundaryIso X'.boundary.1 X.boundary.1) (hv : ∀ i : Fin _, v' i = v (e.intervals i)) :
    IsVertex v' w (strips e ≫ f) := by
  obtain ⟨x, hx, rfl⟩ := hf
  obtain ⟨s, hs, es⟩ := exists_strips_eq_vertex (K := K) (d := d) e
  obtain ⟨z, i, j, h, ez⟩ := exists_comp_vertex s x
  refine ⟨z, ?_, by rw [es, ez]⟩
  convert! hx.strip_comp hs h using 1
  exact funext fun k => by rcases k with k | k; exacts [hv k, rfl]

/-- A disc with one outgoing boundary, fed into the last incoming boundary of a disc. -/
theorem fed {f : X ⟶ Y} (hf : IsVertex v v' f) (hY : Y.boundary.1.numOpen = 1)
    {g : tensorObj Z Y ⟶ R} (hg : IsVertex w w' g)
    (hvw : ∀ (e : Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen) s
      (e' : Fin (Z.boundary.1.union Y.boundary.1).numOpen ⊕ Fin R.boundary.1.numOpen) s',
        endMarks v v' e s = endMarks w w' e' s' → ∃ t, v' 0 t = endMarks v v' e s ∧
          w Z.boundary.1.numOpen t = endMarks v v' e s) :
    IsVertex (fedMarks Z.boundary.1.numOpen v w) w' (tensorHom (𝟙 Z) f ≫ g) := by
  obtain ⟨x, hx, rfl⟩ := hf
  obtain ⟨y, hy, rfl⟩ := hg
  obtain ⟨s, u, i₁, j₁, hs, hu, eu⟩ := exists_tensorHom_vertex (K := K) (d := d) (Z := Z) x
  obtain ⟨z, i, j, h, ez⟩ := exists_comp_vertex (X := tensorObj Z X) (Y := tensorObj Z Y) u y
  refine ⟨z, (congrArg z.IsDisc (funext fun k => elim_endMarks k)).mp (hx.fed hy hs hu h
    ⟨0, hY ▸ one_pos⟩ (fun k => Fin.ext (Nat.lt_one_iff.1 (k.2.trans_eq hY))) hvw), by rw [eu, ez]⟩

/-- The sides may be marked in another way, as long as no more of them have equal marks. -/
theorem of_eq_imp {f : X ⟶ Y} (hf : IsVertex v w f) {v' w' : ℕ → Bool → W}
    (h : ∀ (e e' : Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen) s s',
      endMarks v' w' e s = endMarks v' w' e' s' → endMarks v w e s = endMarks v w e' s') :
    IsVertex v' w' f := by
  obtain ⟨x, hx, rfl⟩ := hf
  exact ⟨x, ⟨hx.isPolygon.congr fun e s e' s' he => h e e' s s' he, hx.isStandard⟩, rfl⟩

/-- The marks may be renamed. -/
theorem map {f : X ⟶ Y} (hf : IsVertex v w f) {g : V → W} (hg : Function.Injective g) :
    IsVertex (fun i s => g (v i s)) (fun i s => g (w i s)) f :=
  hf.of_eq_imp fun e e' s s' h => hg (by rcases e with e | e <;> rcases e' with e' | e' <;> exact h)

/-- Only the marks of open boundaries that occur count. -/
theorem congr {f : X ⟶ Y} (hf : IsVertex v w f)
    (h : ∀ (e : Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen) s,
      endMarks v' w' e s = endMarks v w e s) : IsVertex v' w' f :=
  hf.of_eq_imp fun e e' s s' he => (h e s).symm.trans (he.trans (h e' s'))

end IsVertex

/-- Discs with at most three open boundaries are determined by the order of these. -/
theorem vertex_eq {x y : FlaggedFamily (orientationTheory L) X.boundary.1 Y.boundary.1 0
      (Fin (0 + 1))} {v : Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen → Bool → V}
    {w : Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen → Bool → W} (hx : x.IsDisc v)
    (hy : y.IsDisc w) (h : x.surface.next = y.surface.next)
    (hc : X.boundary.1.numOpen + Y.boundary.1.numOpen ≤ 3)
    [Nonempty (Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen)] :
    (vertex x : X ⟶ Y) = vertex y :=
  congrArg (chain K d) (flagClass_eq.2
    (hx.joined hy h (hx.flag_eq_leastArcs hc) (hy.flag_eq_leastArcs hc)))

/-- Discs with one or two open boundaries are unique. -/
theorem IsVertex.eq_of_le_two {V' : Type} {v' w' : ℕ → Bool → V'} {f g : X ⟶ Y}
    (hf : IsVertex v w f) (hg : IsVertex v' w' g)
    (h : X.boundary.1.numOpen + Y.boundary.1.numOpen ≤ 2)
    (h' : 0 < X.boundary.1.numOpen + Y.boundary.1.numOpen) : f = g := by
  obtain ⟨x, hx, rfl⟩ := hf
  obtain ⟨y, hy, rfl⟩ := hg
  have : Nonempty (Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen) :=
    ⟨finSumFinEquiv.symm ⟨0, h'⟩⟩
  have := hx.isPolygon.simplyConnectedSpace
  have := hy.isPolygon.simplyConnectedSpace
  exact vertex_eq hx hy (next_eq_next h) (by omega)

/-- Discs with three open boundaries are determined by the marks of their sides. -/
theorem IsVertex.eq_of_marks {f g : X ⟶ Y} (hf : IsVertex v w f) (hg : IsVertex v w g)
    (hv : ∀ e : Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen,
      ∃ e' : Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen,
        endMarks v w e e.isRight = endMarks v w e' e'.isLeft)
    (hc : X.boundary.1.numOpen + Y.boundary.1.numOpen ≤ 3)
    (hc' : 0 < X.boundary.1.numOpen + Y.boundary.1.numOpen) : f = g := by
  obtain ⟨x, hx, rfl⟩ := hf
  obtain ⟨y, hy, rfl⟩ := hg
  have : Nonempty (Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen) :=
    ⟨finSumFinEquiv.symm ⟨0, hc'⟩⟩
  exact vertex_eq hx hy (hx.isPolygon.next_eq_of_marks hy.isPolygon hv) hc

end Discs

section Sequences

variable {a b c e : List (L × L)} {y : L × L}
  {R : ChainCategory (fillingFlags (orientationTheory L)) K d} {v v' w w' : ℕ → Bool → V}

/-- Strips that permute the incoming intervals. -/
theorem IsVertex.perm_comp {f : sequence b ⟶ R} (hf : IsVertex v w f) (σ : IntervalPerm a b)
    (hv : ∀ i : Fin a.length, v' i = v (σ.pos i)) : IsVertex v' w (perm σ ≫ f) :=
  hf.strips_comp (X' := sequence a) σ.boundaryIso hv

/-- The marks of the incoming intervals after a disc has been fed into one of them. -/
def betweenMarks (m n : ℕ) (v w : ℕ → Bool → V) (i : ℕ) : Bool → V :=
  if i < m then w i else if i < m + n then v (i - m) else w (i - n + 1)

/-- **A morphism fed into an incoming interval** respects a property of morphisms with marked
intervals if it does so when fed into the last interval, and if strips respect the property. -/
theorem between_comp_of {T : OrientationTheory L} {R : ChainCategory (fillingFlags T) K d}
    {Q : ∀ {X : ChainCategory (fillingFlags T) K d}, (ℕ → Bool → V) → (X ⟶ R) → Prop}
    (hQ : ∀ {X X' : ChainCategory (fillingFlags T) K d} {v v' : ℕ → Bool → V} {g : X ⟶ R}
      (s : BoundaryIso X'.boundary.1 X.boundary.1), Q v g →
        (∀ i : Fin X'.boundary.1.numOpen, v' i = v (s.intervals i)) → Q v' (strips s ≫ g))
    {f : (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence [y]}
    (hf : ∀ {w : ℕ → Bool → V} {g : tensorObj (sequence (c ++ e)) (sequence [y]) ⟶ R}, Q w g →
      (∀ (k : Fin a.length ⊕ Fin 1) s
        (k' : Fin ((c ++ e).length + 1) ⊕ Fin R.boundary.1.numOpen) s',
          endMarks v v' k s = endMarks w w' k' s' →
            ∃ t, v' 0 t = endMarks v v' k s ∧ w (c ++ e).length t = endMarks v v' k s) →
        Q (fedMarks (c ++ e).length v w) (tensorHom (𝟙 _) f ≫ g))
    {g : sequence ((c ++ [y]) ++ e) ⟶ R} (hg : Q w g)
    (hvw : ∀ (k : Fin a.length ⊕ Fin 1) s (k' : Fin ((c ++ [y]) ++ e).length ⊕
      Fin R.boundary.1.numOpen) s', endMarks v v' k s = endMarks w w' k' s' →
        ∃ t, v' 0 t = endMarks v v' k s ∧ w c.length t = endMarks v v' k s) :
    Q (betweenMarks c.length a.length v w) (between c f e ≫ g) := by
  have hQ' : ∀ {a b : List (L × L)} {v v' : ℕ → Bool → V} {g : sequence b ⟶ R}
      (σ : IntervalPerm a b), Q v g → (∀ i : Fin a.length, v' i = v (σ.pos i)) →
        Q v' (perm σ ≫ g) := fun {a b v v' g} σ hg h =>
    hQ (X := sequence b) (X' := sequence a) σ.boundaryIso hg h
  let p (i : ℕ) : ℕ := if i < c.length then i else if i < (c ++ e).length then i + 1 else c.length
  have hp : p (c ++ e).length = c.length := by
    simp only [p, List.length_append]
    split_ifs <;> omega
  have h1 : Q (fun i => w (p i)) (perm (IntervalPerm.swapLast c e [y]) ≫ g) :=
    hQ' _ hg fun i => congrArg w (by
      have := i.2
      rw [IntervalPerm.pos_swapLast]
      simp only [p, List.length_append, List.length_singleton] at this ⊢
      split_ifs <;> omega)
  have h2 := hQ (X := sequence ((c ++ e) ++ [y])) (X' := tensorObj (sequence (c ++ e))
    (sequence [y])) (v' := fun i => w (p i)) (appendIso (c ++ e) [y]) h1 fun i => rfl
  have h3 := hf h2 fun k s k' s' h => by
    rcases k' with ⟨i, hi⟩ | k'
    · obtain ⟨t, h3, h4⟩ := hvw k s (.inl ⟨p i, by
        simp only [p, List.length_append, List.length_singleton] at hi ⊢
        split_ifs <;> omega⟩) s' h
      exact ⟨t, h3, (congrArg (fun i => w i t) hp).trans h4⟩
    · obtain ⟨t, h3, h4⟩ := hvw k s (.inr k') s' h
      exact ⟨t, h3, (congrArg (fun i => w i t) hp).trans h4⟩
  have h4 := hQ' (v' := betweenMarks c.length a.length v w) (IntervalPerm.swapLast c a e)
    (hQ (X := tensorObj (sequence (c ++ e)) (sequence a)) (X' := sequence ((c ++ e) ++ a))
      (appendIso (c ++ e) a).symm h3 fun i => rfl) fun i => by
    have := i.2
    rw [IntervalPerm.pos_swapLast]
    simp only [betweenMarks, fedMarks, p, List.length_append] at this ⊢
    split_ifs <;> first | omega | exact congrArg _ (by omega)
  simpa only [between, beside, unjoin, join, Category.assoc] using h4

/-- A disc fed into an incoming interval of a disc. -/
theorem IsVertex.between_comp {f : sequence a ⟶ sequence [y]} (hf : IsVertex v v' f)
    {g : sequence ((c ++ [y]) ++ e) ⟶ R} (hg : IsVertex w w' g)
    (hvw : ∀ (k : Fin a.length ⊕ Fin 1) s (k' : Fin ((c ++ [y]) ++ e).length ⊕
      Fin R.boundary.1.numOpen) s', endMarks v v' k s = endMarks w w' k' s' →
        ∃ t, v' 0 t = endMarks v v' k s ∧ w c.length t = endMarks v v' k s) :
    IsVertex (betweenMarks c.length a.length v w) w' (between c f e ≫ g) :=
  between_comp_of (Q := fun w g => IsVertex w w' g) (fun e hg h => hg.strips_comp e h)
    (fun hg h => hf.fed (Z := sequence (c ++ e)) rfl hg h) hg hvw

/-- A morphism that agrees with the chain of a disc is the chain of a disc. -/
theorem IsVertex.of_agree {a' b' : List (L × L)}
    {f : (sequence a : ChainCategory _ K d) ⟶ sequence b}
    {f' : (sequence a' : ChainCategory _ K d) ⟶ sequence b'} (h : Agree f f')
    (hf : IsVertex v w f') : IsVertex v w f := by
  obtain ⟨rfl, rfl, h⟩ := h
  rwa [Agree.eq ⟨rfl, rfl, h⟩]

/-- The strip of one interval is a disc. -/
theorem isVertex_same {x y : L × L} (h : [x] = [y]) :
    IsVertex (V := Bool) (fun _ s => s) (fun _ s => s)
      (same h : (sequence [x] : ChainCategory (fillingFlags (orientationTheory L)) K d) ⟶ _) := by
  obtain ⟨s, hs, e⟩ := exists_strips_eq_vertex (X := sequence [x]) (Y := sequence [y]) (K := K)
    (d := d) (IntervalPerm.ofEq h).boundaryIso
  refine ⟨s, ⟨?_, .inr ⟨rfl, hs.isOne⟩⟩, e⟩
  convert! hs.1.isPolygon (0 : Fin 1) fun i => Subsingleton.elim (α := Fin 1) _ _ using 1
  exact funext fun k => by cases k <;> rfl

end Sequences

end StatementNotions.OpenModuli.Universal
