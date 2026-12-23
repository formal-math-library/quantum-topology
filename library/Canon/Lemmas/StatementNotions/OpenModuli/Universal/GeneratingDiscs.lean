/-
The surfaces of the generating discs with at most three intervals.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Existence
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Vertices

/-!
# Products, units and pairings of intervals

The chains of discs contain a product of two intervals, a unit and a pairing. Every pairing has an
inverse: the two form a zigzag, which is a simply connected surface between two intervals and hence
a strip, up to its orientation.

## Main results

* `StatementNotions.OpenModuli.Universal.exists_isVertex`: discs with given open boundaries exist.
* `StatementNotions.OpenModuli.Universal.exists_zigzag`: the inverse of a pairing.
-/

open CategoryTheory ChainFactorization Function

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open ChainDGCategory DGSymmetricMonoidalCategory OrientedCategory FlaggedFamily SurfaceFamily

variable {L : Type u} {K : Type u} [CommRing K] {d : ℤ} {a b : List (L × L)} {k : ℕ}

/-- Discs with given open boundaries exist. -/
theorem exists_isVertex (hb : b.length ≤ 1) (f : Fin a.length ⊕ Fin b.length ≃ Fin k ⊕ Fin 1)
    (l : Fin (k + 1) → L) {v w : ℕ → Bool → Fin (k + 1)} (hv : ∀ e s, endMarks v w e s =
      halfDiscMarks k (f e) (e.isLeft ^^ (f e).isLeft ^^ s))
    (hl : ∀ e s, sideLabel (openBoundary a) (openBoundary b) e s = l (endMarks v w e s)) :
    ∃ g : (sequence a : ChainCategory (fillingFlags (orientationTheory L)) K d) ⟶ sequence b,
      IsVertex v w g := by
  obtain ⟨X, hX⟩ := exists_isPolygon (α := openBoundary a) (β := openBoundary b) (n := 0) rfl rfl f
    l hv hl
  have := hX.simplyConnectedSpace
  obtain ⟨o, ho⟩ := exists_isStandard (X := X) hb
  exact ⟨_, ⟨X, o, fun _ => X.leastArcs, fun _ => isFilling_leastArcs, fun _ _ _ => le_rfl⟩,
    ⟨hX, ho⟩, rfl⟩

/-- The product of two intervals. -/
theorem exists_product (p q r : L) :
    ∃ g : (sequence [(p, q), (q, r)] : ChainCategory (fillingFlags (orientationTheory L)) K d) ⟶
      sequence [(p, r)], IsVertex (fun i s => Fin.ofNat 3 (i + s.toNat))
        (fun _ s => Fin.ofNat 3 (2 * s.toNat)) g :=
  exists_isVertex (k := 2) le_rfl (Equiv.refl _) ![p, q, r]
    (by rintro (i | i) (_ | _) <;> fin_cases i <;> rfl)
    (by rintro (i | i) (_ | _) <;> fin_cases i <;> rfl)

/-- The unit of an object. -/
theorem exists_unit (p : L) :
    ∃ g : (sequence [] : ChainCategory (fillingFlags (orientationTheory L)) K d) ⟶
      sequence [(p, p)], IsVertex (fun _ _ => (0 : Fin 1)) (fun _ _ => 0) g :=
  exists_isVertex (k := 0) le_rfl (Equiv.refl _) ![p]
    (fun _ _ => Subsingleton.elim (α := Fin 1) _ _)
    (by rintro (i | i) (_ | _) <;> fin_cases i <;> rfl)

/-- The pairing of an interval with the opposite one. -/
theorem exists_pairing (p q : L) :
    ∃ g : (sequence [(p, q), (q, p)] : ChainCategory (fillingFlags (orientationTheory L)) K d) ⟶
      sequence [], IsVertex (fun i s => if s = (i = 0) then (1 : Fin 2) else 0) (fun _ _ => 0) g :=
  exists_isVertex (a := [(p, q), (q, p)]) (b := []) (k := 1) zero_le_one
    ((Equiv.sumEmpty (Fin 2) (Fin 0)).trans (finSumFinEquiv (m := 1) (n := 1)).symm) ![p, q]
    (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨by rintro (_ | _) <;> rfl, by rintro (_ | _) <;> rfl⟩,
      fun i => i.elim0⟩)
    (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨by rintro (_ | _) <;> rfl, by rintro (_ | _) <;> rfl⟩,
      fun i => i.elim0⟩)

/-- A disc whose outgoing intervals are opposite. -/
theorem exists_copairing (p q : L) :
    ∃ X : SurfaceFamily (openBoundary []) (openBoundary [(p, q), (q, p)]) 0,
      SimplyConnectedSpace X.carrier := by
  obtain ⟨X, hX⟩ := exists_isPolygon (α := openBoundary []) (β := openBoundary [(p, q), (q, p)])
    (n := 0) (k := 1) rfl rfl ((Equiv.emptySum (Fin 0) (Fin 2)).trans
    (finSumFinEquiv (m := 1) (n := 1)).symm) ![q, p] (fun _ _ => rfl)
    (by rintro (i | i) (_ | _) <;> fin_cases i <;> rfl)
  exact ⟨X, hX.simplyConnectedSpace⟩

variable {X X' Y Y' : ChainCategory (fillingFlags (orientationTheory L)) K d}

/-- A simply connected surface between two intervals is a strip, up to its orientation. -/
theorem vertex_eq_strips (x : FlaggedFamily (orientationTheory L) X.boundary.1 Y.boundary.1 0
    (Fin (0 + 1))) [SimplyConnectedSpace x.surface.carrier] (hX : X.boundary.1.numOpen = 1)
    (e : BoundaryIso X.boundary.1 Y.boundary.1) :
    vertex x = strips e ∨ vertex x.reverse = strips e := by
  have hY : Y.boundary.1.numOpen = 1 := by
    have := Fintype.card_congr e.intervals
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨s, hs, es⟩ := exists_strips_eq_vertex (K := K) (d := d) e
  have hX' : ∀ l : Fin X.boundary.1.numOpen, l = ⟨0, hX ▸ one_pos⟩ := fun l =>
    Fin.ext (Nat.lt_one_iff.1 (l.2.trans_eq hX))
  have hs' : s.IsDisc fun _ b => b := ⟨hs.1.isPolygon _ hX', .inr ⟨hY, hs.isOne⟩⟩
  have hn : Nonempty (Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen) :=
    ⟨.inl ⟨0, hX ▸ one_pos⟩⟩
  have := hs'.isPolygon.simplyConnectedSpace
  have key : ∀ x' : FlaggedFamily (orientationTheory L) X.boundary.1 Y.boundary.1 0
      (Fin (0 + 1)), x'.surface = x.surface →
      IsStandard (X := x'.surface) x'.orientation → vertex x' = strips e := fun x' h hx' => by
    have hx : SimplyConnectedSpace x'.surface.carrier := h ▸ ‹_›
    rw [es]
    exact vertex_eq (v := x'.surface.side) ⟨⟨hx, id⟩, hx'⟩ hs' (next_eq_next (by omega)) (by omega)
  obtain ⟨o, ho⟩ := exists_isStandard (X := x.surface) hY.le
  rcases (isSmooth_orientationTheory L).eq_or_eq_neg o x.orientation with h | h
  · exact .inl (key x rfl (h ▸ ho))
  · exact .inr (key x.reverse rfl (show IsStandard (X := x.surface)
      ((orientationTheory L).neg x.orientation) from h ▸ ho))

/-- A simply connected surface and another one in a zigzag form a simply connected surface. -/
theorem exists_vertex_zigzag {P Q : ChainCategory (fillingFlags (orientationTheory L)) K d}
    (x : FlaggedFamily (orientationTheory L) X.boundary.1 Y.boundary.1 0 (Fin (0 + 1)))
    (y : FlaggedFamily (orientationTheory L) X'.boundary.1 Y'.boundary.1 0 (Fin (0 + 1)))
    [SimplyConnectedSpace x.surface.carrier] [SimplyConnectedSpace y.surface.carrier]
    (e : BoundaryIso (P.boundary.1.union Y.boundary.1) (Q.boundary.1.union X'.boundary.1))
    {c : Fin P.boundary.1.numOpen} {c' : Fin Q.boundary.1.numOpen} {o r : Fin Y.boundary.1.numOpen}
    {o' r' : Fin X'.boundary.1.numOpen}
    (hP : ∀ k : Fin (P.boundary.1.union X.boundary.1).numOpen, k = Fin.castAdd _ c)
    (hQ : ∀ k : Fin (Q.boundary.1.union Y'.boundary.1).numOpen, k = Fin.castAdd _ c')
    (hY : ∀ k, k = o ∨ k = r) (hX' : ∀ k, k = o' ∨ k = r')
    (hc : e.intervals (Fin.castAdd _ c) = Fin.natAdd _ r')
    (hr : e.intervals (Fin.natAdd _ r) = Fin.castAdd _ c')
    (ho : e.intervals (Fin.natAdd _ o) = Fin.natAdd _ o') :
    ∃ z : FlaggedFamily (orientationTheory L) (P.boundary.1.union X.boundary.1)
        (Q.boundary.1.union Y'.boundary.1) 0 (Fin (0 + 1)), SimplyConnectedSpace z.surface.carrier ∧
      tensorHom (𝟙 P) (vertex x) ≫ strips (X := tensorObj P Y) (Y := tensorObj Q X') e ≫
        tensorHom (𝟙 Q) (vertex y) = vertex (X := tensorObj P X) (Y := tensorObj Q Y') z := by
  obtain ⟨s, u, i₁, j₁, hs, hu, eu⟩ := exists_tensorHom_vertex (K := K) (d := d) (Z := P) x
  obtain ⟨s', u', i₂, j₂, hs', hu', eu'⟩ := exists_tensorHom_vertex (K := K) (d := d) (Z := Q) y
  obtain ⟨t, ht, et⟩ := exists_strips_eq_vertex (X := tensorObj P Y) (Y := tensorObj Q X') e
  obtain ⟨w, i₃, j₃, hw, ew⟩ := exists_comp_vertex (X := tensorObj P Y) (Y := tensorObj Q X')
    (Z := tensorObj Q Y') t u'
  obtain ⟨z, i, j, hz, ez⟩ := exists_comp_vertex (X := tensorObj P X) (Y := tensorObj P Y)
    (Z := tensorObj Q Y') u w
  refine ⟨z, ?_, by rw [eu, eu', et, ew, ez]⟩
  obtain ⟨hu, -⟩ := hu
  obtain ⟨hu', -⟩ := hu'
  obtain ⟨hw, -⟩ := hw
  obtain ⟨hz, -⟩ := hz
  exact (hu.isGluedAt_zigzag hs.1 hu' hs'.1 ht.1 hw hz hP hQ hY hX' hc hr ho).simplyConnectedSpace

/-- **Every pairing has an inverse**, the chain of a disc whose outgoing intervals are opposite. -/
theorem exists_zigzag {p q : L} {V : Type} {v w : ℕ → Bool → V}
    {g : (sequence [(p, q), (q, p)] : ChainCategory (fillingFlags (orientationTheory L)) K d) ⟶
      sequence []} (hg : IsVertex v w g) :
    ∃ x : FlaggedFamily (orientationTheory L) (openBoundary []) (openBoundary [(q, p), (p, q)]) 0
      (Fin (0 + 1)), SimplyConnectedSpace x.surface.carrier ∧
      same (show [(p, q)] = [(p, q)] ++ [] from rfl) ≫
        beside [(p, q)] (vertex (X := sequence []) (Y := sequence [(q, p), (p, q)]) x) ≫
          same (show [(p, q)] ++ [(q, p), (p, q)] = ([] ++ [(p, q), (q, p)]) ++ [(p, q)] from rfl) ≫
            between [] g [(p, q)] ≫ same (show ([] ++ []) ++ [(p, q)] = [(p, q)] from rfl) =
              𝟙 (sequence [(p, q)]) := by
  let s (b : List (L × L)) : ChainCategory (fillingFlags (orientationTheory L)) K d := sequence b
  let e₁ := (appendIso [(p, q)] []).symm
  let e := ((appendIso [(p, q)] [(q, p), (p, q)]).trans
    (IntervalPerm.swapLast [] [(p, q), (q, p)] [(p, q)]).boundaryIso).trans
      (appendIso [(p, q)] [(p, q), (q, p)]).symm
  let e₂ := (appendIso [(p, q)] []).trans (IntervalPerm.swapLast [] [(p, q)] []).boundaryIso
  have key : ∀ f : s [] ⟶ s [(q, p), (p, q)], same (show [(p, q)] = [(p, q)] ++ [] from rfl) ≫
      beside [(p, q)] f ≫
        same (show [(p, q)] ++ [(q, p), (p, q)] = ([] ++ [(p, q), (q, p)]) ++ [(p, q)] from rfl) ≫
          between [] g [(p, q)] ≫ same (show ([] ++ []) ++ [(p, q)] = [(p, q)] from rfl) =
      strips (X := s [(p, q)]) (Y := tensorObj (s [(p, q)]) (s [])) e₁ ≫
        (tensorHom (𝟙 (s [(p, q)])) f ≫ strips (X := tensorObj (s [(p, q)]) (s [(q, p), (p, q)]))
          (Y := tensorObj (s [(p, q)]) (s [(p, q), (q, p)])) e ≫ tensorHom (𝟙 (s [(p, q)])) g) ≫
            strips (X := tensorObj (s [(p, q)]) (s [])) (Y := s [(p, q)]) e₂ := fun f => by
    have h1 : strips (X := tensorObj (s [(p, q)]) (s [(q, p), (p, q)]))
          (Y := tensorObj (s [(p, q)]) (s [(p, q), (q, p)])) e =
        (join [(p, q)] [(q, p), (p, q)] ≫ perm (IntervalPerm.swapLast [] [(p, q), (q, p)]
          [(p, q)])) ≫ unjoin [(p, q)] [(p, q), (q, p)] :=
      ((congrArg (· ≫ _) (strips_comp (X := tensorObj (s [(p, q)]) (s [(q, p), (p, q)]))
        (Y := s [(p, q), (q, p), (p, q)]) (Z := s [(p, q), (p, q), (q, p)]) _ _)).trans (strips_comp
          (X := tensorObj (s [(p, q)]) (s [(q, p), (p, q)])) (Y := s [(p, q), (p, q), (q, p)])
            (Z := tensorObj (s [(p, q)]) (s [(p, q), (q, p)])) _ _)).symm
    have h2 : strips (X := tensorObj (s [(p, q)]) (s [])) (Y := s [(p, q)]) e₂ =
        join [(p, q)] [] ≫ perm (IntervalPerm.swapLast [] [(p, q)] []) :=
      (strips_comp (X := tensorObj (s [(p, q)]) (s [])) (Y := s [(p, q)]) (Z := s [(p, q)]) _
        _).symm
    rw [h1, h2]
    change 𝟙 _ ≫ (unjoin [(p, q)] [] ≫ tensorHom (𝟙 (s [(p, q)])) f ≫
      join [(p, q)] [(q, p), (p, q)]) ≫ 𝟙 _ ≫ (perm _ ≫ (unjoin [(p, q)] [(p, q), (q, p)] ≫
        tensorHom (𝟙 (s [(p, q)])) g ≫ join [(p, q)] []) ≫ perm _) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
    rfl
  obtain ⟨X, hX⟩ := exists_copairing q p
  obtain ⟨o⟩ := (isSmooth_orientationTheory L).nonempty X
  let x : FlaggedFamily (orientationTheory L) (openBoundary []) (openBoundary [(q, p), (p, q)]) 0
    (Fin (0 + 1)) := ⟨X, o, fun _ => X.leastArcs, fun _ => isFilling_leastArcs, fun _ _ _ => le_rfl⟩
  have hx : SimplyConnectedSpace x.surface.carrier := hX
  obtain ⟨y, hy, rfl⟩ := hg
  have := hy.isPolygon.simplyConnectedSpace
  obtain ⟨z, hz, ez⟩ := exists_vertex_zigzag (P := s [(p, q)]) (Q := s [(p, q)]) (X := s [])
    (Y := s [(q, p), (p, q)]) (X' := s [(p, q), (q, p)]) (Y' := s []) x y e (c := (0 : Fin 1))
    (c' := (0 : Fin 1)) (o := (0 : Fin 2)) (r := (1 : Fin 2)) (o' := (1 : Fin 2))
    (r' := (0 : Fin 2))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (Fin.forall_fin_two.2 ⟨.inl rfl, .inr rfl⟩) (Fin.forall_fin_two.2 ⟨.inr rfl, .inl rfl⟩) rfl rfl
    rfl
  have h1 : strips (X := s [(p, q)]) (Y := tensorObj (s [(p, q)]) (s [])) e₁ ≫ 𝟙 _ ≫
      strips (X := tensorObj (s [(p, q)]) (s [])) (Y := s [(p, q)]) e₂ = 𝟙 _ := by
    rw [Category.id_comp]
    refine (strips_comp (X := s [(p, q)]) (Y := tensorObj (s [(p, q)]) (s [])) (Z := s [(p, q)]) e₁
      e₂).trans (congrArg strips (TheoryCalabiYau.boundaryIso_ext rfl fun i => ?_))
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  let φ (f : s [] ⟶ s [(q, p), (p, q)]) := tensorHom (𝟙 (s [(p, q)])) f ≫
    strips (X := tensorObj (s [(p, q)]) (s [(q, p), (p, q)]))
      (Y := tensorObj (s [(p, q)]) (s [(p, q), (q, p)])) e ≫ tensorHom (𝟙 (s [(p, q)])) (vertex y)
  have h2 : ∀ (c : K) f, φ (c • f) = c • φ f := fun c f => by
    simp only [φ]
    rw [map_smul, Linear.smul_comp]
  rcases vertex_eq_strips (X := tensorObj (s [(p, q)]) (s [])) (Y := tensorObj (s [(p, q)]) (s []))
    z rfl (.refl _) with h | h
  · exact ⟨x, hx, (key _).trans ((congrArg (fun f => _ ≫ f ≫ _) (ez.trans h)).trans h1)⟩
  · have h3 := (congrArg φ (vertex_reverse (X := s []) (Y := s [(q, p), (p, q)]) x)).trans
      ((h2 _ _).trans ((congrArg (((d.negOnePow : ℤ) : K) • ·) ez).trans
        ((vertex_reverse (X := tensorObj (s [(p, q)]) (s []))
          (Y := tensorObj (s [(p, q)]) (s [])) z).symm.trans h)))
    exact ⟨x.reverse, hx, (key _).trans ((congrArg (fun f => _ ≫ f ≫ _) h3).trans h1)⟩

end StatementNotions.OpenModuli.Universal
