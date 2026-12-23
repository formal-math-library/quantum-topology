import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.KhovanovCubeComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareCertificate
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SubquotientSquare
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.TorusKnotPart

/-!
# The square on the degree-eleven part of the torus knot `T(3, 4)`

In a Khovanov functor of the diagram on the quantum degree eleven the generators below height two
and those of height two outside the class are stable. In the quotient the generators of the table
are stable, and the subfunctor on them has the shape of the table, so a non-zero square. Its
cocycles in height two are constant as the table is connected there, so they extend to the
quotient, on which the class is a cocycle; hence the functor has a non-zero square.
-/

noncomputable section

open scoped Classical

namespace Canon.LinkHomology.TorusKnotPart

open RealizationCohomology
open ModTwoCochain (HasSquare)
open LinkDiagram (torusThreeFour)

variable {F : BurnsideCubeFunctor torusThreeFour.numCrossings}
  (gen : ∀ v, F.obj v ≃ {g : KhovanovGenerator torusThreeFour.toUnorientedDiagram //
    g.state = vertexState v ∧ g.quantumDegree ∈ ({11} : Set ℤ)})

/-- The generators of height below two, and those of height two outside the class. -/
def lowPart (v : CubeVertex torusThreeFour.numCrossings) : Set (F.obj v) :=
  {x | (vertexState v).card < 2 ∨ ((vertexState v).card = 2 ∧ (gen v x).1 ∉ squareClass)}

theorem isStable_lowPart : F.IsStable (lowPart gen) := fun {u v h} a ha => Or.inl <| by
  have := Finset.card_lt_card (vertexState_ssubset h)
  rcases ha with ha | ⟨ha, -⟩ <;> omega

/-- The generators of the table among those left. -/
def tablePart (v : CubeVertex torusThreeFour.numCrossings) :
    Set ((BurnsideCubeFunctor.quot (isStable_lowPart gen)).obj v) :=
  {x | (gen v x.1).1 ∈ Set.range tableGenerator}

variable (hedge : EdgeCondition gen)

include hedge in
/-- The ends of a span element of an edge are joined by the differential. -/
theorem differential_ne_zero_of_span {u v : CubeVertex torusThreeFour.numCrossings} {h : v < u}
    (hc : (vertexState u).card = (vertexState v).card + 1) (a : F.hom u v h) :
    khovanovDifferential ℤ torusThreeFour (Pi.single (gen v (F.tgt a)).1 1)
      (gen u (F.src a)).1 ≠ 0 := by
  intro h0
  have := hedge u v h hc (F.src a) (F.tgt a)
  rw [if_neg (not_not.2 h0), Nat.card_eq_zero] at this
  rcases this with hE | hI
  · exact hE.false ⟨a, rfl, rfl⟩
  · exact hI.not_finite inferInstance

/-- The element of the functor named by a generator of the table. -/
def tableElement (g : Fin 48) : F.obj (SquareTable.vertex g) :=
  (gen _).symm ⟨tableGenerator g, state_tableGenerator g, quantumDegree_tableGenerator g⟩

theorem gen_tableElement (g : Fin 48) :
    (gen _ (tableElement gen g)).1 = tableGenerator g := by
  rw [tableElement, Equiv.apply_symm_apply]

theorem vertex_eq_of_tableGenerator {v : CubeVertex torusThreeFour.numCrossings} {x : F.obj v}
    {g : Fin 48} (h : tableGenerator g = (gen v x).1) : SquareTable.vertex g = v :=
  vertexState_injective <| by
    rw [← state_tableGenerator, h, (gen v x).2.1]

theorem tableElement_notMem (g : Fin 48) : tableElement gen g ∉ lowPart gen _ := by
  rintro (h | ⟨h, hc⟩)
  · have := (SquareTable.card_vertex g).1
    omega
  · exact hc ((gen_tableElement gen g).symm ▸ (tableGenerator_mem_squareClass_iff g).2 h)

theorem squareClass_of_notMem {v : CubeVertex torusThreeFour.numCrossings} {x : F.obj v}
    (hx : x ∉ lowPart gen v) :
    2 ≤ (vertexState v).card ∧ ((vertexState v).card = 2 → (gen v x).1 ∈ squareClass) :=
  ⟨not_lt.1 fun h => hx (Or.inl h), fun h => by_contra fun hc => hx (Or.inr ⟨h, hc⟩)⟩

include hedge in
theorem isStable_tablePart :
    (BurnsideCubeFunctor.quot (isStable_lowPart gen)).IsStable (tablePart gen) := by
  rintro u v h ⟨a, ha⟩ ⟨g, hg⟩
  change tableGenerator g = (gen u (F.src a)).1 at hg
  show (gen v (F.tgt a)).1 ∈ Set.range tableGenerator
  obtain ⟨hv, hclass⟩ := squareClass_of_notMem gen ha
  have hu : (vertexState u).card ≤ 4 :=
    vertex_eq_of_tableGenerator gen hg ▸ (SquareTable.card_vertex g).2
  have hlt := Finset.card_lt_card (vertexState_ssubset h)
  -- an edge down from the table stays in it, above height three or into the class
  have step : ∀ {u' v' : CubeVertex torusThreeFour.numCrossings} {h' : v' < u'}
      (b : F.hom u' v' h') {g' : Fin 48}, tableGenerator g' = (gen u' (F.src b)).1 →
      (vertexState u').card = (vertexState v').card + 1 →
      ((vertexState u').card = 4 ∨
        ((vertexState u').card = 3 ∧ (gen v' (F.tgt b)).1 ∈ squareClass)) →
      (gen v' (F.tgt b)).1 ∈ Set.range tableGenerator := by
    intro u' v' h' b g' hg' hc hcase
    have hd := differential_ne_zero_of_span gen hedge hc b
    rw [← hg'] at hd
    have hcard : (vertexState (SquareTable.vertex g')).card = (vertexState u').card := by
      rw [vertex_eq_of_tableGenerator gen hg']
    rcases hcase with h4 | ⟨h3, hmem⟩
    · exact exists_tableGenerator_of_differential (hcard.trans h4) hd
    · exact exists_tableGenerator_of_mem_squareClass (hcard.trans h3) hmem hd
  by_cases hc : (vertexState u).card = (vertexState v).card + 1
  · refine step a hg hc ?_
    by_cases h4 : (vertexState u).card = 4
    · exact Or.inl h4
    · exact Or.inr ⟨by omega, hclass (by omega)⟩
  · obtain ⟨i, hi, hi'⟩ := Finset.exists_of_ssubset (vertexState_ssubset h)
    have hvw : v < clearBit u i := lt_of_le_of_ne (fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp only [mem_vertexState, Bool.not_eq_true] at hi'
        simp [hi']
      · simpa [clearBit, hj] using h.le j) fun e => by
        have := congrArg (fun w => (vertexState w).card) e
        simp only [vertexState_clearBit, Finset.card_erase_of_mem hi] at this
        omega
    let p := (F.comp (clearBit_lt hi) hvw).symm a
    have hsrc : F.src p.1.2 = F.src a := by
      rw [← F.src_comp (clearBit_lt hi) hvw p, Equiv.apply_symm_apply]
    have htgt : F.tgt p.1.1 = F.tgt a := by
      rw [← F.tgt_comp (clearBit_lt hi) hvw p, Equiv.apply_symm_apply]
    have hw : (vertexState (clearBit u i)).card + 1 = (vertexState u).card := by
      rw [vertexState_clearBit, Finset.card_erase_add_one hi]
    obtain ⟨g', hg'⟩ := step p.1.2 (g' := g) (by rw [hsrc]; exact hg) hw.symm (Or.inl (by omega))
    rw [← p.2] at hg'
    rw [← htgt]
    exact step p.1.1 hg' (by omega) (Or.inr ⟨by omega, htgt ▸ hclass (by omega)⟩)

variable (hS : (BurnsideCubeFunctor.quot (isStable_lowPart gen)).IsStable (tablePart gen))

/-- The generators of the subfunctor are those of the table. -/
def tableEquiv (v : CubeVertex torusThreeFour.numCrossings) :
    (BurnsideCubeFunctor.sub hS).obj v ≃ {g : Fin 48 // SquareTable.vertex g = v} :=
  Equiv.ofBijective (fun x : (BurnsideCubeFunctor.sub hS).obj v =>
      ⟨Classical.choose x.2, vertex_eq_of_tableGenerator gen (Classical.choose_spec x.2)⟩)
    ⟨fun x y h => Subtype.ext (Subtype.ext ((gen v).injective (Subtype.ext <| by
        rw [← Classical.choose_spec x.2, ← Classical.choose_spec y.2,
          show Classical.choose x.2 = Classical.choose y.2 from congrArg Subtype.val h]))),
      fun ⟨g, hg⟩ => by
        subst hg
        refine ⟨⟨⟨tableElement gen g, tableElement_notMem gen g⟩,
          ⟨g, (gen_tableElement gen g).symm⟩⟩, Subtype.ext (tableGenerator_injective ?_)⟩
        exact (Classical.choose_spec (p := fun g' => tableGenerator g' = _)
          ⟨g, (gen_tableElement gen g).symm⟩).trans (gen_tableElement gen g)⟩

theorem gen_tableEquiv {v : CubeVertex torusThreeFour.numCrossings}
    (x : (BurnsideCubeFunctor.sub hS).obj v) :
    (gen v x.1.1).1 = tableGenerator (tableEquiv gen hS v x).1 :=
  (Classical.choose_spec x.2).symm

include hedge in
theorem card_span_tableEquiv {u v : CubeVertex torusThreeFour.numCrossings} (h : v < u)
    (hc : (vertexState u).card = (vertexState v).card + 1)
    (x : (BurnsideCubeFunctor.sub hS).obj u) (y : (BurnsideCubeFunctor.sub hS).obj v) :
    Nat.card {a : (BurnsideCubeFunctor.sub hS).hom u v h //
        (BurnsideCubeFunctor.sub hS).src a = x ∧ (BurnsideCubeFunctor.sub hS).tgt a = y} =
      if SquareTable.covers (tableEquiv gen hS u x).1 (tableEquiv gen hS v y).1 then 1 else 0 := by
  rw [card_span_sub, card_span_quot,
    hedge u v h hc x.1.1 y.1.1, gen_tableEquiv gen hS x, gen_tableEquiv gen hS y]
  exact if_congr (differential_tableGenerator_ne_zero_iff _ _) rfl rfl

/-- A cocycle of the subfunctor takes equal values on the two elements below a middle one. -/
theorem eq_of_covers {k : ℕ} (hedge : EdgeCondition gen)
    {c : CellCochain (BurnsideCubeFunctor.sub hS) k (2 + k)} (hc : IsCellCocycle c) {g a b : Fin 48}
    (hg : (vertexState (SquareTable.vertex g)).card = 3)
    (ha : SquareTable.vertex a < SquareTable.vertex g)
    (hb : SquareTable.vertex b < SquareTable.vertex g) (hab : a ≠ b)
    (hga : SquareTable.covers g a = true) (hgb : SquareTable.covers g b = true)
    (honly : ∀ g', SquareTable.covers g g' = true → g' = a ∨ g' = b)
    (za zb : VertexIndex (BurnsideCubeFunctor.sub hS) k (2 + k))
    (hza : (tableEquiv gen hS za.1.1 za.1.2).1 = a)
    (hzb : (tableEquiv gen hS zb.1.1 zb.1.2).1 = b) :
    c (Finsupp.single za 1) = c (Finsupp.single zb 1) := by
  have : Fintype (VertexIndex (BurnsideCubeFunctor.sub hS) k (2 + k)) := Fintype.ofFinite _
  let x := (tableEquiv gen hS _).symm ⟨g, rfl⟩
  let z : VertexIndex (BurnsideCubeFunctor.sub hS) k (2 + k + 1) :=
    ⟨⟨SquareTable.vertex g, x⟩,
      show (vertexState (SquareTable.vertex g)).card + k = 2 + k + 1 by omega⟩
  have hx : (tableEquiv gen hS z.1.1 z.1.2).1 = g := by
    show ((tableEquiv gen hS _) ((tableEquiv gen hS _).symm _)).1 = g
    rw [Equiv.apply_symm_apply]
  have coef : ∀ z' : VertexIndex (BurnsideCubeFunctor.sub hS) k (2 + k),
      (if h : z'.1.1 < z.1.1 then (Nat.card {a : (BurnsideCubeFunctor.sub hS).hom _ _ h //
        (BurnsideCubeFunctor.sub hS).src a = z.1.2 ∧
          (BurnsideCubeFunctor.sub hS).tgt a = z'.1.2} : ZMod 2) else 0) =
      if z'.1.1 < z.1.1 ∧ SquareTable.covers g (tableEquiv gen hS z'.1.1 z'.1.2).1 = true
        then 1 else 0 := fun z' => by
    by_cases h : z'.1.1 < z.1.1
    · rw [dif_pos h, card_span_tableEquiv gen hedge hS h (by have := z.2; have := z'.2; omega), hx]
      simp [h, apply_ite (Nat.cast : ℕ → ZMod 2)]
    · simp [h]
  have inj : ∀ z' z'' : VertexIndex (BurnsideCubeFunctor.sub hS) k (2 + k),
      (tableEquiv gen hS z'.1.1 z'.1.2).1 = (tableEquiv gen hS z''.1.1 z''.1.2).1 → z' = z'' := by
    rintro ⟨⟨v, y⟩, hv⟩ ⟨⟨v', y'⟩, hv'⟩ e
    obtain rfl : v = v' := (tableEquiv gen hS v y).2.symm.trans
      ((congrArg SquareTable.vertex e).trans (tableEquiv gen hS v' y').2)
    obtain rfl : y = y' := (tableEquiv gen hS v).injective (Subtype.ext e)
    rfl
  have key := (isCellCocycle_iff.1 hc) z
  rw [apply_vertexBoundary_eq_sum, Finset.sum_eq_add za zb] at key
  · have hva : za.1.1 < z.1.1 := by
      rw [← (tableEquiv gen hS za.1.1 za.1.2).2, hza]; exact ha
    have hvb : zb.1.1 < z.1.1 := by
      rw [← (tableEquiv gen hS zb.1.1 zb.1.2).2, hzb]; exact hb
    rw [coef za, coef zb, if_pos ⟨hva, hza ▸ hga⟩, if_pos ⟨hvb, hzb ▸ hgb⟩, one_mul, one_mul,
      CharTwo.add_eq_zero] at key
    exact key
  · exact fun e => hab (by rw [← hza, ← hzb, e])
  · intro z' _ hne
    rw [coef, if_neg, zero_mul]
    rintro ⟨-, hcov⟩
    rcases honly _ hcov with e | e
    · exact hne.1 (inj _ _ (e.trans hza.symm))
    · exact hne.2 (inj _ _ (e.trans hzb.symm))
  · simp
  · simp

/-- A bottom of the table as an element of the subfunctor over a vertex of weight two. -/
def bottomIndex {k : ℕ} {g : Fin 48} (hg : (vertexState (SquareTable.vertex g)).card = 2) :
    VertexIndex (BurnsideCubeFunctor.sub hS) k (2 + k) :=
  ⟨⟨SquareTable.vertex g, (tableEquiv gen hS _).symm ⟨g, rfl⟩⟩,
    show (vertexState (SquareTable.vertex g)).card + k = 2 + k by rw [hg]⟩

theorem tableEquiv_bottomIndex {k : ℕ} {g : Fin 48}
    (hg : (vertexState (SquareTable.vertex g)).card = 2) :
    (tableEquiv gen hS _ (bottomIndex gen hS (k := k) hg).1.2).1 = g :=
  congrArg Subtype.val ((tableEquiv gen hS _).apply_symm_apply _)

theorem eq_bottomIndex {k : ℕ} (z : VertexIndex (BurnsideCubeFunctor.sub hS) k (2 + k)) :
    ∃ (g : Fin 48) (hg : (vertexState (SquareTable.vertex g)).card = 2),
      z = bottomIndex gen hS hg := by
  obtain ⟨⟨v, x⟩, hv⟩ := z
  obtain ⟨⟨g, rfl⟩, rfl⟩ := (tableEquiv gen hS v).symm.surjective x
  exact ⟨g, Nat.add_right_cancel hv, rfl⟩

/-- Each bottom of the table but the first shares a middle one with an earlier bottom only. -/
theorem bottom_link {g : Fin 48} (hg : (vertexState (SquareTable.vertex g)).card = 2)
    (h0 : g ≠ 0) : ∃ m b : Fin 48, b < g ∧ (vertexState (SquareTable.vertex m)).card = 3 ∧
      (vertexState (SquareTable.vertex b)).card = 2 ∧
      SquareTable.vertex g < SquareTable.vertex m ∧ SquareTable.vertex b < SquareTable.vertex m ∧
      SquareTable.covers m g = true ∧ SquareTable.covers m b = true ∧
      ∀ g', SquareTable.covers m g' = true → g' = g ∨ g' = b := by
  refine ⟨(![0, 9, 11, 15, 16, 20, 19, 27, 31] : Fin 9 → Fin 48) (Fin.ofNat 9 g),
    (![0, 0, 0, 0, 1, 1, 0, 0, 2] : Fin 9 → Fin 48) (Fin.ofNat 9 g), ?_⟩
  simp only [Pi.lt_def, Pi.le_def]
  revert g
  decide +kernel

theorem card_vertex_zero : (vertexState (SquareTable.vertex 0)).card = 2 := by
  decide +kernel

include hedge in
/-- A cocycle of the subfunctor in height two is constant. -/
theorem eq_bottom_zero {k : ℕ} {c : CellCochain (BurnsideCubeFunctor.sub hS) k (2 + k)}
    (hc : IsCellCocycle c) : ∀ (g : Fin 48) (hg : (vertexState (SquareTable.vertex g)).card = 2),
      c (Finsupp.single (bottomIndex gen hS hg) 1) =
        c (Finsupp.single (bottomIndex gen hS card_vertex_zero) 1) := by
  intro g
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    intro hg
    by_cases h0 : g = 0
    · subst h0; rfl
    obtain ⟨m, b, hb, hm, hb2, hgm, hbm, hmg, hmb, honly⟩ := bottom_link hg h0
    rw [← ih b hb hb2]
    exact eq_of_covers gen hS hedge hc hm hgm hbm hb.ne' hmg hmb honly _ _
      (tableEquiv_bottomIndex gen hS hg) (tableEquiv_bottomIndex gen hS hb2)

include hedge in
/-- A constant cochain in height two of the quotient is a cocycle. -/
theorem isCellCocycle_const {k : ℕ} (t : ZMod 2) :
    IsCellCocycle (q := 2 + k) (ElementComplex.ofValues fun _ => t :
      CellCochain (BurnsideCubeFunctor.quot (isStable_lowPart gen)) k (2 + k)) := by
  have : Fintype (VertexIndex (BurnsideCubeFunctor.quot (isStable_lowPart gen)) k (2 + k)) :=
    Fintype.ofFinite _
  refine isCellCocycle_iff.2 fun z => ?_
  have coef : ∀ z' : VertexIndex (BurnsideCubeFunctor.quot (isStable_lowPart gen)) k (2 + k),
      (if h : z'.1.1 < z.1.1 then (Nat.card {a : (BurnsideCubeFunctor.quot
          (isStable_lowPart gen)).hom _ _ h //
        (BurnsideCubeFunctor.quot (isStable_lowPart gen)).src a = z.1.2 ∧
          (BurnsideCubeFunctor.quot (isStable_lowPart gen)).tgt a = z'.1.2} : ZMod 2) else 0) =
      if khovanovDifferential ℤ torusThreeFour (Pi.single (gen z'.1.1 z'.1.2.1).1 1)
        (gen z.1.1 z.1.2.1).1 ≠ 0 then 1 else 0 := fun z' => by
    by_cases h : z'.1.1 < z.1.1
    · rw [dif_pos h, card_span_quot,
        hedge _ _ h (by have := z'.2; omega)]
      split_ifs <;> simp
    · rw [dif_neg h, if_neg]
      intro hd
      refine hd ?_
      rw [khovanovDifferential, bracketDifferential_single,
        differentialCoeff_eq_zero_of_forall]
      intro i hi hs
      rw [(gen _ _).2.1] at hi
      rw [(gen _ _).2.1, (gen _ _).2.1] at hs
      exact h (lt_of_vertexState_insert hi hs)
  rw [apply_vertexBoundary_eq_sum]
  simp only [coef, ElementComplex.ofValues_single, one_smul, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_zero (0 : ZMod 2)]
  refine congrArg₂ (· * ·) ?_ rfl |>.trans (zero_mul t) |>.trans (mul_zero _).symm
  rw [ZMod.natCast_eq_zero_iff_even]
  convert even_card_squareClass (gen z.1.1 z.1.2.1).1 using 1
  refine Finset.card_bij (fun z' _ => (gen z'.1.1 z'.1.2.1).1) (fun z' hz' => ?_) ?_ ?_
  · exact Finset.mem_filter.2 ⟨(squareClass_of_notMem gen z'.1.2.2).2 (by have := z'.2; omega),
      (Finset.mem_filter.1 hz').2⟩
  · rintro ⟨⟨v, y⟩, hv⟩ - ⟨⟨v', y'⟩, hv'⟩ - e
    obtain rfl : v = v' := vertexState_injective
      ((gen v y.1).2.1.symm.trans ((congrArg KhovanovGenerator.state e).trans (gen v' y'.1).2.1))
    obtain rfl : y = y' := Subtype.ext ((gen v).injective (Subtype.ext e))
    rfl
  · intro y hy
    obtain ⟨hy, hd⟩ := Finset.mem_filter.1 hy
    obtain ⟨-, h2, h11⟩ := classCode_spec hy
    have hs : y.state = vertexState (vertexOfState y.state) :=
      (vertexState_vertexOfState _).symm
    have he : (gen _ ((gen _).symm ⟨y, hs, h11⟩)).1 = y := by rw [Equiv.apply_symm_apply]
    refine ⟨⟨⟨vertexOfState y.state, ⟨(gen _).symm ⟨y, hs, h11⟩, ?_⟩⟩,
      show (vertexState _).card + k = 2 + k by rw [← hs, h2]⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, he.symm ▸ hd⟩, he⟩
    rintro (hlt | ⟨-, hout⟩)
    · rw [← hs, h2] at hlt
      omega
    · exact hout (he.symm ▸ hy)

/-- The square on the degree-eleven Khovanov functor of the diagram of `T(3, 4)`. -/
theorem hasSquare_torusThreeFour {left : Bool} (hF : IsKhovanovFunctor torusThreeFour {11} F left)
    {k : ℕ} (hk : torusThreeFour.numCrossings < k) (r : SpatialRefinement F k) :
    HasSquare ({{base r}} : Set (Set r.Realization)) (2 + k) := by
  obtain ⟨gen, hedge, -⟩ := hF
  have hS : (BurnsideCubeFunctor.quot (isStable_lowPart gen)).IsStable (tablePart gen) :=
    isStable_tablePart gen hedge
  refine hasSquare_of_subquotient (isStable_lowPart gen) hS (by omega) r
    (fun v x hx => by rcases hx with hx | ⟨hx, -⟩ <;> omega) (fun c' hc' => ?_)
    (SquareTable.hasSquare_of_isEdgeTable (gen := tableEquiv gen hS)
      (fun u v h hc x y => card_span_tableEquiv gen hedge hS h hc x y) hk _)
  refine ⟨_, isCellCocycle_const gen hedge
    (c' (Finsupp.single (bottomIndex gen hS card_vertex_zero) 1)),
    Finsupp.addHom_ext fun z s => ?_⟩
  obtain ⟨g, hg, rfl⟩ := eq_bottomIndex gen hS z
  rw [← Finsupp.smul_single_one _ s, AddMonoidHom.comp_apply]
  simp only [map_zsmul]
  congr 1
  rw [CellularMap.vertexImage, ElementComplex.ofValues_single, one_smul]
  show (ElementComplex.ofValues _) (Finsupp.single _ 1) = _
  rw [ElementComplex.ofValues_single, one_smul, eq_bottom_zero gen hedge hS hc' g hg]

end Canon.LinkHomology.TorusKnotPart

end
