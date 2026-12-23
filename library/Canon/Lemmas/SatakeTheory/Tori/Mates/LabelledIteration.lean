import Canon.Lemmas.LanglandsSpectral.HK.CommutingSquares
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions

/-!
# Two colours acting in turn on a module with labels

On a module with any labels, the convolution of two Hecke colours acts as the first colour followed
by the second.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main definitions and results

* `SatakeTheory.ModuleFibre.actFirstAt`: the first of two colours acts at given labels.
* `SatakeTheory.ModuleFibre.IsAction.iterate_at`: a convolution acts as its two colours in turn.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat Limits
  AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsTheory LanglandsSpectral

namespace SatakeTheory.ModuleFibre

variable (n r : ℕ) {s : ℕ}

/-- The first of two colours acts on the module at the labels `e` and the second is kept. -/
def actFirstAt (e : Fin (n + 1) → Fin s) :
    withModule.{w} (pairObject n r).points s ⟶ withModule (heckeObject r).points s where
  points := Hom.points (X := pairObject n r) (Y := laterObject n r) (actFirstMap n r)
  scalars := fun i => Fin.elim0 i
  act (a : Fin 2) :=
    match a with
    | 0 => some e
    | 1 => none
  index_of_act (a : Fin 2) h := by
    match a with
    | 0 => rfl
    | 1 => exact nomatch (h : false = true)
  cluster_of_act (a : Fin 2) h _ _ := by
    match a with
    | 0 => trivial
    | 1 => exact nomatch (h : false = true)
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total (a : Fin 2) (a' : Fin 2) h h' hne := by
    match a, a' with
    | 0, 0 => exact absurd rfl hne
    | 1, _ => exact nomatch (h.1 : false = true)
    | 0, 1 => exact nomatch (h'.1 : false = true)

/-- The first colour acts and the second is forgotten. -/
theorem actFirstAt_comp_forgetColours (e : Fin (n + 1) → Fin s) :
    actFirstAt.{w} n r e ≫ forgetColours _ s = ofPoints (keepFirst n r) id ≫ colourAction n e := by
  have h₁ : compAct (actFirstAt.{w} n r e) (forgetColours _ s) (1 : Fin 2) = none :=
    (compAct_of_index (actFirstAt n r e) (forgetColours _ s) (a := (1 : Fin 2))
      (b := (0 : Fin 1)) rfl).trans rfl
  refine hom_moduleObject_ext rfl (fun (a : Fin 2) => ?_) rfl
    fun (a : Fin 2) (a' : Fin 2) h h' => ?_
  · match a with
    | 0 =>
      exact (compAct_of_none (actFirstAt n r e) (forgetColours _ s) (a := (0 : Fin 2))
        rfl).trans (compAct_of_index (ofPoints (keepFirst n r) id) (colourAction n e)
          (a := (0 : Fin 2)) (b := (0 : Fin 1)) rfl).symm
    | 1 =>
      exact h₁.trans (compAct_of_none (ofPoints (keepFirst n r) id) (colourAction n e)
        (a := (1 : Fin 2)) rfl).symm
  · match a, a' with
    | 0, 0 => rfl
    | 1, _ => exact nomatch (congrArg Option.isSome h₁).symm.trans h
    | 0, 1 => exact nomatch (congrArg Option.isSome h₁).symm.trans h'

/-- **The convolution of two colours acts as they do in turn.** -/
theorem convolve_comp_colourAction (e : Fin (n + r + 1 + 1) → Fin s) :
    ofPoints (Hom.points (convolveMap.{w} n r)) id ≫ colourAction (n + r + 1) e =
      actFirstAt n r (e ∘ leftLabel n r) ≫ colourAction r (e ∘ rightLabel n r) := by
  have hL : ∀ x : Fin 2, IsActingHecke (compAct (ofPoints (Hom.points (convolveMap.{w} n r)) id)
      (colourAction (n + r + 1) e)) x := fun x =>
    ⟨(isSome_compAct _ _ _).2 (Or.inr ⟨(0 : Fin 1), rfl, rfl⟩), isHecke_pairObject n r x⟩
  have hR : ∀ x : Fin 2, IsActingHecke (compAct (actFirstAt.{w} n r (e ∘ leftLabel n r))
      (colourAction r (e ∘ rightLabel n r))) x := fun x => ⟨(isSome_compAct _ _ _).2
      (match x with
        | 0 => Or.inl rfl
        | 1 => Or.inr ⟨(0 : Fin 1), rfl, rfl⟩), isHecke_pairObject n r x⟩
  let F := ofPoints (Hom.points (convolveMap.{w} n r)) id ≫ colourAction (n + r + 1) e
  let G := actFirstAt.{w} n r (e ∘ leftLabel n r) ≫ colourAction r (e ∘ rightLabel n r)
  refine HeckeActionOperad.Hom.ext_of
    (FactorisationOperad.Hom.ext_of (funext fun (a : Fin 2) => match a with
      | 0 => rfl
      | 1 => rfl) (fun _ b => Fin.elim0 b) fun b => Fin.elim0 b)
    (funext fun i => Fin.elim0 i) (fun (a : Fin 2) => ?_) rfl fun (a : Fin 2) (a' : Fin 2) => ?_
  · refine (compAct_of_index (ofPoints (Hom.points (convolveMap n r)) id) (colourAction _ e)
      (a := a) (b := (0 : Fin 1)) rfl).trans ?_
    match a with
    | 0 =>
      exact (compAct_of_none (actFirstAt n r (e ∘ leftLabel n r))
        (colourAction r (e ∘ rightLabel n r)) (a := (0 : Fin 2)) rfl).symm
    | 1 =>
      exact (compAct_of_index (actFirstAt n r (e ∘ leftLabel n r))
        (colourAction r (e ∘ rightLabel n r)) (a := (1 : Fin 2)) (b := (0 : Fin 1)) rfl).symm
  · match a, a' with
    | 0, 0 =>
      exact iff_of_false (F.before_irrefl _) (G.before_irrefl _)
    | 1, 1 =>
      exact iff_of_false (F.before_irrefl _) (G.before_irrefl _)
    | 0, 1 =>
      exact iff_of_true
        ⟨hL 0, hL 1, Or.inr (Or.inr ⟨(0 : Fin 1), (0 : Fin 1), rfl, rfl,
          Or.inr ⟨rfl, (0 : Fin (n + r + 1 + 1)), ⟨(0 : Fin (n + 1)), trivial⟩,
            ⟨(0 : Fin (r + 1)), trivial⟩, Nat.zero_lt_one⟩⟩)⟩
        ⟨hR 0, hR 1, Or.inr (Or.inl ⟨rfl, fun h => nomatch h⟩)⟩
    | 1, 0 =>
      refine iff_of_false ?_ ?_
      · rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', -, -, h | ⟨-, j, -, -, h⟩⟩⟩
        · exact nomatch h
        · exact nomatch h
        · exact h.elim
        · exact absurd h (Nat.not_lt_zero _)
      · rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', -, h', -⟩⟩
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h'

variable {n r} {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {K : SSet.{u + 1}}

include hG hL hA in
/-- **On a module with labels a convolution acts as its two colours in turn.** -/
theorem IsAction.iterate_at {e : Fin (n + r + 1 + 1) → Fin s}
    {d : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (pairObject n r).points) :
      SSet)}
    {c : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) :
      SSet)}
    {c' : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject r).points) :
      SSet)}
    {c'' : K ⟶ (fibre (automorphicFamily.proj k H X)
      (nerveEquiv.symm (heckeObject (n + r + 1)).points) : SSet)}
    (hc : Carries (automorphicFamily.proj k H X) (keepFirst n r) d c)
    (hc' : Carries (automorphicFamily.proj k H X) (Hom.points (actFirstMap n r)) d c')
    (hc'' : Carries (automorphicFamily.proj k H X) (Hom.points (convolveMap n r)) d c'')
    {m a a' a'' : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject s)) : SSet)}
    (h : IsAction χ hχ (e ∘ leftLabel n r) c m a) (h' : IsAction χ hχ (e ∘ rightLabel n r) c' a a')
    (h'' : IsAction χ hχ e c'' m a'') : AreNaturallyEquivalent a'' a' := by
  have := hA.1
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have := hR.1
  have hm : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ id) m m := by
    rw [relabelModule_id]
    exact .id m
  obtain ⟨g, hg⟩ := exists_isColoured hG hL hA d m
  -- the convolution acts
  obtain ⟨g'', hg''⟩ := exists_isColoured hG hL hA c'' m
  have h₁ : Carries (globalAutomorphicFamily.proj χ hχ)
      (ofPoints (Hom.points (convolveMap n r)) id) g g'' := hg.carries hG hL hA hg'' hc'' hm
  have h₁' := h₁.comp (h''.carries hG hL hA hg'')
  rw [convolve_comp_colourAction] at h₁'
  -- the first colour acts
  obtain ⟨g', hg'⟩ := exists_isColoured hG hL hA c m
  have h₂ : Carries (globalAutomorphicFamily.proj χ hχ) (ofPoints (keepFirst n r) id) g g' :=
    hg.carries hG hL hA hg' hc hm
  obtain ⟨g₁, hg₁⟩ := exists_carries hA (actFirstAt n r (e ∘ leftLabel n r)) g
  have hp : IsColoured χ hχ c' a g₁ := hg₁.isPair hA hR (isCoCartesianEdge_keepColours hL hA) hc'
    hg.1 (by
      rw [actFirstAt_comp_forgetColours]
      exact h₂.comp (h.carries hG hL hA hg'))
  -- the second colour acts
  exact h₁'.unique hA (hg₁.comp (h'.carries hG hL hA hp))

end SatakeTheory.ModuleFibre
