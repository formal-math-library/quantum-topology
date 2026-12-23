import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.UnitColour

/-!
# Actions of Hecke colours on families over the module

Hecke colours act on objects over the module with some labels at chosen labels: the pair of both is
carried along the action of one colour.  The action of a trivial colour does nothing, actions
commute with changes of labels and diagonals, and a convolution acts as its two colours in turn.

## Main definitions and results

* `SatakeTheory.ModuleFibre.IsAction`: the values of an action.
* `SatakeTheory.ModuleFibre.IsAction.relabel`: actions commute with changes of labels.
* `SatakeTheory.ModuleFibre.IsAction.unit`, `SatakeTheory.ModuleFibre.IsAction.diagonal`,
  `SatakeTheory.ModuleFibre.IsAction.iterate`: the three laws.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat Limits
  AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsTheory LanglandsSpectral

namespace SatakeTheory.ModuleFibre

/-- A change of labels that is the identity is the identity. -/
theorem relabelModule_id (P : FactorisationOperad.{w}) (s : ℕ) :
    relabelModule P (id : Fin s → Fin s) = 𝟙 _ :=
  Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl fun _ _ => Iff.rfl

/-- Changes of labels of the module compose. -/
theorem relabelModule_comp {r s t : ℕ} (l : Fin r → Fin s) (l' : Fin s → Fin t) :
    relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{w}) l ≫ relabelModule _ l' =
      relabelModule _ (l' ∘ l) :=
  hom_moduleObject_ext rfl (fun a => Fin.elim0 a) rfl fun a => Fin.elim0 a

/-- The first colour acts and the second is forgotten. -/
theorem actFirstMap_comp_forgetColours (n m : ℕ) :
    actFirstMap.{w} n m ≫ forgetColours _ (n + 1) =
      ofPoints (keepFirst n m) (id : Fin 0 → Fin 0) ≫ heckeMap n := by
  have h₁ : compAct (actFirstMap.{w} n m) (forgetColours _ (n + 1)) (1 : Fin 2) = none :=
    (compAct_of_index (actFirstMap n m) (forgetColours _ (n + 1)) (a := (1 : Fin 2))
      (b := (0 : Fin 1)) rfl).trans rfl
  refine hom_moduleObject_ext rfl (fun (a : Fin 2) => ?_) (funext fun i => Fin.elim0 i)
    fun (a : Fin 2) (a' : Fin 2) h h' => ?_
  · match a with
    | 0 =>
      exact (compAct_of_none (actFirstMap n m) (forgetColours _ (n + 1)) (a := (0 : Fin 2))
        rfl).trans (compAct_of_index (ofPoints (keepFirst n m) id) (heckeMap n) (a := (0 : Fin 2))
          (b := (0 : Fin 1)) rfl).symm
    | 1 =>
      exact h₁.trans (compAct_of_none (ofPoints (keepFirst n m) id) (heckeMap n)
        (a := (1 : Fin 2)) rfl).symm
  · match a, a' with
    | 0, 0 => rfl
    | 1, _ => exact nomatch (congrArg Option.isSome h₁).symm.trans h
    | 0, 1 => exact nomatch (congrArg Option.isSome h₁).symm.trans h'

/-- The projection forgets the colour and adds its labels. -/
theorem forgetColours_comp_relabelModule (n : ℕ) :
    forgetColours.{w} (heckeObject n).points 0 ≫ relabelModule _ Fin.elim0 = projectionMap n :=
  hom_moduleObject_ext rfl (fun (a : Fin 1) =>
    compAct_of_none (forgetColours (heckeObject n).points 0) (relabelModule _ Fin.elim0) (a := a)
      rfl)
    (funext fun i => Fin.elim0 i) fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  {K : SSet.{u + 1}} {n s t : ℕ}

/-- The values `a` of the actions of the Hecke colours `c` on the families `m` at the labels
`e`. -/
def IsAction (e : Fin (n + 1) → Fin s)
    (c : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) : SSet))
    (m a : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject s)) :
      SSet)) : Prop :=
  ∃ g, IsColoured χ hχ c m g ∧ Carries (globalAutomorphicFamily.proj χ hχ) (colourAction n e) g a

variable {χ hχ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {e : Fin (n + 1) → Fin s}
  {c c' : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) :
    SSet)}
  {m m' a a' : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject s)) :
    SSet)}

/-- The values of an action on a family restrict to subfamilies of parameters. -/
theorem IsAction.precomp {J : SSet.{u + 1}} (h : IsAction χ hχ e c m a) (i : J ⟶ K) :
    IsAction χ hχ e (i ≫ c) (i ≫ m) (i ≫ a) := by
  obtain ⟨g, ⟨h₁, h₂⟩, h⟩ := h
  exact ⟨i ≫ g, ⟨(congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mpr
    (h₁.comp_left i), h₂.precomp i⟩, h.precomp i⟩

include hG hL hA

/-- **Actions have values.** -/
theorem exists_isAction (e : Fin (n + 1) → Fin s)
    (c : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) : SSet))
    (m : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject s)) :
      SSet)) : ∃ a, IsAction χ hχ e c m a := by
  obtain ⟨g, hg⟩ := exists_isColoured hG hL hA c m
  obtain ⟨a, ha⟩ := exists_carries hA (colourAction n e) g
  exact ⟨a, g, hg, ha⟩

/-- The value of an action is that of every pair. -/
theorem IsAction.carries (h : IsAction χ hχ e c m a) {g} (hg : IsColoured χ hχ c m g) :
    Carries (globalAutomorphicFamily.proj χ hχ) (colourAction n e) g a := by
  have := hA.1
  obtain ⟨g', hg', h⟩ := h
  exact h.of_source (hg.unique hG hL hA hg')

/-- **The value of an action is unique.** -/
theorem IsAction.unique (h : IsAction χ hχ e c m a) (h' : IsAction χ hχ e c m a') :
    AreNaturallyEquivalent a a' :=
  have ⟨_, hg, hc⟩ := h
  hc.unique hA (h'.carries hG hL hA hg)

omit hG hL in
/-- The families of an action may be changed by natural equivalences. -/
theorem IsAction.of_areNaturallyEquivalent (hR : InnerFibration (automorphicFamily.proj k H X))
    (h : IsAction χ hχ e c m a) (hc : AreNaturallyEquivalent c c')
    (hm : AreNaturallyEquivalent m m') (ha : AreNaturallyEquivalent a a') :
    IsAction χ hχ e c' m' a' := by
  have := hA.1
  have : Quasicategory (fibre (automorphicFamily.proj k H X)
      (nerveEquiv.symm (heckeObject.{u + 1} n).points) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre _ _
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, ⟨hg.1.trans hc, hg.2.of_target hm⟩, h.of_target ha⟩

/-- **Actions commute with changes of labels.** -/
theorem IsAction.relabel {l : Fin s → Fin t}
    {m' a' : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject t)) :
      SSet)} (h : IsAction χ hχ e c m a)
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ l) m m')
    (ha : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ l) a a') :
    IsAction χ hχ (l ∘ e) c m' a' := by
  have := hA.1
  have := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨g', hg'⟩ := exists_isColoured hG hL hA c m'
  refine ⟨g', hg', ?_⟩
  have hgg : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ l) g g' :=
    hg.carries hG hL hA hg' (.id c) hm
  refine hgg.right_of_comp hA ?_
  rw [← colourAction_comp_relabelModule]
  exact h.comp ha

section Laws

variable {m₀ : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject 0)) :
    SSet)}
  {g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (heckeObject n)) : SSet)}

/-- The Hecke functor is an action after adding the labels of the colour. -/
theorem IsAction.carries_heckeMap
    {m a : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject (n + 1))) : SSet)} (h : IsAction χ hχ id c m a)
    (hg : IsColoured χ hχ c m₀ g)
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0) m₀ m) :
    Carries (globalAutomorphicFamily.proj χ hχ) (heckeMap n) g a := by
  have := hA.1
  have := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  obtain ⟨g', hg', h⟩ := h
  rw [← relabelModule_comp_colourAction]
  exact (hg.carries hG hL hA (l := Fin.elim0) hg' (.id c) hm).comp h

/-- **The action of a trivial colour does nothing.** -/
theorem IsAction.unit {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) {U : ℕ → (representationFamily X BG) _⦋0⦌ → Prop}
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) U)
    {v : (representationFamily X BG) _⦋0⦌} (hv : U n v)
    {c : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) :
      SSet.{u + 1}) _⦋0⦌} (hc : c.1 = S.app _ v)
    {m a : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject (n + 1))) : SSet)}
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0) m₀ m)
    (h : IsAction χ hχ id (SSet.const c) m a) : AreNaturallyEquivalent a m := by
  have := hA.1
  obtain ⟨g, hg⟩ := exists_isColoured hG hL hA (SSet.const c) m₀
  refine (carries_projectionMap_of_isUnitalAt hS hG hL hA hU hv hc hg.1
    (h.carries_heckeMap hG hL hA hg hm)).unique hA ?_
  rw [← forgetColours_comp_relabelModule]
  exact hg.2.comp hm

/-- **A colour restricted to a diagonal acts as the restriction of the action.** -/
theorem IsAction.diagonal {r : ℕ} {q : Fin (n + 1) → Fin (r + 1)} (hq : Function.Surjective q)
    {c' : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject r).points) :
      SSet)} (hc : Carries (automorphicFamily.proj k H X) (Hom.points (colourDiagonal q hq)) c c')
    {m a : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject (n + 1))) : SSet)}
    {m' a' : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject (r + 1))) : SSet)}
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0) m₀ m)
    (hm' : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0) m₀ m')
    (h : IsAction χ hχ id c m a) (h' : IsAction χ hχ id c' m' a') :
    Carries (globalAutomorphicFamily.proj χ hχ) (moduleDiagonal q) a a' := by
  have := hA.1
  obtain ⟨g, hg⟩ := exists_isColoured hG hL hA c m₀
  obtain ⟨g', hg'⟩ := exists_isColoured hG hL hA c' m₀
  have hgg : Carries (globalAutomorphicFamily.proj χ hχ) (colourDiagonal q hq) g g' :=
    hg.carries hG hL hA (f := Hom.points (colourDiagonal q hq)) (l := id) hg' hc
      (by rw [relabelModule_id]; exact .id m₀)
  refine (h.carries_heckeMap hG hL hA hg hm).right_of_comp hA ?_
  rw [heckeMap_comp_moduleDiagonal q hq]
  exact hgg.comp (h'.carries_heckeMap hG hL hA hg' hm')

/-- **A convolution acts as its two colours in turn.** -/
theorem IsAction.iterate {r : ℕ}
    {d : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (pairObject n r).points) :
      SSet)}
    {c' : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject r).points) :
      SSet)}
    {c'' : K ⟶ (fibre (automorphicFamily.proj k H X)
      (nerveEquiv.symm (heckeObject (n + r + 1)).points) : SSet)}
    (hc : Carries (automorphicFamily.proj k H X) (keepFirst n r) d c)
    (hc' : Carries (automorphicFamily.proj k H X) (Hom.points (actFirstMap n r)) d c')
    (hc'' : Carries (automorphicFamily.proj k H X) (Hom.points (convolveMap n r)) d c'')
    {m a a' a'' : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject (n + r + 1 + 1))) : SSet)}
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0) m₀ m)
    (h : IsAction χ hχ (leftLabel n r) c m a) (h' : IsAction χ hχ (rightLabel n r) c' a a')
    (h'' : IsAction χ hχ id c'' m a'') : AreNaturallyEquivalent a'' a' := by
  have := hA.1
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have := hR.1
  have h₀ : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ id) m₀ m₀ := by
    rw [relabelModule_id]
    exact .id m₀
  obtain ⟨g, hg⟩ := exists_isColoured hG hL hA d m₀
  -- the convolution acts
  obtain ⟨g'', hg''⟩ := exists_isColoured hG hL hA c'' m₀
  have h₁ : Carries (globalAutomorphicFamily.proj χ hχ) (convolveMap n r) g g'' :=
    hg.carries hG hL hA (f := Hom.points (convolveMap n r)) (l := id) hg'' hc'' h₀
  have h₁' := h₁.comp (h''.carries_heckeMap hG hL hA hg'' hm)
  rw [convolveMap_comp_heckeMap] at h₁'
  -- the first colour acts, on the module with its labels
  obtain ⟨g', hg'⟩ := exists_isColoured hG hL hA c m₀
  have h₂ : Carries (globalAutomorphicFamily.proj χ hχ) (ofPoints (keepFirst n r) id) g g' :=
    hg.carries hG hL hA (l := id) hg' hc h₀
  obtain ⟨m₁, hm₁⟩ := exists_carries hA (relabelModule _ (Fin.elim0 : Fin 0 → Fin (n + 1))) m₀
  obtain ⟨b, hb⟩ := exists_isAction hG hL hA id c m₁
  obtain ⟨g₁, hg₁⟩ := exists_carries hA (actFirstMap n r) g
  have hp : IsColoured χ hχ c' b g₁ := hg₁.isPair hA hR (isCoCartesianEdge_keepColours hL hA) hc'
    hg.1 (by
      rw [actFirstMap_comp_forgetColours]
      exact h₂.comp (hb.carries_heckeMap hG hL hA hg' hm₁))
  -- with the labels of both colours
  have hl : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ (leftLabel n r)) m₁ m := by
    refine hm₁.right_of_comp hA ?_
    rw [relabelModule_comp, show leftLabel n r ∘ Fin.elim0 = Fin.elim0 from
      funext fun i => Fin.elim0 i]
    exact hm
  obtain ⟨b', hb'⟩ := exists_carries hA (relabelModule _ (leftLabel n r)) b
  have hba := hb'.of_target ((hb.relabel hG hL hA hl hb').unique hG hL hA h)
  -- the second colour acts
  obtain ⟨g₂, hg₂⟩ := exists_isColoured hG hL hA c' a
  have h₃ : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ (leftLabel n r)) g₁ g₂ :=
    hp.carries hG hL hA hg₂ (.id c') hba
  have h₃' := h₃.comp (h'.carries hG hL hA hg₂)
  rw [relabelModule_comp_colourAction_rightLabel] at h₃'
  exact h₁'.unique hA (hg₁.comp h₃')

end Laws

end SatakeTheory.ModuleFibre
