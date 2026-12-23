import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions

/-!
# Exterior products of colours with one label

Hecke colours with several labels that are exterior products of colours with one label act as these
do, one after the other at the labels of the module.

## Main results

* `SatakeTheory.ModuleFibre.IsAction.of_exterior`: the value of an exterior product.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat Limits
  AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsTheory LanglandsSpectral

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {K : SSet.{u + 1}}

include hG hL hA in
/-- **Exterior products of colours act one after the other**: `c n l` is the exterior product of
colours with one label given by the `l j`, and `D s q` are the modules with `s` labels of class
`q`.  If the colour of `m` at the label `j` multiplies the class by `ν s j m`, the colour `c n l`
multiplies it by the product of the `ν (n + 1) j (l j)`. -/
theorem IsAction.of_exterior {Λ : Type*}
    {c : ∀ n, (Fin (n + 1) → Λ) → (K ⟶
      (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) : SSet))}
    (hc : ∀ n (l : Fin (n + 0 + 1 + 1) → Λ), ∃ d,
      Carries (automorphicFamily.proj k H X) (keepFirst n 0) d (c n (l ∘ leftLabel n 0)) ∧
      Carries (automorphicFamily.proj k H X) (Hom.points (actFirstMap n 0)) d
        (c 0 (l ∘ rightLabel n 0)) ∧
      Carries (automorphicFamily.proj k H X) (Hom.points (convolveMap n 0)) d (c (n + 0 + 1) l))
    {Q : ℕ → Type*} [∀ s, CommMonoid (Q s)] (ν : ∀ s, Fin s → Λ → Q s)
    (pull : ∀ {s t}, (Fin s → Fin t) → Q s →* Q t)
    (hν : ∀ {s t} (f : Fin s → Fin t) j m, pull f (ν s j m) = ν t (f j) m)
    (hpull : ∀ {s} (f : Fin (s + 1) → Fin (s + 2)) (q : Q 0),
      pull f (pull Fin.elim0 q) = pull Fin.elim0 q)
    (D : ∀ s, Q s → (K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject s)) : SSet)) → Prop)
    (hD : ∀ {s q a b}, D s q a → AreNaturallyEquivalent a b → D s q b)
    (hDp : ∀ {s t} (f : Fin s → Fin t) {q a b}, D s q a →
      Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ f) a b → D t (pull f q) b)
    (hact : ∀ {s} (j : Fin s) (m : Λ) {q a b}, D s q a →
      IsAction χ hχ (fun _ => j) (c 0 fun _ => m) a b → D s (q * ν s j m) b) {q : Q 0}
    {m₀ : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject 0)) :
      SSet)} (h₀ : D 0 q m₀) (n : ℕ) (l : Fin (n + 1) → Λ)
    {m a : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject (n + 1))) : SSet)}
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0) m₀ m)
    (h : IsAction χ hχ id (c n l) m a) :
    D (n + 1) (pull Fin.elim0 q * ∏ j, ν (n + 1) j (l j)) a := by
  have := hA.1
  induction n with
  | zero =>
    rw [Fin.prod_univ_one]
    refine hact 0 (l 0) (hDp _ h₀ hm) ?_
    have e : (fun _ => (0 : Fin 1)) = (id : Fin 1 → Fin 1) :=
      funext fun _ => Subsingleton.elim _ _
    have e' : (fun _ => l 0) = l := funext fun j => congrArg l (Subsingleton.elim (α := Fin 1) _ _)
    exact (congrArg₂ (fun i c' => IsAction χ hχ i (c 0 c') m a) e e').mpr h
  | succ n ih =>
    obtain ⟨d, hd₁, hd₂, hd₃⟩ := hc n l
    obtain ⟨m₁, hm₁⟩ := exists_carries hA (relabelModule _ (Fin.elim0 : Fin 0 → Fin (n + 1))) m₀
    obtain ⟨b, hb⟩ := exists_isAction hG hL hA id (c n (l ∘ leftLabel n 0)) m₁
    have hl : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ (leftLabel n 0))
        m₁ m := by
      refine hm₁.right_of_comp hA ?_
      rw [relabelModule_comp, show leftLabel n 0 ∘ Fin.elim0 = Fin.elim0 from
        funext fun i => Fin.elim0 i]
      exact hm
    obtain ⟨b', hb'⟩ := exists_carries hA (relabelModule _ (leftLabel n 0)) b
    obtain ⟨a', ha'⟩ := exists_isAction hG hL hA (rightLabel n 0) (c 0 (l ∘ rightLabel n 0)) b'
    have := InfinityCat.quasicategory_fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject.{u + 1} (n + 0 + 1 + 1)))
    refine hD ?_ (IsAction.iterate hG hL hA hd₁ hd₂ hd₃ hm (hb.relabel hG hL hA hl hb') ha'
      h).symm
    have h₁ := hDp (leftLabel n 0) (ih _ hm₁ hb) hb'
    rw [map_mul, map_prod, hpull] at h₁
    simp only [hν] at h₁
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    have e : (fun _ => Fin.last (n + 1)) = rightLabel n 0 := funext fun i => by
      match i with
      | 0 => rfl
    exact hact (Fin.last (n + 1)) (l (Fin.last (n + 1))) h₁ ((congrArg₂ (fun i c' =>
      IsAction χ hχ i (c 0 c') b' a') e (funext fun i => congrArg l (congrFun e i))).mpr ha')

end SatakeTheory.ModuleFibre
