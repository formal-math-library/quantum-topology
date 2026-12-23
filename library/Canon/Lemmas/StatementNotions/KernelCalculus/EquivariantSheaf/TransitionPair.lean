/-
The transition of a line bundle between two charts.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CompositePairing
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PushforwardTransition

/-!
# The transition of a line bundle between two charts

A subquotient on a product has the transition `l` on two charts over an open of the base if it is
trivialised on each, the first trivialisation restricts to one on both, and there the vector of the
second has the value `l`.  Transitions multiply, and those of the unit and of what comes from the
base are one.

## Main definitions and results

* `GradedRingDiagram.Subquotient.HasTransition`, `HasTransition.tensor`
* `GradedRingDiagram.Subquotient.HasTransition.surjective_pairDifference`,
  `HasTransition.injective_pairDifference`
-/

noncomputable section

open CategoryTheory Matrix

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram
  _root_.AlgebraicGeometry.GradedRingDiagram.Subquotient

open KernelCalculus

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}
  {f : Fin 2 → ι} {V : Q} {κ μ : Type} [Fintype κ] [Fintype μ]

variable (f V) in
/-- `S` is trivialised on the two charts and on both, the first trivialisation restricting, and
the vector of the second has the value `l` on both. -/
def HasTransition (S : (X.prod Y).Subquotient κ) (l : (X.prod Y).ring (twoOpen f V {0, 1})) :
    Prop :=
  ∃ (g₀ φ₀ : κ → (X.prod Y).ring (twoOpen f V {0})) (η₀ : ℤ)
    (g₁ φ₁ : κ → (X.prod Y).ring (twoOpen f V {1})) (η₁ : ℤ),
    S.IsTrivialisedBy (twoOpen f V {0}) g₀ φ₀ η₀ ∧ S.IsTrivialisedBy (twoOpen f V {1}) g₁ φ₁ η₁ ∧
      S.IsTrivialisedBy (twoOpen f V {0, 1}) ((X.prod Y).res (le_twoOpen_left f V) ∘ g₀)
        ((X.prod Y).res (le_twoOpen_left f V) ∘ φ₀) η₀ ∧
      ((X.prod Y).res (le_twoOpen_left f V) ∘ φ₀) ⬝ᵥ
        ((X.prod Y).res (le_twoOpen_right f V) ∘ g₁) = l

/-- **Transitions multiply.** -/
theorem HasTransition.tensor {S : (X.prod Y).Subquotient κ} {T : (X.prod Y).Subquotient μ}
    {l m : (X.prod Y).ring (twoOpen f V {0, 1})} (hS : S.HasTransition f V l)
    (hT : T.HasTransition f V m) : (S.tensorSpan T).HasTransition f V (l * m) := by
  obtain ⟨g₀, φ₀, η₀, g₁, φ₁, η₁, h₀, h₁, h, rfl⟩ := hS
  obtain ⟨g₀', φ₀', η₀', g₁', φ₁', η₁', h₀', h₁', h', rfl⟩ := hT
  let r := (X.prod Y).res (le_twoOpen_left f V)
  let r' := (X.prod Y).res (le_twoOpen_right f V)
  have e (a : κ → (X.prod Y).ring (twoOpen f V {0})) (b : μ → (X.prod Y).ring (twoOpen f V {0})) :
      (r ∘ fun p : κ × μ => a p.1 * b p.2) = fun p => (r ∘ a) p.1 * (r ∘ b) p.2 :=
    funext fun _ => map_mul r _ _
  refine ⟨_, _, _, _, _, _, h₀.tensor h₀', h₁.tensor h₁', ?_, ?_⟩
  · rw [e, e]
    exact h.tensor h'
  · rw [e, show (r' ∘ fun p : κ × μ => g₁ p.1 * g₁' p.2) =
        fun p => (r' ∘ g₁) p.1 * (r' ∘ g₁') p.2 from funext fun _ => map_mul r' _ _]
    have key {R : Type} [CommRing R] (a a₁ : κ → R) (b b₁ : μ → R) :
        (fun p : κ × μ => a p.1 * b p.2) ⬝ᵥ (fun p => a₁ p.1 * b₁ p.2) =
          (a ⬝ᵥ a₁) * (b ⬝ᵥ b₁) := by
      simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, mul_mul_mul_comm]
    exact key _ _ _ _

/-- **A bundle of the base has the transition one.** -/
theorem hasTransition_pullback_snd {T : Y.Subquotient κ} {g φ : κ → Y.ring V} {η : ℤ}
    (h : T.IsTrivialisedBy V g φ η) : (T.pullbackSpan (Map.snd X Y)).HasTransition f V 1 := by
  have hres {U U' : {s : Finset ι // s.Nonempty}} (hU : ((U, V) : _ × Q) ≤ (U', V))
      (a : κ → Y.ring V) : (X.prod Y).res hU ∘ ((Map.snd X Y).app (U, V) ∘ a) =
        (Map.snd X Y).app (U', V) ∘ a :=
    funext fun p => ((Map.snd X Y).natural hU (a p)).trans
      (congrArg ((Map.snd X Y).app (U', V)) (Y.res_self V (a p)))
  refine ⟨_, _, _, _, _, _, h.pullback (Map.snd X Y) (V := twoOpen f V {0}),
    h.pullback (Map.snd X Y) (V := twoOpen f V {1}), ?_, ?_⟩
  · erw [hres, hres]
    exact h.pullback (Map.snd X Y) (V := twoOpen f V {0, 1})
  · erw [hres, hres]
    let θ := (Map.snd X Y).app (twoOpen f V {0, 1})
    exact (θ.toRingHom.map_dotProduct φ g).symm.trans
      ((congrArg θ h.dot_eq_one).trans (map_one θ))

/-- The unit pulled back has the transition one. -/
theorem hasTransition_pullback_unit {R : Type} [Preorder R] {W : GradedRingDiagram R}
    (θ : Map (X.prod Y) W) : ((Subquotient.unit W).pullbackSpan θ).HasTransition f V 1 := by
  refine ⟨_, _, _, _, _, _, (isTrivialisedBy_unit _).pullback θ (V := twoOpen f V {0}),
    (isTrivialisedBy_unit _).pullback θ (V := twoOpen f V {1}), ?_, ?_⟩
  · convert (isTrivialisedBy_unit (X := W) _).pullback θ (V := twoOpen f V {0, 1}) using 1 <;>
      exact funext fun _ => by simp
  · simp [dotProduct]

/-- **The transition of a bundle of the fibres** is its transition there. -/
theorem hasTransition_pullback_fst {T : X.Subquotient κ}
    {g₀ φ₀ : κ → X.ring (twoOpen f V {0}).1} {η₀ : ℤ}
    {g₁ φ₁ : κ → X.ring (twoOpen f V {1}).1} {η₁ : ℤ}
    (h₀ : T.IsTrivialisedBy (twoOpen f V {0}).1 g₀ φ₀ η₀)
    (h₁ : T.IsTrivialisedBy (twoOpen f V {1}).1 g₁ φ₁ η₁)
    (h : T.IsTrivialisedBy (twoOpen f V {0, 1}).1 (X.res (le_twoOpen_left f V).1 ∘ g₀)
      (X.res (le_twoOpen_left f V).1 ∘ φ₀) η₀) :
    (T.pullbackSpan (Map.fst X Y)).HasTransition f V ((Map.fst X Y).app (twoOpen f V {0, 1})
      ((X.res (le_twoOpen_left f V).1 ∘ φ₀) ⬝ᵥ (X.res (le_twoOpen_right f V).1 ∘ g₁))) := by
  let F := Map.fst X Y
  have hres {U U' : {s : Finset ι // s.Nonempty}} (hU : ((U, V) : _ × Q) ≤ (U', V))
      (a : κ → X.ring U) : (X.prod Y).res hU ∘ (F.app (U, V) ∘ a) =
        F.app (U', V) ∘ (X.res hU.1 ∘ a) :=
    funext fun p => F.natural hU (a p)
  refine ⟨_, _, _, _, _, _, h₀.pullback F (V := twoOpen f V {0}),
    h₁.pullback F (V := twoOpen f V {1}), ?_, ?_⟩
  · erw [hres, hres]
    exact h.pullback F (V := twoOpen f V {0, 1})
  · erw [hres, hres]
    exact ((F.app (twoOpen f V {0, 1})).toRingHom.map_dotProduct _ _).symm

variable {J : ∀ U, Ideal ((X.prod Y).ring U)}
  {hJ : ∀ {U U' : {s : Finset ι // s.Nonempty} × Q} (h : U ≤ U'), ∀ x ∈ J U,
    (X.prod Y).res h x ∈ J U'}
  {S : (X.prod Y).Subquotient κ} {l : (X.prod Y).ring (twoOpen f V {0, 1})}

/-- The difference of sections is onto if every function is some `q l - p`. -/
theorem HasTransition.surjective_pairDifference (hS : S.HasTransition f V l)
    (hc : ∀ U, HasComponents (J U))
    (hsurj : ∀ y, ∃ p q, y - ((X.prod Y).res (le_twoOpen_right f V) q * l -
      (X.prod Y).res (le_twoOpen_left f V) p) ∈ J (twoOpen f V {0, 1})) :
    Function.Surjective (FinsetComplex.pairDifference
      ((twoSystem (X := X) (Y := Y) f V).obj (S.restrictTo J hJ).toModule) 0 1) := by
  obtain ⟨g₀, φ₀, η₀, g₁, φ₁, η₁, h₀, h₁, h, hl⟩ := hS
  exact h₀.surjective_pairDifference_restrictTo h₁ h hc h.dot_eq_one hl hsurj

/-- The difference of sections is injective if `q l - p` lies in the ideal only with `p` and `q`. -/
theorem HasTransition.injective_pairDifference (hS : S.HasTransition f V l)
    (hc : ∀ U, HasComponents (J U))
    (hinj : ∀ p q, (X.prod Y).res (le_twoOpen_right f V) q * l -
        (X.prod Y).res (le_twoOpen_left f V) p ∈ J (twoOpen f V {0, 1}) →
      p ∈ J (twoOpen f V {0}) ∧ q ∈ J (twoOpen f V {1})) :
    Function.Injective (FinsetComplex.pairDifference
      ((twoSystem (X := X) (Y := Y) f V).obj (S.restrictTo J hJ).toModule) 0 1) := by
  obtain ⟨g₀, φ₀, η₀, g₁, φ₁, η₁, h₀, h₁, h, hl⟩ := hS
  exact h₀.injective_pairDifference_restrictTo h₁ h hc h.dot_eq_one hl hinj

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

end
