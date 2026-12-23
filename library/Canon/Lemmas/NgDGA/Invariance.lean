import Canon.Lemmas.Braid.GammaGroup.CycleBraid
import Canon.Lemmas.NgDGA.KnotDifferential
import Canon.Lemmas.NgDGA.StableTame
import Canon.Lemmas.PLMarkov.Assembly

/-!
# Invariance of the knot differential algebra

Braid words whose closures are equivalent oriented knots have stably equivalent knot differential
algebras: by Markov's theorem their braids are Markov equivalent, and each move changes the
algebra by a tame isomorphism or a stabilisation. So their homology algebras are isomorphic.
-/

open scoped Manifold

namespace KnotContact

variable {R : Type*} [CommRing R]

/-- A braid with a knot as a closure has at least one strand. -/
theorem one_le_of_isClosure {n : ℕ} {β : Braid.BraidGroup n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (h : Braid.IsClosure β K) : 1 ≤ n := by
  obtain ⟨-, -, -, ⟨f, -⟩, -⟩ := h
  exact (f 0).pos

/-- Braids with equivalent knots as closures have stably equivalent algebras. -/
theorem stableEquiv_knotGen (lam μ U V : Rˣ) {n n' : ℕ} {β : Braid.BraidGroup n}
    {β' : Braid.BraidGroup n'}
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosure β K) (hK' : Braid.IsClosure β' K') (h : K.Equivalent K') :
    NgDGA.StableEquiv NgDGA.Gen.deg
      (NgDGA.knotGen 1 (-(V * μ)) U (-μ) (longitudeUnit lam μ U V) β)
      NgDGA.Gen.deg (NgDGA.knotGen 1 (-(V * μ)) U (-μ) (longitudeUnit lam μ U V) β') := by
  have hM := Braid.markovEquiv_of_equivalent_closures (one_le_of_isClosure hK)
    (one_le_of_isClosure hK') hK hK' h
  exact (NgDGA.stableEquiv_knotGen_of_markovEquiv (x := (1 : Rˣ)) (y := -(V * μ)) (x' := U)
    (y' := -μ) (C := longitudeUnit lam μ U V) (longitudeUnit_pos lam μ U V)
    (longitudeUnit_neg lam μ U V) hM).2 (Braid.IsClosure.sameCycle_toPerm hK)

/-- Braid words with equivalent knots as closures have differential algebras with isomorphic
homology. -/
theorem homologyEquiv_differentialGen (lam μ U V : Rˣ) {n n' : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hK' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K')
    (h : K.Equivalent K') :
    NgDGA.HomologyEquiv Generator.degree (differentialGen n lam μ U V w)
      Generator.degree (differentialGen n' lam μ U V w') := by
  have h0 : ∀ {m : ℕ} (β : Braid.BraidGroup m) (g : NgDGA.Gen (Fin m)), g.deg = 0 →
      NgDGA.knotGen 1 (-(V * μ)) U (-μ) (longitudeUnit lam μ U V) β g = 0 := fun β g hg => by
    cases g <;> simp_all [NgDGA.Gen.deg, NgDGA.knotGen, NgDGA.braidGen, NgDGA.Twist.dGen]
  exact ((chainEquiv_differentialGen n lam μ U V w).homologyEquiv.symm.trans
    ((stableEquiv_knotGen lam μ U V hK hK' h).homologyEquiv
      (fun g => NgDGA.Twist.dGen_mem_homog g) (h0 _) (fun g => NgDGA.Twist.dGen_mem_homog g)
      (h0 _))).trans (chainEquiv_differentialGen n' lam μ U V w').homologyEquiv

/-- Braid words with equivalent knots as closures have stably equivalent differential algebras. -/
theorem stableEquiv_differentialGen (lam μ U V : Rˣ) {n n' : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hK' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K')
    (h : K.Equivalent K') :
    NgDGA.StableEquiv Generator.degree (differentialGen n lam μ U V w)
      Generator.degree (differentialGen n' lam μ U V w') := by
  exact ((chainEquiv_differentialGen n lam μ U V w).symm.stableEquiv.trans
    (stableEquiv_knotGen lam μ U V hK hK' h)).trans
    (chainEquiv_differentialGen n' lam μ U V w').stableEquiv

end KnotContact
