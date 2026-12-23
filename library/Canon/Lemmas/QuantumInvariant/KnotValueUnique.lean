/-
The quantum invariant of a knot is a function of the knot.
-/
import Canon.QuantumInvariant.Knot
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.QuantumInvariant.BraidingUnit
import Canon.Lemmas.QuantumInvariant.BraidingHighestWeight
import Canon.Lemmas.QuantumInvariant.BraidingYangBaxter
import Canon.Lemmas.QuantumInvariant.BraidingPartialTrace
import Canon.Lemmas.QuantumInvariant.MarkovTrace
import Canon.Lemmas.QuantumInvariant.HighestWeightUnique
import Canon.Lemmas.QuantumInvariant.BlockRep
import Canon.Lemmas.ReshetikhinTuraev.KnotFraming
import Canon.Lemmas.PLMarkov.Assembly
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The values of the quantum invariant of a knot

Every value of the quantum invariant `QuantumInvariant.IsKnotValue` of a knot in `ℝ³` is the
deframed state sum of any irreducible module of the highest weight on any braid word whose
closure is the knot: the value is computed on some closed braid, whose braid is Markov equivalent
to the given one by Markov's theorem, and the deframed state sum is a Markov function that does
not depend on the module.  So a knot has at most one value; and if some knot has a value, every
knot has one, by Alexander's theorem.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)

/-- **The value of a knot on a closed braid.** Every value of the quantum invariant of a
knot is the deframed state sum of any irreducible module of the highest weight on any braid word
whose closure is the knot. -/
theorem IsKnotValue.eq_deframe_wordTrace (wt : I → ℤ)
    {κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {x : K} (hx : IsKnotValue C s wt κ x)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt) (w₀ : List I)
    (hw₀ : C.IsLongestWord w₀) {n : ℕ} (u : List (Fin (n - 1) × Bool))
    (hu : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk u)) κ) :
    x = IsKnotValue.deframe C s wt (wordWrithe u) (wordTrace C s ρ w₀ u) := by
  classical
  obtain ⟨L, y, hL, ⟨hs, n₁, w, e, ⟨f, L₀, hcb, hL₀, he, hfr⟩, N, ρ₁, col, hρ₁, hcol, w₁, hw₁,
    rfl⟩, rfl⟩ := hx
  have hq := pow_index_pow_ne_one C s hw₀.isFiniteType hs
  -- the closed braid of `w` is the knot
  have hiso : L₀.IsotopicB κ := Knot.Link.isotopic_of_isotopic_toSphere_both hL₀ hL
  have hcyc : ∀ j k : Fin n₁, (Braid.strandPerm w).SameCycle j k := by
    intro j k
    obtain ⟨c, hc, -⟩ := hcb.1 j
    obtain ⟨c', hc', -⟩ := hcb.1 k
    rw [Subsingleton.elim c 0] at hc
    rw [Subsingleton.elim c' 0] at hc'
    exact hc.symm.trans hc'
  have hn₁ : 1 ≤ n₁ := (f 0).pos
  have hn : 1 ≤ n := by
    obtain ⟨w', L', -, ⟨f', -⟩, -⟩ := hu
    exact (f' 0).pos
  -- the block of the colour `wt`
  obtain ⟨ρ', -, hρ', hval⟩ := exists_blockRep C s ρ₁ hq col hρ₁ wt
  have : Nonempty {a : Fin N // col a = wt} := by
    obtain ⟨a, ha⟩ := hcol 0
    exact ⟨⟨a, ha⟩⟩
  rw [hfr 0, ReshetikhinTuraev.linkingMatrix_self_eq_wordWrithe w hcyc,
    hval w₁ hw₁ n₁ w _ (fun k μ => by
      have hk : e 0 = k := by
        induction k using Quotient.inductionOn with
        | _ a => rw [he 0]; exact Quotient.sound (hcyc (f 0) a)
      by_cases hμ : μ = wt
      · rw [if_pos hμ, if_pos ⟨0, hk, hμ.symm⟩]
      · rw [if_neg hμ, if_neg]
        rintro ⟨c, -, h⟩
        exact hμ h.symm)]
  -- Markov's theorem
  have hM : Braid.MarkovEquiv ⟨n₁, Braid.BraidGroup.mk n₁ (FreeGroup.mk w)⟩
      ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk u)⟩ :=
    Braid.markovEquiv_of_equivalent_closures hn₁ hn
      (⟨w, L₀, rfl, ⟨f, hcb⟩, hiso⟩ : Braid.IsClosure _ κ) hu (Knot.Link.Equivalent.refl κ)
  -- the Markov function of the block
  have hbr := isBraiding_braiding C s hq ρ' _ hρ' w₁ hw₁
  have hdet := isUnit_det_braiding C s ρ' hq _ hρ' w₁ hw₁
  have h6 := trace_wordOp_eq_of_markovEquiv (braiding C s ρ' ρ' w₁)
    (ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)))
    (s ^ IsKnotValue.scaledCasimir C wt) hdet (hbr.yangBaxter C s ρ' hq _ hρ')
    (hbr.2.2.1 (-C.twoRho)) (partialTrace_braiding C s ρ' hq wt hρ' w₁ hw₁)
    (fun a b => by
      rw [hbr.partialTrace_inv C s ρ' hq hw₁.isFiniteType wt hρ' hdet a b, zpow_neg])
    w u hM
  have h7 := wordTrace_eq_of_isHighestWeightSum C s ρ' hq wt ρ hρ' hρ w₁ w₀ hw₁ hw₀ u
  rw [← h7]
  have e1 : ∀ k : ℤ, (s ^ IsKnotValue.scaledCasimir C wt) ^ (-k) =
      s ^ (-(k * IsKnotValue.scaledCasimir C wt)) := fun k => by
    rw [← zpow_mul]
    congr 1
    ring
  rw [e1, e1] at h6
  exact h6

/-- **Existence of values.** If some knot has a value of the quantum invariant, every knot
has one: by Alexander's theorem the knot is isotopic to a closed braid, and the state sum of the
same module on its word is a value. -/
theorem IsKnotValue.exists_of_exists (wt : I → ℤ)
    {κ₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {x₀ : K}
    (hx₀ : IsKnotValue C s wt κ₀ x₀) (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ x : K, IsKnotValue C s wt κ x := by
  obtain ⟨-, -, -, ⟨hs, -, -, -, -, N, ρ, col, hρ, hcol, w₀, hw₀, -⟩, -⟩ := hx₀
  obtain ⟨κ₁, h01, hbr⟩ := κ.exists_isotopic_braided
  obtain ⟨n, β, w, L₀, -, ⟨f, hf⟩, hiso⟩ := Braid.IsBraided.exists_isClosure hbr
  exact ⟨_, ⟨κ.toSphere, fun c => ReshetikhinTuraev.linkingMatrix w
      (ReshetikhinTuraev.Component.mk w (f c)) (ReshetikhinTuraev.Component.mk w (f c))⟩, _,
    Knot.Link.IsotopicB.refl _,
    ⟨hs, n, w, fun c => ReshetikhinTuraev.Component.mk w (f c),
      ⟨f, L₀, hf, ((hiso.trans h01.symm).toSphere).symm, fun _ => rfl, fun _ => rfl⟩, N, ρ, col,
      hρ, hcol, w₀, hw₀, rfl⟩, rfl⟩

/-- **A knot has at most one value of the quantum invariant.** -/
theorem IsKnotValue.unique (wt : I → ℤ) {κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {x x' : K} (hx : IsKnotValue C s wt κ x) (hx' : IsKnotValue C s wt κ x') : x = x' := by
  obtain ⟨-, -, -, ⟨hs, -, -, -, -, N, ρ, col, hρ, hcol, w₀, hw₀, -⟩, -⟩ := id hx
  have hq := pow_index_pow_ne_one C s hw₀.isFiniteType hs
  obtain ⟨ρ', -, hρ', -⟩ := exists_blockRep C s ρ hq col hρ wt
  have : Nonempty {a : Fin N // col a = wt} := by
    obtain ⟨a, ha⟩ := hcol 0
    exact ⟨⟨a, ha⟩⟩
  obtain ⟨κ₁, h01, hbr⟩ := κ.exists_isotopic_braided
  obtain ⟨n, β, w, L₀, rfl, hw, hiso⟩ := Braid.IsBraided.exists_isClosure hbr
  have hu : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) κ :=
    ⟨w, L₀, rfl, hw, hiso.trans h01.symm⟩
  rw [IsKnotValue.eq_deframe_wordTrace C s wt hx ρ' hρ' w₀ hw₀ w hu,
    IsKnotValue.eq_deframe_wordTrace C s wt hx' ρ' hρ' w₀ hw₀ w hu]

end QuantumInvariant
