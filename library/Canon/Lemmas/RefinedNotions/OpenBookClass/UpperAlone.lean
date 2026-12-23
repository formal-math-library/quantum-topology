/-
Lemmas only: a generator over a page to which no positive disc leads from another one there.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.LevelDiscs
import Canon.Lemmas.RefinedNotions.OpenBookClass.TipJumps

/-!
# Generators at negative angles

Let all points of a generator of the lower circles of a frame with an angle and of level circles be
at negative angles, but for that on the circle of the meridian.  Let each half of the arc of the
other circles at negative angles have an exit to a point, and let these circles have tips of fingers
there.  Then no other generator of this kind leads to it by a disc whose domain is not negative and
zero at the point.

## Main results

* `RefinedNotions.OpenBookClass.exists_upperTuple`: the points of such generators.
* `RefinedNotions.OpenBookClass.eq_of_isDomain_of_upper`: no disc from other generators.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Surgery
open FurtherProofs.ContactClass
open scoped Real Topology

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d}
  {i₀ : Fin d} {A : C(S, Circle)} {V : Fin d → Circle → S} {y : SymmetricProductSpace S d}

/-- A generator all of whose points but one are at negative angles has that point on the circle of
the meridian, if this circle meets no lower circle at negative angles. -/
theorem exists_upperTuple
    (hμ : ∀ u i, V F.μ u ∈ range (F.lower i) → ¬coreLevel F.s₀ (A (V F.μ u)) < 0)
    (hyL : y ∈ torus (range ∘ F.lower)) (hyV : y ∈ torus (range ∘ V))
    (hy : ∀ i : {i // i ≠ i₀}, ∃ p ∈ SymmetricProductSpace.points y,
      p ∈ range (F.lower i) ∩ {q | coreLevel F.s₀ (A q) < 0}) :
    ∃ σ : Fin d → Circle, SymmetricProductSpace.mk (fun j => V j (σ j)) = y ∧
      IsCrossingTuple (range ∘ F.lower) V σ ∧ V F.μ (σ F.μ) ∈ range (F.lower i₀) ∧
      ∀ j, coreLevel F.s₀ (A (V j (σ j))) < 0 ↔ j ≠ F.μ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin d → Circle, SymmetricProductSpace.mk (fun j => V j (σ j)) = y :=
    ⟨_, mk_torusParam hyV⟩
  obtain ⟨e, he⟩ := mk_mem_torus_iff.1 (hσ.symm ▸ hyL)
  have hlev : ∀ j, e j ≠ i₀ → coreLevel F.s₀ (A (V j (σ j))) < 0 := fun j hj => by
    obtain ⟨p, hp, hpi, hpT⟩ := hy ⟨e j, hj⟩
    obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hσ.symm ▸ hp)
    have : e l = e j := by
      by_contra h
      exact disjoint_left.1 (F.lower_disjoint h) (he l) hpi
    exact e.injective this ▸ hpT
  have heμ : e F.μ = i₀ := by_contra fun h => hμ _ _ (he F.μ) (hlev _ h)
  refine ⟨σ, hσ, ⟨e, he⟩, heμ ▸ he F.μ, fun j => ⟨?_, fun hj => hlev j fun h =>
    hj (e.injective (h.trans heμ.symm))⟩⟩
  rintro h rfl
  exact hμ _ _ (he F.μ) h

variable [RiemannSurface S] [Nonempty S] {k : ℝ → ℝ} {t τ : Fin d → ℝ} {P : Fin d → Set ℝ}
  {R : Type*} [LinearOrder R] {r : Fin d → SignType → R} {w : S} {U : Set S} {N : ℕ}

/-- **No disc from other generators at negative angles** leads to the one over the angles `t` if its
domain is not negative and zero at `w`: these generators are on the arcs `P`, every half of an arc
has an exit to `w`, and there the circles have tips of fingers. -/
theorem eq_of_isDomain_of_upper (h : IsFrameAngle F i₀ A)
    (hE : ∀ p, A p = Circle.exp F.s₀ → p ∈ range F.long) (hV : IsLevelFamily F A k V)
    (hμ : ∀ u i, V F.μ u ∈ range (F.lower i) → ¬coreLevel F.s₀ (A (V F.μ u)) < 0)
    (hμt : ∀ u, V F.μ u ∈ range (F.lower i₀) → u = Circle.exp (t F.μ))
    (hP : ∀ l, (P l).OrdConnected) (hPτ : ∀ l, P l ⊆ Ioo (τ l) (τ l + 2 * π)) (ht : ∀ l, t l ∈ P l)
    (hτ : ∀ l i, V l (Circle.exp (τ l)) ∉ range (F.lower i)) (hτμ : τ F.μ = F.s₀)
    (hPA : ∀ l, l ≠ F.μ → ∀ u, coreLevel F.s₀ (A (V l u)) < 0 → ∃ θ ∈ P l, Circle.exp θ = u)
    (hexit : ∀ j, ∀ θ ∈ P j, θ ≠ t j → (∃ i, V j (Circle.exp θ) ∈ range (F.lower i)) →
      ∃ C, IsExit F.lower V t P r w j (SignType.sign (θ - t j)) C)
    (hU : IsOpen U) (hUL : ∀ p ∈ U, ∀ i, p ∉ range (F.lower i))
    (hUP : ∀ l, ∀ θ ∈ P l, V l (Circle.exp θ) ∉ U) (hN : 0 < N) (htip : HasTips V F.μ U w N)
    (hw : w ∈ offCurves (range ∘ F.lower) (range ∘ V)) {x : SymmetricProductSpace S d}
    (hxt : SymmetricProductSpace.mk (fun j => V j (Circle.exp (t j))) = x)
    (hxL : x ∈ torus (range ∘ F.lower))
    (hx : ∀ i : {i // i ≠ i₀}, ∃ p ∈ SymmetricProductSpace.points x,
      p ∈ range (F.lower i) ∩ {q | coreLevel F.s₀ (A q) < 0})
    (hyL : y ∈ torus (range ∘ F.lower)) (hyV : y ∈ torus (range ∘ V))
    (hy : ∀ i : {i // i ≠ i₀}, ∃ p ∈ SymmetricProductSpace.points y,
      p ∈ range (F.lower i) ∩ {q | coreLevel F.s₀ (A q) < 0})
    {ψ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ V)) y x} {g : S → ℤ}
    (hg : IsDomain (range ∘ F.lower) (range ∘ V) ψ g)
    (hpos : ∀ p ∈ offCurves (range ∘ F.lower) (range ∘ V), 0 ≤ g p) (hw0 : g w = 0) : y = x := by
  have hb := hV.isCurveFamily
  subst hxt
  obtain ⟨σ, rfl, hσ, hσμ, hσA⟩ := exists_upperTuple hμ hyL hyV hy
  obtain ⟨ρ, hρx, hρ, -, hρA⟩ := exists_upperTuple hμ hxL
    ⟨_, fun j => mem_range_self (f := V j) _, rfl⟩ hx
  obtain rfl : ρ = fun j => Circle.exp (t j) := (isClosedEmbedding_mk_curves hb).injective hρx
  have hq : ∃ q, SymmetricProductSpace.mk q = SymmetricProductSpace.mk (fun j => V j (σ j)) ∧
      ∀ j, ∃ l, ∃ θ ∈ P l, q j = V l (Circle.exp θ) := by
    refine ⟨_, rfl, fun j => ⟨j, ?_⟩⟩
    rcases eq_or_ne j F.μ with rfl | hj
    · exact ⟨_, ht _, congrArg _ (hμt _ hσμ)⟩
    · obtain ⟨θ, hθ, e⟩ := hPA j hj _ ((hσA j).2 hj)
      exact ⟨θ, hθ, congrArg _ e.symm⟩
  have hjμ : HasJump g (V F.μ) (τ F.μ) 0 := by
    have := hasJump_lowerCount_sub h hE hV hσ hρ hg
    simp only [lowerCount, hσA, hρA, sub_self] at this
    exact hτμ ▸ this
  refine eq_of_forall_exists_isExit F.isCurveFamily_lower hb hg hpos hw hw0 hP hPτ ht hτ
    (fun l => ?_) hq hexit
  rcases eq_or_ne l F.μ with rfl | hl
  · exact hjμ
  · exact hasJump_zero_of_hasTips F.isCurveFamily_lower hb hg hpos hw hw0 hP hPτ ht hτ hq hU hUL hUP
      hN htip hl

end RefinedNotions.OpenBookClass

end
