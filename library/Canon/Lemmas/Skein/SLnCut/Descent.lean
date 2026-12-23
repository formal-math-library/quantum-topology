import Canon.Skein.SLn.Splitting

/-!
# The splitting homomorphism from the properties of the sum of lifts

Let `pr : S₀ → S` glue two boundary edges. If every stated web is isotopic to one with lifts, the
sum of the classes of the lifts does not change under isotopy between webs with lifts, vanishes
on the defining relators after such an isotopy, and is multiplicative on stacks, then there is
exactly one splitting homomorphism.

## Main results

* `Skein.FramedWeb.lifts_empty`: the empty web has itself as its only lift.
* `Skein.StatedSLnSkein.existsUnique_isSplittingHom_of_sumLifts`: the descent.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₀ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀] {n : ℕ}

namespace FramedWeb

omit [FiniteDimensional ℝ E] in
/-- A web without oriented framed points has neither edges nor end points. -/
theorem states_eq_empty_of_frames_eq_empty (W : FramedWeb I S n) (h : W.frames = ∅) (k : Fin n) :
    W.states k = ∅ := by
  obtain ⟨nC, nE, c, e, s, -, hf, -, hs⟩ := W.exists_param
  rw [hs]
  refine eq_empty_iff_forall_notMem.2 fun p ⟨_, x, _⟩ => ?_
  have hx : (⟨(e x.1 0).proj, (1 : ℝ) • curveVelocity (e x.1) (Icc 0 1) 0,
      (1 : ℝ) • (e x.1 0).2 + (0 : ℝ) • curveVelocity (e x.1) (Icc 0 1) 0⟩ :
      TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ W.frames := by
    rw [hf]
    exact .inr (mem_iUnion.2 ⟨x.1, 0, ⟨le_rfl, zero_le_one⟩, 1, 1, 0, one_pos, one_pos, rfl⟩)
  rw [h] at hx
  exact hx

omit [FiniteDimensional ℝ E] in
/-- The empty web has itself as its only lift. -/
theorem lifts_empty (pr : S₀ → S) :
    lifts pr (∅ : FramedWeb I S n) = {(∅ : FramedWeb I S₀ n)} := by
  ext W₀
  simp only [mem_singleton_iff]
  refine ⟨fun h => ?_, ?_⟩
  · have hf : W₀.frames = ∅ := h.1.trans preimage_empty
    exact FramedWeb.ext hf (h.2.1.trans preimage_empty)
      (funext fun k => W₀.states_eq_empty_of_frames_eq_empty hf k)
  · rintro rfl
    exact ⟨preimage_empty.symm, preimage_empty.symm, fun _ _ _ => Iff.rfl,
      fun _ _ _ _ _ => Iff.rfl⟩

end FramedWeb

namespace StatedSLnSkein

variable {o : Manifold.Orientation I S} {o₀ : Manifold.Orientation I S₀}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- Isotopic stated webs have the same class. -/
theorem mk_eq_of_isotopic {W W' : FramedWeb I S n} (h : W.Isotopic W') :
    mk o R v W = mk o R v W' :=
  RingQuot.mkAlgHom_rel R (.inl ⟨W, W', h, rfl, rfl⟩)

/-- Algebra homomorphisms on the stated skein algebra agree if they agree on webs. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A]
    {θ θ' : StatedSLnSkein n o R v →ₐ[R] A} (h : ∀ W, θ (mk o R v W) = θ' (mk o R v W)) :
    θ = θ' :=
  RingQuot.ringQuot_ext' R θ θ' (FreeAlgebra.hom_ext (funext h))

/-- **Descent of the sum of lifts.** The splitting homomorphism exists and is unique as soon as
every web is isotopic to one with lifts and the sum of the lifts is invariant under isotopy,
vanishes on relators and is multiplicative on stacks. -/
theorem existsUnique_isSplittingHom_of_sumLifts {a b : Set S₀} {pr : S₀ → S}
    (h : Surface.IsEdgeGluing o₀ o a b pr)
    (hgen : ∀ W : FramedWeb I S n,
      ∃ W', W.Isotopic W' ∧ (FramedWeb.lifts pr W').Nonempty)
    (hinv : ∀ W W' : FramedWeb I S n, W.Isotopic W' → (FramedWeb.lifts pr W).Nonempty →
      (FramedWeb.lifts pr W').Nonempty →
      ∑ᶠ U ∈ FramedWeb.lifts pr W, mk o₀ R v U = ∑ᶠ U ∈ FramedWeb.lifts pr W', mk o₀ R v U)
    (hrel : ∀ c ∈ FramedWeb.interiorRelators n o (v ^ 2) ∪ FramedWeb.wallRelators n o v,
      ∃ φ : FramedWeb I S n → FramedWeb I S n,
        (∀ W ∈ c.support, W.Isotopic (φ W) ∧ (FramedWeb.lifts pr (φ W)).Nonempty) ∧
        (c.sum fun W r => r • ∑ᶠ U ∈ FramedWeb.lifts pr (φ W), mk o₀ R v U) = 0)
    (hstack : ∀ W₁ W₂ W : FramedWeb I S n, FramedWeb.IsStack W₁ W₂ W →
      ∃ W₁' W₂' W' : FramedWeb I S n, W₁.Isotopic W₁' ∧ W₂.Isotopic W₂' ∧ W.Isotopic W' ∧
        (FramedWeb.lifts pr W₁').Nonempty ∧ (FramedWeb.lifts pr W₂').Nonempty ∧
        (FramedWeb.lifts pr W').Nonempty ∧
        ∑ᶠ U ∈ FramedWeb.lifts pr W', mk o₀ R v U =
          (∑ᶠ U ∈ FramedWeb.lifts pr W₁', mk o₀ R v U) *
            ∑ᶠ U ∈ FramedWeb.lifts pr W₂', mk o₀ R v U) :
    ∃! θ : StatedSLnSkein n o R v →ₐ[R] StatedSLnSkein n o₀ R v,
      IsSplittingHom a b pr θ := by
  choose g hg₁ hg₂ using hgen
  let G : FreeAlgebra R (FramedWeb I S n) →ₐ[R] StatedSLnSkein n o₀ R v :=
    FreeAlgebra.lift R fun W => ∑ᶠ U ∈ FramedWeb.lifts pr (g W), mk o₀ R v U
  have hG : ∀ W, G (FreeAlgebra.ι R W) = ∑ᶠ U ∈ FramedWeb.lifts pr (g W), mk o₀ R v U :=
    fun W => by simp [G]
  have key : ∀ W W', W.Isotopic W' → (FramedWeb.lifts pr W').Nonempty →
      G (FreeAlgebra.ι R W) = ∑ᶠ U ∈ FramedWeb.lifts pr W', mk o₀ R v U := fun W W' hi hW' =>
    (hG W).trans (hinv _ _ (.trans _ _ _ (.symm _ _ (hg₁ W)) hi) (hg₂ W) hW')
  have rel : ∀ ⦃x y⦄, statedSLnSkeinRel n o R v x y → G x = G y := by
    rintro _ _ (⟨W, W', hi, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨W₁, W₂, W, hW, rfl, rfl⟩)
    · rw [key W (g W') (.trans _ _ _ hi (hg₁ W')) (hg₂ W'), hG W']
    · obtain ⟨φ, hφ, h0⟩ := hrel c hc
      rw [map_zero, ← h0, Finsupp.linearCombination_apply, map_finsuppSum]
      refine Finset.sum_congr rfl fun W hW => ?_
      simp only [map_smul, key W (φ W) (hφ W hW).1 (hφ W hW).2]
    · have he : FramedWeb.lifts pr (∅ : FramedWeb I S n) = {(∅ : FramedWeb I S₀ n)} :=
        FramedWeb.lifts_empty pr
      rw [key _ ∅ (.refl _) (by rw [he]; exact singleton_nonempty _), he, finsum_mem_singleton,
        map_one]
      exact (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
    · obtain ⟨W₁', W₂', W', h₁, h₂, h₃, n₁, n₂, n₃, hp⟩ := hstack W₁ W₂ W hW
      rw [map_mul, key W₁ W₁' h₁ n₁, key W₂ W₂' h₂ n₂, key W W' h₃ n₃, hp]
  refine ⟨RingQuot.liftAlgHom R ⟨G, rel⟩, ⟨h, fun W hW => ?_⟩, fun θ hθ => ?_⟩
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply R G _ _).trans (key W W (.refl _) hW)
  · refine algHom_ext fun W => ?_
    rw [mk_eq_of_isotopic (hg₁ W), hθ.2 _ (hg₂ W)]
    exact ((RingQuot.liftAlgHom_mkAlgHom_apply R G _ _).trans
      (key _ _ (.refl _) (hg₂ W))).symm

end StatedSLnSkein

end Skein
