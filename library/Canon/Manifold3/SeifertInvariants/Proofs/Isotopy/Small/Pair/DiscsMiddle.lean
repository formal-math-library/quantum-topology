/-
The non-separating discs on a middle level.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Discs
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Steps

/-!
# The discs of the pair on a middle level

On a middle level of genus two whose sides have free groups each of the two sides has a disc
that misses the curve and does not separate the level, as soon as it has an essential disc that
misses the curve.

## Main results

* `Manifold3.SeifertIsotopy.exists_nonseparating_sideDisc_middle`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b} {ε : ℝ}

/-- **The discs, on a middle level.** -/
theorem exists_nonseparating_sideDisc_middle (hs : B.IsSweep ε) {t : ℝ}
    (ht : t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε))
    {L A₀ A₁ γ : Set M} (hL : L = B.height ε ⁻¹' {t}) (hA₀ : A₀ = B.height ε ⁻¹' Iic t)
    (hA₁ : A₁ = B.height ε ⁻¹' Ici t) (hsub : γ ⊆ L)
    (hess : ∃ e : C(Circle, M), Injective e ∧ range e = γ ∧ ¬e.Nullhomotopic)
    (hgenus : GenusTwoSides (B.height ε) t) {E E' : Set M} (hE : IsSideDisc L A₀ E)
    (hEγ : Disjoint E γ) (hE' : IsSideDisc L A₁ E') (hE'γ : Disjoint E' γ) {p : Set M × Set M}
    (hp : p ∈ ({(A₀, A₁), (A₁, A₀)} : Set (Set M × Set M))) :
    ∃ m, IsSideDisc L p.1 m ∧ IsPreconnected (L \ m) ∧ Disjoint m γ := by
  obtain ⟨h1, -, h3⟩ := hs.values_ordered
  obtain ⟨δ, Θ, hΘ, -, hreg'⟩ :=
    hs.exists_isBandFlow (t := t) ⟨h1.trans ht.1, ht.2.trans h3⟩ ht.1.ne' ht.2.ne
  have hreg : ∀ x, B.height ε x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x ≠ 0 := fun x hx =>
    hreg' x (by rw [hx, sub_self, abs_zero]; exact hΘ.pos.le)
  obtain ⟨e, -, he, -⟩ := hess
  let e' : C(Circle, ↥L) := ⟨fun u => ⟨e u, hsub (he.subset (mem_range_self u))⟩, by fun_prop⟩
  have hfree : ∀ {S : Set M}, (∀ x : S, Nonempty (FundamentalGroup S x ≃* FreeGroup (Fin 2))) →
      ∀ x : S, IsFreeGroup (FundamentalGroup S x) := fun h x =>
    IsFreeGroup.ofMulEquiv (h x).some.symm
  have htype : Surface.IsOfType ↥L 2 0 0 := hL ▸ hgenus.isOfType
  rcases hp with rfl | rfl
  · subst hA₀
    exact exists_nonseparating_sideDisc_level (B.contMDiff_height ε) hreg hL htype
      (hfree hgenus.free_lo) e' he hE hEγ
  · have hIci : B.height ε ⁻¹' Ici t = (fun z => -B.height ε z) ⁻¹' Iic (-t) := by ext; simp
    subst hA₁
    simp only [hIci] at hE' ⊢
    have hf := hfree hgenus.free_hi
    rw [show {y | t ≤ B.height ε y} = (fun z => -B.height ε z) ⁻¹' Iic (-t) from hIci] at hf
    exact exists_nonseparating_sideDisc_level (B.contMDiff_height ε).neg
      (fun x hx => by
        rw [show (fun z => -B.height ε z) = -B.height ε from rfl, mfderiv_neg]
        exact neg_ne_zero.2 (hreg x (neg_inj.1 hx)))
      (hL.trans (by ext; simp)) htype hf e' he hE' hE'γ

end Manifold3.SeifertIsotopy

end
