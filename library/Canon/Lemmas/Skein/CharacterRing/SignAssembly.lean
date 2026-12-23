/-
The skein module at `A = ±1` and the character ring, from a sign of framed links.
-/
import Canon.Lemmas.CharacterVariety.SkeinCharRingInjective
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.CharacterRing.Isomorphism
import Canon.Lemmas.Skein.SignHom

/-!
# The skein module at `A = ±1` and the character ring, from a sign of framed links

The skein module of a connected oriented 3-manifold `M` over `ℂ` at `A = -1` is isomorphic to
the universal `SL₂`-character ring of `π₁(M, x)`, by an isomorphism which is multiplicative for
disjoint unions (`Skein.exists_linearEquiv_charRing_of_exists_linearEquiv`).  A sign of framed
links which is invariant under isotopy, changes when a crossing is smoothed and does not change
when a trivial framed knot is added gives an isomorphism of the skein module at `A = 1` with the
one at `A = -1` (`Skein.SkeinModule.signMap`).  If the sign is multiplicative for disjoint
unions, the composite is an isomorphism of the skein module at `A = 1` with the character ring
which is again multiplicative for disjoint unions.

## Main results

* `Skein.SkeinModule.signEquiv`: the linear isomorphism `[L] ↦ s L • [L]` of a sign `s`.
* `Skein.exists_skeinModule_equiv_charRing_of_sign`: the isomorphism with the character ring at
  `A = ±1`, from a sign of framed links.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [T2Space M]

/- As in `Canon.Skein.CharacterRing.Proofs`: the file of statements finds the order of `Set M` in
`Disjoint (L : Set M) L'` without `Mathlib.Order.CompletePartialOrder`; the priority of these
instances is lowered so that the hypotheses below elaborate to the same terms. -/
attribute [local instance 10] CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot

/-- **The change of sign of the parameter as an isomorphism.**  For a sign `s` of framed links
which is invariant under isotopy, changes when a crossing is smoothed and does not change when a
trivial framed knot is added, the linear isomorphism `[L] ↦ s L • [L]` from the skein module
with parameter `A` to the one with parameter `A' = -A`. -/
def SkeinModule.signEquiv (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)
    (s : FramedLink I M → ℤˣ) (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → s L = s L')
    (hflip : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      s L0 = -s Lp ∧ s Li = -s Lp)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → s L' = s L)
    (A' : Rˣ) (hA : A' = -A) : SkeinModule o R A ≃ₗ[R] SkeinModule o R A' :=
  LinearEquiv.ofLinearMap (SkeinModule.signMap o R A s hiso hflip htriv A' hA)
    (SkeinModule.signMap o R A' s hiso hflip htriv A (by rw [hA, neg_neg]))
    (LinearMap.ext fun x =>
      SkeinModule.signMap_signMap o R A' s hiso hflip htriv A (by rw [hA, neg_neg]) hA x)
    (LinearMap.ext fun x =>
      SkeinModule.signMap_signMap o R A s hiso hflip htriv A' hA (by rw [hA, neg_neg]) x)

/-- The isomorphism of a sign multiplies the class of a framed link by its sign. -/
theorem SkeinModule.signEquiv_mk (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (A : Rˣ) (s : FramedLink I M → ℤˣ)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → s L = s L')
    (hflip : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      s L0 = -s Lp ∧ s Li = -s Lp)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → s L' = s L)
    (A' : Rˣ) (hA : A' = -A) (L : FramedLink I M) :
    SkeinModule.signEquiv o R A s hiso hflip htriv A' hA (SkeinModule.mk o R A L) =
      ((s L : ℤ) : R) • SkeinModule.mk o R A' L :=
  SkeinModule.signMap_mk o R A s hiso hflip htriv A' hA L

/-- **The skein module at `A = ±1` and the character ring, from a sign of framed links.**  Let
`M` be a connected oriented 3-manifold and `s` a sign of the framed links of `M` which is
invariant under isotopy, changes when a crossing is smoothed, does not change when a trivial
framed knot is added and is multiplicative for disjoint unions.  Then for `A = 1` and for
`A = -1` there is a linear isomorphism of the skein module of `M` over `ℂ` at `A` onto the
universal `SL₂`-character ring of `π₁(M, x)` which sends the empty link to `1` and the union of
two disjoint framed links to the product of their images.  At `A = -1` it is the isomorphism of
Bullock and of Przytycki and Sikora; at `A = 1` it is that isomorphism after the change of sign
`[L] ↦ s L • [L]`. -/
theorem exists_skeinModule_equiv_charRing_of_sign [T2Space M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (x : M)
    (s : FramedLink I M → ℤˣ) (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → s L = s L')
    (hflip : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      s L0 = -s Lp ∧ s Li = -s Lp)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → s L' = s L)
    (hunion : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) L' →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) → s L'' = s L * s L')
    (A : ℂˣ) (hA : A = 1 ∨ A = -1) :
    ∃ ψ : SkeinModule o ℂ A ≃ₗ[ℂ] CharacterVariety.CharRing ℂ (FundamentalGroup M x),
      ψ (SkeinModule.mk o ℂ A ∅) = 1 ∧
      ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) L' →
        (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
        ψ (SkeinModule.mk o ℂ A L'') =
          ψ (SkeinModule.mk o ℂ A L) * ψ (SkeinModule.mk o ℂ A L') := by
  obtain ⟨ψ, hψ1, hψ2, -⟩ := exists_linearEquiv_charRing_of_exists_linearEquiv o x
    (exists_linearEquiv_groupSkeinAlgebra o hE x)
    (CharacterVariety.GroupSkeinAlgebra.toCharRing_injective ℂ (FundamentalGroup M x))
  rcases hA with rfl | rfl
  · have hempty : s ∅ = 1 := by
      have h := hunion ∅ ∅ ∅ (by simp) (by simp)
      exact left_eq_mul.1 h
    refine ⟨(SkeinModule.signEquiv o ℂ 1 s hiso hflip htriv (-1) rfl).trans ψ, ?_,
      fun L L' L'' hd hu => ?_⟩
    · rw [LinearEquiv.trans_apply, SkeinModule.signEquiv_mk, hempty]
      simpa using hψ1
    · simp only [LinearEquiv.trans_apply, SkeinModule.signEquiv_mk, map_smul]
      rw [hψ2 L L' L'' hd hu, hunion L L' L'' hd hu, smul_mul_smul_comm]
      simp
  · exact ⟨ψ, hψ1, hψ2⟩

end Skein
