/-
The piece of a solution in the covers of a degree and a character.
-/
import Canon.Lemmas.CassonGordon.Twisted.ConvexModel
import Canon.Lemmas.TopologicalTheories.CG.Piece.PiecePolynomial
import Canon.Lemmas.TopologicalTheories.CG.PieceP.Tower

/-!
# The piece of a solution in a cover of two cocycles

Let `U` be the `n`-fold cyclic cover of the space `W₁` of a solution and `a` a cocycle of `U` with
values in `ℤ/p^k`.  Off the zeros of one polynomial, in every closed manifold containing a cover
with group `ℤ/p^k × ℤ/L` of a space in which `U` carries `a` and the degree, a weight at a
character sees on an invariant open set around the part over `U` the ordinary signature, as soon
as the cycles over `U` detect those of the open set.

## Main results

* `FarTopology.CG.exists_towerPiece`: the polynomial.
-/

open CategoryTheory AlgebraicTopology Set Topology TopManifold Polynomial CassonGordon
  CyclicCovering SingularSimplex
open Knot.CassonGordon (IsCocycleCover)
open scoped Polynomial
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.CG

variable {M Z W₁ E U : Type} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
  [TopologicalSpace Z] [TopologicalSpace W₁] [T2Space W₁] [TopologicalSpace E] [AddAction ℤ E]
  [PathConnectedSpace E] [LocallyPathConnectedSpace E] [TopologicalSpace U] [T2Space U]
  [LocallyPathConnectedSpace U] {r : E → W₁}

/-- **The piece of a solution in the covers of a degree and a character.** -/
theorem exists_towerPiece (hr : IsAddQuotientCoveringMap r ℤ) (p : ℕ) [Fact p.Prime]
    (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of W₁)) ≃+ ℤ))
    {d₂ : ℕ} (g : Fin d₂ → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of W₁))
    (hg : ∀ x, ∃ c : Fin d₂ → ℤ, x = ∑ i, c i • g i)
    (hfg : ∀ {Y' X : Type} [TopologicalSpace Y'] [TopologicalSpace X] [AddAction ℤ X]
      {π : Y' → W₁}, IsCoveringMap π → (∀ w, (π ⁻¹' {w}).Finite) → ∀ {r' : X → Y'}
      (hr' : IsAddQuotientCoveringMap r' ℤ) (k : ℕ),
      (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))).IsShiftFG (shiftHom (deck hr' 1) k))
    {O₁ : singularChain W₁ 4 → W₁ → Prop} (hO₁ : IsOrientation O₁)
    {m : ℕ} (hm : 3 ≤ m) {i : C(M, Z)} (hi : IsSolution m i)
    (f : C(↥(manifoldInterior 4 Z), W₁)) (hf : IsOpenEmbedding f)
    (hd₂ : d₂ ≤ Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Z)))
    {n : ℕ} (hn : n ≠ 0) {q₀ : C(E, U)} (hq₀ : IsLocalHomeomorph q₀)
    (hq₀s : Function.Surjective q₀)
    (hq₀f : ∀ e e', q₀ e = q₀ e' ↔ ∃ k : ℤ, ((n : ℤ) * k) +ᵥ e = e')
    {π₁ : U → W₁} (hπ₁ : IsCoveringMap π₁) (hπ₁c : IsClosedMap π₁)
    (hπ₁f : ∀ w, (π₁ ⁻¹' {w}).Finite)
    (k : ℕ) {a : singularCochain U (ZMod (p ^ k)) 1}
    (ha : a ∈ singularCocyclesB ℤ U (ZMod (p ^ k)) 1)
    (hloc : ∀ u, ∃ V ∈ 𝓝 u, ∃ φ : U → ZMod (p ^ k), ∀ e : (TopCat.toSSet.obj (TopCat.of U)).obj
      (Opposite.op (SimplexCategory.mk 1)), (∀ s, toMap e s ∈ V) →
        a e = φ (toMap e (stdSimplex.vertex 1)) - φ (toMap e (stdSimplex.vertex 0))) :
    ∃ P : ℂ[X], P ≠ 0 ∧ ∀ (L : ℕ) [NeZero L] (d : singularCochain U ℤ 1) (bd : E → ℤ),
      (∀ e, bd (toMap e (stdSimplex.vertex 0)) + d (singularSimplexMap 1 q₀ e) =
        bd (toMap e (stdSimplex.vertex 1))) →
      (∀ e, bd ((n : ℤ) +ᵥ e) = 1 + bd e) →
      ∀ (Y E' B : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [TopologicalSpace E']
        [TopologicalSpace B] [T2Space B]
        [MulAction (Multiplicative (ZMod (p ^ k) × ZMod L)) Y]
        [ContinuousConstSMul (Multiplicative (ZMod (p ^ k) × ZMod L)) Y]
        [MulAction (Multiplicative (ZMod (p ^ k) × ZMod L)) E']
        (O : singularChain Y 4 → Y → Prop) (hO : IsOrientation O),
      (∀ γ : Multiplicative (ZMod (p ^ k) × ZMod L),
        MapsOrientation ((Homeomorph.smul γ : Y ≃ₜ Y) : C(Y, Y)) O O) →
      ∀ (V : Set Y), IsOpen V →
        (∀ γ : Multiplicative (ZMod (p ^ k) × ZMod L), ∀ y ∈ V, γ • y ∈ V) →
      ∀ (e₀ : C(U, B)), IsOpenEmbedding e₀ →
      ∀ (aB : singularCochain B (ZMod (p ^ k) × ZMod L) 1) (κ : U → ZMod (p ^ k) × ZMod L),
      (∀ e, aB (singularSimplexMap 1 e₀ e) = (a e, (d e : ZMod L)) +
        (κ (toMap e (stdSimplex.vertex 1)) - κ (toMap e (stdSimplex.vertex 0)))) →
      ∀ (q : C(E', B)) (c : E' → ZMod (p ^ k) × ZMod L), IsCocycleCover aB q c →
      IsCoveringMap q → (∀ (γ : Multiplicative (ZMod (p ^ k) × ZMod L)) y, q (γ • y) = q y) →
      (∀ (γ : Multiplicative (ZMod (p ^ k) × ZMod L)) y, c (γ • y) = γ.toAdd + c y) →
      ∀ (ι : C(E', Y)), IsOpenEmbedding ι →
      (∀ (γ : Multiplicative (ZMod (p ^ k) × ZMod L)) y, ι (γ • y) = γ • ι y) →
      ι '' (q ⁻¹' range e₀) ⊆ V →
      ∀ (χ : Multiplicative (ZMod (p ^ k) × ZMod L) →* Circle),
      P.eval (χ (Multiplicative.ofAdd (0, 1)) : ℂ) ≠ 0 →
      (∀ b : singularCochain Y ℝ 2, IsVanishingOn (singularCoboundary ℝ Y ℝ 2 b) V →
        (∀ z ∈ singularChainsIn Y (ι '' (q ⁻¹' range e₀)) 2, singularChainBoundary Y 2 z = 0 →
          ∑ γ, (χ γ : ℂ).re * linearCombination ℤ b (translate γ 2 z) = 0) →
        ∀ z ∈ singularChainsIn Y V 2, singularChainBoundary Y 2 z = 0 →
          ∑ γ, (χ γ : ℂ).re * linearCombination ℤ b (translate γ 2 z) = 0) →
      ∀ {q₁ : MonoidAlgebra ℚ (Multiplicative (ZMod (p ^ k) × ZMod L))},
        q₁.mapDomain (·⁻¹) = q₁ →
      (∀ (T : Type) [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]
        (C : LinearMap.BilinForm ℝ T)
        (σ : Representation ℝ (Multiplicative (ZMod (p ^ k) × ZMod L)) T), C.IsSymm →
        (∀ γ x y, C (σ γ x) (σ γ y) = C x y) →
          LinearMap.BilinForm.signatureOn (C.compl₂ (σ.asAlgebraHom
              (MonoidAlgebra.mapRingHom _ (Rat.castHom ℝ) q₁))) ⊤ =
            C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χ σ 1)) →
      let Bf := Oriented.selfPairing hO (k := 2) rfl
      (Bf.weighted (cohomologyRep (Multiplicative (ZMod (p ^ k) × ZMod L)) Y 2) q₁).signatureOn
          (classesIn V 2) = Bf.signatureOn (classesIn V 2) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨X, _, _, π, G₀, b, Y', _, r', π', hπ, hπs, hπG, hfib, hG, hfree, hπq, hGq, hb, hbv, hbG,
    hr', hπ', hπ'c, hπ'f, -⟩ := exists_cyclicTower hr hn hq₀ hq₀s hq₀f ha hloc
  have : T2Space Y' := hπ'.t2Space
  have hcomp : IsCoveringMap (π₁ ∘ π') := isCoveringMap_iff_isCoveringMapOn_univ.2
    ((hπ₁c.comp hπ'c).isCoveringMapOn_of_isLocalHomeomorphOn
      (fun w _ => by
        rw [preimage_comp]
        exact (hπ₁f w).preimage' fun u _ => hπ'f u)
      (hπ₁.isLocalHomeomorph.comp hπ'.isLocalHomeomorph).isLocalHomeomorphOn)
  have hcompf : ∀ w, ((π₁ ∘ π') ⁻¹' {w}).Finite := fun w => by
    rw [preimage_comp]
    exact (hπ₁f w).preimage' fun u _ => hπ'f u
  obtain ⟨P, hP, hpiece⟩ := exists_piecePolynomial hr p h₁ g hg
    (hfg (π := id) (Homeomorph.refl W₁).isCoveringMap (fun w => by simp) hr) hr' G₀ hn hπ hπs hπG
    hfib hG hfree hπq hGq (hfg hcomp hcompf hr') hO₁ hm hi f hf hd₂
  refine ⟨P, hP, fun L _ d bd hbd hbdv Y E' B _ _ _ _ _ _ _ _ _ O hO hgO V hV hinv e₀ he₀ aB κ haB
      q c
    hc hq hqt hct ι hι hιs hsub χ hχ hext q₁ he₁ hq₁ => ?_⟩
  obtain ⟨ψ, hψ, -, hψG, hψt, hψf, hψr⟩ := exists_towerMap hπ.isLocalHomeomorph hπG hπq hb hbv hbG
    hq₀ hq₀s hq₀f hbd hbdv he₀ haB hc hq hqt hct
  have hrange : range (ι.comp ψ) = ι '' (q ⁻¹' range e₀) := by
    rw [ContinuousMap.coe_comp, range_comp, hψr]
  refine hpiece Y O hO (Multiplicative (ZMod (p ^ k) × ZMod L)) hgO V hV hinv
    (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) ?_ ?_ (ι.comp ψ) (hrange ▸ hsub)
    (hι.isOpenMap.comp hψ.isOpenMap) (fun x => ?_) (fun x => ?_) (fun x x' => ?_) χ hχ
    (by rw [hrange]; exact hext) he₁ hq₁
  · rw [← ofAdd_nsmul, ofAdd_eq_one]
    exact Prod.ext (by simp) (by simp)
  · intro γ
    obtain ⟨j, hj⟩ := ZMod.intCast_surjective γ.toAdd.2
    refine ⟨γ.toAdd.1.val, j, Multiplicative.toAdd.injective ?_⟩
    rw [← ofAdd_nsmul, ← ofAdd_zsmul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd]
    exact Prod.ext (by simp) (by simp [hj])
  · exact (congrArg ι (hψG x)).trans (hιs _ _)
  · exact (congrArg ι (hψt x)).trans (hιs _ _)
  · exact ⟨fun h => (hψf x x').1 (hι.injective h), fun h => congrArg ι ((hψf x x').2 h)⟩

end FarTopology.CG

end
