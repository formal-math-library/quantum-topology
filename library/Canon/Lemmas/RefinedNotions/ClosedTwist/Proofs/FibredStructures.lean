/-
The structures on the fibred manifold of a surgery on a binding with the least value on the fibre.
-/
import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.Count
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.VertexExists
import Canon.Lemmas.HeegaardFloer.Proofs.DiagramExists
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LeastGenerators
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.GenericVertices
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.FibredGenus
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.LimitMaps
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.PairStructures
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.HatGroup
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TrivialGroup
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.LensClass

/-!
# Structures with the least value on the fibre

The fibred manifold of a surgery on a binding has a Heegaard diagram on which only two generators
have classes with the Euler characteristic of the fibre as value on the fibre.  A lens joins them,
so they have one class, which is the canonical one.  Hence the groups of all other structures with
this value are zero.

## Main results

* `RefinedNotions.ClosedTwist.eq_of_isGeneratorSpinClass_wound`: the two generators have one class.
* `RefinedNotions.ClosedTwist.exists_isGeneratorSpinClass_of_hasChernValue`: the generators.
* `RefinedNotions.ClosedTwist.holdsForGenericPath_exists_isPlusGenerator`: the canonical structure.
* `RefinedNotions.ClosedTwist.holdsForGenericPath_subsingleton_of_ne_canonicalClass`,
  `RefinedNotions.ClosedTwist.subsingleton_floerLimit_of_ne_canonicalClass`: the other structures.
-/

open scoped Manifold ContDiff Real ComplexConjugate
open Set Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.SpinAdmissible FurtherProofs.ContactClass StatementNotions
open FloerAnalysis.TurnedTwoHandleTriple (reversed)

noncomputable section

namespace RefinedNotions.ClosedTwist

/-- **One class over a generator of the cores.**  Over such a generator the longitude wound forth
and back has two generators after the same turns, and they have the same class. -/
theorem eq_of_isGeneratorSpinClass_wound {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {g : ℕ} {H₁ H₂ : Set Y} {E : Type} [TopologicalSpace E]
    [ChartedSpace ℂ E] [RiemannSurface E] {ι : E → Y} {F : WindingFrame E (g + 1 - 1)} {n k : ℕ}
    {w : E} (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ F.lower i)
      (fun i => ι ∘ F.wound (bumpShift n) i) (fun _ => ι w) ι) {c : Fin (g + 1 - 1) → Circle}
    (hc : IsCrossingTuple (range ∘ F.lower) F.core c) (hk : k < n)
    {τ τ' : Fin (g + 1 - 1) → Circle} (hτ : τ = F.fallTuple n c k ∨ τ = F.returnTuple n c k)
    (hτ' : τ' = F.fallTuple n c k ∨ τ' = F.returnTuple n c k)
    {s s' : Manifold.VectorFieldClass (𝓡 3) Y}
    (hs : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ F.lower i)
      (fun i => ι ∘ F.wound (bumpShift n) i) (ι w) (fun j => ι (F.wound (bumpShift n) j (τ j))) s)
    (hs' : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ F.lower i)
      (fun i => ι ∘ F.wound (bumpShift n) i) (ι w)
      (fun j => ι (F.wound (bumpShift n) j (τ' j))) s') : s = s' := by
  obtain ⟨D, F', e, he, rfl, rfl, rfl, hι, hF', hl, hu, hw⟩ := exists_analyticDiagram_of_frame h
  obtain rfl := eq_of_heq hF'
  have hcarry := wound_transport F e he (isShift_bumpShift n)
  replace hu : D.upper = (F.transport e he).wound (bumpShift n) := (eq_of_heq hu).trans hcarry.symm
  have hc' : IsCrossingTuple (range ∘ (F.transport e he).lower) (F.transport e he).core c :=
    hc.imp fun p hp j => (hp j).imp fun v hv => congrArg e hv
  have hmem : ∀ t, t = F.fallTuple n c k ∨ t = F.returnTuple n c k →
      SymmetricProductSpace.mk (fun j => (F.transport e he).wound (bumpShift n) j (t j)) ∈
        torus (range ∘ D.lower) ∩ torus (range ∘ D.upper) := fun t ht => by
    rw [hl, hu]
    exact ⟨mk_mem_torus_iff.2 ((F.transport e he).isCrossingTuple_wound_iff.2
      (Or.inl ⟨c, k, hc', hk, ht⟩)), mk_mem_torus _ t⟩
  obtain ⟨r, hr, hr'⟩ := SpinClass.existsUnique_mem_spinGenerators D ⟨_, hmem _ (Or.inl rfl)⟩
  have key : ∀ t, t = F.fallTuple n c k ∨ t = F.returnTuple n c k → ∀ q,
      IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => ι ∘ F.lower i)
        (fun i => ι ∘ F.wound (bumpShift n) i) (ι w)
        (fun j => ι (F.wound (bumpShift n) j (t j))) q → q = r := fun t ht q hq => by
    have hgen : (⟨_, hmem t ht⟩ : D.Generator) ∈ D.spinGenerators q := by
      obtain rfl : D.inclusion ∘ e = ι := funext hι
      refine ⟨_, rfl, ?_⟩
      simp only [hl, hu, hw, hcarry]
      exact hq
    rcases id ht with rfl | rfl
    · exact hr' q hgen
    · obtain ⟨φ⟩ := (F.transport e he).nonempty_whitneyClass_fall_return hc' hk
      refine (SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D hr hgen ?_).symm
      show WhitneyClass _ _ (SymmetricProductSpace.mk _) (SymmetricProductSpace.mk _)
      rwa [hl, hu]
  exact (key τ hτ s hs).trans (key τ' hτ' s' hs').symm

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ}

/-- **Generators with the least value.**  If the value of a structure on the fibre is that of the
canonical one, its generators on the diagram with one finger lie over the least one. -/
theorem exists_isGeneratorSpinClass_of_hasChernValue {B : BookFrame S}
    (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    {F : WindingFrame B.Surface (B.number + 1)} (hF : B.IsFrame F) {A : C(B.Surface, Circle)}
    (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {c : Fin (B.number + 1) → Circle}
    (hc : IsLeastTuple F A c) {x : ℝ} (hx : x ∈ Ioo (F.s₀ - 2 * π) 0) {k : ℤ}
    (hk : MonopoleFloer.HasChernValue (-S.result.orientation) S.canonicalClass S.fibration k)
    {s : Manifold.VectorFieldClass (𝓡 3) S.result.carrier}
    (hs : MonopoleFloer.HasChernValue (-S.result.orientation) s S.fibration k)
    {q : Fin (B.number + 1) → B.Surface}
    (hq : SymmetricProductSpace.mk q ∈
      torus (range ∘ F.lower) ∩ torus (range ∘ F.wound (bumpShift 1)))
    (hqs : IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift 1) i) (B.placed (F.band F.μ (x, 1 / 2)))
      (B.placed ∘ q) s) :
    ∃ τ, (τ = F.fallTuple 1 c 0 ∨ τ = F.returnTuple 1 c 0) ∧
      IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
        (fun i => B.placed ∘ F.wound (bumpShift 1) i) (B.placed (F.band F.μ (x, 1 / 2)))
        (fun j => B.placed (F.wound (bumpShift 1) j (τ j))) s := by
  have hz := hA.tip_notMem hx
  obtain ⟨σ, hσ⟩ := hF.exists_isBandAngle hρ hAρ
  obtain ⟨b, f, hf⟩ := hσ.exists_isFibreFunction hA (isShift_bumpShift 1) fun t ht =>
    bumpShift_eq_zero 1 ht
  obtain ⟨q', hq', hqq⟩ := hq.2
  choose τ hτ using hq'
  obtain rfl : (fun j => F.wound (bumpShift 1) j (τ j)) = q' := funext hτ
  obtain ⟨e, he⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hqq
  have hcr := mk_mem_torus_iff.1 (hqq ▸ hq.1)
  have hgen : IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift 1) i) (B.placed (F.band F.μ (x, 1 / 2)))
      (fun j => B.placed (F.wound (bumpShift 1) j (τ j))) s := by
    have h2 : (B.placed ∘ q) ∘ e.symm = fun j => B.placed (F.wound (bumpShift 1) j (τ j)) :=
      funext fun j => by simp [he]
    exact h2 ▸ SpinClass.isGeneratorSpinClass_comp_perm e.symm hqs
  refine ⟨τ, hF.eq_fallTuple_or_eq_returnTuple hρ hA hAρ hf hc hcr ?_, hgen⟩
  -- the value is the least one
  have h1 := (hF.isComplexHeegaardDiagram hz).isPointed
  obtain ⟨m, hm, hme⟩ := hF.exists_hasChernPairing hρ hA hAρ hf hz hcr hgen
  have h2 := (hasChernPairing_unique h1 hm
    (hF.hasChernPairing_fibre_of_hasChernValue hA hAρ hf hz hs)).trans (hasChernPairing_unique h1
      (hF.hasChernPairing_fibre_of_hasChernValue hA hAρ hf hz hk)
      (hF.hasChernPairing_fibre_canonicalClass hA hAρ hf hz))
  rw [h2, hf.apply_tip hA hx] at hme
  push_cast at hme
  linarith

/-- **The generator of the plus group modulo two** in the canonical structure exists on admissible
diagrams for generic paths, and it is not zero. -/
theorem holdsForGenericPath_exists_isPlusGenerator (h : HasCyclicPlusGroup S)
    (D : AnalyticDiagram (-S.result.orientation)) (hg : 0 < D.genus) (hadm : D.IsAdmissible) :
    D.HoldsForGenericPath fun J =>
      ∃ a, IsPlusGenerator J (D.spinGenerators S.canonicalClass) a ∧ a ≠ 0 :=
  AnalyticDiagram.holdsForGenericPath_mono (h.exists_isPlusGenerator hg) fun _ hJ =>
    hJ (isAdmissibleDiagram_univ hadm)

/-- **Structures with the least value.**  If the plus group of the canonical structure is infinite
cyclic, all other structures with its value on the fibre have trivial hat groups on each admissible
diagram, over the field with two elements and over the integers. -/
theorem holdsForGenericPath_subsingleton_of_ne_canonicalClass
    (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ) (h : HasCyclicPlusGroup S) {g : ℕ}
    (hg : 2 ≤ g) (hS : Surface.IsOfType ↥{y | S.fibration y = 1} g 0 0)
    {t : (reversed S.result).SpinClass}
    (ht : MonopoleFloer.HasChernValue (reversed S.result).orientation t S.fibration (2 - 2 * g))
    (hne : t ≠ S.canonicalClass) {D₁ : AnalyticDiagram (reversed S.result).orientation}
    (hD₁ : 0 < D₁.genus) (hadm₁ : D₁.IsAdmissibleFor .hat t) :
    D₁.HoldsForGenericPath fun J => Subsingleton (D₁.homology J .hat (D₁.spinGenerators t)) ∧
      ∀ o : D₁.Orientations,
        Subsingleton (D₁.integralHomology o J .hat (D₁.spinGenerators t)) := by
  obtain ⟨B⟩ := nonempty_bookFrame hB S
  have hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ := fun x hx =>
    (hB.1 x hx).1.contMDiffWithinAt
  have hk : 2 - 2 * (g : ℤ) < 0 := by omega
  have hcan := hasChernValue_canonicalClass S hS
  obtain ⟨A, c, hAρ, hAc⟩ := B.exists_angle hρ
  obtain ⟨N₁, hN₁⟩ := B.exists_forall_hasNegativePairings_of_hasChernValue hρ hcan hk
  obtain ⟨N₂, hN₂⟩ := B.exists_forall_hasNegativePairings_of_hasChernValue hρ ht hk
  obtain ⟨F, hF, htips⟩ := B.exists_isFrame hρ (N := max (max N₁ N₂) 1) (by omega)
  obtain ⟨hA, hc⟩ := hAc F hF
  obtain ⟨x, hx⟩ : (Ioo (F.s₀ - 2 * π) 0).Nonempty := nonempty_Ioo.2 (by linarith [hA.s₀_mem.2])
  have h1 := hF.isComplexHeegaardDiagram (hA.tip_notMem hx)
  have : ConnectedSpace S.result.carrier := h1.isPointed.isHeegaardSplitting.connectedSpace
  -- the canonical class has a generator
  obtain ⟨q₀, hq₀, hs₀⟩ : ∃ q, SymmetricProductSpace.mk q ∈
      torus (range ∘ F.lower) ∩ torus (range ∘ F.wound (bumpShift 1)) ∧
      IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
        (fun i => B.placed ∘ F.wound (bumpShift 1) i) (B.placed (F.band F.μ (x, 1 / 2)))
        (B.placed ∘ q) S.canonicalClass := by
    by_contra! hno
    obtain ⟨D, hD, hadm⟩ := exists_analyticDiagram_genus_pos (-S.result.orientation)
    obtain ⟨J, ⟨a, -, ha⟩, hJ⟩ := AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticDiagram.holdsForGenericPath_and
        (holdsForGenericPath_exists_isPlusGenerator h D hD hadm)
        (holdsForGenericPath_subsingleton_homology h1
          (hN₁ _ (by omega) F hF htips x hx) hno hD ⟨fun h => absurd h (by simp [Flavour.hat]),
            fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hadm _⟩))
    exact ha (@Subsingleton.elim _ hJ.1 a 0)
  obtain ⟨τ₀, hτ₀, hs₀⟩ := exists_isGeneratorSpinClass_of_hasChernValue hρ hF hA hAρ hc hx hcan hcan
    hq₀ hs₀
  -- the other one has none
  exact holdsForGenericPath_subsingleton_homology h1 (hN₂ _ (by omega) F hF htips x hx)
    (fun q hq hs => by
      obtain ⟨τ, hτ, hs⟩ := exists_isGeneratorSpinClass_of_hasChernValue hρ hF hA hAρ hc hx hcan
        ht hq hs
      exact hne (eq_of_isGeneratorSpinClass_wound h1 hc.isCrossingTuple one_pos hτ hτ₀ hs hs₀))
    hD₁ hadm₁

/-- For generic paths all these groups over the integers are trivial together. -/
theorem holdsForGenericPath_forall_subsingleton
    (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ) (h : HasCyclicPlusGroup S) {g : ℕ}
    (hg : 2 ≤ g) (hS : Surface.IsOfType ↥{y | S.fibration y = 1} g 0 0)
    {D : AnalyticDiagram (reversed S.result).orientation} (hD : 0 < D.genus)
    (hadm : D.IsAdmissible) :
    D.HoldsForGenericPath fun J => ∀ t : (reversed S.result).SpinClass, t ≠ S.canonicalClass →
      MonopoleFloer.HasChernValue (reversed S.result).orientation t S.fibration (2 - 2 * g) →
        ∀ o : D.Orientations, Subsingleton (D.integralHomology o J .hat (D.spinGenerators t)) := by
  have := AnalyticBridge.finite_generator D
  have := Fintype.ofFinite D.Generator
  have hm := FurtherNotions.GenericPaths.holdsForGenericPath_mem (D := D)
  choose c hc using fun x => (SpinClass.existsUnique_mem_spinGenerators D x).exists
  refine AnalyticDiagram.holdsForGenericPath_mono
    (FloerTheory.InfinityPrime.holdsForGenericPath_forall_mem Finset.univ (P := fun x J =>
      c x ≠ S.canonicalClass → MonopoleFloer.HasChernValue (reversed S.result).orientation (c x)
        S.fibration (2 - 2 * g) → ∀ o : D.Orientations,
          Subsingleton (D.integralHomology o J .hat (D.spinGenerators (c x)))) hm fun x _ => ?_)
    fun J hJ t ht hκ o => ?_
  · by_cases hx : c x ≠ S.canonicalClass ∧ MonopoleFloer.HasChernValue
        (reversed S.result).orientation (c x) S.fibration (2 - 2 * g)
    · exact AnalyticDiagram.holdsForGenericPath_mono
        (holdsForGenericPath_subsingleton_of_ne_canonicalClass hB h hg hS hx.2 hx.1 hD
          (isAdmissibleFor_hat hadm _)) fun J hJ _ _ => hJ.2
    · exact AnalyticDiagram.holdsForGenericPath_mono hm fun J _ h₁ h₂ => (hx ⟨h₁, h₂⟩).elim
  · by_cases hx : (D.spinGenerators t).Nonempty
    · obtain ⟨x, hx⟩ := hx
      obtain rfl := (SpinClass.existsUnique_mem_spinGenerators D x).unique hx (hc x)
      exact hJ x (Finset.mem_univ x) ht hκ o
    · exact AnalyticDiagram.subsingleton_integralHomology o J .hat hx

/-- All structures with the value of the canonical one have trivial hat groups, except itself. -/
theorem subsingleton_floerLimit_of_ne_canonicalClass
    (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ) (h : HasCyclicPlusGroup S) {g : ℕ}
    (hg : 2 ≤ g) (hS : Surface.IsOfType ↥{y | S.fibration y = 1} g 0 0)
    {t : (reversed S.result).SpinClass}
    (ht : MonopoleFloer.HasChernValue (reversed S.result).orientation t S.fibration (2 - 2 * g))
    (hne : t ≠ S.canonicalClass) : Subsingleton (FloerLimit (reversed S.result) .hat t) := by
  obtain ⟨n⟩ := nonempty_floerVertex (reversed S.result) .hat t
    FloerTheory.GenericPaths.nonempty_genericPaths
  obtain ⟨J, hJ, hJ'⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and
      (FurtherNotions.GenericPaths.holdsForGenericPath_mem (D := n.diagram))
      (holdsForGenericPath_subsingleton_of_ne_canonicalClass hB h hg hS ht hne
        (genus_pos_of_bindingSurgery S n.diagram) n.isAdmissible))
  exact @Function.Surjective.subsingleton _ _ _ hJ'.1
    (bijective_floerLimit_of { n with path := J, mem_generic := hJ }).2

end RefinedNotions.ClosedTwist

end
