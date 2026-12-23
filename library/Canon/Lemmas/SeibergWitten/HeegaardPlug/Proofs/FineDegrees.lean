/-
Properties of pairs near the generators of a Heegaard diagram, tested along sequences of fields.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FallingDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDegreesExist
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.OneMoreTurn
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StartsNearDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.UniqueMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.References
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceDegrees

/-!
# Degrees near the generators, for fine fields

Pairs near the generators of a Heegaard diagram have numbers, the degrees of monopoles with the same
phase. To show a property of these numbers for all fine fields it is enough to look at sequences of
fields for which the numbers fall along holomorphic discs. The property may depend on the number of
the field in the sequence.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_of_hasDegrees_of`: plugs with a property.
* `SeibergWitten.HeegaardPlug.exists_holds_of_hasDegrees`: plugs with mild zeros.
-/

open Complex ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric
open MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T)
  (hL : ∀ x : E.spinGenerators s, (F 0).action x.1.1 < L) {m : Y → Fin 3 → ℝ}
  (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT hL hm hm1

/-- **Sequences of fine fields with degrees** are enough to test a property of the numbers of the
pairs near the generators, for plugs with a property `Θ`. -/
theorem exists_holds_of_hasDegrees_of (Θ : ExactField (-o) → Prop) :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface,
      IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
        Disjoint K (chartDisc p ε₁)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ {I : Type} (Φ : ℕ → ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
        AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → (E.spinGenerators s → ExactField (-o)) →
          ExactField (-o) → DataPath Y → I → ℝ →
          (E.SymProduct × ℕ → MonopoleFloer.Field Y → ℤ) → Prop),
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ (N : ∀ j, FineField F w A P ν ε δ (φ j))
        (G : ℕ → E.spinGenerators s → ExactField (-o)) (G₀ : ℕ → ExactField (-o))
        (Q : ℕ → DataPath Y) (i : ℕ → I) (D : ℕ → ℝ → E.SymProduct × ℕ → MonopoleFloer.Field Y → ℤ)
        (e : ℕ → ℝ → LogClasses K → ℤ),
        (∀ j, (N j).field.IsStar (N j).width x' (G j) (G₀ j) (Q j)) →
        (∀ j, (Q j).direction = m ∧ Θ (G₀ j) ∧
          ((Q j).opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞)) →
        (∀ᶠ j in atTop, ∀ᶠ r in atTop, (F (φ j)).HasLabelDegrees (Q j)
          (fun x : E.spinGenerators s => x.1.1) (fun x => (G j x).field) ε₁ r K (D j r)) →
        (∃ Ref, HasDegrees (fun j => F (φ j)) m K (range fun x : E.spinGenerators s => x.1.1) Ref
          D e) →
        ∃ᶠ j in atTop, ∀ᶠ r in atTop,
          Φ j (N j).width (N j).field (G j) (G₀ j) (Q j) (i j) r (D j r)) →
      ∃ j, HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
        Q.direction = m → Θ G₀ → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ i, ∀ᶠ r in atTop, (∃ D, (F n).HasLabelDegrees Q
            (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r K D) ∧
          ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
            (fun x => (G x).field) ε₁ r K D → Φ j η N G G₀ Q i r D := by
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hgen : Function.Injective fun x : E.spinGenerators s => x.1.1 := fun x y h =>
    Subtype.ext (Subtype.ext h)
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨ε₂, hε₂, huniq⟩ := exists_holds_exists_monopole (s := s) hE hD hz hF hcl ht hv hwind hm
    hm1 hw hA
  obtain ⟨ε₃, hε₃, hdisc⟩ := exists_mem_closure_holds_isDiscStart (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT hL hm hm1
  refine ⟨min ε₂ ε₃, lt_min hε₂ hε₃, fun ε₁ hε₁ hfine K hK hK1 hK2 hKlog I Φ h => ?_⟩
  obtain ⟨hε₁2, hε₁3⟩ := lt_min_iff.1 hε₁
  -- a sequence of fine fields
  have hT : Finite {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} :=
    ((finite_lt_nat ⌈T⌉₊).subset fun k (hk : ((k + 1 : ℕ) : ℝ) < T) =>
      (Nat.lt_succ_self k).trans (Nat.lt_ceil.2 hk)).to_subtype
  have hpage (i : E.spinGenerators s × {k : ℕ // ((k + 1 : ℕ) : ℝ) < T}) :=
    holds_isReference_succ (s := s) hE hD hz hF ht hcl hv hwind hm hm1 hw hA hx' hfine hK hK1 hK2
      i.1 i.2.2
  have : CompactSpace E.SymProduct :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have := ChartedSpace.secondCountable_of_sigmaCompact (Fin (E.genus + 1 - 1) → ℂ) E.SymProduct
  refine exists_holds_of_sequence_closure ((HoldsForFineFields.finite_forall hpage).and
    (huniq ε₁ hε₁2 hfine x' hx')) (J := E.spinGenerators s × E.spinGenerators s × ℤ × ℕ × ℕ)
    (X := C(closedBall (0 : ℂ) 1, E.SymProduct)) (q := fun i v {n _ _ _ _} η N =>
      IsWhitneyDisk (torus fun j => range (E.upper j)) (torus fun j => range (E.lower j)) i.1.1.1
        i.2.1.1.1 v ∧ IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) v ∧
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∃ κ ∈ Icc 0 (ε n),
        (F n).HasReferenceStart Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ K
          (i.1.1.1, i.2.2.2.2) (i.2.1.1.1, i.2.2.2.2 + i.2.2.2.1) i.2.2.1 (squeezedDisc κ v))
    fun φ hφ N hR hN => ?_
  by_contra hnot
  simp only [not_exists, not_forall] at hnot
  choose G G₀ Q hG hQm hmild hs i hnot using hnot
  have hdir (j) (y : Y) : (Q j).direction y ⬝ᵥ (Q j).direction y = 1 := by rw [hQm, hm1]
  have hthin := hφ.tendsto_atTop.eventually (hF.eventually_isThin hD.lt)
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  have hU (j) := (hR j).2 (G j) (G₀ j) (Q j) (hG j) (hQm j) (hs j)
  -- the degrees of the pairs near the generators
  have hdeg : ∀ᶠ j in atTop, ∀ᶠ r in atTop, ∃ D, (F (φ j)).HasLabelDegrees (Q j)
      (fun x : E.spinGenerators s => x.1.1) (fun x => (G j x).field) ε₁ r K D := by
    filter_upwards [hthin] with j hj
    filter_upwards [hU j] with r hr
    refine hj.exists_hasLabelDegrees hK0 (hdir j) (fun γ hγ hlog x k hx hk =>
      (F (φ j)).hasDegree_gaugeField hK1 hKlog hγ hlog hx hk) hgen
        fun x k hk z z' hz hz' hzn hzn' => ?_
    rw [hQm] at hz hz'
    obtain ⟨z₀, -, -, h⟩ := hr x k hk
    exact SliceDatum.exists_gaugeField_eq (D := (Q j).opposite.datum r) h hz
      hzn.choose_spec.1.toIsStationary hz' hzn'.choose_spec.1.toIsStationary
  -- numbers without the property, if there are any
  let R (j : ℕ) (r : ℝ) D := (F (φ j)).HasLabelDegrees (Q j)
    (fun x : E.spinGenerators s => x.1.1) (fun x => (G j x).field) ε₁ r K D
  let R' (j : ℕ) (r : ℝ) D := Φ j (N j).width (N j).field (G j) (G₀ j) (Q j) (i j) r D
  obtain ⟨D, hD0⟩ : ∃ D : ℕ → ℝ → _, ∀ j r, (∃ D, R j r D) → R j r (D j r) ∧
      (R' j r (D j r) → ∀ D, R j r D → R' j r D) := by
    have h1 (j : ℕ) (r : ℝ) : ∃ D, (∃ D, R j r D) → R j r D ∧
        (R' j r D → ∀ D, R j r D → R' j r D) := by
      by_cases h : ∃ D, R j r D ∧ ¬ R' j r D
      · obtain ⟨D, h1, h2⟩ := h
        exact ⟨D, fun _ => ⟨h1, fun h => absurd h h2⟩⟩
      · push Not at h
        by_cases h' : ∃ D, R j r D
        exacts [⟨_, fun _ => ⟨h'.choose_spec, fun _ => h⟩⟩, ⟨fun _ _ => 0, fun h => absurd h h'⟩]
    choose D hD using h1
    exact ⟨D, hD⟩
  have hdeg' := hdeg.mono fun j h => h.mono fun r h => (hD0 j r h).1
  obtain ⟨Ref, e, hdegs⟩ := exists_hasDegrees hD hF hφ hm hm1 hfine hK1 hK2 hQm hgT hdeg'
    (fun x k hk => .of_forall fun j => (hR j).1 (x, ⟨k, hk⟩) _ _ _ (hG j) (hQm j) (hs j))
    (hA.tendsto.comp hφ.tendsto_atTop) fun y x u hu μ k l hh hμ hk hl => by
      refine closure_minimal (fun v hv => ?_) isClosed_closure
        (hdisc ε₁ hε₁3 hfine K hK hK1 hK2 hKlog hu hh hμ hk hl)
      refine closure_mono (fun v' hv' => ?_) (hN (y, x, μ, k, l) (hv.2.2.mono fun _ _ _ h =>
        ⟨hv.1, hv.2.1, h⟩))
      obtain ⟨j, hj⟩ := hv'.exists
      exact ⟨hj.1, hj.2.1, hv'.mono fun j h => h.2.2 _ _ _ (hG j) (hQm j) (hs j)⟩
  obtain ⟨j, h1, h2⟩ := ((h φ hφ N G G₀ Q i D e hG (fun j => ⟨hQm j, hmild j, hs j⟩) hdeg'
    ⟨Ref, hdegs⟩).and_eventually hdeg).exists
  exact hnot j (by filter_upwards [h1, h2] with r h1 h2 using ⟨h2, (hD0 j r h2).2 h1⟩)

/-- **Sequences of fine fields with degrees** are enough to test a property of the numbers of the
pairs near the generators. -/
theorem exists_holds_of_hasDegrees : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface,
      IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
        Disjoint K (chartDisc p ε₁)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ {I : Type} (Φ : ℕ → ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
        AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → (E.spinGenerators s → ExactField (-o)) →
          ExactField (-o) → DataPath Y → I → ℝ →
          (E.SymProduct × ℕ → MonopoleFloer.Field Y → ℤ) → Prop),
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ (N : ∀ j, FineField F w A P ν ε δ (φ j))
        (G : ℕ → E.spinGenerators s → ExactField (-o)) (G₀ : ℕ → ExactField (-o))
        (Q : ℕ → DataPath Y) (i : ℕ → I) (D : ℕ → ℝ → E.SymProduct × ℕ → MonopoleFloer.Field Y → ℤ)
        (e : ℕ → ℝ → LogClasses K → ℤ),
        (∀ j, (N j).field.IsStar (N j).width x' (G j) (G₀ j) (Q j)) →
        (∀ j, (Q j).direction = m ∧ (G₀ j).HasMildZeros ∧
          ((Q j).opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞)) →
        (∀ᶠ j in atTop, ∀ᶠ r in atTop, (F (φ j)).HasLabelDegrees (Q j)
          (fun x : E.spinGenerators s => x.1.1) (fun x => (G j x).field) ε₁ r K (D j r)) →
        (∃ Ref, HasDegrees (fun j => F (φ j)) m K (range fun x : E.spinGenerators s => x.1.1) Ref
          D e) →
        ∃ᶠ j in atTop, ∀ᶠ r in atTop,
          Φ j (N j).width (N j).field (G j) (G₀ j) (Q j) (i j) r (D j r)) →
      ∃ j, HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
        Q.direction = m → G₀.HasMildZeros → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ i, ∀ᶠ r in atTop, (∃ D, (F n).HasLabelDegrees Q
            (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r K D) ∧
          ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
            (fun x => (G x).field) ε₁ r K D → Φ j η N G G₀ Q i r D :=
  exists_holds_of_hasDegrees_of hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT hL hm hm1
    fun G => G.HasMildZeros

end SeibergWitten.HeegaardPlug
