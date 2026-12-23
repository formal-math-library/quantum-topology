/-
The official numbers of strips between two paths of a vertex, with absolute signs.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.GenericNeck
import Canon.Lemmas.FloerTheory.TriangleSystems.StripFamilies
import Canon.Lemmas.RefinedNotions.SignedNaturality.ChangedPaths.Strips
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnComplexes
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StripSigns

/-!
# Numbers of strips of a vertex

A regular family over the strip from the path of a vertex to another generic path joins them by
paths of the data.  For a system of orientations with the absolute signs its strips have these
signs, up to the signs of the generators.

## Main results

* `RefinedNotions.SignedNaturality.signedStripCount_congr`: the number depends on the family over the
  strip.
* `RefinedNotions.SignedNaturality.IsAbsolute.exists_isLowRegularJoining_of_isLowRegular`: the numbers
  of strips that start at a path with regular discs.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FarFloer.ContactIndependence (signedStripCount)
open FloerAnalysis.Continuation (IsRegularMember)
open FloerAnalysis.Degeneration (familyPoints)
open FurtherProofs.ContactClass (hasStripSign_memberSign signedStripCount_eq_finsum)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **The signed number of strips** depends only on the family over the strip. -/
theorem signedStripCount_congr {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))} {z : S}
    {o : CoherentOrientation 𝒥 (torus a) (torus b)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {K K' : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K s t = K' s t) (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K)
    (hK' : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K') (x y : ↥(torus a ∩ torus b)) (n : ℤ) :
    signedStripCount z o J K T x y n = signedStripCount z o J K' T x y n := by
  classical
  refine finsum_congr fun φ => if_congr Iff.rfl ?_ rfl
  rw [continuationModuli_congr h]
  refine finsum_congr fun u => finsum_congr fun _ => ?_
  refine congrArg (fun A : Set ℤ => ∑ᶠ ε ∈ A, ε) (ext fun ε => ?_)
  exact FloerTheory.TriangleSystems.hasStripSign_iff_of_eqOn isOpen_univ (fun _ => mem_univ _)
    (fun s hs t q _ => congrFun (h s hs t) q) hK hK' ε

variable {X : BasedThreeManifold} {s : X.SpinClass} {n : FloerVertex X .hat s}
  {o : n.diagram.Orientations}
  {χ : ClassCharacter n.diagram.Surface (n.diagram.genus + 1 - 1)} {ε : n.diagram.Generator → ℤˣ}
  [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The strips of a vertex** that start at any path whose discs of low index are regular.  A
regular family over the strip joins the paths, and its strips have the absolute signs. -/
theorem IsAbsolute.exists_isLowRegularJoining_of_isLowRegular
    (h : IsAbsolute o χ (n.diagram.spinGenerators s) ε) (hd : 0 < n.diagram.genus + 1 - 1)
    {J₀ J : n.diagram.StructurePath} (hJ₀ : (AnalyticBridge.data n.diagram hd).IsPath J₀)
    (hlow : IsLowRegular (D := AnalyticBridge.pointed n.diagram hd) 3 (n.diagram.spinGenerators s)
      J₀) (hJ : J ∈ GenericPaths n.diagram) {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct}
    (hK : IsStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.marked
      n.diagram.nearDiagonal n.diagram.metric univ J₀ J T K)
    (hreg : IsRegularStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) K) :
    ∃ N : ℝ → n.diagram.StructurePath,
      (∀ S, IsLowRegular (D := AnalyticBridge.pointed n.diagram hd) 3 S J₀ →
        IsLowRegularJoining (AnalyticBridge.data n.diagram hd) 3 S N J₀ J (|T| + 1)) ∧
        ∀ x y : n.diagram.spinGenerators s,
          signedStripCount n.diagram.basepoint o J₀ K T x.1 y.1 0 = (ε x.1 * ε y.1 : ℤˣ) *
            strips (a := n.diagram.lower) (b := n.diagram.upper) χ N n.diagram.basepoint x.1
              y.1 := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨N, hjoin, hN, hNK⟩ :=
    exists_isPathJoining_abs_of_isStripFamily (AnalyticBridge.data n.diagram hd) hK
  have hKN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K s t = (fun s t => N t s) s t := fun s hs t =>
    (hNK s hs t).symm
  have hm : ∀ (x y : n.diagram.Generator) (φ : WhitneyClass _ _ x.1 y.1),
      ∀ u ∈ familyPoints (D := AnalyticBridge.pointed n.diagram hd) N x y φ,
        IsRegularMember 3 N (torus (range ∘ n.diagram.lower)) (torus (range ∘ n.diagram.upper)) x.1
          y.1 u := fun x y φ u hu =>
    IsTransverseStrip.isRegularMember (AnalyticBridge.data n.diagram hd) hp hp' hjoin hN hu
      (IsTransverseStrip.congr (hreg.1 x.1 x.2 y.1 y.2 φ u
        ((continuationModuli_congr hKN φ).symm ▸ hu)) hKN)
  have H : ∀ S, IsLowRegular (D := AnalyticBridge.pointed n.diagram hd) 3 S J₀ →
      IsLowRegularJoining (AnalyticBridge.data n.diagram hd) 3 S N J₀ J (|T| + 1) :=
    fun S hS => ⟨hjoin, hN, hS, Placement.isLowRegular_of_mem_genericPaths hd hJ S,
      fun x _ y _ φ _ _ _ u hu _ => hm x y φ u hu⟩
  have hstrip : IsStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.marked
      n.diagram.nearDiagonal n.diagram.metric univ J₀ J T fun s t => N t s :=
    ⟨hjoin.isAlmostComplexFamily, fun s hs t => by
      rw [← hKN s hs t]
      exact hK.2 s hs t⟩
  refine ⟨N, H, fun x y => ?_⟩
  have hfin := ((H _ hlow).mapInputs rfl (0 : Fin 1) hp hp'
    (isClassClosed_spinGenerators hd s)
    (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd n.isAdmissible)).finite x.1 x.2
      y.1 y.2 0
  have : Finite (DiscLevels.Counted (fun a b (t : Degeneration.Point
      (familyPoints (D := AnalyticBridge.pointed n.diagram hd) N) a b) => t.1.1)
        n.diagram.basepoint x.1 y.1 0) :=
    @Finite.of_surjective _ _ hfin (fun t => ⟨⟨t.1.1, ⟨t.1.2.1, t.1.2.2.1⟩⟩, t.2⟩)
      fun t => ⟨⟨⟨t.1.1, ⟨t.1.2.1, t.1.2.2, x.2⟩⟩, t.2⟩, rfl⟩
  refine (signedStripCount_congr hKN hK.1 hjoin.isAlmostComplexFamily x.1 y.1 0).trans ?_
  refine (signedStripCount_eq_finsum hd hstrip (fun t => hasStripSign_memberSign hd hJ₀
    hjoin hN hstrip t (hm _ _ _ _ t.2.2) fun r b hr hb =>
      h x.1 x.2 y.1 y.2 t.1.1 J₀ hJ₀ r b hr hb) 0).trans ?_
  refine Eq.trans ?_ (congrArg (_ * ·) (dif_pos (isSmoothFamily_diagram n.diagram)).symm)
  refine Eq.trans (finsum_congr fun t => ?_) (mul_finsum _ _).symm
  rw [Units.val_mul, mul_assoc]

end RefinedNotions.SignedNaturality
