/-
Triangles followed by strips, with the signs that depend on the circles alone.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.ChangedPaths.Proofs.PathStrips
import Canon.Lemmas.RefinedNotions.SignedNaturality.CornerStrips.Proofs.SignedSplice
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleMaps

/-!
# Triangles followed by strips, with absolute signs

With the absolute orientations of discs and triangles, which depend on the parametrised circles
alone, the triangles of a regular family are followed by the strips of a regular family of paths at
the top vertex.  The numbers of those that avoid the basepoint are numbers of triangles with the
other path at this vertex.

## Main results

* `RefinedNotions.memberSign_congr`: the sign of a strip depends on the signs over its class.
* `RefinedNotions.SignedNaturality.exists_isRegularFamily_top`: the other path at the top vertex.
-/

open Set HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs
open FloerTheory.TriangleLevels (triangleWeightCount)
open FloerAnalysis.FlavourLevels
open FloerAnalysis.Orientation (IsTamedPath complexPath HasFamilySign)
open FurtherTheory.FloerNaturality (IsLowRegularJoining injective_three)
open FurtherProofs.FloerNaturality (IsProductSetting hasPositiveIndexOn_of_isLowRegular
  isLowRegular_of_isRegularPath)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

/-- Systems that give the complex structure the same signs over a class give its strips the same
signs. -/
theorem memberSign_congr {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
    {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
    {o' : CoherentOrientation 𝒥' Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    (h : ∀ r : StripRep d X, r.IsOver φ → ∀ b, o.sign φ (complexPath d X) r b =
      o'.sign φ (complexPath d X) r b)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    memberSign o K φ u = memberSign o' K φ u := by
  classical
  unfold memberSign
  split_ifs with hz
  · exact congrArg (fun P : ℤ → Prop => if h : ∃ ε, P ε then h.choose else 0)
      (funext fun ε => by simp only [HasFamilySign, h _ hz.choose_spec.isOver])
  · rfl

namespace SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {Δ : MultiAnalyticData D} {i j l : Fin N}

/-- **The other path at the top vertex.**  The triangles of a regular family that avoid the
basepoint, followed by the strips of a regular family of paths at the top vertex, count the
triangles of another regular family. -/
theorem exists_isRegularFamily_top {J J' : Fin N → Fin N → D.PathOn}
    {f₁ f₂ f₃ : Flavour} {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)} (H : IsProductSetting D m f₁ f₂ f₃ S₁ S₂ S₃)
    (h₁ : Δ.IsRegularPath 3 i j H.ne.1 (J i j)) (h₂ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    {K : ℝ → D.PathOn} {T : ℝ}
    (h : IsLowRegularJoining (Δ.pairData i l H.ne.2.2) 3 S₃ K (J i l) (J' i l) T)
    (eij : J' i j = J i j) (ejl : J' j l = J j l) {F : D.FamilyOn}
    (hF : Δ.IsRegularFamily 3 J i j l F) (χ : ClassCharacter D.Surface D.d) :
    ∃ F', Δ.IsRegularFamily 3 J' i j l F' ∧ ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ v ∈ S₃,
      ((absoluteRule _ _).twist χ).triangles m F' x y v =
        ∑ᶠ v', ((absoluteRule _ _).twist χ).triangles m F x y v' * strips χ K (D.w m) v' v := by
  obtain ⟨hij, hjl, hil⟩ := id H.ne
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hC := areCrossing_comp_curve (D := D) (injective_three hij hjl hil)
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have hR := hC.extendsLocally_triple h01 h12
  have hP : IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (J i j) :=
    isTamedPath_of_isPath (A := Δ.pairData i j hij) h₁.path
  obtain ⟨τ, hτ⟩ := FloerTheory.InfinityPrime.exists_triangleOrientation_sign hR
    (isSignSystem_stripSigns D.d) (isNormalised_stripSigns D.d)
    (isTriangleSignSystem_triangleSigns D.d) (P₁ := {P | IsTamedPath _ _ P})
    (P₂ := {P | IsTamedPath _ _ P}) (P₃ := {P | IsTamedPath _ _ P}) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) hP (J j l) (J i l)
  obtain ⟨τ', hτ'⟩ := FloerTheory.InfinityPrime.exists_triangleOrientation_sign hR
    (isSignSystem_stripSigns D.d) (isNormalised_stripSigns D.d)
    (isTriangleSignSystem_triangleSigns D.d) (P₁ := {P | IsTamedPath _ _ P})
    (P₂ := {P | IsTamedPath _ _ P}) (P₃ := {P | IsTamedPath _ _ P}) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) (eij ▸ hP) (J' j l) (J' i l)
  -- the numbers of triangles in terms of the two systems
  have e : ∀ {𝒥 : Fin N → Fin N → D.PathOn} {P₁ P₂ P₃ : D.PathOn} {L : D.FamilyOn}
      (o : TriangleOrientation (orientationOfSigns (isSignSystem_stripSigns D.d)
          (isNormalised_stripSigns D.d) hR.1 fun P (hP : P ∈ {P | IsTamedPath _ _ P}) => hP)
        (orientationOfSigns (isSignSystem_stripSigns D.d) (isNormalised_stripSigns D.d) hR.2.1
          fun P (hP : P ∈ {P | IsTamedPath _ _ P}) => hP)
        (orientationOfSigns (isSignSystem_stripSigns D.d) (isNormalised_stripSigns D.d) hR.2.2
          fun P (hP : P ∈ {P | IsTamedPath _ _ P}) => hP) P₁ P₂ P₃
        {K | IsTamedTriangleFamily _ _ _ K} ∅)
      (_ : ∀ ⦃x : D.Generator i j⦄ ⦃y : D.Generator j l⦄ ⦃v : D.Generator i l⦄
        (ψ : D.TriClass x y v) K r b, o.sign ψ K r b =
          triangleOrientationSign (triangleSigns D.d) (hC.triple h01 h12) x.1 y v K r b)
      (_ : Δ.IsRegularFamily 3 𝒥 i j l L) (x : D.Generator i j) (y : D.Generator j l)
      (v : D.Generator i l), ((absoluteRule _ _).twist χ).triangles m L x y v =
        triangleWeightCount (K := L) (fun x y v t => χ.triangle (x := x) (y := y) (v := v) t.1.1 *
          o.triangleSign L t.1.1 t.2.1) (D.w m) x y v 0 := fun o ho hL x y v =>
    have hL' := FloerTheory.InfinityPrime.mem_tamedFamilies Δ hL
    finsum_congr fun t => congrArg (_ * ·)
      (absoluteRule_triangle hC h01 h12 o hP hL' hL' t.1 fun r β => ho _ _ r β)
  obtain ⟨F', hF', hc⟩ := exists_isRegularFamily_splice (m := m) (isSignSystem_stripSigns D.d)
    (isNormalised_stripSigns D.d) (isTriangleSignSystem_triangleSigns D.d) hR hτ hτ' eij ejl hij hjl
    hil H.one hp hp' χ hF h₁.path h₂.path h
    (hasPositiveIndexOn_of_isLowRegular hp hp' hij h₁.path H.fst.closed
      (isLowRegular_of_isRegularPath h₁ S₁))
    (hasPositiveIndexOn_of_isLowRegular hp hp' hjl h₂.path H.snd.closed
      (isLowRegular_of_isRegularPath h₂ S₂)) H.top.closed H.triangles 0
  have hc' := isSmoothFamily_and_crosses D hil
  have es : ∀ v' v : D.Generator i l, strips χ K (D.w m) v' v = DiscLevels.weightCount
      (fun _ _ t => t.1.1) (fun v' v (t : Strip (D.curve i) (D.curve l) K v' v) => χ.disc t.1.1 *
        memberSign (a := v') (b := v) (orientationOfSigns (isSignSystem_stripSigns D.d)
          (isNormalised_stripSigns D.d) hR.2.2
            fun P (hP : P ∈ {P | IsTamedPath _ _ P}) => hP) K t.1.1 t.2.1) (D.w m) v' v 0 :=
    fun v' v => (dif_pos hc').trans (finsum_congr fun t => congrArg (_ * ·)
      (memberSign_congr (fun r hr b => sign_discOrientation _ _ _ (hC.frame 0) (hC.frame 2)
        ⟨2, h01.trans h12, rfl⟩ ⟨0, h01.trans h12, rfl⟩ hr
        (isTamedPath_complexPath (D.pair i l hil)) b) K t.1.2.1))
  refine ⟨F', hF', fun x hx y hy v hv => (e τ' hτ' hF' x y v).trans
    ((hc ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩ 0 le_rfl).trans ?_)⟩
  simp only [e τ hτ hF, es]
  refine convolve_coe_zero (c := fun (x : S₁) v' => triangleWeightCount (K := F)
      (fun x y v t => χ.triangle (x := x) (y := y) (v := v) t.1.1 *
        τ.triangleSign F t.1.1 t.2.1) (D.w m) x.1 y v')
    (d := fun v' (v : S₃) => DiscLevels.weightCount (fun _ _ t => t.1.1)
      (fun v' v (t : Strip (D.curve i) (D.curve l) K v' v) => χ.disc t.1.1 *
        memberSign (a := v') (b := v) (orientationOfSigns (isSignSystem_stripSigns D.d)
          (isNormalised_stripSigns D.d) hR.2.2
            fun P (hP : P ∈ {P | IsTamedPath _ _ P}) => hP) K t.1.1 t.2.1) (D.w m) v' v.1)
    fun v' hv' => ?_
  obtain ⟨t⟩ := DiscLevels.nonempty_of_weightCount_ne_zero (right_ne_zero_of_mul hv')
  exact (H.top.closed _ _ ⟨t.1.1.1⟩).2 hv

end SignedNaturality

end RefinedNotions
