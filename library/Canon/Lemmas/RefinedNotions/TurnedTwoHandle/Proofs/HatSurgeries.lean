/-
Two exchanges of handlebodies in a row, in flavours without negative levels.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.DoubleSurgeries

/-!
# Two exchanges in a row

Let three upper handlebodies be exchanged one after the other, such that each circle of the second
one belongs to the first or to the third one.  When the product of the top generators is a top
generator, the triangle maps compose.  In a flavour without negative levels this needs only an
admissible multi-diagram, and no condition on the lower circles.

## Main results

* `RefinedNotions.comp_upper_of_isClassClosed`: two changes of the upper circles;
* `RefinedNotions.haveComposites_of_isDoubleExchangeSystem`: the same on all marked surfaces.
-/

open Set Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality Bruschlinsky
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour}
  {i j l o : Fin N} {hij : i ≠ j} {hil : i ≠ l} {hio : i ≠ o} {hjl : j ≠ l} {hlo : l ≠ o}
  {hjo : j ≠ o}

/-- **Composites of two changes of the upper circles** of an admissible multi-diagram whose top
generators have a top generator as their product, for sets of generators that the triangles
respect. -/
theorem comp_upper_of_isClassClosed {Δ : MultiAnalyticData D} (hf : (-1 : ℤ) ∉ f.levels)
    (hk : D.k = 1) (hD : D.IsAdmissible) {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator i l)}
    {S₃ : Set (D.Generator i o)} (h₁ : IsClassClosed (D.pair i j hij) S₁)
    (h₂ : IsClassClosed (D.pair i l hil) S₂) (h₃ : IsClassClosed (D.pair i o hio) S₃)
    (H : IsProductSetting D m .minus .minus .minus (torsionGenerators D m j l)
      (torsionGenerators D m l o) (torsionGenerators D m j o))
    (htors : ∀ y ∈ torsionGenerators D m j l, ∀ z ∈ torsionGenerators D m l o, ∀ q,
      Nonempty (D.TriClass y z q) → q ∈ torsionGenerators D m j o)
    (hmem : ∀ x ∈ S₁, ∀ p, ∀ v ∈ S₃, ∀ y ∈ torsionGenerators D m j l,
      ∀ z ∈ torsionGenerators D m l o, Nonempty (D.TriClass x y p) → Nonempty (D.TriClass p z v) →
        p ∈ S₂) (hunit : HasTopImage Δ m hjl hlo hjo) {P R V : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₂ × f.levels →₀ ZMod 2)}
    {φ' : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    {φ'' : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ m f hlo R V φ')
    (hφ'' : IsUpperMap Δ m f hjo P V φ'') : AreHomotopicAt m P V (φ' ∘ₗ φ) φ'' :=
  comp_upper_of_homotopic (isProductSetting_of_isClassClosed hk hD m hjl h₁ h₂ hf)
    (isProductSetting_of_isClassClosed hk hD m hlo h₂ h₃ hf) H
    (isProductSetting_of_isClassClosed hk hD m hjo h₁ h₃ hf) htors hmem
    (fun hJ ht hu => areHomotopicCoefficients_right_of_isAdmissible hJ hk hD hf h₁ h₃ H htors ht hu)
    hunit hP hR hV hφ hφ' hφ''

/-- **Triangle maps of two exchanges in a row** compose when the product of the top generators is a
top generator. -/
theorem haveComposites_of_isDoubleExchangeSystem (hf : (-1 : ℤ) ∉ f.levels) (hk : D.k = 1)
    (hD : D.IsAdmissible) {F : BasedSurface} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (hd : F.IsReadOn (D.w m) d) {X Y Z : Body F} {g : ℕ} {x y z : Fin g → SimpleClosedCurve (𝓡 2) F}
    (h : IsDoubleExchangeSystem Z X Y Z x y z) (hX : X.IsReadBy d (D.curve j))
    (hY : Y.IsReadBy d (D.curve l)) (hZ : Z.IsReadBy d (D.curve o)) {S₁ : Set (D.Generator i j)}
    {S₂ : Set (D.Generator i l)} {S₃ : Set (D.Generator i o)}
    (h₁ : IsClassClosed (D.pair i j hij) S₁) (h₂ : IsClassClosed (D.pair i l hil) S₂)
    (h₃ : IsClassClosed (D.pair i o hio) S₃)
    (hmem : ∀ x ∈ S₁, ∀ p, ∀ v ∈ S₃, ∀ y ∈ torsionGenerators D m j l,
      ∀ z ∈ torsionGenerators D m l o, Nonempty (D.TriClass x y p) → Nonempty (D.TriClass p z v) →
        p ∈ S₂) {S : MarkedSurface D.Surface} {Δ : MultiAnalyticData D}
    (hunit : HasTopImage (markedMultiData S Δ) m hjl hlo hjo) :
    HaveComposites hij hil hio hjl hlo hjo m f S₁ S₂ S₃ S Δ := by
  have hX' := hX.marked S
  have hY' := hY.marked S
  have hZ' := hZ.marked S
  have hD' := isAdmissible_marked hD S
  refine fun P R V φ φ' φ'' hP hR hV hφ hφ' hφ'' =>
    comp_upper_of_isClassClosed (D := markedMulti D S) hf hk hD' (isClassClosed_markedPoint S h₁)
      (isClassClosed_markedPoint S h₂) (isClassClosed_markedPoint S h₃)
      (h.isProductSetting (D := markedMulti D S) hk (hd.marked S) hX' hY' hZ' hD' hjl hlo hjo)
      (fun y hy z hz q ⟨ψ⟩ => mem_torsionGenerators_last (D := markedMulti D S) hk hjl hlo hjo hy hz
        ψ (h.familySpan_le (D := markedMulti D S) hk (hd.marked S) hX' hY' hZ').2)
      ?_ hunit hP hR hV hφ hφ' hφ''
  rintro _ ⟨x, hx, rfl⟩ p _ ⟨v, hv, rfl⟩ y hy z hz ⟨ψ⟩ ⟨ψ'⟩
  obtain ⟨p, rfl⟩ := (markedPoint D S i l).surjective p
  rw [← image_markedPoint_torsionGenerators m hjl S] at hy
  rw [← image_markedPoint_torsionGenerators m hlo S] at hz
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨z, hz, rfl⟩ := hz
  exact mem_image_of_mem _ (hmem x hx p v hv y hy z hz (nonempty_triangleClass_of_marked S ψ)
    (nonempty_triangleClass_of_marked S ψ'))

end RefinedNotions

end
