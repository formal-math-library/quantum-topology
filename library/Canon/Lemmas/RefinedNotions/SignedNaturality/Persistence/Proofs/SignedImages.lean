/-
The signed numbers of triangles on a nearby surface at one parameter.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.CorrespondingCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.ImageTriangles

/-!
# Signed numbers of triangles on a nearby surface

Let the triangles of a family on a nearby surface, carried back, correspond to those of a family on
the surface of the data, with the same signs.  Where the absolute orientations of the two surfaces
agree at one representative over each class, the signed numbers of triangles that avoid the
basepoint are equal.

## Main results

* `RefinedNotions.SignedNaturality.triangles_eq_of_bijOn`: the signed numbers.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.ModuliTransport
open FloerAnalysis
open FurtherTheory.FloerNaturality FarFloer.Signs
open FloerAnalysis.Orientation (IsTamedPath)
open FarFloer.Sutured (pushRep)
open FarFloer.ContactIndependence (IsOverTriangle TriangleOrientation triangleOperator
  triangleSections triangleTargets triangleForms)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ a : P} {r : ℝ} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (hWV : W ⊆ Δ.nearDiagonal)
  (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r) {i j l : Fin N}
  (hC : AreCrossing fun k => D.curve (![i, j, l] k))
  (hC' : AreCrossing fun k => (diagramAt hF (hr ha)).curve (![i, j, l] k))
  {𝒥₁ 𝒥₂ 𝒥₃ : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {o₁ : CoherentOrientation 𝒥₁ (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {o₂ : CoherentOrientation 𝒥₂ (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {o₃ : CoherentOrientation 𝒥₃ (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {J₁ J₂ J₃ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {G : Set (D.Generator i j)}
  (o : TriangleOrientation o₁ o₂ o₃ J₁ J₂ J₃ {K | IsTamedTriangleFamily
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K} G)
  (ho : ∀ ⦃x : D.Generator i j⦄ ⦃y : D.Generator j l⦄ ⦃v : D.Generator i l⦄ (ψ : D.TriClass x y v)
    K q b, o.sign ψ K q b = triangleOrientationSign (triangleSigns D.d)
      (hC.triple (i := 0) (j := 1) (l := 2) (by decide) (by decide)) x.1 y v K q b)

include ho in
/-- **The signed numbers of triangles on a nearby surface.** -/
theorem triangles_eq_of_bijOn (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l)
    (ht : ∀ (R : ℝ) (J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d))
      (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) R K →
        IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) K)
    {Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d)}
    (hQ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (dataAt hF (hr ha) hWV).nearDiagonal (dataAt hF (hr ha) hWV).metric (Q k)) {R : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d)}
    (hK : IsTriangleFamily (range ∘ (diagramAt hF (hr ha)).curve i)
      (range ∘ (diagramAt hF (hr ha)).curve j) (range ∘ (diagramAt hF (hr ha)).curve l)
      (dataAt hF (hr ha) hWV).marked (dataAt hF (hr ha) hWV).nearDiagonal
      (dataAt hF (hr ha) hWV).metric (Q 0) (Q 1) (Q 2) R K)
    {K₀ : D.FamilyOn} (hK₀ : IsTamedTriangleFamily (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K₀)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {x' : (diagramAt hF (hr ha)).Generator i j} {y' : (diagramAt hF (hr ha)).Generator j l}
    {v' : (diagramAt hF (hr ha)).Generator i l} (hx : Φ a x.1 = x'.1) (hy : Φ a y.1 = y'.1)
    (hv : Φ a v.1 = v'.1)
    (he : ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      IsTriangleMultiplicity (D.w m) ψ 0 →
      ∃ e, BijOn e (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ)
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (pullbackFamily (Φ a) K) ψ) ∧
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ,
          o.triangleSign (pullbackFamily (Φ a) K) ψ (e u) = o.triangleSign K₀ ψ u)
    (hs : ∀ ψ : D.TriClass x y v, (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ).Nonempty →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      IsTriangleMultiplicity (D.w m) ψ 0 →
      ∃ (r₀ : StripRep D.d (SymmetricProductSpace D.Surface D.d)) (b₀ : StripBorder D.d),
        IsOverTriangle r₀ (pullbackFamily (Φ a) fun _ =>
          complexStructure (SymmetricProductSpace (T a) D.d)) ψ ∧
        b₀.IsFraming (triangleOperator r₀ (pullbackFamily (Φ a) fun _ =>
          complexStructure (SymmetricProductSpace (T a) D.d))) (triangleSections D.d)
            (triangleTargets D.d) (triangleForms D.d) ∧
        triangleOrientationSign (triangleSigns D.d)
            (hC'.triple (i := 0) (j := 1) (l := 2) (by decide) (by decide)) x'.1 y' v'
            (fun _ => complexStructure (SymmetricProductSpace (T a) D.d)) (pushRep (Φ a) r₀) b₀ =
          triangleOrientationSign (triangleSigns D.d)
            (hC.triple (i := 0) (j := 1) (l := 2) (by decide) (by decide)) x.1 y v
            (pullbackFamily (Φ a) fun _ => complexStructure (SymmetricProductSpace (T a) D.d)) r₀
            b₀)
    {χ : ClassCharacter D.Surface D.d} {χ' : ClassCharacter (T a) D.d}
    (hχ : ∀ ψ : D.TriClass x y v, χ'.triangle (x := x') (y := y') (v := v')
      (triangleImage (Φ a).toHomeomorph (image_torus_curve hF (hr ha) hWV i)
        (image_torus_curve hF (hr ha) hWV j) (image_torus_curve hF (hr ha) hWV l) hx hy hv ψ) =
      χ.triangle ψ) :
    ((absoluteRule (T a) D.d).twist χ').triangles (D := diagramAt hF (hr ha)) m K x' y' v' =
      ((absoluteRule D.Surface D.d).twist χ).triangles m K₀ x y v := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ triangleStrip :=
    ⟨⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, fun h => by simp at h⟩
  have hsm : ∀ m c, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ =>
      (diagramAt hF (hr ha)).curve m c (Circle.exp θ) := fun m c =>
    ((diagramAt hF (hr ha)).curve_isSmoothEmbedding m c).contMDiff.comp contMDiff_circleExp
  have hK' := isTamedTriangleFamily_of_isTriangleFamily
    ((diagramAt hF (hr ha)).isCurveFamily_curve i) ((diagramAt hF (hr ha)).isCurveFamily_curve j)
    ((diagramAt hF (hr ha)).isCurveFamily_curve l) (hsm i) (hsm j) (hsm l) hK
  have hJ := hK₀.isTamedPath_comp (γ := fun _ => (1, 0)) contDiffOn_const
    (fun _ _ => hp) (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _))
  have hJ' := hK'.isTamedPath_comp (γ := fun _ => (1, 0)) contDiffOn_const
    (fun _ _ => hp) (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _))
  obtain ⟨o', ho'⟩ := FloerTheory.InfinityPrime.exists_triangleOrientation_sign
    (hC'.extendsLocally_triple h01 h12) (isSignSystem_stripSigns D.d) (isNormalised_stripSigns D.d)
    (isTriangleSignSystem_triangleSigns D.d) (P₁ := {J | IsTamedPath _ _ J})
    (P₂ := {J | IsTamedPath _ _ J}) (P₃ := {J | IsTamedPath _ _ J}) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) hJ' (Q 1) (Q 2)
  refine levelCount_triangle_eq _ _ (triangleImage (Φ a).toHomeomorph
    (image_torus_curve hF (hr ha) hWV i) (image_torus_curve hF (hr ha) hWV j)
    (image_torus_curve hF (hr ha) hWV l) hx hy hv) (fun ψ _ =>
      ⟨isTriangleIndex_triangleImage_iff hF hWV hr ha hx hy hv ψ hk hij hjl hil 0,
        isTriangleMultiplicity_triangleImage_iff hF hWV hr ha hx hy hv ψ
          (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) 0⟩) fun ψ h₀ h₁ hm => ?_
  obtain ⟨e, he, hsign⟩ := he ψ h₀ hm
  refine ⟨ContinuousMap.comp ((Φ a).toHomeomorph : C(SymmetricProductSpace D.Surface D.d,
    SymmetricProductSpace (T a) D.d)) ∘ e, (bijOn_comp_triangleModuli _ _ _
      (fun z => intertwines_pullbackPath (Φ a) fun _ => K z) hx hy hv ψ).comp he,
    fun u hu hu' => ?_⟩
  obtain ⟨r₀, b₀, hr₀, hb₀, hs₀⟩ := hs ψ ⟨u, hu⟩ h₀ hm
  have key := triangleSign_pullbackFamily hF (hr ha) hWV o o' hx hy hv hij hjl hil ht hr₀ hb₀
    ((ho' (x := x') (y := y') (v := v') _ _ _ _).trans (hs₀.trans (ho ψ _ _ _).symm)) hQ hK (e u)
  have e₁ := absoluteRule_triangle hC h01 h12 o hJ hK₀ hK₀ (x := x) (y := y) (v := v)
    ⟨⟨ψ, h₀⟩, u, hu⟩ fun q b => ho ψ K₀ q b
  have e₂ := absoluteRule_triangle hC' h01 h12 o' hJ' hK' hK' (x := x') (y := y') (v := v')
    ⟨⟨_, h₁⟩, _, hu'⟩ fun q b => ho' _ K q b
  exact congrArg₂ (fun (ε : ℤˣ) (z : ℤ) => (ε : ℤ) * z) (hχ ψ)
    (e₂.trans (key.trans ((hsign u hu).trans e₁.symm)))

end RefinedNotions.SignedNaturality
