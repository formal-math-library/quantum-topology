/-
The signed numbers of triangles are those of nearby complex structures.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.NearbyCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.Proofs.LevelLimit
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteLaws
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.AbsolutePersistence
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.FramedExists
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.MovingDiagrams
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.SignedImages
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleSplice

/-!
# Signed numbers of triangles for nearby complex structures

On a diagram with one basepoint let a regular family over the triangle be given.  For nearby complex
structures of the surface and paths at the vertices near those of the family there are regular
families with the same signed numbers of rigid triangles that avoid the basepoint, for the absolute
signs twisted by characters that correspond.

## Main results

* `RefinedNotions.SignedNaturality.eventually_exists_sign_eq`: over the classes with a triangle the
  absolute orientations of nearby surfaces agree.
* `RefinedNotions.SignedNaturality.exists_nhds_forall_triangles_eq`: the signed numbers.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FurtherTheory.FloerNaturality FarFloer.Signs
open FurtherTheory.TriangleLevels (HasTriangleAntichain)
open FloerAnalysis.Orientation (IsTamedPath)
open FarFloer.Sutured (pushRep)
open FarFloer.ContactIndependence (IsOverTriangle triangleOperator triangleSections triangleTargets
  triangleForms)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {T : ℝ → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {t₀ : ℝ} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' univ t₀ W)
  {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T t₀} (hσ : ∀ x, h t₀ x = σ x) (hWV : W ⊆ Δ.nearDiagonal)
  {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hσ hWV in
/-- **The absolute orientations of nearby surfaces agree** over each class of triangles, at one
representative for the complex structure of the nearby surface. -/
theorem eventually_exists_sign_eq {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (ψ : D.TriClass x y v) :
    ∀ᶠ a in 𝓝 t₀, ∃ (r₀ : StripRep D.d (SymmetricProductSpace D.Surface D.d))
      (b₀ : StripBorder D.d),
      IsOverTriangle r₀ (pullbackFamily (Φ a) fun _ =>
        complexStructure (SymmetricProductSpace (T a) D.d)) ψ ∧
      b₀.IsFraming (triangleOperator r₀ (pullbackFamily (Φ a) fun _ =>
        complexStructure (SymmetricProductSpace (T a) D.d))) (triangleSections D.d)
          (triangleTargets D.d) (triangleForms D.d) ∧
      triangleOrientationSign (triangleSigns D.d)
          ((areCrossing_comp_curve (D := diagramAt hF (mem_univ a))
            (injective_three hij hjl hil)).triple (i := 0) (j := 1) (l := 2) (by decide)
              (by decide)) (Φ a x.1) (Φ a y.1) (Φ a v.1)
          (fun _ => complexStructure (SymmetricProductSpace (T a) D.d)) (pushRep (Φ a) r₀) b₀ =
        triangleOrientationSign (triangleSigns D.d)
          ((areCrossing_comp_curve (D := D) (injective_three hij hjl hil)).triple (i := 0)
            (j := 1) (l := 2) (by decide) (by decide)) x.1 y v
          (pullbackFamily (Φ a) fun _ => complexStructure (SymmetricProductSpace (T a) D.d)) r₀
          b₀ := by
  have H := areMovingFamilies_curve hF hσ hWV (injective_three hij hjl hil)
  obtain ⟨k, R, r, hr, hr'⟩ := exists_isFramedTriangle Δ hij hjl hil
    (H.areCrossing.extendsLocally_triple (i := 0) (j := 1) (l := 2) (by decide) (by decide)) ψ
  have hK := fun a => (dataAt hF (mem_univ a) hWV).isTriangleFamily_complexStructure i j l
  have hsm : ∀ a m c, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ =>
      (diagramAt hF (mem_univ a)).curve m c (Circle.exp θ) := fun a m c =>
    ((diagramAt hF (mem_univ a)).curve_isSmoothEmbedding m c).contMDiff.comp contMDiff_circleExp
  refine H.eventually_triangleOrientationSign_eq (i := 0) (j := 1) (l := 2) (by decide) (by decide)
    ?_ (fun a => isTamedTriangleFamily_of_isTriangleFamily
      ((diagramAt hF (mem_univ a)).isCurveFamily_curve i)
      ((diagramAt hF (mem_univ a)).isCurveFamily_curve j)
      ((diagramAt hF (mem_univ a)).isCurveFamily_curve l) (hsm a i) (hsm a j) (hsm a l) (hK a)) hr
    (hr' (fun _ => complexStructure _) fun _ _ _ _ => rfl)
  filter_upwards [eventually_forall_isTamedTriangleFamily hF hσ i j l] with a ha
  exact ha 1 (fun _ => pullbackPath (Φ a) (complexStructurePath _)) _
    (isTriangleFamilyThrough_pullbackFamily hF (mem_univ a) hWV (hK a))

include hσ hij hjl hil in
/-- **Signed numbers of triangles for nearby complex structures.**  Let the classes of triangles
between the corners have antichains of domains.  For all parameters and paths near those of a
regular family there are regular families with the same signed numbers of triangles that avoid the
basepoint, for characters that correspond. -/
theorem exists_nhds_forall_triangles_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hk : D.k = 1) (m : Fin D.k)
    {L : Fin N → Fin N → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)}
    (hL₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (L i j))
    (hL₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (L j l))
    (hL₂ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (L i l))
    {K₀ : D.FamilyOn} (hK₀ : Δ.IsRegularFamily p L i j l K₀)
    {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
    (hA : HasPositiveIndexOn D (L i j) A) (hB : HasPositiveIndexOn D (L j l) B)
    (hC : HasPositiveIndexOn D (L i l) C) {B' : Set (D.Generator j l)}
    (hanti : ∀ x ∈ A, ∀ y ∈ B', ∀ v ∈ C, HasTriangleAntichain ∅ x y v)
    (hB' : B' ⊆ B := by exact subset_rfl) :
    ∃ O₀ ∈ 𝓝 (L i j), ∃ O₁ ∈ 𝓝 (L j l), ∃ O₂ ∈ 𝓝 (L i l), ∀ᶠ a in 𝓝 t₀,
      ∀ L' : Fin N → Fin N → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d),
        IsNearlySymmetricPathFor SymmetricProductSpace.mk (dataAt hF (mem_univ a) hWV).nearDiagonal
          (dataAt hF (mem_univ a) hWV).metric (L' i j) →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk (dataAt hF (mem_univ a) hWV).nearDiagonal
          (dataAt hF (mem_univ a) hWV).metric (L' j l) →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk (dataAt hF (mem_univ a) hWV).nearDiagonal
          (dataAt hF (mem_univ a) hWV).metric (L' i l) →
        pullbackPath (Φ a) (L' i j) ∈ O₀ → pullbackPath (Φ a) (L' j l) ∈ O₁ →
        pullbackPath (Φ a) (L' i l) ∈ O₂ →
        ∃ K, (dataAt hF (mem_univ a) hWV).IsRegularFamily p L' i j l K ∧
          ∀ (χ : ClassCharacter D.Surface D.d) (χ' : ClassCharacter (T a) D.d), ∀ x ∈ A, ∀ y ∈ B',
            ∀ v ∈ C, ∀ (x' : (diagramAt hF (mem_univ a)).Generator i j)
            (y' : (diagramAt hF (mem_univ a)).Generator j l)
            (v' : (diagramAt hF (mem_univ a)).Generator i l) (hx : Φ a x.1 = x'.1)
            (hy : Φ a y.1 = y'.1) (hv : Φ a v.1 = v'.1),
            (∀ ψ : D.TriClass x y v, χ'.triangle (x := x') (y := y') (v := v')
              (triangleImage (Φ a).toHomeomorph (image_torus_curve hF (mem_univ a) hWV i)
                (image_torus_curve hF (mem_univ a) hWV j) (image_torus_curve hF (mem_univ a) hWV l)
                hx hy hv ψ) = χ.triangle ψ) →
            ((absoluteRule (T a) D.d).twist χ').triangles (D := diagramAt hF (mem_univ a)) m K x' y'
                v' =
              ((absoluteRule D.Surface D.d).twist χ).triangles m K₀ x y v := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hC₀ := areCrossing_comp_curve (D := D) (injective_three hij hjl hil)
  obtain ⟨hreg, R, hR, hfam⟩ := id hK₀
  have hK₀' := FloerTheory.InfinityPrime.mem_tamedFamilies Δ hK₀
  obtain ⟨M, hM⟩ := FurtherProofs.FloerNaturality.exists_bound_of_hasTriangleAntichain Δ hk m hij
    hjl hil hanti 0
  -- the absolute orientations of the triangles
  obtain ⟨o, ho⟩ := FloerTheory.InfinityPrime.exists_triangleOrientation_sign
    (hC₀.extendsLocally_triple (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    (isSignSystem_stripSigns D.d) (isNormalised_stripSigns D.d)
    (isTriangleSignSystem_triangleSigns D.d) (P₁ := {J | IsTamedPath _ _ J})
    (P₂ := {J | IsTamedPath _ _ J}) (P₃ := {J | IsTamedPath _ _ J}) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) (isTamedPath_of_isPath (A := Δ.pairData i j hij) hL₀) (L j l) (L i l)
  obtain ⟨O, hO, O', hO', hgen⟩ := FurtherTheory.FloerNaturality.exists_nhds_forall_generic hF hWV
    i j l hR (J₀ := ![L i j, L j l, L i l])
    (fun k => (isNearlySymmetricThrough_base_iff hF hσ).2 (by
      fin_cases k
      exacts [hL₀, hL₁, hL₂])) (isTriangleFamilyThrough_base hF hσ hfam)
    (Z := fun K => ∀ x ∈ A, ∀ y ∈ B', ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ∈ ({0} : Set ℤ), IsTriangleMultiplicity (D.w m) ψ n) →
      ∃ e, BijOn e (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ)
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) ∧
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ,
          o.triangleSign K ψ (e u) = o.triangleSign K₀ ψ u) fun hlim =>
      eventually_exists_bijOn (i := i) (j := j) (l := l) (q := D.w m) (Λ := {0}) o hlim hF hσ hWV
        hij hjl hil hp hp' m hA hB hC
        (fun x _ y _ v _ ψ _ u hu μ hμ => ⟨Δ.index_nonneg_of_mem (J := ⟨K₀, hfam⟩) hij hjl hil hL₀
          hL₁ hL₂ (Δ.hasTriangleFredholmIndex hij hjl hil hL₀ hL₁ hL₂ hp hp' R) hμ hreg hu,
          fun _ => hreg _ _ _ ψ u hu⟩) (fun x hx y hy v hv ψ hψ ⟨n, hn, h⟩ =>
          hM x hx y hy v hv ψ hψ ⟨n, (mem_singleton_iff.1 hn).le, h⟩) hB'
  -- finitely many classes of index zero contain triangles of the family
  have hfin : ∀ (x : A) (y : B') (v : C), {ψ : D.TriClass x.1 y.1 v.1 |
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ).Nonempty ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      IsTriangleMultiplicity (D.w m) ψ 0}.Finite := fun x y v => by
    have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
      SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
    obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
      (E := Fin D.d → ℂ)
    refine (Δ.finite_triangleClasses g hij hjl hil hL₀ hL₁ hL₂ hfam x.1 y.1 v.1 M).subset
      fun ψ ⟨hne, h₀, hm⟩ => ⟨fun k n => ?_, hne.to_subtype, hM _ x.2 _ y.2 _ v.2 ψ h₀
        ⟨0, Int.natCast_nonneg 0, hm⟩
        (Δ.multiplicity_nonneg_of_trianglePoint hfam ψ hne.to_subtype)⟩
    obtain rfl := Subsingleton.elim k m
    have hw := D.notMem_circle (Δ.marked_finite_and_off.2 _ (Δ.w_mem k))
    exact ⟨fun h => (existsUnique_isTriangleMultiplicity (hw i) (hw j) (hw l) ψ).unique h hm,
      fun h => h ▸ hm⟩
  have hs := eventually_all.2 fun x : A => eventually_all.2 fun y : B' => eventually_all.2
    fun v : C => (eventually_all_finite (hfin x y v)).2 fun ψ _ =>
      eventually_exists_sign_eq hF hσ hWV hij hjl hil ψ
  refine ⟨O' 0, hO' 0, O' 1, hO' 1, O' 2, hO' 2, ?_⟩
  filter_upwards [hO, hs, eventually_forall_isTamedTriangleFamily hF hσ i j l]
    with a haO has hat L' h₀ h₁ h₂ k₀ k₁ k₂
  obtain ⟨K, hK, hKe⟩ := hgen a haO (mem_univ a) ![L' i j, L' j l, L' i l]
    (fun k => by
      fin_cases k
      exacts [h₀, h₁, h₂]) (fun k => by
      fin_cases k
      exacts [k₀, k₁, k₂]) ((dataAt hF (mem_univ a) hWV).IsRegularFamily p L' i j l) fun R hR => by
      obtain ⟨hex, U, hU, hd, hUP⟩ := (dataAt hF (mem_univ a)
        hWV).holdsForGenericTriangleFamily_hasRegularTriangles hij hjl hil h₀ h₁ h₂ hp hp'
          (fun R _ => (dataAt hF (mem_univ a) hWV).hasTriangleCoefficients hij hjl _ _ _ R)
          (fun R _ => (dataAt hF (mem_univ a) hWV).hasTriangleFredholm hij hjl hil h₀ h₁ h₂ hp hp'
            R) R hR
      exact ⟨hex, U, hU, hd, fun K hK => ⟨hUP K hK, R, hR, K.2⟩⟩
  refine ⟨K, hK, fun χ χ' x hx y hy v hv x' y' v' ex ey ev hχ => ?_⟩
  obtain ⟨R', -, hfam'⟩ := hK.2
  refine triangles_eq_of_bijOn hF hWV (subset_univ (ball t₀ (dist a t₀ + 1)))
    (mem_ball.2 (lt_add_one _)) hC₀ (areCrossing_comp_curve (D := diagramAt hF (mem_univ a))
      (injective_three hij hjl hil)) o ho hk m hij hjl hil hat (Q := ![L' i j, L' j l, L' i l])
    (fun k => by
      fin_cases k
      exacts [h₀, h₁, h₂]) hfam' hK₀' ex ey ev
    (fun ψ h₀ hm => hKe x hx y hy v hv ψ h₀ ⟨0, rfl, hm⟩) (fun ψ hne h₀ hm => ?_) hχ
  obtain ⟨r₀, b₀, e₁, e₂, e₃⟩ := has ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩ ψ ⟨hne, h₀, hm⟩
  exact ⟨r₀, b₀, e₁, e₂, ex ▸ ey ▸ ev ▸ e₃⟩

end RefinedNotions.SignedNaturality
