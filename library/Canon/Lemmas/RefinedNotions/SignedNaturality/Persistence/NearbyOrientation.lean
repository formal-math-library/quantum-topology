/-
The signs of triangles on a nearby surface and on the surface of the data.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.FamilyPullback
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Generic
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.JointTaming
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.ComplexRatio
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.PulledSigns

/-!
# Signs of triangles on nearby surfaces

Let the symmetric product of a nearby surface be identified with that of the surface of the data,
and let the triangles of both be oriented.  Where the two orientations agree over one class at one
representative for the complex structure of the nearby surface, each triangle of this class has the
sign of its image, for all families for the data at the nearby surface.

## Main results

* `RefinedNotions.SignedNaturality.image_torus_curve`: the tori correspond.
* `RefinedNotions.SignedNaturality.continuousOn_pullbackFamily`: families are carried back
  continuously.
* `RefinedNotions.SignedNaturality.triangleSign_pullbackFamily`: the signs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.ModuliTransport
open FloerAnalysis hiding triangleStrip
open FurtherTheory.FloerNaturality Supplements.TriangleRatio
open FarFloer.Signs (IsTamedTriangleFamily scalingPath scaledFamily)
open FarFloer.Sutured (pushRep pushRep_pushRep_symm)
open FarFloer.ContactIndependence (IsOverTriangle TriangleOrientation triangleOperator
  triangleSections triangleTargets triangleForms)

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Smooth families over the triangle are carried back continuously. -/
theorem continuousOn_pullbackFamily {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {d : ℕ} (φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d)
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))}
    (h : ∀ K ∈ 𝒦, FarFloer.Signs.IsSmoothTriangleFamily K) :
    ContinuousOn (pullbackFamily φ) 𝒦 := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro K
  exact tendsto_family_of_intertwines (φ := φ) (F' := fun K : 𝒦 => K.1)
    (fun K => contDiffOn_coefficients_family (h K.1 K.2))
    (contDiffOn_coefficients_family (h K.1 K.2))
    (fun K z => intertwines_pullbackPath φ fun _ => K.1 z)
    (fun z => intertwines_pullbackPath φ fun _ => K.1 z) continuous_subtype_val.continuousAt

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ a : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (ha : a ∈ U) (hWV : W ⊆ Δ.nearDiagonal)

include hWV in
/-- **The tori correspond.** -/
theorem image_torus_curve (i : Fin N) :
    Φ a '' torus (range ∘ D.curve i) = torus (range ∘ (diagramAt hF ha).curve i) := by
  refine (mapsTo_iff_image_subset.1 (mapsTo_torus hF ha hWV i)).antisymm ?_
  rintro _ ⟨p, hp, rfl⟩
  choose s hs using hp
  have hmem : SymmetricProductSpace.mk (fun k => D.curve i k (s k)) ∈ torus (range ∘ D.curve i) :=
    ⟨_, fun k => mem_range_self _, rfl⟩
  refine ⟨_, hmem, (hF.apply_of_notMem a ha _ fun hW => disjoint_left.1 (Δ.disjoint_closure i)
    (subset_closure (hWV hW)) hmem).trans (congrArg SymmetricProductSpace.mk (funext hs))⟩

variable {i j l : Fin N}
  {𝒥₁ 𝒥₂ 𝒥₃ : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {o₁ : CoherentOrientation 𝒥₁ (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {o₂ : CoherentOrientation 𝒥₂ (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {o₃ : CoherentOrientation 𝒥₃ (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {J₁ J₂ J₃ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {G : Set (D.Generator i j)}
  (o : TriangleOrientation o₁ o₂ o₃ J₁ J₂ J₃ {K | IsTamedTriangleFamily
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K} G)
  {𝒥₁' 𝒥₂' 𝒥₃' : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d))}
  {o₁' : CoherentOrientation 𝒥₁' (torus (range ∘ (diagramAt hF ha).curve i))
    (torus (range ∘ (diagramAt hF ha).curve j))}
  {o₂' : CoherentOrientation 𝒥₂' (torus (range ∘ (diagramAt hF ha).curve j))
    (torus (range ∘ (diagramAt hF ha).curve l))}
  {o₃' : CoherentOrientation 𝒥₃' (torus (range ∘ (diagramAt hF ha).curve i))
    (torus (range ∘ (diagramAt hF ha).curve l))}
  {J₁' J₂' J₃' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d)}
  {G' : Set ((diagramAt hF ha).Generator i j)}
  (o' : TriangleOrientation o₁' o₂' o₃' J₁' J₂' J₃' {K | IsTamedTriangleFamily
    (torus (range ∘ (diagramAt hF ha).curve i)) (torus (range ∘ (diagramAt hF ha).curve j))
    (torus (range ∘ (diagramAt hF ha).curve l)) K} G')
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {x' : (diagramAt hF ha).Generator i j} {y' : (diagramAt hF ha).Generator j l}
  {v' : (diagramAt hF ha).Generator i l} (hx : Φ a x.1 = x'.1) (hy : Φ a y.1 = y'.1)
  (hv : Φ a v.1 = v'.1) {ψ : D.TriClass x y v}

/-- **The signs on a nearby surface.**  Let all families for the data at `a`, carried back, be
tamed.  Where the two orientations agree over the class `ψ` at one representative for the complex
structure of `T a`, each triangle of this class has the sign of its image. -/
theorem triangleSign_pullbackFamily (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (ht : ∀ (R : ℝ) (J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d))
      (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) R K →
        IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) K)
    {r₀ : StripRep D.d (SymmetricProductSpace D.Surface D.d)} {b₀ : StripBorder D.d}
    (hr₀ : IsOverTriangle r₀ (pullbackFamily (Φ a) fun _ =>
      complexStructure (SymmetricProductSpace (T a) D.d)) ψ)
    (hb₀ : b₀.IsFraming (triangleOperator r₀ (pullbackFamily (Φ a) fun _ =>
      complexStructure (SymmetricProductSpace (T a) D.d))) (triangleSections D.d)
        (triangleTargets D.d) (triangleForms D.d))
    (hs₀ : o'.sign (triangleImage (Φ a).toHomeomorph (image_torus_curve hF ha hWV i)
        (image_torus_curve hF ha hWV j) (image_torus_curve hF ha hWV l) hx hy hv ψ)
        (fun _ => complexStructure (SymmetricProductSpace (T a) D.d)) (pushRep (Φ a) r₀) b₀ =
      o.sign ψ (pullbackFamily (Φ a) fun _ => complexStructure (SymmetricProductSpace (T a) D.d))
        r₀ b₀)
    {Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d)}
    (hQ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk (dataAt hF ha hWV).nearDiagonal
      (dataAt hF ha hWV).metric (Q k)) {R : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d)}
    (hK : IsTriangleFamily (range ∘ (diagramAt hF ha).curve i)
      (range ∘ (diagramAt hF ha).curve j) (range ∘ (diagramAt hF ha).curve l)
      (dataAt hF ha hWV).marked (dataAt hF ha hWV).nearDiagonal (dataAt hF ha hWV).metric
      (Q 0) (Q 1) (Q 2) R K) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) :
    o'.triangleSign K (triangleImage (Φ a).toHomeomorph (image_torus_curve hF ha hWV i)
        (image_torus_curve hF ha hWV j) (image_torus_curve hF ha hWV l) hx hy hv ψ)
        (((Φ a).toHomeomorph : C(_, SymmetricProductSpace (T a) D.d)).comp u) =
      o.triangleSign (pullbackFamily (Φ a) K) ψ u := by
  set e := triangleImage (Φ a).toHomeomorph (image_torus_curve hF ha hWV i)
    (image_torus_curve hF ha hWV j) (image_torus_curve hF ha hWV l) hx hy hv
  have hsm : ∀ m c, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ =>
      (diagramAt hF ha).curve m c (Circle.exp θ) := fun m c =>
    ((diagramAt hF ha).curve_isSmoothEmbedding m c).contMDiff.comp contMDiff_circleExp
  -- families for the data at `a` are tamed there, and carried back
  let 𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d)) :=
    {K | IsTamedTriangleFamily (torus (range ∘ (diagramAt hF ha).curve i))
        (torus (range ∘ (diagramAt hF ha).curve j)) (torus (range ∘ (diagramAt hF ha).curve l)) K ∧
      FarFloer.Signs.IsSmoothTriangleFamily K ∧ IsTamedTriangleFamily (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (pullbackFamily (Φ a) K)}
  have hmem : ∀ {Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d)}
      {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d)},
      IsTriangleFamily (range ∘ (diagramAt hF ha).curve i) (range ∘ (diagramAt hF ha).curve j)
        (range ∘ (diagramAt hF ha).curve l) (dataAt hF ha hWV).marked
        (dataAt hF ha hWV).nearDiagonal (dataAt hF ha hWV).metric (Q 0) (Q 1) (Q 2) R K → K ∈ 𝒦 :=
    fun {Q} _ hK => ⟨FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily
      ((diagramAt hF ha).isCurveFamily_curve i) ((diagramAt hF ha).isCurveFamily_curve j)
      ((diagramAt hF ha).isCurveFamily_curve l) (hsm i) (hsm j) (hsm l) hK, hK.1,
      ht R (fun k => pullbackPath (Φ a) (Q k)) _
        (isTriangleFamilyThrough_pullbackFamily hF ha hWV hK)⟩
  have hi : ∀ (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T a) D.d)) z,
      Intertwines (Φ a) (fun _ => pullbackFamily (Φ a) K z) fun _ => K z := fun K z =>
    intertwines_pullbackPath (Φ a) fun _ => K z
  have ho : IsClassOrientation 𝒦 (e ψ) (o'.sign (e ψ)) :=
    have h := isClassOrientation_sign o' (x := x') (y := y') (v := v') (e ψ)
    ⟨fun K r b hb => h.1 K r b ⟨hb.1.1, hb.2⟩,
      fun K r b K' r' b' σ hσ => h.2 K r b K' r' b' σ (hσ.mono fun K hK => hK.1)⟩
  have hback : ∀ m, (Φ a).symm '' torus (range ∘ (diagramAt hF ha).curve m) =
      torus (range ∘ D.curve m) := fun m => by
    rw [← image_torus_curve hF ha hWV m, image_image]
    simp
  have hp : ∀ {z : SymmetricProductSpace D.Surface D.d} {z' : SymmetricProductSpace (T a) D.d},
      Φ a z = z' → (Φ a).symm z' = z := fun hz => by simp [← hz]
  have ho' : IsClassOrientation 𝒦 (e ψ) fun K r b =>
      o.sign ψ (pullbackFamily (Φ a) K) (pushRep (Φ a).symm r) b := by
    refine isClassOrientation_pushRep (Φ := (Φ a).symm) (hback i) (hback j) (hback l)
      (P := pullbackFamily (Φ a)) (fun K hK => hK.2.2) (fun K z => (hi K z).symm)
      (continuousOn_pullbackFamily (Φ a) fun K hK => hK.2.1) (hp hx) (hp hy) (hp hv) ?_
    rw [show triangleImage (Φ a).symm.toHomeomorph (hback i) (hback j) (hback l) (hp hx) (hp hy)
      (hp hv) (e ψ) = ψ from e.symm_apply_apply ψ]
    exact isClassOrientation_sign o ψ
  refine triangleSign_comp (image_torus_curve hF ha hWV i) (image_torus_curve hF ha hWV j)
    (image_torus_curve hF ha hWV l) (hi K) o o' (hmem hK).2.2 (hmem hK).1 hx hy hv (hmem hK).2.2
    (hmem hK).1 (fun r hr b hb => ?_) u
  have hc : scaledFamily 0 K = fun _ => complexStructure (SymmetricProductSpace (T a) D.d) :=
    funext fun z => funext fun q => Scaling.scaleToI_zero _
  have hr₀' : IsOverTriangle (pushRep (Φ a) r₀) (scaledFamily 0 K) (e ψ) :=
    hc ▸ isOverTriangle_pushRep (hi _) (image_torus_curve hF ha hWV i)
      (image_torus_curve hF ha hWV j) (image_torus_curve hF ha hWV l) hx hy hv hr₀
  have hr' : IsOverTriangle (pushRep (Φ a) r) K (e ψ) :=
    isOverTriangle_pushRep (hi K) (image_torus_curve hF ha hWV i)
      (image_torus_curve hF ha hWV j) (image_torus_curve hF ha hWV l) hx hy hv hr
  have hmemt : ∀ t ∈ Icc (0 : ℝ) 1, scalingPath K t ∈ 𝒦 := fun t ht => by
    obtain ⟨Q', -, hK'⟩ := exists_isTriangleFamily_scalingPath (dataAt hF ha hWV) hK hQ ht
    exact hmem hK'
  have hret : ∀ r, pushRep (Φ a).symm (pushRep (Φ a) r) = r := fun r =>
    pushRep_pushRep_symm (Φ := (Φ a).symm) r
  have h₀ : IsRatioAt (o'.sign (e ψ)) (fun K r b => o.sign ψ (pullbackFamily (Φ a) K)
      (pushRep (Φ a).symm r) b) (scaledFamily 0 K) (pushRep (Φ a) r₀) 1 := by
    refine isRatioAt_of_framing ho ho' (FarFloer.Signs.scalingPath_zero K ▸
      hmemt 0 (left_mem_Icc.2 zero_le_one)) hr₀' (b := b₀) ?_ ?_
    · rw [hc, triangleOperator_pushRep (hi fun _ => complexStructure _)]
      exact hb₀
    · rw [hret, hc, hs₀, Units.val_one, one_mul]
  have key := isRatioAt_of_complex (dataAt hF ha hWV) hK hij hjl hil hQ ho ho' (fun K hK => hK.1)
    hmemt hr₀' h₀ hr' b ((triangleOperator_pushRep (hi K) r).symm ▸ hb)
  beta_reduce at key
  rw [hret, Units.val_one, one_mul] at key
  exact key.symm

end RefinedNotions.SignedNaturality
