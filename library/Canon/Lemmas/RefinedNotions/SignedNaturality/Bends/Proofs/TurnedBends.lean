/-
Bend morphisms of theories of necks for other circles on the torus.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BendHoms

/-!
# Bend morphisms for other circles on the torus

Bend morphisms are defined by short necks with the coordinate circles on the torus.  An isotopy of
the torus with the disc at the puncture at rest carries these to other circles.  For short necks
with the other circles a bend morphism is the map `x ↦ x × {c'}` too, where `c'` is their crossing.

## Main results

* `RefinedNotions.SignedNaturality.NeckTheory.IsBendOver.turned`: the morphism for the other circles.
* `RefinedNotions.SignedNaturality.NeckTheory.IsBendOver.lifted`: bend morphisms over necks on a
  triple.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.NeckTheory

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k} {C : Type u}
  [Category.{v} C] {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {K : CircleTheory f m C}
  {K' : CircleTheory (E := N.model hc) f m C} {B : NeckTheory hc K K'} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'}
  {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
  {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'} {u : CircleVertex m f S Q a₀ b₀}
  {hu : u.IsGood N} {Z : MarkedSurface E.Surface}
  {J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace Z.Carrier E.d)}
  {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'} {g : K.complex u ⟶ K'.complex v}

/-- **Bend morphisms for other circles on the torus**: a bend morphism is the map `x ↦ x × {σ c}`
for the short necks with the images of the coordinate circles under the end `σ` of an isotopy. -/
theorem IsBendOver.turned (hg : B.IsBendOver hB hQ' hR' hu Z J v g)
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (hσ : IsTorusMotion σ)
    (hS' : DependsOnCircles S') (H : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
      X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    {α β : Circle → AngleTorus} (hα : range α = σ '' range torusLower)
    (hβ : range β = σ '' range torusUpper)
    {ha : IsDiagramFamily (N.model hc) (N.addCircle hc u.lower α)}
    {hb : IsDiagramFamily (N.model hc) (N.addCircle hc u.upper β)}
    {hx : CurveFamily.Crosses (N.addCircle hc u.lower α) (N.addCircle hc u.upper β)} {ra rb hs}
    (e : {x : (withCircles u.isLower u.isUpper u.crosses).Generator | x.1 ∈ S u.lower u.upper} ≃
      {x : (withCircles ha hb hx).Generator |
        x.1 ∈ S' (N.addCircle hc u.lower α) (N.addCircle hc u.upper β)})
    (he : ∀ x, (e x).1.1 = gluePoint (oldMap c) (x.1.1, newMap c (σ (AngleTorus.mk 1 1)))) :
    ∀ U ∈ 𝓝 (AngleTorus.mk 1 1), ∀ (κ : ℝ≥0), ∀ l ∈ Ioc (0 : ℝ) 1, ∀ P, IsTorusStructure P →
      ∃ δ > 0, ∀ b ∈ Ioo 0 δ, ∀ (X : MarkedSurface (N.model hc).Surface) R,
        IsNeckOver (Z := Z) hu.place hc u.path.1 J U κ l P b ((N.torusMotion hc hσ).marked X) R →
          ∀ A : AnalyticData (withCircles ha hb hx),
            (markedData (D := withCircles ha hb hx) X A).IsPath R →
            ∃ O ∈ 𝓝 R, ∀ q : LowPath A 3 {x : (withCircles ha hb hx).Generator |
                x.1 ∈ S' (N.addCircle hc u.lower α) (N.addCircle hc u.upper β)} X, q.1 ∈ O →
              ∃ i, B.IsNeck (σ (AngleTorus.mk 1 1)) u.path
                  (⟨A, q⟩ : CirclePath (E := N.model hc) S' ha hb hx X) i ∧
                g = i ≫ (K'.vertexIso hQ' hR' ⟨_, _, ha, hb, hx, ra, rb, hs, X, ⟨A, q⟩⟩ v).hom := by
  intro U hU κ l hl P hP
  obtain ⟨δ, hδ, h⟩ := hg U hU κ l hl P hP
  refine ⟨δ, hδ, fun b hb' X R hR A hA => ?_⟩
  let T := N.torusMotion hc hσ
  have hl : (range fun i => range (T.map ∘ N.addCircle hc u.lower torusLower i)) =
      range (range ∘ N.addCircle hc u.lower α) := by
    refine congrArg range (funext fun i => ?_)
    exact (congrArg range (congrFun (N.family_addCircle hc hσ hu.lower fun t =>
      (mk_notMem_torusCoord_source t).1) i)).trans
        (N.range_addCircle hc u.lower ((range_comp _ _).trans hα.symm) i)
  have hu' : (range fun i => range (T.map ∘ N.addCircle hc u.upper torusUpper i)) =
      range (range ∘ N.addCircle hc u.upper β) := by
    refine congrArg range (funext fun i => ?_)
    exact (congrArg range (congrFun (N.family_addCircle hc hσ hu.upper fun t =>
      (mk_notMem_torusCoord_source t).2) i)).trans
        (N.range_addCircle hc u.upper ((range_comp _ _).trans hβ.symm) i)
  have key (x) : (((hu.equiv hB).symm.trans e) x).1.1 = symmetricHomeomorph T.map x.1.1 := by
    obtain ⟨x, rfl⟩ := (hu.equiv hB).surjective x
    obtain ⟨q, hq, hqx⟩ := x.1.2.1
    have h1 := symmetricHomeomorph_gluePoint hc.target hσ.eq_self (q := q) (fun i h => by
      obtain ⟨t, ht⟩ : ∃ t, u.lower i t = q i := hq i
      exact hu.lower i t ((hc.mem_source _).1 (ht.symm ▸ h)).1) (mk_notMem_torusCoord_source 1).1
    rw [hqx] at h1
    refine Eq.trans ?_ h1.symm
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, he]
  obtain ⟨A', hA', -⟩ := exists_data_through (P := hu.place.model hc) (Q := withCircles ha hb hx)
    T.isOrientationPreservingOn rfl hl hu' (fun k => ⟨k, (congrFun T.comp_w k).symm⟩) A
  obtain ⟨O, hO, h'⟩ := h b hb' _ R hR A' (hA' X R hA)
  refine ⟨O, hO, fun q hq => ?_⟩
  let q' : LowPath A' 3 (hu.gens S') (T.marked X) :=
    ⟨q.1, hA' X q.1 q.2.1, isLowRegular_through (P := hu.place.model hc) (Q := withCircles ha hb hx)
      T.isOrientationPreservingOn rfl hl hu' (fun x hx =>
        ⟨_, (((hu.equiv hB).symm.trans e) ⟨x, hx⟩).2, by
          obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
          exact ⟨p, .refl _, hp, ((key ⟨x, hx⟩).trans (hp ▸ SymFamily.symmetricMap_mk _ p)).symm⟩⟩)
      q.2.2⟩
  obtain ⟨i, hi, rfl⟩ := h' q' hq
  have t := B.turned u.path hu.lower hu.upper hσ hα hβ hQ' hR' hS' H (X := X)
    (ra := (hu.bend hB ⟨A', q'⟩).related_lower) (rb := (hu.bend hB ⟨A', q'⟩).related_upper)
    (hs := (hu.bend hB ⟨A', q'⟩).isSetting) (ra' := ra) (rb' := rb) (hs' := hs)
    (hu.bend hB ⟨A', q'⟩).path ⟨A, q⟩ rfl hi
  exact ⟨_, t, (congrArg (i ≫ ·) (K'.vertexIso_comp hQ' hR' (hu.bend hB ⟨A', q'⟩)
    ⟨_, _, ha, hb, hx, ra, rb, hs, X, ⟨A, q⟩⟩ v).symm).trans (Category.assoc _ _ _).symm⟩

/-- **Bend morphisms for two of three families**: over short necks on the triple a bend morphism is
the map `x ↦ x × {σ c}`. -/
theorem IsBendOver.lifted {a : Fin 3 → CircleFamily E} (H : AreFamilies E a)
    (ha : ∀ i, N.Misses (a i)) {Δ : MultiAnalyticData H.multi} {i j : Fin 3} {hij : i ≠ j}
    {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ) {h₀ : IsDiagramFamily E (a i)}
    {h₁ : IsDiagramFamily E (a j)} {h₀₁ : CurveFamily.Crosses (a i) (a j)} {ra rb hs}
    {Z : MarkedSurface E.Surface}
    {r : LowPath (D := withCircles h₀ h₁ h₀₁) (Δ.pairData i j hij) 3 {x | x.1 ∈ S (a i) (a j)} Z}
    {hu : (⟨_, _, h₀, h₁, h₀₁, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N}
    {Y : MarkedSurface E.Surface}
    {J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace Y.Carrier E.d)} {g}
    (hg : B.IsBendOver hB hQ' hR' hu Y J v g) (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (hσ : IsTorusMotion σ)
    (hα : range (δ i) = σ '' range torusLower) (hβ : range (δ j) = σ '' range torusUpper)
    (hA : AreTuplesAbove H ha hδ i j S S')
    {h₀' : IsDiagramFamily (N.model hc) (N.addCircle hc (a i) (δ i))}
    {h₁' : IsDiagramFamily (N.model hc) (N.addCircle hc (a j) (δ j))}
    {h₀₁' : CurveFamily.Crosses (N.addCircle hc (a i) (δ i)) (N.addCircle hc (a j) (δ j))}
    {ra' rb' hs'} :
    ∀ U ∈ 𝓝 (AngleTorus.mk 1 1), ∀ (κ : ℝ≥0), ∀ l ∈ Ioc (0 : ℝ) 1, ∀ P, IsTorusStructure P →
      ∀ᶠ b in 𝓝[>] 0, ∀ (X : MarkedSurface (N.model hc).Surface)
        (Δ' : MultiAnalyticData (H.addCircle N hc ha hδ).multi)
        (R : MarkedPath (M := (H.addCircle N hc ha hδ).multi) X),
        IsMultiNeck (N.ofFamilies H ha) hc hδ hij Δ (Z := Y) J U κ l P b hσ.eq_self X R →
          IsNearlySymmetricPathFor SymmetricProductSpace.mk
            (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').nearDiagonal
            (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').metric R →
            ∃ O ∈ 𝓝 R, ∀ q : LowPath (D := withCircles h₀' h₁' h₀₁') (Δ'.pairData i j hij) 3
              {x | x.1 ∈ S' (N.addCircle hc (a i) (δ i)) (N.addCircle hc (a j) (δ j))} X, q.1 ∈ O →
              ∃ k, B.IsNeck (σ (AngleTorus.mk 1 1)) (⟨_, r⟩ : CirclePath S h₀ h₁ h₀₁ Z)
                  (⟨_, q⟩ : CirclePath (E := N.model hc) S' h₀' h₁' h₀₁' X) k ∧
                g = k ≫ (K'.vertexIso hQ' hR'
                  ⟨_, _, h₀', h₁', h₀₁', ra', rb', hs', X, ⟨_, q⟩⟩ v).hom := by
  have hall : range (δ i) ∩ range (δ j) = {σ (AngleTorus.mk 1 1)} := by
    rw [hα, hβ, ← image_inter (f := σ) σ.injective,
      range_torusLower_inter_range_torusUpper, image_singleton]
  have hp : σ (AngleTorus.mk 1 1) ∈ range (δ i) ∩ range (δ j) := hall ▸ rfl
  intro U hU κ l hl P hP
  obtain ⟨ε, hε, h⟩ := hg.turned hσ hS' hX' hα hβ (ha := h₀') (hb := h₁')
    (hx := h₀₁') (ra := ra') (rb := rb') (hs := hs')
    (Equiv.ofBijective (AreAbove.lift hA hp) (AreAbove.bijective_lift hA hp fun r hr =>
      hall.subset hr)) (fun _ => rfl) U hU κ l hl P hP
  filter_upwards [Ioo_mem_nhdsGT hε] with b hb X Δ' R hR hR'
  exact h b hb X R hR (Δ'.pairData i j hij)
    ((isNearlySymmetricPathFor_markedMultiData X Δ' hij).1 hR')

end RefinedNotions.SignedNaturality.NeckTheory
