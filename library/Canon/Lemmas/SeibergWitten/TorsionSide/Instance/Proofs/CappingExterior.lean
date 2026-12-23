/-
The structures of glued fields of a capping whose piece is the exterior piece of a surgery.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingRule
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.GluedCharge
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.PieceReading

/-!
# Cappings of the exterior piece of a surgery

On the solid tori of a capping by linear fillings every map of the first homology factors through
the classes modulo torsion, and the classes of a torus whose core is no torsion class in the
closed manifold inject.  When the piece is the exterior piece of a surgery and one field is glued
from fields of the tori of class zero, tangent to them and backwards along their cores, the
structure of every glued field is one translate plus the images of the classes of the fields of
the pieces.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.exists_hom_torus`: maps out of the solid tori.
* `SeibergWitten.TorsionSide.Comparison.Capping.eq_add_sum_fieldClass_of_exterior`: the structure.
-/

universe v

open scoped Manifold ContDiff Topology
open Set Function Module Manifold AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison.Capping

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (hlin : ∀ {E M : TorusManifold} (f : TorusFilling E M) (σ : ℤˣ), fillSign f σ → f.IsLinear)

/-- The core of a linear filling is no torsion class of its solid torus. -/
private theorem core_linearTorus_ne_zero {E M : (ofDegree fillSign glueSign).Piece}
    (f : (ofDegree fillSign glueSign).Fill E M) : (linearTorus hlin f).core ≠ 0 := by
  obtain ⟨b₀, hb₀⟩ := f.filling.exists_basis_solidPieceCore
  have h : f.filling.solidPieceCore ≠ 0 := hb₀ ▸ b₀.ne_zero 0
  rw [linearTorus, f.filling.core_fillingTorus]
  exact h

/-- **A map out of a solid torus of a capping factors through the classes modulo torsion.** -/
theorem exists_hom_torus : ∀ {E : (ofDegree fillSign glueSign).Piece} (c : Capping E)
    (j : c.Tori) {G : Type v} [AddCommGroup G]
    (F : integralH1 (c.torus (linearTorus hlin) j).carrier →+ G),
    ∃ F' : (c.torus (linearTorus hlin) j).H →+ G,
      ∀ x, F' ((c.torus (linearTorus hlin) j).classMap x) = F x
  | _, nil _ => fun j => j.elim
  | _, cons f c => fun j => match j with
    | .inl _ => fun F => (linearTorus hlin f).exists_hom_comp_classMap
        (core_linearTorus_ne_zero hlin f) F
    | .inr j => exists_hom_torus c j

/-- **The classes of a solid torus inject** when the image of its core is no torsion class. -/
theorem eq_zero_of_mapH_torus_eq_zero :
    ∀ {E : (ofDegree fillSign glueSign).Piece} (c : Capping E) (j : c.Tori) {X : TorusManifold}
      (Φ : C((c.torus (linearTorus hlin) j).carrier, X.carrier)),
      TorusManifold.mapH Φ (c.torusCore (linearTorus hlin) j) ≠ 0 →
      ∀ y, TorusManifold.mapH Φ y = 0 → y = 0
  | _, nil _ => fun j => j.elim
  | _, cons f c => fun j => match j with
    | .inl _ => fun Φ hc _ hy => (linearTorus hlin f).eq_zero_of_mapH_eq_zero Φ hc hy
    | .inr j => eq_zero_of_mapH_torus_eq_zero c j

open TorusCut.Neck Cylinder in
/-- **The structures of the glued fields** of a capping of the exterior piece of a surgery: the
translate `D G₀ - ∑ d₀ • μ` plus the images of the classes of the fields of the pieces.  `hstd`
gives one glued field from fields of the tori of class zero, tangent to them and backwards along
their cores. -/
theorem eq_add_sum_fieldClass_of_exterior {E : (ofDegree fillSign glueSign).Piece}
    (c : Capping E) [CompactSpace c.closed.manifold.carrier]
    [ConnectedSpace c.closed.manifold.carrier]
    {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) c.closed.manifold.carrier}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : Canon.SphereThree → c.closed.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → c.closed.manifold.carrier}
    (g : L.IsSurgeryGluing o τ ψ σ)
    (hexterior : ∀ d : E.manifold.Data E.manifold.basisH,
      IsExteriorPiece L o σ d.frame ((c.cut (linearTorus hlin)).incl none))
    (hends : ∀ d : E.manifold.Data E.manifold.basisH, ∃ r₀,
      IsTubeEnds σ d.isFrame ((c.cut (linearTorus hlin)).incl none) d.exhaustion
        (direction d.isFrame d.endField) r₀)
    {κ : E.manifold.H →+ Fin L.numComponents → ℤ}
    (hκb : Bijective (κ.comp E.manifold.classMap))
    (hκ : ∀ (δ : ℝ → EuclideanSpace ℝ (Fin 3))
      (hl : ∀ i, Canon.AreDisjointLoops δ (L.curve i))
      (γ : C(stdSimplex ℝ (Fin 2), E.manifold.carrier)),
      (∀ s, (c.cut (linearTorus hlin)).incl none (γ s) = ψ (Canon.toSphereThree (δ (s.1 1)))) →
        ∀ i, κ (E.manifold.classMap (cycleClass ℤ (singularChainComplexB ℤ E.manifold.carrier) 1
          (singularChainComplexB.ofSimplex ℤ 1 γ))) i = Canon.linkingNumber (hl i))
    {A : Type v} [AddCommGroup A]
    {D : SmoothEulerStructure (𝓡 3) c.closed.manifold.carrier → A}
    {J : integralH1 c.closed.manifold.carrier →+ A} {proj : A →+ c.closed.manifold.H}
    (hproj : ∀ x, proj (J x) = c.closed.manifold.classMap x)
    {μ : Fin L.numComponents → A}
    (hμ : ∀ x, J (integralH1.map ((c.cut (linearTorus hlin)).incl none) x) =
      ∑ i, κ (E.manifold.classMap x) i • μ i)
    (hrange : ∀ {Y : Type} [TopologicalSpace Y] (f : C(Y, c.closed.manifold.carrier)),
      Topology.IsOpenEmbedding f → ∀ (K : Set c.closed.manifold.carrier), IsClosed K →
      K ⊆ range f → ∀ (u u' : c.closed.manifold.Field)
        (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
        (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'),
        (∀ q ∉ K, u q = u' q) → ∃ x, D (SmoothEulerStructure.mk u hu) -
          D (SmoothEulerStructure.mk u' hu') = J (integralH1.map f x))
    (hcharge : ∀ (G₁ G₂ : Canon.NonsingularVectorField 3 c.closed.manifold.carrier)
      (k₁ k₂ : Fin L.numComponents → ℤ),
      L.HasCharge o τ ψ σ G₁ k₁ → L.HasCharge o τ ψ σ G₂ k₂ →
        ∃ m : Fin L.numComponents → ℤ, (∀ j, k₁ j = k₂ j + 2 * m j) ∧
          D (SmoothEulerStructure.mk G₁.toFun (isRelativeVectorField_nonsingular G₁)) -
            D (SmoothEulerStructure.mk G₂.toFun (isRelativeVectorField_nonsingular G₂)) =
              ∑ j, m j • μ j)
    (hlocal : ∀ (W K : Set c.closed.manifold.carrier), IsOpen W → IsClosed K → K ⊆ W →
      ∀ {a a' b b' : (q : c.closed.manifold.carrier) → TangentSpace (𝓡 3) q}
        (ha : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a)
        (ha' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a')
        (hb : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
        (hb' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b'),
        (∀ q ∉ K, a q = a' q) → (∀ q ∉ K, b q = b' q) → EqOn a b W → EqOn a' b' W →
          D (SmoothEulerStructure.mk a ha) - D (SmoothEulerStructure.mk a' ha') =
            D (SmoothEulerStructure.mk b hb) - D (SmoothEulerStructure.mk b' hb'))
    (incl : E.manifold.H →+ A)
    (hincl : ∀ x, incl (E.manifold.classMap x) =
      J (integralH1.map ((c.cut (linearTorus hlin)).incl none) x))
    (inclT : ∀ j, (c.torus (linearTorus hlin) j).H →+ A)
    (hinclT : ∀ j x, inclT j ((c.torus (linearTorus hlin) j).classMap x) =
      J (integralH1.map ((c.cut (linearTorus hlin)).incl (some j)) x))
    (dM : c.closed.manifold.Data c.closed.manifold.basisH)
    (hcore : ∀ j, proj (inclT j (c.torusCore (linearTorus hlin) j)) ≠ 0)
    {d : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Data
      (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).basisH} {r : ℝ}
    (hm : (c.cut (linearTorus hlin)).IsMatched d r) {N : (c.cut (linearTorus hlin)).Neck d}
    (hstd : ∃ (ws : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Field)
        (vs : c.closed.manifold.Field) (ε : ℝ), 0 < ε ∧ N.IsGluedField ws vs ∧
        (∀ j, (d (some j)).fieldClass (c.torusCore (linearTorus hlin) j) (ws (some j)) = 0) ∧
        (∀ x, 0 < (d none).exhaustion x → ∀ X : TangentSpace (𝓡 3) x,
          Canon.differential (𝓡 3) (𝓡 3) ((c.cut (linearTorus hlin)).incl none) x X =
              (vs ((c.cut (linearTorus hlin)).incl none x) : EuclideanSpace ℝ (Fin 3)) →
            (d none).isFrame.coeff 2 x X = 0) ∧
        ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ ε → ∃ s : ℝ, 0 < s ∧
          (vs (σ i p) : EuclideanSpace ℝ (Fin 3)) = s • (-Canon.tubeSign (τ i) •
            Canon.differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0)))
    {G₀ : Canon.NonsingularVectorField 3 c.closed.manifold.carrier}
    {k₀ d₀ : Fin L.numComponents → ℤ}
    (hG₀ : L.HasCharge o τ ψ σ G₀ k₀) (hd₀ : ∀ j, k₀ j = κ E.base.1 j + 2 * d₀ j)
    {w : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Field}
    {v : c.closed.manifold.Field} (hv : N.IsGluedField w v) :
    D (SmoothEulerStructure.mk v hv.isRelative) =
      D (SmoothEulerStructure.mk G₀.toFun (isRelativeVectorField_nonsingular G₀)) -
          ∑ j, d₀ j • μ j +
        (incl ((d none).fieldClass E.base.1 (w none)) +
          ∑ j, inclT j ((d (some j)).fieldClass (c.torusCore (linearTorus hlin) j)
            (w (some j)))) := by
  classical
  have : ∀ a, ConnectedSpace
      (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).carrier
    | none => E.base.2.1
    | some j => c.connectedSpace_torus (linearTorus hlin) j
  let m : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).H
    | none => E.base.1
    | some j => c.torusCore (linearTorus hlin) j
  let inclG : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).H →+ A
    | none => incl
    | some j => inclT j
  have hinclG : ∀ a x, inclG a ((TorusManifold.headed E.manifold
      (c.torus (linearTorus hlin)) a).classMap x) =
      J (integralH1.map ((c.cut (linearTorus hlin)).incl a) x) := fun a x => by
    rcases a with _ | j
    exacts [hincl x, hinclT j x]
  obtain ⟨r₀, hE⟩ := hends (d none)
  obtain ⟨ws, vs, ε, hε, hvs, hws, hhor, hthin⟩ := hstd
  have key := eq_add_sum_fieldClass (a := none) (J := J) (m := m) (proj := proj) (inclA := inclG)
    (hexterior (d none)) g hE hκ
    (fun a => match a with
      | none => E.base.2.2
      | some j => isCentre_torusCore_fillingTorus hlin c j)
    hinclG dM hproj hrange hcharge hlocal hκb hμ
    (fun a ha => by
      rcases a with _ | j
      · exact absurd rfl ha
      refine c.eq_zero_of_mapH_torus_eq_zero hlin j _ fun h0 => hcore j ?_
      obtain ⟨x, hx⟩ := (c.torus (linearTorus hlin) j).surjective_classMap
        (c.torusCore (linearTorus hlin) j)
      rw [← hx] at h0
      rw [← hx, hinclT, hproj]
      exact (TorusManifold.mapH_classMap _ x).symm.trans h0)
    hm hvs
    (fun a ha => by
      rcases a with _ | j
      exacts [absurd rfl ha, hws j])
    hhor hε hthin hG₀ hd₀ hv
  rw [Fintype.sum_option] at key
  exact key

end SeibergWitten.TorsionSide.Comparison.Capping

end
