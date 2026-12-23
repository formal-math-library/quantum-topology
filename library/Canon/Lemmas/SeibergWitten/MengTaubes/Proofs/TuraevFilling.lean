/-
The filling equations of surgery presentations, for Turaev's theorems.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.TorsorHalfSpace
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.TuraevFromReading
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Proofs.SurgeryTubes
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SurgeryCapping
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.CappingExterior
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.CappingStandard
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.DatumExists
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.GluedFields
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.StructureCapping
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation.Naturality
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.LinkPieceEnds
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.StructureDifference

/-!
# The filling equations of surgery presentations

Let a capping fill a piece to a closed manifold `N`, let `D` read the Euler structures of `N` in
a group `A` which `J` identifies with the first homology of `N`, torsion included, and let the
classes of the piece and of the solid tori go to `A` as their loops do.  If the structure of every
glued field is `a` plus the classes of the fields of the pieces, there is one sign such that for
every class off whose kernel are the cores a series counts the monopoles of the structures and
satisfies the filling equation with translate `a` and the series of the piece.  The piece of a
surgery link has such a capping: its tori are the solid tori of the gluing, one standard glued
field fixes the classes, and the translate is the structure of a charged field less half its
charge against the centre.  So the filling equations asked by the surgery presentations of
Turaev's theorems hold for counts with the signs of closings.

## Main results

* `SeibergWitten.MengTaubes.exists_fillingEquation`: the equation.
* `SeibergWitten.MengTaubes.exists_filling_of_linkPiece`: for the piece of a surgery link.
* `SeibergWitten.MengTaubes.exists_surgery_fillings`: for surgery presentations.
-/

universe u v

open scoped Manifold ContDiff
open Set Filter Function Module Manifold GroupRing AddMonoidAlgebra SingularHomology

noncomputable section

namespace SeibergWitten.MengTaubes

open TorsionSide TorusManifold Cylinder

attribute [local instance] TorusSystem.addCommGroupH MonopoleCounts.homologyGroup

variable {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  {E : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece}

open Comparison.Capping in
/-- **The filling equation from the structures of glued fields.**  `a` is the translate, `g` the
images of the cores; the series of the counts is given for every class `φ` which is admissible on
the piece and off whose kernel are the cores. -/
theorem exists_fillingEquation
    (hfill : ∀ {E M : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
        glueSign).Piece}
      (f : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Fill E M)
      (g : ℤˣ), (linearTorus (fun {_ _} _ _ h => h.isLinear) f).gluing.HasSign g →
      ∀ (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hA : IsCapCoordinates A)
        (hpos : f.filling.IsPositiveCoordinates A) (r : ℝ) (hr : 0 < r)
        (b₀ : Basis (Fin 1) ℤ f.filling.solidPiece.H) (hb₀ : b₀ 0 = f.filling.solidPieceCore)
        (δ : ℤˣ), 0 < ((δ : ℤ) : ℝ) * A (Pi.single 0 1) 0 →
        ∀ z, ((f.filling.capData hA hpos hr b₀ hb₀).changeBasis
            f.filling.solidPiece.basisH).chosenSign z = -((δ : ℤ) * ((g * f.sign : ℤˣ) : ℤ)))
    (V : Valuation (geometricSystem
      (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign)))
    (hV : ∀ (α : E.manifold.H →+ ℤ), E.manifold.IsAdmissible α →
      ∀ d : E.manifold.Data E.manifold.basisH, d.periods = intClass E.manifold.basisH α →
        V.series E α = mapSeries (d.relClass E.base.1) fun z => d.chosenSign z)
    (c : Comparison.Capping E) (hE : E.manifold.numEnds ≠ 0)
    [CompactSpace c.closed.manifold.carrier]
    {A : Type v} [AddCommGroup A]
    (D : SmoothEulerStructure (𝓡 3) c.closed.manifold.carrier → A) (hD : Injective D)
    (J : integralH1 c.closed.manifold.carrier →+ A)
    (incl : E.manifold.H →+ A)
    (hincl : ∀ x, incl (E.manifold.classMap x) =
      J (integralH1.map ((c.cut (linearTorus fun {_ _} _ _ h => h.isLinear)).incl none) x))
    (inclT : ∀ j, (c.torus (linearTorus fun {_ _} _ _ h => h.isLinear) j).H →+ A)
    (hinclT : ∀ j x,
      inclT j ((c.torus (linearTorus fun {_ _} _ _ h => h.isLinear) j).classMap x) =
        J (integralH1.map
          ((c.cut (linearTorus fun {_ _} _ _ h => h.isLinear)).incl (some j)) x))
    {κ : Type} [Fintype κ] (e : κ ≃ c.Tori) (g : κ → A)
    (hg : ∀ i, inclT (e i)
      (c.torusCore (linearTorus fun {_ _} _ _ h => h.isLinear) (e i)) = g i)
    (a : A)
    (hclass : ∀ (d : ∀ a, (TorusManifold.headed E.manifold
        (c.torus (linearTorus fun {_ _} _ _ h => h.isLinear)) a).Data
        (TorusManifold.headed E.manifold
          (c.torus (linearTorus fun {_ _} _ _ h => h.isLinear)) a).basisH) (r : ℝ),
      (c.cut (linearTorus fun {_ _} _ _ h => h.isLinear)).IsMatched d r →
      c.closed.manifold.Data c.closed.manifold.basisH →
      ∀ φ : A →+ ℤ,
      (∀ j, φ (inclT j (c.torusCore (linearTorus fun {_ _} _ _ h => h.isLinear) j)) ≠ 0) →
      ∀ (N : (c.cut (linearTorus fun {_ _} _ _ h => h.isLinear)).Neck d)
        (w : ∀ a, (TorusManifold.headed E.manifold
          (c.torus (linearTorus fun {_ _} _ _ h => h.isLinear)) a).Field)
        (v : c.closed.manifold.Field) (hv : N.IsGluedField w v),
        D (SmoothEulerStructure.mk v hv.isRelative) =
          a + (incl ((d none).fieldClass E.base.1 (w none)) +
            ∑ j, inclT j ((d (some j)).fieldClass
              (c.torusCore (linearTorus fun {_ _} _ _ h => h.isLinear) j) (w (some j))))) :
    ∃ ν : ℤˣ, ∀ φ : A →+ ℤ, E.manifold.IsAdmissible (φ.comp incl) → (∀ i, φ (g i) ≠ 0) →
      ∃ (d : c.closed.manifold.Data c.closed.manifold.basisH) (F : A → ℤ),
        (∀ x, c.closed.manifold.basisH.constr ℤ d.periods (c.closed.manifold.classMap x) =
          (φ (J x) : ℝ)) ∧
        (∀ (u : c.closed.manifold.Field) (hu : IsEndField d.isFrame d.endField u),
          IsMonopoleCount d.isFrame u (d.form u) (F (D (SmoothEulerStructure.mk u
            (isRelativeVectorField_of_contMDiff hu.contMDiff hu.ne_zero))))) ∧
        IsFiniteBelow φ F ∧
        seriesAction (∏ i, (single (g i) 1 - 1)) F =
          seriesAction (single a (ν : ℤ)) (mapSeries incl (V.series E (φ.comp incl))) := by
  classical
  refine ⟨c.closed.manifold.closedParity
    (TorusManifold.exists_outwardField_le c.closed.manifold (-1)).choose.toFun * c.totalSign,
    fun φ hφ hφg => ?_⟩
  set T : ∀ {E M : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
      glueSign).Piece}
    (f : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Fill E M),
    FillingTorus f.filling := linearTorus fun {_ _} _ _ h => h.isLinear
  have : ConnectedSpace E.manifold.carrier := E.base.2.1
  have : ConnectedSpace c.closed.manifold.carrier := c.closed.base.2.1
  -- the class of the closed manifold
  let β : c.closed.manifold.H →+ ℤ := QuotientAddGroup.lift _ (φ.comp J) fun x hx =>
    (isOfFinAddOrder_iff_eq_zero _).1 ((φ.comp J).isOfFinAddOrder hx)
  let inclG : ∀ a, (TorusManifold.headed E.manifold (c.torus T) a).H →+ A
    | none => incl
    | some j => inclT j
  have hclassG : ∀ a x, inclG a ((TorusManifold.headed E.manifold (c.torus T) a).classMap x) =
      J (integralH1.map ((c.cut T).incl a) x) := fun a x => by
    rcases a with _ | j
    exacts [hincl x, hinclT j x]
  have hφG : ∀ a g, φ (inclG a g) = β (TorusManifold.mapH ((c.cut T).incl a) g) := fun a g => by
    obtain ⟨x, rfl⟩ := TorusManifold.surjective_classMap _ g
    rw [hclassG, TorusManifold.mapH_classMap]
    rfl
  have hβ : β.comp c.incl = φ.comp incl := AddMonoidHom.ext fun y =>
    ((congrArg β (DFunLike.congr_fun (c.mapH_cut_none T) y)).symm.trans (hφG none y).symm)
  obtain ⟨d₀, hd₀⟩ := E.manifold.exists_data_intClass E.manifold.basisH hφ
  obtain ⟨dM, hdM⟩ := c.closed.manifold.exists_data_intClass
    c.closed.manifold.basisH
    (c.isAdmissible_closed (hβ ▸ hφ : E.manifold.IsAdmissible (β.comp c.incl)))
  have hne : ∀ j, φ (inclT j (c.torusCore T j)) ≠ 0 := fun j => by
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [hg i]
    exact hφg i
  obtain ⟨F, hF, hfin, heq⟩ := c.exists_structureSeries_of_fillingSigns hfill hE one_pos d₀ dM
    (hd₀.trans (by rw [one_smul, hβ])) (hdM.trans (one_smul _ _).symm) D hD inclG hφG a
    fun d r _ hm N p v hpz hpd hv hvU hvdir z => by
      have hglue : N.IsGluedField (fun a => (p a (z a)).1.1) (v z) :=
        ⟨(hv z).1, (hv z).2, hvU z, hvdir z, fun a => (p a (z a)).2.1, fun a => hpd a (z a)⟩
      refine (hclass d r hm dM φ hne N _ _ hglue).trans (congrArg (a + ·) ?_)
      rw [Fintype.sum_option]
      refine congrArg₂ (· + ·) (congrArg incl ?_)
        (Finset.sum_congr rfl fun j _ => congrArg (inclT j) ?_)
      · exact ((d none).relClass_mk _ _).symm.trans (congrArg _ (hpz none (z none)))
      · exact ((d (some j)).relClass_mk _ _).symm.trans (congrArg _ (hpz (some j) (z (some j))))
  refine ⟨dM, F, fun x => ?_, hF, hfin, ?_⟩
  · rw [hdM, constr_intClass]
    rfl
  · rw [← e.prod_comp] at heq
    refine (congrArg (fun P => seriesAction P F) (Finset.prod_congr rfl fun i _ => ?_)).trans
      (heq.trans ?_)
    · exact congrArg (fun x => single x (1 : ℤ) - 1) (hg i).symm
    exact congrArg (fun s => seriesAction _ (mapSeries incl s)) (hV _ hφ d₀ hd₀).symm

private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

private abbrev K₁ (glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop) :
    Comparison :=
  Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign

private abbrev T₁ {E M : (K₁ glueSign).Piece} (f : (K₁ glueSign).Fill E M) :
    FillingTorus f.filling :=
  Comparison.Capping.linearTorus (fun {_ _} _ _ h => TorusFilling.HasSign.isLinear h) f

section Surgery

open Knot Comparison.Capping
open Canon (differential toSphereThree unitPoint)

variable
  (hfill : ∀ {E M : (K₁ glueSign).Piece} (f : (K₁ glueSign).Fill E M) (g : ℤˣ),
    (linearTorus (fun {_ _} _ _ h => h.isLinear) f).gluing.HasSign g →
      ∀ (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hA : IsCapCoordinates A)
        (hpos : f.filling.IsPositiveCoordinates A) (r : ℝ) (hr : 0 < r)
        (b₀ : Basis (Fin 1) ℤ f.filling.solidPiece.H) (hb₀ : b₀ 0 = f.filling.solidPieceCore)
        (δ : ℤˣ), 0 < ((δ : ℤ) : ℝ) * A (Pi.single 0 1) 0 →
        ∀ z, ((f.filling.capData hA hpos hr b₀ hb₀).changeBasis
            f.filling.solidPiece.basisH).chosenSign z = -((δ : ℤ) * ((g * f.sign : ℤˣ) : ℤ)))
  (V : Valuation (geometricSystem (K₁ glueSign)))
  (hV : ∀ (E : (K₁ glueSign).Piece) (α : E.manifold.H →+ ℤ), E.manifold.IsAdmissible α →
    ∀ d : E.manifold.Data E.manifold.basisH, d.periods = intClass E.manifold.basisH α →
      V.series E α = mapSeries (d.relClass E.base.1) fun z => d.chosenSign z)

include hfill hV

/-- The filling equations of a capping of an exterior piece, with the translate of a charged
field. -/
private theorem exists_filling_of_exterior {E : (K₁ glueSign).Piece} (c : Comparison.Capping E)
    (hE : E.manifold.numEnds ≠ 0) [CompactSpace c.closed.manifold.carrier]
    [ConnectedSpace c.closed.manifold.carrier] {L : Canon.Link}
    {o : Canon.ManifoldOrientation (𝓡 3) c.closed.manifold.carrier}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : Canon.SphereThree → c.closed.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → c.closed.manifold.carrier}
    (g : L.IsSurgeryGluing o τ ψ σ)
    (hexterior : ∀ d : E.manifold.Data E.manifold.basisH,
      IsExteriorPiece L o σ d.frame ((c.cut T₁).incl none))
    (hends : ∀ d : E.manifold.Data E.manifold.basisH, ∃ r₀,
      IsTubeEnds σ d.isFrame ((c.cut T₁).incl none) d.exhaustion
        (direction d.isFrame d.endField) r₀)
    {κ : E.manifold.H →+ Fin L.numComponents → ℤ}
    (hκb : Bijective (κ.comp E.manifold.classMap))
    (hκ : ∀ (δ : ℝ → EuclideanSpace ℝ (Fin 3))
      (hl : ∀ i, Canon.AreDisjointLoops δ (L.curve i))
      (γ : C(stdSimplex ℝ (Fin 2), E.manifold.carrier)),
      (∀ s, (c.cut T₁).incl none (γ s) = ψ (toSphereThree (δ (s.1 1)))) →
        ∀ i, κ (E.manifold.classMap (AlgebraicTopology.cycleClass ℤ
          (AlgebraicTopology.singularChainComplexB ℤ E.manifold.carrier) 1
          (AlgebraicTopology.singularChainComplexB.ofSimplex ℤ 1 γ))) i =
            Canon.linkingNumber (hl i))
    {A : Type v} [AddCommGroup A] {D : SmoothEulerStructure (𝓡 3) c.closed.manifold.carrier → A}
    (hD : Injective D) (J : integralH1 c.closed.manifold.carrier →+ A) (hJ : Bijective J)
    {μ : Fin L.numComponents → A}
    (hμ : ∀ x, J (integralH1.map ((c.cut T₁).incl none) x) =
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
        ∃ m : Fin L.numComponents → ℤ, (∀ i, k₁ i = k₂ i + 2 * m i) ∧
          D (SmoothEulerStructure.mk G₁.toFun (isRelativeVectorField_nonsingular G₁)) -
            D (SmoothEulerStructure.mk G₂.toFun (isRelativeVectorField_nonsingular G₂)) =
              ∑ i, m i • μ i)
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
      J (integralH1.map ((c.cut T₁).incl none) x))
    (e : Fin L.numComponents ≃ c.Tori)
    (hcores : ∀ i, J (integralH1.map ((c.cut T₁).incl (some (e i)))
      (integralH1.map ((c.torusTube T₁ (e i)).comp (zeroSection Circle ℂ))
        integralH1.circleGenerator)) = -μ i)
    (hsign : ∀ i, 0 < Canon.tubeSign (τ i))
    (hσ : ∀ i, ∃ s : ℤ, ∀ (t : ℝ) (z : ℂ), σ i (t, z) = (c.cut T₁).incl (some (e i))
      (c.torusTube T₁ (e i) (Circle.exp (-(2 * Real.pi * t)), z * unitPoint (s * t))))
    {G₀ : Canon.NonsingularVectorField 3 c.closed.manifold.carrier}
    {s : Fin L.numComponents → ℤ} (hG₀ : L.HasCharge o τ ψ σ G₀ (κ E.base.1 + 2 • s)) :
    ∃ ν : ℤˣ, ∀ χ : A →+ ℤ, E.manifold.IsAdmissible (χ.comp incl) → (∀ i, χ (μ i) ≠ 0) →
      ∃ (d : c.closed.manifold.Data c.closed.manifold.basisH) (F : A → ℤ),
        (∀ x, c.closed.manifold.basisH.constr ℤ d.periods (c.closed.manifold.classMap x) =
          (χ (J x) : ℝ)) ∧
        (∀ (u : c.closed.manifold.Field) (hu : IsEndField d.isFrame d.endField u),
          IsMonopoleCount d.isFrame u (d.form u) (F (D (SmoothEulerStructure.mk u
            (isRelativeVectorField_of_contMDiff hu.contMDiff hu.ne_zero))))) ∧
        IsFiniteBelow χ F ∧
        seriesAction (∏ i, (single (-μ i) 1 - 1)) F =
          seriesAction (single (D (SmoothEulerStructure.mk G₀.toFun
              (isRelativeVectorField_nonsingular G₀)) - ∑ i, s i • μ i) (ν : ℤ))
            (mapSeries incl (V.series E (χ.comp incl))) := by
  classical
  choose inclT hinclT using fun a => c.exists_hom_torus (fun {_ _} _ _ h => h.isLinear) a
    (J.comp (integralH1.map ((c.cut T₁).incl (some a))).toAddMonoidHom)
  have hcore : ∀ i, inclT (e i) (c.torusCore T₁ (e i)) = -μ i := fun i => by
    rw [Comparison.Capping.torusCore_eq_coreClass, TorusManifold.coreClass, hinclT]
    exact hcores i
  let proj : A →+ c.closed.manifold.H :=
    c.closed.manifold.classMap.comp (AddEquiv.ofBijective J hJ).symm.toAddMonoidHom
  have hproj : ∀ x, proj (J x) = c.closed.manifold.classMap x := fun x =>
    congrArg c.closed.manifold.classMap ((AddEquiv.ofBijective J hJ).symm_apply_apply x)
  obtain ⟨ν, hν⟩ := exists_fillingEquation hfill V (hV E) c hE
    D hD J incl hincl inclT hinclT e (fun i => -μ i) hcore
    (D (SmoothEulerStructure.mk G₀.toFun (isRelativeVectorField_nonsingular G₀)) -
      ∑ i, s i • μ i)
    fun d r hr dM χ hχ N w v hv => by
      refine c.eq_add_sum_fieldClass_of_exterior (fun {_ _} _ _ h => h.isLinear) g hexterior
        hends (κ := κ) hκb hκ hproj hμ hrange hcharge hlocal incl hincl inclT hinclT
        dM (fun a h0 => hχ a ?_) hr
        (c.exists_standard_gluedField (fun {_ _} _ _ h => h.isLinear) hsign e.injective hσ hr N)
        hG₀
        (fun i => by simp) hv
      obtain ⟨x, hx⟩ := hJ.2 (inclT a (c.torusCore T₁ a))
      rw [← hx, hproj] at h0
      rw [← hx]
      exact (isOfFinAddOrder_iff_eq_zero _).1
        ((χ.comp J).isOfFinAddOrder ((QuotientAddGroup.eq_zero_iff x).1 h0))
  refine ⟨ν, fun χ hχ hμ0 => ?_⟩
  obtain ⟨d, F, hd, hF, hfin, heq⟩ := hν χ hχ fun i => by
    rw [map_neg]
    exact neg_ne_zero.2 (hμ0 i)
  exact ⟨d, F, hd, hF, hfin, heq⟩

/-- **The filling equations of a capping of the piece of a surgery link**, with the translate of
one charged field. -/
theorem exists_filling_of_linkPiece {L : Canon.Link} [NeZero L.numComponents]
    {K : Link (𝓡 3) S3 L.numComponents} (T : Tube K) {T₀ : Tube K}
    {φ : Fin L.numComponents → TorusDiffeomorph} (hφ : ∀ i x y, φ i (x * y) = φ i x * φ i y)
    {b₀ : (K₁ glueSign).Base ((linkPiece T o3).reparam φ)}
    (c : Comparison.Capping ((K₁ glueSign).piece ((linkPiece T o3).reparam φ) b₀))
    {M₀ : TorusManifold} (hM : c.closed.manifold = M₀) [CompactSpace M₀.carrier]
    [ConnectedSpace M₀.carrier] {o : Canon.ManifoldOrientation (𝓡 3) M₀.carrier}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : Canon.SphereThree → M₀.carrier} {σ : Fin L.numComponents → ℝ × ℂ → M₀.carrier}
    (g : L.IsSurgeryGluing o τ ψ σ) {k p q : Fin L.numComponents → ℤ}
    (hT : ∀ i t z, T i (2 * Real.pi * t, z) = toSphereThree (τ i (t, unitPoint (k i * t) * z)))
    (hm : Manifold3.IsSurgeryMap o3 T₀ p q (Manifold.Orientation.ofOther o) ψ)
    (hK : ∀ i t, K i t = toSphereThree (L.curve i ((2 * Real.pi)⁻¹ * t)))
    (hmer : ∀ i, ∃ γ : C(Circle, ↥L.imageᶜ),
      Canon.IsMeridianLoop (Canon.standardOrientation 3) L.image (L.curve i) univ γ ∧
      ∀ z : Circle, toSphereThree (γ z) = T i (0, (z : ℂ)))
    {γ : Fin L.numComponents → C(Circle, M₀.carrier)}
    (hγ : ∀ i (z : Circle), γ i z = ψ (T i (0, (z : ℂ))))
    (j : c.closed.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M₀.carrier)
    (hj : HEq ⇑j (id : M₀.carrier → M₀.carrier))
    (hpiece : ∀ x, j ((c.cut T₁).incl none x) = ψ x.1)
    (e : Fin L.numComponents ≃ c.Tori)
    (hcores : ∀ i, integralH1.map ⟨j, j.continuous⟩
        (integralH1.map ((c.cut T₁).incl (some (e i)))
          (integralH1.map ((c.torusTube T₁ (e i)).comp (zeroSection Circle ℂ))
            integralH1.circleGenerator)) = -integralH1.map (γ i) integralH1.circleGenerator)
    (hsign : ∀ i, 0 < Canon.tubeSign (τ i))
    (hσ : ∀ i, ∃ s : ℤ, ∀ (t : ℝ) (z : ℂ), σ i (t, z) = j ((c.cut T₁).incl (some (e i))
      (c.torusTube T₁ (e i) (Circle.exp (-(2 * Real.pi * t)), z * unitPoint (s * t)))))
    {A : Type v} [AddCommGroup A] {D : SmoothEulerStructure (𝓡 3) M₀.carrier → A}
    (hD : Injective D) (J : integralH1 M₀.carrier →+ A) (hJ : Bijective J)
    {μ : Fin L.numComponents → A}
    (hμ : ∀ i, J (integralH1.map (γ i) integralH1.circleGenerator) = μ i)
    (hrange : ∀ {Y : Type} [TopologicalSpace Y] (f : C(Y, M₀.carrier)),
      Topology.IsOpenEmbedding f → ∀ (K : Set M₀.carrier), IsClosed K → K ⊆ range f →
      ∀ (u u' : M₀.Field) (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
        (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'),
        (∀ q ∉ K, u q = u' q) → ∃ x, D (SmoothEulerStructure.mk u hu) -
          D (SmoothEulerStructure.mk u' hu') = J (integralH1.map f x))
    (hcharge : ∀ (G₁ G₂ : Canon.NonsingularVectorField 3 M₀.carrier)
      (k₁ k₂ : Fin L.numComponents → ℤ),
      L.HasCharge o τ ψ σ G₁ k₁ → L.HasCharge o τ ψ σ G₂ k₂ →
        ∃ m : Fin L.numComponents → ℤ, (∀ i, k₁ i = k₂ i + 2 * m i) ∧
          D (SmoothEulerStructure.mk G₁.toFun (isRelativeVectorField_nonsingular G₁)) -
            D (SmoothEulerStructure.mk G₂.toFun (isRelativeVectorField_nonsingular G₂)) =
              ∑ i, m i • μ i)
    (hlocal : ∀ (W K : Set M₀.carrier), IsOpen W → IsClosed K → K ⊆ W →
      ∀ {a a' b b' : (q : M₀.carrier) → TangentSpace (𝓡 3) q}
        (ha : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a)
        (ha' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a')
        (hb : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
        (hb' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b'),
        (∀ q ∉ K, a q = a' q) → (∀ q ∉ K, b q = b' q) → EqOn a b W → EqOn a' b' W →
          D (SmoothEulerStructure.mk a ha) - D (SmoothEulerStructure.mk a' ha') =
            D (SmoothEulerStructure.mk b hb) - D (SmoothEulerStructure.mk b' hb'))
    (π : (linkPiece T o3).H →+ Fin L.numComponents → ℤ)
    (hπ : ∀ i, π (T.pieceMeridian i) = Pi.single i 1)
    (incl : (linkPiece T o3).H →+ A) (hincl : ∀ i, incl (T.pieceMeridian i) = μ i) :
    ∃ (G₀ : Canon.NonsingularVectorField 3 M₀.carrier) (s : Fin L.numComponents → ℤ) (ν : ℤˣ),
      L.HasCharge o τ ψ σ G₀ (π b₀.1 + 2 • s) ∧
      ∀ χ : A →+ ℤ, (∀ i, χ (incl (T.pieceMeridian i)) ≠ 0) →
        ∃ (d : M₀.Data M₀.basisH) (F : A → ℤ),
          (∀ x, M₀.basisH.constr ℤ d.periods (M₀.classMap x) = (χ (J x) : ℝ)) ∧
          (∀ (u : M₀.Field) (hu : IsEndField d.isFrame d.endField u),
            IsMonopoleCount d.isFrame u (d.form u) (F (D (SmoothEulerStructure.mk u
              (isRelativeVectorField_of_contMDiff hu.contMDiff hu.ne_zero))))) ∧
          IsFiniteBelow χ F ∧
          seriesAction (∏ i, (single (-incl (T.pieceMeridian i)) 1 - 1)) F =
            seriesAction (single (D (SmoothEulerStructure.mk G₀.toFun
                (isRelativeVectorField_nonsingular G₀)) - ∑ i, s i • μ i) (ν : ℤ))
              (mapSeries incl (V.series ((K₁ glueSign).piece ((linkPiece T o3).reparam φ) b₀)
                (χ.comp incl))) := by
  classical
  subst hM
  obtain rfl : j = Diffeomorph.refl (𝓡 3) c.closed.manifold.carrier ∞ :=
    Diffeomorph.ext fun x => congrFun (eq_of_heq hj) x
  have : ConnectedSpace ((linkPiece T o3).reparam φ).carrier := b₀.2.1
  have hpiece' : ∀ x : ((linkPiece T o3).reparam φ).carrier,
      (c.cut T₁).incl none x = ψ x.1 := hpiece
  have hΦ : ⇑((c.cut T₁).incl none) =
      fun x : ((linkPiece T o3).reparam φ).carrier => ψ x.1 := funext hpiece'
  have hexterior : ∀ d : ((linkPiece T o3).reparam φ).Data ((linkPiece T o3).reparam φ).basisH,
      IsExteriorPiece L o σ d.frame ((c.cut T₁).incl none) := fun d => by
    rw [hΦ]
    exact isExteriorPiece_linkPiece g (Equiv.refl _) hT φ hm d.toPreData
  have hends : ∀ d : ((linkPiece T o3).reparam φ).Data ((linkPiece T o3).reparam φ).basisH, ∃ r₀,
      IsTubeEnds σ d.isFrame ((c.cut T₁).incl none) d.exhaustion
        (direction d.isFrame d.endField) r₀ := fun d => by
    rw [hΦ]
    exact exists_isTubeEnds_linkPiece g hT hm hφ d.toPreData
  -- the readings of the piece and of the tori
  let κ : ((linkPiece T o3).reparam φ).H →+ Fin L.numComponents → ℤ := π
  have hκ := linkPiece_hom_reading T hK hmer g φ κ hπ hpiece'
  have hκb : Bijective (κ.comp ((linkPiece T o3).reparam φ).classMap) :=
    bijective_comp_classMap_linkPiece hπ
  have hJmer : ∀ i, J (integralH1.map ((c.cut T₁).incl none) (pieceMeridianH1 T i)) = μ i :=
    fun i => by
      refine Eq.trans (congrArg J ?_) (hμ i)
      rw [pieceMeridianH1, ← integralH1.map_comp_apply]
      refine (integralH1.map_comp_apply _ _ _).symm.trans ?_
      refine congrArg (fun f => integralH1.map f integralH1.circleGenerator)
        (ContinuousMap.ext fun z => ?_)
      refine (hpiece' _).trans (Eq.trans (congrArg ψ ?_) (hγ i z).symm)
      show punctMap T i (((1 : Circle), z), 0) = T i (0, (z : ℂ))
      simp [punctMap]
  have hincl₀ : ∀ x, incl ((linkPiece T o3).classMap x) =
      J (integralH1.map ((c.cut T₁).incl none) x) :=
    hom_comp_classMap_eq_linkPiece
      (F := J.comp (integralH1.map ((c.cut T₁).incl none)).toAddMonoidHom)
      fun i => (hincl i).trans (hJmer i).symm
  obtain ⟨G₀, s, hG₀⟩ := exists_hasCharge_isCentre_linkPiece g hT hm hφ κ
    (fun δ hl s hs => hκ δ hl s fun t => (hpiece' _).trans (hs t)) hπ b₀.2.2
  have hμ' : ∀ x : integralH1 ((linkPiece T o3).reparam φ).carrier,
      J (integralH1.map ((c.cut T₁).incl none) x) =
        ∑ i, κ (((linkPiece T o3).reparam φ).classMap x) i • μ i := fun x =>
    (linkPiece_h1_apply_eq_sum hπ
      (J.comp (integralH1.map ((c.cut T₁).incl none)).toAddMonoidHom) x).trans
      (Finset.sum_congr rfl fun i _ => congrArg _ (hJmer i))
  have hcores' : ∀ i, J (integralH1.map ((c.cut T₁).incl (some (e i)))
      (integralH1.map ((c.torusTube T₁ (e i)).comp (zeroSection Circle ℂ))
        integralH1.circleGenerator)) = -μ i := fun i => by
    rw [← hμ i, ← map_neg]
    exact congrArg J ((DFunLike.congr_fun integralH1.map_id _).symm.trans (hcores i))
  obtain ⟨ν, hν⟩ := exists_filling_of_exterior hfill V hV (A := A)
    (E := (K₁ glueSign).piece ((linkPiece T o3).reparam φ) b₀) c
    (NeZero.ne L.numComponents) g hexterior hends (κ := κ) hκb hκ hD J hJ (μ := μ) hμ' hrange
    hcharge hlocal incl hincl₀ e hcores' hsign hσ (G₀ := G₀) (s := s) hG₀
  refine ⟨G₀, s, ν, hG₀, fun χ hχ => ?_⟩
  have hμ0 : ∀ i, χ (μ i) ≠ 0 := fun i => by
    rw [← hincl]
    exact hχ i
  have h := hν χ ((TorusManifold.isAdmissible_reparam_iff (linkPiece T o3) φ (χ.comp incl)).2
    (T.isAdmissible_of_pieceMeridian (χ.comp incl) hχ)) hμ0
  exact h.imp fun d h' => h'.imp fun F hF' => ⟨hF'.1, hF'.2.1, hF'.2.2.1,
    (congrArg (fun P => seriesAction P F) (Finset.prod_congr rfl fun i _ =>
      congrArg (fun x => single (-x) (1 : ℤ) - 1) (hincl i))).trans hF'.2.2.2⟩

omit hfill hV in
/-- The capping of a surgery on any number of components. -/
private theorem exists_capping_surgery_of_neZero (hK : (K₁ glueSign).Restricts) {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {n : ℕ} [NeZero n] {L : Link (𝓡 3) S3 n} {R : Tube L}
    {g : S3 → Y} (hg : Manifold3.IsSurgeryMap o3 R 0 1 oY g)
    (b : (K₁ glueSign).Base (closedPiece oY))
    (μ : Fin n → C(Circle, Y)) (hμ : ∀ i (z : Circle), μ i z = g (R i (0, (z : ℂ)))) :
    ∃ (φ : Fin n → TorusDiffeomorph) (_ : ∀ i x y, φ i (x * y) = φ i x * φ i y)
      (b₀ : (K₁ glueSign).Base ((linkPiece (R.twist fun _ => 1) o3).reparam φ))
      (c : Comparison.Capping
        ((K₁ glueSign).piece ((linkPiece (R.twist fun _ => 1) o3).reparam φ) b₀))
      (j : c.closed.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y) (e : Fin n ≃ c.Tori),
      c.closed = (K₁ glueSign).piece (closedPiece oY) b ∧ HEq ⇑j (id : Y → Y) ∧
      (∀ x, j ((c.cut T₁).incl none x) = g x.1) ∧
      ∀ i, integralH1.map ⟨j, j.continuous⟩ (integralH1.map ((c.cut T₁).incl (some (e i)))
            (integralH1.map ((c.torusTube T₁ (e i)).comp (zeroSection Circle ℂ))
              integralH1.circleGenerator)) =
          -integralH1.map (μ i) integralH1.circleGenerator ∧
        ∃ s : ℤ, ∀ t θ u : ℝ, j ((c.cut T₁).incl (some (e i)) (c.torusTube T₁ (e i)
            (Circle.exp t, Real.exp (-u) • (Circle.exp θ : ℂ)))) =
          g (R i (s * t + θ, Real.exp (-u) • (Circle.exp (-t) : ℂ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨φ, hφ, b₀, c, j, e, h1, -, h2, h3, h4⟩ :=
    Comparison.exists_capping_surgery T₁ hK hg b μ hμ
  exact ⟨φ, hφ, b₀, c, j, e, h1, h2, h3, h4⟩

omit hfill hV in
/-- A field on the model is pulled back from one on the manifold. -/
private theorem exists_pullback_eq {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [BoundarylessManifold (𝓡∂ 3) M] {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    (Φ : X ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M)
    {Ψ : SmoothEulerStructure (𝓡∂ 3) M ≃ SmoothEulerStructure (𝓡 3) X}
    (hΨ : ∀ u (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u),
      Ψ (SmoothEulerStructure.mk u hu) = SmoothEulerStructure.mk _
        (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := Φ) hu))
    (G : Canon.NonsingularVectorField 3 X) :
    ∃ (v : ∀ x : M, TangentSpace (𝓡∂ 3) x)
      (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v),
      SmoothEulerStructure.mk v hv = Ψ.symm (SmoothEulerStructure.mk G.toFun
        (isRelativeVectorField_nonsingular G)) ∧
      SmoothEulerStructure.pullField (Diffeomorph.refl (𝓡 3) X ∞) _
        (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := Φ) hv) = G := by
  have hv := SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := Φ.symm)
    (isRelativeVectorField_nonsingular G)
  refine ⟨_, hv, (Equiv.eq_symm_apply _).2 ((hΨ _ hv).trans ?_), ?_⟩
  · congr 1
    funext x
    exact SmoothEulerStructure.pullback_diffeomorph_cancel Φ.symm G.toFun x
  · obtain ⟨f, hfc, hf0⟩ := G
    simp only [SmoothEulerStructure.pullField]
    congr 1
    funext x
    refine Eq.trans ?_ (SmoothEulerStructure.pullback_diffeomorph_cancel Φ.symm f x)
    show mfderiv (𝓡 3) (𝓡 3) id x _ = _
    rw [mfderiv_id]
    rfl

open AlgebraicTopology SpinorCocycle in
/-- **The filling equations of surgery presentations**: the hypothesis of
`SeibergWitten.MengTaubes.turaev_of_fillings`, for counts with the signs `hfill`. -/
theorem exists_surgery_fillings (hK : (K₁ glueSign).Restricts) {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∀ (X : Canon.ClosedOrientedManifold 3) [ConnectedSpace X.carrier]
      [SecondCountableTopology X.carrier] (Φ : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M),
      (Manifold.Orientation.ofOther X.orientation).Preserves o Φ →
      ∀ (Ψ : SmoothEulerStructure (𝓡∂ 3) M ≃ SmoothEulerStructure (𝓡 3) X.carrier),
      (∀ u (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u),
        Ψ (SmoothEulerStructure.mk u hu) = SmoothEulerStructure.mk _
          (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := Φ) hu)) →
      ∀ (e : Fin 3 → (x : X.carrier) → TangentSpace (𝓡 3) x)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (μc : singularChain X.carrier 3),
      IsFundamentalCycle (Manifold.Orientation.ofOther X.orientation) μc →
      ∀ (T : TriangulationB M) [Topology.CWComplex (Set.univ : Set M)]
        [Topology.CWComplex.Finite (Set.univ : Set M)] (e₀ : Topology.CWComplex.EulerStructure M)
        (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (m : ℤ),
      (∀ S, SmoothEulerStructure.IsCanonical (𝓡∂ 3) T (δ S +ᵥ e₀) S) →
      Function.Bijective (fun h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) => m • h) →
      (∀ (v v' : ∀ x : X.carrier, TangentSpace (𝓡 3) x)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
        (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
        (c : (singularChainComplexB ℤ M).cycles 1),
        ((singularChainComplexB ℤ M).iCycles 1).hom c = singularChainTransfer Φ.toHomeomorph 1
          (capChain 1 2 3 (cochain (fieldMap he v hv)) μc -
            capChain 1 2 3 (cochain (fieldMap he v' hv')) μc) →
        ((singularChainComplexB ℤ M).homologyπ 1).hom c =
          m • (δ (Ψ.symm (SmoothEulerStructure.mk v hv)) -
            δ (Ψ.symm (SmoothEulerStructure.mk v' hv')))) →
      ∀ (L : Canon.SpatialFramedLink) [NeZero L.numComponents]
        (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
        (ψ : Canon.SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier)
        (hg : L.toLink.IsSurgeryGluing X.orientation τ ψ σ)
        (R : Tube (Link.ofPeriodOne L.toLink (Equiv.refl _)).toSphere),
      R = (Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere →
      ∀ (γ : Fin L.numComponents → C(Circle, X.carrier)),
      L.toLink.HasTubeFramings τ L.framingNumber →
      Manifold3.IsSurgeryMap o3 R 0 1
        (Manifold.Orientation.ofOther X.orientation) ψ →
      (∀ i (z : Circle),
        γ i z = ψ (R i (0, (z : ℂ)))) →
      ∀ (π : (linkPiece (R.twist fun _ => 1)
          o3).H →+ Fin L.numComponents → ℤ),
      (∀ i, π ((R.twist fun _ => 1).pieceMeridian i) = Pi.single i 1) →
      ∀ (incl : (linkPiece (R.twist fun _ => 1)
          o3).H →+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)),
      (∀ i, incl ((R.twist fun _ => 1).pieceMeridian i) =
        singularHomologyCongr ℤ Φ.toHomeomorph 1
          (integralH1.map (γ i) integralH1.circleGenerator)) →
      ∃ (φ₀ : Fin L.numComponents → TorusDiffeomorph)
        (_ : ∀ i x y, φ₀ i (x * y) = φ₀ i x * φ₀ i y)
        (b₀ : (K₁ glueSign).Base ((linkPiece
          (R.twist fun _ => 1) o3).reparam φ₀))
        (v : ∀ x : M, TangentSpace (𝓡∂ 3) x)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v)
        (k d : Fin L.numComponents → ℤ) (ν : ℤˣ),
        L.toLink.HasCharge X.orientation τ ψ σ
          (SmoothEulerStructure.pullField (Diffeomorph.refl (𝓡 3) X.carrier ∞) _
            (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := Φ) hv)) k ∧
        (∀ i, k i = π b₀.1 i + 2 * d i) ∧
        ∀ φ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) →+ ℤ,
          (∀ i, φ (incl ((R.twist fun _ => 1).pieceMeridian i)) ≠ 0) →
          ∃ (D : (closedPiece (Manifold.Orientation.ofOther X.orientation)).Data
              (closedPiece (Manifold.Orientation.ofOther X.orientation)).basisH)
            (F : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) → ℤ),
            (∀ x, (closedPiece (Manifold.Orientation.ofOther X.orientation)).basisH.constr ℤ
                D.periods ((closedPiece (Manifold.Orientation.ofOther X.orientation)).classMap x) =
              (φ (singularHomologyCongr ℤ Φ.toHomeomorph 1 x) : ℝ)) ∧
            HasStructureCounts D Ψ δ F ∧ IsFiniteBelow φ F ∧
            seriesAction (∏ i, (single (-incl ((R.twist fun _ => 1).pieceMeridian i)) 1 - 1)) F =
              seriesAction (single (δ (SmoothEulerStructure.mk v hv) -
                  ∑ i, d i • incl ((R.twist fun _ => 1).pieceMeridian i)) (ν : ℤ))
                (mapSeries incl (V.series ((K₁ glueSign).piece
                  ((linkPiece (R.twist fun _ => 1) o3).reparam φ₀) b₀)
                  (φ.comp incl))) := by
  intro X _ _ Φ _ Ψ hΨ e he μc hμc Tr _ _ e₀ δ m hcan hm hcls L _ τ ψ σ hg R hR γ hτ hψ hγ π hπ
    incl hincl
  classical
  have : CompactSpace (closedPiece (Manifold.Orientation.ofOther X.orientation)).carrier :=
    inferInstanceAs (CompactSpace X.carrier)
  have : ConnectedSpace (closedPiece (Manifold.Orientation.ofOther X.orientation)).carrier :=
    inferInstanceAs (ConnectedSpace X.carrier)
  obtain ⟨mX, hmX⟩ :=
    (closedPiece (Manifold.Orientation.ofOther X.orientation)).exists_isCentre
  obtain ⟨φ₀, hφ₀, b₀, c, j, eT, hclosed, hj, hpiece, hcores⟩ :=
    exists_capping_surgery_of_neZero hK hψ ⟨mX, inferInstance, hmX⟩ γ hγ
  let D : SmoothEulerStructure (𝓡 3) X.carrier →
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) := fun S => δ (Ψ.symm S)
  have hD : Injective D := δ.injective.comp Ψ.symm.injective
  have hcharge := exists_sub_eq_sum_of_hasCharge hcan X Φ hΨ L hg hτ
    (show (Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere.PreservesOrientation o3 from
      hR ▸ hψ.2.1)
    (γ := γ) (fun i z => by rw [hγ, hR]) (μ := fun i => singularHomologyCongr ℤ Φ.toHomeomorph 1
      (integralH1.map (γ i) integralH1.circleGenerator)) fun i => rfl
  have hT : ∀ i t z, (R.twist fun _ => 1) i (2 * Real.pi * t, z) =
      toSphereThree (τ i (t, unitPoint (((1 : ℤ) : ℝ) * t) * z)) := fun i t z => by
    rw [hR]
    exact Tube.twist_toSphere_ofPeriodOne_two_pi hg.tubes (Equiv.refl _) (fun _ => 1) i t z
  have hK' : ∀ i t, (Link.ofPeriodOne L.toLink (Equiv.refl _)).toSphere i t =
      toSphereThree (L.curve i ((2 * Real.pi)⁻¹ * t)) := fun i t => by
    rw [Knot.toSphereThree_eq_stereoInv]
    rfl
  have htw : ∀ i (z : Circle), (R.twist fun _ => 1) i (0, (z : ℂ)) = R i (0, (z : ℂ)) :=
    fun i z => by simp [Tube.twist_apply]
  have hmer : ∀ i, ∃ δ : C(Circle, ↥L.toLink.imageᶜ),
      Canon.IsMeridianLoop (Canon.standardOrientation 3) L.toLink.image (L.curve i) univ δ ∧
      ∀ z : Circle, toSphereThree (δ z) = (R.twist fun _ => 1) i (0, (z : ℂ)) := fun i => by
    obtain ⟨δ, hδ, hδz⟩ := exists_isMeridianLoop_toSphere hg.tubes
      (show (Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere.PreservesOrientation o3 from
        hR ▸ hψ.2.1) i
    exact ⟨δ, hδ, fun z => by rw [htw, hR]; exact hδz z⟩
  have hsign : ∀ i, 0 < Canon.tubeSign (τ i) := fun i => by
    rw [Export.tubeSign_eq_one_of_stereoInv_eq (j := i)
      (show (Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere.PreservesOrientation o3 from
        hR ▸ hψ.2.1) hg.tubes le_rfl fun t z => by
      show Knot.stereoInv (τ i (t, z)) =
        Knot.stereoInv (τ i ((2 * Real.pi)⁻¹ * (2 * Real.pi * t), Knot.radialShrink 0 z))
      rw [inv_mul_cancel_left₀ (by positivity)]
      simp [Knot.radialShrink]]
    norm_num
  have hσ : ∀ i, ∃ s : ℤ, ∀ (t : ℝ) (z : ℂ), σ i (t, z) = j ((c.cut T₁).incl (some (eT i))
      (c.torusTube T₁ (eT i) (Circle.exp (-(2 * Real.pi * t)), z * unitPoint (s * t)))) :=
    fun i => hg.exists_apply_eq_of_exchanged (Equiv.refl _) i
      (F := fun q => j ((c.cut T₁).incl (some (eT i)) (c.torusTube T₁ (eT i) q)))
      (j.continuous.comp (((c.cut T₁).incl (some (eT i))).continuous.comp
        (c.torusTube T₁ (eT i)).continuous))
      (by rw [← hR]; exact (hcores i).2)
  obtain ⟨G₀, d, ν, hG₀, hfillχ⟩ := exists_filling_of_linkPiece hfill V hV
    (L := L.toLink) (R.twist fun _ => 1) hφ₀ c
    (M₀ := closedPiece (Manifold.Orientation.ofOther X.orientation))
    (congrArg Comparison.Piece.manifold hclosed) hg hT hψ hK' hmer
    (fun i z => by rw [htw]; exact hγ i z) j hj hpiece eT (fun i => (hcores i).1) hsign hσ hD
    (singularHomologyCongr ℤ Φ.toHomeomorph 1).toLinearMap.toAddMonoidHom
    (singularHomologyCongr ℤ Φ.toHomeomorph 1).bijective (fun _ => rfl)
    (fun {Y} _ f hf K hK hKf u u' hu hu' h =>
      exists_sub_eq_map_of_eqOn hμc hm (D := D) hcls f hf K hK hKf hu hu' h)
    hcharge
    (fun W K hW hK hKW {a a' b b'} ha ha' hb hb' h1 h2 h3 h4 =>
      sub_eq_sub_of_eqOn_fundamental hμc hm (D := D) hcls W K hW hK hKW ha ha' hb hb' h1 h2 h3 h4)
    π hπ incl hincl
  obtain ⟨v, hv, hSv, hGv⟩ := exists_pullback_eq Φ hΨ G₀
  refine ⟨φ₀, hφ₀, b₀, v, hv, _, d, ν, hGv.symm ▸ hG₀, fun i => by simp, fun χ hχ => ?_⟩
  obtain ⟨dD, F, hd, hF, hfin, heq⟩ := hfillχ χ hχ
  refine ⟨dD, F, hd, hF, hfin, heq.trans ?_⟩
  refine congrArg (fun a => seriesAction (single a (ν : ℤ)) _) ?_
  exact congrArg₂ (· - ·) (congrArg δ hSv.symm)
    (Finset.sum_congr rfl fun i _ => congrArg (d i • ·) (hincl i).symm)

end Surgery

end SeibergWitten.MengTaubes

end
