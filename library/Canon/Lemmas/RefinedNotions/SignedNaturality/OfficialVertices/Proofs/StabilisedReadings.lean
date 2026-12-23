/-
The Floer groups over the integers of stabilised diagrams, read in a theory of necks.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BendReferences
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.JoinedNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.SurfaceNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.StabilisedReadings

/-!
# Stabilisations in a theory of necks

The Floer groups over the integers of the vertices of a based manifold are objects of a theory of
surfaces.  When the surface of a vertex is read on one with a disc, and that of a stabilised vertex
on the surface with a torus in the place of the disc, the isomorphism of the stabilisation is the
map `x ↦ x × {c}` to the path of the connected sum.  This path is joined to a short neck, and so the
isomorphism is the bend morphism.

## Main definitions

* `RefinedNotions.SignedNaturality.StabilisedGroups`: the Floer groups, with stabilisations.
* `RefinedNotions.SignedNaturality.readTuples`: the tuples that are read as generators.

## Main result

* `RefinedNotions.SignedNaturality.StabilisedGroups.exists_stabilisation_comp`: the isomorphism of a
  stabilisation is the bend morphism.
-/

open CategoryTheory Set Metric FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open HeegaardFloer Bruschlinsky FarFloer.ContactIndependence StatementNotions
open FurtherProofs.FloerNaturality hiding vertexIso IsBendHom IsBendNear IsBendOver
open FloerTheory.NaturalityStabilisation FloerAnalysis.PairBlend
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal Polynomial Topology

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Two ways around commuting faces. -/
private theorem comp_eq_of_faces {C : Type*} [Category C] {A A₀ A' B R₀ R₁ R₂ R₃ U W W' V : C}
    {φ : A ⟶ A₀} {y : A₀ ⟶ B} {x : A ⟶ A'} {c₀ : A' ⟶ R₁} {g₀ : R₁ ⟶ R₀} {t₀ : R₀ ⟶ R₃}
    {c₃ : R₃ ⟶ R₂} {d : R₁ ⟶ U} {g₁ : U ⟶ R₂} {b : B ⟶ W'} {t' : W' ⟶ R₀} {t₃ : W' ⟶ R₃}
    {b' : W' ⟶ W} {t : W ⟶ R₂} {a : B ⟶ W} {a₀ : A' ⟶ U} {z : R₂ ⟶ V} {z' : W ⟶ V}
    (key : φ ≫ y ≫ b ≫ t' = x ≫ c₀ ≫ g₀) (h₁ : (g₀ ≫ t₀) ≫ c₃ = d ≫ g₁) (h₂ : t' ≫ t₀ = t₃)
    (h₃ : t₃ ≫ c₃ = b' ≫ t) (h₄ : b ≫ b' = a) (h₅ : c₀ ≫ d = a₀) (h₆ : t ≫ z = z') :
    φ ≫ y ≫ a ≫ z' = x ≫ a₀ ≫ g₁ ≫ z := by
  subst h₂ h₄ h₅ h₆
  simp only [Category.assoc] at h₁ h₃ ⊢
  rw [← reassoc_of% h₁, ← reassoc_of% key, reassoc_of% h₃]

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The tuples that a map carries to the generators of a structure. -/
def readTuples {X : BasedThreeManifold} (s : X.SpinClass) (D : AnalyticDiagram X.orientation)
    {E : PointedDiagram} (Φ : E.Surface → D.Surface) : TupleSystem E :=
  fun _ _ => {x | ∃ y : D.spinGenerators s, Carries Φ x y.1.1}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- They come from the generators of the structure only. -/
theorem mem_spinGenerators_of_mem_readTuples {X : BasedThreeManifold} {s : X.SpinClass}
    {D : AnalyticDiagram X.orientation} {hd : 0 < D.genus + 1 - 1} {E : PointedDiagram}
    {ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
    (h : IsCarriedDiagram (AnalyticBridge.pointed D hd) E ψ.symm)
    {x : (AnalyticBridge.pointed D hd).Generator}
    (hx : ∃ y : D.spinGenerators s, Carries ψ (h.generatorEquiv x).1 y.1.1) :
    x ∈ D.spinGenerators s := by
  obtain ⟨y, hy⟩ := hx
  have h₁ := Carries.symm (h := ψ.symm.toHomeomorph)
    (h.carries_iff.2 (Eq.refl (h.generatorEquiv x)))
  exact (Subtype.ext (h₁.unique hy) : x = y.1) ▸ y.2

variable {X : BasedThreeManifold} {T : SurfaceTheory .hat SignedGroup.{0}}

/-- The Floer groups over the integers of the vertices of a based manifold as objects of a theory of
surfaces, with the isomorphisms of stabilisations.  When the surface of a vertex is read on one with
a disc, and that of a stabilised vertex on the surface with a torus in the place of the disc, the
isomorphism to the group of the path of the connected sum is the map `x ↦ x × {c}`. -/
structure StabilisedGroups (B : SurfaceNecks T) (s : X.SpinClass) extends OwnGroups T s where
  /-- Stabilisations. -/
  crossing {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
    {K : StabilisationDatum n.diagram n.path} {ε : Ioo (0 : ℝ) (1 / 4)}
    {J' : n'.diagram.StructurePath} {k : K.ConnectedSum ε ≃ₜ n'.diagram.Surface}
    (hp : K.IsPlacedBy ε n'.diagram J' k) (hg : n'.diagram.genus = n.diagram.genus + 1)
    (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hK : K.IsGeneralPosition s)
    (hlong : IsLongNeck K ε s J') (hi : IsStabilisedOrientation K ε k o o')
    {m : n.diagram.integralHomology o n.path .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s)}
    (hm : IsInducedBySignedRelation (K.AppendsCrossing ε k) 1 o o' .hat n.path J'
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) m)
    {c : n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' n'.path .hat (n'.diagram.spinGenerators s)}
    (hc : IsSignedStripCount o' J' n'.path c) {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : e.toLinearMap = c ∘ₗ m) {hd : 0 < n.diagram.genus + 1 - 1}
    {hd' : 0 < n'.diagram.genus + 1 - 1}
    {j : CirclePath (E := AnalyticBridge.pointed n'.diagram hd') (spinTuples s n'.diagram)
      (FloerAnalysis.Isotopy.isDiagramFamily_lower _)
      (FloerAnalysis.Isotopy.isDiagramFamily_upper _)
      (AnalyticBridge.pointed n'.diagram hd').crosses (ownSurface n' hd')} (hj : j.2.1 = J')
    {E : PointedDiagram} {N : NeckPlace E} {i : Fin E.k} {b : BoundaryCoordinates E.Surface 1}
    {hb : IsShrunkCoordinate b N.coord (1 / 2)} (h₀ : IsClassOver b 0 0)
    {ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface}
    {ψ' : ModelSurface b ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
    (hold : ∀ x, ψ x ∉ K.chart.symm '' ball 0 1 → ψ' (oldMap b x) = k (K.oldPart ε (ψ x)))
    (hlower : ψ' '' (newMap b '' range torusLower) = k '' (K.newPart ε '' range K.lowerCircle))
    (hupper : ψ' '' (newMap b '' range torusUpper) = k '' (K.newPart ε '' range K.upperCircle))
    {S : TupleSystem E} {a₁ b₁ : CircleFamily E} (hNa : N.Misses a₁) (hNb : N.Misses b₁)
    {ha : IsDiagramFamily E a₁} {hb₁ : IsDiagramFamily E b₁} {hx : CurveFamily.Crosses a₁ b₁}
    {Z : MarkedSurface E.Surface} {r : CirclePath S ha hb₁ hx Z} {S' : TupleSystem (N.model hb)}
    {ha' : IsDiagramFamily (N.model hb) (N.addCircle hb a₁ torusLower)}
    {hb' : IsDiagramFamily (N.model hb) (N.addCircle hb b₁ torusUpper)}
    {hx' : CurveFamily.Crosses (N.addCircle hb a₁ torusLower) (N.addCircle hb b₁ torusUpper)}
    {Z' : MarkedSurface (N.model hb).Surface}
    {q : CirclePath (E := N.model hb) S' ha' hb' hx' Z'}
    (hr : IsCarried (P := AnalyticBridge.pointed n.diagram hd) ψ.symm (ownPath n hd) r)
    (hq : IsCarried (P := AnalyticBridge.pointed n'.diagram hd') (Q := N.model hb) ψ'.symm j q)
    (hS : ∀ x, hr.diagram.generatorEquiv x ∈ {x | x.1 ∈ S a₁ b₁} → x ∈ n.diagram.spinGenerators s)
    (hS' : ∀ x, hq.diagram.generatorEquiv x ∈ {x | x.1 ∈ S' (N.addCircle hb a₁ torusLower)
      (N.addCircle hb b₁ torusUpper)} → x ∈ n'.diagram.spinGenerators s) {hk hS₀} :
    ∃ g, (B.on hb i h₀).IsNeck (AngleTorus.mk 1 1) r q g ∧
      ∀ h₁ h₂, officialHom e ≫ (iso ho' hd').hom ≫
          ((T.on (AnalyticBridge.pointed n'.diagram hd') (0 : Fin 1) 0).pathIso hk hS₀
            (ownPath n' hd') j).hom ≫
            T.carry (Q := N.model hb) (0 : Fin 1) i (κ := 0) (κ' := 0) hq h₂ =
        (iso ho hd).hom ≫ T.carry (0 : Fin 1) i (κ := 0) (κ' := 0) hr h₁ ≫ g

variable {s : X.SpinClass} {B : SurfaceNecks T} (G : StabilisedGroups B s)
  {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
  {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
  {K : StabilisationDatum n.diagram n.path} {ε : Ioo (0 : ℝ) (1 / 4)}
  {J' : n'.diagram.StructurePath} {k : K.ConnectedSum ε ≃ₜ n'.diagram.Surface}
  (hp : K.IsPlacedBy ε n'.diagram J' k) (hgen : n'.diagram.genus = n.diagram.genus + 1)
  (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hK : K.IsGeneralPosition s)
  (hlong : IsLongNeck K ε s J') (hi : IsStabilisedOrientation K ε k o o')
  {m : n.diagram.integralHomology o n.path .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
    n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s)}
  (hm : IsInducedBySignedRelation (K.AppendsCrossing ε k) 1 o o' .hat n.path J'
    (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) m)
  {c : n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s) →ₗ[ℤ[X]]
    n'.diagram.integralHomology o' n'.path .hat (n'.diagram.spinGenerators s)}
  (hc : IsSignedStripCount o' J' n'.path c) {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
  (he : e.toLinearMap = c ∘ₗ m) {hd : 0 < n.diagram.genus + 1 - 1}
  {hd' : 0 < n'.diagram.genus + 1 - 1} {E : PointedDiagram} {N : NeckPlace E} {i : Fin E.k}
  {b : BoundaryCoordinates E.Surface 1} {hb : IsShrunkCoordinate b N.coord (1 / 2)}
  {h₀ : IsClassOver b 0 0} {ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface}
  {ψ' : ModelSurface b ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
  (hold : ∀ x, ψ x ∉ K.chart.symm '' ball 0 1 → ψ' (oldMap b x) = k (K.oldPart ε (ψ x)))
  (hlower : ψ' '' (newMap b '' range torusLower) = k '' (K.newPart ε '' range K.lowerCircle))
  (hupper : ψ' '' (newMap b '' range torusUpper) = k '' (K.newPart ε '' range K.upperCircle))

namespace StabilisedGroups

include hp hgen hs hK hlong hi hm hc he hold hlower hupper in
/-- The map `x ↦ x × {c}` to the path of the connected sum. -/
theorem exists_isNeck {a₁ b₁ : CircleFamily E} (hNa : N.Misses a₁) (hNb : N.Misses b₁)
    {ha : IsDiagramFamily E a₁} {hb₁ : IsDiagramFamily E b₁} {hx : CurveFamily.Crosses a₁ b₁}
    {Z : MarkedSurface E.Surface} {r : CirclePath (readTuples s n.diagram ψ) ha hb₁ hx Z}
    {ha' : IsDiagramFamily (N.model hb) (N.addCircle hb a₁ torusLower)}
    {hb' : IsDiagramFamily (N.model hb) (N.addCircle hb b₁ torusUpper)}
    {hx' : CurveFamily.Crosses (N.addCircle hb a₁ torusLower) (N.addCircle hb b₁ torusUpper)}
    {Y Y' : MarkedSurface (N.model hb).Surface}
    {w : CirclePath (E := N.model hb) (readTuples s n'.diagram ψ') ha' hb' hx' Y}
    {q : CirclePath (E := N.model hb) (readTuples s n'.diagram ψ') ha' hb' hx' Y'}
    (hr : IsCarried (P := AnalyticBridge.pointed n.diagram hd) ψ.symm (ownPath n hd) r)
    (hw : IsCarried (P := AnalyticBridge.pointed n'.diagram hd') (Q := N.model hb) ψ'.symm
      (ownPath n' hd') w) (H : IsDiagramMarking (withCircles ha' hb' hx') n'.diagram ψ')
    (hq : ∃ k : Y'.Carrier ≃ₜ n'.diagram.Surface,
      (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k.symm) ∧
        (∀ x, k (Y'.map x) = ψ' x) ∧ IntertwinesPaths k q.2.1 J') {hk hS hord} :
    ∃ g, (B.on hb i h₀).IsNeck (AngleTorus.mk 1 1) r q g ∧
      ∀ h₁ h₂, officialHom e ≫ (G.iso ho' hd').hom ≫ T.carry (Q := N.model hb) (0 : Fin 1) i
          (κ := 0) (κ' := 0) hw h₂ ≫ ((T.on (N.model hb) i 0).transport hk hS hord w q).hom =
        (G.iso ho hd).hom ≫ T.carry (0 : Fin 1) i (κ := 0) (κ' := 0) hr h₁ ≫ g := by
  let H₀ := isDiagramMarking_refl (n := n'.diagram) (hd := hd')
  obtain ⟨A₁, hA₁⟩ := H₀.exists_data
  let j : CirclePath (E := AnalyticBridge.pointed n'.diagram hd') (spinTuples s n'.diagram)
      (FloerAnalysis.Isotopy.isDiagramFamily_lower _)
      (FloerAnalysis.Isotopy.isDiagramFamily_upper _)
      (AnalyticBridge.pointed n'.diagram hd').crosses (ownSurface n' hd') :=
    ⟨A₁, H₀.path J', hA₁ _ hlong.2.1, H₀.isLowRegular (isLowRegular_of_isLongNeck hlong hd'
      (by norm_num) ENNReal.ofNat_ne_top) fun x hx => ⟨x, hx, (carries_id_iff _ _).2 rfl⟩⟩
  have hcar : IsCarried (P := AnalyticBridge.pointed n'.diagram hd') (Q := N.model hb) ψ'.symm j
      q := isCarried_of_isDiagramMarking (Q := N.model hb) hk H (fun x {y} hy => ⟨x, hy⟩) hq
  have hord' := hcar.diagram.hasDomainOrder hcar.mem hord
  have hcl := isClassClosed_spinGenerators' hd' s
  obtain ⟨g, hg, key⟩ := G.crossing ho ho' hp hgen hs hK hlong hi hm hc he (j := j) rfl h₀
    hold hlower hupper hNa hNb hr hcar
    (fun x hx => mem_spinGenerators_of_mem_readTuples hr.diagram hx)
    (fun x hx => mem_spinGenerators_of_mem_readTuples hcar.diagram hx) (i := i) (hk := rfl)
    (hS₀ := hord'.isDiscSetting hcl)
  refine ⟨g, hg, fun h₁ h₂ => Eq.trans ?_ (key h₁ h₂)⟩
  have e₁ := T.transport_comp_carry (P := AnalyticBridge.pointed n'.diagram hd') (Q := N.model hb)
    (m := (0 : Fin 1)) (m' := i) (κ := 0) (κ' := 0) (Φ := ψ'.symm) (ha' := ha') (hb' := hb')
    (hx' := hx') (S' := readTuples s n'.diagram ψ') hw hcar h₂ (hk := rfl) (hS := hcl)
    (hord := hord') (hk' := hk) (hS' := hS) (hord' := hord)
  exact (congrArg (officialHom e ≫ (G.iso ho' hd').hom ≫ ·) e₁.symm).trans
    (congrArg (fun t : (T.on (AnalyticBridge.pointed n'.diagram hd') (0 : Fin 1) 0).obj
      (ownPath n' hd') ≅ _ => officialHom e ≫ (G.iso ho' hd').hom ≫ t.hom ≫ _)
        ((T.on _ (0 : Fin 1) 0).transport_eq_pathIso _ j))

variable {S : TupleSystem E} {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) →
    Set (Fin n) → Prop} {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hb)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hb)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hb)} {hB : N.Bends hb i S Q a₀ b₀ S' Q' a₀' b₀'}
  (hQ' : IsSidedClass (E := N.model hb) i S' Q')
  (hR' : HasReferences (E := N.model hb) i Q' a₀' b₀') (hk : E.k = 1)
  {u : CircleVertex i .hat S Q a₀ b₀} (hru : IsReadVertex n ψ u) (hu : u.IsGood N)
  {v : CircleVertex (E := N.model hb) i .hat S' Q' a₀' b₀'}
  {g : (T.on E i 0).complex u ⟶ (T.on (N.model hb) i 0).complex v}
  (H : IsDiagramMarking (hu.place.model hb) n'.diagram ψ')
  {p q : PositiveDatum (D := hu.place.model hb)
    {x | ∃ y : n'.diagram.spinGenerators s, Carries ψ' x.1 y.1.1}} (hj : p.IsJoined q)
  (hpath : ∃ k : p.surface.Carrier ≃ₜ n'.diagram.Surface,
    (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k.symm) ∧
      (∀ x, k (p.surface.map x) = ψ' x) ∧ IntertwinesPaths k p.path J')
  (hlow : IsLowRegular (D := markedDiagram (hu.place.model hb) p.surface) 3
    (markedGenerator (hu.place.model hb) p.surface ''
      {x | ∃ y : n'.diagram.spinGenerators s, Carries ψ' x.1 y.1.1}) p.path)
  (hw : IsReadVertex n' ψ' (hu.bend hB (H.vertexDatum (n := n') (hu.gens S'))))
  (hg : (B.on hb i h₀).IsBendNear hB hQ' hR' hu q.data q.path v g)

include hp hgen hs hK hlong hi hm hc he hold hlower hupper hj hpath hlow hg in
/-- The isomorphism of a stabilisation when the path of the connected sum is joined to a short
neck. -/
theorem comp_of_isJoined (h₁ h₂) :
    officialHom e ≫ (G.iso ho' hd').hom ≫ T.carry (Q := N.model hb) (0 : Fin 1) i
        (κ := 0) (κ' := 0) (isCarried_ownPath hd' hk hw) h₂ ≫
          ((T.on (N.model hb) i 0).vertexIso hQ' hR'
            (hu.bend hB (H.vertexDatum (n := n') (hu.gens S'))) v).hom =
      (G.iso ho hd).hom ≫
        T.carry (0 : Fin 1) i (κ := 0) (κ' := 0) (isCarried_ownPath hd hk hru) h₁ ≫ g := by
  have hF := N.isDiagramFamily_addCircle hb u.isLower u.isUpper u.crosses hu.lower hu.upper
  let G₂ : Set (hu.place.model hb).Generator :=
    {x | ∃ y : n'.diagram.spinGenerators s, Carries ψ' x.1 y.1.1}
  have hcl : FloerAnalysis.FlavourLevels.IsClassClosed (hu.place.model hb) G₂ :=
    isClassClosed_of_readsGenerators H hk fun _ => Iff.rfl
  have hbig := (hQ'.isSided (hB.pair hu.lower hu.upper hu.strong)).isStrong (i := 0) (j := 1)
    (ha := hF.1) (hb := hF.2.1) (hx := hF.2.2) (by simp) (by simp)
  have hsub' : ∀ x : (hu.place.model hb).Generator, x ∈ G₂ → x ∈ hu.gens S' :=
    fun x ⟨_, hy⟩ => hw.mem _ hy
  have hord : HasDomainOrder (hu.place.model hb) G₂ := fun x hx y hy =>
    hbig.2 x (hsub' x hx) y (hsub' y hy)
  have hsub : ∀ x : (withCircles u.isLower u.isUpper u.crosses).Generator,
      x.1 ∈ readTuples s n.diagram ψ u.lower u.upper → x.1 ∈ S u.lower u.upper :=
    fun x ⟨y, hy⟩ => hru.mem y hy
  -- the parts of the paths
  let r₁ : CirclePath (readTuples s n.diagram ψ) u.isLower u.isUpper u.crosses u.surface :=
    ⟨u.path.1, u.path.2.1, u.path.2.2.1, fun x hx y hy =>
      u.path.2.2.2 x (image_mono hsub hx) y (image_mono hsub hy)⟩
  let w := hu.bend hB (H.vertexDatum (n := n') (hu.gens S'))
  let w₁ : CirclePath (E := N.model hb) (readTuples s n'.diagram ψ') hF.1 hF.2.1 hF.2.2 w.surface :=
    ⟨w.path.1, w.path.2.1, w.path.2.2.1, fun x hx y hy =>
      w.path.2.2.2 x (image_mono hsub' hx) y (image_mono hsub' hy)⟩
  let r₀ : CirclePath (E := N.model hb) (readTuples s n'.diagram ψ') hF.1 hF.2.1 hF.2.2 p.surface :=
    ⟨p.data, p.path, p.isPath, hlow⟩
  have hr₁ : IsCarried (P := AnalyticBridge.pointed n.diagram hd) ψ.symm (ownPath n hd) r₁ :=
    isCarried_of_isDiagramMarking hk hru.marking (fun x {y} hy => ⟨x, hy⟩) hru.path
  have hw₁ : IsCarried (P := AnalyticBridge.pointed n'.diagram hd') (Q := N.model hb) ψ'.symm
      (ownPath n' hd') w₁ :=
    isCarried_of_isDiagramMarking (Q := N.model hb) hk H (fun x {y} hy => ⟨x, hy⟩) hw.path
  obtain ⟨g₀, hg₀, key⟩ := G.exists_isNeck ho ho' hp hgen hs hK hlong hi hm hc he hold hlower hupper
    hu.lower hu.upper (i := i) (h₀ := h₀) (q := r₀) hr₁ hw₁ H hpath
    (hk := hk) (hS := hcl) (hord := hord)
  -- near the short neck
  obtain ⟨O, hO, hneck⟩ := (B.on hb i h₀).exists_isNeck_of_isJoined (ha' := hF.1) (hb' := hF.2.1)
    (hx' := hF.2.2) (S' := readTuples s n'.diagram ψ') hj (q := r₀.2) rfl hg₀
    (hk := hk) (hS := hcl) (hord := hord)
  obtain ⟨O₁, hO₁, hg⟩ := hg
  obtain ⟨r₂, hr₂, hr₂'⟩ := exists_lowPath_mem (D := hu.place.model hb) (hu.gens S')
    q.isPath (Filter.inter_mem hO hO₁)
  obtain ⟨g₁, hg₁, rfl⟩ := hg r₂ hr₂'
  let r₃ : CirclePath (E := N.model hb) (readTuples s n'.diagram ψ') hF.1 hF.2.1 hF.2.2 q.surface :=
    ⟨q.data, r₂.1, r₂.2.1, fun x hx y hy =>
      r₂.2.2 x (image_mono hsub' hx) y (image_mono hsub' hy)⟩
  have hg₃ := hneck r₃.2 hr₂
  have hc₁ : IsCarried (.refl _ _ _) r₁ u.path := isCarried_of_isCopy hk (.refl _) hsub
    (isClassClosed_of_readsGenerators hru.marking hk fun _ => Iff.rfl)
  have hc₃ : IsCarried (P := N.model hb) (Q := N.model hb) (.refl _ _ _) r₃
      (hu.bend hB ⟨q.data, r₂⟩).path := isCarried_of_isCopy (Q := N.model hb) hk (.refl _) hsub' hcl
  have hcw : IsCarried (P := N.model hb) (Q := N.model hb) (.refl _ _ _) w₁ w.path :=
    isCarried_of_isCopy (Q := N.model hb) hk (.refl _) hsub' hcl
  have hz : ∀ {P P' : PointedDiagram} {Ψ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P'.Surface} {L},
      AgreeOn Ψ L 0 0 := fun l _ => by rw [map_zero, map_zero, map_zero]
  have f₁ := B.comp_carry (X := ⟨.refl _ _ _, MOV.isOrientationPreservingOn_refl E, rfl⟩)
    (X' := ⟨.refl _ _ _, MOV.isOrientationPreservingOn_refl (N.model hb), rfl⟩) (θ := id) (s := 1)
    h₀ h₀ (.inl ⟨rfl, rfl⟩) (fun x hx => ⟨hx, (one_mul _).symm⟩) (fun _ _ => rfl) (fun _ _ => rfl)
    hu.lower hu.upper hc₁ hc₃ hz hz hg₃ hg₁
  have f₂ := congrArg Iso.hom ((T.on (N.model hb) i 0).transport_trans (ha := hF.1) (hb := hF.2.1)
    (hx := hF.2.2) (S := readTuples s n'.diagram ψ') (hk := hk) (hS := hcl) (hord := hord) w₁ r₀ r₃)
  have f₃ := T.transport_comp_carry (P := N.model hb) (Q := N.model hb) (m := i) (m' := i) (κ := 0)
    (κ' := 0) (ha := hF.1) (hb := hF.2.1) (hx := hF.2.2) (ha' := hF.1) (hb' := hF.2.1)
    (hx' := hF.2.2) (S := readTuples s n'.diagram ψ') (S' := S') hcw hc₃ hz (hk := hk) (hS := hcl)
    (hord := hord) (hk' := hk) (hS' := hbig.1) (hord' := hbig.2)
  have f₄ := T.carry_comp (Q := N.model hb) (R := N.model hb) (m := (0 : Fin 1)) (m' := i)
    (m'' := i) (κ := 0) (κ' := 0) (κ'' := 0) hw₁ hcw (isCarried_ownPath hd' hk hw) hz hz h₂
  have f₅ := T.carry_comp (m := (0 : Fin 1)) (m' := i) (m'' := i) (κ := 0) (κ' := 0) (κ'' := 0)
    hr₁ hc₁ (isCarried_ownPath hd hk hru) hz hz h₁
  have f₆ := (congrArg (· ≫ ((T.on (N.model hb) i 0).vertexIso hQ' hR' (hu.bend hB ⟨_, r₂⟩) v).hom)
    (((T.on (N.model hb) i 0).isEdgeRelation_vertexIso hQ' hR').transport w ⟨_, r₂⟩
      (hk := hk) (hS := hbig.1) (hord := hbig.2) (hB.pair hu.lower hu.upper hu.strong)).symm).trans
      ((T.on (N.model hb) i 0).vertexIso_comp hQ' hR' w (hu.bend hB ⟨_, r₂⟩) v)
  exact comp_eq_of_faces (key hz hz) f₁ f₂ f₃ f₄ f₅ f₆

variable {L : NeckPlace E} (hQ : IsSidedClass i S Q) (hψ : IsOrientationPreservingOn ψ univ)
  (hn : ψ (E.w i) = n.diagram.basepoint) (hE : E.d = n.diagram.genus + 1 - 1)
  {χ : C(n.diagram.Surface, AddCircle (1 : ℝ)) →+ ℝ}
  (hχ : IsChernFunction n.diagram.inclusion X.orientation s χ)
  (C : IsCarriedSystem (P := AnalyticBridge.pointed n.diagram hd) ψ.symm (0 : Fin 1)
    (spinTuples s n.diagram) (fun {_} => IsGuardedSetting χ (0 : Fin 1) n.diagram.lower
      n.diagram.upper) n.diagram.lower n.diagram.upper i S Q a₀ b₀)
  {N₂ : NeckPlace (AnalyticBridge.pointed n.diagram hd)}
  (hN₂ : (N₂.coord.coord 0).source = K.chart.symm '' ball 0 1 ∧
    ∀ x ∈ (N₂.coord.coord 0).source, N₂.coord.coord 0 x = 4 * K.chart x) {r : ℝ}
  (hr : IsShrunkCoordinate N.coord L.coord r) (hL : IsMatched L.coord N₂.coord ψ)
  (hu' : (ownVertex hψ hk hn hE hχ C hQ n.isAdmissible).IsGood N)

include hp hgen hs hK hlong hi hm hc he hN₂ hr hL in
/-- **The isomorphism of a stabilisation is the bend morphism.** -/
theorem exists_stabilisation_comp {g}
    (hg : (B.on hb i h₀).IsBendHom hB hQ' hR' hu' v g) :
    ∃ (ψ' : ModelSurface b ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface)
      (w : CircleVertex (E := N.model hb) i .hat S' Q' a₀' b₀') (hw : IsReadVertex n' ψ' w),
      (∀ x ∉ (L.coord.coord 0).source, ψ' (oldMap b x) = k (K.oldPart ε (ψ x))) ∧
      ψ' '' (newMap b '' range torusLower) = k '' (K.newPart ε '' range K.lowerCircle) ∧
      ψ' '' (newMap b '' range torusUpper) = k '' (K.newPart ε '' range K.upperCircle) ∧
      ∀ h₁ h₂, officialHom e ≫ (G.iso ho' hd').hom ≫ T.carry (Q := N.model hb) (0 : Fin 1) i
          (κ := 0) (κ' := 0) (isCarried_ownPath hd' hk hw) h₂ ≫
            ((T.on (N.model hb) i 0).vertexIso hQ' hR' w v).hom =
        (G.iso ho hd).hom ≫ T.carry (0 : Fin 1) i (κ := 0) (κ' := 0) (isCarried_ownPath hd hk
          (isReadVertex_ownVertex hψ hk hn hE hχ C hQ n.isAdmissible)) h₁ ≫ g := by
  obtain ⟨c₁, hr₁, -⟩ := exists_isShrunkCoordinate N₂.coord N₂.target hr.pos hr.le_one
  let N₁ : NeckPlace (AnalyticBridge.pointed n.diagram hd) :=
    ⟨c₁, hr₁.target, disjoint_source_of_shrunk hr₁ N₂.disjoint⟩
  have hN : IsMatched N.coord N₁.coord ψ := hL.shrunk hr hr₁
  set S₀ : Set (AnalyticBridge.pointed n.diagram hd).Generator :=
    {x | ∃ y : n.diagram.spinGenerators s, y.1.1 = x.1}
  have hS₀ : ∀ x, x ∈ S₀ ↔ ∃ y : n.diagram.spinGenerators s, y.1.1 = x.1 := fun x => Iff.rfl
  obtain ⟨P, A₀, l₀, hP, hl₀, hl⟩ := exists_isJoined_official K N₂ hN₂ (N₁ := N₁) hr₁ hS₀ ε
    (fun ε' hε' => by
      obtain ⟨η, hη, hdiscs⟩ := hlong.2.2 ε' ε'.2.1 hε'
      obtain rfl := Subtype.ext hη
      exact fun x' ⟨x, hx, hxx⟩ y' ⟨y, hy, hyy⟩ => (hdiscs x hx y hy x' y' hxx hyy).2.1)
    (U := {y | 3 ≤ ‖centredLift y‖}) fun _ h => h
  obtain ⟨δ, hδ, hbend⟩ := hg _ le_norm_centredLift_mem_nhds A₀ 1 ⟨one_pos, le_rfl⟩ P hP
  obtain ⟨t, ht, htb⟩ := exists_exp_neg_half_lt (lt_min hδ hl₀)
  have hpos : 0 < Real.exp (-t) / 2 := by positivity
  obtain ⟨c', hc', -⟩ := exists_isShrunkCoordinate N₁.coord N₁.target hpos (by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 ht)
    linarith)
  obtain ⟨φ, hφ, p, q, hpX, hpJ, hold, hlower, hupper, hshort, hj⟩ :=
    hl _ (htb.trans_le (min_le_right _ _)) c' hc'
  have hc₁ := isShrunkCoordinate_trans hr₁ hc'
  obtain ⟨κ, hκ, H⟩ : ∃ κ : (N₁.model hc').Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface,
      (∀ y, κ y = k (φ y)) ∧ IsDiagramMarking (N₁.model hc') n'.diagram κ :=
    exists_isDiagramMarking_of_isPlacedBy hp hc₁ hφ hold hlower hupper
  have hread : ReadsGenerators n'.diagram s κ (N₁.generators hc' S₀) :=
    readsGenerators_of_isPlacedBy hp hc₁ hold hlower hupper hS₀ hκ H
  have hcopy : IsCopy (H.path J') p.path := by
    obtain ⟨X', A, Q, h1, h2⟩ := p
    obtain rfl : X' = _ := hpX
    obtain rfl := eq_of_heq hpJ
    exact isCopy_of_isPlacedBy hp hc₁ hκ H hφ
  have hover := IsShortNeck.isNeckOver_imageCircles (N := hu'.place) hψ hk hn hE hb hN ht hc'
    (heq_ownVertex hψ hk hn hE hχ C hQ n.isAdmissible).1
    (heq_ownVertex hψ hk hn hE hχ C hQ n.isAdmissible).2 le_rfl hshort
  have hread₀ := isReadVertex_ownVertex hψ hk hn hE hχ C hQ n.isAdmissible
  have C₁ := isCarriedDiagram_diagramPlace (N := hu'.place) hψ hk hn hE hb hN ht hc'
  have hS₁ : ∀ x ∈ N₁.generators hc' S₀, C₁.symm.generatorEquiv x ∈ hu'.gens S' := fun x hx =>
    mem_gens_of_mem (hB := hB) hread₀ C₁
      (fun hx => carries_diagramPlace (N := hu'.place) hψ hk hn hE hb hN ht hc' hx) hS₀ hx
  obtain ⟨A, hA, -⟩ := C₁.exists_data q.data
  have hnear := hbend _ ⟨hpos, htb.trans_le (min_le_left _ _)⟩ _ _ hover A
    (hA q.surface q.path q.isPath)
  -- the generators of the structure
  set Φ := ((diagramPlace (N := hu'.place) hψ hk hn hE hN ht hc').surface hb).map with hΦ
  have H' : IsDiagramMarking (hu'.place.model hb) n'.diagram (Φ.trans κ) := H.of_carried C₁
  let G₂ : Set (hu'.place.model hb).Generator :=
    {x | ∃ y : n'.diagram.spinGenerators s, Carries (Φ.trans κ) x.1 y.1.1}
  have hcl : FloerAnalysis.FlavourLevels.IsClassClosed (hu'.place.model hb) G₂ :=
    isClassClosed_of_readsGenerators H' hk fun _ => Iff.rfl
  have hT : ∀ x ∈ G₂, ∃ y ∈ N₁.generators hc' S₀, Carries Φ x.1 y.1 := fun x ⟨y, hy⟩ =>
    ⟨C₁.generatorEquiv x, (hread _).2 ⟨y, carries_of_comp_eq rfl (C₁.carries_iff.2 rfl) hy⟩,
      C₁.carries_iff.2 rfl⟩
  obtain ⟨A', hA', -⟩ := C₁.exists_data p.data
  have hj₂ := hj.through C₁.orientation C₁.d_eq C₁.lower C₁.upper
    (fun x hx y hxy => (hcl x y hxy).1 hx) hT
    (fun m => ⟨⟨0, by rw [C₁.one']; exact one_pos⟩, (C₁.basepoint m _).symm⟩) (hA' _ _ p.isPath)
    (hA _ _ q.isPath)
  have hlow : IsLowRegular (D := markedDiagram (N₁.model hc') H.surface) 3
      (markedGenerator (N₁.model hc') H.surface '' N₁.generators hc' S₀) (H.path J') :=
    H.isLowRegular (isLowRegular_of_isLongNeck hlong H.genus_pos (by norm_num)
      ENNReal.ofNat_ne_top) fun x hx => let ⟨y, hy⟩ := (hread x).1 hx; ⟨y.1, y.2, hy⟩
  -- the surface of the second system
  have hold₁ : ∀ x ∉ (L.coord.coord 0).source,
      Φ.trans κ (oldMap b x) = k (K.oldPart ε (ψ x)) := fun x hx => by
    refine (congrArg κ (diagramPlace_oldMap (N := hu'.place) hψ hk hn hE hb hN ht hc'
      fun h => hx ((hr.mem_source x).1 h).1)).trans
        ((hκ _).trans (congrArg k (hold _ fun h => hx ?_)))
    exact ψ.symm_apply_apply x ▸ hL.symm.mem_source _ h
  have hnew : ∀ {V : Set AngleTorus} {V' : Set (K.ConnectedSum ε)},
      Disjoint (torusCoordinates.coord 0).source V → (φ ∘ newMap c') '' V = V' →
        Φ.trans κ '' (newMap b '' V) = k '' V' := fun {V V'} hV hV' => by
    refine (image_image _ _ _).trans ((image_congr fun y hy => (congrArg κ (diagramPlace_newMap
      (N := hu'.place) hψ hk hn hE hb hN ht hc' ?_)).trans (hκ _)).trans
        ((image_image k _ _).symm.trans (congrArg _ hV')))
    rw [newMap_source b hb.target]
    exact notMem_small_disc torusCoordinates (disjoint_right.1 hV hy)
  have hlower₁ := hnew disjoint_torusCoord_source.1 hlower
  have hupper₁ := hnew disjoint_torusCoord_source.2 hupper
  have hw := isReadVertex_bend (hB := hB) C₁ H hread hS₁
  refine ⟨_, _, hw, hold₁, hlower₁, hupper₁, fun h₁ h₂ => ?_⟩
  refine G.comp_of_isJoined ho ho' hp hgen hs hK hlong hi hm hc he
    (fun x hx => hold₁ x fun h => hx (hN₂.1 ▸ hL.mem_source x h)) hlower₁ hupper₁ hQ' hR' hk hread₀
    hu' H' hj₂ ?_ (isLowRegular_through C₁.orientation C₁.d_eq C₁.lower C₁.upper hT
      (hcopy.isLowRegular hlow)) hw hnear h₁ h₂
  obtain ⟨X', A, Q, h1, h2⟩ := p
  obtain rfl : X' = _ := hpX
  obtain rfl := eq_of_heq hpJ
  have e : n'.diagram.genus + 1 - 1 = n.diagram.genus + 1 := H.points_eq
  exact ⟨k, ⟨hp.1, hp.2.1⟩, fun p => (hκ _).symm,
    (C₁.intertwinesPaths (Y := ⟨K.ConnectedSum ε, φ, hφ⟩) (K.path ε)).comp hp.2.2.1
      (exists_diffeomorph_carries_of_mdifferentiable (h := Homeomorph.refl (K.ConnectedSum ε))
        mdifferentiable_id mdifferentiable_id C₁.d_eq)
      (exists_diffeomorph_carries_of_mdifferentiable hp.1 hp.2.1 e)⟩

end StabilisedGroups

end RefinedNotions.SignedNaturality

end
