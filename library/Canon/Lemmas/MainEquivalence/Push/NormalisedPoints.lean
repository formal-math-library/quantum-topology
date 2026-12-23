import Canon.Lemmas.MainEquivalence.Hecke.FramesAfterExtension
import Canon.Lemmas.MainEquivalence.Push.Frames
import Canon.Lemmas.MainEquivalence.Push.SectionOrders
import Canon.Lemmas.MainEquivalence.Torsors.ExistsNormalised
import Canon.MainEquivalence.NormalisedPush

/-!
# Normalised framed points exist

Let `V₀` be the push of a torus bundle `V` along a section of a line with zeros at points of the
curve apart from each other. After an extension of the parameters `V` has normalised frames on the
discs at the points, and the line has frames in which the section is a power of the coordinate.
Together they give frames of `V₀`, and these lift to the bundles of type `V₀`.

## Main result

* `MainEquivalence.TypePush.exists_isNormalisedAt`: normalised framed points.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement HopfAlgebra
open SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.OpenWindow HopfAlgebra.BorelTorus
open TensorProduct KaehlerDifferential

namespace MainEquivalence

/-- Bundles of a given type have base changes. -/
theorem BundlesOfType.exists_hom_of_algebra {k : Type u} [CommRing k]
    {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M] {π : P ⟶ M} [IsMonHom π]
    [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {V : BunPoint X M}
    (E : BundlesOfType X π V) {S : CommAlgCat.{u} k} (f : E.right.algebra ⟶ S) :
    ∃ (E' : BundlesOfType X π V) (m : E ⟶ E') (e : E'.right.algebra = S),
      m.right.map ≫ eqToHom e = f :=
  let m : E.right ⟶ ⟨S, E.right.torsor.pullback (X ◁ testHom f)⟩ := ⟨f, .ofPullback _ _⟩
  ⟨.mk (E.hom ≫ (inducedFunctor X π).map m), StructuredArrow.homMk m rfl, rfl, Category.comp_id f⟩

/-- If the inverse image of a section has the zeros `n j` times `y j`, then frames of the line on
the disc at a point over `y j` give one for which the section is the power `n j` of the
coordinate. -/
theorem exists_frame_of_hasZeros_pullback {k : Type u} [Field k] [IsAlgClosed k]
    {X Z : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {A B : CommAlgCat.{u} k}
    {J : Type u} [Fintype J] {y : J → (testScheme A ⟶ X)} {n : J → ℕ} (hy : AreApart y)
    {L : SchemeTorsor (lineUnits k) Z} {s : SectionOfLine L} {f : X ⊗ testScheme A ⟶ Z}
    (h : (s.pullback f).HasZeros fun i : Σ j, Fin (n j) => y i.1) (g : A ⟶ B) {j : J}
    {U : X.left.Opens} {c : Γ(X.left, U)} (hU : IsAffineOpen U) (hc : IsCoordinate X.hom c)
    (hD : IsDiscIn U (pointDisc (testHom g ≫ y j)))
    {l : testScheme (PuncturedDiscData.functionsFunctor.obj (pointDisc (testHom g ≫ y j))) ⟶
      (L.pullback f).tot}
    (hl : l ≫ SchemeTorsor.proj _ = pointDiscι (testHom g ≫ y j) ≫ X ◁ testHom g) :
    ∃ l' : discOver k B ⟶ L.tot,
      l' ≫ L.proj = seriesOn hU hc hD ≫ pointDiscι (testHom g ≫ y j) ≫ X ◁ testHom g ≫ f ∧
        lineMonoidEquiv (A := PowerSeries B) (l' ≫ s.toFun) = PowerSeries.X ^ n j := by
  have hp := (L.pullback f).isPullback_pullbackFst (X ◁ testHom g)
  have hl' : (seriesOn hU hc hD ≫ l) ≫ (L.pullback f).proj =
      (seriesOn hU hc hD ≫ pointDiscι (testHom g ≫ y j)) ≫ X ◁ testHom g := by
    rw [Category.assoc, hl, Category.assoc]
  obtain ⟨l', h₁, h₂⟩ := exists_frame_of_hasZeros (y := fun j => testHom g ≫ y j)
    (fun _ _ h => (hy h).restrict (testHom g).left) (h.pullback (testHom g)) hU hc hD
    (hp.lift_snd _ _ hl')
  refine ⟨l' ≫ (L.pullback f).pullbackFst (X ◁ testHom g) ≫ L.pullbackFst f, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, L.pullbackFst_proj, SchemeTorsor.pullbackFst_proj_assoc,
      reassoc_of% h₁]
  · rw [← h₂, Category.assoc, Category.assoc]
    rfl

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace TypePush

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {P : BorelTorus k H Λ}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hG : IsReductive k H)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {c' : Contraction P.torusGroup}
  {V V₀ : BunPoint X P.torusGroup} (t : TypePush c' V V₀) [IsIso t.base]

include hG hr

/-- Frames of `V` and of the line on the disc at a point give framed points of the bundles of type
`V₀`. -/
theorem exists_framedPoint (E : BundlesOfType X (groupMap r) V₀)
    {x : testScheme E.right.algebra ⟶ X} {U : X.left.Opens} {s : Γ(X.left, U)}
    (hU : IsAffineOpen U) (hs : IsCoordinate X.hom s) (hx : ⊤ ≤ x.left ⁻¹ᵁ U)
    {a : discOver k E.right.algebra ⟶ V.torsor.tot} {l : discOver k E.right.algebra ⟶ t.line.tot}
    (ha : a ≫ V.torsor.proj = seriesOn hU hs (isDiscIn_pointDisc hx) ≫ pointDiscι x ≫
      X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)
    (hl : l ≫ t.line.proj = seriesOn hU hs (isDiscIn_pointDisc hx) ≫ pointDiscι x ≫
      X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op) :
    ∃ (G : FramedPoint E.right) (z : discOver k E.right.algebra ⟶ (V.torsor.prod t.line).tot),
      G.point = x ∧ z ≫ V.torsor.prodFst t.line = a ∧ z ≫ V.torsor.prodSnd t.line = l ∧
        z ≫ t.map.hom = G.seriesFrame ≫ E.toType := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  have hp := V.torsor.isPullback_prodFst t.line
  let σ := seriesOn hU hs (isDiscIn_pointDisc hx)
  let z := hp.lift a l (ha.trans hl.symm)
  have hz : (inv σ ≫ z ≫ t.map.hom) ≫ V₀.torsor.proj =
      pointDiscι x ≫ X ◁ (algSpec (.of k)).map E.hom.map.op := by
    have h₁ : X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op ≫
        X ◁ (algSpec (.of k)).map t.base.op = X ◁ (algSpec (.of k)).map E.hom.map.op := by
      rw [whiskerLeft_algSpec_comp, IsIso.hom_inv_id_assoc]
    rw [Category.assoc, Category.assoc, t.map.hom_proj, V.torsor.prod_proj, Category.assoc,
      hp.lift_fst_assoc, reassoc_of% ha, IsIso.inv_hom_id_assoc, h₁]
  obtain ⟨e, he, he'⟩ := exists_radical_lift hA hinj hr
    ((inducesTorusTorsor_iff hinj hr).2 ⟨E.toType_proj, E.act_toType⟩) _ _ hz
  let G : FramedPoint E.right := ⟨x, ⟨e, he ▸ isDiscToCurve_pointDiscι x⟩, U, hU, s, hs, hx⟩
  have h₁ : G.seriesFrame = σ ≫ e := rfl
  refine ⟨G, z, rfl, hp.lift_fst _ _ _, hp.lift_snd _ _ _, ?_⟩
  rw [h₁, Category.assoc]
  exact (IsIso.inv_comp_eq σ).1 he'.symm

variable {F : SchemeTorsor P.torusGroup X} (v : constantType F ⟶ V) {ι Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} {w : TorusFrame F} {η : b.support → Ω[w.curve.A₁⁄k]}

/-- Normalised frames of `V` and frames of the line with `s = t ^ n` give normalised framed
points. -/
theorem exists_isNormalisedAt_of_frames (E : BundlesOfType X (groupMap r) V₀)
    {x : testScheme E.right.algebra ⟶ X} {U : X.left.Opens} {s : Γ(X.left, U)}
    (hU : IsAffineOpen U) (hs : IsCoordinate X.hom s) (hx : ⊤ ≤ x.left ⁻¹ᵁ U)
    {a : discOver k E.right.algebra ⟶ F.tot} {l : discOver k E.right.algebra ⟶ t.line.tot}
    (ha : w.IsNormalised η a)
    (ha' : a ≫ F.proj = seriesOn hU hs (isDiscIn_pointDisc hx) ≫ pointDiscι x ≫ fst X _)
    (hl : l ≫ t.line.proj = seriesOn hU hs (isDiscIn_pointDisc hx) ≫ pointDiscι x ≫
      X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op) {n : ℕ}
    (hn : lineMonoidEquiv (A := PowerSeries E.right.algebra) (l ≫ t.sec.toFun) =
      PowerSeries.X ^ n) :
    ∃ G : FramedPoint E.right, G.point = x ∧ t.IsNormalisedAt w η v G n := by
  let β := seriesOn hU hs (isDiscIn_pointDisc hx) ≫ pointDiscι x ≫
    X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op
  have h₁ : a ≫ F.proj = (β ≫ X ◁ (algSpec (.of k)).map v.map.op) ≫ fst X _ := by simp [β, ha']
  have hF := F.isPullback_pullbackFst (fst X ((algSpec (.of k)).obj (op (.of k k))))
  have h₂ : hF.lift a _ h₁ ≫ (F.pullback (fst X _)).proj =
      β ≫ X ◁ (algSpec (.of k)).map v.map.op := hF.lift_snd _ _ _
  obtain ⟨G, z, hG, hz, hz', h⟩ := t.exists_framedPoint hG hr E hU hs hx
    (v.torsor.isPullback.lift_snd _ _ h₂) hl
  refine ⟨G, hG, z, ?_, ?_, h⟩
  · rwa [reassoc_of% hz, v.torsor.isPullback.lift_fst_assoc, hF.lift_fst]
  · rwa [reassoc_of% hz']

variable {E : BundlesOfType X (groupMap r) V₀} {J : Type u} [Fintype J]
  {y : J → (testScheme E.right.algebra ⟶ X)} {n : J → ℕ}

/-- If the section has the zeros `n j` times `y j`, then normalised frames and any frames of the
line after a base change give normalised framed points. -/
theorem exists_isNormalisedAt_of_hasZeros {E' : BundlesOfType X (groupMap r) V₀} (m : E ⟶ E')
    (hy : AreApart y)
    (hz : (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)).HasZeros
      fun i : Σ j, Fin (n j) => y i.1) {j : J} {U : X.left.Opens} {s : Γ(X.left, U)}
    (hU : IsAffineOpen U) (hs : IsCoordinate X.hom s)
    (hx : ⊤ ≤ (testHom m.right.map ≫ y j).left ⁻¹ᵁ U) {a : discOver k E'.right.algebra ⟶ F.tot}
    (ha : w.IsNormalised η a)
    (ha' : a ≫ F.proj = seriesOn hU hs (isDiscIn_pointDisc hx) ≫ pointDiscι _ ≫ fst X _)
    {l : testScheme (PuncturedDiscData.functionsFunctor.obj
      (pointDisc (testHom m.right.map ≫ y j))) ⟶ (t.line.pullback
        (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)).tot}
    (hl : l ≫ SchemeTorsor.proj _ = pointDiscι _ ≫ X ◁ testHom m.right.map) :
    ∃ G : FramedPoint E'.right, G.point = testHom m.right.map ≫ y j ∧
      t.IsNormalisedAt w η v G (n j) := by
  obtain ⟨l', h₁, h₂⟩ := exists_frame_of_hasZeros_pullback hy hz m.right.map hU hs
    (isDiscIn_pointDisc hx) hl
  refine t.exists_isNormalisedAt_of_frames hG hr v E' hU hs hx ha ha' (l := l') ?_ h₂
  have h₃ : (inv t.base ≫ E.hom.map) ≫ m.right.map = inv t.base ≫ E'.hom.map :=
    (Category.assoc _ _ _).trans (congrArg (inv t.base ≫ ·)
      (congrArg (fun n ↦ n.map) (StructuredArrow.w m)))
  exact h₁.trans (congrArg (fun g => seriesOn hU hs (isDiscIn_pointDisc hx) ≫ pointDiscι _ ≫ g)
    ((whiskerLeft_algSpec_comp X _ _).trans
      (congrArg (fun g => X ◁ (algSpec (.of k)).map (Quiver.Hom.op g)) h₃)))

/-- **Normalised framed points exist** after an extension of the parameters. -/
theorem exists_isNormalisedAt (hη : ∀ i, Submodule.span w.curve.A₁ {η i} = ⊤)
    [Algebra.FiniteType k E.right.algebra] [IsDomain E.right.algebra] (hy : AreApart y)
    (hy' : ∀ j, (y j).left ⁻¹ᵁ w.cover.U₁ ≠ ⊥)
    (hz : (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)).HasZeros
      fun i : Σ j, Fin (n j) => y i.1) :
    ∃ (E' : BundlesOfType X (groupMap r) V₀) (m : E ⟶ E') (G : J → FramedPoint E'.right),
      Algebra.Smooth k E'.right.algebra ∧ IsDomain E'.right.algebra ∧
        Function.Injective m.right.map.hom ∧ ∀ j, (G j).point = testHom m.right.map ≫ y j ∧
          t.IsNormalisedAt w η v (G j) (n j) := by
  obtain ⟨g, hg, hV⟩ := exists_coordinates_of_isUnit y hy'
  choose U s hU hs hUU hx using hV
  obtain ⟨T, f, hT, hT', hf, hl⟩ := exists_frames_of_injective y
    (t.line.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op))
  have hM := powers_le_nonZeroDivisors_of_noZeroDivisors fun h : f.hom g = 0 =>
    hg (hf (h.trans (map_zero _).symm))
  let f₁ : T ⟶ .of k (Localization.Away (f.hom g)) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k T _)
  have : IsDomain (Localization.Away (f.hom g)) := IsLocalization.isDomain_localization hM
  have : Algebra.FiniteType k (Localization.Away (f.hom g)) :=
    .trans (S := T) ‹_› (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (f.hom g)) _)
  have hu : IsUnit ((f ≫ f₁).hom g) := IsLocalization.Away.algebraMap_isUnit (f.hom g)
  obtain ⟨S, f₂, hS, hS', hf₂, ha⟩ := w.exists_isNormalised hη hUU hU hs
    fun j => isDiscIn_pointDisc (hx j (f ≫ f₁) hu)
  obtain ⟨E', m, rfl, hm⟩ := E.exists_hom_of_algebra (f ≫ f₁ ≫ f₂)
  rw [eqToHom_refl, Category.comp_id] at hm
  have key (j : J) : ∃ G : FramedPoint E'.right, G.point = testHom m.right.map ≫ y j ∧
      t.IsNormalisedAt w η v G (n j) := by
    have hx' : ⊤ ≤ (testHom m.right.map ≫ y j).left ⁻¹ᵁ U j := hx j _ (hm ▸ hu.map f₂.hom)
    have hy₁ : testHom f₂ ≫ testHom (f ≫ f₁) ≫ y j = testHom m.right.map ≫ y j := by
      rw [hm, ← Category.assoc, ← PuncturedDiscData.testHom_comp, Category.assoc]
    obtain ⟨a, ha₁, ha₂⟩ := ha j hy₁ (isDiscIn_pointDisc hx')
    obtain ⟨l, hl⟩ := hl (f₁ ≫ f₂) (j := j) (congrArg (testHom · ≫ y j) hm.symm)
    rw [← hm] at hl
    exact t.exists_isNormalisedAt_of_hasZeros hG hr v m hy hz (hU j) (hs j) hx' ha₁ ha₂ hl
  choose G hG using key
  refine ⟨E', m, G, hS, hS', ?_, hG⟩
  rw [hm]
  exact hf₂.comp ((IsLocalization.injective (Localization.Away (f.hom g)) hM).comp hf)

end TypePush

end MainEquivalence

end
