import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.RegularSheaf

/-!
# Pullback along trivial bundles is faithful

On a product with the classifying stack of a reductive group, maps of sheaves are determined by
their pullbacks along the trivial bundle, since every sheaf is a direct summand of one pushed
forward from the total space of the universal bundle.

## Main results

* `SatakeTheory.isSplitMono_unit_section`: pushforward along the trivial bundle.
* `SatakeTheory.faithful_colourPullback_section`: pullback along the trivial bundle.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors
  LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory

section

variable {C E : Type*} [Category* C] [Category* E] {F : C ⥤ E} {G : E ⥤ C} (adj : F ⊣ G)
include adj

/-- The unit of an adjunction splits at the direct summands of values of the right adjoint. -/
theorem isSplitMono_unit_of_retract {N : C} {M : E} (r : Retract N (G.obj M)) :
    IsSplitMono (adj.unit.app N) :=
  ⟨⟨⟨G.map ((adj.homEquiv _ _).symm r.i) ≫ r.r, (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ r.r) ((adj.homEquiv_unit _ _ _).symm.trans
      ((adj.homEquiv _ _).apply_symm_apply _))).trans r.retract)⟩⟩⟩

/-- If a monoidal functor has a right adjoint with the projection formula and the unit is a direct
summand of the image of the unit, then all objects are direct summands of values of the right
adjoint. -/
theorem nonempty_retract_of_unit [MonoidalCategory C] [MonoidalCategory E] [F.Monoidal]
    (h : ∀ X Y, IsIso (adj.projectionMap X Y)) (r : Retract (𝟙_ C) (G.obj (𝟙_ E))) (N : C) :
    ∃ M, Nonempty (Retract N (G.obj M)) :=
  ⟨_, ⟨(Retract.ofIso (ρ_ N).symm).trans
    ((r.map (tensorLeft N)).trans (.ofIso (asIso (adj.projectionMap N (𝟙_ E)))))⟩⟩

/-- Direct summands of values of a right adjoint, along equivalences. -/
theorem nonempty_retract_of_equivalences {C' E' : Type*} [Category* C'] [Category* E']
    {F' : C' ⥤ E'} {G' : E' ⥤ C'} (adj' : F' ⊣ G') {A : C ⥤ C'} {B : E ⥤ E'} [A.IsEquivalence]
    [B.IsEquivalence] (e : A ⋙ F' ≅ F ⋙ B) (h : ∀ N, ∃ M, Nonempty (Retract N (G.obj M))) (N : C') :
    ∃ M, Nonempty (Retract N (G'.obj M)) := by
  let i : G' ⋙ A.inv ≅ B.inv ⋙ G := ((A.asEquivalence.toAdjunction.comp adj').ofNatIsoLeft
    e).rightAdjointUniq (adj.comp B.asEquivalence.toAdjunction)
  obtain ⟨M, ⟨r⟩⟩ := h (A.inv.obj N)
  exact ⟨B.obj M, ⟨(Retract.ofIso (A.asEquivalence.counitIso.app N).symm).trans
    (((r.trans (.ofIso (G.mapIso (B.asEquivalence.unitIso.app M) ≪≫
      (i.app (B.obj M)).symm))).map A).trans (.ofIso (A.asEquivalence.counitIso.app _)))⟩⟩

end

section

variable {k : Type u} [CommRing k] {A B X : Prestack k}

/-- Maps from a prestack with a strongly initial point lift to left fibrations. -/
theorem exists_lift_of_isStronglyInitial {p : A ⟶ B} (hp : leftFibrations (Hom.points p))
    {x : X.points _⦋0⦌} (hx : IsStronglyInitial x) (f : X ⟶ B) {a : A.points _⦋0⦌}
    (e : SSet.Edge ((Hom.points p).app _ a) ((Hom.points f).app _ x)) :
    ∃ g : X ⟶ A, g ≫ p = f := by
  obtain ⟨e', -, he⟩ := hp.exists_lift_edge a e.edge e.src_eq
  obtain ⟨h, h₀, h₁, hs⟩ := hx.exists_contraction
  obtain ⟨L, -, -, hL, -⟩ := exists_map_of_contraction (π := Hom.points f) hp (s := x)
    (m := A.points.δ 0 e') (e.tgt_eq.symm.trans
      ((congrArg _ he.symm).trans (SSet.δ_naturality_apply _ _ _).symm)) h h₀ h₁ hs
  refine ⟨ObjectProperty.homMk (Over.homMk (ι₁ ≫ L) ?_), ObjectProperty.hom_ext _
    (Over.OverMorphism.ext hL)⟩
  change (ι₁ ≫ L) ≫ A.proj = X.proj
  rw [← Hom.points_proj f, ← Hom.points_proj p, ← hL, Category.assoc, Category.assoc,
    Category.assoc]

end

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z B D K Y : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- Let `s` be a section of a product with `B` whose component in `B` lies in the slice under a
point.  Then pullback along `s` is pullback along the universal bundle, up to equivalences. -/
theorem exists_square_section (z : B.points _⦋0⦌) (hz : IsStronglyInitial (B.proj.app _ z))
    {q : Y ⟶ B} {p : Y ⟶ D} {s : K ⟶ Y} (hs : IsPointwiseEquivalence (s ≫ p))
    {c : K ⟶ pointSlice B z} (hc : c ≫ pointSlice.toBase B z = s ≫ q) :
    ∃ l : K ⟶ sliceProduct z D, IsPointwiseEquivalence l ∧
      Nonempty (colourPullback (prod.lift q p) ⋙ colourPullback s ≅
        colourPullback (sliceProduct.toProd z D) ⋙ colourPullback l) := by
  have hsq := strictPullback.isPullback_points (Prestack.prod.fst B D) _
    (pointSlice.leftFibrations_points B z)
  let t : K ⟶ Prestack.prod B D := s ≫ prod.lift q p
  have ht : c ≫ pointSlice.toBase B z = t ≫ prod.fst B D := by
    rw [hc, Category.assoc, prod.lift_fst]
  obtain ⟨l, hl⟩ : ∃ l : K ⟶ sliceProduct z D, l ≫ sliceProduct.toProd z D = t := by
    refine ⟨ObjectProperty.homMk (Over.homMk (hsq.lift (Hom.points t) (Hom.points c)
      (congrArg Hom.points ht.symm)) ?_), ObjectProperty.hom_ext _
        (Over.OverMorphism.ext (hsq.lift_fst _ _ _))⟩
    change hsq.lift _ _ _ ≫ Hom.points (sliceProduct.toProd z D) ≫ (Prestack.prod B D).proj = K.proj
    rw [← Category.assoc, hsq.lift_fst, Hom.points_proj t]
  obtain ⟨e, -⟩ := exists_colourPullback_square hl
  exact ⟨l, (isPointwiseEquivalence_sliceProduct z hz D).of_comp_right
    (by rwa [← Category.assoc, hl, Category.assoc, prod.lift_snd]), ⟨e.symm⟩⟩

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η) {π : point k ⟶ Z}
  (hπ : IsTrivialTorsorPoint k H η π) {q : Y ⟶ Z} {p : Y ⟶ D}
  (h : IsPointwiseEquivalence (prod.lift q p)) {s : K ⟶ Y} (hs : IsPointwiseEquivalence (s ≫ p))
  (hq : s ≫ q = toPoint K ≫ π)
include hH hη hπ hs hq

/-- Pullback along the trivial bundle is, up to equivalences, pullback along a map such that all
sheaves are direct summands of pushforwards. -/
theorem exists_pushforward_section : ∃ (Q : Prestack k) (f : Q ⟶ Prestack.prod Z D) (l : K ⟶ Q)
    (Γ : sheafColours Q ⥤ sheafColours (Prestack.prod Z D)) (_ : colourPullback f ⊣ Γ),
      IsPointwiseEquivalence l ∧ Nonempty (colourPullback (prod.lift q p) ⋙ colourPullback s ≅
        colourPullback f ⋙ colourPullback l) ∧ ∀ N, ∃ M, Nonempty (Retract N (Γ.obj M)) := by
  have := quasicategory_dgAlgebra k
  let z := η.left.app _ (trivialTorsor k H)
  have ha := isAffineMorphism_trivialTorsor hη
  have hp := pointSlice.leftFibrations_points Z z
  obtain ⟨e⟩ := hπ
  obtain ⟨c, hc⟩ := exists_lift_of_isStronglyInitial hp (isStronglyInitial_toAnimated_ground k) π
    (a := pointSlice.identityPoint Z z) ((pointSlice.toBase_identityPoint Z z).symm ▸ e)
  obtain ⟨S, adjS, -⟩ :=
    exists_affineProjection (isCoCartesianFamily_moduleFamilyProj k) (pointSlice.toBase Z z) hp ha.1
  obtain ⟨Γ, adjΓ, hΓ, ⟨i⟩⟩ := exists_pushforward_sliceProduct z ha.1 adjS D
  obtain ⟨r⟩ := nonempty_retract_trivialTorsor hH hη adjS
  obtain ⟨l, hl, he⟩ := exists_square_section z ha.2 (D := D) (q := q) (p := p) hs
    (c := toPoint K ≫ c) (by rw [Category.assoc, hc, hq])
  exact ⟨_, _, l, Γ, adjΓ, hl, he, nonempty_retract_of_unit adjΓ hΓ
    ((Retract.ofIso (Functor.Monoidal.εIso (colourPullback (Prestack.prod.fst Z D)))).trans
      ((r.map _).trans (.ofIso i)))⟩

include h

/-- **Units of pushforward along the trivial bundle split**, on spaces equivalent to a product with
the classifying stack of a reductive group. -/
theorem isSplitMono_unit_section {R : sheafColours K ⥤ sheafColours Y} (adj : colourPullback s ⊣ R)
    (N : sheafColours Y) : IsSplitMono (adj.unit.app N) := by
  obtain ⟨Q, f, l, Γ, adjΓ, hl, ⟨e⟩, hr⟩ := exists_pushforward_section hH hη hπ hs hq
  have := isEquivalence_colourPullback hl
  have := isEquivalence_colourPullback h
  obtain ⟨M, ⟨r⟩⟩ := nonempty_retract_of_equivalences adjΓ adj e hr N
  exact isSplitMono_unit_of_retract adj r

/-- **Pullback along the trivial bundle is faithful**, on such spaces. -/
theorem faithful_colourPullback_section : (colourPullback s).Faithful := by
  obtain ⟨Q, f, l, Γ, adjΓ, hl, ⟨e⟩, hr⟩ := exists_pushforward_section hH hη hπ hs hq
  have := isEquivalence_colourPullback hl
  have := isEquivalence_colourPullback h
  have (L : sheafColours (Prestack.prod Z D)) : IsSplitMono (adjΓ.unit.app L) :=
    isSplitMono_unit_of_retract adjΓ (hr L).choose_spec.some
  have := adjΓ.faithful_L_of_mono_unit_app
  let F := colourPullback (prod.lift q p)
  exact .of_iso (Functor.isoWhiskerLeft F.inv e.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)

end SatakeTheory

end
