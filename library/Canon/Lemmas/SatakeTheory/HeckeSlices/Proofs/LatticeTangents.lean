import Canon.Lemmas.SatakeTheory.HeckeSlices.DominantLifts
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeVariety
import Canon.Lemmas.SatakeTheory.Unique.Values.JetArcs

/-!
# Tangent vectors of the variety of lattices of a weight

At general points of the closure of the orbit of a cocharacter the tangent vectors come from the
arcs of the group.

## Main results

* `SatakeTheory.HeckeSlices.exists_lattice_tangents`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra
open LanglandsStatement.PuncturedDiscData SatakeTheory.OneLabel SatakeTheory.Transforms
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Arcs as loops are natural in the algebra. -/
theorem map_toLoopGroup {R S : CommAlgCat.{u} k} (f : R ⟶ S) (a : ArcGroup k H R) :
    pointsMap k H (LaurentSeries.mapCoeffAlgHom f.hom) (ArcGroup.toLoopGroup k H R a) =
      ArcGroup.toLoopGroup k H S (pointsMap k H (PowerSeries.mapAlgHom f.hom) a) :=
  (congrArg (pointsMap k H · a) (ofPowerSeriesAlgHom_mapAlgHom k f)).trans
    (AlgebraicGeometry.pointsMap_comp k H _ _ a)

/-- Arcs on the left keep levels. -/
theorem hasLevel_toLoopGroup_mul {ρ : MatrixRealisation k H} {N : ℕ} {R : CommAlgCat.{u} k}
    {g : LoopGroup k H R} (hg : HasLevel ρ N g) (a : ArcGroup k H R) :
    HasLevel ρ N (ArcGroup.toLoopGroup k H R a * g) := by
  have h := hg.mul_loops_mul (DiscChange.id R) a 1
  rwa [map_one, mul_one] at h

/-- The loop of an arc times a loop over the field. -/
abbrev arcLoop (g : LoopGroup k H k) {R : CommAlgCat.{u} k} (a : ArcGroup k H R) :
    LoopGroup k H R :=
  ArcGroup.toLoopGroup k H R a *
    pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) g

theorem arcLoop_ground {g : LoopGroup k H k} (a : ArcGroup k H k) :
    arcLoop g (R := .of k k) a = ArcGroup.toLoopGroup k H k a * g :=
  congrArg (_ * ·) (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ =>
    HahnSeries.ext (funext fun _ => rfl))))

theorem map_arcLoop {R S : CommAlgCat.{u} k} (f : R ⟶ S) {g : LoopGroup k H k}
    (a : ArcGroup k H R) : pointsMap k H (LaurentSeries.mapCoeffAlgHom f.hom) (arcLoop g a) =
      arcLoop g (pointsMap k H (PowerSeries.mapAlgHom f.hom) a) := by
  rw [arcLoop, map_mul, map_toLoopGroup]
  exact congrArg (_ * ·) (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x =>
    HahnSeries.ext (funext fun n => f.hom.commutes _))))

section Jets

variable [Algebra.FinitePresentation k H] {ρ : MatrixRealisation k H} {N : ℕ}
  {g : LoopGroup k H k} (hg : HasLevel ρ N g)

include hg in
theorem isLoopClass_arcLoop {R : CommAlgCat.{u} k} (a : ArcGroup k H R) :
    IsLoopClass ρ N (loopTorsorClass k H R (arcLoop g a)) :=
  ⟨_, hasLevel_toLoopGroup_mul (hg.map (Algebra.ofId k R)) a, rfl⟩

variable [Algebra.FormallySmooth k H] {R S : CommAlgCat.{u} k}
  (φ : JetAlgebra k H (2 * N) →ₐ[k] R)

/-- The lattices of the translates of a loop by arcs with given jets. -/
def jetWindow : testScheme R ⟶ ρ.latticeAmbient N k :=
  classWindow (isLoopClass_arcLoop hg (jetArc φ))

/-- The lattices are natural in the algebra. -/
theorem testHom_jetWindow (f : R ⟶ S) :
    testHom f ≫ jetWindow hg φ = jetWindow hg (f.hom.comp φ) := by
  refine (map_classWindow _ f).trans ((classWindow_eq_iff _ _).2 ?_)
  rw [OneLabel.map_loopTorsorClass, map_arcLoop, map_jetArc]

/-- Over the field the lattice is the point of the translate. -/
theorem jetWindow_left_apply (ψ : R ⟶ .of k k) :
    (jetWindow hg φ).left ((testHom ψ).left (IsLocalRing.closedPoint k)) =
      ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k (jetArc (ψ.hom.comp φ)) * g) := by
  set a : ArcGroup k H k := jetArc (ψ.hom.comp φ)
  have h := hasLevel_toLoopGroup_mul (R := .of k k) hg a
  refine (congrArg (fun f => f.left (IsLocalRing.closedPoint k))
    (testHom_jetWindow hg φ ψ)).trans ?_
  refine (congrArg (fun f => f (IsLocalRing.closedPoint k))
    (classWindow_left (isLoopClass_arcLoop hg (R := .of k k) a) h
      (congrArg _ (arcLoop_ground a).symm))).trans ?_
  rw [windowPoint_eq_loopPoint h]
  rfl

end Jets

variable [IsAlgClosed k] [Algebra.FinitePresentation k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  {ρ : MatrixRealisation k H} {N : ℕ} {l : Λ →+ ℤ}

omit [Algebra.FinitePresentation k H] in
/-- The lattices of the translates by arcs lie in the variety. -/
theorem range_windowPoint_arcLoop_subset {R : CommAlgCat.{u} k} [Algebra.FiniteType k R]
    {a : ArcGroup k H R} (h : HasLevel ρ N (arcLoop (T.loopPoint l) a)) :
    Set.range (windowPoint h) ⊆ ρ.schubertVariety T N l := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have : JacobsonSpace (Spec (.of R)) := inferInstanceAs (JacobsonSpace (PrimeSpectrum R))
  rw [← Set.image_univ, ← closure_closedPoints (X := Spec (.of R))]
  refine (image_closure_subset_closure_image (windowPoint h).continuous).trans (closure_mono ?_)
  rintro _ ⟨q, hq, rfl⟩
  have : q.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).1 hq
  obtain ⟨ψ, hψ⟩ := DerivedGeometry.exists_algHom_ker_eq (k := k) q.asIdeal
  have hq' : PrimeSpectrum.comap ψ.toRingHom (IsLocalRing.closedPoint k) = q := by
    refine PrimeSpectrum.ext (Eq.trans ?_ hψ)
    exact congrArg (Ideal.comap ψ.toRingHom) (IsLocalRing.eq_maximalIdeal Ideal.bot_isMaximal).symm
  have hg := (map_arcLoop (S := .of k k) (CommAlgCat.ofHom ψ) (g := T.loopPoint l) a).trans
    (arcLoop_ground _)
  refine ⟨_, ⟨hasLevel_iff_isBounded.1 (h.map ψ), _,
    congrArg (loopQuotientPoint k H _) hg.symm⟩, ?_⟩
  rw [MatrixRealisation.loopClosedPoint, ← windowPoint_eq_loopPoint (h.map ψ),
    ← map_windowPoint h ψ]
  exact congrArg (windowPoint h) hq'

section Variety

variable [Algebra.FormallySmooth k H] (hb : HasLevel ρ N (T.loopPoint l))

/-- The lattices of the translates lie in the variety. -/
theorem range_jetWindow_subset {R : CommAlgCat.{u} k} [Algebra.FiniteType k R]
    (φ : JetAlgebra k H (2 * N) →ₐ[k] R) :
    Set.range (jetWindow hb φ).left ⊆ ρ.schubertVariety T N l := by
  have h := hasLevel_toLoopGroup_mul (hb.map (Algebra.ofId k R)) (jetArc φ)
  rw [jetWindow, classWindow_left _ h rfl]
  exact range_windowPoint_arcLoop_subset T h

/-- The points of the orbit are lattices of translates. -/
theorem schubertPoints_subset_range {R : CommAlgCat.{u} k}
    (e : JetAlgebra k H (2 * N) ≃ₐ[k] R) :
    ρ.schubertPoints T N l ⊆
      Set.range (jetWindow hb (e : JetAlgebra k H (2 * N) →ₐ[k] R)).left := by
  intro y hy
  obtain ⟨hl, φ, rfl⟩ := ρ.exists_jetTranslation_of_mem_schubertPoints N T hy
  have hφ : ArcGroup.jetPoint (jetArc φ) (2 * N) = φ := JetAlgebra.algHom_ext fun a n hn =>
    (ArcGroup.jetPoint_coordinate _ hn a).trans (coeff_jetArc φ a hn)
  let ψ : R ⟶ .of k k := CommAlgCat.ofHom (φ.comp (e.symm : R →ₐ[k] JetAlgebra k H (2 * N)))
  refine ⟨(testHom ψ).left (IsLocalRing.closedPoint k), (jetWindow_left_apply hb _ ψ).trans ?_⟩
  have he : ψ.hom.comp (e : JetAlgebra k H (2 * N) →ₐ[k] R) = φ :=
    AlgHom.ext fun x => congrArg φ (e.symm_apply_apply x)
  rw [he, ← ρ.jetTranslation_loopClosedPoint N (jetArc φ) fun j =>
    ((ρ.isBounded_iff N).1 hl j).1, hφ]

/-- The lattices of all jets as a dominant map to the variety. -/
theorem exists_lift_jetWindow {R : CommAlgCat.{u} k} [IsReduced R] [Algebra.FiniteType k R]
    (e : JetAlgebra k H (2 * N) ≃ₐ[k] R) :
    ∃ f : testScheme R ⟶ schubertScheme T ρ N l, DenseRange f.left ∧
      f ≫ schubertι T ρ N l = jetWindow hb (e : JetAlgebra k H (2 * N) →ₐ[k] R) := by
  set F := jetWindow hb (e : JetAlgebra k H (2 * N) →ₐ[k] R)
  have : IsReduced (testScheme R).left := inferInstanceAs (IsReduced (Spec (.of R)))
  have hle : (schubertIdeal T ρ N l).subschemeι.ker ≤ F.left.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← Scheme.IdealSheafData.map_bot,
      ← Scheme.nilradical_eq_bot, ← Scheme.IdealSheafData.vanishingIdeal_top,
      Scheme.IdealSheafData.map_vanishingIdeal]
    refine Scheme.IdealSheafData.vanishingIdeal_antimono
      (TopologicalSpace.Closeds.closure_le.2 ?_)
    exact (Set.image_subset_range _ _).trans (range_jetWindow_subset T hb _)
  have hf := IsClosedImmersion.lift_fac (schubertIdeal T ρ N l).subschemeι F.left hle
  refine ⟨Over.homMk (IsClosedImmersion.lift _ F.left hle) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hf).trans (Over.w F))), fun x => ?_, Over.OverMorphism.ext hf⟩
  rw [(schubertIdeal T ρ N l).subschemeι.isEmbedding.isInducing.closure_eq_preimage_closure_image]
  refine closure_mono (fun y hy => ?_) ((range_schubertι T ρ N l).le ⟨x, rfl⟩)
  obtain ⟨z, rfl⟩ := schubertPoints_subset_range T hb e hy
  exact ⟨_, ⟨z, rfl⟩, congrArg (fun g => g z) hf⟩

end Variety

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **General tangent vectors of the variety of lattices** come from arcs of the group. -/
theorem exists_lattice_tangents (hH : IsReductive k H) (hb : ρ.IsBounded N (T.loopPoint l))
    {O : (schubertScheme T ρ N l).left.Opens}
    (hO : (O : Set (schubertScheme T ρ N l).left).Nonempty) :
    ∃ (h : ArcGroup k H k) (y₀ : testScheme (.of k k) ⟶ schubertScheme T ρ N l)
      (h₀ : IsLoopClass ρ N (loopTorsorClass k H (.of k k)
        (ArcGroup.toLoopGroup k H k h * T.loopPoint l))),
      Set.range y₀.left ⊆ O ∧ y₀ ≫ schubertι T ρ N l = classWindow h₀ ∧
        ∀ (K : CommAlgCat.{u} k) (_ : IsField K) (y : testScheme (dual K) ⟶ schubertScheme T ρ N l),
          testHom (dualπ K) ≫ y = testHom (CommAlgCat.ofHom (Algebra.ofId k K)) ≫ y₀ →
          ∃ (a : ArcGroup k H (dual K))
            (_ : pointsMap k H (PowerSeries.mapAlgHom (dualπ K).hom) a = 1)
            (h₁ : IsLoopClass ρ N (loopTorsorClass k H (dual K) (ArcGroup.toLoopGroup k H _ a *
              pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k (dual K)))
                (ArcGroup.toLoopGroup k H k h * T.loopPoint l)))),
            y ≫ schubertι T ρ N l = classWindow h₁ := by
  have hl : HasLevel ρ N (T.loopPoint l) := hasLevel_iff_isBounded.2 hb
  have : Algebra.Smooth k H := smooth_of_charZero
  have : IsDomain H := isDomain_of_connectedSpace k H
  have := JetAlgebra.isDomain_of_smooth k H (2 * N)
  have := JetAlgebra.finiteType (k := k) (H := H) (m := 2 * N)
  have := isIntegral_schubertScheme T hH hb
  obtain ⟨R, ⟨e⟩⟩ : ∃ R : CommAlgCat.{u} k, Nonempty (JetAlgebra k H (2 * N) ≃ₐ[k] R) :=
    ⟨.of k (JetAlgebra k H (2 * N)), ⟨AlgEquiv.refl⟩⟩
  have : IsDomain R := e.symm.toMulEquiv.isDomain _
  have : Algebra.FiniteType k R := .equiv inferInstance e
  obtain ⟨f, hf, hfι⟩ := exists_lift_jetWindow T hl e
  obtain ⟨j, hj, hlift⟩ := exists_point_lifts hf hO
  let ε : JetAlgebra k H (2 * N) →ₐ[k] R := e
  let a : ArcGroup k H k := jetArc (j.hom.comp ε)
  refine ⟨a, testHom j ≫ f, ⟨_, hasLevel_toLoopGroup_mul (R := .of k k) hl _, rfl⟩, hj, ?_,
    fun K _ y hy => ?_⟩
  · rw [Category.assoc, hfι, testHom_jetWindow]
    exact (classWindow_eq_iff _ _).2 (congrArg _ (arcLoop_ground _))
  obtain ⟨ψ, h₁, rfl⟩ := hlift K y hy
  let ι : CommAlgCat.of k k ⟶ dual K := CommAlgCat.ofHom (Algebra.ofId k (dual K))
  let a' : ArcGroup k H (dual K) := pointsMap k H (PowerSeries.mapAlgHom ι.hom) a
  let b : ArcGroup k H (dual K) := jetArc (ψ.hom.comp ε)
  refine ⟨b * a'⁻¹, ?_, ?_⟩
  · have h : pointsMap k H (PowerSeries.mapAlgHom (dualπ K).hom) b =
        pointsMap k H (PowerSeries.mapAlgHom (dualπ K).hom) a' := by
      have ha' : a' = jetArc (ι.hom.comp (j.hom.comp ε)) := map_jetArc _ _
      rw [ha', map_jetArc, map_jetArc]
      refine congrArg jetArc (AlgHom.ext fun x => ?_)
      refine (congrArg (fun f => f.hom (ε x)) h₁).trans ?_
      exact ((dualπ K).hom.commutes _).symm
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hg : ArcGroup.toLoopGroup k H _ (b * a'⁻¹) *
      pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k (dual K)))
        (ArcGroup.toLoopGroup k H k a * T.loopPoint l) = arcLoop (T.loopPoint l) b := by
    have h := map_toLoopGroup ι a
    rw [map_mul (pointsMap _ _ _), map_mul, map_inv, mul_assoc]
    refine congrArg (_ * ·) ?_
    rw [← mul_assoc]
    exact (congrArg (· * _) (inv_mul_eq_one.2 h.symm)).trans (one_mul _)
  rw [hg]
  refine ⟨isLoopClass_arcLoop hl b, ?_⟩
  rw [Category.assoc, hfι, testHom_jetWindow]
  rfl

end SatakeTheory.HeckeSlices

end
