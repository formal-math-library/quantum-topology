import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.JointSupport
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.WindowBounds
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.FiniteParts
import Canon.Lemmas.SatakeTheory.Unique.Values.WindowCones

/-!
# Perverse crystals as coproducts through windows

Let a prestack be exhausted by parts that are, up to a double cover on which a central element acts
by a sign, open in smooth schemes.  Let functors `T j` to crystals on the prestack correspond there
to functors to D-modules, finitely many for each part, that have right adjoints at the first part
where they are seen.  A shift `B` of a perverse crystal whose D-modules on the parts are coproducts
of universal objects of these functors is then itself the coproduct of universal objects of the
functors `T j`.

## Main results

* `SatakeTheory.exists_isColimit_of_windows`.
-/

universe w u v' u'

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet InfinityCat AlgebraicGeometry
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsTheory
  LanglandsTheory.CrystalPoint
open DerivedGeometry.ClassicalPrestack (dmodPullback restrictPoints restrictPointsι elementsProj)

noncomputable section

namespace SatakeTheory

/-- Functors that preserve small colimits keep shifts. -/
theorem StableHomotopy.nonempty_map_obj_iso {C D : SSet.{u}} (hC : IsStableCategory C)
    {hD : IsStableCategory D} [UnivLE.{w, u}] {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F)
    {n : ℤ} {x y : C _⦋0⦌} (h : IsShift C n x y) :
    Nonempty ((map hC hD F).obj (hoObj y) ≅ ((map hC hD F).obj (hoObj x))⟦n⟧) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_map (hC := hC) (hD := hD) hF
  obtain ⟨j⟩ : Nonempty ((shiftFunctor (StableHomotopy hC) n).obj (hoObj x) ≅ hoObj y) :=
    let := suspensionHasShift hC
    (isShift_iff (suspensionShiftIso hC) hC n x y).1 h
  exact ⟨(map hC hD F).mapIso j.symm ≪≫ ((map hC hD F).commShiftIso n).app (hoObj x)⟩

namespace SchemeWindow

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k} {β : P.baseCenter}
  (V : SchemeWindow P β)

omit [CharZero k] in
/-- The points of the double cover cover those of the part. -/
theorem coversLocus_elementsProj : CoversLocus (elementsProj _ V.roots) Set.univ := by
  have h : CoversLocus (BasedFunctor.id (restrictPoints P V.level V.level_of_hom).toBasedCategory)
      Set.univ := ⟨fun _ _ => trivial, fun a _ _ p => ⟨a, 𝟙 a, by
        have h : (restrictPoints P V.level V.level_of_hom).p.map (𝟙 a) = 𝟙 _ :=
          (restrictPoints P V.level V.level_of_hom).p.map_id a
        exact h.symm ▸ ⟨RingHom.Smooth.id _, p, rfl⟩⟩⟩
  exact h.elementsProj_comp V.isDoubleCover

/-- Values at charts in the part of a window are bounded when they are on the double cover. -/
theorem homologyVanishes_of_source [IsAlgClosed k] {F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {s : ℤ}
    (hF : HasChartBound V.source s ((dmodPullback V.toPoints).app _ F)) {z : CrystalPoint P}
    (hz : V.level z.pt) [Algebra.Smooth k z.alg] [IsDomain z.alg]
    (hfin : HasFiniteRationalFibres P z.pt) {d : ℕ} (hd : ringKrullDim z.alg = d) {n : ℤ}
    (hn : s - d < n) :
    ∀ a, ((valueTuple P.deRham F (dgPoint z)).obj a).toDGModule.HomologyVanishes n := by
  let ι := restrictPointsι P V.level V.level_of_hom
  let z' : CrystalPoint (restrictPoints P V.level V.level_of_hom) := ⟨z.alg, ⟨z.pt, hz⟩, z.p_pt⟩
  have hz' := isSmoothQuasiFiniteChart_dgPoint (z := z') (hasFiniteRationalFibres_of_obj ι hfin) hd
  have h : HasChartBound _ s ((dmodPullback ι).app _ F) :=
    hasChartBound_of_coversLocus_univ _ V.coversLocus_elementsProj hF
  have h' := h d _ hz' n hn
  unfold ValueVanishes at h'
  rw [tupleOf_sectionValue] at h'
  exact valueTuple_pullback_deRhamMap ι F z' ▸ h'

attribute [local instance] preadditiveCrystals

/-- Pullback of crystals to the double cover. -/
@[reducible] def fromPoints : StableHomotopy (isStableCategory_qcoh P.deRham) ⥤
    StableHomotopy (isStableCategory_qcoh V.source.deRham) :=
  StableHomotopy.map _ _ (dmodPullback V.toPoints)

/-- The crystals on the double cover of complexes on the scheme. -/
@[reducible] def fromComplexes [HasDerivedCategory.{w} (DModule V.scheme.obj)]
    (E : DerivedCategory (DModule V.scheme.obj) ⥤ HoCrystals (schemePrestack V.scheme.obj)) :
    DerivedCategory (DModule V.scheme.obj) ⥤
      StableHomotopy (isStableCategory_qcoh V.source.deRham) :=
  E ⋙ StableHomotopy.map (isStableCategory_qcoh (schemePrestack V.scheme.obj).deRham) _
    (dmodPullback V.toScheme)

/-- Pullback to the double cover keeps finite coproducts. -/
theorem preservesFiniteCoproducts_fromPoints : PreservesFiniteCoproducts V.fromPoints := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh P.deRham)
    (hD := isStableCategory_qcoh V.source.deRham) (F := dmodPullback V.toPoints)
    (preservesSmallColimits_underlyingPullback_field _)
  infer_instance

variable [HasDerivedCategory.{w} (DModule V.scheme.obj)]
  {E : DerivedCategory (DModule V.scheme.obj) ⥤ HoCrystals (schemePrestack V.scheme.obj)}
  (hE : IsCrystalComparison V.scheme E)

include hE

/-- The crystals of finite coproducts of complexes are coproducts on the double cover. -/
theorem preservesFiniteCoproducts_fromComplexes :
    PreservesFiniteCoproducts (V.fromComplexes E) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_qcoh (schemePrestack V.scheme.obj).deRham)
    (hD := isStableCategory_qcoh V.source.deRham) (F := dmodPullback V.toScheme)
    (preservesSmallColimits_underlyingPullback_field _)
  let E' : DerivedCategory (DModule V.scheme.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack V.scheme.obj).deRham) := E
  have : E'.IsEquivalence := hE.isEquivalence
  have : PreservesFiniteCoproducts E' := ⟨fun _ => inferInstance⟩
  exact comp_preservesFiniteCoproducts E' (StableHomotopy.map _ _ (dmodPullback V.toScheme))

/-- **Cones at a window**: a map of crystals that is there the inclusion of the lowest cohomology of
a complex has a cone in higher degrees. -/
theorem hasChartBound_of_distTriang [IsAlgClosed k]
    {T : Triangle (StableHomotopy (isStableCategory_qcoh P.deRham))} (hT : T ∈ distTriang _) {s : ℤ}
    {K K₀ : DerivedCategory (DModule V.scheme.obj)} {τ : K₀ ⟶ K}
    (hτ : ∀ Y : DerivedCategory (DModule V.scheme.obj), Y.IsLE (V.dim - s) →
      Function.Surjective fun g : Y ⟶ _ => g ≫ τ)
    (hτ' : ∀ Y : DerivedCategory (DModule V.scheme.obj), Y.IsLE (V.dim - s + 1) →
      Function.Injective fun g : Y ⟶ _ => g ≫ τ)
    (e₁ : V.fromPoints.obj T.obj₁ ≅ (V.fromComplexes E).obj K₀)
    (e₂ : V.fromPoints.obj T.obj₂ ≅ (V.fromComplexes E).obj K)
    (he : V.fromPoints.map T.mor₁ ≫ e₂.hom = e₁.hom ≫ (V.fromComplexes E).map τ) :
    HasChartBound V.source (s - 1) ((dmodPullback V.toPoints).app _ T.obj₃.as.as) := by
  have hX := isStableCategory_qcoh (schemePrestack V.scheme.obj).deRham
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh P.deRham)
    (hD := isStableCategory_qcoh V.source.deRham) (F := dmodPullback V.toPoints)
    (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨N, hN, ⟨a⟩⟩ := V.coversLocus_toScheme.exists_hoPullback_iso V.bijective_map
    (cutOut_range V.scheme V.compl) (V.fromPoints.obj T.obj₃)
  have := hE.isEquivalence
  have := V.preservesFiniteCoproducts_fromComplexes hE
  have : (V.fromComplexes E).PreservesZeroMorphisms := inferInstance
  let L := E.objPreimage N
  have hL : withCohomology (dModulesOff V.scheme V.compl) L :=
    (hE.withCohomology_dModulesOff_iff (E.objObjPreimageIso N)).2 hN
  let b : V.fromPoints.obj T.obj₃ ≅ (V.fromComplexes E).obj L :=
    a.symm ≪≫ (hoPullback V.toScheme).mapIso (E.objObjPreimageIso N).symm
  have hd := isGE_of_distTriang (V.fromComplexes E)
    (Z := withCohomology (dModulesOff V.scheme V.compl))
    (fun {K L} hK => (V.coversLocus_toScheme.bijective_hoPullback_map V.bijective_map
      (cutOut_range V.scheme V.compl) (V.mem_zeroCrystals hE hK)).comp
        ((Functor.FullyFaithful.ofFullyFaithful E).map_bijective K L)) (fun {K} hK n => ?_)
    (fun {K} hK => ?_) (L := L) (fun n => ?_) hτ hτ' (V.fromPoints.map_distinguished _ hT)
    e₁ e₂ b he
  · refine (V.hasChartBound_source_iff hE hL b (s - 1)).2 ?_
    rwa [← sub_add]
  · let j : (DerivedCategory.homologyFunctor (DModule V.scheme.obj) n).obj (K⟦(-1 : ℤ)⟧) ≅
        (DerivedCategory.homologyFunctor (DModule V.scheme.obj) (-1 + n)).obj K :=
      ((DerivedCategory.homologyFunctor (DModule V.scheme.obj) 0).shiftIso (-1) n _ rfl).app K
    exact dModulesOff_of_mono j.hom (hK _)
  · exact StableHomotopy.nonempty_map_obj_iso hX
      (preservesSmallColimits_underlyingPullback_field _)
      (hE.isShift (Iso.refl (K⟦(-1 : ℤ)⟧)) (Iso.refl (E.obj K)) (Iso.refl _))
  · have := mono_homologyFunctor_map_truncLEι L (V.dim - s) n
    exact dModulesOff_of_mono ((DerivedCategory.homologyFunctor (DModule V.scheme.obj) n).map
      ((DerivedCategory.TStructure.t.truncLEι (V.dim - s)).app L)) (hL n)

end SchemeWindow

attribute [local instance] preadditiveCrystals

/-- **Perverse crystals are coproducts when their D-modules on the parts of an exhaustion are.** -/
theorem exists_isColimit_of_windows {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {P : ClassicalPrestack k} {β : P.baseCenter} (hβ : β * β = 1) {𝒲 : ℕ → SchemeWindow P β}
    (hexh : ∀ a : P.obj, ∃ N, ∀ n, N ≤ n → (𝒲 n).level a)
    [∀ N, HasDerivedCategory.{w} (DModule (𝒲 N).scheme.obj)]
    {E : ∀ N, DerivedCategory (DModule (𝒲 N).scheme.obj) ⥤
      HoCrystals (schemePrestack (𝒲 N).scheme.obj)}
    (hE : ∀ N, IsCrystalComparison (𝒲 N).scheme (E N)) {𝒜 : Type u'} [Category.{v'} 𝒜]
    {J : Type u} {T : J → 𝒜 ⥤ HoCrystals P} {n₀ : J → ℕ} {s : ℤ}
    {Y : ∀ (_ : J) (N : ℕ), 𝒜 ⥤ DModule (𝒲 N).scheme.obj}
    (hY : ∀ j N, n₀ j ≤ N → Nonempty (T j ⋙ hoPullback (𝒲 N).toPoints ≅
      Y j N ⋙ DerivedCategory.singleFunctor _ ((𝒲 N).dim - s) ⋙ E N ⋙ hoPullback (𝒲 N).toScheme))
    (hT : ∀ j N, n₀ j ≤ N → ∀ A, dModulesOff (𝒲 N).scheme (𝒲 N).compl ((Y j N).obj A) ∧
      negatedCrystalsOff (P.hoCentre β) (𝒲 N).off ((T j).obj A))
    (hfin : ∀ N, {j | n₀ j ≤ N}.Finite) (hadj : ∀ j, (Y j (n₀ j)).IsLeftAdjoint)
    {B : HoCrystals P} (hB : negatedCrystals (P.hoCentre β) B)
    (hB' : HasChartBound P s B.as.as)
    (hB'' : ∀ K, HasChartBound P (s - 1) K → Subsingleton (B ⟶ hoObj K))
    (hsum : ∀ (N : ℕ) (K : DerivedCategory (DModule (𝒲 N).scheme.obj)),
      withCohomology (dModulesOff (𝒲 N).scheme (𝒲 N).compl) K → K.IsGE ((𝒲 N).dim - s) →
      Nonempty ((hoPullback (𝒲 N).toPoints).obj B ≅
        (hoPullback (𝒲 N).toScheme).obj ((E N).obj K)) →
      ∀ (A : {j // n₀ j ≤ N} → 𝒜)
        (u : ∀ j, (Y j.1 N).obj (A j) ⟶
          (DerivedCategory.homologyFunctor (DModule (𝒲 N).scheme.obj) ((𝒲 N).dim - s)).obj K),
        (∀ j A', Function.Bijective fun f : A' ⟶ A j => (Y j.1 N).map f ≫ u j) →
          Nonempty (IsColimit (Cofan.mk _ u))) :
    ∃ (A : J → 𝒜) (φ : ∀ j, (T j).obj (A j) ⟶ B),
      (∀ j A', Function.Bijective fun f : A' ⟶ A j => (T j).map f ≫ φ j) ∧
        Nonempty (IsColimit (Cofan.mk _ φ)) := by
  have hc : P.hoCentre β * P.hoCentre β = 1 := by rw [← map_mul, hβ, map_one]
  have := quasicategory_qcoh P.deRham
  have h (N : ℕ) := (𝒲 N).isCrystalWindow (hE N) hβ
  choose K hK eK using fun N => (h N).exists_window hB
  have hGE (N : ℕ) : (K N).IsGE ((𝒲 N).dim - s) := (h N).isGE hB (hK N) (eK N).some hB'
  have hsingle (N : ℕ) {M} (hM : dModulesOff (𝒲 N).scheme (𝒲 N).compl M) :=
    (withCohomology_singleFunctor_iff (h N).of_mono ((𝒲 N).dim - s)).2 hM
  have (N : ℕ) := (𝒲 N).preservesFiniteCoproducts_fromComplexes (hE N)
  let e (N : ℕ) : (𝒲 N).fromPoints.obj B ≅ ((𝒲 N).fromComplexes (E N)).obj (K N) := (eK N).some
  choose S κ hS hS' hκ hκ' using fun N => exists_lowestCohomology_functor
    ((𝒲 N).fromComplexes (E N)) (K N) ((𝒲 N).dim - s)
    (Z := dModulesOff (𝒲 N).scheme (𝒲 N).compl)
    (fun M hM => (h N).bijective_window (hsingle N hM)) (e N)
  let T' (j : J) : 𝒜 ⥤ StableHomotopy (isStableCategory_qcoh P.deRham) := T j
  have θ (j : J) (N : ℕ) (hN : n₀ j ≤ N) : T' j ⋙ (𝒲 N).fromPoints ≅ Y j N ⋙ S N :=
    (hY j N hN).some ≪≫ Functor.isoWhiskerLeft (Y j N) (hS N).some
  have hε (j : J) (N : ℕ) (hN : n₀ j ≤ N) := exists_homEquiv_of_counterparts (B := B) (θ j N hN)
    (κ := κ N) (fun X => (h N).bijective_source (hT j N hN X).2 hB)
    fun X => hκ N _ (hT j N hN X).1
  choose i ε hε hε' using hε
  choose A φ hφ using fun j => exists_universal_of_isLeftAdjoint (ε j (n₀ j) le_rfl)
    (hε' j (n₀ j) le_rfl)
  refine ⟨A, φ, hφ, exists_isColimit_of_finiteParts (P := P) (T := fun j => (T' j).obj (A j)) φ
    (fun j K hK => ?_) hB'' fun d z hz r => ?_⟩
  · have hj := hT j (n₀ j) le_rfl (A j)
    obtain ⟨y, hy⟩ := exists_isSuspension (isStableCategory_qcoh P.deRham) K
    exact (h (n₀ j)).mem_leftOrthogonal_hasChartBound hc (F := ((T j).obj (A j)).as.as) hj.2
      (hsingle _ hj.1) ((hY j (n₀ j) le_rfl).some.app (A j)) y
        (sub_add_cancel s 1 ▸ (hasChartBound_iff_of_isSuspension hy).2 hK) K hy
  obtain ⟨w, -, hs, hd, hwfin, hdim, hv⟩ := exists_point_of_chart hz
  obtain ⟨N₁, hN₁⟩ := hexh w.pt
  obtain ⟨N, hN, hsN⟩ : ∃ N, N₁ ≤ N ∧ ∀ j ∈ r, n₀ j ≤ N :=
    ⟨max N₁ (r.sup n₀), le_max_left _ _, fun j hj => (Finset.le_sup hj).trans (le_max_right _ _)⟩
  refine ⟨(hfin N).toFinset, fun j hj => (hfin N).mem_toFinset.2 (hsN j hj),
    fun C D c ψ g δ ⟨hc⟩ hψ hT n hn => hv D.as.as n
      ((𝒲 N).homologyVanishes_of_source (s := s - 1) ?_ (hN₁ N hN) hwfin hdim hn)⟩
  have : Finite {j // n₀ j ≤ N} := hfin N
  obtain ⟨hH⟩ := hsum N (K N) (hK N) (hGE N) (eK N) (fun j => A j)
    (fun j => ε j.1 N j.2 (A j) (φ j)) fun j A' =>
      (bijective_comp_iff (ε j.1 N j.2) (hε' j.1 N j.2) _ A').2 (hφ j.1 A')
  have := (𝒲 N).preservesFiniteCoproducts_fromPoints
  obtain ⟨f, hf⟩ := exists_iso_of_cofans (U := (𝒲 N).fromPoints) (p := (· ∈ (hfin N).toFinset))
    (q := fun j => n₀ j ≤ N) (X := fun j => (T' j).obj (A j)) (M := fun j => (Y j N).obj (A j))
    (fun j => (hfin N).mem_toFinset) (fun j => i j.1 N j.2 (A j)) hc hH (κ := κ N) (ψ := ψ)
    fun j => (congrArg (𝒲 N).fromPoints.map (hψ j)).trans
      (hε j.1 N ((hfin N).mem_toFinset.1 j.2) (A j) (φ j))
  obtain ⟨K₀, τ, i', hτ, h₁, h₂⟩ := hκ' N
  refine (𝒲 N).hasChartBound_of_distTriang (T := Triangle.mk ψ g δ) (hE N) hT h₁ h₂ (f ≪≫ i')
    (e N) ?_
  exact (congrArg (· ≫ (e N).hom) hf).trans ((Category.assoc _ _ _).trans
    ((congrArg (f.hom ≫ ·) hτ).trans (Category.assoc _ _ _).symm))

end SatakeTheory
