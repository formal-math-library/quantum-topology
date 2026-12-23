import Canon.Lemmas.MainEquivalence.Hecke.CorootTranslations
import Canon.Lemmas.MainEquivalence.Hecke.GluedChainMaps
import Canon.Lemmas.MainEquivalence.Hecke.LoopSections
import Canon.Lemmas.MainEquivalence.Hecke.VectorPoints
import Canon.Lemmas.SatakeTheory.OpenWindow.Proofs.MovingWindow

/-!
# Charts with spinors for unipotent loops

The loops that move the adjoint sections of the trivial bundle on a disc as products of vectors do
form a subgroup.  It contains the arcs and, where one function of a domain is inverted, the images
of a given loop over the domain.  With the translations of the coroots it contains all products of
root points.  So the points of the Grassmannian with the class of such a loop have charts with
spinors.

## Main definitions

* `SatakeTheory.MainEquivalence.vectorLoops`: the subgroup.

## Main results

* `SatakeTheory.MainEquivalence.exists_mul_mem_vectorLoops`: products of root points.
* `SatakeTheory.MainEquivalence.exists_isChartedIn_of_unipotent`: the charts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsSpectral LanglandsTheory
open LanglandsTheory.Grassmannian (familyTuple gluedChain isMove_gluedChain startAround
  unitSectionAt_proj)
open LanglandsTheory.PointsDescend (toPunctureAll)
open LanglandsStatement.FactorisationOperation (Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)
open SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (firstNode_le_offNode modification)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

/-- A point of a curve lies in an open where one function is inverted, or nowhere. -/
theorem exists_le_preimage_or {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {S : CommAlgCat.{u} k} (x : testScheme S ⟶ X) (V : X.left.Opens) :
    (∃ r : S, r ≠ 0 ∧ ∀ {A : CommAlgCat.{u} k} (f : S ⟶ A), IsUnit (f.hom r) →
      ⊤ ≤ (testHom f ≫ x).left ⁻¹ᵁ V) ∨
    ∀ {A : CommAlgCat.{u} k} (f : S ⟶ A), ⊤ ≤ (testHom f ≫ x).left ⁻¹ᵁ V → Subsingleton A := by
  let U : TopologicalSpace.Opens (PrimeSpectrum S) := x.left ⁻¹ᵁ V
  rcases (U : Set (PrimeSpectrum S)).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · refine Or.inr fun {A} f hf => ?_
    by_contra hA
    rw [not_subsingleton_iff_nontrivial] at hA
    obtain ⟨q⟩ : Nonempty (PrimeSpectrum A) := inferInstance
    exact h.le (hf (x := q) trivial : PrimeSpectrum.comap f.hom.toRingHom q ∈ (U : Set _))
  · obtain ⟨_, ⟨r, rfl⟩, hr, hU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp U.isOpen
    refine Or.inl ⟨r, fun h => hr (h ▸ p.asIdeal.zero_mem), fun {A} f hf q _ => ?_⟩
    exact hU (show f.hom r ∉ (q : PrimeSpectrum A).asIdeal from
      fun h => (q : PrimeSpectrum A).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hf))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

section Group

variable (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) (i : 𝒜.Chart)

/-- **The loops at a point that move the sections on the disc as spinors do.** -/
def vectorLoops : Subgroup (LoopGroup k H R) :=
  (vectorPoints (startAround.disc (familyTuple x)) 𝒜 F i).map
    (testPointsEquiv (openLaurent (isDiscIn_startAround hx) hV ht)).toMonoidHom

/-- The arcs are of this kind. -/
theorem range_toLoopGroup_le :
    (ArcGroup.toLoopGroup k H R).range ≤ vectorLoops hV ht hx 𝒜 F i := by
  rintro _ ⟨a, rfl⟩
  have hD := isDiscIn_startAround hx
  obtain ⟨b, rfl⟩ := (testPointsEquiv (openSeries hD hV ht)).surjective a
  exact ⟨testHom (functionsFunctor.map (toPunctureAll _)) ≫ b, comp_mem_vectorPoints b,
    testPointsEquiv_comp (openLaurent_puncture hD hV ht) b⟩

variable {𝒜 F i}

/-- Over the zero algebra all loops are of this kind. -/
theorem mem_vectorLoops_of_subsingleton [Subsingleton R] (g : LoopGroup k H R) :
    g ∈ vectorLoops hV ht hx 𝒜 F i := by
  obtain ⟨b, rfl⟩ :=
    (testPointsEquiv (openLaurent (isDiscIn_startAround hx) hV ht)).surjective g
  have : Subsingleton (startAround.disc (familyTuple x)).algebra :=
    inferInstanceAs (Subsingleton R)
  exact ⟨b, mem_vectorPoints_of_subsingleton, rfl⟩

end Group

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {i : 𝒜.Chart}

section Domain

variable [IsDomain R] (hi : 𝒜.mem i (startAround.disc (familyTuple x))) (g : LoopGroup k H R)

include hx hH hi

/-- **Over a domain a loop becomes one of these** when one function is inverted. -/
theorem exists_map_mem_vectorLoops : ∃ r : R, r ≠ 0 ∧ ∀ {S : CommAlgCat.{u} k} (f : R ⟶ S)
    (hy : ⊤ ≤ (testHom f ≫ x).left ⁻¹ᵁ V), IsUnit (f.hom r) →
      pointsMap k H (mapCoeffAlgHom f.hom) g ∈ vectorLoops hV ht hy 𝒜 F i := by
  obtain ⟨b, rfl⟩ :=
    (testPointsEquiv (openLaurent (isDiscIn_startAround hx) hV ht)).surjective g
  let A := gluedChain (x := x) b
  have hA : Subsingleton (Label A.operation) := inferInstanceAs (Subsingleton (Fin 1))
  have : (⊥ : Ideal A.algebra).IsPrime := inferInstanceAs (⊥ : Ideal R).IsPrime
  obtain ⟨r, hr, key⟩ := exists_isSpinorChart_locally hH F (𝒜 := 𝒜) (A := A) rfl hi
    (fun n => ⟨_, unitSectionAt_proj _ _⟩) ⊥
  refine ⟨r, hr, fun {S} f hy hf => ?_⟩
  obtain ⟨c, hc⟩ := (testPointsEquiv (openLaurent (isDiscIn_startAround hy) hV ht)).surjective
    (pointsMap k H (mapCoeffAlgHom f.hom)
      (testPointsEquiv (openLaurent (isDiscIn_startAround hx) hV ht) b))
  let B := gluedChain (x := testHom f ≫ x) c
  have hB : Subsingleton (Label B.operation) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨φ, hφ⟩ := exists_gluedChain_hom hV ht hx b (B := B) rfl rfl (isDiscIn_startAround hy) f
    (fun _ => rfl) (isMove_gluedChain c) hc
  have h : IsSpinorChart 𝒜 F B i := key φ rfl (hφ ▸ hf)
  exact ⟨c, mem_vectorPoints h, hc⟩

/-- **So does its product with root points.** -/
theorem exists_mul_mem_vectorLoops {I Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y]
    (D : CellDatum k H I Λ Y) : ∃ r : R, r ≠ 0 ∧ ∀ {S : CommAlgCat.{u} k} (f : R ⟶ S)
      (hy : ⊤ ≤ (testHom f ≫ x).left ⁻¹ᵁ V), IsUnit (f.hom r) → ∀ y : I → LaurentSeries S,
        (pointsMap k H (mapCoeffAlgHom f.hom) g)⁻¹ * (D.lpos.map fun j => D.x j (y j)).prod ∈
          vectorLoops hV ht hy 𝒜 F i := by
  obtain ⟨r₀, hr₀, h₀⟩ := exists_map_mem_vectorLoops hV ht hx hH 𝒜 F hi g
  choose r hr key using fun j => exists_map_mem_vectorLoops hV ht hx hH 𝒜 F hi
    (constantLoop k H R (D.tpow (ofAdd (D.P.coroot j))))
  refine ⟨r₀ * (D.lpos.map r).prod, mul_ne_zero hr₀ (List.prod_ne_zero ?_),
    fun {S} f hy hf y => ?_⟩
  · simpa using fun j _ => hr j
  · rw [map_mul, IsUnit.mul_iff] at hf
    refine mul_mem (inv_mem (h₀ f hy hf.1)) (Subgroup.list_prod_mem _ fun z hz => ?_)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
    refine D.x_mem_of_tpow_mem (range_toLoopGroup_le hV ht hy 𝒜 F i) ?_ (y j)
    exact map_constantLoop k H f _ ▸ key j f hy
      (isUnit_of_dvd_unit (map_dvd f.hom (List.dvd_prod (List.mem_map_of_mem hj))) hf.2)

end Domain

variable {𝒜 F}

include hH in
/-- **A point of the Grassmannian with the class of such a loop** has a chart with spinors. -/
theorem isSpinorChart_of_loop {A : RootedGrassmannianPoint k H X 0} (hA : IsLabelIn V A)
    {g : LoopGroup k H A.point.chain.algebra} {x : testScheme A.point.chain.algebra ⟶ X}
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (hp : ∀ i, A.point.chain.points i = x)
    (h : openClass hV ht hA = loopTorsorClass k H _ g)
    (hi : 𝒜.mem i (startAround.disc (familyTuple x))) (hg : g ∈ vectorLoops hV ht hx 𝒜 F i) :
    IsSpinorChart 𝒜 F A.point.chain i := by
  have h' : seriesClass hV ht hA.isDiscIn (modification A).toClass = loopTorsorClass k H _ g := h
  obtain ⟨t', ht', -⟩ := TrivialisedTorsor.exists_section_of_toClass_eq
    ((bijective_seriesClass hV ht hA.isDiscIn).1
      (h'.trans (seriesClass_discLoop hV ht hA.isDiscIn g).symm))
  obtain ⟨c, hc, -⟩ := ChainMoves.existsUnique_isMove (firstNode_le_offNode A)
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj ht'
  obtain ⟨a, rfl⟩ :=
    OneLabel.loopTorsorClass_eq_iff.1 ((openClass_eq_loopTorsorClass hV ht hA hc).symm.trans h)
  rw [Subgroup.mul_mem_cancel_right _ (range_toLoopGroup_le hV ht hx 𝒜 F i ⟨a, rfl⟩)] at hg
  obtain ⟨b, hb, hbc⟩ := hg
  have hid (g : LoopGroup k H A.point.chain.algebra) :
      pointsMap k H (mapCoeffAlgHom (𝟙 A.point.chain.algebra :).hom) g = g :=
    congrArg (fun φ => φ.hom g) ((loopGroupPresheaf k H).map_id _)
  obtain ⟨φ, -⟩ := exists_gluedChain_hom hV ht hx b (B := A.point.chain) A.operation_eq A.isHecke
    hA.isDiscIn (𝟙 _) (fun i => (hp i).trans ((congrArg (· ≫ x)
      (PuncturedDiscData.testHom_id _)).trans (Category.id_comp x)).symm) hc
    ((ChainMoves.pointMap_toAlgHom _ c).symm.trans (hbc.symm.trans (hid _).symm))
  have : Subsingleton (Label A.point.chain.operation) := by
    rw [A.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  exact (isSpinorChart_gluedChain hi hb).map hH φ A.isHecke

variable (𝒜 F)

include hH in
/-- **Charts with spinors for unipotent loops.**  A point of the Grassmannian over an `S`-algebra,
at a point of the curve that comes from `S`, with the class of `g⁻¹ u`, `g` a loop over `S` and `u`
a product of root points of positive roots, has a chart with spinors as soon as one function of `S`
is inverted. -/
theorem exists_isChartedIn_of_unipotent {I Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y]
    (D : CellDatum k H I Λ Y) {S : CommAlgCat.{u} k} [IsDomain S] (g : LoopGroup k H S)
    (x : testScheme S ⟶ X) : ∃ r : S, r ≠ 0 ∧
      ∀ {a : (openGrassmannian H V).obj} (f : S ⟶ (openGrassmannian H V).p.obj a)
        (_ : ∀ i, a.obj.obj.point.chain.points i = testHom f ≫ x)
        (y : I → LaurentSeries ((openGrassmannian H V).p.obj a))
        (_ : (movingClass hV ht).cls a = loopTorsorClass k H _
          ((pointsMap k H (mapCoeffAlgHom f.hom) g)⁻¹ * (D.lpos.map fun i => D.x i (y i)).prod)),
        IsUnit (f.hom r) → isChartedIn V 𝒜 F a := by
  have hT := isDiscIn_startAround (V := ⊤) (x := x) fun _ _ => trivial
  have : (⊥ : Ideal (startAround.disc (familyTuple x)).algebra).IsPrime :=
    inferInstanceAs (⊥ : Ideal S).IsPrime
  obtain ⟨i, r₁, hr₁, hi⟩ := 𝒜.exists_mem _ hT.punctured hT.card_points ⊥
  have hi {A : CommAlgCat.{u} k} (f : S ⟶ A) {x' : testScheme A ⟶ X} (hx' : x' = testHom f ≫ x)
      (hf : IsUnit (f.hom r₁)) : 𝒜.mem i (startAround.disc (familyTuple x')) :=
    hi _ ⟨f, fun q hq => ⟨x, (ChainNode.mem_pointsAt _).2 ⟨(0 : Fin 1), trivial, rfl⟩,
      hx'.symm.trans ((ChainNode.mem_pointsAt _).1 hq).choose_spec.2⟩,
      fun p hp => (Finset.eq_empty_iff_forall_notMem.1 hT.punctured p hp).elim⟩ hf
  have hx {a : (openGrassmannian H V).obj} {x' : testScheme ((openGrassmannian H V).p.obj a) ⟶ X}
      (h : ∀ i, a.obj.obj.point.chain.points i = x') : ⊤ ≤ x'.left ⁻¹ᵁ V :=
    a.property.point_eq h ▸ a.property.isDiscIn.le_preimage_point
  rcases exists_le_preimage_or x V with ⟨r₀, hr₀, h₀⟩ | h
  · let R : CommAlgCat.{u} k := .of k (Localization.Away (r₀ * r₁))
    let q : S ⟶ R := CommAlgCat.ofHom (IsScalarTower.toAlgHom k S (Localization.Away (r₀ * r₁)))
    have hq : IsUnit (q.hom (r₀ * r₁)) := IsLocalization.Away.algebraMap_isUnit _
    have hq' := hq
    rw [map_mul, IsUnit.mul_iff] at hq'
    have : IsDomain R := IsLocalization.isDomain_localization
      (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hr₀ hr₁))
    obtain ⟨r₂, hr₂, h₂⟩ := exists_mul_mem_vectorLoops hV ht (h₀ q hq'.1) hH 𝒜 F
      (hi q rfl hq'.2) (pointsMap k H (mapCoeffAlgHom q.hom) g) D
    obtain ⟨⟨n, ⟨_, m, rfl⟩⟩, hn⟩ := IsLocalization.surj (Submonoid.powers (r₀ * r₁)) r₂
    replace hn : r₂ * q.hom ((r₀ * r₁) ^ m) = q.hom n := hn
    refine ⟨r₀ * r₁ * n, mul_ne_zero (mul_ne_zero hr₀ hr₁) ?_, fun {a} f hp y hc hf => ⟨i, ?_⟩⟩
    · rintro rfl
      rw [map_zero, map_pow] at hn
      exact hr₂ ((hq.pow m).mul_left_eq_zero.1 hn)
    · rw [map_mul, IsUnit.mul_iff] at hf
      obtain ⟨f, rfl⟩ : ∃ f' : R ⟶ (openGrassmannian H V).p.obj a, q ≫ f' = f :=
        ⟨CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom (r₀ * r₁) (f := f.hom) hf.1),
          CommAlgCat.hom_ext (AlgHom.ext fun s => IsLocalization.Away.lift_eq _ hf.1 s)⟩
      have e : testHom (q ≫ f) ≫ x = testHom f ≫ testHom q ≫ x :=
        (congrArg (· ≫ x) (PuncturedDiscData.testHom_comp q f)).trans (Category.assoc _ _ _)
      have hp' (i) := (hp i).trans e
      have hu : IsUnit (f.hom r₂) := isUnit_of_mul_isUnit_left (y := f.hom (q.hom ((r₀ * r₁) ^ m)))
        (by rw [← map_mul, hn]; exact hf.2)
      exact isSpinorChart_of_loop hV ht hH a.property (hx hp') hp' hc
        (hi (q ≫ f) e.symm (hq'.2.map f.hom)) (h₂ f (hx hp') hu y)
  · refine ⟨r₁, hr₁, fun {a} f hp y hc hf => ⟨i, ?_⟩⟩
    have := h f (hx hp)
    exact isSpinorChart_of_loop hV ht hH a.property (hx hp) hp hc (hi f rfl hf)
      (mem_vectorLoops_of_subsingleton hV ht (hx hp) _)

end SatakeTheory.MainEquivalence

end
