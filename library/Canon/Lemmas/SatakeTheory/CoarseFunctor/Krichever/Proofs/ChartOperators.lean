import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CrystalFractions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OperatorPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PowerExtensions

/-!
# Sections over charts of the powers of a curve as fractions

If the sections of crystals over charts of a curve are fractions, then so are those over the
products of these charts: the exterior products of the systems of fractions shrink off the product,
and products of vectors in fibres are multilinear.

## Main results

* `SatakeTheory.CoarseFunctor.ShrinksOff.of_comp_eq`: systems that shrink off an affine inclusion are
  moved along isomorphisms.
* `SatakeTheory.CoarseFunctor.shrinksOff_powerChart`: systems on the powers of a curve.
* `SatakeTheory.CoarseFunctor.exists_chartOperators`: sections over charts of the powers.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory MonoidalCategory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne AlgebraicGeometry PowerSeries
  AlgebraicGeometry.BeilinsonDrinfeld CategoryTheory.Triangulated
  CategoryTheory.Triangulated.CompactThick
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.CrystalPoint (openDeRham schemePrestack)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Systems

variable {C D : Type*} [Category* C] [Category* D]

/-- The values of a functor on a system are moved along an equivalence, with isomorphisms of some of
their terms. -/
theorem exists_system_of_isEquivalence {Q : Type*} [Category* Q] (T : C ⥤ D) [T.IsEquivalence]
    (G : Q ⥤ D) {R : ℤ ⥤ Q} {A : ℕ → Q} {A₀ : Q} (e : ∀ j : ℕ, R.obj (-j) ≅ A j)
    (e₀ : R.obj 0 ≅ A₀) {B : ℕ → C} {B₀ : C} (θ : ∀ j, T.obj (B j) ≅ G.obj (A j))
    (θ₀ : T.obj B₀ ≅ G.obj A₀) :
    ∃ (P : ℤ ⥤ C) (_ : P ⋙ T ≅ R ⋙ G) (e' : ∀ j : ℕ, P.obj (-j) ≅ B j) (e₀' : P.obj 0 ≅ B₀),
      ∀ (j : ℕ) h, T.map ((e' j).inv ≫ P.map (homOfLE h) ≫ e₀'.hom) =
        (θ j).hom ≫ G.map ((e j).inv ≫ R.map (homOfLE h) ≫ e₀.hom) ≫ θ₀.inv := by
  obtain ⟨P, ⟨ε⟩⟩ : ∃ P : ℤ ⥤ C, Nonempty (P ⋙ T ≅ R ⋙ G) :=
    ⟨(R ⋙ G) ⋙ T.inv, ⟨Functor.isoWhiskerLeft _ T.asEquivalence.counitIso⟩⟩
  refine ⟨P, ε, fun j => T.preimageIso (ε.app _ ≪≫ G.mapIso (e j) ≪≫ (θ j).symm),
    T.preimageIso (ε.app _ ≪≫ G.mapIso e₀ ≪≫ θ₀.symm), fun j h => ?_⟩
  have := ε.hom.naturality_assoc (homOfLE h) (G.map e₀.hom ≫ θ₀.inv)
  dsimp at this
  simp [this]

/-- If maps extend to lower terms of a system, then so do maps between objects isomorphic to its
terms. -/
theorem exists_map_eq_of_system (E : C ⥤ D) {P : ℤ ⥤ C} {B : ℕ → C} {B₀ A : C}
    (e : ∀ j : ℕ, P.obj (-j) ≅ B j) (e₀ : P.obj 0 ≅ B₀)
    (H : ∀ v : E.obj (P.obj 0) ⟶ E.obj A, ∃ (m : ℤ) (h : m ≤ 0) (φ : P.obj m ⟶ A),
      E.map φ = E.map (P.map (homOfLE h)) ≫ v) (N : ℕ) (v : E.obj B₀ ⟶ E.obj A) :
    ∃ (j : ℕ) (f : B (N + j) ⟶ A), ∀ h,
      E.map ((e (N + j)).inv ≫ P.map (homOfLE h) ≫ e₀.hom) ≫ v = E.map f := by
  obtain ⟨m, hm, φ, hφ⟩ := H (E.map e₀.hom ≫ v)
  have h' : -((N + m.natAbs : ℕ) : ℤ) ≤ m := by omega
  refine ⟨m.natAbs, (e _).inv ≫ P.map (homOfLE h') ≫ φ, fun h => ?_⟩
  have : P.map (homOfLE h) = P.map (homOfLE h') ≫ P.map (homOfLE hm) := P.map_comp _ _
  simp [this, hφ]

/-- Maps that are isomorphic to isomorphisms. -/
theorem isIso_map_conj (L : C ⥤ D) {A B A' B' : C} (a : A ≅ A') (b : B ≅ B') {g : A' ⟶ B'}
    (hg : IsIso (L.map g)) : IsIso (L.map (a.hom ≫ g ≫ b.inv)) := by
  simp only [Functor.map_comp]
  infer_instance

end Systems

section

variable {I : Type*} {𝒜 : I → Type*} [∀ i, Category* (𝒜 i)] {D : Type*} [Category* D]
  [MonoidalCategory D] {F : ∀ i, 𝒜 i ⥤ D}

/-- Exterior products of isomorphisms are isomorphisms. -/
theorem isIso_exteriorProduct_map {C C' : ∀ i, 𝒜 i} {f : C ⟶ C'}
    (hf : ∀ i, IsIso ((F i).map (f i))) (l : List I) : IsIso ((exteriorProduct F l).map f) := by
  induction l with
  | nil => exact inferInstanceAs (IsIso (𝟙 _))
  | cons i l ih => exact inferInstanceAs (IsIso ((F i).map (f i) ⊗ₘ (exteriorProduct F l).map f))

end

section ExteriorPowers

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {T E Z : S} {I : Type*} {q : I → (Z ⟶ E)} {C C' : 𝒜 E} {l : List I} {o : T ⟶ Z} {p : T ⟶ E}
  (ho : ∀ j, o ≫ q j = p)

/-- Maps of exterior powers on products of vectors. -/
theorem exteriorPowerVector_map (u : I → (𝟙_ (𝒜 T) ⟶ (F.map p).obj C)) (f : I → (C ⟶ C')) :
    exteriorPowerVector F ho u ≫ (F.map o).map ((exteriorProduct (fun j => F.map (q j)) l).map f) =
      exteriorPowerVector F ho fun j => u j ≫ (F.map p).map (f j) := by
  refine (exteriorVector_map _ l _).trans (exteriorVector_congr _ fun j _ => ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (u j ≫ ·)
    ((F.comp (ho j)).inv.naturality (f j)).symm).trans (Category.assoc _ _ _).symm)

/-- **Maps of exterior powers on charts**: they are isomorphisms on the points with entries in given
parts if the maps of the factors are isomorphisms there. -/
theorem isIso_map_exteriorPower {c : T ⟶ Z} {U : I → S} {r : ∀ j, T ⟶ U j} {w : ∀ j, U j ⟶ E}
    (h : ∀ j, r j ≫ w j = c ≫ q j) {f : I → (C ⟶ C')} (hf : ∀ j, IsIso ((F.map (w j)).map (f j))) :
    IsIso ((F.map c).map ((exteriorProduct (fun j => F.map (q j)) l).map f)) := by
  obtain ⟨θ⟩ := nonempty_exteriorProduct_comp_iso (fun j => F.map (q j)) (F.map c) l
  refine (NatIso.isIso_map_iff θ _).2 (isIso_exteriorProduct_map (fun j => ?_) l)
  exact (NatIso.isIso_map_iff (F.comp (h j) ≪≫ (F.comp rfl).symm) (f j)).1
    (inferInstanceAs (IsIso ((F.map (r j)).map ((F.map (w j)).map (f j)))))

variable {k : Type*} [Field k] [Fintype I] [DecidableEq I] [Preadditive (𝒜 T)]
  [MonoidalPreadditive (𝒜 T)] [Linear k (𝒜 T)] [MonoidalLinear k (𝒜 T)]

/-- Products of linear combinations of vectors in an exterior power. -/
theorem exteriorPowerVector_sum (hl : l.Nodup) (hl' : ∀ i, i ∈ l) {K : Type*} {s : I → Finset K}
    {a : I → K → k} {v : I → K → (𝟙_ (𝒜 T) ⟶ (F.map p).obj C)} :
    exteriorPowerVector F (l := l) ho (fun j => ∑ i ∈ s j, a j i • v j i) =
      ∑ i ∈ Fintype.piFinset s, (∏ j, a j (i j)) • exteriorPowerVector F ho fun j => v j (i j) := by
  simp only [exteriorPowerVector, Preadditive.sum_comp, Linear.smul_comp]
  exact exteriorVector_sum hl hl'

end ExteriorPowers

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  hasCoproductsColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Systems that shrink off an affine inclusion are moved along isomorphisms. -/
theorem ShrinksOff.of_comp_eq {U T T' : Prestack k} {j : U ⟶ T} {j' : U ⟶ T'}
    {P : ℤ ⥤ ColoursQCoh hm T} (hP : ShrinksOff j P) {g : T' ⟶ T} [IsIso g] (h : j' ≫ g = j) :
    ShrinksOff j' (P ⋙ pullbackColourMap hm g) := by
  subst h
  obtain ⟨Y, q, hq⟩ := hP.exists_isPerfectCover
  have hi {A B : Prestack k} (f : A ⟶ B) [IsIso f] : IsIso (Hom.points f) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map f))
  have := hi g
  have := hi (𝟙 U)
  let G := pullbackColourMap hm g
  have : G.IsEquivalence := isEquivalence_pullbackColourMap_of_isIso hm g
  have adj : G ⊣ G.asEquivalence.inverse := G.asEquivalence.toAdjunction
  have : G.asEquivalence.inverse.Additive := adj.right_adjoint_additive
  refine ⟨⟨Y, q ≫ inv g, hq.comp_isIso (inv g)⟩, hP.isAffineInclusion.of_isPullback (a := 𝟙 U)
    (f := g) (IsPullback.of_horiz_isIso ⟨?_⟩), fun n => ?_, fun K hK => ?_⟩
  · exact congrArg Hom.points (Category.id_comp (j' ≫ g))
  · exact factorsFiniteSums_obj adj (hP.factorsFiniteSums n)
  · exact eventuallyOrthogonal_of_square (E' := 𝟭 _) (Functor.rightUnitor _ ≪≫
      (pullbackColourMapComp hm j' g).symm) hP.eventuallyOrthogonal hK

variable {X : Over (Spec (CommRingCat.of k))} {b : ℕ}

/-- **Systems of crystals on the powers of a curve.** -/
theorem shrinksOff_powerChart {W : Fin (b + 1) → X.left.Opens}
    {Q : Fin (b + 1) → ℤ ⥤ ColoursQCoh hm (schemePrestack X).deRham}
    (hQ : ∀ a, ShrinksOff (openDeRham (W a)) (Q a)) :
    ShrinksOff (powerChart W) (Functor.pi' Q ⋙ exteriorProduct
      (fun a => pullbackColourMap hm (tupleEntry a)) (List.finRange (b + 1))) := by
  let ι := Labels.{u} b
  let Z := power X ι
  let pr (a : Fin (b + 1)) : Z ⟶ X := coord (𝟙 Z) ⟨a⟩
  have hpr {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ Z) (a) : g ≫ pr a = coord g ⟨a⟩ :=
    (coord_comp _ _ _).symm.trans (congrArg (coord · _) (Category.comp_id g))
  have hZ : Limits.IsLimit (Limits.Fan.mk Z pr) := Limits.Fan.IsLimit.mk _
    (fun s => tuple fun a => s.proj a.down) (fun s a => (hpr _ a).trans (coord_tuple _ _))
    fun s m hm => power_hom_ext fun a => (hpr m a.down).symm.trans ((hm a.down).trans
      (coord_tuple (fun a => s.proj a.down) a).symm)
  have h := shrinksOff_exteriorProduct hZ hQ (List.nodup_finRange _) List.mem_finRange
    (V := powerOpen W) fun z =>
      (Set.ext_iff.1 (TopologicalSpace.Opens.coe_iInf _) _).trans Set.mem_iInter
  let t : tuplesDeRham X ι ⟶ (schemePrestack Z).deRham := (tuplesPowerIso X ι).hom
  have : IsIso t := Iso.isIso_hom (tuplesPowerIso X ι)
  obtain ⟨e₁⟩ := nonempty_exteriorProduct_comp_iso
    (fun a => pullbackColourMap hm ((schemeDeRham k).map (pr a))) (pullbackColourMap hm t)
    (List.finRange (b + 1))
  obtain ⟨e₂⟩ := nonempty_exteriorProduct_iso (fun a : Fin (b + 1) =>
    ⟨pullbackColourMapComp hm t ((schemeDeRham k).map (pr a))⟩) (List.finRange (b + 1))
  exact (h.of_comp_eq (j' := powerChart W) (g := t) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))).of_iso
      (Functor.isoWhiskerLeft (Functor.pi' Q) (e₁ ≪≫ e₂))

variable (hm) in
/-- Maps of sheaves on vectors in their fibres. -/
theorem pointVector_comp {Z : Prestack k} {z : point k ⟶ Z}
    {A B : StableHomotopy (isStableCategory_qcoh Z)} {C C' : ColoursQCoh hm Z}
    (i : (toColours hm Z).obj A ≅ C) (i' : (toColours hm Z).obj B ≅ C') (f : A ⟶ B) (g : C ⟶ C')
    (h : (toColours hm Z).map f = i.hom ≫ g ≫ i'.inv)
    (u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj C) :
    pointVector hm i u ≫ (hoPull z).map f =
      pointVector hm i' (u ≫ (pullbackColourMap hm z).map g) := by
  have h' := (toColoursPull hm z).inv.naturality f
  dsimp at h'
  refine (toColours hm _).map_injective ?_
  simp only [pointVector, Functor.map_comp, Functor.map_preimage, Category.assoc]
  rw [← h', h]
  simp

attribute [local instance] linearColours monoidalPreadditiveColours

variable (hm) in
/-- Vectors in fibres depend linearly on those of colours. -/
theorem pointVector_sum {Z : Prestack k} {z : point k ⟶ Z}
    {A : StableHomotopy (isStableCategory_qcoh Z)} {C : ColoursQCoh hm Z}
    (i : (toColours hm Z).obj A ≅ C) {K : Type*} (s : Finset K) (a : K → k)
    (u : K → (𝟙_ _ ⟶ (pullbackColourMap hm z).obj C)) :
    pointVector hm i (∑ j ∈ s, a j • u j) = ∑ j ∈ s, a j • pointVector hm i (u j) := by
  refine (toColours hm _).map_injective ?_
  simp only [pointVector, Functor.map_preimage, Functor.map_sum, Functor.map_smul,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The entries of the tuples in a chart lie in the given opens. -/
theorem exists_comp_openDeRham (W : Fin (b + 1) → X.left.Opens) (a : Fin (b + 1)) :
    ∃ r, r ≫ openDeRham (W a) = powerChart W ≫ tupleEntry a := by
  obtain ⟨q, hq, -⟩ := openOver_lift (W a) (openι (powerOpen W) ≫ coord (𝟙 _) ⟨a⟩) (by
    rintro _ ⟨z, rfl⟩
    exact iInf_le (fun a => (coord (𝟙 (power X (Labels.{u} b))) ⟨a⟩).left ⁻¹ᵁ W a) a z.2)
  refine ⟨(schemeDeRham k).map q, ((schemeDeRham k).map_comp _ _).symm.trans
    ((congrArg _ hq).trans (((schemeDeRham k).map_comp _ _).trans ?_))⟩
  exact (congrArg (openDeRham (powerOpen W) ≫ ·)
    (Iso.inv_hom_id_assoc (tuplesPowerIso X _) _)).symm.trans (Category.assoc _ _ _).symm

variable {x : point k ⟶ (schemePrestack X).deRham} {D : PoleVectors (pullbackColourMap hm x)}
  {W : Fin (b + 1) → X.left.Opens} {m : ℕ} {u : Fin (b + 1) → k⟦X⟧ˣ}

/-- **Sections over charts of powers are fractions.** -/
theorem exists_chartOperators (h : ∀ a, HasFractions D (W a) m (u a))
    {z : point k ⟶ tuplesDeRham X (Labels.{u} b)} (hz : ∀ a, z ≫ tupleEntry a = x) :
    ∃ σ : ∀ j, operatorPower D (m * j) b ⟶ operatorPower D 0 b,
      (∀ j, IsIso ((hoPull (powerChart W)).map (σ j))) ∧
      (∀ (N : ℕ) {A : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b)))}
        (v : (hoPull (powerChart W)).obj (operatorPower D 0 b) ⟶ (hoPull (powerChart W)).obj A),
        ∃ (j : ℕ) (f : operatorPower D (m * (N + j)) b ⟶ A),
          (hoPull (powerChart W)).map (σ (N + j)) ≫ v = (hoPull (powerChart W)).map f) ∧
      ∀ j q, operatorVector D (m * j) hz q ≫ (hoPull z).map (σ j) =
        ∑ p ∈ Fintype.piFinset fun a => Finset.range (q a + 1),
          (∏ a, coeff (q a - p a) ((u a ^ j)⁻¹ : k⟦X⟧ˣ).1) • operatorVector D 0 hz p := by
  choose Q e e₀ hQ hiso hcoef using h
  have := monoidalLinearColours hm (point k)
  let F := colourPullbacks hm
  let q₀ : Fin (b + 1) → (tuplesDeRham X (Labels.{u} b) ⟶ (schemePrestack X).deRham) := tupleEntry
  let T := toColours hm (tuplesDeRham X (Labels.{u} b))
  let G := exteriorProduct (fun a => F.map (q₀ a)) (List.finRange (b + 1))
  have hj (j : ℕ) : -(j : ℤ) ≤ 0 := neg_nonpos.2 (Int.natCast_nonneg j)
  let f (j : ℕ) (a : Fin (b + 1)) : D.obj (m * j : ℕ) ⟶ D.obj (0 : ℕ) :=
    (e a j).inv ≫ (Q a).map (homOfLE (hj j)) ≫ (e₀ a).hom
  have hP : ShrinksOff (powerChart W) (Functor.pi' Q ⋙ G) := shrinksOff_powerChart hQ
  obtain ⟨P, ε, e', e₀', hσ⟩ := exists_system_of_isEquivalence T G (R := Functor.pi' Q)
    (fun j => Pi.isoMk fun a => e a j) (Pi.isoMk e₀) (B := fun j => operatorPower D (m * j) b)
    (B₀ := operatorPower D 0 b) (fun _ => T.objObjPreimageIso _) (T.objObjPreimageIso _)
  let σ (j : ℕ) : operatorPower D (m * j) b ⟶ operatorPower D 0 b :=
    (e' j).inv ≫ P.map (homOfLE (hj j)) ≫ e₀'.hom
  replace hσ (j : ℕ) : T.map (σ j) =
    (T.objObjPreimageIso _).hom ≫ G.map (f j) ≫ (T.objObjPreimageIso _).inv := hσ j _
  refine ⟨σ, fun j => ?_, fun N A v => ?_, fun j q => ?_⟩
  · choose r hr using exists_comp_openDeRham W
    have hf (a) : IsIso ((F.map (openDeRham (W a))).map (f j a)) := by
      have : IsIso ((F.map (openDeRham (W a))).map ((Q a).map (homOfLE (hj j)))) := hiso a _
      simp only [f, Functor.map_comp]
      infer_instance
    have h : IsIso ((F.map (powerChart W)).map (T.map (σ j))) := by
      rw [hσ j]
      exact isIso_map_conj _ _ _ (isIso_map_exteriorPower F hr hf)
    have : IsIso ((toColours hm _).map ((hoPull (powerChart W)).map (σ j))) :=
      (NatIso.isIso_map_iff (toColoursPull hm (powerChart W)) (σ j)).2 h
    exact isIso_of_reflects_iso _ (toColours hm _)
  · obtain ⟨j, f, h⟩ := exists_map_eq_of_system (hoPull (powerChart W)) e' e₀'
      (fun v => hP.exists_extension ε v) N v
    exact ⟨j, f, h _⟩
  · refine (pointVector_comp hm _ _ _ _ (hσ j) _).trans ((congrArg (pointVector hm _)
      ((exteriorPowerVector_map F hz _ _).trans ?_)).trans (pointVector_sum hm _ _ _ _))
    refine Eq.trans ?_ (exteriorPowerVector_sum F hz (List.nodup_finRange _) List.mem_finRange
      (a := fun a p => coeff (q a - p) ((u a ^ j)⁻¹ : k⟦X⟧ˣ).1)
      (v := fun _ p => D.coef (0 : ℕ) (p - (0 : ℕ))))
    exact congrArg (exteriorPowerVector F hz) (funext fun a => hcoef a j (q a))

end SatakeTheory.CoarseFunctor
