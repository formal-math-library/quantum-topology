import Canon.Lemmas.StatementNotions.WebsterWilliamson.IsometryCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TorusTower
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TowerTransport

/-!
# The Koszul tower of the isometries between lines

For two tuples of lines that depend on a parameter, the Koszul complex of the differences of their
classes resolves the direct image of the constant sheaf from the space of isometries between the
lines.  This holds for the tuples of all lines, whose classes are independent, and follows for all
other tuples by base change.

## Main results

* `LineIsometries.exists_koszulTower`: the Koszul tower of two tuples of lines.
-/

universe w

open CategoryTheory Limits TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {k : Type} [CommRing k] {X Y P Q : TopCat.{0}}
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

/-- The inverse image of a Koszul tower that begins with a direct image. -/
theorem exists_koszulTower_baseChange {q : P ⟶ X} {q' : Q ⟶ Y} {f : Y ⟶ X} {g : Q ⟶ P}
    (w : q' ≫ f = g ≫ q) (hw : IsIso ((baseChange k w).app (constantPlus k P))) {n : ℕ}
    {z : Fin n → CohomologyClass k X 2} {z' : Fin n → CohomologyClass k Y 2}
    (hz : ∀ i, pullClass f (z i) = z' i) (T : TriangleTower (koszulD z))
    (e : T.N 0 ≅ (directImagePlus k q).obj (constantPlus k P)) (hT : ∀ j, n < j → IsZero (T.N j)) :
    ∃ T' : TriangleTower (koszulD z'),
      Nonempty (T'.N 0 ≅ (directImagePlus k q').obj (constantPlus k Q)) ∧
        ∀ j, n < j → IsZero (T'.N j) := by
  obtain rfl : (fun i ↦ pullClass f (z i)) = z' := funext hz
  exact ⟨T.map (inverseImagePlus k f) (koszulIso _ (pullConstantIso f) n)
      (map_koszulD _ (pullConstantIso f) n z),
    ⟨(inverseImagePlus k f).mapIso e ≪≫ asIso ((baseChange k w).app (constantPlus k P)) ≪≫
      (directImagePlus k q').mapIso (pullConstantIso g)⟩,
    fun j hj ↦ (inverseImagePlus k f).map_isZero (hT j hj)⟩

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.LineIsometries

open StatementNotions.WebsterWilliamson

section Pullback

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] {ℓ m : ι → C(X, Line)}
  {ℓ' m' : ι → C(Y, Line)}

/-- The isometries between the lines of two tuples, over another space of parameters. -/
def pullback (f : C(Y, X)) (hℓ : ∀ i, (ℓ i).comp f = ℓ' i) (hm : ∀ i, (m i).comp f = m' i) :
    C(LineIsometries ℓ' m', LineIsometries ℓ m) where
  toFun z := ⟨(f z.1.1, z.1.2), fun i ↦ by
    obtain ⟨u, v, hu, hv, h⟩ := z.2 i
    exact ⟨u, v, hu.trans (DFunLike.congr_fun (hℓ i) _).symm,
      hv.trans (DFunLike.congr_fun (hm i) _).symm, h⟩⟩
  continuous_toFun := by fun_prop

end Pullback

variable {X Y : TopCat.{0}} {ι : Type} {ℓ m : ι → C(X, Line)} {ℓ' m' : ι → C(Y, Line)}

/-- The square of the isometries over two spaces of parameters. -/
theorem base_comp_pullback (f : C(Y, X)) (hℓ : ∀ i, (ℓ i).comp f = ℓ' i)
    (hm : ∀ i, (m i).comp f = m' i) :
    TopCat.ofHom (base (ℓ := ℓ') (m := m')) ≫ TopCat.ofHom f =
      TopCat.ofHom (pullback f hℓ hm) ≫ TopCat.ofHom base :=
  rfl

/-- The isometries are a torus bundle. -/
theorem isFreeQuotient_base [Finite ι] (ℓ m : ι → C(X, Line)) :
    IsFreeQuotient (ι → Circle) (TopCat.ofHom (base (ℓ := ℓ) (m := m))) where
  surjective := base_surjective
  isClosedMap := isClosedMap_base
  free _ _ := eq_one_of_smul_eq
  apply_eq_iff := base_eq_iff

variable {k : Type} [CommRing k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  {x : CohomologyClass k (TopCat.of Line) 2}

/-- The differences of the classes of lines over another space of parameters. -/
theorem pullClass_sub_pullClass {f : C(Y, X)} {ℓ m : C(X, Line)} {ℓ' m' : C(Y, Line)}
    (hℓ : ℓ.comp f = ℓ') (hm : m.comp f = m') :
    pullClass (TopCat.ofHom f) (pullClass (TopCat.ofHom ℓ) x - pullClass (TopCat.ofHom m) x) =
      pullClass (TopCat.ofHom ℓ') x - pullClass (TopCat.ofHom m') x := by
  subst hℓ hm
  rw [pullClass_sub, ← pullClass_comp, ← pullClass_comp]
  rfl

variable [T2Space X] [T2Space Y]

/-- Base change for the isometries. -/
theorem isIso_baseChange_pullback [Finite ι] (f : C(Y, X)) (hℓ : ∀ i, (ℓ i).comp f = ℓ' i)
    (hm : ∀ i, (m i).comp f = m' i) (G : DPlus k (TopCat.of (LineIsometries ℓ m))) :
    IsIso ((baseChange k (base_comp_pullback f hℓ hm)).app G) := by
  refine isIso_baseChange_app_of_isClosedMap _ isClosedMap_base isClosedMap_base
    (isFreeQuotient_base ℓ' m').isCompact_fibre ?_ ?_ G
  · intro y z hz z' hz' h
    exact Subtype.ext (Prod.ext (Eq.trans hz hz'.symm) (congrArg (fun z ↦ z.1.2) h))
  · intro y z hz
    refine ⟨⟨(y, z.1.2), fun i ↦ ?_⟩, rfl, Subtype.ext (Prod.ext hz.symm rfl)⟩
    obtain ⟨u, v, hu, hv, h⟩ := z.2 i
    exact ⟨u, v, (hu.trans (congrArg (ℓ i) hz)).trans (DFunLike.congr_fun (hℓ i) y),
      (hv.trans (congrArg (m i) hz)).trans (DFunLike.congr_fun (hm i) y), h⟩

variable {n : ℕ} (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x)
include hx

/-- The Koszul tower, if the cohomology ring is polynomial in the classes of the lines. -/
theorem exists_koszulTower_of_contractibleSpace (ℓ : Fin n ⊕ Fin n → C(X, Line))
    [ContractibleSpace (UnitVectors ℓ)] :
    ∃ T : TriangleTower (koszulD fun i : Fin n ↦ pullClass (TopCat.ofHom (ℓ (.inl i))) x -
        pullClass (TopCat.ofHom (ℓ (.inr i))) x),
      Nonempty (T.N 0 ≅ (directImagePlus k (TopCat.ofHom (base (ℓ := fun i ↦ ℓ (.inl i))
        (m := fun i ↦ ℓ (.inr i))))).obj (constantPlus k _)) ∧ ∀ j, n < j → IsZero (T.N j) := by
  have hA := StatementNotions.WebsterWilliamson.exists_algEquiv_cohomologyRing hx ℓ
  have hA' := exists_algEquiv_cohomologyRing hx ℓ
  obtain ⟨A, hA⟩ := hA
  obtain ⟨A', hA'⟩ := hA'
  exact exists_koszulTower_of_torusBundle (isFreeQuotient_base _ _) A (fun i ↦ hA (.inl i))
    (fun i ↦ hA (.inr i)) A' hA' fun i ↦ pullClass_base_eq _ _ i

/-- The Koszul tower over another space of parameters. -/
theorem exists_koszulTower_comp (ℓ : Fin n ⊕ Fin n → C(X, Line)) [ContractibleSpace (UnitVectors ℓ)]
    (f : C(Y, X)) {m m' : Fin n → C(Y, Line)} (hm : ∀ i, (ℓ (.inl i)).comp f = m i)
    (hm' : ∀ i, (ℓ (.inr i)).comp f = m' i) :
    ∃ T : TriangleTower (koszulD fun i : Fin n ↦
        pullClass (TopCat.ofHom (m i)) x - pullClass (TopCat.ofHom (m' i)) x),
      Nonempty (T.N 0 ≅ (directImagePlus k (TopCat.ofHom (base (ℓ := m) (m := m')))).obj
        (constantPlus k _)) ∧ ∀ j, n < j → IsZero (T.N j) := by
  have h := exists_koszulTower_of_contractibleSpace hx ℓ
  obtain ⟨T, ⟨e⟩, hT⟩ := h
  exact exists_koszulTower_baseChange (base_comp_pullback f hm hm')
    (isIso_baseChange_pullback f hm hm' _) (fun i ↦ pullClass_sub_pullClass (hm i) (hm' i)) T e hT

/-- **The Koszul tower of two tuples of lines.** -/
theorem exists_koszulTower (m m' : Fin n → C(Y, Line)) :
    ∃ T : TriangleTower (koszulD fun i : Fin n ↦
        pullClass (TopCat.ofHom (m i)) x - pullClass (TopCat.ofHom (m' i)) x),
      Nonempty (T.N 0 ≅ (directImagePlus k (TopCat.ofHom (base (ℓ := m) (m := m')))).obj
        (constantPlus k _)) ∧ ∀ j, n < j → IsZero (T.N j) :=
  exists_koszulTower_comp (X := TopCat.of (Fin n ⊕ Fin n → Line)) hx (fun i ↦ .eval i)
    (.pi (Sum.elim m m')) (fun _ ↦ rfl) fun _ ↦ rfl

end WebsterWilliamson.LineIsometries
