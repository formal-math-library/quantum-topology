import Canon.Lemmas.MainEquivalence.Punctured.Proofs.UnimodularSolutions
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.ZerosMap
import Canon.Lemmas.MainEquivalence.Zeros.UnimodularCoordinates

/-!
# The zeros of sections over a chart of the stack of lines

Let `ℓ` be a chart of the stack of lines on a curve with a universal section.  The scheme of the
ordered zeros of this section, where its coordinates have no common zero, maps to the slice of the
line of a divisor at `ℓ`, and pullback of crystals along this map is fully faithful: the points of
this scheme are those of the slice with a solution of a linear equation.

## Main results

* `MainEquivalence.exists_zerosMap`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement LanglandsSpectral
open SatakeTheory SatakeTheory.MainEquivalence DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (sheafPullback)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace MainEquivalence

variable {k : Type u} [Field k]

theorem full_and_faithful_comp [CharZero k] {A B C : ClassicalPrestack k}
    (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory)
    [(sheafPullback (deRhamMap F)).IsEquivalence] [(sheafPullback (deRhamMap G)).Full]
    [(sheafPullback (deRhamMap G)).Faithful] : (sheafPullback (deRhamMap (F.comp G))).Full ∧
      (sheafPullback (deRhamMap (F.comp G))).Faithful := by
  have h : sheafPullback (deRhamMap (F.comp G)) =
      sheafPullback (deRhamMap G) ⋙ sheafPullback (deRhamMap F) :=
    Prestack.sheafPullback_comp (deRhamMap F) (deRhamMap G)
  rw [h]
  exact ⟨inferInstance, inferInstance⟩

section Algebra

variable {A : CommAlgCat.{u} k} {n : ℕ} {x : Fin n → A}

/-- Maps out of the cover give solutions of the equation. -/
theorem sum_mul_coordinate {B : CommAlgCat.{u} k} (φ : .of k (UnimodularCover x) ⟶ B)
    {a : Fin n → B} (ha : ∀ i, a i = φ (algebraMap A (UnimodularCover x) (x i))) :
    ∑ i, a i * φ (UnimodularCover.coordinate x i) = 1 := by
  simp only [ha]
  exact (Finset.sum_congr rfl fun i _ => (map_mul φ.hom _ _).symm).trans
    ((map_sum φ.hom _ _).symm.trans
      ((congrArg φ.hom UnimodularCover.sum_mul_coordinate).trans (map_one _)))

theorem specHom_comp_unimodularMap {T : Over (Spec (CommRingCat.of k))}
    (p : T ⟶ (algSpec (.of k)).obj (op (.of k (UnimodularCover x))))
    (c : (schemePointsPrestack T).obj) : specHom (p ≫ unimodularMap x) c =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ _) ≫ specHom p c := by
  refine (eq_specHom ?_).symm
  rw [op_comp, Functor.map_comp]
  exact (congrArg (· ≫ unimodularMap x) (map_specHom p c)).trans (Category.assoc _ _ _)

end Algebra

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ι : Type u} [Fintype ι] {ℓ v : BunPoint X (lineUnits k)} {m : ℓ ⟶ v} {s : SectionOfLine v.torsor}
  (hs : IsUniversalSection m s)

namespace IsUniversalSection

/-- The map from the line of the universal section to the line of a divisor. -/
def toDivisor (a : (sliceTotal (divisorMap X ι) ℓ).obj) : v ⟶ (divisorMap X ι).obj a.1 :=
  (hs a.2 (divisorSection a.1.2)).choose

theorem comp_toDivisor (a : (sliceTotal (divisorMap X ι) ℓ).obj) : m ≫ hs.toDivisor a = a.2 :=
  (hs a.2 (divisorSection a.1.2)).choose_spec.1.1

theorem toDivisor_comp_toFun (a : (sliceTotal (divisorMap X ι) ℓ).obj) :
    (hs.toDivisor a).torsor.hom ≫ s.toFun = (divisorSection a.1.2).toFun :=
  (hs a.2 (divisorSection a.1.2)).choose_spec.1.2

theorem eq_toDivisor {a : (sliceTotal (divisorMap X ι) ℓ).obj} {g : v ⟶ (divisorMap X ι).obj a.1}
    (h : m ≫ g = a.2) (h' : g.torsor.hom ≫ s.toFun = (divisorSection a.1.2).toFun) :
    g = hs.toDivisor a :=
  (hs a.2 (divisorSection a.1.2)).choose_spec.2 g ⟨h, h'⟩

theorem toDivisor_comp {a b : (sliceTotal (divisorMap X ι) ℓ).obj} (f : a ⟶ b) :
    hs.toDivisor a ≫ (divisorMap X ι).map f.1 = hs.toDivisor b := by
  refine hs.eq_toDivisor ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (divisorMap X ι).map f.1) (hs.comp_toDivisor a)).trans f.2)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hs.toDivisor_comp_toFun a)).trans
      (divisorHom_comp_divisorSection f.1.1 fun i => congrFun f.1.2 i))

variable {n : ℕ} (x : Fin n → v.algebra)

/-- The coordinates of the section of the line of a divisor. -/
def zerosCoordinate (a : (sliceTotal (divisorMap X ι) ℓ).obj) (i : Fin n) :
    (sliceTotal (divisorMap X ι) ℓ).p.obj a :=
  (hs.toDivisor a).map (x i)

theorem map_zerosCoordinate {a b : (sliceTotal (divisorMap X ι) ℓ).obj} (f : a ⟶ b) (i : Fin n) :
    ((sliceTotal (divisorMap X ι) ℓ).p.map f).hom (hs.zerosCoordinate x a i) =
      hs.zerosCoordinate x b i :=
  congrArg (fun g => g.map (x i)) (hs.toDivisor_comp f)

end IsUniversalSection

section Cover

variable {n : ℕ} {x : Fin n → v.algebra} {T : Over (Spec (CommRingCat.of k))}
  {p : T ⟶ (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))} {y : ι → (T ⟶ X)}
  (hy : (s.pullback (X ◁ (p ≫ unimodularMap x))).HasZeros y)

theorem map_toDivisor_zerosMap (c : (schemePointsPrestack T).obj) :
    (hs.toDivisor ⟨(schemeTuple y).obj c, m ≫ zerosHom hy c⟩).map =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ _) ≫ specHom p c :=
  (congrArg BunPoint.Hom.map (hs.eq_toDivisor (a := ⟨(schemeTuple y).obj c, m ≫ zerosHom hy c⟩) rfl
    (zerosHom_comp_toFun hy c))).symm.trans
      ((map_zerosHom hy c).trans (specHom_comp_unimodularMap p c))

/-- **The points of the scheme of zeros** are those of the slice with a solution of the equation
given by the coordinates. -/
def coverMap : (schemePointsPrestack T).toBasedCategory ⥤ᵇ (elementsPrestack
    (sliceTotal (divisorMap X ι) ℓ) (unimodularSolutions (hs.zerosCoordinate x)
      (hs.map_zerosCoordinate x))).toBasedCategory where
  toFunctor :=
    { obj := fun c => ⟨(zerosMap hy m).obj c,
        fun i => specHom p c (UnimodularCover.coordinate x i),
        sum_mul_coordinate (specHom p c) fun i =>
          congrArg (fun f => f (x i)) (map_toDivisor_zerosMap hs hy c)⟩
      map := fun f => ⟨(zerosMap hy m).map f, Subtype.ext (funext fun i =>
        congrArg (fun q => q (UnimodularCover.coordinate x i)) (specHom_comp p f))⟩
      map_id := fun c => Subtype.ext ((zerosMap hy m).map_id c)
      map_comp := fun f g => Subtype.ext ((zerosMap hy m).map_comp f g) }
  w := (zerosMap hy m).w

instance : (coverMap hs hy).Faithful where
  map_injective h := Subtype.ext (congrArg (fun q => q.1.1.1) h)

/-- Maps of the points of the slice with solutions respect the maps out of the cover. -/
theorem specHom_comp_of_hom {c d : (schemePointsPrestack T).obj}
    (q : (coverMap hs hy).obj c ⟶ (coverMap hs hy).obj d) :
    specHom p c ≫ q.1.1.1 = specHom p d := by
  refine CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective (UnimodularCover.ringHom_ext
    (fun a => ?_) fun i => congrFun (congrArg Subtype.val q.2) i))
  exact congrArg (fun f => f a) (((congrArg (· ≫ q.1.1.1)
    (map_toDivisor_zerosMap hs hy c)).symm.trans (congrArg BunPoint.Hom.map
      (hs.toDivisor_comp q.1))).trans (map_toDivisor_zerosMap hs hy d))

variable (hT : ∀ {Q : Over (Spec (CommRingCat.of k))}
  (q : Q ⟶ (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))) (z : ι → (Q ⟶ X)),
    (s.pullback (X ◁ (q ≫ unimodularMap x))).HasZeros z →
      ∃! f : Q ⟶ T, f ≫ p = q ∧ ∀ i, f ≫ y i = z i)
include hT

theorem full_coverMap : (coverMap hs hy).Full where
  map_surjective {c d} q := by
    have h : (algSpec (.of k)).map q.1.1.1.op ≫ c.2 = d.2 := by
      refine (hT (d.2 ≫ p) (fun i => d.2 ≫ y i) (hy.comp (Category.assoc _ _ _).symm)).unique
        ⟨?_, fun i => (Category.assoc _ _ _).trans (congrFun q.1.1.2 i)⟩ ⟨rfl, fun i => rfl⟩
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (map_specHom p c).symm).trans ?_)
      exact ((algSpec (.of k)).map_comp _ _).symm.trans ((congrArg (fun f => (algSpec (.of k)).map
        (Quiver.Hom.op f)) (specHom_comp_of_hom hs hy q)).trans (map_specHom p d))
    exact ⟨⟨q.1.1.1, h⟩, rfl⟩

omit hs hy in
/-- The points of the scheme of zeros, from maps to lines of divisors and maps out of the cover. -/
theorem exists_toZeros {A : CommAlgCat.{u} k} {z : ι → ((algSpec (.of k)).obj (op A) ⟶ X)}
    {g : v ⟶ ⟨A, divisorLine z⟩} (hg : g.torsor.hom ≫ s.toFun = (divisorSection z).toFun)
    {φ : .of k (UnimodularCover x) ⟶ A}
    (hφ : CommAlgCat.ofHom (IsScalarTower.toAlgHom k v.algebra _) ≫ φ = g.map) :
    ∃ t : (algSpec (.of k)).obj (op A) ⟶ T, (fun i => t ≫ y i) = z ∧ φ = specHom p ⟨A, t⟩ := by
  have h : (algSpec (.of k)).map φ.op ≫ unimodularMap x = (algSpec (.of k)).map g.map.op := by
    rw [← hφ, op_comp, Functor.map_comp]
  obtain ⟨t, ⟨ht, htz⟩, -⟩ := hT ((algSpec (.of k)).map φ.op) z
    ((hasZeros_divisorSection z).of_mapOver (congrArg (X ◁ ·) h.symm) g.torsor (.ofPullback _ _) hg
      rfl)
  exact ⟨t, funext htz, eq_specHom (c := ⟨A, t⟩) ht.symm⟩

theorem surjective_coverMap : Function.Surjective (coverMap hs hy).obj := by
  rintro ⟨⟨⟨A, z⟩, g⟩, w⟩
  obtain ⟨G, hG, hg, c, h, hc⟩ : ∃ G : v ⟶ ⟨A, divisorLine z⟩,
      G.torsor.hom ≫ s.toFun = (divisorSection z).toFun ∧ m ≫ G = g ∧
        ∃ c : Fin n → A, ∑ i, G.map.hom (x i) * c i = 1 ∧ c = w.1 :=
    ⟨hs.toDivisor ⟨⟨A, z⟩, g⟩, hs.toDivisor_comp_toFun _, hs.comp_toDivisor _, w.1, w.2, rfl⟩
  have hφ : CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ _) ≫
      CommAlgCat.ofHom (UnimodularCover.lift G.map.hom c h) = G.map :=
    CommAlgCat.hom_ext (AlgHom.ext fun a => UnimodularCover.lift_algebraMap _ _ h a)
  obtain ⟨t, rfl, ht⟩ := exists_toZeros hT hG hφ
  have hG' : G = zerosHom hy ⟨A, t⟩ := eq_zerosHom (c := ⟨A, t⟩) (hφ.symm.trans
    ((congrArg (_ ≫ ·) ht).trans (specHom_comp_unimodularMap p ⟨A, t⟩).symm)) hG
  obtain rfl : m ≫ zerosHom hy ⟨A, t⟩ = g := (congrArg (m ≫ ·) hG').symm.trans hg
  refine ⟨⟨A, t⟩, congrArg (Sigma.mk _) (Subtype.ext (funext fun i => ?_))⟩
  exact (congrArg (fun f => f (UnimodularCover.coordinate x i)) ht).symm.trans
    ((UnimodularCover.lift_coordinate _ _ h i).trans (congrFun hc i))

theorem isEquivalence_sheafPullback_coverMap [CharZero k] :
    (sheafPullback (deRhamMap (coverMap hs hy))).IsEquivalence := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleFamily k
  have := full_coverMap hs hy hT
  exact Prestack.isEquivalence_qcohHo_map_of_rlp _ (MorphismProperty.of_isPullback
    (isPullback_deRhamPoints (coverMap hs hy))
      (InfinityCat.trivialFibrations_nerveMap _ (surjective_coverMap hs hy hT)))

end Cover

/-- **The zeros of the universal section over a chart of the stack of lines.** The scheme of these
zeros, where the coordinates of the section have no common zero, maps to the slice of the line of a
divisor at the chart, and pullback of crystals along this map is fully faithful. -/
theorem exists_zerosMap [CharZero k] {ℓ v : BunPoint X (lineUnits k)} {m : ℓ ⟶ v}
    {s : SectionOfLine v.torsor} (hs : IsUniversalSection m s) {n : ℕ} {x : Fin n → v.algebra}
    (hx : IsSectionCoordinates m s x) {T : Over (Spec (CommRingCat.of k))}
    {p : T ⟶ (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))} {y : ι → (T ⟶ X)}
    (hy : (s.pullback (X ◁ (p ≫ unimodularMap x))).HasZeros y)
    (hT : ∀ {Q : Over (Spec (CommRingCat.of k))}
      (q : Q ⟶ (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))) (z : ι → (Q ⟶ X)),
        (s.pullback (X ◁ (q ≫ unimodularMap x))).HasZeros z →
          ∃! f : Q ⟶ T, f ≫ p = q ∧ ∀ i, f ≫ y i = z i) :
    ∃ κ : (schemePointsPrestack T).toBasedCategory ⥤ᵇ
        (sliceTotal (divisorMap X ι) ℓ).toBasedCategory,
      κ.comp (elementsProj _ _) = schemeTuple y ∧
      κ.comp (chartMap (divisorMap X ι) ℓ) = ofFunctorMap ((Scheme.schemePoints _).map
          (p ≫ unimodularMap x ≫ (algSpec (.of k)).map m.map.op)) ∧
      (∀ (σ : Equiv.Perm ι) (a : T ⟶ T), (∀ i, a ≫ y i = y (σ i)) → a ≫ p = p →
        (ofFunctorMap ((Scheme.schemePoints _).map a)).comp (κ.comp (sliceMap (divisorMap X ι) ℓ)) =
          κ.comp (sliceMap (divisorMap X ι) ℓ)) ∧
      (sheafPullback (deRhamMap κ)).Full ∧ (sheafPullback (deRhamMap κ)).Faithful := by
  refine ⟨zerosMap hy m, rfl, ?_, fun σ a ha hp => comp_zerosMap_comp_sliceMap hy ha ?_, ?_⟩
  · rw [zerosMap_comp_chartMap, Category.assoc]
  · rw [← Category.assoc, hp]
  have := isEquivalence_sheafPullback_coverMap hs hy hT
  obtain ⟨_, _⟩ := full_and_faithful_unimodularSolutions (hs.map_zerosCoordinate x)
    fun a : (sliceTotal (divisorMap X ι) ℓ).obj =>
      hx.span_eq_top hs (hs.toDivisor_comp_toFun a) (hasZeros_divisorSection a.1.2)
  exact full_and_faithful_comp (coverMap hs hy) (elementsProj _ _)

end MainEquivalence
