import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PulledProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushCofibres
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushMembers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.KilledColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.PointVectors

/-!
# Products of bundles with crystals as framed sheaves

Let `x` be a point of a proper curve.  The product of a sheaf on the target with a crystal on the
curve is a sheaf on the prestack of points of the curve with a map to the target from the
neighbourhood of the point.  Its framed sheaf is the pushforward of the product of the pullbacks.
So the colours with poles at `x` and the cofibres of their coefficients are framed sheaves of
products of a bundle with crystals.

## Main definitions

* `SatakeTheory.CoarseFunctor.framedProducts`: the framed sheaves of the products.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_framedProducts_iso`: pushforwards.
* `SatakeTheory.CoarseFunctor.exists_iso_framedProducts`: the largest and the smallest member of a
  family of coordinates.
* `SatakeTheory.CoarseFunctor.isCofibre_framedProducts`,
  `SatakeTheory.CoarseFunctor.exists_iso_tuplePush`: cofibres of coefficients.
-/

universe w v u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry
open DerivedGeometry.Prestack InfinityCat LanglandsSpectral LanglandsSpectral.RankOne
open LanglandsStatement Limits SatakeTheory.Tori Pretriangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {D : Type v} [Category.{w} D]
  [HasShift D ℤ] [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [MonoidalCategory D] [Linear k D] {C : PolarColours k H D} {d : ℕ}
  {V : FDComod.{u, u} k H} {b : Module.Basis (Fin d) k V}

/-- Cofibres of coefficients are determined up to isomorphism. -/
theorem PolarColours.IsCofibre.of_iso {n : ℕ} {I : Finset (Fin d × Set.Ico (-n : ℤ) n)} {K K' : D}
    (h : C.IsCofibre b I K) (e : K ≅ K') : C.IsCofibre b I K' := by
  obtain ⟨p, δ, h⟩ := h
  refine ⟨p ≫ e.hom, e.inv ≫ δ, isomorphic_distinguished _ h _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) e.hom_inv_id).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  · exact (congrArg (_ ≫ ·) ((shiftFunctor D (1 : ℤ)).map_id _)).trans (Category.comp_id _)

end

section

variable {B C D A : Type*} [Category* B] [Category* C] [Category* D] [Category* A]
  [MonoidalCategory C] [MonoidalCategory D] {G : B ⥤ C} (T : C ⥤ D) [T.LaxMonoidal] {Q : B ⥤ A}
  {G' : A ⥤ D} (τ : G ⋙ T ⟶ Q ⋙ G')

/-- Vectors along a square of functors are natural. -/
theorem squareVector_map {s s' : B} (u : 𝟙_ C ⟶ G.obj s) (f : s ⟶ s') :
    squareVector T τ u ≫ G'.map (Q.map f) = squareVector T τ (u ≫ G.map f) := by
  rw [squareVector, squareVector, ← mapVector_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (τ.naturality f).symm

end

/-- Vectors along a commutative square are natural. -/
theorem pullVector_map {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {P S B Q : Prestack k} {p : P ⟶ S} {q : Q ⟶ P}
    {b : Q ⟶ B} {r : B ⟶ S} (w : q ≫ p = b ≫ r) {s s' : ColoursQCoh hm S}
    (u : 𝟙_ _ ⟶ (pullbackColourMap hm p).obj s) (f : s ⟶ s') :
    pullVector w u ≫ (pullbackColourMap hm b).map ((pullbackColourMap hm r).map f) =
      pullVector w (u ≫ (pullbackColourMap hm p).map f) := by
  rw [pullVector_eq, pullVector_eq]
  exact squareVector_map (pullbackColourMap hm q) (pullbackSquare hm w) u f

open FramedFamily

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours commShiftLeftColours isTriangulatedLeftColours
  commShiftToColours isTriangulated_toColours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (x : (algebraPoints X).sections) {W E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Prestack.Hom.points e)) {ι : Type u} [Fintype ι] [Nonempty ι]
  {Y : Prestack k} (r : tuplesDeRham X ι ⟶ Y)

/-- **Products of a sheaf on the target with crystals**, as framed sheaves. -/
abbrev framedProducts (c : SheafClasses W) : StableHomotopy (isStableCategory_qcoh Y) ⥤
    StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x))) :=
  hoPull r ⋙ spreadFunctor X (fun _ : ι => c) ⋙ framedColours e he ι

/-- Products with the structure sheaf of the target. -/
theorem nonempty_framedProducts_one_iso : Nonempty (framedProducts x e he r 1 ≅
    hoPull r ⋙ hoPull (spreadProj X W ι) ⋙ framedColours e he ι) := by
  obtain ⟨i⟩ := nonempty_tensorClass_one_iso (Y := spreadPrestack X W ι)
  have h : spreadClass X (fun _ : ι => (1 : SheafClasses W)) = 1 := by simp [spreadClass]
  rw [framedProducts, spreadFunctor, h]
  exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ i ≪≫
    Functor.rightUnitor _) _)⟩

variable {x} [Subsingleton ι] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} (i : ι)

/-- **The framed sheaves of products** are pushforwards of products of pullbacks. -/
theorem nonempty_framedProducts_iso {K : ColoursQCoh hm W} {c : SheafClasses W}
    (hK : toSkeleton K = c) : Nonempty (framedProducts x e he r c ≅ toColours hm Y ⋙
      pullbackColourMap hm (freePoint e he r) ⋙ tensorLeft ((pullbackColourMap hm
        (freeValue e he i)).obj K) ⋙ pushFunctor (F := framedPullbacks hm e he)
          (hasPush_tuples (x := x) e he ι hm)) := by
  let f := forgetPoint x e he (.tuples X ι)
  let g := (tuplesSpreadIso X W ι).hom
  let q := forgetTuples (x := x) ι e he ≫ spreadProj X W ι
  obtain ⟨κ⟩ := nonempty_pull_spreadFunctor_iso (hm := hm) (f := f) (g := g) (q := q)
    (v := freeValue e he i) (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm hK
  let P := pushFunctor (F := framedPullbacks hm e he) (hasPush_tuples (x := x) e he ι hm)
  let T := tensorLeft ((pullbackColourMap hm (freeValue (x := x) e he i)).obj K)
  let S := spreadFunctor X (fun _ : ι => c)
  let R := pullbackColourMap hm r
  let Q := pullbackColourMap hm q
  let a : hoPull (f ≫ g) ⋙ toColours hm _ ≅ (toColours hm _ ⋙ pullbackColourMap hm g) ⋙
    pullbackColourMap hm f := toColoursPullComp hm f g
  let b : hoPull r ⋙ toColours hm _ ≅ toColours hm _ ⋙ R := toColoursPull hm r
  let d : R ⋙ Q ≅ pullbackColourMap hm (freePoint e he r) :=
    eqToIso (pullbackColourMap_comp hm (Category.assoc _ _ _))
  let t : framedColours e he ι ≅ hoPull (f ≫ g) ⋙ toColours hm _ ⋙ P := Iso.refl _
  let j : S ⋙ framedColours e he ι ≅ (toColours hm _ ⋙ Q ⋙ T) ⋙ P :=
    Functor.isoWhiskerLeft S (t ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight a P) ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight κ P
  let l : R ⋙ (Q ⋙ T) ⋙ P ≅ pullbackColourMap hm (freePoint e he r) ⋙ T ⋙ P :=
    Functor.isoWhiskerLeft R (Functor.associator _ _ _) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight d (T ⋙ P)
  exact ⟨Functor.isoWhiskerLeft (hoPull r) (j ≪≫ Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight b ((Q ⋙ T) ⋙ P) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (toColours hm Y) l⟩

variable {r} {z : Prestack.point k ⟶ Y} (hz : constantPoint ι x ≫ r = z) {H : Type u} [CommRing H]
  [HopfAlgebra k H] {R : RepresentationVectors (pullbackColourMap hm e) k H}
  {D : PoleVectors (pullbackColourMap hm z)} {V : FDComod.{u, u} k H} {d n : ℕ}
  (b : Module.Basis (Fin d) k V)

omit [Subsingleton ι] in
/-- **Cofibres of coefficients** are pushforwards of sheaves over one further point. -/
theorem exists_iso_tuplePush {I : Finset (Fin d × Set.Ico (-n : ℤ) n)} {K}
    (hK : (framedPolar e he hz i R D).IsCofibre b I K) :
    ∃ c : ColoursQCoh hm ((framedSpreads x e he).obj (tuples x ι)),
      Nonempty (K ≅ FramedConvolution.tuplePush c) := by
  obtain ⟨q, δ, h⟩ := hK
  let G := (framedPullbacks hm e he).map (constantTuple x ι)
  have : G.IsRightAdjoint := isRightAdjoint_colourPullback hm
    ((isAdjointableMap_of_comp_toAll x (constantTuple_comp_toAll x ι)).framedSpreads e he)
  obtain ⟨a, -, i, -⟩ := exists_iso_pushFunctor_obj (F := framedPullbacks hm e he)
    (E' := toColours hm _) (hasPush_tuples e he ι hm) (constantTuple_comp_toAll x ι)
    ((Adjunction.ofIsRightAdjoint G).isUniversalArrowTo_unit _) _ ⟨δ, h⟩
  exact ⟨a, ⟨i.symm⟩⟩

variable [IsIso r] {s : ColoursQCoh hm Y} {u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj s}
  (hu : (pullbackColourMap hm z).IsUniversalArrowTo u) (hR : ∀ M, Function.Bijective
    fun (g : (pullbackColourMap hm e).obj (R.obj V) ⟶ M) j => R.vector V (b.coord j) ≫ g)

include hu hR

/-- **The cofibre of the coefficients** of given degrees, from the crystals. -/
theorem isCofibre_framedProducts {J : Finset (Set.Ico (-n : ℤ) n)}
    {I : Finset (Fin d × Set.Ico (-n : ℤ) n)} (hI : ∀ i, i ∈ I ↔ i.2 ∈ J)
    {f : {j // j ∉ J} → (s ⟶ D.obj n)}
    (hf : ∀ j, u ≫ (pullbackColourMap hm z).map (f j) = D.coef n j.1) {K : ColoursQCoh hm Y}
    {q : D.obj n ⟶ K} {δ : _} (hT : Triangle.mk (biproduct.desc f) q δ ∈ distTriang _)
    {A : StableHomotopy (isStableCategory_qcoh Y)} (a : (toColours hm Y).obj A ≅ K) :
    (framedPolar e he hz i R D).IsCofibre b I
      ((framedProducts x e he r (toSkeleton (R.obj V))).obj A) := by
  obtain ⟨τ⟩ := nonempty_framedProducts_iso (x := x) e he r (hm := hm) i (K := R.obj V) rfl
  let Φ := pullbackColourMap hm (freePoint (x := x) e he r)
  let P := pushFunctor (F := framedPullbacks hm e he) (hasPush_tuples (x := x) e he ι hm)
  let T := tensorLeft ((pullbackColourMap hm (freeValue (x := x) e he i)).obj (R.obj V))
  have hf' (j) : pullVector (toPoint_comp_eq e he hz) u ≫
      (pullbackColourMap hm ((framedSpreads x e he).map (constantTuple x ι))).map (Φ.map (f j)) =
        (D.pull (toPoint_comp_eq e he hz)).coef n j.1 := by
    rw [PoleVectors.pull_coef, ← hf]
    exact pullVector_map _ u (f j)
  obtain ⟨K', q', δ', hT'⟩ := distinguished_cocone_triangle (biproduct.desc fun j => Φ.map (f j))
  have h₁ : (fun j => (Iso.refl (Φ.obj s)).hom ≫ Φ.map (f j)) = fun j => Φ.map (f j) :=
    funext fun j => Category.id_comp _
  obtain ⟨j, -⟩ := exists_iso_obj_of_distinguished (L := Φ) (Iso.refl _) hT (cast (congrArg
    (fun g => Triangle.mk (biproduct.desc g) q' δ' ∈ distTriang _) h₁.symm) hT')
  have h := PolarColours.isCofibre_ofPush (F := framedPullbacks hm e he)
    (E' := toColours hm _) (hasPush_tuples e he ι hm) (constantTuple_comp_toAll x ι)
    (toAll_mul_self _) (R := R.pull (framePoint_comp_eq e he i))
    (P := D.pull (toPoint_comp_eq e he hz)) b
    (fun N => bijective_comp_freePoint e he hz hu i hR _) hI (f := fun j => Φ.map (f j)) hf' hT'
  exact h.of_iso (P.mapIso (T.mapIso (j.symm ≪≫ (Φ.mapIso a).symm)) ≪≫ (τ.app A).symm)

/-- **The largest and the smallest member** of a family of coordinates, from the crystals for the
bounds `n` and `-n` for the poles. -/
theorem exists_iso_framedProducts (hD : D.HasSteps u) {F : CoordinateFamily
      (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x))))
      (Fin d × Set.Ico (-n : ℤ) n)}
    {p : ∀ I, (framedPolar e he hz i R D).obj V n ⟶ F.obj I} [IsIso (p Finset.univ)]
    (hp : p Finset.univ ≫ F.res (Finset.empty_subset _) = p ∅)
    (hp' : ∃ δ, Triangle.mk (biproduct.desc fun j :
      {j : Fin d × Set.Ico (-n : ℤ) n // j ∉ (∅ : Finset _)} =>
        (framedPolar e he hz i R D).coef V n j.1.2 (b.coord j.1.1)) (p ∅) δ ∈ distTriang _)
    {A A' : StableHomotopy (isStableCategory_qcoh Y)} {f : A ⟶ A'}
    (a : (toColours hm Y).obj A ≅ D.obj n) (a' : (toColours hm Y).obj A' ≅ D.obj (-n))
    (ha : (toColours hm Y).map f ≫ a'.hom = a.hom ≫ D.incl (neg_le_self n.cast_nonneg)) :
    ∃ (j : (framedProducts x e he r (toSkeleton (R.obj V))).obj A ≅ F.obj Finset.univ)
      (j' : (framedProducts x e he r (toSkeleton (R.obj V))).obj A' ≅ F.obj ∅),
      (framedProducts x e he r (toSkeleton (R.obj V))).map f ≫ j'.hom =
        j.hom ≫ F.res (Finset.empty_subset _) := by
  obtain ⟨τ⟩ := nonempty_framedProducts_iso (x := x) e he r (hm := hm) i (K := R.obj V) rfl
  obtain ⟨δ, hδ⟩ := hp'
  let P := pushFunctor (F := framedPullbacks hm e he) (hasPush_tuples (x := x) e he ι hm)
  let T := tensorLeft ((pullbackColourMap hm (freeValue (x := x) e he i)).obj (R.obj V))
  let G := pullbackColourMap hm (freePoint (x := x) e he r) ⋙ T ⋙ P
  obtain ⟨j, hj⟩ := PolarColours.exists_iso_push_empty (F := framedPullbacks hm e he)
    (E' := toColours hm _) (hasPush_tuples e he ι hm) (constantTuple_comp_toAll x ι)
    (toAll_mul_self _) (hD.pull (toPoint_comp_eq e he hz)) b
    (fun N => bijective_comp_freePoint e he hz hu i hR _) hδ
  let q₀ := asIso (p Finset.univ)
  let q : G.obj (D.obj n) ≅ F.obj Finset.univ := q₀
  let q' : G.obj (D.obj (-n)) ≅ F.obj ∅ := j
  have h : G.map (D.incl (neg_le_self n.cast_nonneg)) ≫ q'.hom =
    q.hom ≫ F.res (Finset.empty_subset _) := hj.trans hp.symm
  refine ⟨τ.app A ≪≫ G.mapIso a ≪≫ q, τ.app A' ≪≫ G.mapIso a' ≪≫ q', ?_⟩
  refine (τ.hom.naturality_assoc f _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (τ.hom.app A ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q'.hom) ((G.map_comp _ _).symm.trans
    ((congrArg G.map ha).trans (G.map_comp _ _)))).trans ((Category.assoc _ _ _).trans
      ((congrArg (G.map a.hom ≫ ·) h).trans (Category.assoc _ _ _).symm)))

end SatakeTheory.CoarseFunctor

end
