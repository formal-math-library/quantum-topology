import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.Proofs.RanPieces
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.CrystalValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.ZigzagCouniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.DiagonalTruncations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.StrataPushforward

/-!
# Parts of truncations of sheaves over the Ran space

Let `M` be a sheaf on the spread of `B` over the Ran space.  A map from the value of `M` at a tuple
without labels to a coconnective object gives one from the value of the truncation of `M` to degree
zero.  Suppose that the crystal of maps from a family of colours to the restriction of `M` has
truncations that restrict to diagonals without maps from higher connective objects.  Then an
isomorphism from a crystal `A` to the truncation of this crystal to degree zero, with prescribed
values at a point, gives a couniversal map from the image of `A` to the truncation of `M`, with
prescribed values.

## Main results

* `SatakeTheory.CoarseFunctor.exists_value_truncGELE`
* `SatakeTheory.CoarseFunctor.exists_couniversal_truncGELE`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori
open CategoryTheory.Triangulated (TStructure)
open DerivedGeometry.Prestack
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] uniqueLabels

section Formal

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {F : C ⥤ D}
  [F.CommShift ℤ] [F.IsTriangulated] (T : TStructure C) {p : ObjectProperty D}
  (hF : ∀ Z, T.le 0 Z → p (F.obj Z)) {Q : D}
  (hQ : ∀ Z, p Z → ∀ f : Z⟦(1 : ℤ)⟧ ⟶ Q, f = 0)

include hF hQ

/-- **Maps from the value at a truncation** to an object that receives no maps from suspensions. -/
theorem bijective_map_truncGEπ_comp (W : C) : Function.Bijective
    fun κ : F.obj ((T.truncGE 0).obj W) ⟶ Q => F.map ((T.truncGEπ 0).app W) ≫ κ := by
  have hT := F.map_distinguished _ (T.triangleLTGE_distinguished 0 W)
  have h₀ (f : F.obj ((T.truncLT 0).obj W) ⟶ Q) : f = 0 := by
    have : T.le 0 (((T.truncLT 0).obj W)⟦(-1 : ℤ)⟧) := by
      have := T.isLE_truncLT_obj W 0 (-1)
      exact (T.isLE_shift ((T.truncLT 0).obj W) (-1) (-1) 0).le
    have e : F.obj ((T.truncLT 0).obj W) ≅ (F.obj (((T.truncLT 0).obj W)⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ :=
      F.mapIso ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).app _).symm ≪≫
        (F.commShiftIso (1 : ℤ)).app _
    rw [← cancel_epi e.inv, comp_zero]
    exact hQ _ (hF _ this) _
  have h₁ (f : (F.obj ((T.truncLT 0).obj W))⟦(1 : ℤ)⟧ ⟶ Q) : f = 0 := by
    have := T.isLE_truncLT_obj W 0 (-1)
    exact hQ _ (hF _ (T.isLE_of_le ((T.truncLT 0).obj W) (-1) 0).le) f
  refine ⟨fun κ κ' h => sub_eq_zero.1 ?_, fun g => ?_⟩
  · obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hT (κ - κ')
      ((Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 h))
    rw [hg]
    exact (congrArg (_ ≫ ·) (h₁ g)).trans comp_zero
  · obtain ⟨κ, hκ⟩ := Triangle.yoneda_exact₂ _ hT g (h₀ _)
    exact ⟨κ, hκ.symm⟩

end Formal

/-- For one label, being connective on the strata is being connective. -/
theorem connectiveHo_of_strataConnective {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {J : Type u} [Unique J] {Y : Prestack k}
    {q : Y ⟶ tuplesDeRham X J} {Z : qcohHo.obj (op Y)} (hZ : strataConnective q Z) :
    connectiveHo Y Z := by
  have hJ : distinctPoints X J = Set.univ :=
    Set.eq_univ_of_forall fun _ _ _ _ => Function.injective_of_subsingleton _
  have h₁ : IsIso (distinctInclusion X J) := isIso_subprestackMap distinctPoints_closed hJ
  have h := hZ (f := id) Function.surjective_id (𝟙 Y) (q ≫ inv (distinctInclusion X J))
    (by simp [tuplesDiagonal_id])
  rwa [sheafPullback_id] at h

section Point

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {t : ∀ n : ℕ, TStructure
    (StableHomotopy (isStableCategory_qcoh (spreadPrestack X B (Labels.{u} n))))}
  {T : TStructure (StableHomotopy (isStableCategory_qcoh (ranSpread X B)))}
  (ht : ∀ n Z, (t n).le 0 Z ↔ strataConnective (spreadProj X B (Labels.{u} n)) Z)
  (hT : ∀ M, T.le 0 M ↔ ∀ n, (t n).le 0
    ((hoPull (spreadRange X B (Labels.{u} n))).obj M))
  (o : point k ⟶ spreadPrestack X B (Labels.{u} 0))

include ht hT

/-- Values at a tuple without labels keep upper bounds. -/
theorem connectiveHo_map_spreadRange {M : StableHomotopy (isStableCategory_qcoh (ranSpread X B))}
    (hM : T.le 0 M) :
    connectiveHo (point k) ((hoPull (o ≫ spreadRange X B (Labels.{u} 0))).obj M) :=
  (congrArg (fun F : StableHomotopy (isStableCategory_qcoh (ranSpread X B)) ⥤
    StableHomotopy (isStableCategory_qcoh (point k)) => connectiveHo (point k) (F.obj M))
      (sheafPullback_comp o (spreadRange X B (Labels.{u} 0)))).mpr
    (connectiveHo_pullback o (connectiveHo_of_strataConnective ((ht 0 _).1 ((hT M).1 hM 0))))

/-- **Values of a truncation at a point**: maps from the value of a sheaf over the Ran space at a
tuple without labels to an object that receives no maps from suspensions give maps from the value of
its truncation. -/
theorem exists_value_truncGELE {Q : StableHomotopy (isStableCategory_qcoh (point k))}
    (hQ : ∀ Z : StableHomotopy (isStableCategory_qcoh (point k)), connectiveHo (point k) Z →
      ∀ f : Z⟦(1 : ℤ)⟧ ⟶ Q, f = 0) {M : StableHomotopy (isStableCategory_qcoh (ranSpread X B))}
    (κ : (hoPull (o ≫ spreadRange X B (Labels.{u} 0))).obj M ⟶ Q) :
    ∃ κ' : (hoPull (o ≫ spreadRange X B (Labels.{u} 0))).obj ((T.truncGELE 0 0).obj M) ⟶ Q,
      (hoPull (o ≫ spreadRange X B (Labels.{u} 0))).map ((T.truncGEπ 0).app _) ≫ κ' =
        (hoPull (o ≫ spreadRange X B (Labels.{u} 0))).map ((T.truncLEι 0).app M) ≫ κ := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_qcoh (ranSpread X B)) (hD := isStableCategory_qcoh (point k))
    (preservesSmallColimits_underlyingPullback_field (o ≫ spreadRange X B (Labels.{u} 0)))
  exact (bijective_map_truncGEπ_comp (F := hoPull _) T (p := fun Z => connectiveHo (point k) Z)
    (fun Z => connectiveHo_map_spreadRange ht hT o) hQ _).2 _

end Point

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
  (hL : IsPerfectArtinStack (localSystems X B))
  {t : ∀ n : ℕ, TStructure
    (StableHomotopy (isStableCategory_qcoh (spreadPrestack X B (Labels.{u} n))))}
  {T : TStructure (StableHomotopy (isStableCategory_qcoh (ranSpread X B)))}
  (ht : ∀ n Z, (t n).le 0 Z ↔ strataConnective (spreadProj X B (Labels.{u} n)) Z)
  (hT : ∀ d M, (T.le d M ↔ ∀ n, (t n).le d ((StableHomotopy.map (isStableCategory_qcoh _)
          (isStableCategory_qcoh _)
            (underlyingPullback (spreadRange X B (Labels.{u} n)))).obj M)) ∧
        (T.ge d M ↔ ∀ n, (t n).ge d ((StableHomotopy.map (isStableCategory_qcoh _)
          (isStableCategory_qcoh _)
            (underlyingPullback (spreadRange X B (Labels.{u} n)))).obj M)))
  {b : ℕ} {v : Labels.{u} b → SheafClasses B} (hv : ∀ i, v i ∈ codualClasses B)
  (hv' : ∀ i, v i ∈ connectiveClasses B)
  {F : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b))) ⥤
    StableHomotopy (isStableCategory_qcoh (spreadPrestack X B (Labels.{u} b)))}
  {R : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B (Labels.{u} b))) ⥤
    StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b)))} (adj : F ⊣ R)
  (hF : F = spreadFunctor X v) [R.CommShift ℤ] [R.IsTriangulated]
  {tc : TStructure (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b))))}
  (htc : ∀ N, tc.le 0 N ↔ connectiveHo _ N)
  {t' : ∀ r : Setoid (Labels.{u} b), TStructure (StableHomotopy
    (isStableCategory_qcoh (tuplesDeRham X (Quotient r))))}
  (ht' : ∀ r N, (t' r).le 0 N ↔ connectiveHo _ N)
  {M : StableHomotopy (isStableCategory_qcoh (ranSpread X B))}
  (hM : ∀ (m : ℤ) (r : Setoid (Labels.{u} b)), (t' r).IsGE ((hoPull (tuplesDiagonal X
    (Quotient.mk r))).obj ((tc.truncGELE m m).obj
      (R.obj ((hoPull (spreadRange X B (Labels.{u} b))).obj M)))) m)
  {z : point k ⟶ tuplesDeRham X (Labels.{u} b)}
  {y : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B (Labels.{u} b))) ⥤
    StableHomotopy (isStableCategory_qcoh (point k))}
  {ν : Type*} (c : ν → (hoPull z ⟶ F ⋙ y))
  {Q : StableHomotopy (isStableCategory_qcoh (point k))}
  (hQ : ∀ Z : StableHomotopy (isStableCategory_qcoh (point k)), connectiveHo (point k) Z →
    ∀ f : Z⟦(1 : ℤ)⟧ ⟶ Q, f = 0)

include hη hH hL ht hT hv hv' hF htc ht' hM hQ

/-- **Parts of a truncation over the Ran space**: an isomorphism from `A` to the truncation of the
crystal of maps from colours to `M` gives a couniversal map to the truncation of `M`. -/
theorem exists_couniversal_truncGELE
    {κ : y.obj ((hoPull (spreadRange X B (Labels.{u} b))).obj M) ⟶ Q}
    {κ₂ : y.obj ((hoPull (spreadRange X B (Labels.{u} b))).obj
      ((T.truncGELE 0 0).obj M)) ⟶ Q}
    (hκ : y.map ((hoPull (spreadRange X B (Labels.{u} b))).map
        ((T.truncGEπ 0).app _)) ≫ κ₂ =
      y.map ((hoPull (spreadRange X B (Labels.{u} b))).map
        ((T.truncLEι 0).app M)) ≫ κ)
    {A : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b)))}
    {ρ : y.obj (F.obj A) ⟶ Q}
    (hc : ∀ g g' : y.obj (F.obj A) ⟶ Q,
      (∀ v, (c v).app A ≫ g = (c v).app A ≫ g') → g = g')
    {q : ν → ((hoPull z).obj ((tc.truncGELE 0 0).obj
      (R.obj ((hoPull (spreadRange X B (Labels.{u} b))).obj M))) ⟶ Q)}
    (hq : ∀ v, (hoPull z).map ((tc.truncGEπ 0).app _) ≫ q v =
      (hoPull z).map ((tc.truncLEι 0).app _) ≫ (c v).app _ ≫
        y.map (adj.counit.app _) ≫ κ)
    (f : A ≅ (tc.truncGELE 0 0).obj
      (R.obj ((hoPull (spreadRange X B (Labels.{u} b))).obj M)))
    (hf : ∀ v, (hoPull z).map f.hom ≫ q v = (c v).app A ≫ ρ) :
    ∃ d : F.obj A ⟶ (hoPull (spreadRange X B (Labels.{u} b))).obj
        ((T.truncGELE 0 0).obj M),
      (∀ Z, Function.Bijective fun φ : Z ⟶ A => F.map φ ≫ d) ∧ y.map d ≫ κ₂ = ρ := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_qcoh (ranSpread X B))
    (hD := isStableCategory_qcoh (spreadPrestack X B (Labels.{u} b)))
    (preservesSmallColimits_underlyingPullback_field (spreadRange X B (Labels.{u} b)))
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b)))
    (hD := isStableCategory_qcoh (point k)) (preservesSmallColimits_underlyingPullback_field z)
  subst hF
  let G := hoPull (spreadRange X B (Labels.{u} b))
  have ha (M : StableHomotopy (isStableCategory_qcoh (ranSpread X B))) (N) :
      Function.Bijective fun φ : N ⟶ (G ⋙ R).obj M =>
        (spreadFunctor X v).map φ ≫ adj.counit.app (G.obj M) :=
    (adj.homEquiv N (G.obj M)).symm.bijective
  have hle (M : StableHomotopy (isStableCategory_qcoh (ranSpread X B))) (hM : T.le 0 M) :
      strataConnective (𝟙 (tuplesDeRham X (Labels.{u} b))) ((G ⋙ R).obj M) :=
    strataConnective_of_couniversal (ha M) hη hH hL hv ((ht b _).1 ((hT 0 M).1.1 hM b))
  have hge (M : StableHomotopy (isStableCategory_qcoh (ranSpread X B))) (hM : T.ge 1 M) (N)
      (hN : strataConnective (𝟙 (tuplesDeRham X (Labels.{u} b))) N) :
      Subsingleton (N ⟶ (G ⋙ R).obj M) :=
    subsingleton_of_couniversal (ha M) hv' (fun Z hZ =>
      (ge_one_iff_subsingleton (t b) _).1 ((hT 1 M).2.1 hM b) Z ((ht b _).2 hZ)) hN
  obtain ⟨e₁, e₂, h₁, h₂⟩ :=
    exists_iso_truncGELE_of_diagonals T (G ⋙ R) hle hge htc ht' (Y := M) hM 0
  refine exists_couniversal_of_zigzag adj c e₁ h₁ e₂ h₂ hκ hc hq (fun v g hg => ?_) f hf
  have h₀ := bijective_map_truncGEπ_comp (F := hoPull z) tc
    (p := fun Z => connectiveHo (point k) Z)
    (fun Z hZ => connectiveHo_pullback z ((htc _).1 hZ)) hQ
  exact (h₀ _).1 hg

end SatakeTheory.CoarseFunctor

end
