import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.FaithfulCovers
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.GluedCovers
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.JointSupport

/-!
# Crystals seen through windows at all images of a point

Let morphisms of points of a prestack in groupoids be families of morphisms of their images in
finitely many others, which have windows in smooth schemes with a window for families, and let the
prestack map to another one.  Let a crystal on the latter whose maps are seen on the former be
supported in the levels of the windows, and be a complex of D-modules on the points with a root at
each image.  Its bounds at smooth charts are seen there, and it has no maps to crystals with bounds
beyond the cohomology of the complex.

## Main results

* `SatakeTheory.injective_hoPullback_fromSource`: maps out of supported crystals.
* `SatakeTheory.IsGluedWindow.subsingleton_hom`: crystals without maps.
* `SatakeTheory.IsGluedWindow.hasChartBound`: bounds at smooth charts.
-/

universe u w

open CategoryTheory Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint
open DerivedGeometry.ClassicalPrestack
open LanglandsTheory.Kashiwara (CutOut zeroCrystals avoiding)

noncomputable section

namespace SatakeTheory

/-- A functor that is injective on some maps, followed by one that is so on their images, is so. -/
theorem injective_map_of_comp_eq {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {F : A ⥤ B} {G : B ⥤ C} {K : A ⥤ C} (e : F ⋙ G = K) {M N : A}
    (h : Function.Injective (F.map : (M ⟶ N) → _))
    (h' : Function.Injective (G.map : (F.obj M ⟶ F.obj N) → _)) :
    Function.Injective (K.map : (M ⟶ N) → _) := by
  subst e
  exact h'.comp h

variable {k : Type u} [Field k] {ι : Type} [Finite ι] {Q : ClassicalPrestack k}
  {P : ι → ClassicalPrestack k} {β : ∀ i, (P i).baseCenter} (V : ∀ i, SchemeWindow (P i) (β i))
  {T : ∀ i, Q.toBasedCategory ⥤ᵇ (P i).toBasedCategory} (hT : IsJoint T)
  (hβ : ∀ i, β i * β i = 1)

/-- The points whose images lie in the levels are cut out. -/
theorem cutOut_level : CutOut Q {a | ∀ i, (V i).level ((T i).obj a)}
    (avoiding Q {a | ∀ i, (V i).level ((T i).obj a)}) :=
  cutOut_forall (S := fun i => (T i).obj ⁻¹' {a | (V i).level a})
    (fun i _ _ f => (V i).level_of_hom ((T i).map f)) fun i => (V i).cutOut.preimage (T i)

include hT hβ

/-- **Maps out of supported crystals are seen at points with a root at each image.** -/
theorem injective_hoPullback_fromSource [CharZero k] {M N : HoCrystals Q}
    (hM : M.as.as ∈ zeroCrystals Q (avoiding Q {a | ∀ i, (V i).level ((T i).obj a)})) :
    Function.Injective ((hoPullback (fromSource T fun i => (V i).roots)).map : (M ⟶ N) → _) := by
  classical
  let ι₀ := restrictPointsι Q (jointProperty T fun i => (V i).level)
    (jointProperty_of_hom T fun i => (V i).level_of_hom)
  let π := elementsProj _ (jointRoots T fun i => (V i).roots)
  have hι : ∀ a b, IsReduced ((jointPart T fun i => (V i).level_of_hom).p.obj b) →
      Function.Bijective (ι₀.map : (a ⟶ b) → _) := fun _ _ _ =>
    ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩
  have hπ : (hoPullback π).Faithful := (isSignCover_jointSource hT
    (β := fun i => restrictCentre (V i).level_of_hom (β i))
    (fun i => by rw [← map_mul, hβ, map_one]) fun i => (V i).isDoubleCover).faithful_hoPullback
  exact injective_map_of_comp_eq (hoPullback_comp π ι₀)
    ((coversLocus_restrictPointsι _).bijective_hoPullback_map hι (cutOut_level V) hM).1
    (hoPullback π).map_injective

namespace IsGluedWindow

variable [CharZero k] [IsAlgClosed k] {V} {W : (smoothSeparatedFiniteType k).FullSubcategory}
  {pr : ∀ i, W.obj ⟶ (V i).scheme.obj} (h : IsGluedWindow V T pr) {d : ℕ}
  (hd : (compl pr : Set W.obj.left)ᶜ ⊆ ClassicalLanglands.dimensionLocus W.obj d)
  [HasDerivedCategory.{w} (DModule W.obj)]
  {E : DerivedCategory (DModule W.obj) ⥤ HoCrystals (schemePrestack W.obj)}
  (hE : IsCrystalComparison W E) {K : DerivedCategory (DModule W.obj)}
  (hK : withCohomology (dModulesOff W (compl pr)) K)
  {D : ClassicalPrestack k} {q : Q.toBasedCategory ⥤ᵇ D.toBasedCategory}
  {J : (QCoh D.deRham : SSet.{u + 1}) _⦋0⦌}
  (hJ : (dmodPullback q).app _ J ∈
    zeroCrystals Q (avoiding Q {a | ∀ i, (V i).level ((T i).obj a)}))
  (e : (hoPullback ((fromSource T fun i => (V i).roots).comp q)).obj (hoObj J) ≅
    (hoPullback h.toScheme).obj (E.obj K))

include hT hβ hd hE hK hJ e

/-- **Crystals that are complexes without cohomology above a degree on the points with roots** have
no maps to crystals with bounds at charts beyond it, if their maps are seen there. -/
theorem subsingleton_hom {s : ℤ} [K.IsLE (d - s - 1)]
    (hq : ∀ G, Function.Injective ((hoPullback q).map : (hoObj J ⟶ G) → _))
    (hrat : ∀ a b : Q.obj, Nonempty (Q.p.obj a ≅ CommAlgCat.of k k) →
      Nonempty (q.obj a ≅ q.obj b) → Nonempty (a ≅ b))
    {N : (QCoh D.deRham : SSet.{u + 1}) _⦋0⦌} (hN : HasChartBound D s N) :
    Subsingleton (hoObj J ⟶ hoObj N) :=
  (h.coversClosed hT hd).subsingleton_hom hE hK (κ := (fromSource T fun i => (V i).roots).comp q)
    (fun _ _ hb hbb => nonempty_iso_of_fromSource hT (fun i => (V i).isDoubleCover) hb
      (hrat _ _ hb hbb))
    (fun G => injective_map_of_comp_eq (hoPullback_comp _ q) (hq G)
      (injective_hoPullback_fromSource V hT hβ hJ)) e hN

/-- **Bounds at smooth charts** are those of the complex on the points with roots, if these cover
the points over reduced algebras. -/
theorem hasChartBound (hq : CoversLocus q Set.univ) {s : ℤ} (hs : K.IsGE (d - s)) :
    HasChartBound D s J := by
  let κ := fromSource T fun i => (V i).roots
  have h₁ : HasChartBound _ s ((dmodPullback (κ.comp q)).app _ J) :=
    ((h.coversClosed hT hd).hasChartBound_iff hE hK e s).2 hs
  rw [dmodPullback_comp_eq] at h₁
  exact hasChartBound_of_coversLocus_univ J hq (hasChartBound_of_pullback κ (cutOut_level V)
    (coversLocus_fromSource hT (fun i => by rw [← map_mul, hβ, map_one]) fun i =>
      (V i).isDoubleCover) hJ h₁)

end IsGluedWindow

end SatakeTheory

end
