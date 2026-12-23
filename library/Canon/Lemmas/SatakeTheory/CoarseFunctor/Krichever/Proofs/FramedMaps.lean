import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.BundleVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.VectorMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.PointVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedEntries
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.TupleSections

/-!
# Maps to the sections of a framed sheaf

Let `x` be a point of a proper curve and `M` the sections over frames at `x` of a framed sheaf `N`.
On the prestack of tuples of points with bundles, `M` has maps from exterior products of a bundle
and a crystal of the curve.  They are the maps to `N` from a power of one framed sheaf.  This file
compares their values at products of vectors at `x`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_framedEquiv`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry LanglandsSpectral LanglandsStatement
  SatakeTheory.Tori Opposite MonoidalCategory BraidRep InfinityCat LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor.FramedFamily
open DerivedGeometry.Prestack (isStableCategory_qcoh pullbackColourMap algebraPoints sheafPullback)
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.CrystalPoint (schemePrestack)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] Hom.monoid Hom.commMonoid

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : (algebraPoints X).sections} {W E : Prestack k} {e : E ⟶ W}
  {he : SSet.leftFibrations (Prestack.Hom.points e)} {I : Type u} [Unique I]

variable [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} [IsProper X.hom]

/-- **Maps to the sections of a framed sheaf**, with their values at a framed bundle `u`. -/
theorem exists_framedEquiv {u : Prestack.point k ⟶ (framedSpreads x e he).obj (𝟙_ _)} {b : ℕ}
    {z : Prestack.point k ⟶ spreadPrestack X W (Labels.{u} b)}
    (hz : u ≫ constantSpread (Labels.{u} b) e he = z)
    {y : Prestack.point k ⟶ tuplesDeRham X (Labels.{u} b)} (hy : z ≫ spreadProj X W _ = y)
    {v₀ : Prestack.point k ⟶ E} (hv₀ : u ≫ framePoint e he = v₀)
    {g : Prestack.point k ⟶ W} (hg₀ : v₀ ≫ e = g) (hg : ∀ j, z ≫ entryValue X W j = g)
    {s : tuplesDeRham X I ⟶ (schemePrestack X).deRham}
    (hs : ∀ j : Labels.{u} b, (tuplesDiagonal X fun _ : I => j) ≫ s = tupleEntry j.down)
    {x₁ : Prestack.point k ⟶ (schemePrestack X).deRham} (hx₁ : constantPoint I x ≫ s = x₁)
    (hx : ∀ j : Labels.{u} b, y ≫ tupleEntry j.down = x₁)
    {u' : Prestack.point k ⟶ (framedSpreads x e he).obj (all x)}
    (hu' : u ≫ (framedSpreads x e he).map (toAll _) = u')
    {O : ColoursQCoh hm W} {C : ColoursQCoh hm (schemePrestack X).deRham}
    (h : HasPush (framedPullbacks hm e he) (toAll (withPoint x (.tuples X I)))
      ((pullbackColourMap hm (freeValue e he default)).obj O ⊗
        (pullbackColourMap hm (freePoint e he s)).obj C) (toColours hm _))
    {Φ : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b))) ⥤
      StableHomotopy (isStableCategory_qcoh (spreadPrestack X W (Labels.{u} b)))}
    {l : List (Labels.{u} b)} (hl : l.Nodup) (hl' : ∀ j, j ∈ l)
    (θ : Φ ⋙ toColours hm _ ≅ (hoPull (spreadProj X W _) ⋙ toColours hm _) ⋙
      tensorLeft (exteriorPower (colourPullbacks hm) (entryValue X W) O l))
    {K A : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b)))}
    (κ : (toColours hm _).obj K ≅ exteriorPower (colourPullbacks hm)
      (fun j : Labels.{u} b => tupleEntry (X := X) j.down) C l)
    {M : StableHomotopy (isStableCategory_qcoh (ranSpread X W))}
    {N : StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))}
    (a : Φ.obj A ⟶ (hoPull (spreadRange X W _)).obj M)
    (ha : ∀ B, Function.Bijective fun φ : B ⟶ A => Φ.map φ ≫ a)
    {ε : (sheafPullback (forgetPoint x e he (.ofKind ⊤) ≫ (allSpreadIso X W).hom)).obj M ⟶
      (sheafPullback ((framedSpreads x e he).map (toAll _))).obj N}
    (hε : ∀ Z, Function.Bijective fun φ : Z ⟶ M =>
      (sheafPullback (forgetPoint x e he (.ofKind ⊤) ≫ (allSpreadIso X W).hom)).map φ ≫ ε)
    {r : (hoPull z).obj ((hoPull (spreadRange X W _)).obj M) ⟶ (hoPull u').obj N}
    (hr : Arrow.mk r = Arrow.mk ((hoPull (u ≫ (framedSpreads x e he).map (pointSubset x))).map ε)) :
    letI := convolution (framedPullbacks hm e he)
      (toColours hm ((framedSpreads x e he).obj (all x)))
    ∃ β : (K ⟶ A) ≃ (tensorPow h.push l.length ⟶ N),
      ∀ φ (v : Labels.{u} b → (𝟙_ _ ⟶ (pullbackColourMap hm e).obj O))
        (c : Labels.{u} b → (𝟙_ _ ⟶ (pullbackColourMap hm x₁).obj C)),
        pointVector hm κ (exteriorPowerVector (colourPullbacks hm) hx c) ≫ (hoPull y).map φ ≫
          (tensorVector (hoPullComp hy) (toColoursPull hm z) θ
            (exteriorPowerVector (colourPullbacks hm) hg fun j =>
              mapVector (pullbackColourMap hm v₀) (v j) ≫
                ((colourPullbacks hm).comp hg₀).hom.app O)).app A ≫ (hoPull z).map a ≫ r =
          unitMapValue hu' (nonempty_toColours_unitObject_iso hm (Prestack.point k)).some
            ((toColoursPull hm u').inv.app N) ((unitPow l.length fun j =>
              h.coeff (constantTuple_comp_toAll x I)
                (vectorMul ((framedPullbacks hm e he).map (constantTuple x I))
                  (pullVector (framePoint_comp_eq e he default) (v (l.get j)))
                  (pullVector (toPoint_comp_eq e he hx₁) (c (l.get j))))) ≫ β φ) := by
  let G := framedSpreads x e he
  obtain ⟨ε', hε', hε''⟩ := exists_tupleSections x e he (Labels.{u} b) hε
  have hq (T) : Function.Bijective fun (f : T ⟶ withPoint x (.tuples X (Labels.{u} b)))
      (j : {j // j ∈ l}) => f ≫ relabel x fun _ : I => j.1 :=
    ((Equiv.subtypeUnivEquiv hl').symm.arrowCongr (Equiv.refl _)).bijective.comp
      (bijective_comp_relabel_const x _ I T)
  have hc₀ (j : Labels.{u} b) : G.map (relabel x fun _ : I => j) ≫ forgetTuples I e he ≫
      spreadProj X W I ≫ s = forgetTuples _ e he ≫ spreadProj X W _ ≫ tupleEntry j.down := by
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (map_relabel_spreadProj x e he fun _ : I => j)).trans ?_))
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (hs j))))
  have h₁ := congrArg (hoPull (u ≫ G.map (constantTuple x _))).mapArrow.obj hε''
  have h₂ : (u ≫ G.map (constantTuple x _)) ≫ G.map (withPointMap x (toSubsets _)) =
      u ≫ G.map (pointSubset x) :=
    (Category.assoc _ _ _).trans (congrArg (u ≫ ·) ((G.map_comp _ _).symm.trans
      (congrArg G.map (constantTuple_comp_toSubsets x (Labels.{u} b)))))
  have h₃ : Arrow.mk ((hoPull (u ≫ G.map (pointSubset x))).map ε) =
      Arrow.mk ((hoPull (u ≫ G.map (constantTuple x _))).map ε') :=
    (congrArg (fun F : _ ⥤ _ => Arrow.mk (F.map ε)) (hoPull_comp h₂).symm).trans h₁.symm
  exact exists_vectorEquiv (hm := hm) (G := G) (U := all x) (constantTuple_comp_toAll x I) hl hq
    (prod_map_relabel_const x I hl') (fun _ => rfl) (constantTuple_comp_toAll x (Labels.{u} b))
    (t := forgetTuples _ e he) ((Category.assoc _ _ _).trans hz) hy
    (fun j => map_relabel_entryValue x e he (fun _ : I => j) default)
    (c := fun j : Labels.{u} b => tupleEntry (X := X) j.down) hc₀ h
    (framePoint_comp_eq e he default) hv₀ hg₀ hg (toPoint_comp_eq e he hx₁)
    (Prestack.toPoint_ext _ _) hx (n := u') hu'
    ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) ((G.map_comp _ _).symm.trans
      (congrArg G.map (constantTuple_comp_toAll x _)))).trans hu')) θ κ a ha ε' hε' (r := r)
    (hr.trans h₃)

end SatakeTheory.CoarseFunctor

end
