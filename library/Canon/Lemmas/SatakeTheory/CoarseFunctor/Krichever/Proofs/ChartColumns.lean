import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.LocalSystemAt
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SectionColumns

/-!
# Sections over charts of the local system of a connection torsor

Let `f` be the family of local systems of a connection torsor on a curve, over an affine prestack
`S`, and `K` a sheaf on the classifying stack whose values at torsors are their columns.  Over the
charts of the de Rham prestack of the curve the sections of the sheaf that `f` pulls back from `K`
are the columns of the torsor.  At a point where the family is constant they are the images of the
columns of a given torsor.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.ChartColumns`: the sections over charts as columns.
* `SatakeTheory.CoarseFunctor.exists_chartColumns`: for the local system of a connection torsor.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack
open LanglandsStatement LanglandsSpectral SatakeTheory.Tori
open ClassicalLanglands (LocalSystemPoint)
open LanglandsTheory.CrystalPoint (finiteTypePoints)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Maps

variable {k : Type u} [Field k]

/-- The image of an edge of points along a composite. -/
theorem edge_map_ofEq {Z W B : Prestack k} {g₁ : Z ⟶ W} {g₂ : W ⟶ B} {g : Z ⟶ B} (w : g₁ ≫ g₂ = g)
    {v v' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (E : Edge v v') {L : SSet.{u + 1}}
    {p : L ⟶ (dgPoints W : SSet.{u + 1})} {l l' : L _⦋0⦌} (m : Edge l l')
    (hE : (dgPointsMap g₁).app (op ⦋1⦌) E.edge = p.app (op ⦋1⦌) m.edge)
    (e : (dgPointsMap g).app (op ⦋0⦌) v = (p ≫ dgPointsMap g₂).app (op ⦋0⦌) l)
    (e' : (dgPointsMap g).app (op ⦋0⦌) v' = (p ≫ dgPointsMap g₂).app (op ⦋0⦌) l') :
    (E.map (dgPointsMap g)).ofEq e e' = m.map (p ≫ dgPointsMap g₂) := by
  subst w
  refine Edge.ext (Eq.trans ?_ (congrArg ((dgPointsMap g₂).app (op ⦋1⦌)) hE))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_comp g₁ g₂) (op ⦋1⦌)) E.edge

variable {X : Over (Spec (CommRingCat.of k))} {S BG Y Y' : Prestack k}

/-- The values of a family of local systems over a chart, after a map of charts. -/
theorem prodMap_onChart (f : S ⟶ localSystems X BG) {g : Y' ⟶ Y} {d : Y ⟶ schemeDeRham X}
    {d' : Y' ⟶ schemeDeRham X} (h : g ≫ d = d') :
    prod.map (𝟙 S) g ≫ prod.map f d ≫ universalMap X BG = prod.map f d' ≫ universalMap X BG := by
  subst h
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ universalMap X BG) (prod.hom_ext ?_ ?_))
  · rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.map_fst, Category.comp_id,
      prod.map_fst]
  · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.map_snd, Category.assoc, prod.map_snd]

/-- A map over a chart that is a point. -/
theorem prodMap_toPoint {L C : Prestack k} (f : S ⟶ L) (d : point k ⟶ C) :
    prod.map f d = prod.fst S (point k) ≫ f ≫ atPoint L d := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, atPoint, prod.lift_fst, prod.map_fst, Category.comp_id]
  · rw [Category.assoc, Category.assoc, atPoint, prod.lift_snd, prod.map_snd,
      ← Category.assoc f, ← Category.assoc (prod.fst S (point k))]
    exact congrArg (· ≫ d) (toPoint_ext _ _)

/-- The value at the point of a family that is constant there. -/
theorem prodSnd_entryValue {f : S ⟶ localSystems X BG} {κ : Type u} [Unique κ]
    {x : point k ⟶ tuplesDeRham X κ} {o : point k ⟶ spreadPrestack X BG κ}
    (hf : f ≫ atPoint _ x ≫ restrictToTuple X BG κ = toPoint S ≫ o) :
    prod.snd S (point k) ≫ o ≫ entryValue X BG default =
      prod.map f (x ≫ entryPoint X default) ≫ universalMap X BG := by
  have h : f ≫ atPoint _ x ≫ restrictToTuple X BG κ ≫ entryValue X BG default =
      toPoint S ≫ o ≫ entryValue X BG default :=
    (congrArg (f ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ entryValue X BG default) hf).trans (Category.assoc _ _ _)))
  rw [prodMap_toPoint, Category.assoc, Category.assoc, atPoint_universalMap, h, ← Category.assoc
    (prod.fst S (point k)), toPoint_ext (prod.fst S (point k) ≫ toPoint S) (prod.snd S (point k))]

end Maps

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {S BG : Prestack k}

section Points

variable {R : CommAlgCat.{u} k}
  {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}

/-- A chart that is a point has one initial point. -/
theorem IsChartPoint.eq_of_point {q : ReductionPoint X} {d : point k ⟶ schemeDeRham X}
    {z z' : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}
    {v v' : (dgPoints (prod S (point k)) : SSet.{u + 1}) _⦋0⦌} (hv : IsChartPoint R P q d z v)
    (hv' : IsChartPoint R P q d z' v') : v = v' := by
  have h : prod.map (𝟙 S) d ≫ prod.map (𝟙 S) (toPoint (schemeDeRham X)) = 𝟙 _ := by
    refine prod.hom_ext ?_ (toPoint_ext _ _)
    rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.map_fst, Category.id_comp,
      Category.comp_id, Category.comp_id]
  have h' : ∀ v : (dgPoints (prod S (point k)) : SSet.{u + 1}) _⦋0⦌,
      (dgPointsMap (prod.map (𝟙 S) (toPoint (schemeDeRham X)))).app (op ⦋0⦌)
        ((dgPointsMap (prod.map (𝟙 S) d)).app (op ⦋0⦌) v) = v := by
    intro v
    have e := dgPointsMap_comp (prod.map (𝟙 S) d) (prod.map (𝟙 S) (toPoint (schemeDeRham X)))
    rw [h, dgPointsMap_id] at e
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) v).symm
  rw [← h' v, ← h' v', hv.map_eq, hv'.map_eq]

variable (P) in
/-- The values of a family of local systems at the tensor products. -/
abbrev systemPoints (f : S ⟶ localSystems X BG) :
    nerve (ReductionPoint X) ⟶ (dgPoints BG : SSet.{u + 1}) :=
  P ≫ dgPointsMap (prod.map f (𝟙 _) ≫ universalMap X BG)

/-- The value of a family of local systems at the point of a chart. -/
theorem IsChartPoint.universalMap_app (f : S ⟶ localSystems X BG) {Y : Prestack k}
    {q : ReductionPoint X} {d : Y ⟶ schemeDeRham X} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
    (hv : IsChartPoint R P q d y v) :
    (dgPointsMap (prod.map f d ≫ universalMap X BG)).app (op ⦋0⦌) v =
      (systemPoints P f).app (op ⦋0⦌) (nerveEquiv.symm q) := by
  rw [← prodMap_onChart f (Category.comp_id d), dgPointsMap_comp]
  exact congrArg ((dgPointsMap (prod.map f (𝟙 _) ≫ universalMap X BG)).app (op ⦋0⦌)) hv.map_eq

end Points

variable [IsAlgClosed k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **Sections over charts as columns**: over every chart `Y` of `X_dR` the sections of the pullback
of a sheaf `K` on `BG` along a family `f` of local systems are the columns of the torsor of `A` at
the classical point of `Y`, naturally. -/
structure ChartColumns (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {n : ℕ}
    (c : Fin n → Fin n → H)
    (P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1}))
    (f : S ⟶ localSystems X BG) (K : StableHomotopy (isStableCategory_qcoh BG)) where
  /-- The column of a section. -/
  column {q : ReductionPoint X} {Y : Prestack k} {d : Y ⟶ schemeDeRham X}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
    (hv : IsChartPoint A.toBunPoint.algebra P q d y v) :
    (unitObject (prod S Y) ⟶ (hoPull (prod.map f d ≫ universalMap X BG)).obj K) →+
      columnSections c ((connectionTorsors k H X).obj (A, q)).torsor
  bijective_column {q : ReductionPoint X} {Y : Prestack k} {d : Y ⟶ schemeDeRham X}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
    (hv : IsChartPoint A.toBunPoint.algebra P q d y v) : Function.Bijective (column hv)
  column_comp {q : ReductionPoint X} {Y : Prestack k} {d : Y ⟶ schemeDeRham X}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
    (hv : IsChartPoint A.toBunPoint.algebra P q d y v)
    (h : IsOverResolution v ((connectionTorsors k H X).obj (A, q)).base)
    (a : End (unitObject (prod S Y)))
    (u : unitObject (prod S Y) ⟶ (hoPull (prod.map f d ≫ universalMap X BG)).obj K) :
    column hv (a ≫ u) = functionAt h a • column hv u
  column_pull {q q' : ReductionPoint X} {Y Y' : Prestack k} {d : Y ⟶ schemeDeRham X}
    {d' : Y' ⟶ schemeDeRham X} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {y' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
    {v' : (dgPoints (prod S Y') : SSet.{u + 1}) _⦋0⦌}
    (hv : IsChartPoint A.toBunPoint.algebra P q d y v)
    (hv' : IsChartPoint A.toBunPoint.algebra P q' d' y' v') {g : Y' ⟶ Y} (hg : g ≫ d = d')
    {m : q ⟶ q'} (E : Edge y ((dgPointsMap g).app (op ⦋0⦌) y'))
    (hE : (dgPoints.algebra Y).app (op ⦋1⦌) E.edge = (resolvedPoints k).app (op ⦋1⦌)
      (nerve.edgeMk ((ReductionPoint.forget X).map m)).edge)
    (u : unitObject (prod S Y) ⟶ (hoPull (prod.map f d ≫ universalMap X BG)).obj K) :
    column hv' (pullSection (prod.map (𝟙 S) g) u ≫
        (hoPullComp (prodMap_onChart f hg)).hom.app K) =
      ((torsorColumns c).map ((connectionTorsors k H X).map (𝟙 A, m))).map (column hv u)

section Values

variable {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {n : ℕ}
  {c : Fin n → Fin n → H}
  {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
  {f : S ⟶ localSystems X BG} {K : StableHomotopy (isStableCategory_qcoh BG)}
  (ψ : ∀ q, sheafValue K ((systemPoints P f).app (op ⦋0⦌) (nerveEquiv.symm q)) ⟶
    (torsorColumns c).obj ((connectionTorsors k H X).obj (A, q)))
  (column : ∀ {q : ReductionPoint X} {Y : Prestack k} {d : Y ⟶ schemeDeRham X}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌},
    IsChartPoint A.toBunPoint.algebra P q d y v →
      ((unitObject (prod S Y) ⟶ (hoPull (prod.map f d ≫ universalMap X BG)).obj K) →+
        columnSections c ((connectionTorsors k H X).obj (A, q)).torsor))
  (hc : ∀ {q : ReductionPoint X} {Y : Prestack k} {d : Y ⟶ schemeDeRham X}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
    (hv : IsChartPoint A.toBunPoint.algebra P q d y v), column hv =
      sectionColumn (prod.map f d ≫ universalMap X BG) K (hv.universalMap_app f) (ψ q))

include hc

/-- The columns of the values are linear over the functions. -/
theorem column_comp_of_eq
    (hψ' : ∀ (q : ReductionPoint X) (h : IsOverResolution ((systemPoints P f).app (op ⦋0⦌)
        (nerveEquiv.symm q)) ((connectionTorsors k H X).obj (A, q)).base)
      (r : (sheafValue K ((systemPoints P f).app (op ⦋0⦌) (nerveEquiv.symm q))).ring),
      (ψ q).ring.hom r = resolvedRing K h r)
    {q : ReductionPoint X} {Y : Prestack k} {d : Y ⟶ schemeDeRham X}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
    (hv : IsChartPoint A.toBunPoint.algebra P q d y v)
    (h : IsOverResolution v ((connectionTorsors k H X).obj (A, q)).base)
    (a : End (unitObject (prod S Y)))
    (u : unitObject (prod S Y) ⟶ (hoPull (prod.map f d ≫ universalMap X BG)).obj K) :
    column hv (a ≫ u) = functionAt h a • column hv u := by
  rw [hc]
  exact sectionColumn_comp _ K (hv.universalMap_app f) (ψ q) (hψ' q) h a u

/-- The columns of the values are natural in the chart. -/
theorem column_pull_of_eq (hP : IsTensorPoints A.toBunPoint.algebra P)
    (hψ : ∀ {q q' : ReductionPoint X} (m : q ⟶ q'),
      sheafValueMap K ((nerve.edgeMk m).map (systemPoints P f)) ≫ ψ q' =
        ψ q ≫ (torsorColumns c).map ((connectionTorsors k H X).map (𝟙 A, m)))
    {q q' : ReductionPoint X} {Y Y' : Prestack k} {d : Y ⟶ schemeDeRham X}
    {d' : Y' ⟶ schemeDeRham X} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {y' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
    {v' : (dgPoints (prod S Y') : SSet.{u + 1}) _⦋0⦌}
    (hv : IsChartPoint A.toBunPoint.algebra P q d y v)
    (hv' : IsChartPoint A.toBunPoint.algebra P q' d' y' v') {g : Y' ⟶ Y} (hg : g ≫ d = d')
    {m : q ⟶ q'} (E : Edge y ((dgPointsMap g).app (op ⦋0⦌) y'))
    (hE : (dgPoints.algebra Y).app (op ⦋1⦌) E.edge = (resolvedPoints k).app (op ⦋1⦌)
      (nerve.edgeMk ((ReductionPoint.forget X).map m)).edge)
    (u : unitObject (prod S Y) ⟶ (hoPull (prod.map f d ≫ universalMap X BG)).obj K) :
    column hv' (pullSection (prod.map (𝟙 S) g) u ≫
        (hoPullComp (prodMap_onChart f hg)).hom.app K) =
      ((torsorColumns c).map ((connectionTorsors k H X).map (𝟙 A, m))).map (column hv u) := by
  obtain ⟨E', hE'⟩ := hP.exists_edge_map hv hv' hg E hE
  have e₁ : (dgPointsMap (prod.map f d ≫ universalMap X BG)).app (op ⦋0⦌)
      ((dgPointsMap (prod.map (𝟙 S) g)).app _ v') =
        (systemPoints P f).app (op ⦋0⦌) (nerveEquiv.symm q') := by
    refine Eq.trans ?_ (hv'.universalMap_app f)
    rw [← prodMap_onChart f hg, dgPointsMap_comp]
    rfl
  rw [hc, hc]
  refine sectionColumn_pullSection _ (hv.universalMap_app f) (ψ q) (prodMap_onChart f hg)
    (hv'.universalMap_app f) E' e₁ ?_ u
  exact (congrArg (fun ε => sheafValueMap K ε ≫ ψ q') (edge_map_ofEq
    (prodMap_onChart f (Category.comp_id d)) E' (nerve.edgeMk m) hE' _ e₁)).trans (hψ m)

omit hc in
/-- **The columns of sections over charts**, from isomorphisms of the values of the family with the
columns of the torsors. -/
theorem exists_chartColumns_of_values (hP : IsTensorPoints A.toBunPoint.algebra P)
    (hi : ∀ q, IsIso (ψ q))
    (hψ : ∀ {q q' : ReductionPoint X} (m : q ⟶ q'),
      sheafValueMap K ((nerve.edgeMk m).map (systemPoints P f)) ≫ ψ q' =
        ψ q ≫ (torsorColumns c).map ((connectionTorsors k H X).map (𝟙 A, m)))
    (hψ' : ∀ (q : ReductionPoint X) (h : IsOverResolution ((systemPoints P f).app (op ⦋0⦌)
        (nerveEquiv.symm q)) ((connectionTorsors k H X).obj (A, q)).base)
      (r : (sheafValue K ((systemPoints P f).app (op ⦋0⦌) (nerveEquiv.symm q))).ring),
      (ψ q).ring.hom r = resolvedRing K h r) :
    ∃ β : ChartColumns A c P f K, ∀ {q : ReductionPoint X} {Y : Prestack k}
      {d : Y ⟶ schemeDeRham X} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
      (hv : IsChartPoint A.toBunPoint.algebra P q d y v), β.column hv =
        sectionColumn (prod.map f d ≫ universalMap X BG) K (hv.universalMap_app f) (ψ q) := by
  obtain ⟨column, hc⟩ : ∃ column : ∀ {q : ReductionPoint X} {Y : Prestack k}
      {d : Y ⟶ schemeDeRham X} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌},
      IsChartPoint A.toBunPoint.algebra P q d y v →
        ((unitObject (prod S Y) ⟶ (hoPull (prod.map f d ≫ universalMap X BG)).obj K) →+
          columnSections c ((connectionTorsors k H X).obj (A, q)).torsor),
      ∀ {q : ReductionPoint X} {Y : Prestack k} {d : Y ⟶ schemeDeRham X}
        {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}
        (hv : IsChartPoint A.toBunPoint.algebra P q d y v), column hv =
          sectionColumn (prod.map f d ≫ universalMap X BG) K (hv.universalMap_app f) (ψ q) :=
    ⟨fun hv => sectionColumn _ K (hv.universalMap_app f) (ψ _), fun _ => rfl⟩
  refine ⟨⟨column, fun {q Y d y v} hv => ?_, column_comp_of_eq ψ column hc hψ',
    column_pull_of_eq ψ column hc hP hψ⟩, hc⟩
  rw [hc]
  exact bijective_sectionColumn _ K _ (ψ q) (hi q) hv.isStronglyInitial

end Values

/-- **The columns of sections over charts**, from an isomorphism of the values of the family with
those at the torsors. -/
theorem exists_chartColumns_of_iso
    {s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints BG : SSet.{u + 1})}
    (hs : s ≫ dgPoints.algebra BG = nerveMap (LocallyTrivialTorsor.forget k H) ≫ resolvedPoints k)
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {f : S ⟶ localSystems X BG}
    {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
    (hP : IsTensorPoints A.toBunPoint.algebra P)
    {θ : nerveToHo ⋙ mapHo (systemPoints P f) ≅
      (Prod.sectR A _ ⋙ connectionTorsors k H X) ⋙ nerveToHo ⋙ mapHo s}
    (hθ : ∀ j, ∃ h, (mapHo (dgPoints.algebra BG)).map (θ.hom.app j) = eqToHom h)
    {d : point k ⟶ schemeDeRham X} {g : point k ⟶ BG}
    (w : prod.snd S (point k) ≫ g = prod.map f d ≫ universalMap X BG)
    {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌} {q₀ : ReductionPoint X}
    {v₀ : (dgPoints (prod S (point k)) : SSet.{u + 1}) _⦋0⦌}
    (hv₀ : IsChartPoint (k := k) A.toBunPoint.algebra P q₀ d z v₀)
    (E : Edge z ((dgPointsMap (prod.snd S (point k))).app (op ⦋0⦌) v₀))
    (e : (dgPointsMap g).app (op ⦋0⦌) ((dgPointsMap (prod.snd S (point k))).app (op ⦋0⦌) v₀) =
      (systemPoints P f).app (op ⦋0⦌) (nerveEquiv.symm q₀)) {T₀ : LocallyTrivialTorsor k H}
    (c₀ : Edge ((dgPointsMap g).app (op ⦋0⦌) z) (s.app (op ⦋0⦌) (nerveEquiv.symm T₀)))
    (t : T₀ ⟶ (connectionTorsors k H X).obj (A, q₀))
    (h : HomotopyCategory.homMk ((E.map (dgPointsMap g)).ofEq rfl e).toTruncated ≫ θ.hom.app q₀ =
      HomotopyCategory.homMk c₀.toTruncated ≫ (mapHo s).map (nerveToHo.map t)) {n : ℕ}
    {c : Fin n → Fin n → H} {K : StableHomotopy (isStableCategory_qcoh BG)}
    (τ : nerveToHo ⋙ mapHo s ⋙ sheafPointHomology K.as.as ≅ torsorColumns c) :
    ∃ β : ChartColumns A c P f K, ∀ {v : (dgPoints (prod S (point k)) : SSet.{u + 1}) _⦋0⦌}
      (hv : IsChartPoint (k := k) A.toBunPoint.algebra P q₀ d z v)
      (r : unitObject (point k) ⟶ (hoPull g).obj K),
      β.column hv (pullSection (prod.snd S (point k)) r ≫ (hoPullComp w).hom.app K) =
        ((torsorColumns c).map t).map ((τ.hom.app T₀).map ((sheafValueMap K c₀).map
          ((eqToHom (sheafValue_pullback g K z)).map (sectionValue _ z r)))) := by
  obtain ⟨ψ, hi, h₁, h₂, h₃⟩ : ∃ ψ : ∀ q : ReductionPoint X,
      sheafValue K ((systemPoints P f).app (op ⦋0⦌) (nerveEquiv.symm q)) ⟶
        (torsorColumns c).obj ((connectionTorsors k H X).obj (A, q)),
      (∀ q, IsIso (ψ q)) ∧ (∀ {q q' : ReductionPoint X} (m : q ⟶ q'),
        sheafValueMap K ((nerve.edgeMk m).map (systemPoints P f)) ≫ ψ q' =
          ψ q ≫ (torsorColumns c).map ((connectionTorsors k H X).map (𝟙 A, m))) ∧
      (∀ (q : ReductionPoint X) (h : IsOverResolution ((systemPoints P f).app (op ⦋0⦌)
          (nerveEquiv.symm q)) ((connectionTorsors k H X).obj (A, q)).base)
        (r : (sheafValue K ((systemPoints P f).app (op ⦋0⦌) (nerveEquiv.symm q))).ring),
        (ψ q).ring.hom r = resolvedRing K h r) ∧
      sheafValueMap K ((E.map (dgPointsMap g)).ofEq rfl e) ≫ ψ q₀ =
        sheafValueMap K c₀ ≫ τ.hom.app T₀ ≫ (torsorColumns c).map t :=
    ⟨valueColumns θ τ, isIso_valueColumns θ τ, valueColumns_naturality θ τ,
      ring_valueColumns θ τ hs hθ, sheafValueMap_valueColumns θ τ _ c₀ t h⟩
  obtain ⟨β, hβ⟩ := exists_chartColumns_of_values ψ hP hi h₁ h₂
  refine ⟨β, fun {v} hv r => ?_⟩
  obtain rfl := hv.eq_of_point hv₀
  rw [hβ]
  exact sectionColumn_pullSection_eq τ w (hv.universalMap_app f) E e h₃ r

/-- **The local system of a connection torsor, and its sections over charts.**  Over the affine
prestack `S` there is a family `f` of local systems with restriction to `x` the constant family `o`,
whose sheaves have over charts the columns of the torsor `A` as sections.  At the point `x` the
pullbacks of the sections of `o` are the images of the columns of the trivial torsor under a given
map `t`. -/
theorem exists_chartColumns (hB : IsDerivedStack BG.obj)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (Limits.pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints BG : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left s)
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {w : S.points _⦋0⦌}
    (hw : IsStronglyInitial w) (hw' : S.proj.app _ w =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A.toBunPoint.algebra))
    {κ : Type u} [Unique κ] {x : point k ⟶ tuplesDeRham X κ} {o : point k ⟶ spreadPrestack X BG κ}
    (ho : o ≫ spreadProj X BG κ = x) {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}
    (hz : IsStronglyInitial z) {q₀ : ReductionPoint X}
    (hq : (dgPointsMap (x ≫ entryPoint X default)).app (op ⦋0⦌) z =
      (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm q₀))
    {T₀ : LocallyTrivialTorsor k H}
    (c₀ : Edge ((dgPointsMap (o ≫ entryValue X BG default)).app (op ⦋0⦌) z)
      (s.app (op ⦋0⦌) (nerveEquiv.symm T₀)))
    (t : T₀ ⟶ (connectionTorsors k H X).obj (A, q₀)) :
    ∃ (f : S ⟶ localSystems X BG)
      (P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1}))
      (hf : f ≫ atPoint _ x ≫ restrictToTuple X BG κ = toPoint S ≫ o),
      IsTensorPoints A.toBunPoint.algebra P ∧
      ∀ {n : ℕ} {c : Fin n → Fin n → H} {K : StableHomotopy (isStableCategory_qcoh BG)}
        (τ : nerveToHo ⋙ mapHo s ⋙ sheafPointHomology K.as.as ≅ torsorColumns c),
        ∃ β : ChartColumns A c P f K, ∀ {v : (dgPoints (prod S (point k)) : SSet.{u + 1}) _⦋0⦌}
            (hv : IsChartPoint A.toBunPoint.algebra P q₀ (x ≫ entryPoint X default) z v)
            (r : unitObject (point k) ⟶ (hoPull (o ≫ entryValue X BG default)).obj K),
            β.column hv (pullSection (prod.snd S (point k)) r ≫
                (hoPullComp (prodSnd_entryValue hf)).hom.app K) =
              ((torsorColumns c).map t).map ((τ.hom.app T₀).map ((sheafValueMap K c₀).map
                ((eqToHom (sheafValue_pullback (o ≫ entryValue X BG default) K z)).map
                  (sectionValue _ z r)))) := by
  have := quasicategory_dgAlgebra k
  have := (leftFibrations_dgPointsAlgebra BG).innerFibration
  have : Quasicategory (dgPoints BG : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (dgPoints.algebra BG)
  obtain ⟨m, hm⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk c₀.toTruncated ≫ (mapHo s).map (nerveToHo.map t))
  obtain ⟨f, P, θ, v₀, d, e, hf, hP, hv₀, hθ, hd⟩ :=
    exists_localSystemAt hB hψ hs A hw hw' ho hz hq m
  refine ⟨f, P, hf, hP, fun {n c K} τ => ?_⟩
  exact exists_chartColumns_of_iso hs.1 hP hθ (prodSnd_entryValue hf) hv₀ d e c₀ t (hd.trans hm) τ

end SatakeTheory.CoarseFunctor

end
