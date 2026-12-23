import Canon.Lemmas.DerivedGeometry.BaseChange.InitialPaths
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BaseChangeGluing
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.CoproductPoint
import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.PointModel
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineFamily

/-!
# Base changes of families to smooth charts

The base change of a smooth family of points to a smooth chart is the affine scheme of their
coproduct.

## Main result

* `SatakeTheory.MainEquivalence.IsPointModel.exists_isStronglyInitial`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral

namespace DerivedGeometry.DiscretePoint

variable {k : Type u} [CommRing k] {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- The map of algebras of an edge depends on its class alone. -/
private theorem hom_eq_of_edgeClass_eq [Quasicategory P] {x y : DiscretePoint p}
    {e e' : Edge x.pt y.pt} (h : edgeClass e = edgeClass e') : hom e = hom e' := by
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff (Edge.id x.pt) e e').2
    ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.id_comp _).trans h))
  have h₁ := hom_comp σ
  rwa [hom_id, Category.id_comp] at h₁

/-- The map of algebras of an edge between equal points. -/
private theorem hom_ofEq {v v' z z' : P _⦋0⦌} {R S : CommAlgCat.{u} k}
    (hv : p.app _ v = discreteVertex R) (hz : p.app _ z = discreteVertex S)
    (hv' : p.app _ v' = discreteVertex R) (hz' : p.app _ z' = discreteVertex S) (h : v = v')
    (h' : z = z') (e : Edge v z) : hom (x := ⟨v', R, hv'⟩) (y := ⟨z', S, hz'⟩) (e.ofEq h h') =
      hom (x := ⟨v, R, hv⟩) (y := ⟨z, S, hz⟩) e := by
  subst h h'
  rfl

end DerivedGeometry.DiscretePoint

namespace SatakeTheory.MainEquivalence.IsPointModel

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {T : Type (u + 1)} [Category.{u} T]
  {a : T ⥤ CommAlgCat.{u} k}
  {Φ : Over.mk (nerveMap a ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj}

/-- **The base change of a smooth family** to a smooth chart is the coproduct. -/
theorem exists_isStronglyInitial (hΦ : IsPointModel Φ) {U w : T} {F : AffineFamily Y (a.obj U)}
    (hF : ∃ e : Edge ((Prestack.Hom.points F.map).app _ F.point) (modelPoint Φ U).pt,
      IsInvertibleEdge e) [Algebra.Smooth k (a.obj U)]
    (hw : IsSmoothPoint Y (modelPoint Φ w).pt) {c : BinaryCofan U w} (hc : IsColimit c) :
    Algebra.Smooth k (a.obj c.pt) ∧
      ∃ (q : DiscretePoint (chartBaseChange (modelPoint Φ w) F.map).hom)
        (e : Edge (DiscretePoint.identity (modelPoint Φ w)).pt
          ((pullback.fst (chartMap _ (modelPoint Φ w).pt)
            (Hom.points (pathReplacement.proj F.map))).app _ q.pt)) (i : a.obj c.pt ≅ q.R),
        IsStronglyInitial q.pt ∧ DiscretePoint.hom (x := DiscretePoint.identity (modelPoint Φ w))
          (y := q.map _ rfl) e = a.map c.inr ≫ i.hom := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  have := hΦ.full
  have := hΦ.faithful
  obtain ⟨e, he⟩ := hF
  let F₀ : pathReplacement F.map ⟶ Y := pathReplacement.proj F.map
  have hF₀ : leftFibrations (Hom.points F₀) := pathReplacement.leftFibrations_points F.map
  obtain ⟨t, -, ht, htU, -⟩ := hF₀.exists_isStronglyInitial_of_invertible
    (pathReplacement.isStronglyInitial_incl F.map F.isStronglyInitial_point)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points
      (pathReplacement.incl_proj F.map)) (op ⦋0⦌)) F.point) e he.nonempty_invStruct
  obtain ⟨P, hP⟩ := exists_coproductPoint (fun z A h ↦ hΦ.exists_edge ⟨z, A, h⟩) hw hF₀ ht htU
  obtain ⟨r, hr⟩ := (nerveClasses Φ.left).map_surjective (X := w) (Y := P.obj) P.right
  have hu {N : T} (u : U ⟶ N) (v : w ⟶ N) :
      ∃! n : P.obj ⟶ N, P.left ht htU ≫ n = u ∧ r ≫ n = v := by
    obtain ⟨n, ⟨h₁, h₂⟩, hn⟩ := P.existsUnique_comp_eq ht htU hF₀ u ((nerveClasses Φ.left).map v)
    have h (m : P.obj ⟶ N) : (nerveClasses Φ.left).map (r ≫ m) =
        P.right ≫ (nerveClasses Φ.left).map m :=
      ((nerveClasses Φ.left).map_comp r m).trans (congrArg (· ≫ (nerveClasses Φ.left).map m) hr)
    exact ⟨n, ⟨h₁, (nerveClasses Φ.left).map_injective ((h n).trans h₂)⟩, fun m hm ↦
      hn m ⟨hm.1, (h m).symm.trans (congrArg (nerveClasses Φ.left).map hm.2)⟩⟩
  have hc' : IsColimit (BinaryCofan.mk (P.left ht htU) r) :=
    BinaryCofan.IsColimit.mk _ (fun u v ↦ (hu u v).choose) (fun u v ↦ (hu u v).choose_spec.1.1)
      (fun u v ↦ (hu u v).choose_spec.1.2) fun u v m h₁ h₂ ↦ (hu u v).choose_spec.2 m ⟨h₁, h₂⟩
  let i : c.pt ≅ P.obj := hc.coconePointUniqueUpToIso hc'
  have hi : c.inr ≫ i.hom = r := hc.comp_coconePointUniqueUpToIso_hom hc' ⟨.right⟩
  let y := (modelPoint Φ w).pt
  let σ := (pullbackSymmetry (Hom.points F₀) (chartMap Y y)).hom
  let v : (pullback (chartMap Y y) (Hom.points F₀) : SSet.{u + 1}) _⦋0⦌ := σ.app _ P.point
  let s : (pointSlice Y y).points _⦋0⦌ := (Hom.points (chartProduct.snd F₀ y)).app _ P.point
  have hv : (pullback.fst (chartMap Y y) (Hom.points F₀)).app _ v = s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullbackSymmetry_hom_comp_fst (Hom.points F₀) (chartMap Y y)) (op ⦋0⦌)) P.point
  have hs : (chartMap Y y).app _ s = (modelPoint Φ P.obj).pt := P.app_snd_point
  let q : DiscretePoint (chartBaseChange (modelPoint Φ w) F.map).hom :=
    ⟨v, a.obj P.obj, ((congrArg (fun s ↦ Y.proj.app _ ((chartMap Y y).app _ s)) hv).trans
      (congrArg (Y.proj.app _) hs)).trans (modelPoint Φ P.obj).over⟩
  obtain ⟨e'⟩ := (isStronglyInitial_identityPoint y).nonempty_edge s
  have hy : (chartMap Y y).app _ (DiscretePoint.identity (modelPoint Φ w)).pt = y :=
    pointSlice.toBase_identityPoint Y y
  have he' : edgeClass ((e'.map (chartMap Y y)).ofEq hy hs) =
      edgeClass ((nerve.edgeMk r).map Φ.left) :=
    (classOver_edgeClass _ _ _ _ _ rfl).symm.trans ((P.right_eq e').symm.trans hr.symm)
  refine ⟨?_, q, e'.ofEq rfl hv.symm, a.mapIso i, ?_, ?_⟩
  · obtain ⟨ε⟩ := ht.nonempty_edge ((Hom.points (chartProduct.fst F₀ y)).app _ P.point)
    have h := (RingHom.smooth_algebraMap.2 ‹Algebra.Smooth k (a.obj U)›).comp
      (P.smooth_left ht htU (hP ε))
    rw [show (a.map (P.left ht htU)).hom.toRingHom.comp (algebraMap k (a.obj U)) =
      algebraMap k (a.obj P.obj) from (a.map (P.left ht htU)).hom.comp_algebraMap] at h
    have := RingHom.smooth_algebraMap.1 h
    exact .of_equiv (CommAlgCat.algEquivOfIso (a.mapIso i).symm)
  · exact (isStronglyInitial_app_iff_of_isIso σ P.point).2 P.isStronglyInitial_point
  · let x := DiscretePoint.identity (modelPoint Φ w)
    let z : DiscretePoint (chartMap Y y ≫ Y.proj) :=
      ⟨s, a.obj P.obj, (congrArg (Y.proj.app _) hs).trans (modelPoint Φ P.obj).over⟩
    have h₁ := DiscretePoint.hom_ofEq x.over z.over x.over
      (q.map (p' := chartMap Y y ≫ Y.proj) _ rfl).over rfl hv.symm e'
    have h₂ := DiscretePoint.hom_map (x := x) (y := z) e' (chartMap Y y) rfl
    have h₃ := DiscretePoint.hom_ofEq (x.map (chartMap Y y) rfl).over
      (z.map (chartMap Y y) rfl).over (modelPoint Φ w).over (modelPoint Φ P.obj).over hy hs
      (e'.map (chartMap Y y))
    have h₄ := DiscretePoint.hom_eq_of_edgeClass_eq (x := modelPoint Φ w) (y := modelPoint Φ P.obj)
      he'
    have h₅ := DiscretePoint.hom_eq_of_edge (x := modelPoint Φ w) (y := modelPoint Φ P.obj)
      (proj_edgeMk Φ r)
    exact h₁.trans (h₂.symm.trans (h₃.symm.trans (h₄.trans (h₅.trans
      ((congrArg a.map hi).symm.trans (a.map_comp _ _))))))

end SatakeTheory.MainEquivalence.IsPointModel
