import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CrystalRestriction
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.GluedChains
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.RelativeCoproducts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SliceRoots
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SliceValues
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UniversalPoints
import Canon.Lemmas.MainEquivalence.UniversalPoints.Proofs.ChartPush
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepCharts
import Canon.MainEquivalence.SmoothFibres

/-!
# Loops of bounded level make versal families of deep bundles

Loops at a point of the curve change a family of bundles with a square root of a line.  If the
family is deep, the changed bundles form a versal family relative to the loop.  So the map that
takes a loop of bounded level and a point under the family to the loop and the changed bundle has
smooth fibres.

## Main results

* `SatakeTheory.MainEquivalence.exists_regluedRoot_modifiedRoot`: the changed bundles.
* `SatakeTheory.MainEquivalence.hasRelativeLifting_modifiedRoot`: they are versal.
* `SatakeTheory.MainEquivalence.hasSmoothFibres_modifiedRoot`: the fibres.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (ratPoint)
open scoped TensorProduct

/-- The functions on a product of points are of finite presentation over the first one, if those on
the second one are. -/
theorem DerivedGeometry.ClassicalPrestack.IsProductPoint.finitePresentation {k : Type u}
    [CommRing k] {W T : ClassicalPrestack k} {w : W.obj} {u : T.obj} {P : (W.prod T).obj}
    {m : w ⟶ P.fst} {n : u ⟶ P.snd} (h : IsProductPoint m n)
    (hu : Algebra.FinitePresentation k (T.p.obj u)) :
    (W.p.map m).hom.toRingHom.FinitePresentation := by
  have e : (productFunctions m n).comp Algebra.TensorProduct.includeLeft = (W.p.map m).hom :=
    Algebra.TensorProduct.productMap_left _ _
  have h₁ : (algebraMap (W.p.obj w) (W.p.obj w ⊗[k] T.p.obj u)).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.2 inferInstance
  rw [← e]
  exact (RingHom.FinitePresentation.of_bijective h).comp h₁

/-- Relative lifting for equal points. -/
theorem DerivedGeometry.ClassicalPrestack.HasRelativeLifting.of_eq {k : Type u} [CommRing k]
    {W : ClassicalPrestack k} {w w' : W.obj} (h : w = w') {B B' : CommAlgCat.{u} k}
    {e : B' = W.p.obj w} {ρ : B ⟶ B'} (hρ : W.HasRelativeLifting (ρ ≫ eqToHom e))
    (e' : B' = W.p.obj w') : W.HasRelativeLifting (ρ ≫ eqToHom e') := by
  subst h
  exact hρ

/-- Tensor products of algebras in the other order, and up to isomorphism. -/
theorem CommAlgCat.bijective_productMap_swap {k : Type u} [CommRing k] {A B B' S : CommAlgCat.{u} k}
    {f : A ⟶ S} {g : B ⟶ S}
    (h : Function.Bijective (Algebra.TensorProduct.productMap f.hom g.hom)) (e : B' ⟶ B) [IsIso e] :
    Function.Bijective (Algebra.TensorProduct.productMap (e ≫ g).hom f.hom) := by
  let i := (Algebra.TensorProduct.congr (CommAlgCat.algEquivOfIso (asIso e))
    (AlgEquiv.refl (R := k) (A₁ := A))).trans (Algebra.TensorProduct.comm k _ _)
  have hi : (Algebra.TensorProduct.productMap f.hom g.hom).comp i.toAlgHom =
      Algebra.TensorProduct.productMap (e ≫ g).hom f.hom :=
    Algebra.TensorProduct.ext' fun a b => mul_comm (f.hom b) (g.hom (e.hom a))
  exact hi ▸ h.comp i.bijective

namespace SatakeTheory.MainEquivalence

section Loops

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A map of framed loops is one of the pushed loop over the identity. -/
theorem exists_pushedHom {l l' : FramedChain k H 1} (m : l ⟶ l') :
    ∃ φ : (⟨l'.base, fun _ => pointsMap k H (LaurentSeries.mapCoeffAlgHom
      (FramedChain.Hom.base m).hom) (l.loop 0)⟩ : FramedChain k H 1) ⟶ l',
        FramedChain.Hom.base φ = 𝟙 _ :=
  ⟨⟨𝟙 _, fun i => by
    rw [DiscChange.ofUnit_id_one, DiscChange.loops_id, ← DiscChange.loops_ofUnit_one]
    exact Subsingleton.elim 0 i ▸ FramedChain.Hom.isArc m 0⟩, rfl⟩

/-- The maps from the initial point of a slice. -/
theorem nonempty_and_subsingleton_hom_chartPoint {k : Type u} [Field k] {Z : ClassicalPrestack k}
    (b : Z.obj) (z : (sliceBase b).obj) :
    Nonempty (chartPoint b ⟶ z) ∧ Subsingleton (chartPoint b ⟶ z) := by
  refine ⟨⟨⟨z.2, Category.id_comp z.2⟩⟩, ⟨fun f g => CategoryOfElements.ext _ _ _ ?_⟩⟩
  exact (Category.id_comp f.1).symm.trans ((f.2.trans g.2.symm).trans (Category.id_comp g.1))

end Loops

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

theorem RegluedRoot.hasRelativeLifting_of_ofIso {C : DiscCover X} {P : OffPoint (hopfGroup k H) C}
    {A : CommAlgCat.{u} k} {f : P.algebra ⟶ A} {g : C.meet.obj (.op A) ⟶ hopfGroup k H}
    (c : RegluedRoot L P f g) {A' : CommAlgCat.{u} k} {f' : P.algebra ⟶ A'}
    {g' : C.meet.obj (.op A') ⟶ hopfGroup k H} (i : A' ≅ A) (hf : f' ≫ i.hom = f)
    (hg : C.meet.map i.hom.op ≫ g' = g) {B : CommAlgCat.{u} k} {s : B ⟶ A'} {q : B ⟶ A}
    (hs : s ≫ i.hom = q)
    (h : (squareRootGerbe L).HasRelativeLifting (s ≫ (c.ofIso i hf hg).hom.map)) :
    (squareRootGerbe L).HasRelativeLifting (q ≫ c.hom.map) := by
  have e : s ≫ (c.ofIso i hf hg).hom.map = q ≫ c.hom.map :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c.hom.map) hs)
  exact e ▸ h

variable [IsAlgClosed k]

/-- **Deep families**, over any tensor product of algebras. -/
theorem IsDeep.hasRelativeLifting {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
    {E : OffPoint (hopfGroup k H) (pointCover ht)} {m : ℕ} (hE : IsDeep L ht m E)
    {A B : CommAlgCat.{u} k} {g : LoopGroup k H B} (hg : KeepsArcs m g) {p : E.algebra ⟶ A}
    {q : B ⟶ A} (h : Function.Bijective (Algebra.TensorProduct.productMap p.hom q.hom))
    (c : RegluedRoot L E p
      (loopSection k H A (pointsMap k H (LaurentSeries.mapCoeffAlgHom q.hom) g))) :
    (squareRootGerbe L).HasRelativeLifting (q ≫ c.hom.map) := by
  let i : CommAlgCat.of k (E.algebra ⊗[k] B) ≅ A := CommAlgCat.isoMk (AlgEquiv.ofBijective _ h)
  have hl : CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ≫ i.hom = p :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _)
  have hr : CommAlgCat.ofHom Algebra.TensorProduct.includeRight ≫ i.hom = q :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)
  have hq : (LaurentSeries.mapCoeffAlgHom i.hom.hom).comp (LaurentSeries.mapAlgHom
      Algebra.TensorProduct.includeRight) = LaurentSeries.mapCoeffAlgHom q.hom := by
    refine AlgHom.ext fun s => HahnSeries.ext (funext fun n => ?_)
    rw [LaurentSeries.coeff_mapCoeffAlgHom, AlgHom.comp_apply, LaurentSeries.coeff_mapCoeffAlgHom]
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hr) (s.coeff n)
  have hg' : (loopGroupPresheaf k H).map i.hom
      (LoopGroup.map k H Algebra.TensorProduct.includeRight g) =
        pointsMap k H (LaurentSeries.mapCoeffAlgHom q.hom) g := congrArg (pointsMap k H · g) hq
  have hg₂ := (puncturedDiscOverMap_loopSection k H i.hom _).trans
    (congrArg (loopSection k H _) hg')
  exact c.hasRelativeLifting_of_ofIso i hl hg₂ hr (hE B g hg _)

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
  {ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {E : OffPoint (hopfGroup k H) (pointCover ht)}
  (c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1))

/-- **The bundles of modified roots** are the bundles changed by their loops. -/
theorem exists_regluedRoot_modifiedRoot
    (P : ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod (sliceBase c₀.point)).obj)
    {g : LoopGroup k H ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).p.obj P.fst)}
    (φ : (⟨_, fun _ => g⟩ : FramedChain k H 1) ⟶ (canonicalLoops hH 𝒜 F ht).obj P.fst)
    (hφ : FramedChain.Hom.base φ = 𝟙 _) :
    ∃ c : RegluedRoot L E (A := (canonicalFibre hH 𝒜 F (x ⟨0⟩)).p.obj P.fst)
        (c₀.hom.map ≫ (squareRootGerbe L).p.map P.snd.2 ≫ eqToHom P.base_eq) (loopSection k H _ g),
      c.point = (modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1)))
        c₀.discSection hL).obj P ∧ ∃ e, c.hom.map = eqToHom e := by
  let Z := sliceBase c₀.point
  let v : ((framedChains k H 1).prod Z).obj :=
    { fst := ⟨_, fun _ => g⟩, snd := P.snd, iso := P.iso, isHomLift := P.isHomLift }
  obtain ⟨θ, hθ, hθ'⟩ := exists_prod_hom_of_isHomLift (P := v)
    (Q := (timesMap (canonicalLoops hH 𝒜 F ht) Z).obj P) (𝟙 v.fst.base) φ (𝟙 _)
      (SatakeTheory.Tori.isHomLift_id_of_map_eq (framedChains k H 1) φ rfl rfl hφ)
      (IsHomLift.id v.base_eq)
  let r := frameUnder c₀.glueing c₀.hom
  let F₀ : Glueing ((r.offPoint.push (loopBase v)).move (loopSection k H _ (v.fst.loop 0))) :=
    (Glueing.nonempty _).some
  obtain ⟨t, ht⟩ := exists_isSliceCone_glueing hH 𝒜 F hG hL r v F₀
  let R := modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) r.discSection hL
  have h : (t ⟨P, θ⟩).map = eqToHom (obj_fst_eq R P) := by
    have h₀ : ((framedChains k H 1).prod Z).p.map θ = 𝟙 _ :=
      (congrArg (framedChains k H 1).p.map hθ).trans hφ
    exact (Category.id_comp _).symm.trans ((ht.map_eq ⟨P, θ⟩).trans
      ((congrArg (· ≫ eqToHom _) h₀).trans (Category.id_comp _)))
  let c : RegluedRoot L r.offPoint (loopBase v) (loopSection k H _ g) :=
    { point := R.obj P
      glueing := F₀
      hom := t ⟨P, θ⟩
      isIso := h ▸ inferInstanceAs (IsIso (eqToHom (obj_fst_eq R P))) }
  exact ⟨c.ofHom c₀.toFrame, rfl, obj_fst_eq R P, h⟩

/-- **The changed bundles are versal** over the loops, if the family is deep. -/
theorem hasRelativeLifting_modifiedRoot {m : ℕ} (hE : IsDeep L ht m E)
    {a : (canonicalFibre hH 𝒜 F (x ⟨0⟩)).obj}
    (ha : KeepsArcs m (((canonicalLoops hH 𝒜 F ht).obj a).loop 0))
    {P : ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod (sliceBase c₀.point)).obj} (μ : a ⟶ P.fst)
    (n : chartPoint c₀.point ⟶ P.snd) (h : IsProductPoint μ n) :
    (squareRootGerbe L).HasRelativeLifting ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).p.map μ ≫
      eqToHom (obj_fst_eq (modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1)))
        c₀.discSection hL) P)) := by
  obtain ⟨φ, hφ⟩ := exists_pushedHom ((canonicalLoops hH 𝒜 F ht).map μ)
  obtain ⟨c, hc, e, he⟩ := exists_regluedRoot_modifiedRoot hH 𝒜 F hG hL c₀ P φ hφ
  have hE' := hE.hasRelativeLifting ha ?_ c
  · rw [he] at hE'
    exact hE'.of_eq hc _
  · have hn : (sliceBase c₀.point).p.map n = (squareRootGerbe L).p.map P.snd.2 :=
      congrArg (squareRootGerbe L).p.map ((Category.id_comp _).symm.trans n.2)
    rw [← hn]
    exact @CommAlgCat.bijective_productMap_swap _ _ _ _ _ _ _ _ h c₀.hom.map c₀.isIso

/-- **Loops of bounded level make versal families** of a deep family of bundles: the loops and the
changed bundles have smooth fibres. -/
theorem hasSmoothFibres_modifiedRoot [Algebra.Smooth k E.algebra] {m : ℕ} (hE : IsDeep L ht m E)
    {P : ObjectProperty (framedChains k H 1).obj}
    (hP : ∀ {a b : (framedChains k H 1).obj}, (a ⟶ b) → P a → P b)
    (hm : ∀ l, P l → KeepsArcs m (FramedChain.loop l 0)) :
    HasSmoothFibres (prodLift
      (prodFst (pulledPart (canonicalLoops hH 𝒜 F ht) P hP) (sliceBase c₀.point))
      ((timesMap (pulledPartι (canonicalLoops hH 𝒜 F ht) P hP) (sliceBase c₀.point)).comp
        (modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) c₀.discSection hL))) := by
  let e : E.algebra ≅ (squareRootGerbe L).p.obj c₀.point := @asIso _ _ _ _ c₀.hom.map c₀.isIso
  have hE' : Algebra.FinitePresentation k ((sliceBase c₀.point).p.obj (chartPoint c₀.point)) :=
    .equiv (A := E.algebra) (CommAlgCat.algEquivOfIso e)
  refine exists_smooth_universal _ (nonempty_and_subsingleton_hom_chartPoint c₀.point)
    fun a Q μ n h E' => ?_
  refine exists_smooth_coproduct_of_relativeLifting hH L ?_ ?_ E'
  · exact hasRelativeLifting_modifiedRoot hH 𝒜 F hG hL c₀ hE (hm _ a.property)
      (P := (timesMap (pulledPartι (canonicalLoops hH 𝒜 F ht) P hP) (sliceBase c₀.point)).obj Q)
        μ.hom n h
  · exact (RingHom.FinitePresentation.of_bijective (CommAlgCat.algEquivOfIso
      (eqToIso (obj_fst_eq _ Q))).bijective).comp (h.finitePresentation hE')

end SatakeTheory.MainEquivalence

end
