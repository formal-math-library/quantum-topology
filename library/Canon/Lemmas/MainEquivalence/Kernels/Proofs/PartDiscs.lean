import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ModifiedRoot
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepOperations
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourLabels

/-!
# The discs of parts of a chain

The discs of a family of chains on the curve map to the discs of a part of the chains.  When a
colour acts on the part and its first bundle has a section over the disc at a rational point, the
discs map to the point of the affine Grassmannian of the part, and keep the frames off the point.

## Main results

* `SatakeTheory.MainEquivalence.exists_familyMaps`: maps of families give maps of their discs.
* `SatakeTheory.MainEquivalence.exists_partDiscs`: the discs of a part by which a colour acts.
* `SatakeTheory.MainEquivalence.isOuterHom_fibrePoint`: the frames off the point.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke InfinityCat
open DerivedGeometry.ClassicalPrestack (elementsPrestack elementsProj fiberProductFst
  fiberProductSnd prodLift restrictPointsι)
open LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel SatakeTheory.Tori
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (ratPoint)
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory.MainEquivalence

/-- Maps of objects over one operation lie over its identity. -/
theorem isMapOver_app {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
    {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
    {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
      ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
    {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
    {Z : ClassicalPrestack k} {ρ : B}
    {Ψ Ψ' : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory} (α : Ψ ⟶ Ψ')
    (a : Z.obj) : IsMapOver p (𝟙 ρ) (α.app a).1 := by
  refine ⟨(Ψ.obj a).2, (Ψ'.obj a).2, (Ψ.w_obj a).trans (Ψ'.w_obj a).symm, Prod.ext
    ((fiber_map_fst p (α.app a)).trans (by simp)) ?_⟩
  exact (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ (α.isHomLift' a)).trans (by simp; rfl)

section Families

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))} {Z : ClassicalPrestack k}
  {ρ ρ' : ModuleOperation.{u + 1}} {κ κ' : ColourOperation.{u + 1}}
  {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory}
  {W' : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ').toBasedCategory}
  {K : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj κ)).toBasedCategory}
  {K' : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj κ')).toBasedCategory}
  {w : DiscMaps χ hχ (chainFamily W) (K.toFunctor ⋙ overColour hL κ)}
  {w' : DiscMaps χ hχ (chainFamily W') (K'.toFunctor ⋙ overColour hL κ')}
  {t : ModuleOperation.toOperation.obj ρ ⟶ κ.whole}
  {t' : ModuleOperation.toOperation.obj ρ' ⟶ κ'.whole}
  (hw : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) t (w.app z))
  (hw' : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) t' (w'.app z)) {o : ρ ⟶ ρ'} {g : κ ⟶ κ'}
  (ht : t ≫ (KeptOperation.toWhole algebraEmbedding).map g = ModuleOperation.toOperation.map o ≫ t')
  {m : chainFamily W ⟶ chainFamily W'} (hm : ∀ z, IsMapOver (rootedCurveBase L) o (m.app z))

/-- The disc of a chain, as a map of chains. -/
abbrev familyDisc (w : DiscMaps χ hχ (chainFamily W) (K.toFunctor ⋙ overColour hL κ)) (z : Z.obj) :
    RootedCrossChain χ (W.obj z).1 ((K.toFunctor ⋙ overColour hL κ).obj z) :=
  w.app z

include hG hw hw' ht hm in
/-- **The discs of a family of chains map to those of another one.** -/
theorem exists_familyMaps : ∃ n : K.toFunctor ⋙ overColour hL κ ⟶ K'.toFunctor ⋙ overColour hL κ',
    (∀ z, IsMapOver (RootedChainPoint.toBase k H X) (ColourOperation.toFactorisation.map g)
      (n.app z).point) ∧
    ∀ z, (familyDisc w' z).precomp (m.app z) hχ = (familyDisc w z).postcomp hχ (n.app z) := by
  obtain ⟨n, hn, hn'⟩ := exists_discHom hG (B := K.toFunctor ⋙ overColour hL κ)
    (B' := K'.toFunctor ⋙ overColour hL κ') rfl rfl hw hw' hm g ht
  exact ⟨n, hn, fun z => (congrArg (fun τ => τ.app z) hn').symm⟩

end Families

section Discs

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {Z : ClassicalPrestack k}

/-- The discs of chains by which one colour acts. -/
theorem exists_colourDiscs (V : Z.toBasedCategory ⥤ᵇ (actionFibre L e).toBasedCategory) :
    ∃ w : DiscMaps χ hχ (chainFamily V)
        (V.toFunctor ⋙ (chainColour hG e).toFunctor ⋙ discPoint hG s),
      ∀ z, w.app z = toColourDisc hG (V.obj z) :=
  ⟨{ app z := toColourDisc hG (V.obj z)
     naturality _ _ f := toColourDisc_naturality hG (V.map f) }, fun _ => rfl⟩

/-- Their operation. -/
theorem discPoint_comp_toOperation {D : Type*} [Category* D] (V : D ⥤ (colourFibre hG s).obj) :
    (V ⋙ discPoint hG s) ⋙ RootedColourChain.toOperation k H X =
      (Functor.const D).obj (actingColour.{u} s) :=
  CategoryTheory.Functor.ext (fun d => discPoint_obj_operation hG s (V.obj d)) fun _ _ f =>
    (discPoint_map_operation hG s (V.map f)).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm

omit [Algebra.FiniteType k H] in
/-- Maps from the parts of chains, as maps from the chains. -/
theorem exists_partMaps {ρ ρ' : ModuleOperation.{u + 1}}
    {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory} {o : ρ ⟶ ρ'}
    {V : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ').toBasedCategory}
    (i : W.comp (rootedCurveTransport L o) ⟶ V) :
    ∃ m : chainFamily W ⟶ chainFamily V, (∀ z, m.app z = toTransport L o (W.obj z) ≫ (i.app z).1) ∧
      ∀ z, IsMapOver (rootedCurveBase L) o (m.app z) := by
  refine ⟨{ app z := toTransport L o (W.obj z) ≫ (i.app z).1, naturality z z' f := ?_ },
    fun _ => rfl, fun z => ?_⟩
  · have h := toTransport_naturality L (o := o) (W.map f)
    have h' : ((rootedCurveTransport L o).map (W.map f)).1 ≫ (i.app z').1 =
        (i.app z).1 ≫ (V.map f).1 := congrArg Subtype.val (i.naturality f)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)))
  · exact ((isMapOver_transportHom (rootedCurveBase_exists_lift L) o (W.obj z)).comp
      (isMapOver_app i z)).congr (Category.comp_id o)

variable {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {ρ : ModuleOperation.{u + 1}} {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory}
  {κ : ColourOperation.{u + 1}}
  {K : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj κ)).toBasedCategory}
  {w : DiscMaps χ hχ (chainFamily W) (K.toFunctor ⋙ overColour hL κ)}
  {t : ModuleOperation.toOperation.obj ρ ⟶ κ.whole}
  (hw : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) t (w.app z))
  {o : ρ ⟶ mapOperation (colourAction.{u + 1} 0 e)} {g : κ ⟶ actingColour.{u} s}
  (ht : t ≫ (KeptOperation.toWhole algebraEmbedding).map g =
    ModuleOperation.toOperation.map o ≫ toActing.{u} e)
  {V : Z.toBasedCategory ⥤ᵇ (actionFibre L e).toBasedCategory}
  (i : W.comp (rootedCurveTransport L o) ⟶ V)

include hw ht in
/-- **The discs of a chain map to that of a part** by which a colour acts. -/
theorem exists_partDiscs : ∃ n : K.toFunctor ⋙ overColour hL κ ⟶
      (V.toFunctor ⋙ (chainColour hG e).toFunctor) ⋙ discPoint hG s,
    (∀ z, IsMapOver (RootedChainPoint.toBase k H X) (ColourOperation.toFactorisation.map g)
      (n.app z).point) ∧
    ∀ z, (crossDisc hG (V.obj z)).precomp (toTransport L o (W.obj z) ≫ (i.app z).1) hχ =
      (familyDisc w z).postcomp hχ (n.app z) := by
  obtain ⟨m, hm, hm'⟩ := exists_partMaps i
  obtain ⟨w', hw'⟩ := exists_colourDiscs hG V
  obtain ⟨n, hn, hn'⟩ := exists_discHom hG (B := K.toFunctor ⋙ overColour hL κ) rfl
    (discPoint_comp_toOperation hG (V.toFunctor ⋙ (chainColour hG e).toFunctor)) hw
    (w' := w') (fun z => (hw' z).symm ▸ isMapOver_toColourDisc hG _) hm' g ht
  refine ⟨n, hn, fun z => ?_⟩
  have h := congrArg (fun τ => τ.app z) hn'
  exact (congrArg₂ (Collage.inclLeft.map · ≫ ·) (hm z).symm (hw' z).symm).trans h.symm

end Discs

section Labels

variable {ρ ρ' : FactorisationOperation.{u}} (f : ρ ⟶ ρ')

/-- Off a single label all bundles are seen. -/
theorem topNode_le_lift [Subsingleton (FactorisationOperation.Label ρ)]
    (h : (FactorisationOperation.colour ρ).isHecke = true)
    (h' : (FactorisationOperation.colour ρ').isHecke = true) : topNode h ≤ (topNode h').lift f :=
  ⟨Set.subset_univ _, fun _ _ _ => ⟨0, trivial, Subsingleton.elim _ _⟩,
    fun _ _ _ _ _ => ⟨0, trivial, Subsingleton.elim _ _⟩⟩

end Labels

section Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {A B : ChainPoint.{u, u + 1} X G} (f : A ⟶ B)

/-- A chain with one label is at a rational point when an image over the same algebra is. -/
theorem eq_constPoint_of_hom [Subsingleton (FactorisationOperation.Label A.operation)]
    {h : A.algebra = B.algebra} (hf : ChainPoint.Hom.map f = eqToHom h)
    (hB : ∀ i, B.points i = constPoint x B.algebra) (i) : A.points i = constPoint x A.algebra := by
  have e := (ChainPoint.Hom.points_eq f 0).symm.trans (hB 0)
  rw [Subsingleton.elim (FactorisationOperation.labelMap (ChainPoint.Hom.operation f) 0) i, hf] at e
  have h' := congrArg (testHom (eqToHom h.symm) ≫ ·) e
  rw [testHom_constPoint, ← Category.assoc, ← PuncturedDiscData.testHom_comp, eqToHom_trans,
    eqToHom_refl] at h'
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ A.points i) (by simp [testHom])).trans h')

end Points

section Point

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  (z : (sliceTotal (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b).obj)

/-- **The point of the Grassmannian of a chain** has the frame of the disc of the chain. -/
theorem outer_crossDisc {l} (hl : ActsAt (mapOperation (colourAction.{u + 1} 0 e)) l) :
    (OuterChain.ofPoint (fibrePoint hG σ z) (colourDisc_points hG z.1)).outer =
      (curveOuter σ z.2 (crossDisc hG z.1.1) hl (colourDisc_isHecke hG z.1.1)
        (colourDisc_points hG z.1)).outer :=
  sectionAt_nodeFrame σ (crossDisc hG z.1.1).chain ((squareRootGerbeProj L).map z.2)
    (lift_discStart hG z.1.1).ge (colourDisc_points hG z.1)
    (le_topNode (colourDisc_isHecke hG z.1.1)
      (ChainPoint.startNode (colourDisc_isHecke hG z.1.1)) ∅) Set.univ_nonempty
    (cutAt_start_le_lift hl ((forgetCurveRoots L _).obj z.1.1) (crossDisc hG z.1.1).chain
      (colourDisc_isHecke hG z.1.1))

variable {z} {ρ : ModuleOperation.{u + 1}} {a : (rootedCurveFibre L ρ).obj}
  {q : b ⟶ (rootFunctor L (GlobalCut.start ρ)).obj a} {B : RootedColourChain.{u, u + 1} k H X}
  {t : RootedCrossChain χ a.1 B} {l : Fin ρ.tgt.size} {hl : ActsAt ρ l}
  {h : (FactorisationOperation.colour B.point.chain.operation).isHecke = true}
  {hx : ∀ i, B.point.chain.points i = constPoint (x ⟨e 0⟩) B.point.chain.algebra}
  {f : a.1 ⟶ z.1.1.1} {ψ : B ⟶ colourDisc hG z.1.1}

/-- **The disc of a chain maps to the point of the Grassmannian of its part**, with the frames off
the point. -/
theorem isOuterHom_fibrePoint [Subsingleton (FactorisationOperation.Label B.point.chain.operation)]
    (hf : StartsTo f q z.2)
    (hψ : (crossDisc hG z.1.1).precomp f hχ = t.postcomp hχ ψ) :
    OuterChain.IsOuterHom (curveOuter σ q t hl h hx)
      (OuterChain.ofPoint (fibrePoint hG σ z) (colourDisc_points hG z.1))
      (RootedChainPoint.Hom.chain ψ.point) := by
  have h' := isOuterHom_curveOuter σ (hl := hl) (h := h) (hx := hx) (hl' := actsAt_colourAction e)
    (hx' := colourDisc_points hG z.1) hf (congrArg (fun x => x.chain) hψ)
      (topNode_le_lift _ _ (colourDisc_isHecke hG z.1.1))
  exact ⟨h'.top_le, (outer_crossDisc hG σ z (actsAt_colourAction e)).trans h'.outer_eq⟩

end Point

end SatakeTheory.MainEquivalence
