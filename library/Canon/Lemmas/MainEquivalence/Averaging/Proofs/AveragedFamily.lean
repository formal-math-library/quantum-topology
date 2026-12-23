import Canon.Lemmas.MainEquivalence.Averaging.Proofs.ElementCovers
import Canon.Lemmas.MainEquivalence.CasselmanShalika.LoopFamily
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ReachedSupport
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.FrameFreeModules
import Canon.Lemmas.MainEquivalence.LocallyClosed.ClosedLoci
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SupportCovers

/-!
# The average of a crystal on the affine Grassmannian over jets

Let the jets of order `2 N` of the group be an immersed part of a scheme `Q`.  A crystal on the
product of `Q` with the lattices of level `N` that is a moved crystal over the jets and zero
elsewhere comes from one on the product of `Q` with the affine Grassmannian.  This crystal has the
same properties, and a universal arrow to a crystal of the second factor passes to it.

## Main results

* `SatakeTheory.MainEquivalence.exists_averagedFamily`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSatake HopfAlgebra SatakeTheory.OneLabel LanglandsTheory
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap restrictPointsι)
open DerivedGeometry.ClosedSupport (pointRange pointRange_subset)
open LanglandsTheory.BunPicard (exists_prod_point)
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsTheory.Kashiwara (avoiding mem_avoiding_iff)

namespace SatakeTheory.MainEquivalence

/-- Pullbacks along commuting squares. -/
private theorem crystalPullback_square {k : Type u} [Field k] [CharZero k]
    {A B B' C : ClassicalPrestack k} {f : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {g : B.toBasedCategory ⥤ᵇ C.toBasedCategory} {f' : A.toBasedCategory ⥤ᵇ B'.toBasedCategory}
    {g' : B'.toBasedCategory ⥤ᵇ C.toBasedCategory} (h : f.comp g = f'.comp g') :
    crystalPullback g ⋙ crystalPullback f = crystalPullback g' ⋙ crystalPullback f' :=
  (crystalPullback_comp f g).symm.trans
    ((congrArg crystalPullback h).trans (crystalPullback_comp f' g'))

/-- Isomorphic values of functors in a row of commuting squares. -/
private theorem nonempty_iso_of_squares {A A' B B' C C' D D' E : Type*} [Category* A] [Category* A']
    [Category* B] [Category* B'] [Category* C] [Category* C'] [Category* D] [Category* D']
    [Category* E] {p₁ : A ⥤ B} {q₁ : A' ⥤ B} {p₂ : A' ⥤ C} {q₂ : D ⥤ C} {p₃ : D' ⥤ C'}
    {q₃ : D ⥤ C'} {K : A} {K₀ : A'} {W₀ : D} {W : D'} {t : A ⥤ B'} {t' : D' ⥤ B'} {p : B' ⥤ E}
    {a : B ⥤ E} {j : C ⥤ E} {m : C' ⥤ E} (e : Nonempty (p₁.obj K ≅ q₁.obj K₀))
    (i : Nonempty (p₂.obj K₀ ≅ q₂.obj W₀)) (i' : Nonempty (p₃.obj W ≅ q₃.obj W₀))
    (h₁ : t ⋙ p = p₁ ⋙ a) (h₂ : q₁ ⋙ a = p₂ ⋙ j) (h₃ : q₂ ⋙ j = q₃ ⋙ m)
    (h₄ : p₃ ⋙ m = t' ⋙ p) : Nonempty (p.obj (t.obj K) ≅ p.obj (t'.obj W)) :=
  e.elim fun e => i.elim fun i => i'.elim fun i' =>
    ⟨(eqToIso h₁).app K ≪≫ a.mapIso e ≪≫ (eqToIso h₂).app K₀ ≪≫ j.mapIso i ≪≫
      (eqToIso h₃).app W₀ ≪≫ m.mapIso i'.symm ≪≫ (eqToIso h₄).app W⟩

/-- Points of a product over a given one of the first factor. -/
private theorem exists_prod_hom_fst {k : Type u} [CommRing k] {A Z : ClassicalPrestack k}
    {P : (A.prod Z).obj} {x : A.obj} (g : P.fst ⟶ x) :
    ∃ (P' : (A.prod Z).obj) (_ : P ⟶ P'), P'.fst = x := by
  obtain ⟨z, ψ, hψ⟩ := Z.exists_lift P.snd (eqToHom P.base_eq ≫ A.p.map g)
  rw [IsHomLift.lift_eqToHom_comp_iff] at hψ
  obtain ⟨P', rfl, rfl⟩ := exists_prod_point x z (IsHomLift.codomain_eq Z.p (A.p.map g) ψ)
  obtain ⟨m, -⟩ := exists_prod_hom_of_isHomLift (P := P) (Q := P') (A.p.map g) g ψ
    (IsHomLift.map A.p g) hψ
  exact ⟨P', m, rfl⟩

section Jets

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FormallySmooth k H]
  {ρ : MatrixRealisation k H} {N : ℕ}

variable (k H N) in
/-- The family of the universal jets. -/
private abbrev jetFamily : LoopFamily H
    (ofFunctor (coyoneda.obj (op (CommAlgCat.of k (JetAlgebra k H (2 * N)))))) :=
  LoopFamily.ofLoop (ArcGroup.toLoopGroup k H _ (jetArc (AlgHom.id k _)))

private theorem loop_translate {P : FramedChain k H 1}
    (φ : CommAlgCat.of k (JetAlgebra k H (2 * N)) ⟶ P.base) {i} {hi} (j : Fin 1) :
    FramedChain.loop (((jetFamily k H N).translate 1).obj ⟨⟨P.base, φ⟩, P, i, hi⟩) j =
      (movedChain P φ.hom).loop j := by
  have h : (DiscChange.ofUnit (𝟙 P.base) 1).loops H (P.loop j) = P.loop j :=
    congrArg (fun c : DiscChange P.base P.base => c.loops H (P.loop j)) DiscChange.ofUnit_id_one
  exact congrArg₂ (· * ·) (loops_jetArc φ (AlgHom.id k _)) h

private theorem translate_obj {P : FramedChain k H 1}
    (φ : CommAlgCat.of k (JetAlgebra k H (2 * N)) ⟶ P.base) {i} {hi} :
    ((jetFamily k H N).translate 1).obj ⟨⟨P.base, φ⟩, P, i, hi⟩ = movedChain P φ.hom :=
  congrArg (FramedChain.mk P.base) (funext fun j => loop_translate φ j)

omit [Algebra.FormallySmooth k H] in
/-- Maps to framed chains are equal when they are so on points. -/
private theorem framed_based_ext {S : ClassicalPrestack k} {n : ℕ}
    {F F' : S.toBasedCategory ⥤ᵇ (framedChains k H n).toBasedCategory}
    (h : ∀ a, F.obj a = F'.obj a) : F = F' := by
  have : (framedChains k H n).p.Faithful := ⟨fun h => FramedChain.Hom.ext h⟩
  refine based_ext (CategoryTheory.Functor.ext h fun a b f =>
    (framedChains k H n).p.map_injective ?_)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom (F.w.trans F'.w.symm) f

/-- The points moved by the jets are the translates. -/
private theorem moveLines_comp_framedLevelι : (moveLines ρ N).comp (framedLevelι ρ N) =
    (timesFunctorPair _ (framedLevelι ρ N)).comp ((jetFamily k H N).translate 1) :=
  framed_based_ext fun ⟨⟨P, _⟩, φ⟩ => (translate_obj (P := P) φ).symm

/-- Chains are of a level if their translates are. -/
private theorem lineLevel_of_translate
    {P : ((ofFunctor (coyoneda.obj (op (CommAlgCat.of k (JetAlgebra k H (2 * N)))))).prod
      (framedChains k H 1)).obj} (h : lineLevel ρ N (((jetFamily k H N).translate 1).obj P)) :
    lineLevel ρ N P.snd := by
  obtain ⟨⟨R, φ⟩, P, i, hi⟩ := P
  obtain rfl : (framedChains k H 1).p.obj P = R := ClassicalPrestack.FiberProductPoint.base_eq
    (⟨⟨R, φ⟩, P, i, hi⟩ : ClassicalPrestack.FiberProductPoint (ofFunctor _).toFinal _)
  have h' : lineLevel ρ N (movedChain P φ.hom) := translate_obj φ ▸ h
  obtain ⟨h, -⟩ := exists_loopPointOver_eq_act h' (jetArc φ.hom)⁻¹
  rw [map_inv] at h
  exact (congrArg (OneLabel.HasLevel ρ N) (inv_mul_cancel_left _ _)).mp h

end Jets

section Family

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FormallySmooth k H] {ρ : MatrixRealisation k H} {N : ℕ} {Q : Over (Spec (.of k))}
  (v : ((Scheme.schemePoints (CommRingCat.of k)).obj Q).obj
    (CommAlgCat.of k (JetAlgebra k H (2 * N))))

variable (ρ) in
/-- The jets and the lattices on the given scheme. -/
private abbrev familyMap : ambientFamily ρ N (CommAlgCat.of k (JetAlgebra k H (2 * N))) ⟶
    Q ⨯ ρ.latticeAmbient N k :=
  prod.lift (familyParameter ρ (JetAlgebra k H (2 * N)) N ≫ v) (ρ.ambientProjection N _)

omit [CharZero k] [Algebra.FormallySmooth k H] in
private theorem jetLinePoint_comp : (jetLinePoint ρ N).functor.comp (schemeMap (familyMap ρ v)) =
    (timesFunctorIncl _ (coyonedaEquiv.symm v)).comp
      (timesFunctorPoint Q (framedLinePoint ρ N)).functor := by
  refine ofFunctor_based_ext fun z => Sigma.ext rfl (heq_of_eq ?_)
  refine (prod.comp_lift _ _ _).trans (congrArg₂ prod.lift ?_ (familyPoint_projection ρ _ _))
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) ?_)
  exact Over.OverMorphism.ext (familyPoint_hom ρ _ _)

omit [CharZero k] [Algebra.FormallySmooth k H] in
/-- Pairs whose image avoids that of the family avoid the pairs with a jet. -/
private theorem familyPoint_mem_avoiding [IsImmersion v.left]
    {z : (timesFunctor (framedLines ρ N) ((Scheme.schemePoints (.of k)).obj Q)).obj}
    (hz : (timesFunctorPair _ (framedLevelι ρ N)).obj z ∈ avoiding _ {x | ∃ y, Nonempty
      ((timesMap (ofFunctorMap (coyonedaEquiv.symm v)) (framedChains k H 1)).obj y ⟶ x)}) :
    (timesFunctorPoint Q (framedLinePoint ρ N)).functor.obj z ∈
      avoiding _ {x | pointRange x ⊆ Set.range (familyMap ρ v).left} := by
  refine (mem_avoiding_iff fun f h => (pointRange_subset f).trans h).2 fun c f hc hn hcV => ?_
  let y : (algSpec (.of k)).obj (op c.1) ⟶ Q ⨯ ρ.latticeAmbient N k := c.2
  have hr : Set.range (y ≫ prod.fst).left ⊆ Set.range v.left := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨w, hw⟩ := hcV ⟨t, rfl⟩
    refine ⟨(familyParameter ρ (JetAlgebra k H (2 * N)) N).left w, ?_⟩
    have h := congrArg (fun g : _ ⟶ Q => g.left w) (prod.lift_fst
      (familyParameter ρ (JetAlgebra k H (2 * N)) N ≫ v) (ρ.ambientProjection N _))
    exact h.symm.trans (congrArg (prod.fst : Q ⨯ ρ.latticeAmbient N k ⟶ Q).left hw)
  have : AlgebraicGeometry.IsReduced ((algSpec (.of k)).obj (op c.1)).left := by
    have : _root_.IsReduced c.1 := hc
    exact inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of c.1)))
  obtain ⟨u, hu⟩ := exists_lift_over_of_range_subset v (y ≫ prod.fst) hr
  let φ := ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage u).unop
  have hφ : (algSpec (.of k)).map φ.op = u :=
    (algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage u
  let x : (schemePrestack Q).obj := ⟨c.1, y ≫ prod.fst⟩
  have hx : (algSpec (.of k)).map (Quiver.Hom.op f.1) ≫ z.2 = y ≫ prod.fst :=
    (congrArg (_ ≫ ·) (prod.lift_fst z.2 _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ prod.fst) f.2))
  obtain ⟨P, m, hP⟩ := exists_prod_hom_fst
    (P := (timesFunctorPair _ (framedLevelι ρ N)).obj z) (x := x) ⟨f.1, hx⟩
  have hPc : (framedChains k H 1).p.obj P.snd = c.1 :=
    P.base_eq.trans (congrArg (schemePrestack Q).p.obj hP)
  obtain ⟨q, h₁, h₂⟩ := exists_prod_point (X := ofFunctor (coyoneda.obj (op (CommAlgCat.of k
    (JetAlgebra k H (2 * N)))))) ⟨c.1, φ⟩ P.snd hPc
  refine hz P m (congrArg (schemePrestack Q).p.obj hP ▸ hn) ⟨q, ⟨eqToHom (prodPoint_ext ?_ h₂)⟩⟩
  refine (congrArg (ofFunctorMap (coyonedaEquiv.symm v)).obj h₁).trans (Eq.trans ?_ hP.symm)
  exact Sigma.ext rfl (heq_of_eq ((congrArg (· ≫ v) hφ).trans hu))

omit [CharZero k] [Algebra.FormallySmooth k H] in
/-- Pairs with a chain of the level come from the cover. -/
private theorem mem_range_timesFunctorPair {T : CommAlgCat.{u} k ⥤ Type u}
    {P : ((ofFunctor T).prod (framedChains k H 1)).obj} (h : lineLevel ρ N P.snd) :
    P ∈ Set.range (timesFunctorPair T (framedLevelι ρ N)).obj := by
  obtain ⟨⟨R, t⟩, y, i, hi⟩ := P
  obtain rfl : (framedChains k H 1).p.obj y = R := ClassicalPrestack.FiberProductPoint.base_eq
    (⟨⟨R, t⟩, y, i, hi⟩ : ClassicalPrestack.FiberProductPoint (ofFunctor T).toFinal _)
  exact ⟨⟨⟨y, h⟩, t⟩, prodPoint_ext rfl rfl⟩

variable {W : Crystals (framedChains k H 1)} {W₀ : Crystals (schemePrestack (ρ.latticeAmbient N k))}
  {K₀ : Crystals (schemePrestack (Q ⨯ ρ.latticeAmbient N k))}
  {K : Crystals ((schemePrestack Q).prod (framedChains k H 1))}
  (hK : ZeroOver {x : ((schemePrestack Q).prod (framedChains k H 1)).obj |
    (framedToLoops k H 1).obj x.snd ∈ offLevel ρ N} K)
  (e : Nonempty ((crystalPullback (timesFunctorPair ((Scheme.schemePoints (.of k)).obj Q)
    (framedLevelι ρ N))).obj K ≅
      (crystalPullback (timesFunctorPoint Q (framedLinePoint ρ N)).functor).obj K₀))

include hK e

/-- Over the jets the crystal is the translate. -/
private theorem nonempty_iso_translate
    (hW : ZeroOver {x | (framedToLoops k H 1).obj x ∈ offLevel ρ N} W)
    (iW : Nonempty ((crystalPullback (framedLevelι ρ N)).obj W ≅
      (crystalPullback (framedLinePoint ρ N).functor).obj W₀))
    (iK : Nonempty ((crystalPullback (schemeMap (familyMap ρ v))).obj K₀ ≅
      (crystalPullback (schemeMap (ρ.ambientAction N))).obj W₀)) :
    Nonempty ((crystalPullback (timesMap (ofFunctorMap (coyonedaEquiv.symm v))
      (framedChains k H 1))).obj K ≅
        (crystalPullback ((jetFamily k H N).translate 1)).obj W) := by
  have hp := isLocusCover_timesFunctorPair (coyoneda.obj (op (CommAlgCat.of k
    (JetAlgebra k H (2 * N))))) (isLocusCover_lines (ρ := ρ) (N := N))
  refine Kashiwara.nonempty_iso_of_bijective_map (crystalPullback (timesFunctorPair _
    (framedLevelι ρ N))) (fun X => hp.bijective_crystalPullback_map ?_ X)
      (fun X => hp.bijective_crystalPullback_map ?_ X) ?_
  · exact zeroOver_crystalPullback (O' := {x : ((ofFunctor (coyoneda.obj (op (CommAlgCat.of k
      (JetAlgebra k H (2 * N)))))).prod (framedChains k H 1)).obj |
        (framedToLoops k H 1).obj x.snd ∈ offLevel ρ N}) (fun _ hx => hx) hK
  · refine zeroOver_crystalPullback (fun x hx => ?_) hW
    refine obj_mem_avoiding (((jetFamily k H N).translate 1).comp (framedToLoops k H 1))
      (fun f h => ofLevel_of_hom f h) fun b f hb h => ?_
    exact hx _ ((framedToLoops k H 1).map f.snd) (b.base_eq ▸ hb)
      (lineLevel_iff.1 (lineLevel_of_translate (lineLevel_iff.2 h)))
  · exact (nonempty_iso_of_squares e iK iW
      (crystalPullback_square (timesFunctorPair_comp_timesMap _ _ (coyonedaEquiv.symm v)))
      (crystalPullback_square (jetLinePoint_comp v).symm)
      (crystalPullback_square moveLines_comp_framedLinePoint.symm)
      (crystalPullback_square moveLines_comp_framedLevelι)).some

omit [Algebra.FormallySmooth k H] in
/-- The crystal vanishes at the points that no pair with a jet reaches. -/
private theorem zeroOver_avoiding_timesMap [IsImmersion v.left] (hK₀ : ZeroOver (avoiding _
      {x | pointRange x ⊆ Set.range (familyMap ρ v).left}) K₀) :
    ZeroOver (avoiding _ {x | ∃ z, Nonempty ((timesMap (ofFunctorMap (coyonedaEquiv.symm v))
      (framedChains k H 1)).obj z ⟶ x)}) K := by
  obtain ⟨e⟩ := e
  have h := (zeroOver_crystalPullback (fun _ hz => familyPoint_mem_avoiding v hz) hK₀).of_iso e.symm
  have hcut := (cutOut_ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ N 0
    1).preimage ((prodSnd (schemePrestack Q) (framedChains k H 1)).comp (framedToLoops k H 1))
  refine zeroOver_of_cutOut hcut mem_avoiding_of_hom (fun y hy => ?_) fun y hy => hK y hy.2
  exact zeroOver_pullback_iff.1 h y ⟨hy.1, mem_range_timesFunctorPair (lineLevel_iff.2 hy.2)⟩

end Family

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k H] {ρ : MatrixRealisation k H} {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H)
  (P : BorelTorus k H X)

include hH P in
/-- **The average over an immersed family of jets.** A crystal `K₀` that is the moved `W₀` over the
jets and zero elsewhere, with the universal arrow to `S₀`, gives one for `W` and `S` on the affine
Grassmannian. -/
theorem exists_averagedFamily {N : ℕ} {Q : Over (Spec (.of k))}
    (v : ((Scheme.schemePoints (CommRingCat.of k)).obj Q).obj
      (CommAlgCat.of k (JetAlgebra k H (2 * N)))) [IsImmersion v.left]
    {W S : Crystals (framedChains k H 1)} {W₀ S₀ : Crystals (schemePrestack (ρ.latticeAmbient N k))}
    {K₀ : Crystals (schemePrestack (Q ⨯ ρ.latticeAmbient N k))}
    (hW : ZeroOver {x | (framedToLoops k H 1).obj x ∈ offLevel ρ N} W)
    (iW : Nonempty ((crystalPullback (framedLevelι ρ N)).obj W ≅
      (crystalPullback (framedLinePoint ρ N).functor).obj W₀))
    (hS : ZeroOver {x | (framedToLoops k H 1).obj x ∈ offLevel ρ N} S)
    (iS : Nonempty ((crystalPullback (framedLevelι ρ N)).obj S ≅
      (crystalPullback (framedLinePoint ρ N).functor).obj S₀))
    (hS₀ : ZeroOver {x | pointRange x ⊆ (latticeLocus ρ N N).compl} S₀)
    (hK₀ : ZeroOver {x | pointRange x ⊆
      (prod.snd : Q ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹ᵁ (latticeLocus ρ N N).compl} K₀)
    (hK : ZeroOver (avoiding _ {x | pointRange x ⊆ Set.range
      (prod.lift (familyParameter ρ (JetAlgebra k H (2 * N)) N ≫ v) (ρ.ambientProjection N _) :
        _ ⟶ Q ⨯ ρ.latticeAmbient N k).left}) K₀)
    (iK : Nonempty ((crystalPullback (schemeMap (prod.lift
        (familyParameter ρ (JetAlgebra k H (2 * N)) N ≫ v) (ρ.ambientProjection N _)))).obj K₀ ≅
      (crystalPullback (schemeMap (ρ.ambientAction N))).obj W₀))
    {η₀ : K₀ ⟶ (crystalPullback (schemeMap prod.snd)).obj S₀}
    (hη₀ : (crystalPullback _).IsUniversalArrowTo η₀) :
    ∃ K : Crystals ((schemePrestack Q).prod (framedChains k H 1)),
      Nonempty ((crystalPullback (timesMap (ofFunctorMap (coyonedaEquiv.symm v))
          (framedChains k H 1))).obj K ≅
        (crystalPullback ((LoopFamily.ofLoop (ArcGroup.toLoopGroup k H _
          (jetArc (AlgHom.id k _)))).translate 1)).obj W) ∧
      ZeroOver (avoiding _ {x | ∃ z, Nonempty ((timesMap (ofFunctorMap (coyonedaEquiv.symm v))
        (framedChains k H 1)).obj z ⟶ x)}) K ∧
      ∃ η : K ⟶ (crystalPullback (prodSnd _ _)).obj S,
        (crystalPullback (prodSnd _ _)).IsUniversalArrowTo η := by
  obtain ⟨K, hKL, e⟩ := (isLocusCover_timesFunctorPair ((Scheme.schemePoints (.of k)).obj Q)
    (isLocusCover_lines (ρ := ρ) (N := N))).exists_crystalPullback_iso
      ((crystalPullback (timesFunctorPoint Q (framedLinePoint ρ N)).functor).obj K₀)
  refine ⟨K, nonempty_iso_translate v hKL e hW iW iK, zeroOver_avoiding_timesMap v hKL e hK, ?_⟩
  refine exists_isUniversalArrowTo_prodSnd Q isLocusCover_lines (isLocusCover_framedLinePoint hH P)
    hKL hS (fun y hy => hK₀ y ?_) hS₀ e iS hη₀
  rintro _ ⟨t, rfl⟩
  exact hy ⟨t, rfl⟩

end SatakeTheory.MainEquivalence

end
