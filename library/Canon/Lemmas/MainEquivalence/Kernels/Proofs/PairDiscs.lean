import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDiscChains
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.JointDiscs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairChains
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalTransport
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CrystalClasses

/-!
# The classes of two colours that act in turn

Two Hecke colours act on the module, one after the other.  A chain of the three bundles has discs
over the join of the colours, and each colour acts by a chain of two bundles with its own discs.
The class of a half-twisted sheaf over both colours at one of them, on the discs of the join, is
the class of its image over this colour alone, on the discs of the chain by which it acts.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsDiscFamily`: the discs of a family of chains.
* `SatakeTheory.MainEquivalence.pullbackClass_keptMember`: operations that keep one member of a tuple.
* `SatakeTheory.MainEquivalence.pullbackClass_firstOfPair`: the first colour.
* `SatakeTheory.MainEquivalence.pullbackClass_laterOfPair`: the second colour.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass pullbackClass_pullbackClass)
open SatakeTheory.LocalHecke

namespace SatakeTheory.MainEquivalence

section Member

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {i : Fin Y.index.card} {c : Fin Z.index.card}

include hH in
/-- The class at the end of a universal arrow with one input, on the chains over the operation. -/
theorem pullbackClass_outputIdentity (hc : ∀ c', c = c')
    (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c ↔ a = i)
    {x y : TwistedHo k H X} {θ : x ⟶ y} (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ)
    (hx : (twistedIndex k H X).obj x = Y) (hy : (twistedIndex k H X).obj y = Z) :
    pullbackClass (deRhamMap (localTransport hL (toOutputIdentity c f)))
        (pullbackClass (chainsIso hL (colourIdentity Z c)).hom (crystalClass hL hy c)) =
      pullbackClass (deRhamMap (localTransport hL (toInputIdentity ((h i).2 rfl))))
        (pullbackClass (chainsIso hL (colourIdentity Y i)).hom (crystalClass hL hx i)) := by
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves (X := X) hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have ho : IsBijectivePart (toOutputPosition f c) :=
    isBijectivePart_pushHom (σ := ComposableArrows.mk₁ f) fun p q hp hq =>
      ((h p).1 hp).trans ((h q).1 hq).symm
  have e := (pullbackClass_crystalClass hL hH hA hc (n := 1) (input := fun _ => i)
    (Subsingleton.strictMono _) (fun a => (h a).trans ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩)
      ho hθ hx hy).trans (Fin.prod_univ_one _)
  have key {σ : FactorisationOperation.{u + 1}} (o : (⟨Y, Z, f, c⟩ : FactorisationOperation) ⟶ σ)
      (s) : pullbackClass (deRhamMap (localTransport hL o)) (pullbackClass (chainsIso hL σ).hom s) =
        pullbackClass (chainsIso hL _).hom (pullbackClass (pointTransport hL o) s) := by
    rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, chainsIso_pointTransport]
  exact (key _ _).trans ((congrArg _ e).trans (key _ _).symm)

end Member

section Families

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {Z : ClassicalPrestack k}
  {ρ : Operation toFinPtd.{u + 1}} {κ κ' : ColourOperation.{u + 1}}

/-- **The discs of a family of chains** along a map to an operation of colours. -/
abbrev IsDiscFamily (t : ρ ⟶ κ.whole)
    (Ψ : Z.toBasedCategory ⥤ᵇ (chainPrestack χ hχ hG ρ).toBasedCategory)
    (K : Z.toBasedCategory ⥤ᵇ
      (localFibre hL (ColourOperation.toFactorisation.obj κ)).toBasedCategory) : Prop :=
  NatOver (hfac := existsUnique_factor_of_leftFibrations hG) t Ψ
    (K.comp (Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) κ))

/-- They exist. -/
theorem exists_isDiscFamily (t : ρ ⟶ κ.whole)
    (Ψ : Z.toBasedCategory ⥤ᵇ (chainPrestack χ hχ hG ρ).toBasedCategory) :
    ∃ K, IsDiscFamily hG hL t Ψ K := by
  obtain ⟨K, hK⟩ := Hecke.exists_colourLift (hR := exists_isHomLift_of_leftFibrations hL)
    (hR' := existsUnique_factor_of_leftFibrations hL) (τ := κ)
    (Ψ.comp (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) t))
  exact ⟨K, ((NatOver.transport Ψ t).comp hK.symm).congr (Category.comp_id _)⟩

/-- The disc of the colour of a chain by which it acts. -/
theorem isDiscFamily_actionDisc {n s : ℕ} {e : Fin (n + 1) → Fin s}
    (V : Z.toBasedCategory ⥤ᵇ (labelsActionFibre L e).toBasedCategory) :
    IsDiscFamily hG hL (κ := labelsColour.{u} n s) (toColourPart.{u} e)
      (V.comp (chainInclusion hG _)) (V.comp (actionDisc hG hL e)) :=
  ((NatOver.transport (V.comp (chainInclusion hG _)) (toColourPart.{u} e)).comp
    ((natOver_labelsDiscChain hG hL n s).precomp (V.comp (labelsChainColour hG e)))).congr
      (Category.comp_id _)

variable {hG hL} [CharZero k]

/-- Classes on discs along a composite are those on discs along its first map. -/
theorem pullbackClass_of_isDiscFamily {t : ρ ⟶ κ.whole} {t' : ρ ⟶ κ'.whole}
    {Ψ : Z.toBasedCategory ⥤ᵇ (chainPrestack χ hχ hG ρ).toBasedCategory} {K K'}
    (h : IsDiscFamily hG hL t Ψ K) (h' : IsDiscFamily hG hL t' Ψ K') (g : κ ⟶ κ')
    (e : t ≫ (KeptOperation.toWhole algebraEmbedding).map g = t') (c) :
    pullbackClass (deRhamMap K') c = pullbackClass (deRhamMap K) (pullbackClass
      (deRhamMap (localTransport hL (ColourOperation.toFactorisation.map g))) c) := by
  rw [pullbackClass_pullbackClass, ← deRhamMap_comp]
  exact (((NatOver.transport (hfac := existsUnique_factor_of_leftFibrations hL) K _).factor
    (NatOver.of_colourChains (h.factor h' e)) (Category.comp_id _)).pullbackClass_eq c).symm

end Families

section Input

variable {Y : FactorisationOperad.{u + 1}} {s : ℕ}

/-- A member of a tuple, beside a module. -/
abbrev besideMember (s : ℕ) (i : Fin Y.index.card) : ColourOperation.{u + 1} :=
  ⟨ModuleFibre.withModule Y s, ModuleFibre.withModule Y s, 𝟙 _, i⟩

/-- An operation on a tuple beside a module has its members as inputs. -/
def toBesideMember {Z : HeckeActionOperad.{u + 1}} (f : ModuleFibre.withModule Y s ⟶ Z)
    {c : Fin Z.points.index.card} {i : Fin Y.index.card}
    (h : InfinityCat.positionMap FactorisationOperad.toFinPtd f.points i = some c) :
    (⟨_, _, f, c⟩ : ColourOperation.{u + 1}) ⟶ besideMember s i :=
  (⟨𝟙 _, f, (Category.id_comp _).trans (Category.id_comp _),
    (algebraEmbedding.map_eq_some f _ c).2 ⟨i, rfl, h⟩⟩ :
      (⟨_, _, f, c⟩ : ColourOperation.{u + 1}).whole ⟶ (besideMember s i).whole)

/-- An operation to a colour beside a module has this colour as output. -/
def toLabelsColour {m : ℕ} (f : ModuleFibre.withModule Y s ⟶ besideLabels.{u} m s) :
    (⟨_, _, f, (0 : Fin 1)⟩ : ColourOperation.{u + 1}) ⟶ labelsColour.{u} m s :=
  (⟨f, 𝟙 _, (congrArg (f ≫ ·) (Category.comp_id _)).trans (Category.comp_id _),
    congrFun (positionMap_id (π := toFinPtd) _) _⟩ :
      (⟨_, _, f, (0 : Fin 1)⟩ : ColourOperation.{u + 1}).whole ⟶ (labelsColour.{u} m s).whole)

end Input

section Pair

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)]

/-- **The class of the one member of a tuple that an operation keeps**, on discs. -/
theorem pullbackClass_keptMember (hH : HopfAlgebra.IsReductive k H)
    {Y : FactorisationOperad.{u + 1}} {m s : ℕ}
    {f : ModuleFibre.withModule Y s ⟶ besideLabels.{u} m s} {i : Fin Y.index.card}
    (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f.points a = some (0 : Fin 1) ↔
      a = i) {Z : ClassicalPrestack k} {ρ : Operation toFinPtd.{u + 1}}
    {Ψ : Z.toBasedCategory ⥤ᵇ (chainPrestack χ hχ hG ρ).toBasedCategory}
    (t : ρ ⟶ (⟨_, _, f, (0 : Fin 1)⟩ : ColourOperation.{u + 1}).whole)
    {D : Z.toBasedCategory ⥤ᵇ (labelsDisc hL m).toBasedCategory}
    (hD : IsDiscFamily hG hL (κ := labelsColour.{u} m s)
      (t ≫ (KeptOperation.toWhole algebraEmbedding).map (toLabelsColour f)) Ψ D)
    {M : Z.toBasedCategory ⥤ᵇ (localFibre hL (colourIdentity Y i)).toBasedCategory}
    (hM : IsDiscFamily hG hL (κ := besideMember s i)
      (t ≫ (KeptOperation.toWhole algebraEmbedding).map (toBesideMember f ((h i).2 rfl))) Ψ M)
    {x y : TwistedHo k H X} {θ : x ⟶ y}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian f.points θ)
    (hx : (twistedIndex k H X).obj x = Y)
    (hy : (twistedIndex k H X).obj y = (heckeObject m).points) :
    pullbackClass (deRhamMap D)
        (pullbackClass (chainsIso hL (colourIdentity (heckeObject m).points (0 : Fin 1))).hom
          (crystalClass hL hy (0 : Fin 1))) =
      pullbackClass (deRhamMap M)
        (pullbackClass (chainsIso hL (colourIdentity Y i)).hom (crystalClass hL hx i)) := by
  obtain ⟨K, hK⟩ := exists_isDiscFamily hG hL t Ψ
  refine (pullbackClass_of_isDiscFamily hK hD (toLabelsColour f) rfl _).trans (Eq.trans
    (congrArg _ ?_)
      (pullbackClass_of_isDiscFamily hK hM (toBesideMember f ((h i).2 rfl)) rfl _).symm)
  exact pullbackClass_outputIdentity hL hH (f := f.points)
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) h hθ hx hy

variable {n r t s : ℕ} {q : Fin (n + r + 1 + 1) → Fin (t + 1)} {hq : Function.Surjective q}
  {e : Fin (t + 1) → Fin s}
  (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd (pairJoin.{u} q hq) a =
    some (0 : Fin 1))
  {ψ : (pairFibre L q hq e).toBasedCategory ⥤ᵇ (joinDisc hL (pairJoin q hq)).toBasedCategory}
  (hψ : IsJointDisc hG hL (pairJoin q hq) e ψ) {x y : TwistedHo k H X} {θ : x ⟶ y}
  (hx : (twistedIndex k H X).obj x = (pairObject n r).points)

include hψ in
/-- **The class of the first colour** on the discs of the first two bundles. -/
theorem pullbackClass_firstOfPair (hH : HopfAlgebra.IsReductive k H)
    (hθ : (twistedIndex k H X).IsStronglyCocartesian (keepFirst n r) θ)
    (hy : (twistedIndex k H X).obj y = (heckeObject n).points) :
    pullbackClass (deRhamMap (firstOfPair L q hq e)) (pullbackClass (deRhamMap (actionDisc hG hL _))
      (pullbackClass (chainsIso hL (colourIdentity (heckeObject n).points (0 : Fin 1))).hom
        (crystalClass hL hy (0 : Fin 1)))) =
    pullbackClass (deRhamMap (ψ.comp (localTransport hL (toInputIdentity (h (0 : Fin 2))))))
      (pullbackClass (chainsIso hL (colourIdentity (pairObject n r).points (0 : Fin 2))).hom
        (crystalClass hL hx (0 : Fin 2))) := by
  have hf : ∀ a : Fin 2, InfinityCat.positionMap FactorisationOperad.toFinPtd
      (joinBeside (keepFirst.{u + 1} n r) s).points a = some (0 : Fin 1) ↔ a = 0 :=
    Fin.forall_fin_two.2 ⟨iff_of_true rfl rfl, iff_of_false (fun h => nomatch h) (by decide)⟩
  -- the discs around the first colour, with the second one kept
  let t : ModuleOperation.toOperation.obj
      (mapOperation (actBeside.{u} r (e ∘ q ∘ leftLabel n r))) ⟶
        (besideMember (Y := (pairObject.{u + 1} n r).points) s (0 : Fin 2)).whole :=
    ⟨𝟙 _, actBeside r _, (Category.id_comp _).trans (Category.id_comp _), rfl⟩
  obtain ⟨M, hM⟩ := exists_isDiscFamily hG hL t (((firstAlone L q hq e).comp
    (rootedCurveTransport L (forgetKept r _))).comp (chainInclusion hG _))
  have hD := ((natOver_chainInclusion hG (toJoinAction (keepFirst n r) _)).precomp
    (firstAlone L q hq e)).comp (isDiscFamily_actionDisc hG hL (firstOfPair L q hq e))
  have hM₁ := ((natOver_chainInclusion hG (forgetKept r _)).precomp (firstAlone L q hq e)).comp hM
  have hM₂ := ((natOver_chainInclusion hG (keptOfPair q hq e)).comp (NatOver.of_hom
    (BasedCategory.whiskerRight (firstAloneHom L q hq e) (chainInclusion hG _))).symm).comp hM
  have e₁ := pullbackClass_keptMember hG hL hH (f := joinBeside (keepFirst n r) s)
    (i := (0 : Fin 2)) hf (actedJoin (keepFirst n r) _) (hD.congr ?_) (hM₁.congr ?_) hθ hx hy
  have e₂ := pullbackClass_of_isDiscFamily (hG := hG) hψ hM₂
    (toBesideMember (joinBeside (pairJoin q hq) s) (h (0 : Fin 2))) ?_
  · exact (Tori.pullbackClass_deRhamMap_comp _ _ _).symm.trans (e₁.trans ((e₂ _).trans
      (Tori.pullbackClass_deRhamMap_comp _ _ _).symm))
  · exact Operation.Hom.ext (congrArg (· ≫ _) (Category.comp_id _)).symm
      ((congrArg (actBeside r _ ≫ ·) (Category.id_comp _)).trans (actBeside_comp q hq e)).symm
  · exact Operation.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact Operation.Hom.ext rfl (actBeside_comp_forget r _)

include hψ in
/-- **The class of the second colour** on the discs of the last two bundles. -/
theorem pullbackClass_laterOfPair (hH : HopfAlgebra.IsReductive k H)
    (hθ : (twistedIndex k H X).IsStronglyCocartesian (Hom.points (actFirstMap n r)) θ)
    (hy : (twistedIndex k H X).obj y = (heckeObject r).points) :
    pullbackClass (deRhamMap (laterOfPair L q hq e)) (pullbackClass (deRhamMap (actionDisc hG hL _))
      (pullbackClass (chainsIso hL (colourIdentity (heckeObject r).points (0 : Fin 1))).hom
        (crystalClass hL hy (0 : Fin 1)))) =
    pullbackClass (deRhamMap (ψ.comp (localTransport hL (toInputIdentity (h (1 : Fin 2))))))
      (pullbackClass (chainsIso hL (colourIdentity (pairObject n r).points (1 : Fin 2))).hom
        (crystalClass hL hx (1 : Fin 2))) := by
  have hf : ∀ a : Fin 2, InfinityCat.positionMap FactorisationOperad.toFinPtd
      (actBeside.{u} r (e ∘ q ∘ leftLabel n r)).points a = some (0 : Fin 1) ↔ a = 1 :=
    Fin.forall_fin_two.2 ⟨iff_of_false (fun h => nomatch h) (by decide), iff_of_true rfl rfl⟩
  let t : ModuleOperation.toOperation.obj (jointAction (pairJoin.{u} q hq) e) ⟶
      (⟨_, _, actBeside.{u} r (e ∘ q ∘ leftLabel n r), (0 : Fin 1)⟩ :
        ColourOperation.{u + 1}).whole :=
    ⟨𝟙 _, colourAction r (e ∘ q ∘ rightLabel n r), (Category.id_comp _).trans
      (actBeside_comp q hq e), rfl⟩
  obtain ⟨M, hM⟩ := exists_isDiscFamily hG hL (t ≫ (KeptOperation.toWhole algebraEmbedding).map
    (toBesideMember _ ((hf 1).2 rfl))) (chainInclusion hG (jointAction (pairJoin q hq) e))
  have hD := (natOver_chainInclusion hG (secondOfPair q hq e)).comp
    (isDiscFamily_actionDisc hG hL (laterOfPair L q hq e))
  have e₁ := pullbackClass_keptMember hG hL hH (f := actBeside r (e ∘ q ∘ leftLabel n r))
    (i := (1 : Fin 2)) hf t (hD.congr ?_) hM hθ hx hy
  have e₂ := pullbackClass_of_isDiscFamily hψ hM (toBesideMember (joinBeside (pairJoin q hq) s)
    (h (1 : Fin 2))) ?_
  · exact (Tori.pullbackClass_deRhamMap_comp _ _ _).symm.trans (e₁.trans ((e₂ _).trans
      (Tori.pullbackClass_deRhamMap_comp _ _ _).symm))
  · exact Operation.Hom.ext rfl (actBeside_comp q hq e).symm
  · exact Operation.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

end Pair

end SatakeTheory.MainEquivalence

end
