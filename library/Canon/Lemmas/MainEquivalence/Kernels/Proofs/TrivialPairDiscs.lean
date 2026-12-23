import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairDiscs
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingTransport
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.IdleLocus

/-!
# Trivial discs of pairs of colours

Two colours act in turn.  The disc of one of them in the chain of both is trivial when its disc in
the chain by which it acts alone is.

## Main results

* `SatakeTheory.MainEquivalence.mem_agreeing_firstOfPair`: for the first colour.
* `SatakeTheory.MainEquivalence.mem_agreeing_laterOfPair`: for the second colour.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel
open SatakeTheory.LocalHecke

namespace SatakeTheory.MainEquivalence

section Families

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))} {Z : ClassicalPrestack k}
  {ρ : Operation toFinPtd.{u + 1}} {κ κ' : ColourOperation.{u + 1}}

/-- Discs along a composite are the transports of those along its first map. -/
theorem natOver_of_isDiscFamily {t : ρ ⟶ κ.whole} {t' : ρ ⟶ κ'.whole}
    {Ψ : Z.toBasedCategory ⥤ᵇ (chainPrestack χ hχ hG ρ).toBasedCategory} {K K'}
    (h : IsDiscFamily hG hL t Ψ K) (h' : IsDiscFamily hG hL t' Ψ K') (g : κ ⟶ κ')
    (e : t ≫ (KeptOperation.toWhole algebraEmbedding).map g = t') :
    NatOver (hfac := existsUnique_factor_of_leftFibrations hL) (𝟙 _)
      (K.comp (localTransport hL (ColourOperation.toFactorisation.map g))) K' :=
  (NatOver.transport (hfac := existsUnique_factor_of_leftFibrations hL) K _).factor
    (NatOver.of_colourChains (h.factor h' e)) (Category.comp_id _)

end Families

section Pair

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}

/-- Discs along a composite are trivial when those along its first map are. -/
theorem mem_agreeing_iff_of_isDiscFamily {Z : ClassicalPrestack k}
    {ρ : Operation toFinPtd.{u + 1}} {κ κ' : ColourOperation.{u + 1}} {t : ρ ⟶ κ.whole}
    {t' : ρ ⟶ κ'.whole}
    {Ψ : Z.toBasedCategory ⥤ᵇ (chainPrestack χ hχ hG ρ).toBasedCategory} {K K'}
    (h : IsDiscFamily hG hL t Ψ K) (h' : IsDiscFamily hG hL t' Ψ K') (g : κ ⟶ κ')
    (e : t ≫ (KeptOperation.toWhole algebraEmbedding).map g = t') {R} (z : Z.obj) :
    (localTransport hL (ColourOperation.toFactorisation.map g)).obj (K.obj z) ∈ agreeing hL R ↔
      K'.obj z ∈ agreeing hL R := by
  have hn := natOver_of_isDiscFamily h h' g e
  obtain ⟨α⟩ := hn.nonempty_hom
  obtain ⟨β⟩ := hn.symm.nonempty_hom
  exact ⟨mem_agreeing_of_hom hL (α.toNatTrans.app z), mem_agreeing_of_hom hL (β.toNatTrans.app z)⟩

/-- The disc of the one member of a tuple that an operation keeps is trivial when the disc of the
operation is. -/
theorem mem_agreeing_keptMember {Y : FactorisationOperad.{u + 1}} {m s : ℕ}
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
    {z : Z.obj} (hz : D.obj z ∈ agreeing hL Set.univ) : M.obj z ∈ agreeing hL Set.univ := by
  obtain ⟨K, hK⟩ := exists_isDiscFamily hG hL t Ψ
  exact (mem_agreeing_iff_of_isDiscFamily hK hM (toBesideMember f ((h i).2 rfl)) rfl z).1
    (transport_mem_agreeing hL _ (mem_agreeing_of_output hL (f := f.points) (s := (0 : Fin 1))
      (fun a => (h a).1)
        ((mem_agreeing_iff_of_isDiscFamily hK hD (toLabelsColour f) rfl z).2 hz)))

variable {n r t s : ℕ} {q : Fin (n + r + 1 + 1) → Fin (t + 1)} {hq : Function.Surjective q}
  {e : Fin (t + 1) → Fin s}
  (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd (pairJoin.{u} q hq) a =
    some (0 : Fin 1))
  {ψ : (pairFibre L q hq e).toBasedCategory ⥤ᵇ (joinDisc hL (pairJoin q hq)).toBasedCategory}
  (hψ : IsJointDisc hG hL (pairJoin q hq) e ψ) {z : (pairFibre L q hq e).obj}

include hψ

/-- **The disc of the first colour** is trivial when that of the first two bundles is. -/
theorem mem_agreeing_firstOfPair
    (hz : (actionDisc hG hL _).obj ((firstOfPair L q hq e).obj z) ∈ agreeing hL Set.univ) :
    (localTransport hL (toInputIdentity (h (0 : Fin 2)))).obj (ψ.obj z) ∈
      agreeing hL Set.univ := by
  have hf : ∀ a : Fin 2, InfinityCat.positionMap FactorisationOperad.toFinPtd
      (joinBeside (keepFirst.{u + 1} n r) s).points a = some (0 : Fin 1) ↔ a = 0 :=
    Fin.forall_fin_two.2 ⟨iff_of_true rfl rfl, iff_of_false (fun h => nomatch h) (by decide)⟩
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
  refine (mem_agreeing_iff_of_isDiscFamily (hG := hG) hψ hM₂
    (toBesideMember (joinBeside (pairJoin q hq) s) (h (0 : Fin 2))) ?_ z).2
      (mem_agreeing_keptMember (hG := hG) (f := joinBeside (keepFirst n r) s) (i := (0 : Fin 2)) hf
        (actedJoin (keepFirst n r) _) (hD.congr ?_) (hM₁.congr ?_) hz)
  · exact Operation.Hom.ext (congrArg (· ≫ _) (Category.comp_id _)).symm
      ((congrArg (actBeside r _ ≫ ·) (Category.id_comp _)).trans (actBeside_comp q hq e)).symm
  · exact Operation.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact Operation.Hom.ext rfl (actBeside_comp_forget r _)

/-- **The disc of the second colour** is trivial when that of the last two bundles is. -/
theorem mem_agreeing_laterOfPair
    (hz : (actionDisc hG hL _).obj ((laterOfPair L q hq e).obj z) ∈ agreeing hL Set.univ) :
    (localTransport hL (toInputIdentity (h (1 : Fin 2)))).obj (ψ.obj z) ∈
      agreeing hL Set.univ := by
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
  refine (mem_agreeing_iff_of_isDiscFamily hψ hM (toBesideMember (joinBeside (pairJoin q hq) s)
    (h (1 : Fin 2))) ?_ z).2 (mem_agreeing_keptMember (hG := hG)
      (f := actBeside r (e ∘ q ∘ leftLabel n r)) (i := (1 : Fin 2)) hf t (hD.congr ?_) hM hz)
  · exact Operation.Hom.ext rfl (actBeside_comp q hq e).symm
  · exact Operation.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

end Pair

end SatakeTheory.MainEquivalence

end
