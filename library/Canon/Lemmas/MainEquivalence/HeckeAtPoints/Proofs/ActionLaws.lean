import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ConstantPoints
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.PointFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialColour
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourActions

/-!
# Hecke functors at one point of the curve

Let a Satake map be given.  At a point of the curve, sheaves on the classifying stack of the dual
group act on half-twisted crystals on the stack of bundles.  Tensor products act in turn, the
structure sheaf acts trivially, and dual sheaves act by adjoint functors.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.exists_pointEmbedding`: actions at a point and over the curve.
* `SatakeTheory.MainEquivalence.nonempty_actionAtPoint_comp_iso`: tensor products act in turn.
* `SatakeTheory.MainEquivalence.nonempty_actionAtPoint_iso_id`: the structure sheaf acts trivially.
* `SatakeTheory.MainEquivalence.nonempty_actionAtPoint_adjunction`: duals act by adjoint functors.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsTheory LanglandsSpectral LanglandsStatement
  SatakeTheory.CoarseFunctor SSet
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS.1 hG b) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))

/-- The action of a colour at a point on the triangulated category of half-twisted crystals. -/
abbrev hoActionAtPoint (b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
    (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) :
    HoHalfTwisted L ⥤ HoHalfTwisted L :=
  StableHomotopy.map _ _ (actionAtPoint b x O)

include hH hb

/-- **Actions at a point and over the curve**: half-twisted crystals on the stack of bundles embed
into those on its product with the curve, so that the actions at the point become those over the
curve. -/
theorem exists_pointEmbedding :
    ∃ I : HoHalfTwisted L ⥤ HoHalfTwistedProd L (pointsStack X (Labels.{u} 0)),
      I.Full ∧ I.Faithful ∧ ∀ {O a}, IsSheafAction hS.1 hG O a →
        Nonempty (hoActionAtPoint b x O ⋙ I ≅ I ⋙ StableHomotopy.map _ _ a) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)
  obtain ⟨z, hz⟩ := exists_point_withConstant x
  obtain ⟨N, hN⟩ := exists_skyscraper L (hz _) hT₀
  obtain ⟨e, he⟩ := exists_tensorCrystal L hT₀ N
  obtain ⟨h₁, h₂, ⟨i⟩⟩ := hN e he
  refine ⟨_, h₁, h₂, fun {O a} ha => ?_⟩
  obtain ⟨O₁, h⟩ := exists_sheafClass_eq
    (pullbackClass (spreadProj X BG _) (sheafClass N) * sheafClass O)
  obtain ⟨i₁⟩ := hb.nonempty_iso_action_tensor hH hS.2.1 hT₀ he h ha
  obtain ⟨i₂⟩ := hb.nonempty_iso_tensor_action hH hS.2.1 hT₀ he h ha
    fun e _ hO N => isAction_of_sheafClass_eq_one hG hL hH hS hA e N hO
  have hC := isStableCategory_halfTwisted L
  have hD := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0))
  obtain ⟨i₃⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := hD)
    (hb.areNaturallyEquivalent_action hL hA ha)
  exact ⟨Functor.isoWhiskerRight (eqToIso (StableHomotopy.map_comp (hD := hD) _ _)) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫ Functor.isoWhiskerRight
      (i₃ ≪≫ eqToIso (StableHomotopy.map_comp (hD := hD) _ a)) _ ≪≫ i₁.symm ≪≫ i₂⟩

variable {O O' O'' : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}

/-- **Tensor products act in turn** at a point. -/
theorem nonempty_actionAtPoint_comp_iso (h : sheafClass O'' = sheafClass O * sheafClass O') :
    Nonempty (hoActionAtPoint b x O'' ≅ hoActionAtPoint b x O ⋙ hoActionAtPoint b x O') := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨I, _, _, hI⟩ := exists_pointEmbedding hH (hS := hS) hb x
  obtain ⟨a, ha⟩ := exists_isSheafAction hS.1 hG hL hA O
  obtain ⟨a', ha'⟩ := exists_isSheafAction hS.1 hG hL hA O'
  obtain ⟨a'', ha''⟩ := exists_isSheafAction hS.1 hG hL hA O''
  obtain ⟨i⟩ := hI ha
  obtain ⟨i'⟩ := hI ha'
  obtain ⟨i''⟩ := hI ha''
  obtain ⟨μ⟩ := nonempty_action_comp_iso hH h ha ha' ha''
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful I).whiskeringRight _).preimageIso
    (i'' ≪≫ Functor.isoWhiskerLeft I μ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight i.symm _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ i'.symm)⟩

/-- **The structure sheaf acts trivially** at a point. -/
theorem nonempty_actionAtPoint_iso_id (h : sheafClass O = 1) :
    Nonempty (hoActionAtPoint b x O ≅ 𝟭 _) := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨I, _, _, hI⟩ := exists_pointEmbedding hH (hS := hS) hb x
  obtain ⟨a, ha⟩ := exists_isSheafAction hS.1 hG hL hA O
  obtain ⟨i⟩ := hI ha
  obtain ⟨ε⟩ := nonempty_action_iso_id hH
    (fun e _ hO N => isAction_of_sheafClass_eq_one hG hL hH hS hA e N hO) h ha
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful I).whiskeringRight _).preimageIso
    (i ≪≫ Functor.isoWhiskerLeft I ε ≪≫ I.rightUnitor ≪≫ I.leftUnitor.symm)⟩

/-- **Duals act by adjoint functors** at a point. -/
theorem nonempty_actionAtPoint_adjunction (V A : sheafColours BG) [ExactPairing V A]
    (hV : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) (toSkeleton V))
    (hV' : sheafClass O' = pullbackClass (Tori.entryValue X BG ⟨0⟩) (toSkeleton A)) :
    Nonempty (hoActionAtPoint b x O ⊣ hoActionAtPoint b x O') := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨I, _, _, hI⟩ := exists_pointEmbedding hH (hS := hS) hb x
  obtain ⟨a, ha⟩ := exists_isSheafAction hS.1 hG hL hA O
  obtain ⟨a', ha'⟩ := exists_isSheafAction hS.1 hG hL hA O'
  obtain ⟨i⟩ := hI ha
  obtain ⟨i'⟩ := hI ha'
  obtain ⟨adj⟩ := nonempty_dualAdjunction hH
    (fun e _ hO N => isAction_of_sheafClass_eq_one hG hL hH hS hA e N hO) ⟨0⟩ V A hV hV' ha ha'
  exact ⟨adj.restrictFullyFaithful (.ofFullyFaithful I) (.ofFullyFaithful I) i.symm i'.symm⟩

end SatakeTheory.MainEquivalence

end
