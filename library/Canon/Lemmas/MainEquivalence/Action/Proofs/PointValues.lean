import Canon.Lemmas.MainEquivalence.Action.Proofs.DualColours
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ActionLaws
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.RestrictedFunctors

/-!
# Functors with labels at a point of the curve

A functor with labels takes the action of a colour along the curve to the tensor product with its
restriction to local systems with a point of the curve.  So at one point it takes the action of the
colour to the tensor product with its value there, as functors.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.nonempty_hoActionAtPoint_comp_iso`
* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.nonempty_comp_hoActionAtPoint_iso`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral SatakeTheory.MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}

section Actions

variable {m : ℕ} {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG (Labels.{u} m))} (hc : IsLabelledFunctor hS hG c c₁)
  (hI : IsIdentityOnTuples S) [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (hb : IsColourValue hS hG b) {T₀} (hT₀ : (qcohMonoidal hm
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham).IsTensorProduct T₀)
  {N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
  {e : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (he : e ≫ (halfTwistedProd L _).ι = lift (halfTwistedProd L _).ι (SSet.const
    ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} m))).app _ N)) ≫ T₀)
  {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
  {a : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} m))} (ha : IsSheafAction hS hG O a)

include hH hc hI hb hT₀ he ha

/-- Functors with labels take the action of a colour, followed by the tensor product with a crystal
on the tuples of points, to tensor products with both restrictions. -/
theorem IsLabelledFunctor.nonempty_action_tensor_iso :
    Nonempty ((hoHalfTwistedFst L _ ⋙ StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) a) ⋙ StableHomotopy.map _
          (isStableCategory_halfTwistedProd L _) e ⋙ StableHomotopy.map _
            (isStableCategory_qcoh _) c₁ ≅
      StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c ⋙
        (sheafPullback (forgetTuple X BG _) ⋙
          Tori.tensorClass (pullbackClass (restrictToTuple X BG _) (sheafClass O))) ⋙
            Tori.tensorClass (pullbackClass (prod.snd _ _) (sheafClass N))) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hC := isStableCategory_halfTwisted L
  have hD := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))
  obtain ⟨O', hO'⟩ := exists_sheafClass_eq
    (pullbackClass (spreadProj X BG _) (sheafClass N) * sheafClass O)
  obtain ⟨a', ha'⟩ := exists_isSheafAction hS hG hL hA O'
  obtain ⟨i₁⟩ := hb.nonempty_iso_action_tensor hH hI hT₀ he hO' ha
  obtain ⟨i₂⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := hD)
    (hb.areNaturallyEquivalent_action hL hA ha')
  obtain ⟨i₃⟩ := hc.nonempty_action_comp_iso ha'
  obtain ⟨i₄⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := isStableCategory_qcoh _)
    hc.halfTwistedFst_comp
  obtain ⟨i₅⟩ := Tori.nonempty_tensorClass_mul_iso
    (pullbackClass (restrictToTuple X BG (Labels.{u} m)) (sheafClass O))
    (pullbackClass (prod.snd (localSystems X BG) (tuplesDeRham X (Labels.{u} m))) (sheafClass N))
  rw [hO', map_mul, pullbackClass_pullbackClass, Tori.restrictToTuple_comp_spreadProj,
    mul_comm] at i₃
  let F := hoHalfTwistedFst L (pointsStack X (Labels.{u} m))
  let C := StableHomotopy.map hC (isStableCategory_qcoh _) c
  let C₁ := StableHomotopy.map hD (isStableCategory_qcoh _) c₁
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (i₁.symm ≪≫
      eqToIso (StableHomotopy.map₂_obj b O') ≪≫ i₂ ≪≫ eqToIso (StableHomotopy.map_comp
        (hD := hD) _ a')) C₁ ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F i₃ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso (StableHomotopy.map_comp
      (hD := hD) _ c₁).symm ≪≫ i₄ ≪≫ eqToIso (StableHomotopy.map_comp
        (hD := isStableCategory_qcoh _) c _)) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft C (Functor.isoWhiskerLeft
      (sheafPullback (forgetTuple X BG (Labels.{u} m))) i₅.symm ≪≫ (Functor.associator _ _ _).symm)⟩

end Actions

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {η : classifyingPoints k Hd ⟶ BG.obj} {hS : IsSatakeMap P Pd η S}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG (Labels.{u} 0))} (hc : IsLabelledFunctor hS.1 hG c c₁)
  (hb : IsColourValue hS.1 hG b) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
  (hz : deRhamMap (withConstant x (squareRootGerbe L)) ≫ Tori.tuplePart (squareRootGerbe L) _ =
    toPoint _ ≫ z) {s : localSystems X BG ⟶ localSystemsWithTuples X BG (Labels.{u} 0)}
  (hs : s ≫ forgetTuple X BG _ = 𝟙 _) (hs' : s ≫ prod.snd _ _ = toPoint _ ≫ z)

include hH hc hb hz hs hs'

/-- **Functors with labels at a point of the curve**: they take the action of a colour at the point
to the tensor product with its value there. -/
theorem IsLabelledFunctor.nonempty_hoActionAtPoint_comp_iso
    (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (hoActionAtPoint b x O ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c ≅
      StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c ⋙
        Tori.tensorClass (pullbackClass (s ≫ restrictToTuple X BG _) (sheafClass O))) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hC := isStableCategory_halfTwisted L
  have hD := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0))
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct (qcohMonoidal hm
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)
  -- the skyscraper sheaf
  have hz₁ := isUniversallyLeftAdjointable_toTuples X z
  obtain ⟨N, θ, hθ⟩ := exists_universalSheaf (hm := hm) hz₁ (𝟙_ _)
  obtain ⟨e, he⟩ := exists_tensorCrystal L hT₀ N
  obtain ⟨-, -, ⟨i⟩⟩ := full_faithful_skyscraper L hz hT₀ hθ he
  have hY : prod.lift (forgetTuple X BG (Labels.{u} 0)) (prod.snd _ _) = 𝟙 _ :=
    prod.hom_ext ((prod.lift_fst _ _).trans (Category.id_comp _).symm)
      ((prod.lift_snd _ _).trans (Category.id_comp _).symm)
  have : IsIso (prod.lift (forgetTuple X BG (Labels.{u} 0)) (prod.snd _ _)) := by
    rw [hY]
    exact IsIso.id _
  obtain ⟨hj, hj', ⟨j⟩⟩ := full_faithful_tensorClass this hs hs' hz₁
    (leftFibrations_toTuples X z) hθ
  -- the structure sheaf
  obtain ⟨O₁, h₁⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X BG (Labels.{u} 0)))
  obtain ⟨a₁, ha₁⟩ := exists_isSheafAction hS.1 hG hL hA O₁
  obtain ⟨i₁⟩ := nonempty_action_iso_id hH
    (fun e _ hO N => isAction_of_sheafClass_eq_one hG hL hH hS hA e N hO) h₁ ha₁
  obtain ⟨i₂⟩ := hc.nonempty_action_tensor_iso hH hS.2.1 hb hT₀ he ha₁
  rw [h₁, map_one] at i₂
  obtain ⟨i₃⟩ := Tori.nonempty_tensorClass_one_iso
    (Y := localSystemsWithTuples X BG (Labels.{u} 0))
  -- the colour
  obtain ⟨a, ha⟩ := exists_isSheafAction hS.1 hG hL hA O
  obtain ⟨i₄⟩ := hc.nonempty_action_tensor_iso hH hS.2.1 hb hT₀ he ha
  obtain ⟨i₅⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := hD)
    (hb.areNaturallyEquivalent_action hL hA ha)
  obtain ⟨i₆⟩ := Tori.nonempty_tensorClass_comp_sheafPullback_iso s
    (pullbackClass (restrictToTuple X BG _) (sheafClass O))
  let F := hoHalfTwistedFst L (pointsStack X (Labels.{u} 0))
  let A := StableHomotopy.map hD hD a
  let E := StableHomotopy.map hD hD e
  let C := StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c
  let C₁ := StableHomotopy.map hD (isStableCategory_qcoh _) c₁
  let R := StableHomotopy.map hD hC (atConstant L x)
  let q := sheafPullback (forgetTuple X BG (Labels.{u} 0))
  let hv : (F ⋙ A) ⋙ R ≅ StableHomotopy.map hC hC (actionAtPoint b x O) :=
    Functor.isoWhiskerRight (eqToIso (StableHomotopy.map_comp (hD := hD) _ a).symm ≪≫ i₅.symm) R ≪≫
      eqToIso (StableHomotopy.map_comp (hD := hD) _ (atConstant L x)).symm
  obtain ⟨l⟩ := Functor.nonempty_iso_of_skyscraper (e := C) (e₁ := C₁)
    (@Functor.FullyFaithful.ofFullyFaithful _ _ _ _ _ hj hj') j i hv
    (Functor.isoWhiskerRight (F.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft F i₁.symm) (E ⋙ C₁) ≪≫
      i₂ ≪≫ Functor.isoWhiskerLeft C (Functor.isoWhiskerRight (Functor.isoWhiskerLeft q i₃ ≪≫
        q.rightUnitor) _)) i₄
  have hq : q ⋙ sheafPullback s = 𝟭 _ := by
    rw [← sheafPullback_comp, hs, sheafPullback_id]
  rw [pullbackClass_pullbackClass] at i₆
  exact ⟨l.symm ≪≫ Functor.isoWhiskerLeft C (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft q i₆ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso hq) _ ≪≫ Functor.leftUnitor _)⟩

/-- **Left adjoints at a point of the curve**: they take the tensor product with the value of a
dualisable colour at the point to the action of the colour. -/
theorem IsLabelledFunctor.nonempty_comp_hoActionAtPoint_iso (V A : sheafColours BG)
    [ExactPairing V A] {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) (toSkeleton V))
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
    (adj : e ⊣ StableHomotopy.map _ _ c) :
    Nonempty (e ⋙ hoActionAtPoint b x O ≅
      Tori.tensorClass (pullbackClass (s ≫ restrictToTuple X BG _) (sheafClass O)) ⋙ e) := by
  obtain ⟨O', hO'⟩ := exists_sheafClass_eq
    (pullbackClass (Tori.entryValue X BG (⟨0⟩ : Labels.{u} 0)) (toSkeleton A))
  obtain ⟨i⟩ := hc.nonempty_hoActionAtPoint_comp_iso hH (hS := hS) hb hz hs hs' O'
  obtain ⟨adj₁⟩ := nonempty_actionAtPoint_adjunction hH (hS := hS) hb x V A hO hO'
  let F := colourPullback (Tori.entryValue X BG (⟨0⟩ : Labels.{u} 0))
  let F' := colourPullback (s ≫ restrictToTuple X BG (Labels.{u} 0))
  let _ : ExactPairing (F.obj V) (F.obj A) := Functor.Monoidal.mapExactPairing F V A
  let _ : ExactPairing (F'.obj (F.obj V)) (F'.obj (F.obj A)) :=
    Functor.Monoidal.mapExactPairing F' _ _
  obtain ⟨adj₂⟩ := nonempty_adjunction_tensorClass (F'.obj (F.obj V)) (F'.obj (F.obj A))
  rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback,
    Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback, ← hO, ← hO'] at adj₂
  exact ⟨((adj.comp adj₁).ofNatIsoRight i).leftAdjointUniq (adj₂.comp adj)⟩

end SatakeTheory.CoarseFunctor

end
