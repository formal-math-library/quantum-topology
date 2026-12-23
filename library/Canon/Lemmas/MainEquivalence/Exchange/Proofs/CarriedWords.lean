import Canon.Lemmas.MainEquivalence.Action.KernelParts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.VanishingCrystals
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.IntegralDegrees
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelWord
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PointColours
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordColours

/-!
# Words change the degrees of a carrier by weights

The left adjoint of a Langlands functor takes a sheaf on local systems to a half-twisted crystal,
carried by bundles with reductions to the Borel subgroup of some degrees. Its products with a colour
of several labels are carried by bundles whose degrees differ by weights of the labels. So are its
products with a word of labels.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.isLocalizing_isCarriedOver`: carriers and colimits.
* `SatakeTheory.MainEquivalence.isCarriedOver_colours`: products with a colour.
* `SatakeTheory.MainEquivalence.isCarriedOver_word`: products with a word.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial SSet DerivedGeometry MonoidalCategory
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral ClassicalLanglands
  SatakeTheory.CoarseFunctor SatakeTheory.Tori _root_.MainEquivalence
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

section Localizing

variable {k : Type u} [Field k] [CharZero k] {B : ClassicalPrestack k} {L : StackLine B}
  {Y : Prestack k} {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh Y}
  {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_halfTwisted L)}

/-- The sheaves that a left adjoint takes to crystals carried by given points form a localizing
subcategory. -/
theorem isLocalizing_isCarriedOver (hc : SSet.PreservesSmallColimits.{u} c)
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh Y) c)
    {U : ObjectProperty B.obj} (hU : ∀ {a b : B.obj}, (a ⟶ b) → U a → U b) :
    ObjectProperty.IsLocalizing.{u} (C := StableHomotopy (isStableCategory_qcoh Y))
      fun K => IsCarriedOver U (e.obj K) := by
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (isCocomplete_halfTwisted L)
  have := isStableUnderShift_vanishingHalfTwisted L hU
  have := Triangulated.isLocalizing_leftOrthogonal.{u} (vanishingHalfTwisted L U)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh Y) hc
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) e := adj.leftAdjoint_preservesColimits.1
  convert (vanishingHalfTwisted L U).leftOrthogonal.isLocalizing_inverseImage e using 1
  exact funext fun K => propext ⟨fun h Z f hZ => h Z hZ f, fun h Z hZ f => h f hZ⟩

end Localizing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) (hL : IsDetLine L)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c) {D D' : Set (Module.Dual ℤ Λ)}

include hG hGd hdual hη hS hL hc hc' adj

/-- **Products with a colour** change the degrees of a carrier by weights of the
representations. -/
theorem isCarriedOver_colours {m : ℕ} {V : Labels.{u} m → FDComod.{u, u} k Hd}
    {v : Labels.{u} m → SheafClasses BG}
    (hv : ∀ i, IsRepresentationClass η (degreeZero (V i)) (v i))
    {N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))}
    {E : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (hE : IsColour (universalMap X BG) v N (hoObj E))
    (hD : ∀ d ∈ D, ∀ d' : Module.Dual ℤ Λ,
      (∀ (l : Module.Dual ℤ Λ →+ ℤ) (w : Labels.{u} m → ℤ), (∀ i, HasWeightsLE
        ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (w i) (V i).toComod) →
          l d ≤ l d' + ∑ i, w i) → d' ∈ D')
    {M : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hM : IsCarriedOver (ofBorelDegree P.toBorelTorus D) (e.obj M)) :
    IsCarriedOver (ofBorelDegree P.toBorelTorus D')
      (e.obj ((hoTensor (sheafClass E)).obj M)) := by
  let 𝒬 : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG))) :=
    fun K => IsCarriedOver (ofBorelDegree P.toBorelTorus D') (e.obj K)
  let 𝒬' : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG))) :=
    fun K => 𝒬 ((hoTensor (sheafClass M.as.as)).obj K)
  have : 𝒬.IsLocalizing.{u} := isLocalizing_isCarriedOver hc adj
    fun f ⟨E₀, d, hd, hE₀, hP, ⟨i⟩⟩ => ⟨E₀, d, hd, hE₀, hP, ⟨i ≫ f⟩⟩
  have : 𝒬'.IsLocalizing.{u} := isLocalizing_inverseImage_tensorClass 𝒬 _
  obtain ⟨j⟩ := nonempty_tensorClass_comm M.as.as E
  refine 𝒬.prop_of_iso j (hE.prop_of_oneLabel (P := fun c c' => ∃ (N : StableHomotopy
    (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 0)))) (E : _),
      IsColour (universalMap X BG) (fun _ : Labels.{u} 0 => c) N (hoObj E) ∧ sheafClass E = c')
    (fun c N E _ hE => ⟨N, E, hE, rfl⟩) 𝒬' fun c hc₁ K hK => ?_)
  choose N₁ E₁ hE₁ hc₁ using hc₁
  obtain ⟨j⟩ := nonempty_tensorClass_comm K M.as.as
  refine 𝒬.prop_of_iso j ?_
  -- the factors, one after another
  have key (s : Finset (Labels.{u} m)) : IsCarriedOver (ofBorelDegree P.toBorelTorus
      {d' | ∃ d ∈ D, ∀ (l : Module.Dual ℤ Λ →+ ℤ) (w : Labels.{u} m → ℤ), (∀ i ∈ s, HasWeightsLE
        ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (w i) (V i).toComod) →
          l d ≤ l d' + ∑ i ∈ s, w i})
      (e.obj ((hoTensor (∏ i ∈ s, sheafClass (E₁ i))).obj M)) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨i⟩ := nonempty_tensorClass_one_iso (Y := localSystems X BG)
      rw [Finset.prod_empty]
      exact (hM.of_iso (e.mapIso (i.app M).symm)).mono
        (ofBorelDegree_mono fun d hd => ⟨d, hd, fun l w _ => by simp⟩)
    | insert i s hi ih =>
      obtain ⟨j⟩ := nonempty_tensorClass_mul_iso (∏ i ∈ s, sheafClass (E₁ i)) (sheafClass (E₁ i))
      rw [Finset.prod_insert hi, mul_comm]
      refine (isCarriedOver_colour hG hGd hdual hη hS hL hc hc' adj (hv i) (hE₁ i) ?_ ih).of_iso
        (e.mapIso (j.app _))
      rintro d ⟨d₀, hd₀, hd⟩ d' hd'
      refine ⟨d₀, hd₀, fun l w hw => ?_⟩
      rw [Finset.sum_insert hi]
      have h₁ := hd l w fun j hj => hw j (Finset.mem_insert_of_mem hj)
      have h₂ := hd' l (w i) (hw i (Finset.mem_insert_self _ _))
      omega
  rw [hK, ← funext hc₁]
  exact (key Finset.univ).mono (ofBorelDegree_mono fun d' ⟨d, hd, h⟩ =>
    hD d hd d' fun l w hw => h l w fun i _ => hw i)

/-- **Products with a word** change the degrees of a carrier by weights of its labels. -/
theorem isCarriedOver_word {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱]
    [MonoidalCategory 𝒱] {V : 𝒱 ⥤ sheafColours BG} (a : LabelWord x 𝒱) {U : FDComod.{u, u} k Hd}
    (hU : IsRepresentationClass η (degreeZero U) (toSkeleton (V.obj a.labels.1)))
    {W : Fin a.length → FDComod.{u, u} k Hd}
    (hW : ∀ j, IsRepresentationClass η (degreeZero (W j)) (toSkeleton (V.obj (a.labels.2 j))))
    (hD : ∀ d ∈ D, ∀ d' : Module.Dual ℤ Λ,
      (∀ (l : Module.Dual ℤ Λ →+ ℤ) (u : ℤ) (w : Fin a.length → ℤ),
        HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) u U.toComod →
        (∀ j, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (w j)
          (W j).toComod) → l d ≤ l d' + (u + ∑ j, w j)) → d' ∈ D')
    {M : sheafColours (localSystems X BG)}
    (hM : IsCarriedOver (ofBorelDegree P.toBorelTorus D) (e.obj ((ofSheafColours _).obj M))) :
    IsCarriedOver (ofBorelDegree P.toBorelTorus D')
      (e.obj ((ofSheafColours _).obj (a.sheaf V ⊗ M))) := by
  -- the word is a colour with one more label
  obtain ⟨N, E, hE, ⟨i⟩⟩ := exists_isColour_labelWords x V (𝟭 𝒱) a.labels a.crystal
  let ε : Option (ULift.{u} (Fin a.length)) ≃ Labels.{u} a.length :=
    (Equiv.optionCongr Equiv.ulift).trans ((finSuccEquiv _).symm.trans Equiv.ulift.symm)
  obtain ⟨N', h⟩ := hE.exists_tensor_value (c := toSkeleton (V.obj a.labels.1)) x ε
  rw [lift_comp_universalMap] at h
  -- products in the two homotopy categories
  obtain ⟨b, hb⟩ := exists_sheafClass_eq (toSkeleton (a.sheaf V))
  obtain ⟨m, hm⟩ := exists_sheafClass_eq (toSkeleton M)
  obtain ⟨t, ht⟩ := exists_sheafClass_eq (toSkeleton (a.sheaf V ⊗ M))
  obtain ⟨j⟩ := nonempty_ofSheafColours_iso hb.symm
  obtain ⟨j₁⟩ := nonempty_ofSheafColours_iso hm.symm
  obtain ⟨j₂⟩ := nonempty_ofSheafColours_iso ht.symm
  obtain ⟨j₃⟩ := Tori.nonempty_tensorClass_obj_iso (a := m) (c := sheafClass b) (x := t)
    (by rw [ht, hm, hb, mul_comm]; exact Skeleton.toSkeleton_tensorObj _ _)
  have h₁ : ∀ o : Option (ULift.{u} (Fin a.length)), IsRepresentationClass η
      (degreeZero (o.elim U fun i => W i.down))
        (o.elim (toSkeleton (V.obj a.labels.1)) fun j => toSkeleton (V.obj (a.labels.2 j.down))) :=
    Option.forall.2 ⟨hU, fun j => hW j.down⟩
  refine (isCarriedOver_colours hG hGd hdual hη hS hL hc hc' adj
    (V := fun i => (ε.symm i).elim U fun i => W i.down) (fun i => h₁ (ε.symm i))
    ((exists_isUniversalArrowTo_iff (Iso.refl _) (i.symm ≪≫ j)).1 h)
    (fun d hd d' h => hD d hd d' fun l u w hu hw => ?_) hM).of_iso
      (e.mapIso ((hoTensor _).mapIso j₁ ≪≫ j₃ ≪≫ j₂.symm))
  have h₂ : ∀ o : Option (ULift.{u} (Fin a.length)),
      HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus)
        (o.elim u fun i => w i.down) (o.elim U fun i => W i.down).toComod :=
    Option.forall.2 ⟨hu, fun j => hw j.down⟩
  refine (h l (fun i => (ε.symm i).elim u fun i => w i.down) fun i => h₂ _).trans_eq ?_
  rw [ε.symm.sum_comp fun i => i.elim u fun i => w i.down, Fintype.sum_option]
  exact congrArg (fun t => l d' + (u + t)) (Equiv.ulift.sum_comp w)

end SatakeTheory.MainEquivalence

end
