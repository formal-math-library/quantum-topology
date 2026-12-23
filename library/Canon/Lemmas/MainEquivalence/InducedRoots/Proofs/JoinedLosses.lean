import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedParts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedTurns
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.TurnDegrees
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PushedFibreProducts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PushedUnits
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedClasses
import Canon.Lemmas.SatakeTheory.DeRhamLine.ConstantSheaves

/-!
# Kernels of a join on the chains that lose a given degree

Let `M → G` be an integral map of reductive groups, such as the inclusion of a Levi subgroup, and
let two colours act in turn. For each of them let kernels for `G` and `M` agree, up to a class of
the point, on the chains for `M` that lose a given degree along the line of a character of `M`. If
the kernel for `M` vanishes at the other chains, and the one for `G` at the chains for `M` that lose
more, then the kernels of the join agree on the chains that lose the sum of the degrees.

## Main results

* `MainEquivalence.isSeenAtFields_rootedCurveFibre`: chains on the curve are seen at fields.
* `MainEquivalence.pullbackClass_losesDegree_join`: the kernels of a join.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke SatakeTheory SatakeTheory.ModuleFibre
  SatakeTheory.Tori SatakeTheory.MainEquivalence LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst fiberProductSnd
  restrictPointsι restrictPointsLift)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable SheafClasses pullbackClass toPoint)

namespace MainEquivalence

/-- Classes that agree on a part, up to a class of the point, do so on every prestack over it. -/
theorem pullbackClass_comp_mul {k : Type u} [Field k] [CharZero k]
    {Q V V' W W' U : ClassicalPrestack k} {Ξ : Q.toBasedCategory ⥤ᵇ V'.toBasedCategory}
    {J : V'.toBasedCategory ⥤ᵇ V.toBasedCategory} {F : V.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {F' : V'.toBasedCategory ⥤ᵇ W'.toBasedCategory} {J' : W'.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (α : J.comp F ⟶ F'.comp J') {s : Q.toBasedCategory ⥤ᵇ U.toBasedCategory}
    {t : U.toBasedCategory ⥤ᵇ W'.toBasedCategory} (hs : s.comp t = Ξ.comp F')
    {f : SheafClasses W.deRham} {g : SheafClasses W'.deRham} {ν : SheafClasses (Prestack.point k)}
    (h : pullbackClass (deRhamMap (t.comp J')) f * pullbackClass (toPoint _) ν =
      pullbackClass (deRhamMap t) g) :
    pullbackClass (deRhamMap (Ξ.comp J)) (pullbackClass (deRhamMap F) f) *
        pullbackClass (toPoint _) ν =
      pullbackClass (deRhamMap Ξ) (pullbackClass (deRhamMap F') g) := by
  have hν : pullbackClass (deRhamMap s) (pullbackClass (toPoint _) ν) =
      pullbackClass (toPoint _) ν :=
    (Prestack.pullbackClass_pullbackClass _ _ _).trans
      (congrArg (pullbackClass · ν) (DeRhamLine.comp_toPoint _))
  have h₁ := congrArg (pullbackClass (deRhamMap s)) h
  rw [map_mul, hν, ← pullbackClass_deRhamMap_comp, ← pullbackClass_deRhamMap_comp, hs,
    pullbackClass_deRhamMap_comp Ξ] at h₁
  rw [← h₁, ← pullbackClass_deRhamMap_comp]
  have β : (Ξ.comp J).comp F ⟶ s.comp (t.comp J') :=
    BasedCategory.whiskerLeft Ξ α ≫ eqToHom (congrArg (BasedFunctor.comp · J') hs.symm)
  exact congrArg (· * _) (DFunLike.congr_fun (pullbackClass_eq_of_natTrans β) f)

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  (hφ : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)

include i hφ hH₁ hH₂

/-- **Chains on the curve are seen at fields**, for a line bundle that is induced up to roots. -/
theorem isSeenAtFields_rootedCurveFibre (ρ : ModuleOperation.{u + 1}) :
    IsSeenAtFields (rootedCurveFibre L ρ) :=
  have h := (isEmbeddedPart_of_isPointEquivalence (isPointEquivalence_twistedFibre
    (StackLine.Iso.refl (L.tensor (R.tensor R))) ρ)).comp
      (isEmbeddedPart_toCurveLifts_toLastPart i hφ hH₁ hH₂ ρ)
  .of_bijective_map h.1 (isSeenAtFields_curveLifts_toLastPart i hH₁ hH₂ ρ) h.2

variable {n r t s : ℕ} {q : Fin (n + r + 1 + 1) → Fin (t + 1)} {hq : Function.Surjective q}
  {e : Fin (t + 1) → Fin s} {W : FDComod.{u, u} k H₁} (hW : Module.finrank k W = 1) {d₁ d₂ : ℤ}
  (hb : IsUniversallyLeftAdjointable (deRhamMap (joinOfPair L q hq e)))
  (hb₂ : IsUniversallyLeftAdjointable (deRhamMap (joinOfPair L₂ q hq e)))
  {f₁ : SheafClasses (labelsActionFibre L₂ (e ∘ q ∘ leftLabel n r)).deRham}
  {f₂ : SheafClasses (labelsActionFibre L₂ (e ∘ q ∘ rightLabel n r)).deRham}
  {f : SheafClasses (labelsActionFibre L₂ e).deRham}
  (hf : IsPushedClass (deRhamMap (joinOfPair L₂ q hq e))
    (pullbackClass (deRhamMap (firstOfPair L₂ q hq e)) f₁ *
      pullbackClass (deRhamMap (laterOfPair L₂ q hq e)) f₂) f)
  {g₁ : SheafClasses (labelsActionFibre L (e ∘ q ∘ leftLabel n r)).deRham}
  {g₂ : SheafClasses (labelsActionFibre L (e ∘ q ∘ rightLabel n r)).deRham}
  {g : SheafClasses (labelsActionFibre L e).deRham}
  (hg : IsPushedClass (deRhamMap (joinOfPair L q hq e))
    (pullbackClass (deRhamMap (firstOfPair L q hq e)) g₁ *
      pullbackClass (deRhamMap (laterOfPair L q hq e)) g₂) g)
  (hf₁ : ∀ z, IsField ((labelsActionFibre L _).p.obj z) → ∀ d, d₁ < d → losesDegree L _ W d z →
    VanishesAt f₁ ((inducedFibre i _).obj z))
  (hf₂ : ∀ z, IsField ((labelsActionFibre L _).p.obj z) → ∀ d, d₂ < d → losesDegree L _ W d z →
    VanishesAt f₂ ((inducedFibre i _).obj z))
  (hg₁ : ∀ z, IsField ((labelsActionFibre L _).p.obj z) → ∀ d ≠ d₁, losesDegree L _ W d z →
    VanishesAt g₁ z)
  (hs : ∀ b ∈ pointsOff (toCurveLifts i (toJoinAction (pairJoin q hq) e)),
    IsField ((curveLifts i (toJoinAction (pairJoin q hq) e)).p.obj b) → ∀ z,
      (b.snd ≅ (twistedFibre (StackLine.Iso.refl _) _).obj
        ((losesDegreeι L e W (d₁ + d₂)).obj z)) →
        VanishesAt (pullbackClass (deRhamMap (firstOfPair L₂ q hq e)) f₁ *
          pullbackClass (deRhamMap (laterOfPair L₂ q hq e)) f₂) b.fst)
  {ν₁ ν₂ : SheafClasses (Prestack.point k)} (hν : IsUnit (ν₁ * ν₂))
  (h₁ : pullbackClass (deRhamMap ((losesDegreeι L _ W d₁).comp (inducedFibre i _))) f₁ *
    pullbackClass (toPoint _) ν₁ = pullbackClass (deRhamMap (losesDegreeι L _ W d₁)) g₁)
  (h₂ : pullbackClass (deRhamMap ((losesDegreeι L _ W d₂).comp (inducedFibre i _))) f₂ *
    pullbackClass (toPoint _) ν₂ = pullbackClass (deRhamMap (losesDegreeι L _ W d₂)) g₂)

include hW hb hb₂ hf hg hf₁ hf₂ hg₁ hs hν h₁ h₂

/-- **The kernels of a join agree** on the chains that lose the sum of the degrees, if those of the
two colours agree on the chains that lose the degrees. -/
theorem pullbackClass_losesDegree_join :
    pullbackClass (deRhamMap ((losesDegreeι L e W (d₁ + d₂)).comp (inducedFibre i _))) f *
        pullbackClass (toPoint _) (ν₁ * ν₂) =
      pullbackClass (deRhamMap (losesDegreeι L e W (d₁ + d₂))) g := by
  let F := joinOfPair L q hq e
  let T := losesDegreeι L e W (d₁ + d₂)
  let Ξ := fiberProductFst F T
  have hT : IsEmbeddedPart T := isEmbeddedPart_of_cutOut (cutOut_losesDegree L e hW _)
  have hΞ : IsEmbeddedPart Ξ := hT.of_square
    (isPointEquivalence_pairLift_whiskerRight F T (q := BasedFunctor.id _) fun _ _ =>
      Function.bijective_id)
  have hP : IsSeenAtFields (fiberProduct F T) :=
    .of_bijective_map hΞ.1 (isSeenAtFields_rootedCurveFibre i hφ hH₁ hH₂ _) hΞ.2
  have A := (isPushedClass_inducedPart i hφ hH₁ hH₂ rfl hb₂ hT hf hs).mul_isUnit
    (hν.map (pullbackClass (toPoint _)))
  have B := IsPushedClass.of_fiberProduct (F := F) (G := T) (BasedFunctor.id _) hb
    (IsPointEquivalence.isPointwiseEquivalence
      ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 _, IsHomLift.id rfl⟩⟩) hg
  rw [mul_comm]
  refine IsPushedClass.unique A ((congrArg (IsPushedClass _ · _) ?_).mpr B)
  let S : Fin 2 → Set (fiberProduct F T).obj :=
    ![{x | losesDegree L _ W d₁ ((firstOfPair L q hq e).obj (Ξ.obj x))},
      {x | losesDegree L _ W d₂ ((laterOfPair L q hq e).obj (Ξ.obj x))}]
  have hS : ∀ j {a b : (fiberProduct F T).obj}, (a ⟶ b) → a ∈ S j → b ∈ S j :=
    Fin.forall_fin_two.2 ⟨fun f => losesDegree.of_hom L _ W d₁
      ((firstOfPair L q hq e).map (Ξ.map f)), fun f => losesDegree.of_hom L _ W d₂
        ((laterOfPair L q hq e).map (Ξ.map f))⟩
  let κ := restrictPointsι (fiberProduct F T) (fun x => ∀ j, x ∈ S j) fun f h j => hS j f (h j)
  have hκ : IsEmbeddedPart κ := isEmbeddedPart_of_cutOut (cutOut_forall hS (O := ![_, _])
    (Fin.forall_fin_two.2 ⟨(cutOut_losesDegree L _ hW d₁).preimage (Ξ.comp (firstOfPair L q hq e)),
      (cutOut_losesDegree L _ hW d₂).preimage (Ξ.comp (laterOfPair L q hq e))⟩))
  obtain ⟨α⟩ := nonempty_firstOfPair_inducedFibre i q hq e
  let β := (inducedTransport i (secondOfPair q hq e)).inv
  have hfst {x : (fiberProduct F T).obj} (hx : IsField ((fiberProduct F T).p.obj x)) :
      IsField ((labelsActionFibre L _).p.obj ((firstOfPair L q hq e).obj (Ξ.obj x))) :=
    ((Ξ.comp (firstOfPair L q hq e)).w_obj x).symm ▸ hx
  have hoff {x : (fiberProduct F T).obj} (hx : x ∈ pointsOff κ)
      (hx' : IsField ((fiberProduct F T).p.obj x)) : ∃ a b : ℤ, a + b = d₁ + d₂ ∧ a ≠ d₁ ∧
        losesDegree L _ W a ((firstOfPair L q hq e).obj (Ξ.obj x)) ∧
          losesDegree L _ W b ((laterOfPair L q hq e).obj (Ξ.obj x)) := by
    obtain ⟨a, b, ha, hb, h⟩ := exists_losesDegree_pair L q hq e hW (z := Ξ.obj x)
      ((Ξ.w_obj x).symm ▸ hx')
    have hab := h _ (losesDegree.of_hom L e W _ x.iso.inv x.snd.property)
    refine ⟨a, b, hab.symm, ?_, ha, hb⟩
    rintro rfl
    obtain rfl : b = d₂ := by linarith
    exact (hx ⟨x, Fin.forall_fin_two.2 ⟨ha, hb⟩⟩ hx').false (𝟙 x)
  refine hκ.eq_of_pullbackClass_eq hP (fun x hx hx' => ?_) (fun x hx hx' => ?_) ?_
  · obtain ⟨a, b, hab, hne, ha, hb⟩ := hoff hx hx'
    rw [mul_comm]
    refine VanishesAt.mul ((vanishesAt_pullbackClass_iff _).2 ?_) _
    obtain h | h := hne.lt_or_gt
    · have h₂ : IsField ((labelsActionFibre L _).p.obj ((laterOfPair L q hq e).obj (Ξ.obj x))) :=
        ((Ξ.comp (laterOfPair L q hq e)).w_obj x).symm ▸ hx'
      have h : VanishesAt f₂ ((laterOfPair L₂ q hq e).obj ((inducedFibre i _).obj (Ξ.obj x))) :=
        (hf₂ _ h₂ b (by linarith) hb).of_hom (β.toNatTrans.app (Ξ.obj x))
      rw [mul_comm]
      exact VanishesAt.mul ((vanishesAt_pullbackClass_iff (laterOfPair L₂ q hq e)).2 h) _
    · have h : VanishesAt f₁ ((firstOfPair L₂ q hq e).obj ((inducedFibre i _).obj (Ξ.obj x))) :=
        (hf₁ _ (hfst hx') a h ha).of_hom (α.toNatTrans.app (Ξ.obj x))
      exact VanishesAt.mul ((vanishesAt_pullbackClass_iff (firstOfPair L₂ q hq e)).2 h) _
  · obtain ⟨a, b, -, hne, ha, -⟩ := hoff hx hx'
    exact (vanishesAt_pullbackClass_iff _).2 (VanishesAt.mul ((vanishesAt_pullbackClass_iff _).2
      (hg₁ _ (hfst hx') a hne ha)) _)
  · have hν' : pullbackClass (deRhamMap κ) (pullbackClass (deRhamMap (fiberProductSnd F T))
        (pullbackClass (toPoint _) (ν₁ * ν₂))) =
          pullbackClass (toPoint _) ν₁ * pullbackClass (toPoint _) ν₂ := by
      rw [Prestack.pullbackClass_pullbackClass, Prestack.pullbackClass_pullbackClass,
        DeRhamLine.comp_toPoint, map_mul]
    have h₁' := pullbackClass_comp_mul α (Ξ := κ.comp Ξ) (s := restrictPointsLift
      ((κ.comp Ξ).comp (firstOfPair L q hq e)) fun x => x.property 0) rfl h₁
    have h₂' := pullbackClass_comp_mul β (Ξ := κ.comp Ξ) (s := restrictPointsLift
      ((κ.comp Ξ).comp (laterOfPair L q hq e)) fun x => x.property 1) rfl h₂
    rw [map_mul, hν', ← pullbackClass_deRhamMap_comp, ← pullbackClass_deRhamMap_comp, map_mul,
      map_mul]
    refine Eq.trans ?_ (congrArg₂ (· * ·) h₁' h₂')
    exact (mul_comm _ _).trans (mul_mul_mul_comm _ _ _ _)

end MainEquivalence

end
