import Canon.Lemmas.MainEquivalence.ParabolicComodules.InnerParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TwistClasses
import Canon.MainEquivalence.ParabolicLevel

/-!
# Characters of a parabolic subgroup and of its Levi subgroup

A character `g` of a parabolic subgroup comes from its Levi subgroup. So do the sheaves of its
powers on the classifying stacks.

## Main results

* `SatakeTheory.MainEquivalence.hasWeight_character_zpow`: the weights of the powers of `g`.
* `SatakeTheory.MainEquivalence.pullbackClass_toLevi_eq`: their sheaves come from the Levi subgroup.
* `SatakeTheory.MainEquivalence.pullbackClass_ofLevi_eq`: their restrictions to the Levi subgroup.
-/

universe u

open CategoryTheory HopfAlgebra DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori _root_.MainEquivalence
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H Λ A B : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- Weights of the powers of a character. -/
theorem hasWeight_character_zpow {ι : A →ₐc[k] B} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
    {g : GroupLike k A} {w : ℤ} (hw : ζ (ι g.1) = AddMonoidAlgebra.single w 1) (n : ℤ) :
    HasWeight ζ (n * w) (characterComodule (ι (g ^ n : GroupLike k A).1)
      ((g ^ n : GroupLike k A).2.map ι)) := by
  let F : GroupLike k A →* (AddMonoidAlgebra k ℤ)ˣ :=
    (Units.map ((ζ.comp ι : A →ₐc[k] AddMonoidAlgebra k ℤ) : A →* AddMonoidAlgebra k ℤ)).comp
      (GroupLike.toUnits k)
  have h : F g = (AddMonoidAlgebra.of k ℤ).toHomUnits (.ofAdd w) := Units.ext hw
  have h' : ζ (ι (g ^ n : GroupLike k A).1) = AddMonoidAlgebra.single (n * w) 1 :=
    congrArg Units.val ((map_zpow F g n).trans ((congrArg (· ^ n) h).trans
      (map_zpow _ _ n).symm))
  exact fun v => congrArg (v ⊗ₜ[k] ·) h'

variable [CharZero k]

/-- **The class of a character** under an induced map. -/
theorem isRepresentationClass_character_pullback [Algebra.FiniteType k B] {Z Z' : Prestack k}
    {ηZ : classifyingPoints k A ⟶ Z.obj} {ηZ' : classifyingPoints k B ⟶ Z'.obj}
    (hη : IsClassifyingStack k B ηZ') {f : A →ₐc[k] B} {F : Z' ⟶ Z}
    (hF : IsInducedClassifyingMap f ηZ' ηZ F) {a : A} {ha : IsGroupLikeElem k a} {b : B}
    (h : f a = b) (hb : IsGroupLikeElem k b) {c : SheafClasses Z}
    (hc : IsRepresentationClass ηZ (degreeZero (characterComodule a ha)) c) :
    IsRepresentationClass ηZ' (degreeZero (characterComodule b hb)) (pullbackClass F c) := by
  let i : LanglandsSpectral.restrictRep f (characterComodule a ha) ≅ characterComodule b hb :=
    FDComod.isoOfLinearEquiv (LinearEquiv.refl k k) (LinearMap.ext fun c =>
      (congrArg ((c : k) ⊗ₜ[k] ·) h.symm).trans
        (LinearMap.congr_fun (LinearMap.rTensor_id ..) _).symm)
  exact isRepresentationClass_of_iso hη ⟨Comod.ofHom i.hom.1 i.hom.2, Comod.ofHom i.inv.1 i.inv.2,
    Comod.hom_ext (congrArg FDComod.Hom.toLinearMap i.hom_inv_id),
    Comod.hom_ext (congrArg FDComod.Hom.toLinearMap i.inv_hom_id)⟩
      (isRepresentationClass_restrictRep hF hc)

variable [Algebra.FiniteType k A] {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ}
  {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
  (hD : IsLeviDatum φ l π ι ρ ζ) {BG BM BL : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} (D : ParabolicStack π ι ρ η ηM)
  {g : GroupLike k A} {r : D.stack ⟶ BL}
  (hr : IsInducedClassifyingMap (groupLikeHom g⁻¹) D.toStack ηL r) {n : ℤ}
  {hn : IsGroupLikeElem k (AddMonoidAlgebra.single n (1 : k))} {c : SheafClasses BL}
  (hc : IsRepresentationClass ηL (degreeZero (characterComodule _ hn)) c) {c' : SheafClasses BM}
  (hc' : IsRepresentationClass ηM (degreeZero (characterComodule (ι (g ^ (-n) : GroupLike k A).1)
    ((g ^ (-n) : GroupLike k A).2.map ι))) c')

include hr hc

/-- The sheaf of a power of a character. -/
theorem isRepresentationClass_pullback_zpow : IsRepresentationClass D.toStack (degreeZero
    (characterComodule (g ^ (-n) : GroupLike k A).1 (g ^ (-n) : GroupLike k A).2))
      (pullbackClass r c) :=
  isRepresentationClass_character_pullback D.isClassifyingStack hr
    ((groupLikeHom_single g⁻¹ n).trans (congrArg _ (inv_zpow' g n))) _ hc

include hc'

include hD in
/-- **Characters of a parabolic subgroup** come from the Levi subgroup. -/
theorem pullbackClass_toLevi_eq : pullbackClass D.toLevi c' = pullbackClass r c := by
  refine IsRepresentationClass.unique D.isClassifyingStack
    (isRepresentationClass_character_pullback D.isClassifyingStack D.isInduced_toLevi ?_ _ hc')
      (isRepresentationClass_pullback_zpow D hr hc)
  obtain ⟨f, hf⟩ := hD.surjective (g ^ (-n) : GroupLike k A).1
  rw [← hf]
  exact hD.apply_of_isGroupLikeElem (hf ▸ (g ^ (-n) : GroupLike k A).2)

include hηM in
/-- The restriction of a character to the Levi subgroup. -/
theorem pullbackClass_ofLevi_eq [Algebra.FiniteType k B] :
    pullbackClass (D.ofLevi ≫ r) c = c' := by
  rw [← pullbackClass_pullbackClass]
  exact (isRepresentationClass_character_pullback hηM D.isInduced_ofLevi rfl _
    (isRepresentationClass_pullback_zpow D hr hc)).unique hηM hc'

end SatakeTheory.MainEquivalence

end
