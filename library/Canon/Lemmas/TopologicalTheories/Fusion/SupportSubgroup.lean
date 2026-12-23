/-
Central homomorphisms into pointed 2-categories restricted to their support.
-/
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.TopologicalTheories.Fusion.DegreePushHomomorphism
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.CountingPoint
import Canon.Lemmas.TopologicalTheories.Fusion.Transport.EndsPoints
import Canon.Lemmas.TopologicalTheories.Fusion.Transfer.LiftHomomorphism
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm

/-!
# Restriction of a central homomorphism to the subgroup it reaches

The degrees that a monoidal homomorphism into `2Vect_Γ^ω` reaches form a subgroup `S` when `Γ` is
finite. A central homomorphism into a monoidal 2-category equivalent to `2Vect_Γ^ω` therefore
lifts to a central homomorphism into `2Vect_S` with the restricted cocycle, reaches every
degree of `S` there, and keeps a counting point and dominance of images.

## Main results

* `FarTopology.Fusion.exists_basis_tgt`: an equivalence meets every summand of its target.
* `FarTopology.Fusion.exists_supportSubgroup`: the subgroup.
* `FarTopology.Fusion.exists_central_restrict`: the lift.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂ v

open CategoryTheory Bicategory HigherFusion GradedTwoVect FarTopology.Fusion.Transfer
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

/-- The 1-morphism of an equality of objects is an equivalence. -/
theorem isEquivalence_eqToHom' {A : Type u₁} [Bicategory.{w₁, v₁} A] {a b : A} (h : a = b) :
    Bicategory.IsEquivalence (eqToHom h) := by
  subst h
  exact Bicategory.isEquivalence_id a

variable {k : Type w} [Field k] {Γ : Type v}

/-- An equivalence of graded 2-vector spaces meets every summand of its target. -/
theorem exists_basis_tgt {X Y : GradedTwoVect k Γ} {f : X ⟶ Y}
    (hf : Bicategory.IsEquivalence f) (y : Y.ι) : ∃ b, f.tgt b = y := by
  obtain ⟨g, -, ⟨ε⟩⟩ := hf
  by_contra h
  push Not at h
  have hz : (𝟙 (idHom Y) : idHom Y ⟶ idHom Y).mat y y = 0 := by
    rw [← ε.inv_hom_id, comp_mat]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_contra hne
    exact h p.snd ((ε.hom.ends (right_ne_zero_of_mul hne)).2)
  rw [id_mat, if_pos rfl] at hz
  exact one_ne_zero hz

/-- Equivalent graded 2-vector spaces have the same degrees. -/
theorem exists_deg_eq_of_isEquivalence {X Y : GradedTwoVect k Γ} {f : X ⟶ Y}
    (hf : Bicategory.IsEquivalence f) (y : Y.ι) : ∃ x, X.deg x = Y.deg y := by
  obtain ⟨b, hb⟩ := exists_basis_tgt hf y
  exact ⟨f.src b, ((f.deg_tgt b).symm.trans (congrArg Y.deg hb))⟩

variable [Group Γ] [Finite Γ] {ω : (Fin 4 → Γ) → kˣ} (hω : IsNormalizedCocycle ω)
  {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}

/-- The degrees of the values of a monoidal homomorphism form a subgroup. -/
theorem exists_supportSubgroup (U : MonoidalHomomorphism MB (monoidal ω hω)) :
    ∃ S : Subgroup Γ, (∀ b x, (U.obj b).deg x ∈ S) ∧
      ∀ g ∈ S, ∃ b x, (U.obj b).deg x = g := by
  let T : Submonoid Γ :=
    { carrier := {g | ∃ b x, (U.obj b).deg x = g}
      one_mem' := by
        obtain ⟨y, hy⟩ := exists_deg_eq_of_isEquivalence
          (f := U.ι.inv) ⟨U.ι.hom, ⟨U.ι.counit.symm⟩, ⟨U.ι.unit.symm⟩⟩ ()
        exact ⟨_, y, hy⟩
      mul_mem' := by
        rintro g g' ⟨b, x, rfl⟩ ⟨b', x', rfl⟩
        obtain ⟨y, hy⟩ := exists_deg_eq_of_isEquivalence
          (f := U.χ.inv.app (b, b')) ⟨U.χ.hom.app (b, b'),
            ⟨⟨U.χ.counit.inv.as.app (b, b'), U.χ.counit.hom.as.app (b, b'),
              congrArg (fun m => m.as.app (b, b')) U.χ.counit.inv_hom_id,
              congrArg (fun m => m.as.app (b, b')) U.χ.counit.hom_inv_id⟩⟩,
            ⟨⟨U.χ.unit.inv.as.app (b, b'), U.χ.unit.hom.as.app (b, b'),
              congrArg (fun m => m.as.app (b, b')) U.χ.unit.inv_hom_id,
              congrArg (fun m => m.as.app (b, b')) U.χ.unit.hom_inv_id⟩⟩⟩ (x, x')
        exact ⟨MB.tensorObj b b', y, hy⟩ }
  let S : Subgroup Γ :=
    { T with
      inv_mem' := fun {g} hg => by
        obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite g)
        have : g⁻¹ = g ^ (n - 1) :=
          (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hn, hn'])).symm
        rw [this]
        exact T.pow_mem hg _ }
  exact ⟨S, fun b x => ⟨b, x, rfl⟩, fun g hg => hg⟩

variable [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, CategoryTheory.Linear k (a ⟶ b)]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k D] {MD : MonoidalBicategory D}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}

/-- A linear central homomorphism into a monoidal 2-category equivalent to `2Vect_Γ^ω` gives one
into the 2-vector spaces graded by a subgroup, twisted by the restricted cocycle, whose values
reach every degree; a counting point and dominance of images are kept. -/
theorem exists_central_restrict (h : AreMonoidallyEquivalent k (monoidal ω hω) MD)
    (K : CentralHomomorphism Br MD) (hK : K.toPseudofunctor.IsLinear k) :
    ∃ (S : Subgroup Γ) (K' : CentralHomomorphism Br
        (monoidal (k := k) (fun g : Fin 4 → S => ω fun i => (g i : Γ))
          (isNormalizedCocycle_restrict S.subtype hω))),
      K'.toPseudofunctor.IsLinear k ∧ (∀ g : S, ∃ b x, (K'.obj b).deg x = g) ∧
        (HasCountingPoint k MB K.toPseudofunctor → HasCountingPoint k MB K'.toPseudofunctor) ∧
        (HasDominantImages K.toPseudofunctor → HasDominantImages K'.toPseudofunctor) := by
  obtain ⟨H, hl, he⟩ := h
  have hb : H.toMonoidalHomomorphismData.toPseudofunctor.IsBiequivalence := he.isBiequivalence
  have := hb.2
  obtain ⟨E⟩ := Pseudofunctor.nonempty_ends hb
    K.toMonoidalHomomorphism.toMonoidalHomomorphismData.toPseudofunctor
  let K₁ := liftCentralHomomorphism (H := H.toMonoidalHomomorphismData) H.hta1 H.hta2 E
  have hK₁ : K₁.toPseudofunctor.IsLinear k := E.isLinear_lift k hl hK
  obtain ⟨S, hmem, hcov⟩ := exists_supportSubgroup hω K₁.toMonoidalHomomorphism
  let I := degreePushHomomorphism S.subtype (isNormalizedCocycle_restrict S.subtype hω) hω
    fun _ => rfl
  have : ∀ a b, (I.toMonoidalHomomorphismData.toPseudofunctor.mapFunctor a b).IsEquivalence :=
    fun a b => isEquivalence_mapFunctor_degreePush (k := k) S.subtype S.subtype_injective a b
  choose X hX using fun b => exists_degreePush_obj_eq S.subtype (K₁.obj b)
    fun x => ⟨⟨_, hmem b x⟩, rfl⟩
  let E' : Pseudofunctor.Ends I.toMonoidalHomomorphismData.toPseudofunctor
      K₁.toMonoidalHomomorphism.toMonoidalHomomorphismData.toPseudofunctor :=
    { obj := X
      app := fun b => eqToHom (hX b).symm
      isEquivalence := fun b => isEquivalence_eqToHom' (hX b).symm }
  refine ⟨S, liftCentralHomomorphism (H := I.toMonoidalHomomorphismData) I.hta1 I.hta2 E',
    E'.isLinear_lift k (isLinear_degreePush (k := k) S.subtype) hK₁, fun g => ?_,
    fun hp => (hp.lift (F := H.toMonoidalHomomorphismData.toPseudofunctor) hl E).lift
      (F := I.toMonoidalHomomorphismData.toPseudofunctor)
      (isLinear_degreePush (k := k) S.subtype) E',
    fun hd => (hd.lift E).lift E'⟩
  obtain ⟨b, hb'⟩ := hcov g g.2
  rw [← hX b] at hb'
  obtain ⟨x, hx⟩ := hb'
  exact ⟨b, x, Subtype.ext hx⟩

end FarTopology.Fusion

end
