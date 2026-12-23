import Canon.Lemmas.Supplements.Excision.Parity
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The twisted instanton complex as a complex graded modulo two

The chains of the complex `C(Y, K, P)^φ` are sums of even and of odd ones, and the differential
changes the parity.  So the complex is a complex of abelian groups in the sense of Mathlib, with
degrees modulo two, and the chain maps are its morphisms.

## Main definitions

* `FarTopology.Excision.TwistedFloerData.gradedComplex`: the complex.

## Main results

* `FarTopology.Excision.isChainMap_iff_exists_hom`: chain maps are morphisms of these complexes.
-/

open CategoryTheory SingularInstanton InstantonWeb Supplements Set

noncomputable section

namespace FarTopology.Excision

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}

namespace TwistedFloerData

/-- The differential changes the parity of a chain. -/
theorem differential_mem_parityPart_succ {i : ZMod 2} {z : a.Chain} (hz : z ∈ parityPart a i) :
    a.differential z ∈ parityPart a (i + 1) := by
  refine countHom_mem_closure (fun p O q σ hp h hσ => ?_) hz
  exact (parity_eq_of_isIncidence h hσ.ne_zero).symm.trans (congrArg (· + 1) hp)

/-- The differential from the chains of one parity to those of the other. -/
def parityDifferential (a : TwistedFloerData L φ) (i : ZMod 2) :
    parityPart a i →+ parityPart a (i + 1) :=
  (a.differential.comp (parityPart a i).subtype).codRestrict _ fun z =>
    differential_mem_parityPart_succ z.2

/-- **The complex `C(Y, K, P)^φ`, graded modulo two**: the even and the odd chains. -/
def gradedComplex (a : TwistedFloerData L φ) (h : a.differential.comp a.differential = 0) :
    CochainComplex AddCommGrpCat (ZMod 2) :=
  .of (fun i => .of (parityPart a i)) (fun i => AddCommGrpCat.ofHom (a.parityDifferential i))
    fun _ => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun z =>
      Subtype.ext (DFunLike.congr_fun h z.1)

/-- The differential of the complex is that of the chains. -/
theorem d_gradedComplex (h : a.differential.comp a.differential = 0) (i : ZMod 2) :
    (a.gradedComplex h).d i (i + 1) = AddCommGrpCat.ofHom (a.parityDifferential i) :=
  CochainComplex.of_d (fun i => AddCommGrpCat.of (parityPart a i))
    (fun i => AddCommGrpCat.ofHom (a.parityDifferential i)) i

end TwistedFloerData

/-- Homomorphisms that agree on the chains of both parities are equal. -/
theorem addHom_ext_parityPart {A : Type*} [AddCommGroup A] {f g : a.Chain →+ A}
    (h : ∀ i, ∀ z ∈ parityPart a i, f z = g z) : f = g := by
  refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext' fun p => ?_)
  refine AddMonoidHom.ext_int (h _ _ (AddSubgroup.subset_closure ⟨p, rfl, rfl⟩))

/-- **Chain maps are morphisms of complexes.**  A homomorphism `f` of the chain groups is a chain
map exactly when it is given by a morphism of the complexes `C(Y, K, P)^φ`, graded modulo two. -/
theorem isChainMap_iff_exists_hom (ha : a.differential.comp a.differential = 0)
    (hb : b.differential.comp b.differential = 0) (f : a.Chain →+ b.Chain) :
    CobordismData.IsChainMap f ↔ ∃ F : a.gradedComplex ha ⟶ b.gradedComplex hb,
      ∀ i (z : parityPart a i), ((F.f i).hom z : parityPart b i).1 = f z := by
  constructor
  · rintro ⟨hd, hp⟩
    let F (i : ZMod 2) : parityPart a i →+ parityPart b i :=
      (f.comp (parityPart a i).subtype).codRestrict _ fun z => hp i z z.2
    refine ⟨CochainComplex.ofHom (fun i => AddCommGrpCat.ofHom (F i)) fun i => ?_, fun i z => rfl⟩
    rw [TwistedFloerData.d_gradedComplex, TwistedFloerData.d_gradedComplex]
    exact AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun z =>
      Subtype.ext (DFunLike.congr_fun hd z.1).symm
  · rintro ⟨F, hF⟩
    refine ⟨addHom_ext_parityPart fun i z hz => ?_, fun i z hz => ?_⟩
    · have h := F.comm i (i + 1)
      rw [TwistedFloerData.d_gradedComplex, TwistedFloerData.d_gradedComplex] at h
      have h' := congrArg Subtype.val
        (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) (⟨z, hz⟩ : parityPart a i))
      exact (hF (i + 1) (a.parityDifferential i ⟨z, hz⟩)).symm.trans
        (h'.symm.trans (congrArg b.differential (hF i ⟨z, hz⟩)))
    · rw [← hF i ⟨z, hz⟩]
      exact ((F.f i).hom (⟨z, hz⟩ : parityPart a i) : parityPart b i).2

end FarTopology.Excision
