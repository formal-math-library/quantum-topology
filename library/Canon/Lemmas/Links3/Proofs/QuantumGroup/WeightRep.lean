import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootDatum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Restriction
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Category
import Canon.Published3.QuantumGroup.Subrepresentation

/-!
# Weight representations in the proofs and officially

`Canon.WeightRepresentation R q` is a weight representation of the root datum `R` whose module is
free of finite rank.  The official `Published3.QuantumGroup.WeightRep` has the same weight spaces
and operators on any module, so that the two notions agree when the module is free of finite rank.
They have the same morphisms and the same subrepresentations.

## Main definitions and results

* `ofCanon`, `toCanon`, `weightRepresentationEquiv`: the weight representations.
* `homEquiv`: the morphisms.
* `ofCanonSub`, `subrepresentationEquiv`: the subrepresentations.
-/

noncomputable section

open CategoryTheory QuantumGroup

universe u

namespace Published3.Links.WeightRep

open RootDatum Published3.QuantumGroup

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

/-- The quantum Serre elements agree. -/
theorem quantumSerre_eq {A : Type*} [Ring A] [Algebra S A] (x : I → A) (i j : I) :
    D.quantumSerre q x i j =
      qSerre S (q ^ D.d i) ((cartanDatum D).serreExp i j) (x i) (x j) := by
  simp [Canon.CartanDatum.quantumSerre, qSerre, CartanDatum.serreExp, otherQBinom_eq]

/-- The official weight representation with the same module, weight spaces and operators. -/
@[simps V weight E F]
def ofCanon (V : Canon.WeightRepresentation R q) : WeightRep (coroot_root R) S q where
  V := V.space
  weight := V.weightSpace
  iSupIndep_weight := V.weightSpace_indep
  iSup_weight := V.iSup_weightSpace
  E := V.E
  F := V.F
  E_mem := V.E_mem
  F_mem := V.F_mem
  lie_self i μ v hv := (V.E_F_self i μ v hv).trans (congrArg (· • v) (otherQInt_eq _ _))
  lie_of_ne := V.E_F_ne
  serre_E i j h := (quantumSerre_eq V.E i j).symm.trans (V.serre_E i j h)
  serre_F i j h := (quantumSerre_eq V.F i j).symm.trans (V.serre_F i j h)

/-- An official weight representation on a free module of finite rank, as one of the proofs. -/
def toCanon (M : WeightRep (coroot_root R) S q) [Module.Free S M.V] [Module.Finite S M.V] :
    Canon.WeightRepresentation R q where
  space := M.V
  weightSpace := M.weight
  weightSpace_indep := M.iSupIndep_weight
  iSup_weightSpace := M.iSup_weight
  E := M.E
  F := M.F
  E_mem := M.E_mem
  F_mem := M.F_mem
  E_F_self i μ v hv := (M.lie_self i μ v hv).trans (congrArg (· • v) (otherQInt_eq _ _).symm)
  E_F_ne := M.lie_of_ne
  serre_E i j h := (quantumSerre_eq M.E i j).trans (M.serre_E i j h)
  serre_F i j h := (quantumSerre_eq M.F i j).trans (M.serre_F i j h)

/-- **Weight representations.**  The weight representations of the proofs are the official ones on
free modules of finite rank. -/
def weightRepresentationEquiv : Canon.WeightRepresentation R q ≃
    {M : WeightRep (coroot_root R) S q // Module.Free S M.V ∧ Module.Finite S M.V} where
  toFun V := ⟨ofCanon V, V.free, V.finite⟩
  invFun M := haveI := M.2.1; haveI := M.2.2; toCanon M.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Morphisms of weight representations** are the same linear maps. -/
def homEquiv {V W : Canon.WeightRepresentation R q} : (V ⟶ W) ≃ (ofCanon V ⟶ ofCanon W) where
  toFun f := ⟨f.toLinearMap, fun i => LinearMap.ext (f.comm_E i),
    fun i => LinearMap.ext (f.comm_F i), f.map_mem⟩
  invFun f := ⟨f.1, f.2.2.2, fun i => LinearMap.congr_fun (f.2.1 i),
    fun i => LinearMap.congr_fun (f.2.2.1 i)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {V : Canon.WeightRepresentation R q}

/-- A submodule contains the components of its vectors in the weight spaces exactly when it is the
sum of its intersections with the weight spaces. -/
theorem weightProj_mem_iff (U : Submodule S V.space) :
    (∀ μ, ∀ v ∈ U, V.weightProj μ v ∈ U) ↔ U ≤ ⨆ μ, U ⊓ V.weightSpace μ := by
  classical
  constructor
  · intro h v hv
    obtain ⟨s, hs⟩ := V.exists_weights
    have hsum := LinearMap.congr_fun (V.sum_weightProj hs) v
    rw [LinearMap.sum_apply, Module.End.one_apply] at hsum
    rw [← hsum]
    exact Submodule.sum_mem _ fun μ _ => Submodule.mem_iSup_of_mem μ
      ⟨h μ v hv, V.weightProj_mem μ v⟩
  · intro h μ v hv
    have : U ≤ U.comap (V.weightProj μ) := h.trans <| iSup_le fun ν w hw => by
      rcases eq_or_ne ν μ with rfl | hne
      · rw [Submodule.mem_comap, V.weightProj_self hw.2]
        exact hw.1
      · rw [Submodule.mem_comap, V.weightProj_ne hne hw.2]
        exact U.zero_mem
    exact this hv

/-- The official subrepresentation with the same submodule. -/
def ofCanonSub (U : V.Subrepresentation) : (ofCanon V).Subrepresentation where
  toSubmodule := U.toSubmodule
  le_iSup := (weightProj_mem_iff _).1 U.weightProj_mem'
  E_mem := U.E_mem'
  F_mem := U.F_mem'

/-- **Subrepresentations** are the same submodules. -/
def subrepresentationEquiv : V.Subrepresentation ≃ (ofCanon V).Subrepresentation where
  toFun := ofCanonSub
  invFun N := ⟨N.toSubmodule, (weightProj_mem_iff _).2 N.le_iSup, N.E_mem, N.F_mem⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.WeightRep
