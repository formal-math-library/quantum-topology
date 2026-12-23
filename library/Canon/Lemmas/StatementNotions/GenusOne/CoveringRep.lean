/-
Objects of Rep_q of a reductive group as objects for a covering group.
-/
import Canon.Lemmas.QuantumGroup.GlFrobenius.Levi
import Canon.Lemmas.StatementNotions.GenusOne.RepCharacter

/-!
# Representations of a covering group

The weights `Λ` of a reductive group `G` are weights of a covering group `G'`, by an injective map
`f : Λ → M`.  So an object of `Rep_q(G)` is one of `Rep_q(G')`.

## Main definitions

* `StatementNotions.GenusOne.coveringRep`: this object.

## Main results

* `StatementNotions.GenusOne.repCharacter_coveringRep`: its character.
-/

noncomputable section

open QuantumGroup

namespace StatementNotions.GenusOne

variable {I : Type*} [Fintype I] {Λ M : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} {f : Λ →+ M} (hC : G'.cartan = G.cartan)
  (hroot : ∀ i, f (G.root i) = G'.root i) (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)

/-- The coweights of a covering group are coweights of the group. -/
def coweightHom : SubdatumHom G'.latticeDatum G.latticeDatum where
  index := .refl I
  lattice := AddMonoidHom.mk' (·.comp f) fun μ ν => rfl
  d_eq i := by rw [hC]; rfl
  cartan_eq i j := by rw [hC]; rfl
  root_eq i := AddMonoidHom.ext fun x => by
    change (G'.cartan.d i : ℤ) • G'.coroot i (f x) = (G.cartan.d i : ℤ) • G.coroot i x
    rw [hC, hcoroot]
  pairing_eq i μ := congrArg μ (hroot i)

variable {q : ℂˣ} (hf : Function.Injective f)

/-- The map of quantum groups fixes the binomial elements. -/
private theorem mapSubdatum_kBinomial {I J Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
    {D : CartanDatum J} {C : CartanDatum I} {R : LatticeDatum D Λ} {R' : LatticeDatum C Λ'}
    (S : SubdatumHom R R') (j : J) (c : ℤ) (t : ℕ) :
    RestrictedUq.mapSubdatum S ℂ q (RestrictedUq.kBinomial R ℂ q j c t) =
      RestrictedUq.kBinomial R' ℂ q (S.index j) c t :=
  congrArg (RestrictedUq.ofLusztigForm R' ℂ q) (Subtype.ext
    ((map_kBinom (Uq.mapSubdatum S (genericParameter ℚ)) _ _ _ _ _).trans
      (by rw [Uq.mapSubdatum_K, Uq.mapSubdatum_K, map_neg, S.root_eq, ← S.d_eq])))

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Module.Free ℤ M] [Module.Finite ℤ M] in
include hf in
private theorem mem_extend {V : Type*} [AddCommGroup V] [Module ℂ V] {weight : Λ → Submodule ℂ V}
    {p : M → V → Prop} (h0 : ∀ y, p y 0) (h : ∀ x, ∀ v ∈ weight x, p (f x) v) (y : M) (v : V)
    (hv : v ∈ Function.extend f weight ⊥ y) : p y v := by
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [hf.extend_apply] at hv
    exact h x v hv
  · rw [Function.extend_apply' _ _ _ hy] at hv
    rw [(Submodule.mem_bot ℂ).1 hv]
    exact h0 y

/-- **An object of `Rep_q(G)` as an object for a covering group.** -/
def coveringRep (V : FreeLusztigRep G ℂ q) : FreeLusztigRep G' ℂ q where
  obj := {
    V := V.obj.V
    ρ := V.obj.ρ.comp (RestrictedUq.mapSubdatum (coweightHom hC hroot hcoroot) ℂ q)
    weight := Function.extend f V.obj.weight ⊥
    iSupIndep_weight := fun y => by
      by_cases hy : ∃ x, f x = y
      · obtain ⟨x, rfl⟩ := hy
        rw [hf.extend_apply]
        refine (V.obj.iSupIndep_weight x).mono_right (iSup₂_le fun y hy => ?_)
        by_cases hy' : ∃ z, f z = y
        · obtain ⟨z, rfl⟩ := hy'
          rw [hf.extend_apply]
          exact le_iSup₂_of_le z (fun h => hy (congrArg f h)) le_rfl
        · rw [Function.extend_apply' _ _ _ hy']
          exact bot_le
      · rw [Function.extend_apply' _ _ _ hy]
        exact disjoint_bot_left
    iSup_weight := top_le_iff.1 <| V.obj.iSup_weight.ge.trans <| iSup_le fun x =>
      (hf.extend_apply V.obj.weight ⊥ x).ge.trans (le_iSup _ (f x))
    K_apply := fun μ => mem_extend hf (fun _ => by simp) fun x v hv => by
      rw [AlgHom.comp_apply, RestrictedUq.mapSubdatum_K]
      exact V.obj.K_apply _ x v hv
    kBinomial_apply := fun i c t => mem_extend hf (fun _ => by simp) fun x v hv => by
      rw [AlgHom.comp_apply, mapSubdatum_kBinomial, hcoroot]
      exact (V.obj.kBinomial_apply i c t x v hv).trans (by rw [hC])
    E_mem := fun i r => mem_extend hf (fun _ => by simp) fun x v hv => by
      rw [AlgHom.comp_apply, RestrictedUq.mapSubdatum_E, ← hroot, ← map_nsmul, ← map_add,
        hf.extend_apply]
      exact V.obj.E_mem i r x v hv
    F_mem := fun i r => mem_extend hf (fun _ => by simp) fun x v hv => by
      rw [AlgHom.comp_apply, RestrictedUq.mapSubdatum_F, ← hroot, ← map_nsmul, ← map_sub,
        hf.extend_apply]
      exact V.obj.F_mem i r x v hv
    finite_E := fun i v => by
      simp only [AlgHom.comp_apply, RestrictedUq.mapSubdatum_E]
      exact V.obj.finite_E i v
    finite_F := fun i v => by
      simp only [AlgHom.comp_apply, RestrictedUq.mapSubdatum_F]
      exact V.obj.finite_F i v }
  property := V.property

variable (V : FreeLusztigRep G ℂ q)

/-- The object has the old degrees. -/
theorem weight_coveringRep (x : Λ) :
    (coveringRep hC hroot hcoroot hf V).obj.weight (f x) = V.obj.weight x :=
  hf.extend_apply _ _ x

/-- The object has no new degrees. -/
theorem weight_coveringRep_of_notMem {y : M} (hy : y ∉ f.range) :
    (coveringRep hC hroot hcoroot hf V).obj.weight y = ⊥ :=
  Function.extend_apply' _ _ _ hy

/-- The projection to an old degree. -/
theorem proj_coveringRep (x : Λ) :
    (coveringRep hC hroot hcoroot hf V).obj.proj (f x) = V.obj.proj x := by
  refine V.obj.linearMap_ext fun y v hv => ?_
  have hv' : v ∈ (coveringRep hC hroot hcoroot hf V).obj.weight (f y) :=
    (weight_coveringRep hC hroot hcoroot hf V y).ge hv
  obtain rfl | h := eq_or_ne y x
  · exact ((coveringRep hC hroot hcoroot hf V).obj.proj_of_mem hv').trans
      (V.obj.proj_of_mem hv).symm
  · exact ((coveringRep hC hroot hcoroot hf V).obj.proj_of_mem_of_ne hv' (hf.ne h)).trans
      (V.obj.proj_of_mem_of_ne hv h).symm

/-- The projection to a new degree. -/
theorem proj_coveringRep_of_notMem {y : M} (hy : y ∉ f.range) :
    (coveringRep hC hroot hcoroot hf V).obj.proj y = 0 :=
  LinearMap.ext fun v => (Submodule.mem_bot ℂ).1 <|
    weight_coveringRep_of_notMem hC hroot hcoroot hf V hy ▸
      (coveringRep hC hroot hcoroot hf V).obj.proj_mem y v

/-- **The character of the object.** -/
theorem repCharacter_coveringRep : repCharacter (coveringRep hC hroot hcoroot hf V) =
    AddMonoidAlgebra.mapDomain f (repCharacter V) := by
  ext y
  by_cases hy : y ∈ f.range
  · obtain ⟨x, rfl⟩ := hy
    refine Eq.trans ?_ (Finsupp.mapDomain_apply hf _ x).symm
    rw [coeff_repCharacter, weight_coveringRep]
    rfl
  · refine Eq.trans ?_ (Finsupp.mapDomain_of_notMem_range _ y hy).symm
    rw [coeff_repCharacter, weight_coveringRep_of_notMem _ _ _ _ _ hy]
    simp

end StatementNotions.GenusOne

end
