import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.TorsorLifting.SplitForms

/-!
# Pairs of maps of torsors and points of the algebra of isomorphisms

Two torsors `P`, `Q` over `Spec B` have an algebra of isomorphisms inside `P ⊗[B] Q`.  A pair of
maps from `P` and `Q` into one torsor over `Spec D` gives a point with values in `D`, and for a
given map from `P` the maps from `Q` correspond to the points.  Along a map of bases that inverts
one element the restricted functions on isomorphisms are all functions up to powers of it.

## Main definitions

* `HopfAlgebra.AffineTorsor.pairing`: the map out of `P ⊗[B] Q` of two maps.

## Main results

* `HopfAlgebra.AffineTorsor.existsUnique_point`: the point of a pair of maps.
* `HopfAlgebra.AffineTorsor.exists_hom_of_point`, `HopfAlgebra.AffineTorsor.Hom.eq_of_point_eq`:
  the map of a point.
-/

noncomputable section

open TensorProduct RightComodule

universe u

namespace SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

open SatakeTheory.RankOne _root_.HopfAlgebra _root_.HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Pairing

variable {B A A' E : Type u} [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] [Algebra B A]
  [IsScalarTower k B A] [CommRing A'] [Algebra k A'] [Algebra B A'] [IsScalarTower k B A']
  [CommRing E] [Algebra k E]

/-- The map out of a tensor product of two maps that agree on the base. -/
def pairing (g : A →ₐ[k] E) (g' : A' →ₐ[k] E)
    (hgg : ∀ b, g (algebraMap B A b) = g' (algebraMap B A' b)) : A ⊗[B] A' →ₐ[k] E :=
  letI : Algebra B E := (g.toRingHom.comp (algebraMap B A)).toAlgebra
  haveI : IsScalarTower k B E := .of_algebraMap_eq fun x ↦ by
    show algebraMap k E x = g (algebraMap B A (algebraMap k B x))
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  let L : A ⊗[B] A' →ₐ[B] E :=
    Algebra.TensorProduct.lift ({ g.toRingHom with commutes' := fun _ ↦ rfl } : A →ₐ[B] E)
      ({ g'.toRingHom with commutes' := fun b ↦ (hgg b).symm } : A' →ₐ[B] E)
      fun _ _ ↦ Commute.all _ _
  L.restrictScalars k

omit [IsScalarTower k B A'] in
/-- The value on a pure tensor. -/
@[simp]
theorem pairing_tmul (g : A →ₐ[k] E) (g' : A' →ₐ[k] E)
    (hgg : ∀ b, g (algebraMap B A b) = g' (algebraMap B A' b)) (a : A) (a' : A') :
    pairing g g' hgg (a ⊗ₜ a') = g a * g' a' := by
  let _ : Algebra B E := (g.toRingHom.comp (algebraMap B A)).toAlgebra
  unfold pairing
  exact Algebra.TensorProduct.lift_tmul (S := B) _ _ (fun _ _ ↦ Commute.all _ _) a a'

/-- The map out of a tensor product of two equivariant maps is equivariant. -/
theorem isEquivariant_pairing {ρ : RightComodule k H A} {ρ' : RightComodule k H A'}
    {σ : RightComodule k H E} (hρ : ρ.IsAlgebraCoaction) (hρB : ρ.IsInvariantOver B)
    (hρ' : ρ'.IsAlgebraCoaction) (hρ'B : ρ'.IsInvariantOver B) (hσ : σ.IsAlgebraCoaction)
    (g : A →ₐ[k] E) (g' : A' →ₐ[k] E)
    (hgg : ∀ b, g (algebraMap B A b) = g' (algebraMap B A' b))
    (hg : ρ.IsEquivariant σ g.toLinearMap) (hg' : ρ'.IsEquivariant σ g'.toLinearMap) :
    (hρ.relTensor hρB hρ' hρ'B).IsEquivariant σ (pairing g g' hgg).toLinearMap := by
  refine hρ.isEquivariant_of_relTensor hρB hρ' hρ'B hσ _ ?_ ?_
  · rwa [show (pairing g g' hgg).comp _ = g from AlgHom.ext fun a ↦ by simp]
  · rwa [show (pairing g g' hgg).comp _ = g' from AlgHom.ext fun a ↦ by simp]

end Pairing

variable {B D D' : Type u} [CommRing B] [Algebra k B] [CommRing D] [Algebra k D] [CommRing D']
  [Algebra k D']

/-- The functions on the scheme of isomorphisms of two torsors. -/
abbrev isom (P Q : AffineTorsor k H B) : Subalgebra B (P.A ⊗[B] Q.A) :=
  P.isTorsor.isomAlgebra Q.isTorsor

/-- The base embeds in the functions on a torsor. -/
theorem injective_algebraMap (X : AffineTorsor k H D) : Function.Injective (algebraMap D X.A) :=
  have := X.isTorsor.faithfullyFlat
  FaithfulSMul.algebraMap_injective D X.A

variable {f : B →ₐ[k] D} {P Q : AffineTorsor k H B} {X : AffineTorsor k H D}

/-- Two maps over one map of bases agree on the base. -/
theorem Hom.algebraMap_eq (h : Hom f P X) (h' : Hom f Q X) (b : B) :
    h.toAlgHom (algebraMap B P.A b) = h'.toAlgHom (algebraMap B Q.A b) :=
  (h.map_algebraMap b).trans (h'.map_algebraMap b).symm

/-- A pair of maps into one torsor has a unique point of the algebra of isomorphisms. -/
theorem existsUnique_point (h : Hom f P X) (h' : Hom f Q X) :
    ∃! φ : isom P Q →ₐ[k] D, ∀ b, algebraMap D X.A (φ b) =
      pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') b := by
  let μ : isom P Q →ₐ[k] X.A :=
    (pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h')).comp
      ((isom P Q).val.restrictScalars k)
  have heq := isEquivariant_pairing P.isAlgebraCoaction P.isTorsor.isInvariantOver
    Q.isAlgebraCoaction Q.isTorsor.isInvariantOver X.isAlgebraCoaction _ _ (h.algebraMap_eq h')
    h.isEquivariant h'.isEquivariant
  let ι := IsScalarTower.toAlgHom k D X.A
  have hmem : ∀ b, μ b ∈ ι.range := fun b ↦
    X.isTorsor.mem_range_algebraMap (heq.map_mem_invariants (m := (b : P.A ⊗[B] Q.A)) b.2)
  let φ : isom P Q →ₐ[k] D :=
    (AlgEquiv.ofInjective ι (injective_algebraMap X)).symm.toAlgHom.comp
      (μ.codRestrict ι.range hmem)
  have hφ : ∀ b, algebraMap D X.A (φ b) = μ b := fun b ↦
    congrArg Subtype.val ((AlgEquiv.ofInjective ι (injective_algebraMap X)).apply_symm_apply _)
  exact ⟨φ, hφ, fun ψ hψ ↦ AlgHom.ext fun b ↦
    injective_algebraMap X ((hψ b).trans (hφ b).symm)⟩

/-- The point of a pair lies over the map of bases. -/
theorem point_algebraMap (h : Hom f P X) (h' : Hom f Q X) {φ : isom P Q →ₐ[k] D}
    (hφ : ∀ b, algebraMap D X.A (φ b) =
      pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') b) (b : B) :
    φ (algebraMap B (isom P Q) b) = f b := by
  refine injective_algebraMap X ((hφ _).trans ?_)
  rw [Subalgebra.coe_algebraMap, Algebra.TensorProduct.algebraMap_apply, pairing_tmul, map_one,
    mul_one, h.map_algebraMap]

/-- Given one map, maps from the other torsor with one point agree. -/
theorem Hom.eq_of_point_eq {h : Hom f P X} {h' h'' : Hom f Q X}
    (hb : ∀ b : isom P Q, pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') b =
      pairing h.toAlgHom h''.toAlgHom (h.algebraMap_eq h'') b) : h' = h'' := by
  let Λ := P.isTorsor.isomTrivialization Q.isTorsor
  have heq : (pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h')).comp
      (Λ.toAlgHom.restrictScalars k) = (pairing h.toAlgHom h''.toAlgHom
        (h.algebraMap_eq h'')).comp (Λ.toAlgHom.restrictScalars k) := by
    refine IsAlgebraCoaction.algHom_relTensor_ext (fun a ↦ ?_) fun b ↦ ?_
    · simp [Λ]
    · simpa [Λ, ← Algebra.TensorProduct.one_def] using hb b
  refine Hom.ext (AlgHom.ext fun q ↦ ?_)
  have := DFunLike.congr_fun heq (Λ.symm (1 ⊗ₜ q))
  simpa using this

/-- Given one map, every point over the map of bases comes from a map from the other torsor. -/
theorem exists_hom_of_point (h : Hom f P X) (φ : isom P Q →ₐ[k] D)
    (hφ : ∀ b, φ (algebraMap B (isom P Q) b) = f b) :
    ∃ h' : Hom f Q X, ∀ b, algebraMap D X.A (φ b) =
      pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') b := by
  let Λ := P.isTorsor.isomTrivialization Q.isTorsor
  let c : isom P Q →ₐ[k] X.A := (IsScalarTower.toAlgHom k D X.A).comp φ
  have hc : ∀ b, h.toAlgHom (algebraMap B P.A b) = c (algebraMap B (isom P Q) b) := fun b ↦ by
    simp only [c, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hφ, h.map_algebraMap]
  let L : P.A ⊗[B] isom P Q →ₐ[k] X.A := pairing h.toAlgHom c hc
  have hLeq : (P.isTorsor.constTensor (isom P Q)).IsEquivariant X.coaction L.toLinearMap :=
    isEquivariant_pairing P.isAlgebraCoaction P.isTorsor.isInvariantOver
      isAlgebraCoaction_trivialAlgebra _ X.isAlgebraCoaction _ _ hc h.isEquivariant
      (LinearMap.ext fun b ↦ by
        simpa [trivialAlgebra_coact, c] using (X.isTorsor.isInvariantOver (φ b)).symm)
  let v : P.A ⊗[B] Q.A →ₐ[k] X.A := L.comp (Λ.symm.toAlgHom.restrictScalars k)
  have hv₀ : ∀ a, v (a ⊗ₜ 1) = h.toAlgHom a := fun a ↦ by
    have : Λ.symm (a ⊗ₜ 1) = a ⊗ₜ 1 := by
      rw [AlgEquiv.symm_apply_eq, P.isTorsor.isomTrivialization_tmul Q.isTorsor,
        OneMemClass.coe_one, mul_one]
    show L (Λ.symm (a ⊗ₜ 1)) = _
    rw [this, pairing_tmul, map_one, mul_one]
  have hv₁ : ∀ b : isom P Q, v b = c b := fun b ↦ by
    have : Λ.symm (b : P.A ⊗[B] Q.A) = 1 ⊗ₜ b := by
      rw [AlgEquiv.symm_apply_eq, P.isTorsor.isomTrivialization_tmul Q.isTorsor,
        ← Algebra.TensorProduct.one_def, one_mul]
    show L (Λ.symm (b : P.A ⊗[B] Q.A)) = _
    rw [this, pairing_tmul, map_one, one_mul]
  let h' : Hom f Q X :=
    { toAlgHom := v.comp
        ((Algebra.TensorProduct.includeRight : Q.A →ₐ[B] P.A ⊗[B] Q.A).restrictScalars k)
      isEquivariant := by
        have h₂ := IsAlgebraCoaction.isEquivariant_symm (e := Λ.restrictScalars k)
          (P.isTorsor.isEquivariant_isomTrivialization Q.isTorsor)
        have h₃ := P.isAlgebraCoaction.isEquivariant_relIncludeRight P.isTorsor.isInvariantOver
          Q.isAlgebraCoaction Q.isTorsor.isInvariantOver
        rw [AlgHom.comp_toLinearMap, AlgHom.comp_toLinearMap]
        exact (hLeq.comp h₂).comp h₃
      map_algebraMap := fun b ↦ by
        show v (1 ⊗ₜ algebraMap B Q.A b) = _
        rw [Algebra.TensorProduct.tmul_one_eq_one_tmul b |>.symm, hv₀, h.map_algebraMap] }
  have hpair : pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') = v := by
    refine IsAlgebraCoaction.algHom_relTensor_ext (fun a ↦ ?_) fun q ↦ ?_
    · rw [pairing_tmul, map_one, mul_one, hv₀]
    · rw [pairing_tmul, map_one, one_mul]
      rfl
  exact ⟨h', fun b ↦ by rw [hpair, hv₁]; rfl⟩

/-- Points of composed pairs are composed points. -/
theorem point_comp {X' : AffineTorsor k H D'} {χ : D →ₐ[k] D'} {f' : B →ₐ[k] D'}
    {h : Hom f P X} {h' : Hom f Q X} {φ : isom P Q →ₐ[k] D}
    (hφ : ∀ b, algebraMap D X.A (φ b) =
      pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h') b)
    (a : Hom χ X X') {g : Hom f' P X'} {g' : Hom f' Q X'}
    (hg : g.toAlgHom = a.toAlgHom.comp h.toAlgHom) (hg' : g'.toAlgHom = a.toAlgHom.comp h'.toAlgHom)
    (b : isom P Q) :
    algebraMap D' X'.A (χ (φ b)) = pairing g.toAlgHom g'.toAlgHom (g.algebraMap_eq g') b := by
  rw [← a.map_algebraMap, hφ]
  refine DFunLike.congr_fun (f := a.toAlgHom.comp (pairing h.toAlgHom h'.toAlgHom
    (h.algebraMap_eq h'))) (IsAlgebraCoaction.algHom_relTensor_ext (fun x ↦ ?_) fun x ↦ ?_)
    (b : P.A ⊗[B] Q.A) <;> simp [hg, hg']

end SatakeTheory.RankOne.HopfAlgebra.AffineTorsor
