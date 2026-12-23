import Canon.Lemmas.MainEquivalence.HighestParts.ExchangeFlip

/-!
# Monoidal functors that fix all representations

Let `T` be a linear monoidal functor from the representations of a monoid, all semisimple, to those
of a group that contains it, and let `T V` be isomorphic to `V` for all `V`. Then `T` is fully
faithful, so it takes some exchange of the factors of tensor products to the ordinary one. This
exchange is not minus the ordinary one on `V ⊗ V`, as `T` keeps the traces of involutions. If the
centre of the monoid is small, it is the ordinary one.

## Main results

* `FDComod.trace_map_of_involution`: functors that keep dimensions keep these traces.
* `SatakeTheory.MainEquivalence.exists_isExchange_of_forall_iso`: the exchange.
* `SatakeTheory.MainEquivalence.map_flip_of_forall_iso`: it is the ordinary one.
-/

open CategoryTheory MonoidalCategory FDComod WithConv Functor.LaxMonoidal
open Functor.OplaxMonoidal (δ)

noncomputable section

universe u

namespace FDComod

section Traces

variable {k A B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B] [Bialgebra k B]

/-- The trace of an endomorphism of a retract. -/
theorem trace_comp_of_retract {U W : FDComod k A} {i : W ⟶ U} {p : U ⟶ W} (h : i ≫ p = 𝟙 W)
    (f : W ⟶ W) : LinearMap.trace k U (Hom.toLinearMap (p ≫ f ≫ i)) =
      LinearMap.trace k W (Hom.toLinearMap f) :=
  (LinearMap.trace_comp_comm' _ _).trans <|
    congrArg (fun f ↦ LinearMap.trace k W (Hom.toLinearMap f)) <| show (f ≫ i) ≫ p = f by
      rw [Category.assoc, h, Category.comp_id]

variable (T : FDComod k A ⥤ FDComod k B)
  (hT : ∀ V, Module.finrank k (T.obj V) = Module.finrank k V) {U : FDComod k A}
include hT

/-- Functors that keep dimensions keep the traces of idempotents. -/
theorem trace_map_of_idempotent {e : U ⟶ U} (he : e ≫ e = e) :
    LinearMap.trace k (T.obj U) (Hom.toLinearMap (T.map e)) =
      LinearMap.trace k U (Hom.toLinearMap e) := by
  obtain ⟨W, i, p, hip, rfl⟩ := IsIdempotentComplete.idempotents_split U e he
  have h₁ := trace_comp_of_retract hip (𝟙 W)
  have h₂ := trace_comp_of_retract (i := T.map i) (p := T.map p)
    (by rw [← T.map_comp, hip, T.map_id]) (𝟙 _)
  rw [Category.id_comp] at h₁ h₂
  rw [h₁, T.map_comp, h₂]
  exact (LinearMap.trace_id k _).trans ((congrArg _ (hT W)).trans (LinearMap.trace_id k _).symm)

variable [CharZero k] [T.Additive]

/-- Linear functors that keep dimensions keep the traces of involutions. -/
theorem trace_map_of_involution [T.Linear k] {s : U ⟶ U} (hs : s ≫ s = 𝟙 U) :
    LinearMap.trace k (T.obj U) (Hom.toLinearMap (T.map s)) =
      LinearMap.trace k U (Hom.toLinearMap s) := by
  let e : U ⟶ U := (2⁻¹ : k) • (𝟙 U + s)
  have he : e ≫ e = e := by
    simp only [e, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add,
      Category.id_comp, Category.comp_id, hs]
    module
  have h : s = (2 : k) • e - 𝟙 U := by simp [e, smul_smul]
  have key (C : Type u) [Ring C] [Bialgebra k C] {U : FDComod k C} (e : U ⟶ U) :
      LinearMap.trace k U (Hom.toLinearMap ((2 : k) • e - 𝟙 U)) =
        2 * LinearMap.trace k U (Hom.toLinearMap e) - Module.finrank k U :=
    (map_sub _ _ _).trans (congrArg₂ (· - ·) (map_smul _ _ _) (LinearMap.trace_id k U))
  rw [h, T.map_sub, T.map_smul, T.map_id, key, key, trace_map_of_idempotent T hT he, hT]

/-- Functors on semisimple comodules that keep dimensions are faithful. -/
theorem faithful_of_finrank_eq (hA : ∀ M : FDComod k A, IsActSemisimple M) : T.Faithful := by
  have : TensorCat.IsSemisimple (FDComod k A) := ⟨fun M ↦ (hA M).isSemisimpleObject⟩
  have : TensorCat.IsLocallyFinite k (FDComod k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom M N := inferInstanceAs (Module.Finite k (homSubmodule M N))
      hasFiniteLength := hasFiniteLength }
  have key {M N : FDComod k A} (f : M ⟶ N) (hf : T.map f = 0) : f = 0 := by
    obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f
    have he : (f ≫ g) ≫ f ≫ g = f ≫ g := by rw [Category.assoc, reassoc_of% hg]
    have h := trace_map_of_idempotent T hT he
    rw [T.map_comp, hf, Limits.zero_comp] at h
    have h₀ : f ≫ g = 0 := hom_ext (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero
      (congrArg Hom.toLinearMap he) (h.symm.trans (map_zero _)))
    rw [← hg, reassoc_of% h₀, Limits.zero_comp]
  exact ⟨fun {M N f g} h ↦ sub_eq_zero.1 (key _ (by rw [T.map_sub, h, sub_self]))⟩

end Traces

/-- The exchange of the factors of `V ⊗ V` has the dimension of `V` as its trace. -/
theorem trace_flip {k A : Type u} [Field k] [CommRing A] [Bialgebra k A] (V : FDComod k A) :
    LinearMap.trace k (tensorObj V V) (Hom.toLinearMap (FDComod.flip V V)) =
      Module.finrank k V := by
  let b := Module.finBasis k V
  refine (LinearMap.trace_eq_matrix_trace k (b.tensorProduct b) _).trans ?_
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp [LinearMap.toMatrix_apply, Finsupp.single_apply]

/-- A faithful functor that keeps all comodules up to isomorphism is full. -/
theorem full_of_forall_iso {k A B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
    [Bialgebra k B] {i : A →ₗc[k] B} (hi : Function.Injective i)
    (T : FDComod k A ⥤ FDComod k B) [T.Additive] [T.Linear k] [T.Faithful]
    (hT : ∀ V, Nonempty (T.obj V ≅ (corestrict i).obj V)) : T.Full where
  map_surjective {M N} := by
    have := LanglandsSatake.full_corestrict i hi
    have := LanglandsSatake.faithful_corestrict i
    have : (corestrict i).Additive := ⟨hom_ext rfl⟩
    have : (corestrict i).Linear k := ⟨fun _ _ ↦ hom_ext rfl⟩
    have hf (C : Type u) [Ring C] [Bialgebra k C] (M N : FDComod k C) : Module.Finite k (M ⟶ N) :=
      inferInstanceAs (Module.Finite k (homSubmodule M N))
    have := hf A M N
    have := hf B (T.obj M) (T.obj N)
    obtain ⟨e⟩ := hT M
    obtain ⟨e'⟩ := hT N
    let c : (M ⟶ N) ≃ₗ[k] ((corestrict i).obj M ⟶ (corestrict i).obj N) :=
      .ofBijective ((corestrict i).mapLinearMap k)
        ⟨(corestrict i).map_injective, (corestrict i).map_surjective⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (T.mapLinearMap k : (M ⟶ N) →ₗ[k] _))
        (c.trans (Linear.homCongr k e e').symm).finrank_eq).1 T.map_injective

end FDComod

namespace SatakeTheory.MainEquivalence

/-- **The exchange of factors that a monoidal functor takes to the ordinary one**, for a functor
that fixes all representations. -/
theorem exists_isExchange_of_forall_iso {k A B : Type u} [Field k] [CharZero k] [CommRing A]
    [Bialgebra k A] [CommRing B] [Bialgebra k B] {i : A →ₗc[k] B} (hi : Function.Injective i)
    (hA : ∀ M : FDComod k A, IsActSemisimple M) (T : FDComod k A ⥤ FDComod k B) [T.Monoidal]
    [T.Additive] [T.Linear k] (hT : ∀ V, Nonempty (T.obj V ≅ (corestrict i).obj V)) :
    ∃ c : ∀ M N : FDComod k A, M ⊗ N ⟶ N ⊗ M, IsExchange c ∧
      (∀ M N, μ T M N ≫ T.map (c M N) = FDComod.flip (T.obj M) (T.obj N) ≫ μ T N M) ∧
        ∀ (V : FDComod k A) [Simple V], c V V ≠ -FDComod.flip V V := by
  have hd (V : FDComod k A) : Module.finrank k (T.obj V) = Module.finrank k V :=
    have ⟨e⟩ := hT V
    (forgetModule.mapIso e).toLinearEquiv.finrank_eq
  have := faithful_of_finrank_eq T hd hA
  have := full_of_forall_iso hi T hT
  let S : SymmetricCategory (FDComod k A) := .ofFullyFaithful T
  let c (M N : FDComod k A) : M ⊗ N ⟶ N ⊗ M := (S.braiding M N).hom
  have hμ (M N : FDComod k A) : μ T M N ≫ T.map (c M N) =
      FDComod.flip (T.obj M) (T.obj N) ≫ μ T N M :=
    (congrArg (μ T M N ≫ ·) (T.map_preimage _)).trans (Functor.Monoidal.μ_δ_assoc T M N _)
  refine ⟨c, ?_, hμ, fun V _ h ↦ ?_⟩
  · exact
      { natural f g := @BraidedCategory.braiding_naturality _ _ _ S.toBraidedCategory _ _ _ _ f g
        hexagon := S.hexagon_forward
        symmetry := S.symmetry }
  have h₁ := hμ V V
  rw [h, T.map_neg] at h₁
  have h₂ : T.map (FDComod.flip V V) = -(δ T V V ≫ FDComod.flip _ _ ≫ μ T V V) := by
    rw [← h₁, Functor.Monoidal.δ_μ_assoc, neg_neg]
  have h₃ := (trace_map_of_involution T hd (FDComod.flip_flip V V)).trans (trace_flip V)
  have h₄ := (trace_comp_of_retract (Functor.Monoidal.μ_δ T V V) _).trans (trace_flip (T.obj V))
  rw [h₂] at h₃
  have h₅ := (congrArg Neg.neg h₄).symm.trans ((map_neg _ _).symm.trans h₃)
  rw [hd, neg_eq_iff_add_eq_zero, ← Nat.cast_add, Nat.cast_eq_zero, Nat.add_eq_zero_iff] at h₅
  exact finrank_ne_zero_of_simple V h₅.1

/-- **Monoidal functors that fix all representations respect the exchange of factors**, if the
invertible central points of the monoid act by functions of the weight. -/
theorem map_flip_of_forall_iso {k A H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A]
    [Bialgebra k A] [CommRing H] [HopfAlgebra k H] [IsDomain H] {i : A →ₐc[k] H}
    (hi : Function.Injective i) (hA : ∀ M : FDComod k A, IsActSemisimple M)
    {ζ : A →ₐc[k] AddMonoidAlgebra k ℤ}
    (hζ : ∀ p : A →ₐ[k] k, (∀ N : FDComod k A, Function.Bijective (act p.toLinearMap N)) →
      (∀ θ : A →ₗ[k] k, Commute (toConv p.toLinearMap) (toConv θ)) →
        ∃ f : ℤ → k, ∀ (N : FDComod k A) (n : ℤ), ∀ v ∈ weightSpace ζ N n,
          act p.toLinearMap N v = f n • v)
    (T : FDComod k A ⥤ FDComod k H) [T.Monoidal] [T.Additive] [T.Linear k]
    (hT : ∀ V, Nonempty (T.obj V ≅ (corestrict i.toCoalgHom).obj V)) (M N : FDComod k A) :
    μ T M N ≫ T.map (FDComod.flip M N) = FDComod.flip (T.obj M) (T.obj N) ≫ μ T N M := by
  obtain ⟨c, hc, hμ, hs⟩ := exists_isExchange_of_forall_iso (i := i.toCoalgHom) hi hA T hT
  rw [← hμ, hc.eq_flip hi hA hζ hs]

end SatakeTheory.MainEquivalence

end
