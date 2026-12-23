import Canon.Lemmas.Hadic.FormalSeriesLift
import Canon.Lemmas.Hadic.FormalSeriesGroupAlgebra
import Canon.Lemmas.RingTheory.HopfAlgebra.Topological.CompletedLaws
import Canon.Lemmas.RingTheory.HopfAlgebra.Topological.FiniteFree

/-!
# Formal series over a group algebra and the completed tensor product

For a group `G` and a field `k`, the algebra `k[G][[h]]` of formal series over the group algebra,
which is the `h`-adic completion of `k⟦h⟧[G]`, is topologically free and complete, and it carries
a comultiplication `x ↦ x ⊗ x` with values in the completed tensor square, a counit `x ↦ 1` and
an antipode `x ↦ x⁻¹` (for `x` in `G`) that obey the laws of a Hopf algebra read in the completed
tensor powers: `Hadic.GroupSeries.comul`, `Hadic.GroupSeries.counit`, `Hadic.GroupSeries.antipode`
and the laws after them. The elements of `G` are linearly independent over `k` modulo `h`
(`Hadic.GroupSeries.eq_zero_of_sum_groupLike_mem`) and form a topological basis
(`Hadic.GroupSeries.isTopologicalBasis_groupLike`), so that the topological rank of `k[G][[h]]`
is the cardinality of `G` (`Hadic.GroupSeries.topologicalRank_eq`): a family that is linearly
independent modulo `h` in a module with a topological basis has at most as many members as the
basis (`Module.IsTopologicalBasis.lift_mk_le_of_independent_mod_X`), and is countable when the
basis is (`Module.IsTopologicalBasis.countable_of_independent_mod_X`).

The laws are proved on the elements of `G`, which is enough: two linear maps from `k[G][[h]]` to
a separated module that agree there are equal (`Hadic.GroupSeries.linearMap_ext`).
-/

open PowerSeries TensorProduct CompletedTensorProduct

noncomputable section

universe u v w

namespace PowerSeriesModule

variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]

/-- A constant `a` of `k⟦h⟧` multiplies the constant coefficient of a series of `A[[h]]` by
`a`. -/
theorem coeff_zero_C_smul (a : k) (x : PowerSeriesModule k A) :
    coeff 0 ((C a : k⟦X⟧) • x) = a • coeff 0 x := by
  rw [coeff_smul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_C]

/-- A series of `A[[h]]` whose constant coefficient vanishes is a multiple of `h`. -/
theorem exists_eq_X_smul_of_coeff_zero {x : PowerSeriesModule k A} (hx : coeff 0 x = 0) :
    ∃ y : PowerSeriesModule k A, x = (X : k⟦X⟧) • y := by
  refine ⟨ofCoeffs fun j => coeff (j + 1) x, ext_coeff fun n => ?_⟩
  cases n with
  | zero =>
    rw [coeff_smul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_X, zero_smul,
      hx]
  | succ m => rw [coeff_succ_X_smul, coeff_ofCoeffs]

end PowerSeriesModule

namespace Module.IsTopologicalBasis

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k⟦X⟧ V]

/-- In a module `V` with a topological basis indexed by `J`, a family of elements that is linearly
independent over `k` modulo `h V` has at most as many members as `J`: the basis reduces to a
basis of `V / h V`. -/
theorem lift_mk_le_of_independent_mod_X {J : Type v} {e : J → V}
    (he : IsTopologicalBasis (k := k) e) {ι : Type w} (v : ι → V)
    (hv : ∀ c : ι →₀ k, (c.sum fun i a => (C a : k⟦X⟧) • v i) ∈
      (Ideal.span {(X : k⟦X⟧)} • ⊤ : Submodule k⟦X⟧ V) → c = 0) :
    Cardinal.lift.{v} (Cardinal.mk ι) ≤ Cardinal.lift.{w} (Cardinal.mk J) := by
  obtain ⟨A, _, _, b, f, -⟩ := he
  let ψ : V →+ A :=
    { toFun := fun x => PowerSeriesModule.coeff 0 (f.symm x)
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun x y => by rw [map_add, PowerSeriesModule.coeff_add] }
  have hψ : ∀ (a : k) (x : V), ψ ((C a : k⟦X⟧) • x) = a • ψ x := fun a x => by
    change PowerSeriesModule.coeff 0 (f.symm _) = _
    rw [map_smul, PowerSeriesModule.coeff_zero_C_smul]
    rfl
  have hli : LinearIndependent k fun i => ψ (v i) := by
    refine linearIndependent_iff.2 fun c hc => hv c ?_
    have h0 : ψ (c.sum fun i a => (C a : k⟦X⟧) • v i) = 0 := by
      rw [Finsupp.sum, map_sum, ← hc, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ => hψ _ _
    obtain ⟨y, hy⟩ := PowerSeriesModule.exists_eq_X_smul_of_coeff_zero h0
    rw [← f.apply_symm_apply (c.sum fun i a => (C a : k⟦X⟧) • v i), hy, map_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  have h := hli.cardinal_lift_le_rank
  rwa [← b.mk_eq_rank''] at h

/-- In a module `V` with a countable topological basis, every family of elements that is linearly
independent over `k` modulo `h V` is countable. -/
theorem countable_of_independent_mod_X {J : Type v} [Countable J] {e : J → V}
    (he : IsTopologicalBasis (k := k) e) {ι : Type w} (v : ι → V)
    (hv : ∀ c : ι →₀ k, (c.sum fun i a => (C a : k⟦X⟧) • v i) ∈
      (Ideal.span {(X : k⟦X⟧)} • ⊤ : Submodule k⟦X⟧ V) → c = 0) :
    Countable ι :=
  Cardinal.mk_le_aleph0_iff.1 (Cardinal.lift_le_aleph0.1
    ((he.lift_mk_le_of_independent_mod_X v hv).trans
      (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0)))

end Module.IsTopologicalBasis

namespace Hadic.FormalSeries

section Module

variable {k : Type u} [Field k] {S : Type v} [Ring S] [Algebra k S]

/-- The algebra `S[[h]]` of formal series over a `k`-algebra `S` is, as a module over `k⟦h⟧`,
the module of formal series with coefficients in the `k`-vector space `S`. -/
def powerSeriesModuleEquiv : PowerSeriesModule k S ≃ₗ[k⟦X⟧] FormalSeries S where
  toFun x := toPowerSeries.symm (PowerSeries.mk fun n => PowerSeriesModule.coeff n x)
  invFun y := PowerSeriesModule.ofCoeffs fun n => coeff n (toPowerSeries y)
  left_inv x := PowerSeriesModule.ext_coeff fun n => by
    rw [PowerSeriesModule.coeff_ofCoeffs, RingEquiv.apply_symm_apply, coeff_mk]
  right_inv y := toPowerSeries.injective (PowerSeries.ext fun n => by
    rw [RingEquiv.apply_symm_apply, coeff_mk, PowerSeriesModule.coeff_ofCoeffs])
  map_add' x y := toPowerSeries.injective (PowerSeries.ext fun n => by
    rw [map_add, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply, map_add, coeff_mk, coeff_mk, coeff_mk,
      PowerSeriesModule.coeff_add])
  map_smul' p x := toPowerSeries.injective (PowerSeries.ext fun n => by
    rw [RingHom.id_apply, toPowerSeries_smul, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply, coeff_mk, PowerSeriesModule.coeff_smul, coeff_mul]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [coeff_map, coeff_mk, Algebra.smul_def])

/-- The identification of `S[[h]]` with the module of formal series carries constant series to
constant series. -/
theorem powerSeriesModuleEquiv_const (s : S) :
    powerSeriesModuleEquiv (PowerSeriesModule.const (k := k) s) = const s :=
  toPowerSeries.injective (PowerSeries.ext fun n => by
    rw [toPowerSeries_const, coeff_C]
    change coeff n (toPowerSeries (toPowerSeries.symm (PowerSeries.mk fun m =>
      PowerSeriesModule.coeff m (PowerSeriesModule.const (k := k) s)))) = _
    rw [RingEquiv.apply_symm_apply, coeff_mk, PowerSeriesModule.coeff_const])

/-- The algebra `S[[h]]` is topologically free as a module over `k⟦h⟧`. -/
theorem topologicallyFree : Module.TopologicallyFree k (FormalSeries S) :=
  ⟨S, inferInstance, inferInstance, ⟨powerSeriesModuleEquiv⟩⟩

/-- Two linear maps from `S[[h]]` to a separated module that agree on the constant series are
equal: every series is a constant plus a multiple of `h`. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N] {f g : FormalSeries S →ₗ[k⟦X⟧] N}
    (h : ∀ s : S, f (const s) = g (const s)) : f = g := by
  refine LinearMap.ext fun a => sub_eq_zero.1
    ((isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_)
  induction n generalizing a with
  | zero => exact ⟨f a - g a, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    obtain ⟨a', ha'⟩ := exists_eq_const_add_smul (k := k) a
    obtain ⟨z, hz⟩ := ih a'
    refine ⟨z, ?_⟩
    rw [ha', map_add, map_add, h, add_sub_add_left_eq_sub, map_smul, map_smul, ← smul_sub, hz,
      smul_smul, pow_succ']

end Module

end Hadic.FormalSeries

namespace Hadic

/-- The algebra `k[G][[h]]` of formal series over the group algebra of a group `G`. -/
abbrev GroupSeries (k : Type u) [Field k] (G : Type v) [Group G] : Type max u v :=
  FormalSeries (MonoidAlgebra k G)

namespace GroupSeries

open FormalSeries

variable (k : Type u) [Field k] (G : Type v) [Group G]

/-- The elements of a group `G` as constant series of `k[G][[h]]`. -/
def groupLike : G →* GroupSeries k G :=
  (const (S := MonoidAlgebra k G)).toMonoidHom.comp (MonoidAlgebra.of k G)

variable {k G} in
/-- Two linear maps from `k[G][[h]]` to a separated module that agree on the elements of `G`
are equal. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N] {f g : GroupSeries k G →ₗ[k⟦X⟧] N}
    (h : ∀ x : G, f (groupLike k G x) = g (groupLike k G x)) : f = g := by
  refine FormalSeries.linearMap_ext fun s => ?_
  induction s using MonoidAlgebra.induction_on with
  | of x => exact h x
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul r a ha => rw [const_smul, map_smul, map_smul, ha]

variable {k G} in
/-- Two linear maps from `k[G][[h]]` to a completion that agree on the elements of `G` are
equal. -/
theorem linearMap_ext_completion {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M]
    {f g : GroupSeries k G →ₗ[k⟦X⟧] AdicCompletion (Ideal.span {(X : k⟦X⟧)}) M}
    (h : ∀ x : G, f (groupLike k G x) = g (groupLike k G x)) : f = g := by
  have := AdicCompletion.isAdicComplete (M := M) (Submodule.fg_span_singleton (X : k⟦X⟧))
  exact linearMap_ext h

/-- The algebra map `k[G][[h]] → k[G][[h]] ⊗̂ k[G][[h]]` with `x ↦ x ⊗ x` for `x` in `G`, the
completed tensor product taken as an algebra. -/
def comulHom : GroupSeries k G →ₐ[k⟦X⟧] completedTensor k (GroupSeries k G) (GroupSeries k G) :=
  liftHom
    (MonoidAlgebra.liftNCRingHom ((algebraMap k⟦X⟧ _).comp (C : k →+* k⟦X⟧))
      (((toCompletion k _ : _ →ₐ[k⟦X⟧] completedTensor k (GroupSeries k G) (GroupSeries k G)) :
          _ →* _).comp
        { toFun := fun x => groupLike k G x ⊗ₜ[k⟦X⟧] groupLike k G x
          map_one' := by rw [map_one, Algebra.TensorProduct.one_def]
          map_mul' := fun x y => by rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul] })
      fun x y => Algebra.commute_algebraMap_left _ _)
    fun c => by
      rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.liftNCRingHom_single,
        map_one, mul_one]
      rfl

/-- The comultiplication of `k[G][[h]]`: the linear map to the completed tensor square with
`x ↦ x ⊗ x` for `x` in `G`. -/
def comul : GroupSeries k G →ₗ[k⟦X⟧]
    AdicCompletion (Ideal.span {(X : k⟦X⟧)}) (GroupSeries k G ⊗[k⟦X⟧] GroupSeries k G) :=
  (completionEquivAdicCompletion k _).toLinearMap ∘ₗ (comulHom k G).toLinearMap

/-- The comultiplication of `k[G][[h]]` on an element of `G`. -/
theorem comul_groupLike (x : G) :
    comul k G (groupLike k G x) =
      AdicCompletion.of _ _ (groupLike k G x ⊗ₜ[k⟦X⟧] groupLike k G x) := by
  change completionEquivAdicCompletion k _ (comulHom k G (const (MonoidAlgebra.of k G x))) = _
  rw [comulHom, liftHom_const, MonoidAlgebra.of_apply, MonoidAlgebra.liftNCRingHom_single,
    map_one, one_mul]
  rfl

/-- The counit of `k[G][[h]]`: the algebra map to `k⟦h⟧` with `x ↦ 1` for `x` in `G`. -/
def counit : GroupSeries k G →ₐ[k⟦X⟧] k⟦X⟧ :=
  liftHom ((C : k →+* k⟦X⟧).comp (FormalSeries.groupCounit k G).toRingHom) fun c => by
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    rfl

/-- The counit of `k[G][[h]]` on an element of `G`. -/
theorem counit_groupLike (x : G) : counit k G (groupLike k G x) = 1 := by
  change counit k G (const (MonoidAlgebra.of k G x)) = 1
  rw [counit, liftHom_const, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    groupCounit_of, map_one]

/-- The antipode of `k[G][[h]]`: the linear map with `x ↦ x⁻¹` for `x` in `G`. -/
def antipode : GroupSeries k G →ₗ[k⟦X⟧] GroupSeries k G :=
  mapLinear (groupAntipode k (1 : G))

/-- The antipode of `k[G][[h]]` on an element of `G`. -/
theorem antipode_groupLike (x : G) :
    antipode k G (groupLike k G x) = groupLike k G x⁻¹ := by
  change mapLinear (groupAntipode k (1 : G)) (const (MonoidAlgebra.of k G x)) = _
  rw [mapLinear_const, groupAntipode_of, one_mul, inv_one, mul_one]
  rfl

/-- The antipode of `k[G][[h]]` is an involution. -/
theorem antipode_antipode (a : GroupSeries k G) : antipode k G (antipode k G a) = a := by
  have h : antipode k G ∘ₗ antipode k G = LinearMap.id :=
    linearMap_ext fun x => by
      rw [LinearMap.comp_apply, antipode_groupLike, antipode_groupLike, inv_inv,
        LinearMap.id_apply]
  exact LinearMap.congr_fun h a

/-- The antipode of `k[G][[h]]` is bijective. -/
theorem antipode_bijective : Function.Bijective (antipode k G) :=
  Function.Involutive.bijective (antipode_antipode k G)

/-- The comultiplication of `k[G][[h]]` is coassociative. -/
theorem coassoc (a : GroupSeries k G) :
    map (TensorProduct.assoc _ (GroupSeries k G) (GroupSeries k G) (GroupSeries k G)).toLinearMap
        (tensorMap (comul k G) (AdicCompletion.of _ (GroupSeries k G)) (comul k G a)) =
      tensorMap (AdicCompletion.of _ (GroupSeries k G)) (comul k G) (comul k G a) := by
  have key : (map (TensorProduct.assoc _ (GroupSeries k G) (GroupSeries k G)
        (GroupSeries k G)).toLinearMap ∘ₗ
      tensorMap (comul k G) (AdicCompletion.of _ (GroupSeries k G)) ∘ₗ comul k G :
      GroupSeries k G →ₗ[k⟦X⟧] AdicCompletion (Ideal.span {(X : k⟦X⟧)})
        (GroupSeries k G ⊗[k⟦X⟧] (GroupSeries k G ⊗[k⟦X⟧] GroupSeries k G))) =
      tensorMap (AdicCompletion.of _ (GroupSeries k G)) (comul k G) ∘ₗ comul k G := by
    refine linearMap_ext_completion fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, comul_groupLike,
      tensorMap_of_tmul, tensorMap_of_tmul, comul_groupLike, tensor_of_tmul_of,
      tensor_of_tmul_of, map_of]
    rfl
  exact LinearMap.congr_fun key a

/-- The comultiplication of `k[G][[h]]` preserves the unit. -/
theorem comul_one :
    comul k G 1 = AdicCompletion.of _ (GroupSeries k G ⊗[k⟦X⟧] GroupSeries k G)
      (1 ⊗ₜ[k⟦X⟧] 1) := by
  have h := comul_groupLike k G 1
  rwa [map_one] at h

/-- The comultiplication of `k[G][[h]]` is multiplicative. -/
theorem comul_mul (a b : GroupSeries k G) :
    comul k G (a * b) = map (LinearMap.mul' k⟦X⟧ (GroupSeries k G ⊗[k⟦X⟧] GroupSeries k G))
      (tensor _ _ (comul k G a ⊗ₜ comul k G b)) := by
  have h1 : ∀ x : G, (comul k G ∘ₗ LinearMap.mulLeft k⟦X⟧ (groupLike k G x) :
      GroupSeries k G →ₗ[k⟦X⟧] AdicCompletion (Ideal.span {(X : k⟦X⟧)})
        (GroupSeries k G ⊗[k⟦X⟧] GroupSeries k G)) =
      map (LinearMap.mul' k⟦X⟧ (GroupSeries k G ⊗[k⟦X⟧] GroupSeries k G)) ∘ₗ tensor _ _ ∘ₗ
        TensorProduct.mk k⟦X⟧ _ _ (comul k G (groupLike k G x)) ∘ₗ comul k G := fun x => by
    refine linearMap_ext_completion fun y => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, ← map_mul, comul_groupLike, comul_groupLike, comul_groupLike,
      TensorProduct.mk_apply, tensor_of_tmul_of, map_of, LinearMap.mul'_apply,
      Algebra.TensorProduct.tmul_mul_tmul, map_mul]
  have h2 : (comul k G ∘ₗ LinearMap.mulRight k⟦X⟧ b :
      GroupSeries k G →ₗ[k⟦X⟧] AdicCompletion (Ideal.span {(X : k⟦X⟧)})
        (GroupSeries k G ⊗[k⟦X⟧] GroupSeries k G)) =
      map (LinearMap.mul' k⟦X⟧ (GroupSeries k G ⊗[k⟦X⟧] GroupSeries k G)) ∘ₗ tensor _ _ ∘ₗ
        (TensorProduct.mk k⟦X⟧ _ _).flip (comul k G b) ∘ₗ comul k G := by
    refine linearMap_ext_completion fun x => ?_
    exact LinearMap.congr_fun (h1 x) b
  exact LinearMap.congr_fun h2 a

/-- The left counit law of `k[G][[h]]`. -/
theorem counit_left (a : GroupSeries k G) :
    map (TensorProduct.lid _ (GroupSeries k G)).toLinearMap
        (tensorMap (AdicCompletion.of _ _ ∘ₗ (counit k G).toLinearMap)
          (AdicCompletion.of _ (GroupSeries k G)) (comul k G a)) =
      AdicCompletion.of _ (GroupSeries k G) a := by
  have key : (map (TensorProduct.lid k⟦X⟧ (GroupSeries k G)).toLinearMap ∘ₗ
      tensorMap (AdicCompletion.of _ k⟦X⟧ ∘ₗ (counit k G).toLinearMap)
        (AdicCompletion.of _ (GroupSeries k G)) ∘ₗ comul k G :
      GroupSeries k G →ₗ[k⟦X⟧] AdicCompletion (Ideal.span {(X : k⟦X⟧)}) (GroupSeries k G)) =
      AdicCompletion.of _ (GroupSeries k G) := by
    refine linearMap_ext_completion fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, comul_groupLike, tensorMap_of_tmul,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, counit_groupLike, tensor_of_tmul_of, map_of,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul]
  exact LinearMap.congr_fun key a

/-- The right counit law of `k[G][[h]]`. -/
theorem counit_right (a : GroupSeries k G) :
    map (TensorProduct.rid _ (GroupSeries k G)).toLinearMap
        (tensorMap (AdicCompletion.of _ (GroupSeries k G))
          (AdicCompletion.of _ _ ∘ₗ (counit k G).toLinearMap) (comul k G a)) =
      AdicCompletion.of _ (GroupSeries k G) a := by
  have key : (map (TensorProduct.rid k⟦X⟧ (GroupSeries k G)).toLinearMap ∘ₗ
      tensorMap (AdicCompletion.of _ (GroupSeries k G))
        (AdicCompletion.of _ k⟦X⟧ ∘ₗ (counit k G).toLinearMap) ∘ₗ comul k G :
      GroupSeries k G →ₗ[k⟦X⟧] AdicCompletion (Ideal.span {(X : k⟦X⟧)}) (GroupSeries k G)) =
      AdicCompletion.of _ (GroupSeries k G) := by
    refine linearMap_ext_completion fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, comul_groupLike, tensorMap_of_tmul,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, counit_groupLike, tensor_of_tmul_of, map_of,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul]
  exact LinearMap.congr_fun key a

/-- The antipode identity `μ (S ⊗ id) Δ = η ε` of `k[G][[h]]`. -/
theorem antipode_left (a : GroupSeries k G) :
    map (LinearMap.mul' _ (GroupSeries k G))
        (tensorMap (AdicCompletion.of _ (GroupSeries k G) ∘ₗ antipode k G)
          (AdicCompletion.of _ (GroupSeries k G)) (comul k G a)) =
      AdicCompletion.of _ (GroupSeries k G) (algebraMap _ (GroupSeries k G) (counit k G a)) := by
  have key : (map (LinearMap.mul' k⟦X⟧ (GroupSeries k G)) ∘ₗ
      tensorMap (AdicCompletion.of _ (GroupSeries k G) ∘ₗ antipode k G)
        (AdicCompletion.of _ (GroupSeries k G)) ∘ₗ comul k G :
      GroupSeries k G →ₗ[k⟦X⟧] AdicCompletion (Ideal.span {(X : k⟦X⟧)}) (GroupSeries k G)) =
      AdicCompletion.of _ (GroupSeries k G) ∘ₗ Algebra.linearMap k⟦X⟧ (GroupSeries k G) ∘ₗ
        (counit k G).toLinearMap := by
    refine linearMap_ext_completion fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      comul_groupLike, tensorMap_of_tmul, LinearMap.comp_apply, antipode_groupLike,
      tensor_of_tmul_of, map_of, LinearMap.mul'_apply, ← map_mul, inv_mul_cancel, map_one,
      AlgHom.toLinearMap_apply, counit_groupLike, Algebra.linearMap_apply,
      map_one (algebraMap k⟦X⟧ (GroupSeries k G))]
  exact LinearMap.congr_fun key a

/-- The antipode identity `μ (id ⊗ S) Δ = η ε` of `k[G][[h]]`. -/
theorem antipode_right (a : GroupSeries k G) :
    map (LinearMap.mul' _ (GroupSeries k G))
        (tensorMap (AdicCompletion.of _ (GroupSeries k G))
          (AdicCompletion.of _ (GroupSeries k G) ∘ₗ antipode k G) (comul k G a)) =
      AdicCompletion.of _ (GroupSeries k G) (algebraMap _ (GroupSeries k G) (counit k G a)) := by
  have key : (map (LinearMap.mul' k⟦X⟧ (GroupSeries k G)) ∘ₗ
      tensorMap (AdicCompletion.of _ (GroupSeries k G))
        (AdicCompletion.of _ (GroupSeries k G) ∘ₗ antipode k G) ∘ₗ comul k G :
      GroupSeries k G →ₗ[k⟦X⟧] AdicCompletion (Ideal.span {(X : k⟦X⟧)}) (GroupSeries k G)) =
      AdicCompletion.of _ (GroupSeries k G) ∘ₗ Algebra.linearMap k⟦X⟧ (GroupSeries k G) ∘ₗ
        (counit k G).toLinearMap := by
    refine linearMap_ext_completion fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      comul_groupLike, tensorMap_of_tmul, LinearMap.comp_apply, antipode_groupLike,
      tensor_of_tmul_of, map_of, LinearMap.mul'_apply, ← map_mul, mul_inv_cancel, map_one,
      AlgHom.toLinearMap_apply, counit_groupLike, Algebra.linearMap_apply,
      map_one (algebraMap k⟦X⟧ (GroupSeries k G))]
  exact LinearMap.congr_fun key a

/-- The elements of `G` are linearly independent over `k` modulo `h` in `k[G][[h]]`. -/
theorem eq_zero_of_sum_groupLike_mem (c : G →₀ k)
    (hc : (c.sum fun x a => (C a : k⟦X⟧) • groupLike k G x) ∈
      (Ideal.span {(X : k⟦X⟧)} • ⊤ : Submodule k⟦X⟧ (GroupSeries k G))) : c = 0 := by
  let Φ : GroupSeries k G →+ (G →₀ k) :=
    { toFun := fun y => (coeff 0 (toPowerSeries y)).coeff
      map_zero' := by rw [map_zero, map_zero]; rfl
      map_add' := fun y z => by rw [map_add, map_add]; rfl }
  have h1 : ∀ (x : G) (a : k), Φ ((C a : k⟦X⟧) • groupLike k G x) = Finsupp.single x a := by
    intro x a
    change (coeff 0 (toPowerSeries ((C a : k⟦X⟧) • const (MonoidAlgebra.of k G x)))).coeff = _
    rw [← const_smul, toPowerSeries_const, coeff_zero_C, MonoidAlgebra.of_apply,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rfl
  obtain ⟨z, hz⟩ := (mem_span_pow_smul_top (X : k⟦X⟧) (n := 1)).1 (by rwa [pow_one])
  have h2 : Φ ((X : k⟦X⟧) ^ 1 • z) = 0 := by
    change (coeff 0 (toPowerSeries ((X : k⟦X⟧) ^ 1 • z))).coeff = 0
    rw [toPowerSeries_X_pow_smul, pow_one, coeff_zero_X_mul]
    rfl
  have h3 : Φ (c.sum fun x a => (C a : k⟦X⟧) • groupLike k G x) = c := by
    rw [Finsupp.sum, map_sum]
    conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    exact Finset.sum_congr rfl fun x _ => h1 x _
  rw [← h3, hz, h2]

/-- The elements of `G` form a topological basis of `k[G][[h]]`. -/
theorem isTopologicalBasis_groupLike :
    Module.IsTopologicalBasis (k := k) fun x : ULift.{u} G => groupLike k G x.down :=
  ⟨MonoidAlgebra k G, inferInstance, inferInstance,
    (MonoidAlgebra.basis G k).reindex Equiv.ulift.symm, powerSeriesModuleEquiv, fun x => by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.ulift_apply,
        MonoidAlgebra.basis_apply, powerSeriesModuleEquiv_const]
      rfl⟩

/-- The topological rank of `k[G][[h]]` is the cardinality of `G`. -/
theorem topologicalRank_eq :
    Module.topologicalRank k (GroupSeries k G) = Cardinal.lift.{u} (Cardinal.mk G) := by
  refine le_antisymm
    (csInf_le' ⟨_, _, isTopologicalBasis_groupLike k G, Cardinal.mk_uLift G⟩)
    (le_csInf ⟨_, _, _, isTopologicalBasis_groupLike k G, rfl⟩ ?_)
  rintro c ⟨J, e, he, rfl⟩
  have h := he.lift_mk_le_of_independent_mod_X (groupLike k G)
    (eq_zero_of_sum_groupLike_mem k G)
  rwa [Cardinal.lift_umax.{v, u}, Cardinal.lift_id'.{v, u}] at h

end GroupSeries

end Hadic
