import Canon.Lemmas.Associator.PentagonHexagon.LowDegree
import Canon.Lemmas.DrinfeldCategory.ConstantAction
import Canon.Lemmas.Lie.EnvelopingInjective
import Canon.Lemmas.Quantization.DrinfeldYetter.QuantizedEnveloping
import Canon.Lemmas.Quantization.QuasitriangularDimodule

/-!
# The constraint of dimodules and the associator of a Drinfeld category

`LieBialgebra.Dimodule.assocSeries` is the associativity constraint of the dimodules of a Lie
bialgebra `g`: a Drinfeld associator, evaluated at the infinitesimal braidings.
`TopologicallyFreeLieModule.associator` is the associativity constraint of the modules of a Lie
algebra `G`: the action of a series in `U(G)^{⊗3}`.

The two agree for the dimodules whose coaction comes from a tensor `r` in `g ⊗ g`
(`SharedLemmas.assocSeries_eq_associator`). In general they differ. A series in `U(G)^{⊗3}` acts by
finite sums of tensor products of endomorphisms in every degree
(`SharedLemmas.coeff_actSeries₃_mem_splitEnd`), and the constraint of the dimodule `U(g)` does not
for `δ x = p ⊗ x - x ⊗ p` on an abelian Lie algebra `g` of infinite dimension. So it is the
associator of no series, for no Lie algebra and no three modules
(`SharedLemmas.exists_forall_associator_ne`).
-/

open CategoryTheory TensorProduct LieBialgebra
open UniversalEnvelopingAlgebra (legPair ι)

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option maxSynthPendingDepth 3

namespace SharedLemmas

section Agreement

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {L : LieBialgebra k g} {r : g ⊗[k] g}

/-- If the coactions come from `r`, then the constraint of the dimodules is the associator of the
Drinfeld category at the value of the Drinfeld series at `r + r²¹`. -/
theorem assocSeries_eq_associator
    (ht : LieAlgebra.IsSymmInvariantTensor k (r + TensorProduct.comm k g g r))
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ)
    (X Y Z : TopologicallyFreeLieModule k g) {a : Dimodule L X.V} {b : Dimodule L Y.V}
    {c : Dimodule L Z.V} (ha : a.IsCanonical r) (hb : b.IsCanonical r) (hc : c.IsCanonical r)
    (hX : ∀ x, X.ρ x = PowerSeries.C (a.act x)) (hY : ∀ x, Y.ρ x = PowerSeries.C (b.act x))
    (hZ : ∀ x, Z.ρ x = PowerSeries.C (c.act x)) :
    Dimodule.assocSeries Φ a b c = (TopologicallyFreeLieModule.associator
      (Associator.eval Φ (legPair k g 3 0 1 (r + TensorProduct.comm k g g r))
        (legPair k g 3 1 2 (r + TensorProduct.comm k g g r))) X Y Z).hom.1 := by
  have hA := hΦ.isAlgAssociator_eval ht
  have hu : IsUnit (Associator.eval Φ (legPair k g 3 0 1 (r + TensorProduct.comm k g g r))
      (legPair k g 3 1 2 (r + TensorProduct.comm k g g r))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hA.coeff_zero]
    exact isUnit_one
  refine Eq.trans ?_ (TopologicallyFreeLieModule.assocSeries_eval_of_constant hX hY hZ hu
    hA.invariant).symm
  have h₁₂ : (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap ∘ₗ
      Dimodule.casimir (Dimodule.fst₃ a Y.V Z.V) (Dimodule.snd₃ b X.V Z.V) =
      (TensorProduct.assoc k X.V Y.V Z.V).conj ((TopologicallyFreeLieModule.pairEnd a.act b.act
        (r + TensorProduct.comm k g g r)).rTensor Z.V) ∘ₗ
        (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap := by
    rw [Dimodule.casimir_rTensor, ha.casimir_eq hb, LinearEquiv.conj_apply, LinearMap.comp_assoc,
      LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id]
    rfl
  have h₂₃ : (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap ∘ₗ
      Dimodule.casimir (Dimodule.snd₃ b X.V Z.V) (Dimodule.trd₃ c X.V Y.V) =
      (TopologicallyFreeLieModule.pairEnd b.act c.act
        (r + TensorProduct.comm k g g r)).lTensor X.V ∘ₗ
        (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap := by
    have h := (Dimodule.isHom_assoc_snd (V := X.V) (Z := Z.V) b).casimir
      (Dimodule.isHom_assoc_trd (V := X.V) (W := Y.V) c)
    rw [Dimodule.casimir_lTensor, hb.casimir_eq hc] at h
    exact h
  rw [Dimodule.assocSeries, Dimodule.assocEval, FormalHom.const_comp_ofSeries_eval h₁₂ h₂₃,
    FormalHom.comp_const]
  rfl

end Agreement

section SplitEnd

variable {k : Type*} [CommRing k]

/-- A power series has coefficients in a subalgebra `S` if and only if it comes from a power series
over `S`. -/
theorem mem_range_mapAlgHom_val {E : Type*} [Ring E] [Algebra k E] (S : Subalgebra k E)
    {f : PowerSeries E} :
    f ∈ (PowerSeries.mapAlgHom S.val).range ↔ ∀ n, PowerSeries.coeff n f ∈ S := by
  constructor
  · rintro ⟨f, rfl⟩ n
    change PowerSeries.coeff n (PowerSeries.map S.val.toRingHom f) ∈ S
    rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff n f).2
  · intro h
    refine ⟨PowerSeries.mk fun n => ⟨PowerSeries.coeff n f, h n⟩, ?_⟩
    ext n
    change PowerSeries.coeff n (PowerSeries.map S.val.toRingHom _) = _
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable (k V W) in
/-- The algebra of the finite sums of tensor products of an endomorphism of `V` and one of `W`. -/
noncomputable abbrev splitEnd : Subalgebra k (Module.End k (V ⊗[k] W)) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V) (N := W)).range

theorem rTensor_mem_splitEnd (f : Module.End k V) : LinearMap.rTensor W f ∈ splitEnd k V W :=
  ⟨f ⊗ₜ 1, Module.endTensorEndAlgHom_apply _ _⟩

theorem lTensor_mem_splitEnd (f : Module.End k W) : LinearMap.lTensor V f ∈ splitEnd k V W :=
  ⟨1 ⊗ₜ f, Module.endTensorEndAlgHom_apply _ _⟩

/-- The first factors of the values of an element of `splitEnd k V W` at the tensors `v ⊗ w`, for a
fixed `v`, lie in a finitely generated submodule. -/
theorem exists_fg_of_mem_splitEnd {T : Module.End k (V ⊗[k] W)} (hT : T ∈ splitEnd k V W) (v : V) :
    ∃ P : Submodule k V, P.FG ∧ ∀ (φ : W →ₗ[k] k) (w : W),
      TensorProduct.rid k V (φ.lTensor V (T (v ⊗ₜ w))) ∈ P := by
  obtain ⟨t, rfl⟩ := hT
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⊥, Submodule.fg_bot, fun φ w => by simp⟩
  | tmul f h =>
    refine ⟨Submodule.span k {f v}, Submodule.fg_span_singleton _, fun φ w => ?_⟩
    change TensorProduct.rid k V (φ.lTensor V (TensorProduct.map f h (v ⊗ₜ w))) ∈ _
    simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  | add s t hs ht =>
    obtain ⟨P, hP, hP'⟩ := hs
    obtain ⟨Q, hQ, hQ'⟩ := ht
    refine ⟨P ⊔ Q, hP.sup hQ, fun φ w => ?_⟩
    have h := Submodule.add_mem_sup (hP' φ w) (hQ' φ w)
    rw [← map_add, ← map_add, ← LinearMap.add_apply] at h
    convert h using 4
    exact map_add _ s t

end SplitEnd

section Official

variable {k : Type u} [CommRing k] {G : Type u} [LieRing G] [LieAlgebra k G]
  (X Y Z : TopologicallyFreeLieModule k G)

/-- An element of `U(G)^{⊗3}` acts on three modules by finite sums of tensor products. -/
theorem coeff_act₃_mem_splitEnd (u : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k G) (n : ℕ) :
    PowerSeries.coeff n (TopologicallyFreeLieModule.act₃ X Y Z u) ∈
      splitEnd k X.V (Y.V ⊗[k] Z.V) := by
  revert n
  rw [← mem_range_mapAlgHom_val]
  refine PiTensorProduct.algHom_mem_of_forall_single _ _ (fun i a => ?_) u
  rw [TopologicallyFreeLieModule.act₃, PiTensorProduct.liftCommute_single,
    mem_range_mapAlgHom_val]
  intro n
  fin_cases i
  · exact rTensor_mem_splitEnd (PowerSeries.coeff n (X.act a))
  · exact lTensor_mem_splitEnd (PowerSeries.coeff n (TopologicallyFreeLieModule.actLeg₂ Y Z 0 a))
  · exact lTensor_mem_splitEnd (PowerSeries.coeff n (TopologicallyFreeLieModule.actLeg₂ Y Z 1 a))

/-- A series in `U(G)^{⊗3}` acts on three modules by finite sums of tensor products. -/
theorem coeff_actSeries₃_mem_splitEnd
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k G)) (n : ℕ) :
    PowerSeries.coeff n (TopologicallyFreeLieModule.actSeries₃ X Y Z Ψ) ∈
      splitEnd k X.V (Y.V ⊗[k] Z.V) := by
  rw [TopologicallyFreeLieModule.actSeries₃, PowerSeries.coeff_extend]
  exact Subalgebra.sum_mem _ fun p _ => coeff_act₃_mem_splitEnd X Y Z _ _

end Official

section Value

open PowerSeries Associator in
/-- The term of degree two of a Drinfeld associator with parameter `1` is `[A, B] / 24`. -/
theorem component_two_of_isDrinfeldAssociator {k : Type*} [Field k] [CharZero k]
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) :
    GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) 2 Φ =
      (24⁻¹ : k) • (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 -
        FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0) := by
  have h1 := component_one_eq_zero hΦ.pentagon hΦ.groupLike
  obtain ⟨γ, hγ⟩ := exists_component_two_eq hΦ.groupLike h1
  set A := FreeAlgebra.ι k (0 : Fin 2)
  set B := FreeAlgebra.ι k (1 : Fin 2)
  have hc : (2⁻¹ : ℚ) • (1 : k) = 2⁻¹ := by
    rw [← Algebra.algebraMap_eq_smul_one]; simp
  have hX : expSeries (2⁻¹ : k) A * hexagonSide Φ 2⁻¹ B (-A - B) (-B - (-A - B)) = 1 := by
    have h := hΦ.hexagon
    rw [hc] at h
    rw [show -B - (-A - B) = A by abel, hexagonSide]
    simpa only [mul_assoc] using h
  have h2 := congrArg (coeff 2) hX
  rw [coeff_two_mul' (by simp [KV.coeff_expSeries]) (coeff_zero_hexagonSide hΦ.groupLike _ _ _ _),
    coeff_one_hexagonSide hΦ.groupLike h1, coeff_two_hexagonSide hΦ.groupLike h1 hγ] at h2
  rw [show B + (-A - B) = -A by abel] at h2
  have e1 : ∀ a : FreeAlgebra k (Fin 2), coeff 1 (expSeries (2⁻¹ : k) a) = (2⁻¹ : k) • a :=
    fun a => by simp [KV.coeff_expSeries]
  have e2 : ∀ a : FreeAlgebra k (Fin 2), coeff 2 (expSeries (2⁻¹ : k) a) = (8⁻¹ : k) • (a * a) :=
    fun a => by
      rw [KV.coeff_expSeries, pow_two a]
      congr 1
      norm_num
  rw [e1, e1, e2, e2, coeff_one, if_neg two_ne_zero] at h2
  have h3 : (3 * γ - 8⁻¹) • (A * B - B * A) = 0 := by
    rw [← h2]
    simp only [smul_mul_smul_comm, mul_neg, neg_mul, neg_neg, mul_sub, sub_mul]
    norm_num
    module
  have h4 := congrFun (congrFun (congrArg (FreeAlgebra.lift k
    (![!![0, 1; 0, 0], !![0, 0; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) k)) h3) 0) 0
  have h5 : 3 * γ - 8⁻¹ = 0 := by simpa [A, B] using h4
  rw [hγ, show γ = 24⁻¹ by linear_combination (3⁻¹ : k) * h5]

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The Lie bialgebra structure `δ x = p ⊗ x - x ⊗ p` on an abelian Lie algebra. -/
noncomputable def wedgeBialgebra [IsLieAbelian g] (p : g) : LieBialgebra k g where
  cobracket := TensorProduct.mk k g g p - (TensorProduct.mk k g g).flip p
  cobracket_mem_span x := Submodule.subset_span ⟨p, x, rfl⟩
  coJacobi := by
    ext x
    simp
  cocycle := by
    have h : ∀ (z : g) (t : g ⊗[k] g), ⁅z, t⁆ = 0 := fun z t => by
      induction t using TensorProduct.induction_on with
      | zero => exact lie_zero z
      | tmul u v => rw [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero,
          trivial_lie_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
      | add s t hs ht => rw [lie_add, hs, ht, add_zero]
    ext x y
    change ⁅x, _⁆ - ⁅y, _⁆ -
      (TensorProduct.mk k g g p - (TensorProduct.mk k g g).flip p) ⁅x, y⁆ = 0
    rw [h, h, trivial_lie_zero, map_zero, sub_zero, sub_zero]

/-- The infinitesimal braiding of the last two factors of `U(g)^{⊗3}` at `1 ⊗ 1 ⊗ x`. -/
theorem casimir₂₃_one_one_ι (L : LieBialgebra k g) (x : g) :
    Dimodule.casimir (Dimodule.snd₃ (envDimod L) (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g)) (Dimodule.trd₃ (envDimod L)
        (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g))
        ((1 ⊗ₜ[k] 1) ⊗ₜ[k] ι k x) =
      (TensorProduct.assoc k _ _ _).symm (1 ⊗ₜ[k]
        TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
          (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap (L.cobracket x)) := by
  have h := (Dimodule.isHom_assoc_snd (V := UniversalEnvelopingAlgebra k g)
    (Z := UniversalEnvelopingAlgebra k g) (envDimod L)).casimir
    (Dimodule.isHom_assoc_trd (V := UniversalEnvelopingAlgebra k g)
      (W := UniversalEnvelopingAlgebra k g) (envDimod L))
  rw [Dimodule.casimir_lTensor] at h
  rw [LinearEquiv.eq_symm_apply]
  refine (LinearMap.congr_fun h ((1 ⊗ₜ[k] 1) ⊗ₜ[k] ι k x)).trans ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, casimir_one_tmul_ι]

/-- The term of index two of the constraint of `U(g)` at `1 ⊗ 1 ⊗ x`, for `δ x = p ⊗ x - x ⊗ p`. -/
theorem assocSeries_two_wedgeBialgebra {k : Type u} [Field k] [CharZero k] {g : Type v}
    [LieRing g] [LieAlgebra k g] [IsLieAbelian g]
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) (p x : g) :
    Dimodule.assocSeries Φ (envDimod (wedgeBialgebra (k := k) p)) (envDimod (wedgeBialgebra p))
        (envDimod (wedgeBialgebra p)) 2 ((1 ⊗ₜ[k] 1) ⊗ₜ[k] ι k x) =
      (24⁻¹ : k) • (ι k x ⊗ₜ[k] (ι k p ⊗ₜ[k] ι k p) -
        ι k p ⊗ₜ[k] (ι k x ⊗ₜ[k] ι k p)) := by
  rw [Dimodule.assocSeries, FormalHom.const_comp, LinearMap.comp_apply, FormalHom.ofSeries_apply,
    Dimodule.assocEval, Associator.coeff_eval,
    component_two_of_isDrinfeldAssociator hΦ]
  simp only [map_smul, map_sub, map_mul, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply]
  have hδ : ∀ y : g, (wedgeBialgebra (k := k) p).cobracket y = p ⊗ₜ[k] y - y ⊗ₜ[k] p :=
    fun y => rfl
  rw [casimir₂₃_one_one_ι, Dimodule.casimir_rTensor, LinearMap.rTensor_tmul, casimir_one_tmul_one,
    hδ]
  simp only [map_sub, TensorProduct.map_tmul, tmul_sub, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul]
  erw [casimir_one_tmul_ι, casimir_one_tmul_ι]
  simp [hδ, sub_tmul]

end Value

section Separation

/-- An abelian Lie algebra over a field embeds into its enveloping algebra. -/
theorem ι_injective_of_isLieAbelian {k : Type u} [Field k] {g : Type v} [LieRing g]
    [LieAlgebra k g] [IsLieAbelian g] :
    Function.Injective (ι k : g → UniversalEnvelopingAlgebra k g) :=
  UniversalEnvelopingAlgebra.ι_injective_of_lieHom
    { SymmetricAlgebra.ι k g with
      map_lie' := fun {x y} => by
        change SymmetricAlgebra.ι k g ⁅x, y⁆ = _
        rw [trivial_lie_zero, map_zero, Ring.lie_def, mul_comm, sub_self] }
    (SymmetricAlgebra.ι_injective k g)

variable {k : Type u} [Field k] [CharZero k]

/-- If the constraint of the dimodule `U(g)` for `δ x = p ⊗ x - x ⊗ p`, with `p ≠ 0`, is the
associator of a Drinfeld category, for any Lie algebra, any series and any three modules, then `g`
has finite dimension. -/
theorem finite_of_associator_eq {g : Type u} [LieRing g] [LieAlgebra k g] [IsLieAbelian g] {p : g}
    (hp : p ≠ 0) {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) {G : Type u} [LieRing G] [LieAlgebra k G]
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k G))
    (X Y Z : TopologicallyFreeLieModule k G) (e₁ : X.V ≃ₗ[k] UniversalEnvelopingAlgebra k g)
    (e₂ : Y.V ≃ₗ[k] UniversalEnvelopingAlgebra k g) (e₃ : Z.V ≃ₗ[k] UniversalEnvelopingAlgebra k g)
    (h : ∀ n, TensorProduct.map e₁.toLinearMap (TensorProduct.map e₂.toLinearMap e₃.toLinearMap) ∘ₗ
        (TopologicallyFreeLieModule.associator Ψ X Y Z).hom.1 n =
      Dimodule.assocSeries Φ (envDimod (wedgeBialgebra (k := k) p)) (envDimod (wedgeBialgebra p))
          (envDimod (wedgeBialgebra p)) n ∘ₗ
        TensorProduct.map (TensorProduct.map e₁.toLinearMap e₂.toLinearMap) e₃.toLinearMap) :
    Module.Finite k g := by
  have hp' : ι k p ≠ 0 := fun h0 => hp (ι_injective_of_isLieAbelian (h0.trans (map_zero _).symm))
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k hp'
  set A := PowerSeries.coeff 2 (TopologicallyFreeLieModule.actSeries₃ X Y Z
    (TopologicallyFreeLieModule.assocUnit Ψ))
  obtain ⟨P, hP, hP'⟩ := exists_fg_of_mem_splitEnd (T := A)
    (coeff_actSeries₃_mem_splitEnd X Y Z _ 2) (e₁.symm 1)
  let φ : Y.V ⊗[k] Z.V →ₗ[k] k := LinearMap.mul' k k ∘ₗ
    TensorProduct.map (ψ ∘ₗ e₂.toLinearMap) (ψ ∘ₗ e₃.toLinearMap)
  have hφ : e₁.toLinearMap ∘ₗ (TensorProduct.rid k X.V).toLinearMap ∘ₗ φ.lTensor X.V =
      (TensorProduct.rid k _).toLinearMap ∘ₗ
        (LinearMap.mul' k k ∘ₗ TensorProduct.map ψ ψ).lTensor _ ∘ₗ
          TensorProduct.map e₁.toLinearMap (TensorProduct.map e₂.toLinearMap e₃.toLinearMap) := by
    ext a b c
    simp [φ]
  have hmem : ∀ x : g, ι k x ∈ P.map e₁.toLinearMap ⊔ Submodule.span k {ι k p} := by
    intro x
    have hT : TensorProduct.map e₁.toLinearMap
        (TensorProduct.map e₂.toLinearMap e₃.toLinearMap)
        (A (e₁.symm 1 ⊗ₜ[k] (e₂.symm 1 ⊗ₜ[k] e₃.symm (ι k x)))) =
        (24⁻¹ : k) • (ι k x ⊗ₜ[k] (ι k p ⊗ₜ[k] ι k p) -
          ι k p ⊗ₜ[k] (ι k x ⊗ₜ[k] ι k p)) := by
      refine Eq.trans ?_ ((LinearMap.congr_fun (h 2)
        ((e₁.symm 1 ⊗ₜ[k] e₂.symm 1) ⊗ₜ[k] e₃.symm (ι k x))).trans ?_)
      · change _ = TensorProduct.map e₁.toLinearMap
          (TensorProduct.map e₂.toLinearMap e₃.toLinearMap)
          (TopologicallyFreeLieModule.assocSeries Ψ X Y Z 2
            ((e₁.symm 1 ⊗ₜ[k] e₂.symm 1) ⊗ₜ[k] e₃.symm (ι k x)))
        rw [TopologicallyFreeLieModule.assocSeries, FormalHom.comp_const]
        rfl
      · refine Eq.trans (congrArg (Dimodule.assocSeries Φ (envDimod (wedgeBialgebra (k := k) p))
          (envDimod (wedgeBialgebra p)) (envDimod (wedgeBialgebra p)) 2) ?_)
          (assocSeries_two_wedgeBialgebra hΦ p x)
        change (e₁ (e₁.symm 1) ⊗ₜ[k] e₂ (e₂.symm 1)) ⊗ₜ[k] e₃ (e₃.symm (ι k x)) = _
        rw [e₁.apply_symm_apply, e₂.apply_symm_apply, e₃.apply_symm_apply]
    have h24 : (24⁻¹ : k) ≠ 0 := by simp
    have hx : ι k x = (24⁻¹ : k)⁻¹ • e₁ (TensorProduct.rid k X.V (φ.lTensor X.V
        (A (e₁.symm 1 ⊗ₜ[k] (e₂.symm 1 ⊗ₜ[k] e₃.symm (ι k x)))))) + ψ (ι k x) • ι k p := by
      have h1 := LinearMap.congr_fun hφ (A (e₁.symm 1 ⊗ₜ[k] (e₂.symm 1 ⊗ₜ[k] e₃.symm (ι k x))))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
      rw [h1, hT]
      simp only [map_smul, map_sub, LinearMap.lTensor_tmul, LinearMap.comp_apply,
        TensorProduct.map_tmul, LinearMap.mul'_apply, hψ, TensorProduct.rid_tmul, mul_one, one_smul,
        inv_smul_smul₀ h24, sub_add_cancel]
    rw [hx]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hP' _ _)))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have := Module.Finite.iff_fg.mpr
    ((hP.map e₁.toLinearMap).sup (Submodule.fg_span_singleton (ι k p)))
  exact Module.Finite.of_injective (LinearMap.codRestrict _ (ι k : g →ₗ⁅k⁆ _).toLinearMap hmem)
    fun x y hxy => ι_injective_of_isLieAbelian (congrArg Subtype.val hxy)

variable (k) in
/-- There is a Lie bialgebra for which the constraint of the dimodule `U(g)` is not the associator
of any Drinfeld category, up to linear isomorphisms. -/
theorem exists_forall_associator_ne {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) :
    ∃ (g : Type u) (_ : LieRing g) (_ : LieAlgebra k g) (L : LieBialgebra k g),
      ∀ (G : Type u) [LieRing G] [LieAlgebra k G]
        (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k G))
        (X Y Z : TopologicallyFreeLieModule k G) (e₁ : X.V ≃ₗ[k] UniversalEnvelopingAlgebra k g)
        (e₂ : Y.V ≃ₗ[k] UniversalEnvelopingAlgebra k g)
        (e₃ : Z.V ≃ₗ[k] UniversalEnvelopingAlgebra k g),
        ∃ n, TensorProduct.map e₁.toLinearMap
            (TensorProduct.map e₂.toLinearMap e₃.toLinearMap) ∘ₗ
              (TopologicallyFreeLieModule.associator Ψ X Y Z).hom.1 n ≠
          Dimodule.assocSeries Φ (envDimod L) (envDimod L) (envDimod L) n ∘ₗ
            TensorProduct.map (TensorProduct.map e₁.toLinearMap e₂.toLinearMap)
              e₃.toLinearMap := by
  have : IsLieAbelian (Polynomial k) := ⟨fun x y => by rw [Ring.lie_def, mul_comm, sub_self]⟩
  refine ⟨Polynomial k, inferInstance, inferInstance, wedgeBialgebra 1,
    fun G _ _ Ψ X Y Z e₁ e₂ e₃ => ?_⟩
  by_contra! h
  exact Polynomial.not_finite (finite_of_associator_eq one_ne_zero hΦ Ψ X Y Z e₁ e₂ e₃ h)

end Separation

end SharedLemmas
