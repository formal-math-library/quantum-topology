import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.HorizontalCokernel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.LogarithmicOperator
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.PolynomialCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.HochschildSerre

/-!
# Forms with coefficients in polynomials in a logarithm

Let a product `G × H` of Lie rings over a field of characteristic zero act on a ring `B` and on an
equivariant `B`-module `V`, and let `u` be a unit of `B`.  Adjoin the logarithm of `u`, a variable
whose derivative by `x` is `x(u) / u`.  Suppose that a combination `D` of the actions of central
elements of `H` takes `u` to one, and that `V` is obtained by inverting `u` on a submodule `W` on
which `D` is locally nilpotent.  Then the forms with values in `W` have the cohomology of those with
values in the polynomials in the logarithm with coefficients in `V`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Fibres.logCocycle`: the logarithmic derivatives of a unit.
* `SatakeTheory.CoarseFunctor.Fibres.quasiIso_constants_comp`: the quasi-isomorphism.
-/

universe u v v' w t

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm

noncomputable section

namespace SatakeTheory.CoarseFunctor.Fibres

open PolynomialExtension

section Derivation

variable {A L S : Type*} [CommRing S] [LieRing L] [LieRingModule L S] [IsEquivariantModule S L S]

theorem lie_mul (x : L) (a b : S) : ⁅x, a * b⁆ = ⁅x, a⁆ * b + a * ⁅x, b⁆ :=
  IsEquivariantModule.lie_smul x a b

theorem lie_one (x : L) : ⁅x, (1 : S)⁆ = 0 := by
  simpa using lie_mul x (1 : S) 1

theorem lie_units_inv (x : L) (u : Sˣ) : ⁅x, (↑u⁻¹ : S)⁆ = -(↑u⁻¹ * ↑u⁻¹ * ⁅x, (u : S)⁆) := by
  have h := lie_mul x (↑u⁻¹ : S) u
  rw [Units.inv_mul, lie_one] at h
  rw [mul_assoc, eq_neg_of_add_eq_zero_right h.symm, mul_neg, neg_neg, mul_left_comm,
    Units.inv_mul, mul_one]

variable [CommRing A] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [Algebra A S]
  [IsFlatConnection A L S]

variable (A L) in
/-- The logarithmic derivatives of a unit. -/
def logCocycle (u : Sˣ) : oneCocycles A L S where
  val :=
    { toFun x := u⁻¹ * ⁅x, (u : S)⁆
      map_add' x y := by rw [add_lie, mul_add]
      map_smul' a x := by rw [IsFlatConnection.smul_lie, mul_smul_comm, RingHom.id_apply] }
  property x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, lie_mul, lie_units_inv, lie_lie]
    ring

theorem logCocycle_apply (u : Sˣ) (x : L) : (logCocycle A L u).1 x = u⁻¹ * ⁅x, (u : S)⁆ :=
  rfl

end Derivation

section Combination

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [Module k L] [LieRingModule L k]
  [LieRinehartRing k L] {V : Type w} [AddCommGroup V] [Module k V] [LieRingModule L V]
  [IsFlatConnection k L V] {ι : Type*} [Fintype ι]

/-- The combination of the actions of elements of a Lie ring with linear maps. -/
def combination (hk : ∀ (x : L) (a : k), ⁅x, a⁆ = 0) (g : ι → Module.End k V) (e : ι → L) :
    Module.End k V where
  toFun v := ∑ i, g i ⁅e i, v⁆
  map_add' v v' := by simp only [lie_add, map_add, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [IsFlatConnection.lie_smul, hk, zero_smul, zero_add, Finset.smul_sum,
      RingHom.id_apply, map_smul]

variable {B : Type*} [CommRing B] [LieRingModule L B] [Module B V] [IsEquivariantModule B L V]
  (hk : ∀ (x : L) (a : k), ⁅x, a⁆ = 0) {g : ι → Module.End k V} {e : ι → L} {u : Bˣ}
  (hgu : ∀ i v, g i (u • v) = u • g i v) (hu : ∀ v, ∑ i, g i (⁅e i, (u : B)⁆ • v) = v)

include hgu hu

theorem combination_smul (v : V) :
    combination hk g e (u • v) = u • combination hk g e v + v := by
  change ∑ i, g i ⁅e i, (u : B) • v⁆ = u • ∑ i, g i ⁅e i, v⁆ + v
  simp only [IsEquivariantModule.lie_smul, map_add, Finset.sum_add_distrib, hu, Finset.smul_sum,
    ← hgu]
  exact add_comm _ _

variable [IsEquivariantModule B L B] [Algebra k B] [IsFlatConnection k L B]

omit [IsEquivariantModule B L V] in
/-- The combination of the actions on polynomials in a logarithm. -/
theorem sum_map_lie (z : PolynomialExtension (fun _ : Unit => logCocycle k L u) V) :
    ∑ i, map _ (g i).toAddMonoidHom ⁅e i, z⁆ = logDeriv u (combination hk g e) _ z := by
  have h (i : ι) (v : V) :
      g i ((logCocycle k L u).1 (e i) • v) = u⁻¹ • g i (⁅e i, (u : B)⁆ • v) := by
    rw [eq_inv_smul_iff, ← hgu, logCocycle_apply, Units.smul_def, smul_smul,
      Units.mul_inv_cancel_left]
  ext m
  change _ = coeff m (map _ _ _ + (↑u⁻¹ : B) • deriv _ V () _)
  simp only [map_sum, coeff_map, coeff_lie, map_add, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_add_distrib, coeff_smul, coeff_deriv, LinearMap.toAddMonoidHom_coe, map_nsmul, h]
  rw [← Finset.smul_sum, ← Finset.smul_sum, hu, smul_comm]
  rfl

variable [CharZero k] [IsScalarTower k B V] {Λ : Type t} [Ring Λ] [Module Λ V] {W : Type w}
  [AddCommGroup W] [Module k W] [LieRingModule L W] [Module Λ W] {j : W →ₗ[k] V}
  (hj : ∀ (x : L) w, j ⁅x, w⁆ = ⁅x, j w⁆)
  (hgj : ∀ i w, g i (j w) ∈ LinearMap.range j) (huj : ∀ w, u • j w ∈ LinearMap.range j)
  (hn : ∀ w, ∃ n, (combination hk g e ^ n) (j w) = 0)
  (hV : ∀ v, ∃ n : ℕ, u ^ (n : ℤ) • v ∈ LinearMap.range j)

include hj hgj huj hn hV

/-- The combination of the actions is bijective on the polynomials in a logarithm modulo `W`. -/
theorem bijective_of_mk_eq
    {f : W →ₗ[k] PolynomialExtension (fun _ : Unit => logCocycle k L u) V}
    (hf : IsHorizontal Λ L f) (hfj : ∀ w, f w = monomial _ 0 (j w))
    {Ω : HorizontalCokernel hf → HorizontalCokernel hf}
    (hΩ : ∀ z, Ω (HorizontalCokernel.mk hf z) =
      HorizontalCokernel.mk hf (∑ i, map _ (g i).toAddMonoidHom ⁅e i, z⁆)) :
    Function.Bijective Ω := by
  have hD := combination_smul (V := V) hk hgu hu
  have hYD : ∀ y ∈ LinearMap.range j, combination hk g e y ∈ LinearMap.range j := by
    rintro _ ⟨w, rfl⟩
    refine sum_mem fun i _ => ?_
    rw [← hj]
    exact hgj i _
  have hYu : ∀ y ∈ LinearMap.range j, u • y ∈ LinearMap.range j := by
    rintro _ ⟨w, rfl⟩
    exact huj w
  have hYn : ∀ y ∈ LinearMap.range j, ∃ n, (combination hk g e ^ n) y = 0 := by
    rintro _ ⟨w, rfl⟩
    exact hn w
  constructor
  · intro n n' h
    obtain ⟨z, rfl⟩ := HorizontalCokernel.mk_surjective _ n
    obtain ⟨z', rfl⟩ := HorizontalCokernel.mk_surjective _ n'
    rw [hΩ, hΩ, ← sub_eq_zero, ← map_sub, sum_map_lie hk hgu hu, sum_map_lie hk hgu hu,
      ← map_sub] at h
    obtain ⟨w, hw⟩ := (HorizontalCokernel.exact_mk _ _).1 h
    obtain ⟨_, ⟨w', rfl⟩, hw'⟩ :=
      exists_monomial_eq_of_logDeriv_eq hD hYD hYu hYn hV ⟨w, rfl⟩ (hw.symm.trans (hfj w))
    rw [← sub_eq_zero, ← map_sub]
    exact (HorizontalCokernel.exact_mk _ _).2 ⟨w', (hfj w').trans hw'⟩
  · intro n
    obtain ⟨z, rfl⟩ := HorizontalCokernel.mk_surjective _ n
    obtain ⟨z, rfl⟩ := logDeriv_surjective hD hYD hYu hYn hV z
    exact ⟨HorizontalCokernel.mk _ z, by rw [hΩ, sum_map_lie hk hgu hu]⟩

end Combination

section Product

/-- A module over a product of Lie rings as one over the second factor. -/
abbrev restrictRightModule (G H M : Type*) [LieRing G] [LieRing H] [AddCommGroup M]
    [LieRingModule (G × H) M] : LieRingModule H M where
  bracket y m := ⁅((0, y) : G × H), m⁆
  add_lie y z m := by rw [← add_lie, Prod.mk_add_mk, add_zero]
  lie_add y := lie_add _
  leibniz_lie y z m := by
    rw [leibniz_lie]
    congr 2
    ext <;> simp

variable {k : Type u} [Field k] [CharZero k] {G : Type v} {H : Type v'} [LieRing G] [LieRing H]
  [Module k G] [Module k H] [LieRingModule (G × H) k] [LieRinehartRing k (G × H)]
  [Module.Finite k (G × H)] {B : Type*} [CommRing B] [Algebra k B] [LieRingModule (G × H) B]
  [IsFlatConnection k (G × H) B] [IsEquivariantModule B (G × H) B]
  {V W : Type w} [AddCommGroup V] [Module B V] [Module k V] [IsScalarTower k B V]
  [LieRingModule (G × H) V] [IsFlatConnection k (G × H) V] [IsEquivariantModule B (G × H) V]
  [AddCommGroup W] [Module k W] [LieRingModule (G × H) W] [IsFlatConnection k (G × H) W]
  {Λ : Type t} [Ring Λ] [Module Λ W] [SMulCommClass k Λ W] [IsHorizontalSMul Λ (G × H) W]
  [Module Λ V] [SMulCommClass k Λ V] [SMulCommClass B Λ V] [IsHorizontalSMul Λ (G × H) V]

/-- **Adjoining a logarithm.** Let `u` be a unit, let `e i` be central elements of `H` and `g i`
linear maps that commute with `H` and with `u`, such that `D = ∑ i, g i ∘ e i` takes `u` to one.
Let `W` be a submodule of `V` that `u` and the `g i` preserve, on which `D` is locally nilpotent,
and such that `V` is obtained from `W` by inverting `u`.  Then the forms with values in `W` have the
cohomology of those with values in the polynomials in the logarithm of `u`. -/
theorem quasiIso_constants_comp (hk : ∀ (x : G × H) (a : k), ⁅x, a⁆ = 0) {u : Bˣ}
    {ι : Type*} [Fintype ι] {g : ι → Module.End k V} {e : ι → H}
    (he : ∀ (y : H) i, ⁅y, e i⁆ = 0)
    (hg : ∀ i (y : H) v, g i ⁅((0, y) : G × H), v⁆ = ⁅((0, y) : G × H), g i v⁆)
    (hgu : ∀ i v, g i (u • v) = u • g i v)
    (hu : ∀ v, ∑ i, g i (⁅((0, e i) : G × H), (u : B)⁆ • v) = v)
    {j : W →ₗ[k] V} (hj : IsHorizontal Λ (G × H) j) (hinj : Function.Injective j)
    (hgj : ∀ i w, g i (j w) ∈ LinearMap.range j) (huj : ∀ w, u • j w ∈ LinearMap.range j)
    (hn : ∀ w, ∃ n, (combination hk g (fun i => ((0, e i) : G × H)) ^ n) (j w) = 0)
    (hV : ∀ v, ∃ n : ℕ, u ^ (n : ℤ) • v ∈ LinearMap.range j) :
    QuasiIso (formsMap ((isHorizontal_constants (Λ := Λ)
      (fun _ : Unit => logCocycle k (G × H) u) V).comp hj)) := by
  refine quasiIso_formsMap _ ((injective_constants _ _).comp hinj) (acyclic_forms_iff.2 ?_)
  have hfg (i : ι) (w : W) : ∃ w', (constants (fun _ : Unit => logCocycle k (G × H) u) V ∘ₗ j) w' =
      map _ (g i).toAddMonoidHom
        ((constants (fun _ : Unit => logCocycle k (G × H) u) V ∘ₗ j) w) := by
    obtain ⟨w', hw'⟩ := hgj i w
    exact ⟨w', (congrArg (monomial _ 0) hw').trans
      (map_monomial (g i).toAddMonoidHom 0 (j w)).symm⟩
  have hgc (i : ι) (y : H) (v : V) : g i ((logCocycle k (G × H) u).1 (0, y) • v) =
      (logCocycle k (G × H) u).1 (0, y) • g i v := by
    have h (v : V) : ⁅((0, y) : G × H), (u : B)⁆ • v =
        ⁅((0, y) : G × H), u • v⁆ - u • ⁅((0, y) : G × H), v⁆ := by
      rw [Units.smul_def, IsEquivariantModule.lie_smul, Units.smul_def, add_sub_cancel_right]
    refine MulAction.injective u ?_
    beta_reduce
    rw [← hgu, logCocycle_apply, Units.smul_def, Units.smul_def, smul_smul, smul_smul,
      Units.mul_inv_cancel_left, h, _root_.map_sub, hg, hgu, hgu, hg, h]
  let N := HorizontalCokernel ((isHorizontal_constants (Λ := Λ)
    (fun _ : Unit => logCocycle k (G × H) u) V).comp hj)
  let T (i : ι) : N →ₗ[k] N :=
    { toFun := HorizontalCokernel.map _ (map _ (g i).toAddMonoidHom) (hfg i)
      map_add' := _root_.map_add _
      map_smul' := fun a n => by
        obtain ⟨z, rfl⟩ := HorizontalCokernel.mk_surjective _ n
        refine congrArg (HorizontalCokernel.mk _) (PolynomialExtension.ext fun m => ?_)
        exact (g i).map_smul a (coeff m z) }
  let : LieRingModule H k := restrictRightModule G H k
  have hk' (y : H) (a : k) : ⁅y, a⁆ = 0 := hk _ a
  have : LieRinehartRing k H :=
    { lie_smul_eq_mul' := fun a b y => by rw [hk', hk', mul_zero]
      leibniz_mul_right' := fun y a b => by rw [hk', hk', hk', smul_zero, zero_mul, add_zero]
      leibniz_smul_right' := fun y z a => by
        have h := congrArg Prod.snd
          (LieRinehartRing.leibniz_smul_right' ((0, y) : G × H) ((0, z) : G × H) a)
        rw [hk] at h
        rw [hk']
        simpa using h }
  let : LieRingModule H N := restrictRightModule G H N
  have : IsFlatConnection k H N :=
    { smul_lie := fun a y n => by
        have h := IsFlatConnection.smul_lie a ((0, y) : G × H) n
        rwa [Prod.smul_mk, smul_zero] at h
      lie_smul := fun y a n => IsFlatConnection.lie_smul ((0, y) : G × H) a n }
  let Ω : N →ₗ[k] N :=
    { toFun := fun n => ∑ i, T i ⁅e i, n⁆
      map_add' := fun n n' => by simp only [lie_add, _root_.map_add, Finset.sum_add_distrib]
      map_smul' := fun a n => by
        simp only [IsFlatConnection.lie_smul, hk', zero_smul, zero_add, Finset.smul_sum,
          RingHom.id_apply, _root_.map_smul] }
  have hΩ : Function.Bijective Ω :=
    bijective_of_mk_eq hk hgu hu hj.map_lie hgj huj hn hV _ (fun w => rfl) fun z =>
      (_root_.map_sum (HorizontalCokernel.mk _) _ _).symm
  have hT : IsInvariantPairing T e := fun y => ⟨0, fun i n => ?_, fun i => by simp [he]⟩
  · exact Spencer.exact_prod (fun _ _ => rfl) hk' (fun m φ => exists_diff_eq hT (fun _ => rfl) hΩ)
      fun φ => eq_zero_of_diff_eq_zero (fun _ => rfl) hΩ.1
  · obtain ⟨z, rfl⟩ := HorizontalCokernel.mk_surjective _ n
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    refine congrArg (HorizontalCokernel.mk _) (PolynomialExtension.ext fun m => ?_)
    change coeff m ⁅((0, y) : G × H), map _ (g i).toAddMonoidHom z⁆ =
      coeff m (map _ (g i).toAddMonoidHom ⁅((0, y) : G × H), z⁆)
    simp only [coeff_lie, coeff_map, _root_.map_add, _root_.map_sum, _root_.map_nsmul,
      LinearMap.toAddMonoidHom_coe, hg, hgc]

end Product

end SatakeTheory.CoarseFunctor.Fibres
