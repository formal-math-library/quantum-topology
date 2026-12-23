import Canon.Lemmas.QuantumAffine.GrothendieckGroup
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelCharacter
import Canon.Lemmas.QuantumGroup.QuantumAffine.TrivialTensor
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules
import Canon.Cluster.ReachableClusters
import Canon.QuantumGroup.HernandezLeclerc.Category
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Classes and tensor products of one-dimensional modules of quantum affine `sl(2)`

For `q_i ≠ q_i⁻¹` trivial modules have one class; the trace of `k` is additive on classes; sign
modules tensor to the product sign; zero modules absorb tensor products.
-/

namespace QuantumGroup

namespace QuantumAffineExampleModules

open QuantumGroup.QuantumAffine _root_.QuantumAffine TensorProduct

/-- Modules of one dimension on which every `k_i` acts as the identity and every `x^±_{i,r}` as
zero have one class. -/
theorem of_eq_of_act_trivial {I : Type} {C : CartanDatum I} {q : ℂˣ}
    (hv : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) (V W : TypeOneModule C q)
    (hV : ∀ (v : V) i, k C q 1 i • v = v ∧ ∀ s r, x C q s i r • v = 0)
    (hW : ∀ (w : W) i, k C q 1 i • w = w ∧ ∀ s r, x C q s i r • w = 0)
    (hVW : Module.finrank ℂ V = Module.finrank ℂ W) :
    RepGroup.of C q V = RepGroup.of C q W := by
  let e : V ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq V W hVW
  have hc : ∀ u : V × W, cHalf C q 1 • u = u := fun u =>
    Prod.ext (V.typeOne.1 _) (W.typeOne.1 _)
  have hN : (loopAction C q (V × W) hc hv).IsStable (LinearMap.graph e.toLinearMap) := by
    refine ⟨fun i n u hu => ?_, fun i n u hu => ?_, fun y u hu => ?_⟩ <;>
      simp only [Submodule.mem_comap, LinearMap.mem_graph_iff, LinearEquiv.coe_coe] at hu ⊢
    · change x C q 1 i n • u.2 = e (x C q 1 i n • u.1)
      rw [(hV _ i).2, (hW _ i).2, map_zero]
    · change x C q (-1) i n • u.2 = e (x C q (-1) i n • u.1)
      rw [(hV _ i).2, (hW _ i).2, map_zero]
    · have h1 := cartan_apply_of_act_trivial hv V hV y u.1
      have h2 := cartan_apply_of_act_trivial hv W hW y u.2
      rcases y with y | y
      · change (loopAction C q W W.typeOne.1 hv).cartan (.inl y) u.2 =
          e ((loopAction C q V V.typeOne.1 hv).cartan (.inl y) u.1)
        rw [h1, h2, map_smul, hu]
      · change (loopAction C q W W.typeOne.1 hv).cartan (.inr y) u.2 =
          e ((loopAction C q V V.typeOne.1 hv).cartan (.inr y) u.1)
        rw [h1, h2, map_smul, hu]
  exact RepGroup.of_congr { e with map_smul' := fun a u => ((LinearMap.mem_graph_iff _ _).mp
    (smul_mem_of_isStable hc hv hN a (u, e u) ((LinearMap.mem_graph_iff _ _).mpr rfl))).symm }

/-- All trivial modules have one class. -/
theorem of_eq_of_isTrivialModule {I : Type} {C : CartanDatum I} {q : ℂˣ}
    (hv : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) (V W : TypeOneModule C q)
    (hV : IsTrivialModule C q V) (hW : IsTrivialModule C q W) :
    RepGroup.of C q V = RepGroup.of C q W :=
  of_eq_of_act_trivial hv V W hV.2 hW.2 (hV.1.trans hW.1.symm)

/-- Where the factors of a tensor product have trivial action, so does the product. -/
theorem act_trivial_of_isTensorProduct {I : Type} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} {q : ℂˣ} (hv : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0)
    {V W T : TypeOneModule C q} (hV : ∀ (v : V) i, k C q 1 i • v = v)
    (hW : ∀ (w : W) i, k C q 1 i • w = w) (h : IsTensorProduct C q V W T) (t : T) (i : I) :
    k C q 1 i • t = t ∧ ∀ s r, x C q s i r • t = 0 := by
  obtain ⟨l, j, -, φ, hφ⟩ := h
  have hk : ∀ i (t : T), k C q 1 i • t = t := by
    intro i t
    obtain ⟨z, rfl⟩ := φ.surjective t
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, smul_zero]
    | tmul v w => rw [(hφ v w).2.2.1, hV v i, hW w i]
    | add a b ha hb => rw [map_add, smul_add, ha, hb]
  refine ⟨hk i t, fun s r => ?_⟩
  by_contra hne
  have h2 := congrArg (fun z : QuantumAffine C q => z • t) (k_mul_x (C := C) (q := q) s i i r)
  simp only [mul_smul, smul_assoc, hk] at h2
  rw [C.cartan_diag] at h2
  have h3 : ((qPow C q i ^ ((s : ℤ) * 2) : ℂˣ) : ℂ) = 1 :=
    (smul_left_injective ℂ hne ((one_smul ℂ _).trans h2)).symm
  refine hv i ?_
  have hz : qPow C q i ^ 2 = 1 := by
    have h4 : qPow C q i ^ ((s : ℤ) * 2) = 1 := Units.ext (by simpa using h3)
    rcases Int.units_eq_one_or s with rfl | rfl
    · rwa [Units.val_one, one_mul] at h4
    · rw [Units.val_neg, Units.val_one, neg_mul, one_mul, zpow_neg, inv_eq_one] at h4
      exact h4
  refine sub_eq_zero.2 (eq_inv_of_mul_eq_one_left ?_)
  rw [← Units.val_mul, ← pow_two, hz, Units.val_one]

/-- A tensor product of two trivial modules is trivial. -/
theorem isTrivialModule_of_isTensorProduct {I : Type} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} {q : ℂˣ} (hv : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0)
    {V W T : TypeOneModule C q} (hV : IsTrivialModule C q V) (hW : IsTrivialModule C q W)
    (h : IsTensorProduct C q V W T) : IsTrivialModule C q T :=
  ⟨by rw [finrank_of_isTensorProduct h, hV.1, hW.1],
    act_trivial_of_isTensorProduct hv (fun v i => (hV.2 v i).1) (fun w i => (hW.2 w i).1) h⟩

/-- The dimension of a direct sum is the sum of the dimensions. -/
theorem finrank_prodModule {I : Type} {C : CartanDatum I} {q : ℂˣ} (V W : TypeOneModule C q) :
    Module.finrank ℂ (prodModule V W) = Module.finrank ℂ V + Module.finrank ℂ W :=
  Module.finrank_prod

/-- The trace of `k_i` is additive on classes. -/
theorem exists_trace {I : Type} (C : CartanDatum I) (q : ℂˣ) (i : I) :
    ∃ ψ : RepGroup C q →+ ℂ, ∀ M : TypeOneModule C q,
      ψ (RepGroup.of C q M) = LinearMap.trace ℂ M (Algebra.lsmul ℂ ℂ M (k C q 1 i)) := by
  let χ : FreeAbelianGroup (TypeOneModule C q) →+ ℂ :=
    FreeAbelianGroup.lift fun M => LinearMap.trace ℂ M (Algebra.lsmul ℂ ℂ M (k C q 1 i))
  have hle : repRelations C q ≤ χ.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨N, M, P, f, g, hf, hg, h, rfl⟩
    let f' : N →ₗ[ℂ] M := f.restrictScalars ℂ
    let g' : M →ₗ[ℂ] P := g.restrictScalars ℂ
    obtain ⟨r, hr⟩ := f'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
    obtain ⟨s, hs⟩ := g'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
    set K := Algebra.lsmul ℂ ℂ M (k C q 1 i)
    set s' : P →ₗ[ℂ] M := (LinearMap.id - f'.comp r).comp s
    have hgf : g'.comp f' = 0 := LinearMap.ext fun x => (h (f x)).2 ⟨x, rfl⟩
    have hid : f'.comp r + s'.comp g' = LinearMap.id := by
      ext m
      have hm : g (m - s (g m)) = 0 := by
        rw [map_sub, show g (s (g m)) = g m from LinearMap.congr_fun hs (g m), sub_self]
      obtain ⟨x, hx⟩ := (h _).1 hm
      have hrx : r (f x) = x := LinearMap.congr_fun hr x
      have e : f (r (m - s (g m))) = m - s (g m) := by rw [← hx, hrx]
      rw [map_sub, map_sub] at e
      change f (r m) + (s (g m) - f (r (s (g m)))) = m
      calc f (r m) + (s (g m) - f (r (s (g m)))) = (f (r m) - f (r (s (g m)))) + s (g m) := by
            abel
        _ = m := by rw [e, sub_add_cancel]
    have hK : LinearMap.trace ℂ M K =
        LinearMap.trace ℂ M (K.comp (f'.comp r)) + LinearMap.trace ℂ M (K.comp (s'.comp g')) := by
      rw [← map_add, ← LinearMap.comp_add, hid, LinearMap.comp_id]
    have hN : LinearMap.trace ℂ M (K.comp (f'.comp r)) =
        LinearMap.trace ℂ N (Algebra.lsmul ℂ ℂ N (k C q 1 i)) := by
      rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm' r (K.comp f')]
      congr 1
      ext x
      simp only [LinearMap.comp_apply, K, Algebra.lsmul_apply]
      change r (k C q 1 i • f x) = k C q 1 i • x
      rw [← f.map_smul]
      exact LinearMap.congr_fun hr (k C q 1 i • x)
    have hP : LinearMap.trace ℂ M (K.comp (s'.comp g')) =
        LinearMap.trace ℂ P (Algebra.lsmul ℂ ℂ P (k C q 1 i)) := by
      rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm' g' (K.comp s')]
      congr 1
      ext p
      simp only [LinearMap.comp_apply, K, Algebra.lsmul_apply]
      change g (k C q 1 i • s' p) = k C q 1 i • p
      rw [g.map_smul]
      congr 1
      change g' (s p - f' (r (s p))) = p
      rw [map_sub, show g' (f' (r (s p))) = 0 from LinearMap.congr_fun hgf _, sub_zero]
      exact LinearMap.congr_fun hs p
    rw [hN, hP] at hK
    simp [χ, K, hK]
  exact ⟨QuotientAddGroup.lift _ χ hle, fun M => FreeAbelianGroup.lift_apply_of _ M⟩

/-- The seed without labels in `ℚ`. -/
def emptySeed : (Fin 0 → ℚ) × Matrix (Fin 0) (∅ : Finset (Fin 0)) ℤ :=
  (![], 0)

/-- The members of the cluster algebra of the empty seed are integers. -/
theorem exists_int_of_mem_emptySeed {a : ℚ}
    (ha : a ∈ Cluster.SkewSymmetrizableSeed.clusterSubring emptySeed) : ∃ n : ℤ, a = n := by
  refine Subring.closure_induction ?_ ⟨0, by simp⟩ ⟨1, by simp⟩ ?_ ?_ ?_ ha
  · rintro z ⟨T, -, i, -⟩
    exact i.elim0
  · rintro x y - - ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, by simp⟩
  · rintro x - ⟨m, rfl⟩
    exact ⟨-m, by simp⟩
  · rintro x y - - ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m * n, by simp⟩

section Multiples

variable {A : Subring ℚ} (hA : ∀ {a}, a ∈ A → ∃ n : ℤ, a = n)

/-- The map `n ↦ n z` on a ring of integers inside `ℚ`. -/
def multiplesMap {G : Type*} [AddCommGroup G] (z : G) : A →+ G :=
  AddMonoidHom.mk' (fun a => (a : ℚ).num • z) fun a b => by
    obtain ⟨m, hm⟩ := hA a.2
    obtain ⟨n, hn⟩ := hA b.2
    simp only [Subring.coe_add, hm, hn, ← Int.cast_add, Rat.num_intCast, add_smul]

theorem multiplesMap_intCast {G : Type*} [AddCommGroup G] (z : G) (n : ℤ) :
    multiplesMap hA z (n : A) = n • z := by
  simp [multiplesMap]

theorem multiplesMap_one {G : Type*} [AddCommGroup G] (z : G) : multiplesMap hA z 1 = z := by
  simpa using multiplesMap_intCast hA z 1

/-- Every member of `A` is an integer. -/
theorem exists_eq_intCast (hA : ∀ {a}, a ∈ A → ∃ n : ℤ, a = n) (a : A) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := hA a.2
  exact ⟨n, Subtype.ext (by simpa using hn)⟩

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- A multiple of the class of a one-dimensional module is zero only trivially. -/
theorem eq_zero_of_smul_eq_zero {U : TypeOneModule C q} (hU : Module.finrank ℂ U = 1) {n : ℤ}
    (h : n • RepGroup.of C q U = 0) : n = 0 := by
  obtain ⟨ψ, hψ⟩ := TrivialTensor.exists_rank C q
  simpa [hψ, hU] using congrArg ψ h

/-- The multiples of the class of a one-dimensional module. -/
theorem multiplesMap_injective {U : TypeOneModule C q} (hU : Module.finrank ℂ U = 1) :
    Function.Injective (multiplesMap hA (RepGroup.of C q U)) := by
  intro a b h
  obtain ⟨m, rfl⟩ := exists_eq_intCast hA a
  obtain ⟨n, rfl⟩ := exists_eq_intCast hA b
  rw [multiplesMap_intCast, multiplesMap_intCast, ← sub_eq_zero, ← sub_smul] at h
  rw [sub_eq_zero.1 (eq_zero_of_smul_eq_zero hU h)]

/-- The multiples of a class are the classes of the category with one object. -/
theorem multiplesMap_range (U : TypeOneModule C q) :
    (multiplesMap hA (RepGroup.of C q U)).range = classGroup C q (fun V => V = U) := by
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).2 ?_)
  · rintro _ ⟨a, rfl⟩
    obtain ⟨n, rfl⟩ := exists_eq_intCast hA a
    rw [multiplesMap_intCast]
    exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_image_of_mem _ (show U ∈ {V | V = U} from rfl))) n
  · rintro _ ⟨V, rfl, rfl⟩
    exact ⟨1, multiplesMap_one hA _⟩

/-- The trivial class times itself is the class of each tensor square of a trivial module. -/
theorem multiplesMap_mul [Fintype I] [DecidableEq I]
    (hv : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) {U T : TypeOneModule C q}
    (hU : IsTrivialModule C q U) (hT : IsTensorProduct C q U U T) (a b : A)
    (ha : multiplesMap hA (RepGroup.of C q U) a = RepGroup.of C q U)
    (hb : multiplesMap hA (RepGroup.of C q U) b = RepGroup.of C q U) :
    multiplesMap hA (RepGroup.of C q U) (a * b) = RepGroup.of C q T := by
  have h1 : ∀ c : A, multiplesMap hA (RepGroup.of C q U) c = RepGroup.of C q U → c = 1 :=
    fun c hc => multiplesMap_injective hA hU.1 (hc.trans (multiplesMap_one hA _).symm)
  rw [h1 a ha, h1 b hb, one_mul, multiplesMap_one]
  exact of_eq_of_isTrivialModule hv U T hU (isTrivialModule_of_isTensorProduct hv hU hU hT)

end Multiples

/-- The only cluster monomial of the empty seed is `1`. -/
theorem mem_clusterMonomials_emptySeed_iff (z : ℚ) :
    z ∈ Cluster.SkewSymmetrizableSeed.clusterMonomials emptySeed ↔ z = 1 :=
  ⟨fun ⟨T, _, a, ha⟩ => by simpa using ha.symm,
    fun h => ⟨emptySeed, .refl, 0, by simp [h]⟩⟩

/-- For `q ^ 2 ≠ 1` the parameter of `sl(2)` is not its inverse. -/
theorem qPow_sub_inv_typeA_one {q : ℂˣ} (hq : q ^ 2 ≠ 1) (i : Fin 1) :
    (qPow (CartanDatum.typeA 1) q i : ℂ) - (qPow (CartanDatum.typeA 1) q i : ℂ)⁻¹ ≠ 0 := by
  rw [Fin.eq_zero i, qPow_A1, sub_ne_zero]
  intro h
  refine hq (Units.ext ?_)
  rw [Units.val_pow_eq_pow_val, pow_two, Units.val_one]
  nth_rw 1 [h]
  exact inv_mul_cancel₀ q.ne_zero

/-- The Gaussian integers as a subring of `ℂ`. -/
noncomputable def gaussianSubring : Subring ℂ :=
  GaussianInt.toComplex.range

/-- The additive map `a + b i ↦ a u + b v` on the Gaussian integers. -/
noncomputable def gaussianMap {G : Type*} [AddCommGroup G] (u v : G) : gaussianSubring →+ G :=
  AddMonoidHom.mk' (fun a => ⌊(a : ℂ).re⌋ • u + ⌊(a : ℂ).im⌋ • v) fun a b => by
    obtain ⟨x, hx⟩ := a.2
    obtain ⟨y, hy⟩ := b.2
    have e : ∀ z : GaussianInt, ⌊(GaussianInt.toComplex z).re⌋ = z.re ∧
        ⌊(GaussianInt.toComplex z).im⌋ = z.im := fun z =>
      ⟨by rw [GaussianInt.re_toComplex, Int.floor_intCast],
        by rw [GaussianInt.im_toComplex, Int.floor_intCast]⟩
    rw [Subring.coe_add, ← hx, ← hy, ← map_add, (e _).1, (e _).2, (e _).1, (e _).2, (e _).1,
      (e _).2, Zsqrtd.re_add, Zsqrtd.im_add, add_smul, add_smul]
    abel

/-- The number `i` as a parameter. -/
noncomputable def unitI : ℂˣ :=
  Units.mk0 Complex.I Complex.I_ne_zero

/-- The sign module `k ↦ -1` of `sl(2)` at `q = i`. -/
noncomputable def signChi : TypeOneModule (CartanDatum.typeA 1) unitI :=
  signModule (CartanDatum.typeA 1) unitI (fun _ => -1) (fun _ => 2) fun i => by
    simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm, unitI]

/-- A sign module tensor a sign module is the sign module of the product signs. -/
theorem isTensorProduct_signModule {q : ℂˣ} (e e' e'' : Fin 1 → ℤˣ) (y y' y'' : Fin 1 → ℤ)
    (hy) (hy') (hy'') (h : ∀ i, e'' i = e i * e' i) :
    IsTensorProduct (CartanDatum.typeA 1) q (signModule _ q e y hy) (signModule _ q e' y' hy')
      (signModule _ q e'' y'' hy'') := by
  refine isTensorProduct_of_characters isHighestRootPath_nil
    (signHom _ q e) (signHom _ q e') (signHom _ q e'')
    (LinearEquiv.refl ℂ ℂ) (LinearEquiv.refl ℂ ℂ) (LinearEquiv.refl ℂ ℂ)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ fun s i => ?_
  · exact fun s i r => (signHom_values _ q _ s i r).1
  · exact fun s i r => (signHom_values _ q _ s i r).1
  · exact fun s i r => (signHom_values _ q _ s i r).1
  · simp [(signHom_values _ q _ s i 0).2, h]

/-- The trace of `k` on a sign module is the sign. -/
theorem trace_signModule {I : Type} (C : CartanDatum I) (q : ℂˣ) (e : I → ℤˣ) (y : I → ℤ) (hy)
    (i : I) :
    LinearMap.trace ℂ (signModule C q e y hy)
      (Algebra.lsmul ℂ ℂ (signModule C q e y hy) (k C q 1 i)) = ((e i : ℤ) : ℂ) := by
  have h : Algebra.lsmul ℂ ℂ (signModule C q e y hy) (k C q 1 i) =
      ((e i : ℤ) : ℂ) • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    change (show ℂ from signHom C q e (k C q 1 i) * (show ℂ from v)) = _
    rw [(signHom_values C q e 1 i 0).2]
    rfl
  rw [h, map_smul, LinearMap.trace_id, show Module.finrank ℂ (signModule C q e y hy) = 1 from
    Module.finrank_self ℂ]
  simp

/-- The classes of the modules `1` and `χ` at `q = i` are independent. -/
theorem eq_zero_of_smul_add_smul_eq_zero {a b : ℤ}
    (h : a • RepGroup.of _ unitI (unitModule (CartanDatum.typeA 1) unitI) +
      b • RepGroup.of _ unitI signChi = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_trace (CartanDatum.typeA 1) unitI 0
  have h1 := congrArg ψ h
  rw [map_add, map_zsmul, map_zsmul, hψ, hψ, map_zero, unitModule, signChi, trace_signModule,
    trace_signModule] at h1
  have h2 : a - b = 0 := by
    have : ((a - b : ℤ) : ℂ) = 0 := by
      simp at h1 ⊢
      linear_combination h1
    exact_mod_cast this
  obtain ⟨ψ', hd⟩ := TrivialTensor.exists_rank (CartanDatum.typeA 1) unitI
  have h3 := congrArg ψ' h
  rw [map_add, map_zsmul, map_zsmul, hd, hd, map_zero,
    show Module.finrank ℂ (unitModule (CartanDatum.typeA 1) unitI) = 1 from Module.finrank_self ℂ,
    show Module.finrank ℂ signChi = 1 from Module.finrank_self ℂ] at h3
  simp at h3
  constructor <;> omega

/-- The number `i` in the Gaussian integers. -/
noncomputable def gaussianI : gaussianSubring :=
  ⟨GaussianInt.toComplex ⟨0, 1⟩, ⟨_, rfl⟩⟩

/-- The values of the Gaussian map. -/
theorem gaussianMap_values {G : Type*} [AddCommGroup G] (u v : G) :
    gaussianMap u v 1 = u ∧ gaussianMap u v gaussianI = v ∧
      gaussianMap u v (gaussianI * gaussianI) = -u := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [gaussianMap, gaussianI, GaussianInt.toComplex_def, show ⌊(-1 : ℝ)⌋ = -1 by norm_num]

/-- The classes of the modules `1` and `χ` at `q = i` give an injection of the Gaussian
integers. -/
theorem gaussianMap_injective :
    Function.Injective (gaussianMap
      (RepGroup.of _ unitI (unitModule (CartanDatum.typeA 1) unitI))
      (RepGroup.of _ unitI signChi)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨_, ⟨z, rfl⟩⟩ h
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_add_smul_eq_zero h
  rw [GaussianInt.re_toComplex, Int.floor_intCast] at h1
  rw [GaussianInt.im_toComplex, Int.floor_intCast] at h2
  have : z = 0 := Zsqrtd.ext h1 h2
  subst this
  exact Subtype.ext (map_zero _)

/-- At `q = i` the square of `q` is not `1`. -/
theorem unitI_sq_ne_one : unitI ^ 2 ≠ 1 := fun h => by
  have h1 := congrArg (fun z : ℂˣ => (z : ℂ)) h
  norm_num [unitI] at h1

/-- The classes of the modules `1` and `χ` at `q = i` span the image of the Gaussian integers. -/
theorem gaussianMap_range :
    (gaussianMap (RepGroup.of _ unitI (unitModule (CartanDatum.typeA 1) unitI))
      (RepGroup.of _ unitI signChi)).range =
      classGroup _ unitI (fun V => V = unitModule (CartanDatum.typeA 1) unitI ∨ V = signChi) := by
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).2 ?_)
  · rintro _ ⟨a, rfl⟩
    exact add_mem
      (zsmul_mem (AddSubgroup.subset_closure (Set.mem_image_of_mem _
        (show unitModule (CartanDatum.typeA 1) unitI ∈
          {V | V = unitModule (CartanDatum.typeA 1) unitI ∨ V = signChi} from .inl rfl))) _)
      (zsmul_mem (AddSubgroup.subset_closure (Set.mem_image_of_mem _
        (show signChi ∈
          {V | V = unitModule (CartanDatum.typeA 1) unitI ∨ V = signChi} from .inr rfl))) _)
  · rintro _ ⟨V, hV | hV, rfl⟩ <;> subst hV
    · exact ⟨1, (gaussianMap_values _ _).1⟩
    · exact ⟨gaussianI, (gaussianMap_values _ _).2.1⟩

/-- The modules `1` and `χ` at `q = i` are closed under tensor products: `χ ⊗ χ = 1`. -/
theorem exists_isTensorProduct_unit_sign (V W : TypeOneModule (CartanDatum.typeA 1) unitI)
    (hV : V = unitModule _ unitI ∨ V = signChi) (hW : W = unitModule _ unitI ∨ W = signChi) :
    ∃ T, IsTensorProduct _ unitI V W T ∧ (T = unitModule _ unitI ∨ T = signChi) := by
  rcases hV with rfl | rfl <;> rcases hW with rfl | rfl
  · exact ⟨_, TrivialTensor.isTensorProduct (isTrivialModule_unitModule _ _) (isTrivialModule_unitModule _ _)
      (isTrivialModule_unitModule _ _), .inl rfl⟩
  · exact ⟨_, isTensorProduct_signModule _ _ _ _ _ _ _ _ _ (fun _ => by simp), .inr rfl⟩
  · exact ⟨_, isTensorProduct_signModule _ _ _ _ _ _ _ _ _ (fun _ => by simp), .inr rfl⟩
  · exact ⟨_, isTensorProduct_signModule _ _ _ _ _ _ _ _ _ (fun _ => by simp), .inl rfl⟩

/-- Non-example: a multiple of the trivial class is never the class of `χ`. -/
theorem smul_ne_signChi (n : ℤ) :
    n • RepGroup.of _ unitI (unitModule (CartanDatum.typeA 1) unitI) ≠
      RepGroup.of _ unitI signChi := by
  intro h
  have h0 : n • RepGroup.of _ unitI (unitModule (CartanDatum.typeA 1) unitI) +
      (-1 : ℤ) • RepGroup.of _ unitI signChi = 0 := by
    rw [h, neg_one_zsmul, add_neg_cancel]
  exact absurd (eq_zero_of_smul_add_smul_eq_zero h0).2 (by norm_num)

/-- A module of dimension zero. -/
noncomputable def zeroModule (q : ℂˣ) : TypeOneModule (CartanDatum.typeA 1) q :=
  (unitModule (CartanDatum.typeA 1) q).ofQuotient ⊤

instance (q : ℂˣ) : Subsingleton (zeroModule q) :=
  Submodule.Quotient.subsingleton_iff.mpr rfl

/-- A zero module absorbs tensor products. -/
theorem isTensorProduct_of_subsingleton {q : ℂˣ}
    (V W T : TypeOneModule (CartanDatum.typeA 1) q) (h : Subsingleton V ∨ Subsingleton W)
    [Subsingleton T] : IsTensorProduct (CartanDatum.typeA 1) q V W T := by
  have : Subsingleton (TensorProduct ℂ V W) := by
    rcases h with h | h
    · refine subsingleton_of_forall_eq 0 fun z => ?_
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul v w => rw [Subsingleton.elim v 0, zero_tmul]
      | add a b ha hb => rw [ha, hb, add_zero]
    · refine subsingleton_of_forall_eq 0 fun z => ?_
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul v w => rw [Subsingleton.elim w 0, tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨[], 0, isHighestRootPath_nil, LinearEquiv.ofSubsingleton _ _, fun v w =>
    ⟨fun i => Subsingleton.elim _ _, fun i => Subsingleton.elim _ _,
      fun s i => Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- A tensor product with a zero module is zero. -/
theorem subsingleton_of_isTensorProduct {I : Type} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} {q : ℂˣ} {V W T : TypeOneModule C q}
    (h : Subsingleton V ∨ Subsingleton W) (hT : IsTensorProduct C q V W T) : Subsingleton T := by
  obtain ⟨-, -, -, φ, -⟩ := hT
  refine (Module.finrank_zero_iff (R := ℂ)).1 ?_
  rw [← φ.finrank_eq, Module.finrank_tensorProduct]
  rcases h with h | h <;> simp [Module.finrank_zero_of_subsingleton]

/-- Members of `A` going to the classes of the modules that are `U` or zero multiply to the
classes of the tensor products. -/
theorem multiplesMap_mul_or_zero {A : Subring ℚ} (hA : ∀ {a}, a ∈ A → ∃ n : ℤ, a = n) {q : ℂˣ}
    (hq : q ^ 2 ≠ 1) {V W T : TypeOneModule (CartanDatum.typeA 1) q}
    (hV : V = unitModule _ q ∨ Subsingleton V) (hW : W = unitModule _ q ∨ Subsingleton W)
    (hT : IsTensorProduct _ q V W T) (a b : A)
    (ha : multiplesMap hA (RepGroup.of _ q (unitModule _ q)) a = RepGroup.of _ q V)
    (hb : multiplesMap hA (RepGroup.of _ q (unitModule _ q)) b = RepGroup.of _ q W) :
    multiplesMap hA (RepGroup.of _ q (unitModule _ q)) (a * b) = RepGroup.of _ q T := by
  have hinj := multiplesMap_injective hA (isTrivialModule_unitModule (CartanDatum.typeA 1) q).1
  have h0 : ∀ (c : A) (X : TypeOneModule (CartanDatum.typeA 1) q), Subsingleton X →
      multiplesMap hA (RepGroup.of _ q (unitModule _ q)) c = RepGroup.of _ q X → c = 0 :=
    fun c X hX hc => hinj (hc.trans ((RepGroup.of_eq_zero X).trans (map_zero _).symm))
  rcases hV with rfl | hV
  · rcases hW with rfl | hW
    · exact multiplesMap_mul hA (qPow_sub_inv_typeA_one hq) (isTrivialModule_unitModule _ q) hT a b
        ha hb
    · have := subsingleton_of_isTensorProduct (.inr hW) hT
      rw [h0 b W hW hb, mul_zero, map_zero, RepGroup.of_eq_zero T]
  · have := subsingleton_of_isTensorProduct (.inl hV) hT
    rw [h0 a V hV ha, zero_mul, map_zero, RepGroup.of_eq_zero T]

/-- The classes of the modules that are `U` or zero are the multiples of that of `U`. -/
theorem classGroup_or_zero (q : ℂˣ) :
    classGroup (CartanDatum.typeA 1) q (fun V => V = unitModule _ q ∨ Subsingleton V) =
      classGroup (CartanDatum.typeA 1) q (fun V => V = unitModule _ q) := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_)
    (AddSubgroup.closure_mono (Set.image_mono fun V hV => Or.inl hV))
  rintro _ ⟨V, hV | hV, rfl⟩
  · subst hV
    exact AddSubgroup.subset_closure (Set.mem_image_of_mem _
      (show unitModule (CartanDatum.typeA 1) q ∈ {V | V = unitModule _ q} from rfl))
  · rw [RepGroup.of_eq_zero V]
    exact zero_mem _

end QuantumAffineExampleModules

end QuantumGroup
