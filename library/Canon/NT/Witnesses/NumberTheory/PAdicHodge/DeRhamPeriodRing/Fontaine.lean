import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.Fontaine
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

namespace NT.Witnesses.NumberTheory.PAdicHodge.DeRhamPeriodRing.Fontaine

open TensorProduct Representation

noncomputable section

section General

variable {E G : Type*} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B] {V : Type*} [AddCommGroup V] [Module E V]
  (ρ : Representation E G V) (r : ℕ)

/-- `B ⊗_E V → B ⊗_E ΛV`, `b ⊗ v ↦ b ⊗ v`, as a `B`-linear map. -/
abbrev degOne : B ⊗[E] V →ₗ[B] B ⊗[E] ExteriorAlgebra E V :=
  (ExteriorAlgebra.ι E (M := V)).baseChange B

theorem degOne_mul_add_swap (x y : B ⊗[E] V) :
    degOne B x * degOne B y + degOne B y * degOne B x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, add_mul, mul_add]
    rw [← add_zero (0 : B ⊗[E] ExteriorAlgebra E V)]; nth_rewrite 1 [← hx]; rw [← hx']; abel
  | tmul b v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' =>
      simp only [map_add, add_mul, mul_add]
      rw [← add_zero (0 : B ⊗[E] ExteriorAlgebra E V)]; nth_rewrite 1 [← hy]; rw [← hy']; abel
    | tmul b' w =>
      simp only [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm b' b,
        ← TensorProduct.tmul_add, ExteriorAlgebra.ι_add_mul_swap, TensorProduct.tmul_zero]

theorem degOne_mul_self (x : B ⊗[E] V) : degOne B x * degOne B x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, add_mul, mul_add, mul_add, hx, hy, zero_add, add_zero, degOne_mul_add_swap]
  | tmul b v =>
    simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- `Λ_B(B ⊗_E V) → B ⊗_E ΛV`, extending `degOne`. -/
def liftB : ExteriorAlgebra B (B ⊗[E] V) →ₐ[B] B ⊗[E] ExteriorAlgebra E V :=
  ExteriorAlgebra.lift B ⟨degOne B, degOne_mul_self B⟩

/-- The `B`-alternating map `(x₁, …, x_r) ↦ x₁ ⋯ x_r ∈ B ⊗_E ΛV` on `B ⊗_E V`. -/
def prodB : (B ⊗[E] V) [⋀^Fin r]→ₗ[B] B ⊗[E] ExteriorAlgebra E V :=
  (liftB B (V := V)).toLinearMap.compAlternatingMap (ExteriorAlgebra.ιMulti B r)

theorem prodB_apply (x : Fin r → B ⊗[E] V) :
    prodB B r x = (List.ofFn fun i => degOne B (x i)).prod := by
  simp only [prodB, LinearMap.compAlternatingMap_apply, ExteriorAlgebra.ιMulti_apply,
    AlgHom.toLinearMap_apply, map_list_prod, List.map_ofFn, Function.comp_def, liftB,
    ExteriorAlgebra.lift_ι_apply]

/-- `B ⊗_E ∧^n V → B ⊗_E ΛV`. -/
abbrev wedgeIncl (n : ℕ) : B ⊗[E] ⋀[E]^n V →ₗ[E] B ⊗[E] ExteriorAlgebra E V :=
  (⋀[E]^n V).subtype.lTensor B

theorem wedgeIncl_injective (n : ℕ) : Function.Injective (wedgeIncl (E := E) B (V := V) n) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective

theorem degOne_mul_mem_range (n : ℕ) (s : B ⊗[E] V) (t : B ⊗[E] ⋀[E]^n V) :
    degOne B s * wedgeIncl B n t ∈ LinearMap.range (wedgeIncl (E := E) B (V := V) (n + 1)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => rw [map_add, add_mul]; exact add_mem hs hs'
  | tmul b v =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => rw [map_add, mul_add]; exact add_mem ht ht'
    | tmul b' x =>
      have hx : ExteriorAlgebra.ι E v * (x : ExteriorAlgebra E V) ∈ ⋀[E]^(n + 1) V := by
        rw [ExteriorAlgebra.exteriorPower, pow_succ']
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) x.2
      exact ⟨(b * b') ⊗ₜ ⟨_, hx⟩, by
        simp [Algebra.TensorProduct.tmul_mul_tmul]⟩

theorem prod_mem_range (n : ℕ) (x : Fin n → B ⊗[E] V) :
    (List.ofFn fun i => degOne B (x i)).prod ∈
      LinearMap.range (wedgeIncl (E := E) B (V := V) n) := by
  induction n with
  | zero =>
    have h1 : (1 : ExteriorAlgebra E V) ∈ ⋀[E]^0 V := by
      rw [ExteriorAlgebra.exteriorPower, pow_zero]; exact Submodule.mem_one.2 ⟨1, map_one _⟩
    exact ⟨1 ⊗ₜ ⟨1, h1⟩, by simp [Algebra.TensorProduct.one_def]⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (fun i => x i.succ)
    rw [List.ofFn_succ, List.prod_cons, ← ht]
    exact degOne_mul_mem_range B n (x 0) t

theorem coe_exteriorPower_map {W : Type*} [AddCommGroup W] [Module E W] (n : ℕ)
    (f : V →ₗ[E] W) (x : ⋀[E]^n V) :
    (exteriorPower.map n f x : ExteriorAlgebra E W) = ExteriorAlgebra.map f x := by
  have h : (⋀[E]^n W).subtype ∘ₗ exteriorPower.map n f =
      (ExteriorAlgebra.map f).toLinearMap ∘ₗ (⋀[E]^n V).subtype :=
    exteriorPower.linearMap_ext (AlternatingMap.ext fun m => by
      simp [ExteriorAlgebra.map_apply_ιMulti])
  exact LinearMap.congr_fun h x

/-- `g ∈ G` acting on `B ⊗_E ΛV` by `g ⊗ Λρ(g)`, a ring automorphism. -/
def actAlg (g : G) : B ⊗[E] ExteriorAlgebra E V →ₐ[E] B ⊗[E] ExteriorAlgebra E V :=
  Algebra.TensorProduct.map (MulSemiringAction.toAlgHom E B g) (ExteriorAlgebra.map (ρ g))

theorem actAlg_degOne (g : G) (x : B ⊗[E] V) :
    actAlg B ρ g (degOne B x) = degOne B ((ofDistribMulAction E G B).tprod ρ g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b v => simp [actAlg, Representation.tprod_apply]

theorem actAlg_wedgeIncl (g : G) (y : B ⊗[E] ⋀[E]^r V) :
    actAlg B ρ g (wedgeIncl B r y) =
      wedgeIncl B r ((ofDistribMulAction E G B).tprod (exteriorPower r ρ) g y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    simp only [actAlg, Representation.tprod_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
      Submodule.subtype_apply, ofDistribMulAction_apply_apply, 
      Algebra.TensorProduct.map_tmul, MulSemiringAction.toAlgHom_apply]
    exact congrArg _ (coe_exteriorPower_map r (ρ g) x).symm

variable {B}

theorem prod_periodModule_invariant (d : Fin r → periodModule B ρ) (g : G) :
    actAlg B ρ g (List.ofFn fun i => degOne B (d i : B ⊗[E] V)).prod =
      (List.ofFn fun i => degOne B (d i : B ⊗[E] V)).prod := by
  rw [map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply, actAlg_degOne]
  exact congrArg _ ((d i).2 g)

variable (B)

/-- `(d₁, …, d_r) ↦ d₁ ⋯ d_r ∈ B ⊗_E ΛV` on `D_B(V)`, `B^G`-alternating. -/
def prodK : (periodModule B ρ) [⋀^Fin r]→ₗ[FixedPoints.subalgebra E B G]
    B ⊗[E] ExteriorAlgebra E V :=
  { ((prodB B r).toMultilinearMap.restrictScalars (FixedPoints.subalgebra E B G)).compLinearMap
      (fun _ => (periodModule B ρ).subtype) with
    map_eq_zero_of_eq' := fun d _ _ h hij =>
      (prodB B r).map_eq_zero_of_eq (fun k => (d k : B ⊗[E] V)) (congrArg Subtype.val h) hij }

theorem prodK_apply (d : Fin r → periodModule B ρ) :
    prodK B ρ r d = (List.ofFn fun i => degOne B (d i : B ⊗[E] V)).prod :=
  prodB_apply B r _

/-- `B ⊗_E ∧^r V → B ⊗_E ΛV` as a `B^G`-linear map. -/
def wedgeInclK : B ⊗[E] ⋀[E]^r V →ₗ[FixedPoints.subalgebra E B G] B ⊗[E] ExteriorAlgebra E V :=
  ((⋀[E]^r V).subtype.baseChange B).restrictScalars (FixedPoints.subalgebra E B G)

theorem wedgeInclK_apply (y : B ⊗[E] ⋀[E]^r V) : wedgeInclK (G := G) B r y = wedgeIncl B r y :=
  congrFun (LinearMap.baseChange_eq_ltensor _) y

theorem wedgeInclK_injective : Function.Injective (wedgeInclK (E := E) (G := G) B (V := V) r) := by
  intro x y h
  rw [wedgeInclK_apply, wedgeInclK_apply] at h
  exact wedgeIncl_injective B r h

theorem prodK_mem_range (d : Fin r → periodModule B ρ) :
    prodK B ρ r d ∈ LinearMap.range (wedgeInclK (E := E) (G := G) B (V := V) r) := by
  obtain ⟨y, hy⟩ := prod_mem_range B r fun i => (d i : B ⊗[E] V)
  exact ⟨y, by rw [wedgeInclK_apply, hy, prodK_apply]⟩

/-- The product `d₁ ⋯ d_r`, as an element of `B ⊗_E ∧^r V`. -/
def wedgePre : (periodModule B ρ) [⋀^Fin r]→ₗ[FixedPoints.subalgebra E B G] B ⊗[E] ⋀[E]^r V :=
  (LinearEquiv.ofInjective _ (wedgeInclK_injective B r)).symm.toLinearMap.compAlternatingMap
    ((prodK B ρ r).codRestrict _ (prodK_mem_range B ρ r))

theorem wedgeIncl_wedgePre (d : Fin r → periodModule B ρ) :
    wedgeIncl B r (wedgePre B ρ r d) = (List.ofFn fun i => degOne B (d i : B ⊗[E] V)).prod := by
  rw [← wedgeInclK_apply (G := G), ← prodK_apply]
  have h := LinearEquiv.ofInjective_apply (wedgeInclK (G := G) B r)
    (h := wedgeInclK_injective B r) (wedgePre B ρ r d)
  simp only [wedgePre, LinearMap.compAlternatingMap_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem wedgePre_mem (d : Fin r → periodModule B ρ) :
    wedgePre B ρ r d ∈ periodModule B (exteriorPower r ρ) := fun g =>
  wedgeIncl_injective B r (by
    rw [← actAlg_wedgeIncl, wedgeIncl_wedgePre, prod_periodModule_invariant])

/-- The comparison map `∧^r D_B(V) → D_B(∧^r V)`, `d₁ ∧ ⋯ ∧ d_r ↦ d₁ ⋯ d_r`, for every
`(E, G)`-ring `B`, every representation `ρ` and every `r`, with `ρr = ∧^r ρ`. -/
def wedgeComparison : WedgeComparison B ρ r where
  toLinearMap :=
    let F := exteriorPower.alternatingMapLinearEquiv (R := FixedPoints.subalgebra E B G)
      (M := periodModule B ρ) (N := periodModule B (exteriorPower r ρ)) (n := r)
      ((wedgePre B ρ r).codRestrict _ (wedgePre_mem B ρ r))
    { toFun := F, map_add' := F.map_add, map_smul' := F.map_smul }
  map_ιMulti d := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    erw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    refine (wedgeIncl_wedgePre B ρ r d).trans ?_
    congr 2

end General

/-- `Sym^n V = (range ι)^n ⊆ Sym V`. -/
abbrev symPow (E V : Type*) [Field E] [AddCommGroup V] [Module E V] (n : ℕ) :
    Submodule E (SymmetricAlgebra E V) :=
  LinearMap.range (SymmetricAlgebra.ι E V) ^ n

section Symmetric

variable {E G : Type*} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B] {V : Type*} [AddCommGroup V] [Module E V]
  (ρ : Representation E G V) (r : ℕ)

theorem substSymmetric_mem_symPow (g : G) {n : ℕ} {x : SymmetricAlgebra E V}
    (hx : x ∈ symPow E V n) : substSymmetric ρ g x ∈ symPow E V n := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap c =>
    have h : substSymmetric ρ g (algebraMap E _ c) = algebraMap E _ c :=
      (SymmetricAlgebra.lift (SymmetricAlgebra.ι E V ∘ₗ ρ g)).commutes c
    rw [h]
    exact Submodule.algebraMap_mem (R := E) (A := SymmetricAlgebra E V) c
  | add x y i hx hy hx' hy' => rw [map_add]; exact add_mem hx' hy'
  | mem_mul m hm i x hx h =>
    obtain ⟨v, rfl⟩ := hm
    have e : substSymmetric ρ g (SymmetricAlgebra.ι E V v * x) =
        SymmetricAlgebra.ι E V (ρ g v) * substSymmetric ρ g x := by
      show SymmetricAlgebra.lift (SymmetricAlgebra.ι E V ∘ₗ ρ g) _ = _
      rw [map_mul, SymmetricAlgebra.lift_ι_apply]
      rfl
    rw [e]
    show _ ∈ LinearMap.range (SymmetricAlgebra.ι E V) ^ (i + 1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) h

/-- `Sym^r ρ`: the restriction of `g ↦ Sym ρ(g)` to `Sym^r V`. -/
def symRep : Representation E G (symPow E V r) where
  toFun g := (substSymmetric ρ g).restrict fun _ hx => substSymmetric_mem_symPow ρ g hx
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

/-- `B ⊗_E V → B ⊗_E Sym V`, `b ⊗ v ↦ b ⊗ v`, as a `B`-linear map. -/
abbrev degOneS : B ⊗[E] V →ₗ[B] B ⊗[E] SymmetricAlgebra E V :=
  (SymmetricAlgebra.ι E V).baseChange B

/-- `B ⊗_E Sym^n V → B ⊗_E Sym V`. -/
abbrev symIncl (n : ℕ) : B ⊗[E] symPow E V n →ₗ[E] B ⊗[E] SymmetricAlgebra E V :=
  (symPow E V n).subtype.lTensor B

theorem symIncl_injective (n : ℕ) : Function.Injective (symIncl (E := E) B (V := V) n) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective

theorem degOneS_mul_mem_range (n : ℕ) (s : B ⊗[E] V) (t : B ⊗[E] symPow E V n) :
    degOneS B s * symIncl B n t ∈ LinearMap.range (symIncl (E := E) B (V := V) (n + 1)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => rw [map_add, add_mul]; exact add_mem hs hs'
  | tmul b v =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => rw [map_add, mul_add]; exact add_mem ht ht'
    | tmul b' x =>
      have hx : SymmetricAlgebra.ι E V v * (x : SymmetricAlgebra E V) ∈
          symPow E V (n + 1) := by
        rw [symPow, pow_succ']
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) x.2
      exact ⟨(b * b') ⊗ₜ ⟨_, hx⟩, by
        simp [Algebra.TensorProduct.tmul_mul_tmul]⟩

/-- `g ∈ G` acting on `B ⊗_E Sym V` by `g ⊗ Sym ρ(g)`, a ring automorphism. -/
def actSym (g : G) : B ⊗[E] SymmetricAlgebra E V →ₐ[E] B ⊗[E] SymmetricAlgebra E V :=
  Algebra.TensorProduct.map (MulSemiringAction.toAlgHom E B g)
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι E V ∘ₗ ρ g))

theorem actSym_degOneS (g : G) (x : B ⊗[E] V) :
    actSym B ρ g (degOneS B x) = degOneS B ((ofDistribMulAction E G B).tprod ρ g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b v => simp [actSym, Representation.tprod_apply, SymmetricAlgebra.lift_ι_apply]

theorem actSym_symIncl (g : G) (y : B ⊗[E] symPow E V r) :
    actSym B ρ g (symIncl B r y) =
      symIncl B r ((ofDistribMulAction E G B).tprod (symRep ρ r) g y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x => rfl

/-- `D_B(V) → B ⊗_E Sym V`, `d ↦ d` in degree one, as a `B^G`-linear map. -/
def degOneK : periodModule B ρ →ₗ[FixedPoints.subalgebra E B G] B ⊗[E] SymmetricAlgebra E V :=
  ((degOneS B).restrictScalars (FixedPoints.subalgebra E B G)) ∘ₗ (periodModule B ρ).subtype

/-- `Sym_{B^G} D_B(V) → B ⊗_E Sym V`, extending `degOneK`. -/
def liftS : SymmetricAlgebra (FixedPoints.subalgebra E B G) (periodModule B ρ) →ₐ[
    FixedPoints.subalgebra E B G] B ⊗[E] SymmetricAlgebra E V :=
  SymmetricAlgebra.lift (degOneK B ρ)

theorem liftS_mem (n : ℕ) {x : SymmetricAlgebra (FixedPoints.subalgebra E B G) (periodModule B ρ)}
    (hx : x ∈ LinearMap.range (SymmetricAlgebra.ι (FixedPoints.subalgebra E B G)
      (periodModule B ρ)) ^ n) :
    liftS B ρ x ∈ LinearMap.range (symIncl (E := E) B (V := V) n) ∧
      ∀ g, actSym B ρ g (liftS B ρ x) = liftS B ρ x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap c =>
    have h1 : (1 : SymmetricAlgebra E V) ∈ symPow E V 0 := by
      rw [symPow, pow_zero]; exact Submodule.mem_one.2 ⟨1, map_one _⟩
    have hc : liftS B ρ (algebraMap _ _ c) = (c : B) ⊗ₜ[E] (1 : SymmetricAlgebra E V) :=
      (liftS B ρ).commutes c
    rw [hc]
    refine ⟨⟨(c : B) ⊗ₜ ⟨1, h1⟩, rfl⟩, fun g => ?_⟩
    have hg : g • (c : B) = c := c.2 g
    simp [actSym, hg]
  | add x y i hx hy hx' hy' =>
    rw [map_add]
    exact ⟨add_mem hx'.1 hy'.1, fun g => by rw [map_add, hx'.2, hy'.2]⟩
  | mem_mul m hm i x hx h =>
    obtain ⟨d, rfl⟩ := hm
    have e : liftS B ρ (SymmetricAlgebra.ι _ _ d * x) =
        degOneS B (d : B ⊗[E] V) * liftS B ρ x := by
      rw [map_mul, liftS, SymmetricAlgebra.lift_ι_apply]
      rfl
    rw [e]
    obtain ⟨t, ht⟩ := h.1
    refine ⟨?_, fun g => ?_⟩
    · rw [← ht]; exact degOneS_mul_mem_range B i _ t
    · rw [map_mul, h.2 g, actSym_degOneS, (d.2 g)]

/-- `B ⊗_E Sym^r V → B ⊗_E Sym V` as a `B^G`-linear map. -/
def symInclK : B ⊗[E] symPow E V r →ₗ[FixedPoints.subalgebra E B G]
    B ⊗[E] SymmetricAlgebra E V :=
  ((symPow E V r).subtype.baseChange B).restrictScalars (FixedPoints.subalgebra E B G)

theorem symInclK_apply (y : B ⊗[E] symPow E V r) : symInclK (G := G) B r y = symIncl B r y :=
  congrFun (LinearMap.baseChange_eq_ltensor _) y

theorem symInclK_injective : Function.Injective (symInclK (E := E) (G := G) B (V := V) r) := by
  intro x y h
  rw [symInclK_apply, symInclK_apply] at h
  exact symIncl_injective B r h

/-- `Sym^r_{B^G} D_B(V) → B ⊗_E Sym V`, the restriction of `liftS`. -/
def liftSr : ↥(LinearMap.range (SymmetricAlgebra.ι (FixedPoints.subalgebra E B G)
      (periodModule B ρ)) ^ r : Submodule (FixedPoints.subalgebra E B G)
        (SymmetricAlgebra (FixedPoints.subalgebra E B G) (periodModule B ρ))) →ₗ[
    FixedPoints.subalgebra E B G] B ⊗[E] SymmetricAlgebra E V :=
  (liftS B ρ).toLinearMap ∘ₗ Submodule.subtype _

theorem liftSr_mem_range (x) :
    liftSr B ρ r x ∈ LinearMap.range (symInclK (E := E) (G := G) B (V := V) r) := by
  obtain ⟨y, hy⟩ := (liftS_mem B ρ r x.2).1
  exact ⟨y, by rw [symInclK_apply, hy]; rfl⟩

/-- The product `d₁ ⋯ d_r`, as an element of `B ⊗_E Sym^r V`. -/
def symPre : ↥(LinearMap.range (SymmetricAlgebra.ι (FixedPoints.subalgebra E B G)
      (periodModule B ρ)) ^ r : Submodule (FixedPoints.subalgebra E B G)
        (SymmetricAlgebra (FixedPoints.subalgebra E B G) (periodModule B ρ))) →ₗ[
    FixedPoints.subalgebra E B G] B ⊗[E] symPow E V r :=
  (LinearEquiv.ofInjective _ (symInclK_injective B r)).symm.toLinearMap ∘ₗ
    (liftSr B ρ r).codRestrict _ (liftSr_mem_range B ρ r)

theorem symIncl_symPre (x) : symIncl B r (symPre B ρ r x) = liftSr B ρ r x := by
  rw [← symInclK_apply (G := G)]
  have h := LinearEquiv.ofInjective_apply (symInclK (G := G) B r)
    (h := symInclK_injective B r) (symPre B ρ r x)
  simp only [symPre, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem symPre_mem (x) : symPre B ρ r x ∈ periodModule B (symRep ρ r) := fun g =>
  symIncl_injective B r (by
    rw [← actSym_symIncl, symIncl_symPre]
    exact (liftS_mem B ρ r x.2).2 g)

/-- The comparison map `Sym^r D_B(V) → D_B(Sym^r V)`, `d₁ ⋯ d_r ↦ d₁ ⋯ d_r`, for every
`(E, G)`-ring `B`, every representation `ρ` and every `r`, with `ρr = Sym^r ρ`. -/
def symComparison : SymComparison B ρ r (symRep ρ r) where
  rep_eq _ _ := rfl
  toLinearMap := (symPre B ρ r).codRestrict _ (symPre_mem B ρ r)
  map_prod d hd := by
    refine (symIncl_symPre B ρ r _).trans ?_
    simp only [liftSr, LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply,
      map_list_prod, List.map_ofFn]
    congr 2
    funext i
    simp only [Function.comp_apply, liftS, SymmetricAlgebra.lift_ι_apply, degOneK,
      LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
      LinearMap.baseChange_eq_ltensor]

end Symmetric

/-- `Gal(ℂ/ℝ)` acting on `V = ℂ` by conjugation, an `ℝ`-linear representation. -/
abbrev conjRep : Representation ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ :=
  ofDistribMulAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ

/-- The comparison map `∧² D_B(V) → D_B(∧² V)`, `d₁ ∧ d₂ ↦ d₁ d₂ ∈ ℂ ⊗_ℝ Λ_ℝ ℂ`, for the period
ring `B = ℂ` of `G = Gal(ℂ/ℝ)` (`E = ℝ = B^G`), `V = ℂ` with `G` acting by complex conjugation
(`∧² V` is the sign character of `G`) and `r = 2`. Every parameter is concrete; the map is the
one `d₁ ∧ ⋯ ∧ d_r ↦ d₁ ⋯ d_r` of the general construction `wedgeComparison`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 71. -/
def wedgeComparisonComplexConj : WedgeComparison ℂ conjRep 2 :=
  wedgeComparison ℂ conjRep 2

/-- The comparison map `Sym² D_B(V) → D_B(Sym² V)`, `d₁ d₂ ↦ d₁ d₂ ∈ ℂ ⊗_ℝ Sym_ℝ ℂ`, for the period
ring `B = ℂ` of `G = Gal(ℂ/ℝ)` (`E = ℝ = B^G`), `V = ℂ` with `G` acting by complex conjugation
and `r = 2`, `ρr = Sym² ρ`. Every parameter is concrete; the map is the one
`d₁ ⋯ d_r ↦ d₁ ⋯ d_r` of the general construction `symComparison`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 71. -/
def symComparisonComplexConj : SymComparison ℂ conjRep 2 (symRep conjRep 2) :=
  symComparison ℂ conjRep 2

end

end NT.Witnesses.NumberTheory.PAdicHodge.DeRhamPeriodRing.Fontaine
