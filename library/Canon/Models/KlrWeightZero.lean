import Canon.RepresentationTheory.Categorification.KLR.BoxProd

noncomputable section

universe u v

namespace KlrWeightZero

open CategoryTheory QuiverHecke TensorProduct

variable {I : Type*} (G : SimpleGraph I) (k : Type u) [Field k]

/-- The idempotent `1_∅` of the hull on no strands.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`R(∅) = k`).
-/
def e0 : G.KlrHull k (0 : I →₀ ℕ).degree := Hull.gen _ _ ∅ (.idem fun a => a.elim0)

/-- Every generator on no strands is `1_∅`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`R(∅) = k`).
-/
theorem gen_eq_e0 (g : Gen I (0 : I →₀ ℕ).degree) :
    (Hull.gen _ _ ∅ g : G.KlrHull k (0 : I →₀ ℕ).degree) = e0 G k := by
  cases g with
  | idem i => exact congrArg _ (congrArg _ (funext fun a => a.elim0))
  | dot a _ => exact a.elim0
  | cross c _ => exact c.elim0

/-- The augmentation `R(0) → k`, `1_∅ ↦ 1`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`R(∅) = k`).
-/
def phi0 : G.KlrHull k (0 : I →₀ ℕ).degree →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun _ => 1, by
    rintro x y (h | ⟨h, -⟩)
    · cases h with
      | idem ν ν' =>
        rw [if_pos (funext fun a => a.elim0)]
        simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_one]
      | dot a => exact a.elim0
      | cross c => exact c.elim0
      | dot_comm a => exact a.elim0
      | quad c => exact c.elim0
      | far c => exact c.elim0
      | braid c => exact c.elim0
      | mixed c => exact c.elim0
    · exact absurd h (Set.notMem_empty _)⟩

/-- The augmentation sends every generator to `1`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`R(∅) = k`).
-/
theorem phi0_gen (g : Gen I (0 : I →₀ ℕ).degree) : phi0 G k (Hull.gen _ _ ∅ g) = 1 := by
  rw [Hull.gen, phi0, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

omit [Field k] in
/-- The empty sequence lies in `Seq(0)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`R(∅) = k`).
-/
theorem mem_seq_zero : (fun a : Fin (0 : I →₀ ℕ).degree => (a.elim0 : I)) ∈ KLR.seq _ 0 := by
  have : IsEmpty (Fin (0 : I →₀ ℕ).degree) := ⟨fun a => a.elim0⟩
  show Finset.univ.val.map _ = _
  simp only [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero, map_zero]

/-- `1_0 = 1_∅`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`R(∅) = k`).
-/
theorem klrUnit_zero : G.klrUnit k 0 = e0 G k := by
  rw [SimpleGraph.klrUnit_eq_sum, Finset.sum_eq_single_of_mem _
    ((KLR.seq_finite _ _).mem_toFinset.2 (mem_seq_zero (I := I)))
    (fun b _ hb => absurd (funext fun a => a.elim0) hb)]
  rfl

/-- The augmentation sends `1_0` to `1`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`R(∅) = k`).
-/
theorem phi0_klrUnit : phi0 G k (G.klrUnit k 0) = 1 := by
  rw [klrUnit_zero, e0, phi0_gen]

/-- `1_∅ 1_∅ = 1_∅`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`R(∅) = k`).
-/
theorem e0_mul_e0 : e0 G k * e0 G k = e0 G k := by
  classical
  rw [e0, Hull.gen_idem_mul_gen_idem, if_pos rfl]

/-- `R(0)` acts on `k` through the augmentation.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`R(∅) = k`).
-/
@[instance_reducible]
def moduleK : Module (G.KlrHull k (0 : I →₀ ℕ).degree) k := Module.compHom k (phi0 G k).toRingHom

attribute [local instance] moduleK

/-- `k`, in degree `0`, with `R(0)` acting through the augmentation: the module `P_∅`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`P∅ = k as a module over R(∅) = k`).
-/
def trivialModule : G.GradedKlrModule.{u} k 0 where
  carrier := k
  instTower := ⟨fun c a x => show phi0 G k (c • a) * x = c * (phi0 G k a * x) by
    rw [map_smul, smul_eq_mul, mul_assoc]⟩
  grading d := if d = 0 then ⊤ else ⊥
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun d => by
      by_cases hd : d = 0
      · subst hd
        rw [iSup₂_eq_bot.2 fun j hj => if_neg hj]
        exact disjoint_bot_right
      · show Disjoint (if d = 0 then ⊤ else ⊥) _
        rw [if_neg hd]
        exact disjoint_bot_left)
    (eq_top_iff.2 (le_iSup_of_le 0 (by rw [if_pos rfl])))
  gen_smul_mem g d x hx := by
    cases g with
    | idem i =>
      show phi0 G k _ * x ∈ _
      rw [phi0_gen, one_mul, show G.klrDegree (Gen.idem i) = 0 from rfl, add_zero]
      exact hx
    | dot a _ => exact a.elim0
    | cross c _ => exact c.elim0
  klrUnit_smul x := show phi0 G k (G.klrUnit k 0) * x = x by rw [phi0_klrUnit, one_mul]

/-- The grading of `P_∅`: all of `k` in degree `0`, nothing elsewhere.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`P∅ = k`).
-/
theorem trivialModule_grading (d : ℤ) :
    (trivialModule G k).grading d = if d = 0 then ⊤ else ⊥ :=
  rfl

/-- On a graded `R(0)`-module every `a` acts as the scalar `phi0 a` (`1_∅` acts as `1`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`R(∅) = k`).
-/
theorem smul_eq_phi0_smul (M : G.GradedKlrModule.{v} k 0)
    (a : G.KlrHull k (0 : I →₀ ℕ).degree) (m : M.carrier) : a • m = phi0 G k a • m := by
  have he : ∀ m : M.carrier, e0 G k • m = m := fun m => by
    have h := M.klrUnit_smul m
    rwa [klrUnit_zero] at h
  induction a using Hull.induction_gen generalizing m with
  | h_alg c => rw [AlgHom.commutes, algebraMap_smul, Algebra.algebraMap_self, RingHom.id_apply]
  | h_gen g => rw [phi0_gen, one_smul, gen_eq_e0, he]
  | h_add x y hx hy => rw [add_smul, hx, hy, map_add, add_smul]
  | h_mul x y hx hy => rw [mul_smul, hy, smul_comm, hx, map_mul, mul_comm, mul_smul]

/-- `P_∅ = k` in degree `0` as an object of `R(0)-mod` (generated by `1`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`P∅ = k`).
-/
def trivialMod : G.KlrMod.{u} k 0 :=
  ⟨trivialModule G k, by
    have : Module.Finite k (trivialModule G k).carrier := inferInstanceAs (Module.Finite k k)
    exact Module.Finite.of_restrictScalars_finite k _ _⟩

/-- `P_∅` is projective in `R(0)-mod`: an epi `E → X` is onto in degree `0` (else a functional on
`X₀` vanishing on the image of `E₀` gives a nonzero `X → k` killed by the epi), so `1 ↦ x` lifts.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`P∅ = k`).
-/
theorem projective_trivialMod : Projective (trivialMod G k) := by
  refine ⟨fun {E X} f e _ => ?_⟩
  have h10 : (1 : k) ∈ (trivialModule G k).grading 0 := by
    show (1 : k) ∈ (if (0 : ℤ) = 0 then ⊤ else ⊥ : Submodule k k)
    rw [if_pos rfl]; trivial
  have hx0 : f.hom.hom (1 : k) ∈ X.obj.grading 0 := f.hom.map_mem 0 (1 : k) h10
  obtain ⟨y, hy0, hyx⟩ : ∃ y ∈ E.obj.grading 0, e.hom.hom y = f.hom.hom (1 : k) := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    let W : Submodule k (X.obj.grading 0) :=
      ((E.obj.grading 0).map (e.hom.hom.restrictScalars k)).comap (X.obj.grading 0).subtype
    have hxW : (⟨_, hx0⟩ : X.obj.grading 0) ∉ W := by
      rintro ⟨y, hy, hyx⟩
      exact hne y hy hyx
    obtain ⟨χ, hχx, hχW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxW inferInstance
    let π : X.obj.carrier →ₗ[k] X.obj.grading 0 :=
      DirectSum.component k ℤ (fun d => X.obj.grading d) 0 ∘ₗ
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) X.obj.isInternal).symm.toLinearMap
    have hπ0 (m : X.obj.carrier) (hm : m ∈ X.obj.grading 0) : π m = ⟨m, hm⟩ :=
      X.obj.isInternal.ofBijective_coeLinearMap_same ⟨m, hm⟩
    have hπne (d : ℤ) (hd : d ≠ 0) (m : X.obj.carrier) (hm : m ∈ X.obj.grading d) : π m = 0 :=
      X.obj.isInternal.ofBijective_coeLinearMap_of_mem_ne hd hm
    let φ : X.obj.carrier →ₗ[G.KlrHull k (0 : I →₀ ℕ).degree] k :=
      { toFun := fun m => χ (π m)
        map_add' := fun m m' => by rw [map_add, map_add]
        map_smul' := fun a m => by
          show χ (π (a • m)) = phi0 G k a * χ (π m)
          rw [smul_eq_phi0_smul, map_smul, map_smul, smul_eq_mul] }
    let g : X ⟶ trivialMod G k := ⟨⟨φ, fun d m hm => by
      show χ (π m) ∈ (if d = 0 then ⊤ else ⊥ : Submodule k k)
      by_cases hd : d = 0
      · rw [if_pos hd]; trivial
      · rw [if_neg hd, hπne d hd m hm, map_zero]; exact zero_mem _⟩⟩
    have hg : e ≫ g = e ≫ 0 := by
      refine InducedCategory.hom_ext
        (SimpleGraph.GradedKlrModule.Hom.ext (LinearMap.ext fun y => ?_))
      show χ (π (e.hom.hom y)) = 0
      have hy : y ∈ ⨆ d, E.obj.grading d := E.obj.isInternal.submodule_iSup_eq_top ▸ trivial
      refine Submodule.iSup_induction (fun d => E.obj.grading d)
        (motive := fun y => χ (π (e.hom.hom y)) = 0) hy (fun d y hy => ?_) ?_ fun y z hy hz => ?_
      · by_cases hd : d = 0
        · subst hd
          rw [hπ0 _ (e.hom.map_mem 0 y hy)]
          have hw : (⟨e.hom.hom y, e.hom.map_mem 0 y hy⟩ : X.obj.grading 0) ∈ W := ⟨y, hy, rfl⟩
          have := Submodule.mem_map_of_mem (f := χ) hw
          rw [hχW] at this
          exact (Submodule.mem_bot k).1 this
        · rw [hπne d hd _ (e.hom.map_mem d y hy), map_zero]
      · simp only [map_zero]
      · simp only [map_add, hy, hz, add_zero]
    have h0 : φ (f.hom.hom (1 : k)) = 0 :=
      congrArg (fun h : X ⟶ trivialMod G k => h.hom.hom (f.hom.hom (1 : k))) ((cancel_epi e).1 hg)
    exact hχx (by rw [← hπ0 _ hx0]; exact h0)
  let l : k →ₗ[G.KlrHull k (0 : I →₀ ℕ).degree] E.obj.carrier :=
    { toFun := fun c => c • y
      map_add' := fun c c' => add_smul c c' y
      map_smul' := fun a c => by
        show (phi0 G k a * c) • y = a • (c • y)
        rw [smul_eq_phi0_smul, mul_smul] }
  have hl (d : ℤ) (c : k) (hc : c ∈ (if d = 0 then ⊤ else ⊥ : Submodule k k)) :
      l c ∈ E.obj.grading d := by
    by_cases hd : d = 0
    · subst hd
      exact Submodule.smul_mem _ c hy0
    · rw [if_neg hd, Submodule.mem_bot] at hc
      rw [hc, map_zero l]
      exact zero_mem _
  have hle (c : k) : e.hom.hom (l c) = f.hom.hom c := by
    show e.hom.hom (c • y) = f.hom.hom c
    rw [LinearMap.map_smul_of_tower, hyx]
    exact (LinearMap.map_smul_of_tower f.hom.hom c (1 : k)).symm.trans
      (congrArg f.hom.hom (mul_one c))
  exact ⟨⟨⟨l, hl⟩⟩, InducedCategory.hom_ext
    (SimpleGraph.GradedKlrModule.Hom.ext (LinearMap.ext fun c => hle c))⟩

/-- `P_∅ = k` in degree `0` as an object of `R(0)-pmod`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`P∅ = k`).
-/
def trivialPMod : G.KlrPMod.{u} k 0 := ⟨trivialMod G k, projective_trivialMod G k⟩

/-- Every object of `R(0)-mod` is finite over `k`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`R(∅) = k`).
-/
theorem finite_of_finite_hull (M : G.GradedKlrModule.{v} k 0)
    [h : Module.Finite (G.KlrHull k (0 : I →₀ ℕ).degree) M.carrier] :
    Module.Finite k M.carrier := by
  obtain ⟨s, hs⟩ := h.fg_top
  refine ⟨⟨s, Submodule.eq_top_iff'.2 fun m => ?_⟩⟩
  have hm : m ∈ Submodule.span (G.KlrHull k (0 : I →₀ ℕ).degree) (s : Set M.carrier) :=
    hs ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_phi0_smul]; exact Submodule.smul_mem _ _ hx

/-- The total `k`-dimension, an additive invariant on `K₀(R(0))`. It sends the class of a
module to its `k`-dimension; in the source this plays the role of the counit.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
-/
def klrK0Dim : G.KlrK0.{u} k 0 →+ ℤ :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift fun P => (Module.finrank k P.obj.obj.carrier : ℤ)) <|
    (AddSubgroup.closure_le _).2 fun x ⟨A, B, D, f, g, hf, hg, hfg, hx⟩ => by
      subst hx
      have := B.obj.property
      have := finite_of_finite_hull G k B.obj.obj
      have hf' : Function.Injective (f.hom.restrictScalars k) := hf
      have hg' : Function.Surjective (g.hom.restrictScalars k) := hg
      have h1 := LinearMap.finrank_range_add_finrank_ker (g.hom.restrictScalars k)
      rw [LinearMap.range_eq_top.2 hg', finrank_top, LinearMap.ker_restrictScalars, ← hfg,
        ← LinearMap.range_restrictScalars, LinearMap.finrank_range_of_inj hf'] at h1
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
      beta_reduce at h1 ⊢
      omega

/-- `[P_∅] ≠ 0` in `K₀(R(0))`: its total dimension is `1`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`1 = [P∅]`).
-/
theorem klrK0_trivial_ne_zero :
    (QuotientAddGroup.mk (FreeAbelianGroup.of (trivialPMod G k)) : G.KlrK0.{u} k 0) ≠ 0 :=
  fun h => by
    have := congrArg (klrK0Dim G k) h
    change FreeAbelianGroup.lift
      (fun P : G.KlrPMod.{u} k 0 => (Module.finrank k P.obj.obj.carrier : ℤ))
      (FreeAbelianGroup.of _) = klrK0Dim G k 0 at this
    rw [map_zero (klrK0Dim G k), FreeAbelianGroup.lift_apply_of] at this
    exact one_ne_zero ((congrArg (Nat.cast : ℕ → ℤ) (Module.finrank_self k)).symm.trans this)

section Parabolic

variable {G k} {h : (0 : I →₀ ℕ) + 0 = 0} (ι : G.KlrParabolicInclusion k 0 0 0 h)

/-- `ι (x ⊗ b) = phi0 b • ι (x ⊗ 1_∅)`: on no strands the right factor acts by its augmentation.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (the inclusion `R(ν) ⊗ R(ν′) ⊂ R(ν + ν′)`).
-/
theorem toHom_tmul_right (b x : G.KlrHull k (0 : I →₀ ℕ).degree) :
    ι.toHom (x ⊗ₜ b) = phi0 G k b • ι.toHom (x ⊗ₜ e0 G k) := by
  induction b using Hull.induction_gen generalizing x with
  | h_alg c =>
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, ι.map_smul, ι.map_unit_right,
      klrUnit_zero]
  | h_gen g => rw [phi0_gen, one_smul, gen_eq_e0]
  | h_add a b ha hb => rw [TensorProduct.tmul_add, map_add, ha, hb, map_add, add_smul]
  | h_mul a b ha hb =>
    have e1 : x ⊗ₜ[k] (a * b) = (x ⊗ₜ[k] a) * ((1 : G.KlrHull k (0 : I →₀ ℕ).degree) ⊗ₜ[k] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have e2 : (x ⊗ₜ[k] e0 G k) * ((1 : G.KlrHull k (0 : I →₀ ℕ).degree) ⊗ₜ[k] e0 G k) =
        x ⊗ₜ[k] e0 G k := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, e0_mul_e0]
    rw [e1, map_mul ι.toHom, ha, hb, smul_mul_smul_comm, ← map_mul ι.toHom, e2,
      map_mul (phi0 G k)]

/-- `ι (a ⊗ y) = phi0 a • ι (1_∅ ⊗ y)`: on no strands the left factor acts by its augmentation.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (the inclusion `R(ν) ⊗ R(ν′) ⊂ R(ν + ν′)`).
-/
theorem toHom_tmul_left (a y : G.KlrHull k (0 : I →₀ ℕ).degree) :
    ι.toHom (a ⊗ₜ y) = phi0 G k a • ι.toHom (e0 G k ⊗ₜ y) := by
  induction a using Hull.induction_gen generalizing y with
  | h_alg c =>
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', ι.map_smul, ι.map_unit_left,
      klrUnit_zero]
  | h_gen g => rw [phi0_gen, one_smul, gen_eq_e0]
  | h_add a b ha hb => rw [TensorProduct.add_tmul, map_add, ha, hb, map_add, add_smul]
  | h_mul a b ha hb =>
    have e1 : (a * b) ⊗ₜ[k] y = (a ⊗ₜ[k] (1 : G.KlrHull k (0 : I →₀ ℕ).degree)) * (b ⊗ₜ[k] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have e2 : (e0 G k ⊗ₜ[k] (1 : G.KlrHull k (0 : I →₀ ℕ).degree)) * (e0 G k ⊗ₜ[k] y) =
        e0 G k ⊗ₜ[k] y := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, e0_mul_e0]
    rw [e1, map_mul ι.toHom, ha, hb, smul_mul_smul_comm, ← map_mul ι.toHom, e2,
      map_mul (phi0 G k)]

/-- `phi0 (ι (1_∅ ⊗ 1_∅)) = 1`: `ι` sends `1_∅ ⊗ 1_∅` to a generator.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (the inclusion `R(ν) ⊗ R(ν′) ⊂ R(ν + ν′)`).
-/
theorem phi0_toHom_e0 : phi0 G k (ι.toHom (e0 G k ⊗ₜ e0 G k)) = 1 := by
  have hs := ι.map_sideLeft (.idem fun a => a.elim0) (fun a => a.elim0) (mem_seq_zero (I := I))
    (mem_seq_zero (I := I))
  rw [show e0 G k = (Hull.gen _ _ ∅ (.idem fun a => a.elim0) : G.KlrHull k (0 : I →₀ ℕ).degree)
    from rfl, hs, phi0_gen]

/-- On no strands the augmentation is multiplicative along `ι`:
`phi0 (ι (a ⊗ b)) = phi0 a * phi0 b`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (the inclusion `R(ν) ⊗ R(ν′) ⊂ R(ν + ν′)`).
-/
theorem phi0_toHom_tmul (a b : G.KlrHull k (0 : I →₀ ℕ).degree) :
    phi0 G k (ι.toHom (a ⊗ₜ b)) = phi0 G k a * phi0 G k b := by
  rw [toHom_tmul_right, toHom_tmul_left, smul_smul, map_smul, phi0_toHom_e0, smul_eq_mul, mul_one,
    mul_comm]

/-- `ι(1)` acts on `P_∅` as the identity: every vector of `P_∅` lies in `Res_{0,0} P_∅`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (the inclusion `R(ν) ⊗ R(ν′) ⊂ R(ν + ν′)`).
-/
theorem toHom_one_smul (y : (trivialPMod G k).obj.obj.carrier) : ι.toHom 1 • y = y := by
  show phi0 G k (ι.toHom 1) * (id y : k) = y
  rw [Algebra.TensorProduct.one_def, phi0_toHom_tmul, map_one, one_mul, one_mul]
  rfl

/-- On `M ⊠ N` over `R(0) ⊗ R(0)` every `b` acts as the scalar `phi0 (ι b)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (`M ⊗ N`).
-/
theorem boxAct_eq_smul (M N : G.GradedKlrModule.{u} k 0) (b : G.KlrPairHull k 0 0)
    (w : M.carrier ⊗[k] N.carrier) :
    SimpleGraph.GradedKlrModule.boxAct M N b w = phi0 G k (ι.toHom b) • w := by
  induction b using TensorProduct.induction_on with
  | zero =>
    rw [map_zero (SimpleGraph.GradedKlrModule.boxAct M N), LinearMap.zero_apply,
      map_zero ι.toHom, map_zero (phi0 G k), zero_smul]
  | tmul a a' =>
    rw [SimpleGraph.GradedKlrModule.boxAct, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply,
      phi0_toHom_tmul]
    induction w using TensorProduct.induction_on with
    | zero =>
      rw [map_zero ((SimpleGraph.GradedKlrModule.boxActR M N) a'),
        map_zero ((SimpleGraph.GradedKlrModule.boxActL M N) a), smul_zero]
    | tmul m n =>
      rw [SimpleGraph.GradedKlrModule.boxActR_tmul, SimpleGraph.GradedKlrModule.boxActL_tmul,
        smul_eq_phi0_smul, smul_eq_phi0_smul, tmul_smul, smul_tmul', smul_tmul', smul_smul,
        mul_comm (phi0 G k a')]
    | add w w' hw hw' =>
      rw [map_add ((SimpleGraph.GradedKlrModule.boxActR M N) a'),
        map_add ((SimpleGraph.GradedKlrModule.boxActL M N) a), hw, hw', smul_add]
  | add b b' hb hb' =>
    rw [map_add (SimpleGraph.GradedKlrModule.boxAct M N), LinearMap.add_apply, hb, hb',
      map_add ι.toHom, map_add (phi0 G k), add_smul]

end Parabolic

/-- In `k ⊗[k] k` every element is `c ⊗ 1`, with `c` its image under `k ⊗ k ≅ k`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (`M ⊗ N`).
-/
theorem rid_tmul_one (w : k ⊗[k] k) :
    (TensorProduct.rid k k w) ⊗ₜ[k] (1 : k) = w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_tmul]
  | tmul a b => rw [TensorProduct.rid_tmul, smul_tmul, smul_eq_mul, mul_one]
  | add w w' hw hw' => rw [map_add, add_tmul, hw, hw']

end KlrWeightZero
