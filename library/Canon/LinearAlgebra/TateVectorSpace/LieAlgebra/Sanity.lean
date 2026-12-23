import Canon.LinearAlgebra.TateVectorSpace.LieAlgebra
import Mathlib.Topology.UniformSpace.DiscreteUniformity

open TensorProduct
noncomputable section

variable {k : Type*} [Field k]

section TateLie

/-- Test (profinite-dimensional case): a complete separated linearly topologised Lie algebra whose
open subspaces of finite codimension are a basis of neighbourhoods of `0` (linearly compact), with
continuous bracket, is a Tate Lie algebra. -/
theorem isTateLieAlgebra_of_linearlyCompact (g : Type*) [LieRing g] [LieAlgebra k g]
    [UniformSpace g] [IsUniformAddGroup g] [IsCompleteLinearTopology k g]
    (hfin : (nhds (0 : g)).HasBasis
      (fun U : Submodule k g => IsOpen (U : Set g) ∧ FiniteDimensional k (g ⧸ U))
      (fun U => (U : Set g)))
    (hbr : Continuous fun p : g × g => ⁅p.1, p.2⁆) : IsTateLieAlgebra k g where
  exists_hasBasis_commensurable := ⟨{U | IsOpen (U : Set g) ∧ FiniteDimensional k (g ⧸ U)}, hfin,
    fun U _ U' hU' => by
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl U'
      have : FiniteDimensional k (g ⧸ U') := hU'.2
      have : FiniteDimensional k C := (Submodule.quotientEquivOfIsCompl U' C hC).finiteDimensional
      obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 this
      exact ⟨S, by rw [hS, hC.sup_eq_top]; exact le_top⟩⟩
  continuous_bracket := hbr

/-- Non-instance: a nonzero Lie algebra with the indiscrete topology is not a Tate Lie algebra
(it is not separated), although its bracket is continuous and its topology linear. -/
theorem not_isTateLieAlgebra_of_indiscrete (g : Type*) [LieRing g] [LieAlgebra k g] [Nontrivial g]
    [UniformSpace g] [IsUniformAddGroup g]
    (htop : ∀ s : Set g, IsOpen s → s = ∅ ∨ s = Set.univ) : ¬ IsTateLieAlgebra k g := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne g
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  rcases htop U hU with rfl | rfl
  · exact hxU
  rcases htop V hV with rfl | rfl
  · exact hyV
  exact Set.disjoint_left.1 hUV (Set.mem_univ x) (Set.mem_univ x)

end TateLie

section GeneralLinear
variable (V : Type*) [AddCommGroup V] [Module k V] [TopologicalSpace V]
  (R : Type*) [CommRing R] [Algebra k R]

/-- Degenerate: for `V = 0`, `GL(V)(R)` is the trivial group. -/
theorem TateVectorSpace.GeneralLinearGroup.subsingleton_punit :
    Subsingleton (TateVectorSpace.GeneralLinearGroup k PUnit R) := by
  have h : ∀ x y : TensorProduct.completedTate k PUnit R, x = y := fun x y => by
    apply Subtype.ext; funext L
    have hs : ∀ z : R ⊗[k] (PUnit ⧸ L.1), z = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul r m =>
        obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        rw [Subsingleton.elim p 0, Submodule.Quotient.mk_zero, tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [hs (x.1 L), hs (y.1 L)]
  exact ⟨fun φ ψ => ContinuousLinearEquiv.ext (funext fun x => h _ _)⟩

/-- For `V` discrete, `⊥` is the least lattice, `V ⊗̂ R = R ⊗ V` (discrete) and `GL(V)(R)` is the
group of `R`-linear automorphisms of `R ⊗ V`. -/
theorem TateVectorSpace.GeneralLinearGroup.nonempty_mulEquiv_of_discrete [DiscreteTopology V] :
    Nonempty (TateVectorSpace.GeneralLinearGroup k V R ≃*
      (R ⊗[k] (V ⧸ (⊥ : Submodule k V)) ≃ₗ[R] R ⊗[k] (V ⧸ (⊥ : Submodule k V)))) := by
  let L₀ : {L : Submodule k V // L.IsTateLattice} := ⟨⊥, isOpen_discrete _, fun _ _ => ⟨∅, bot_le⟩⟩
  let e : TensorProduct.completedTate k V R ≃ₗ[R] R ⊗[k] (V ⧸ (⊥ : Submodule k V)) :=
    { toFun := fun x => x.1 L₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z => ⟨fun L => (Submodule.factor (bot_le : ⊥ ≤ L.1)).baseChange R z,
        fun L L' h => by
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
            show (Submodule.factor h).comp (Submodule.factor (bot_le : ⊥ ≤ L.1)) =
              Submodule.factor (bot_le : ⊥ ≤ L'.1) from
              Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)]⟩
      left_inv := fun x => Subtype.ext (funext fun L => x.2 L₀ L bot_le)
      right_inv := fun z => by
        show (Submodule.factor (le_refl (⊥ : Submodule k V))).baseChange R z = z
        rw [show Submodule.factor (le_refl (⊥ : Submodule k V)) = LinearMap.id from
          Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl), LinearMap.baseChange_id,
          LinearMap.id_apply] }
  have : DiscreteTopology (TensorProduct.completedTate k V R) := ⟨by
    refine eq_bot_of_singletons_open fun x => ?_
    let _ : TopologicalSpace (R ⊗[k] (V ⧸ (⊥ : Submodule k V))) := ⊥
    have : DiscreteTopology (R ⊗[k] (V ⧸ (⊥ : Submodule k V))) := ⟨rfl⟩
    let _ : TopologicalSpace (∀ L : {L : Submodule k V // L.IsTateLattice}, R ⊗[k] (V ⧸ L.1)) :=
      @Pi.topologicalSpace _ _ fun _ => ⊥
    have hc : Continuous fun y : TensorProduct.completedTate k V R => y.1 L₀ :=
      (@continuous_apply _ _ (fun _ => ⊥) L₀).comp continuous_induced_dom
    have hx : ({x} : Set (TensorProduct.completedTate k V R)) =
        (fun y : TensorProduct.completedTate k V R => y.1 L₀) ⁻¹' {x.1 L₀} :=
      Set.ext fun y => ⟨fun h => h ▸ rfl, fun h => e.injective h⟩
    rw [hx]
    exact hc.isOpen_preimage _ (isOpen_discrete _)⟩
  exact ⟨{ toFun := fun φ => e.symm.trans (φ.toLinearEquiv.trans e)
           invFun := fun ψ => { toLinearEquiv := e.trans (ψ.trans e.symm)
                                continuous_toFun := continuous_of_discreteTopology
                                continuous_invFun := continuous_of_discreteTopology }
           left_inv := fun φ => ContinuousLinearEquiv.ext (funext fun x => by
             show e.symm (e (φ (e.symm (e x)))) = φ x
             rw [e.symm_apply_apply, e.symm_apply_apply])
           right_inv := fun ψ => LinearEquiv.ext fun z => by
             show e (e.symm (ψ (e (e.symm z)))) = ψ z
             rw [e.apply_symm_apply, e.apply_symm_apply]
           map_mul' := fun φ ψ => LinearEquiv.ext fun z => by
             show e (φ (ψ (e.symm z))) = e (φ (e.symm (e (ψ (e.symm z)))))
             rw [e.symm_apply_apply] }⟩

end GeneralLinear

section GeneralLinearMap
variable {V : Type*} [AddCommGroup V] [Module k V] [UniformSpace V] [IsUniformAddGroup V]
  [IsTateVectorSpace k V] (R : Type*) [CommRing R] [Algebra k R]

namespace TateVectorSpace.GeneralLinearGroup
open private mapCLM_val component_id_val good_spec component_tmul theta_apply good component
  from Canon.LinearAlgebra.TateVectorSpace.LieAlgebra

omit [IsUniformAddGroup V] [IsTateVectorSpace k V] in
variable {R} in
/-- Restriction along `f` then along `g` is restriction along `g ∘ f`. -/
private theorem mapCLM_mapCLM {R' R'' : Type*} [CommRing R'] [Algebra k R'] [CommRing R'']
    [Algebra k R''] (f : R →ₐ[k] R') (g : R' →ₐ[k] R'')
    (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R) :
    mapCLM k V g (mapCLM k V f φ) = mapCLM k V (g.comp f) φ := by
  ext y : 1
  refine Subtype.ext (funext fun L => ?_)
  have hM : ∀ x : TensorProduct.completedTate k V R',
      x.1 (good φ L) = 0 → (mapCLM k V f φ x).1 L = 0 := fun x hx => by
    rw [mapCLM_val f φ x (good_spec φ L), hx, map_zero]
  rw [mapCLM_val g _ y hM, mapCLM_val (g.comp f) φ y (good_spec φ L)]
  generalize y.1 (good φ L) = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r q =>
    induction q using Submodule.Quotient.induction_on with | _ v
    rw [component_tmul, component_tmul, theta_apply, theta_apply, mapCLM_val f φ _ (good_spec φ L)]
    congr 1
    show LinearMap.rTensor _ g.toLinearMap (component f φ L _ _ (1 ⊗ₜ Submodule.Quotient.mk v)) = _
    rw [component_tmul, one_smul, ← LinearMap.rTensor_comp_apply]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

omit [IsUniformAddGroup V] [IsTateVectorSpace k V] in
variable {R} in
/-- Restriction along the identity of `R` is the identity. -/
private theorem mapCLM_algHom_id
    (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R) :
    mapCLM k V (AlgHom.id k R) φ = φ := by
  ext y : 1
  exact Subtype.ext (funext fun L => by rw [mapCLM_val _ φ y (good_spec φ L), component_id_val])

/-- Presheaf, identity: the restriction along `id_R` is the identity of `GL(V)(R)`. -/
theorem map_id :
    TateVectorSpace.GeneralLinearGroup.map k (V := V) (AlgHom.id k R) = MonoidHom.id _ :=
  MonoidHom.ext fun φ => ContinuousLinearEquiv.ext <| funext fun y =>
    congrArg (fun χ => χ y) (mapCLM_algHom_id
      (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R))

/-- Presheaf, composition: the restriction along `g ∘ f` is the restriction along `f` followed by
the restriction along `g`. -/
theorem map_comp {R' R'' : Type*} [CommRing R'] [Algebra k R']
    [CommRing R''] [Algebra k R''] (f : R →ₐ[k] R') (g : R' →ₐ[k] R'') :
    TateVectorSpace.GeneralLinearGroup.map k (V := V) (g.comp f) =
      (TateVectorSpace.GeneralLinearGroup.map k g).comp
        (TateVectorSpace.GeneralLinearGroup.map k f) :=
  MonoidHom.ext fun φ => ContinuousLinearEquiv.ext <| funext fun y =>
    congrArg (fun χ => χ y) (mapCLM_mapCLM f g
      (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R)).symm

end TateVectorSpace.GeneralLinearGroup

end GeneralLinearMap

section Loop
variable (g : Type*) [LieRing g] [LieAlgebra k g]

/-- The basic neighbourhoods `𝔤 ⊗ tᴺ k[[t]]` are open. -/
theorem LieAlgebra.isOpen_loopCongruence (N : ℕ) :
    @IsOpen _ (LieAlgebra.loopTopology k g)
      (LieAlgebra.loopCongruence k g N : Set (LaurentSeries k ⊗[k] g)) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, ⟨N, le_rfl⟩, 0, by simp only [sub_zero]; rfl⟩

/-- `tⁿ ⊗ x → 0` as `n → ∞` in `𝔤((t))` (the topology is not discrete). -/
theorem LieAlgebra.tendsto_single_loopTopology (x : g) :
    @Filter.Tendsto ℕ _ (fun n : ℕ => (HahnSeries.single (n : ℤ) (1 : k) : LaurentSeries k) ⊗ₜ[k] x)
      Filter.atTop (@nhds _ (LieAlgebra.loopTopology k g) 0) := by
  rw [show LieAlgebra.loopTopology k g = TopologicalSpace.generateFrom _ from rfl,
    TopologicalSpace.nhds_generateFrom]
  refine Filter.tendsto_iInf.2 fun s => Filter.tendsto_iInf.2 fun hs =>
    Filter.tendsto_principal.2 ?_
  obtain ⟨h0, L, ⟨N, hN⟩, m, rfl⟩ := hs
  have h0' : -m ∈ L := by simpa only [neg_mem_iff, Set.mem_ofPred_eq, zero_sub] using h0
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hmem : (HahnSeries.single (n : ℤ) (1 : k) : LaurentSeries k) ⊗ₜ[k] x ∈ L :=
    hN (Submodule.subset_span ⟨_, x, fun j hj => HahnSeries.coeff_single_of_ne
      (ne_of_lt (lt_of_lt_of_le hj (by exact_mod_cast hn))), rfl⟩)
  show (HahnSeries.single (n : ℤ) (1 : k) : LaurentSeries k) ⊗ₜ[k] x - m ∈ L
  simpa only [sub_eq_add_neg] using L.add_mem hmem h0'

/-- `𝔤 ⊗ k[[t]] = 𝔤[[t]]`: the congruence `N = 0` is `FormalLoopAlgebra.positivePart`. -/
theorem LieAlgebra.loopCongruence_zero_eq_positivePart :
    LieAlgebra.loopCongruence k g 0 =
      (LieAlgebra.FormalLoopAlgebra.positivePart k g).toSubmodule := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨f, x, hf, rfl⟩
    refine ⟨PowerSeries.mk (fun n => f.coeff n) ⊗ₜ x, ?_⟩
    show LieAlgebra.ExtendScalars.map _ _ _ = _
    rw [LieAlgebra.ExtendScalars.map_apply_tmul, LieHom.id_apply]
    congr 1
    ext n
    rw [IsScalarTower.toAlgHom_apply, LaurentSeries.coe_algebraMap, PowerSeries.coeff_coe]
    split_ifs with hn
    · exact (hf n (by exact_mod_cast hn)).symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hn)]
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul p x =>
      show LieAlgebra.ExtendScalars.map _ _ _ ∈ _
      rw [LieAlgebra.ExtendScalars.map_apply_tmul, LieHom.id_apply]
      refine Submodule.subset_span ⟨_, x, fun n hn => ?_, rfl⟩
      rw [IsScalarTower.toAlgHom_apply, LaurentSeries.coe_algebraMap, PowerSeries.coeff_coe,
        if_pos (by exact_mod_cast hn)]
    | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- The zero cochain is continuous. -/
theorem LieAlgebra.isLoopContinuous_zero : LieAlgebra.IsLoopContinuous k g 0 :=
  @continuous_const _ k (@instTopologicalSpaceProd _ _ (LieAlgebra.loopTopology k g)
    (LieAlgebra.loopTopology k g)) ⊥ 0

/-- Non-instance: a cochain with `c(tⁿ ⊗ x, w) ≠ 0` for infinitely many `n` is not continuous. -/
theorem LieAlgebra.not_isLoopContinuous_of_frequently
    (c : LieAlgebra.formalLoopAlgebra k g →ₗ[k] LieAlgebra.formalLoopAlgebra k g →ₗ[k] k) (x : g)
    (w : LieAlgebra.formalLoopAlgebra k g)
    (h : ∃ᶠ n : ℕ in Filter.atTop,
      c ((HahnSeries.single (n : ℤ) (1 : k) : LaurentSeries k) ⊗ₜ[k] x) w ≠ 0) :
    ¬ LieAlgebra.IsLoopContinuous k g c := by
  intro hc
  let := LieAlgebra.loopTopology k g; let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  have h1 : Continuous fun u : LieAlgebra.formalLoopAlgebra k g => c u w :=
    (show Continuous fun p : _ × _ => c p.1 p.2 from hc).comp
      (continuous_id.prodMk continuous_const)
  have h2 := (h1.tendsto 0).comp (LieAlgebra.tendsto_single_loopTopology g x)
  simp only [map_zero, LinearMap.zero_apply, nhds_discrete, Filter.tendsto_pure,
    Function.comp_apply] at h2
  exact (h.and_eventually h2).exists.elim fun n hn => hn.1 hn.2

local notation "𝓛" => LieAlgebra.formalLoopAlgebra k g

private theorem loopLie_zero (x : 𝓛) : ⁅x, (0 : 𝓛)⁆ = 0 := lie_zero (L := 𝓛) (M := 𝓛) x
private theorem loopZero_lie (x : 𝓛) : ⁅(0 : 𝓛), x⁆ = 0 := zero_lie (L := 𝓛) (M := 𝓛) x
private theorem loopLie_add (x y z : 𝓛) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ :=
  lie_add (L := 𝓛) (M := 𝓛) x y z
private theorem loopAdd_lie (x y z : 𝓛) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ :=
  add_lie (L := 𝓛) (M := 𝓛) x y z
private theorem loopLie_smul (r : k) (x y : 𝓛) : ⁅x, r • y⁆ = r • ⁅x, y⁆ :=
  lie_smul (L := 𝓛) (M := 𝓛) r x y
private theorem loopSmul_lie (r : k) (x y : 𝓛) : ⁅r • x, y⁆ = r • ⁅x, y⁆ :=
  smul_lie (L := 𝓛) (M := 𝓛) r x y
private theorem loopLie_sub (x y z : 𝓛) : ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ :=
  lie_sub (L := 𝓛) (M := 𝓛) x y z
private theorem loopSub_lie (x y z : 𝓛) : ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ :=
  sub_lie (L := 𝓛) (M := 𝓛) x y z
private theorem loopLie_skew (x y : 𝓛) : -⁅y, x⁆ = ⁅x, y⁆ := lie_skew (L := 𝓛) x y
private theorem loopLie_self (x : 𝓛) : ⁅x, x⁆ = 0 := lie_self (L := 𝓛) x
private theorem loopLeibniz (x y z : 𝓛) : ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ :=
  LieRing.leibniz_lie (L := 𝓛) x y z

/-- The congruence subalgebras decrease: `𝔤 ⊗ tᴺ' k[[t]] ⊆ 𝔤 ⊗ tᴺ k[[t]]` for `N ≤ N'`. -/
theorem LieAlgebra.loopCongruence_antitone {N N' : ℕ} (h : N ≤ N') :
    LieAlgebra.loopCongruence k g N' ≤ LieAlgebra.loopCongruence k g N :=
  Submodule.span_mono fun _ ⟨f, x, hf, e⟩ =>
    ⟨f, x, fun n hn => hf n (lt_of_lt_of_le hn (by exact_mod_cast h)), e⟩

private theorem LaurentSeries.coeff_mul_eq_zero {f h : LaurentSeries k} {a b : ℤ}
    (hf : ∀ n < a, f.coeff n = 0) (hh : ∀ n < b, h.coeff n = 0) :
    ∀ n < a + b, (f * h).coeff n = 0 := by
  intro n hn
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [zero_mul, HahnSeries.coeff_zero]
  rcases eq_or_ne h 0 with rfl | hh0
  · rw [mul_zero, HahnSeries.coeff_zero]
  have h1 : a ≤ f.order := le_of_not_gt fun hlt =>
    hf0 (HahnSeries.coeff_order_eq_zero.1 (hf _ hlt))
  have h2 : b ≤ h.order := le_of_not_gt fun hlt =>
    hh0 (HahnSeries.coeff_order_eq_zero.1 (hh _ hlt))
  exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [HahnSeries.order_mul hf0 hh0]; omega)

private theorem LieAlgebra.exists_lie_mem_loopCongruence (x : LieAlgebra.formalLoopAlgebra k g)
    (N : ℕ) : ∃ M : ℕ, ∀ v ∈ LieAlgebra.loopCongruence k g M,
      ⁅x, v⁆ ∈ LieAlgebra.loopCongruence k g N := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, fun v _ => by rw [loopZero_lie]; exact zero_mem _⟩
  | tmul f a =>
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℤ, ∀ n < a₀, f.coeff n = 0 :=
      ⟨f.order, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩
    refine ⟨N + (-a₀).toNat, fun v hv => ?_⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨h, b, hh, rfl⟩ := hv
      refine Submodule.subset_span ⟨f * h, ⁅a, b⁆, fun n hn =>
        LaurentSeries.coeff_mul_eq_zero ha₀ hh n (by push_cast at hn ⊢; omega), rfl⟩
    | zero => rw [loopLie_zero]; exact zero_mem _
    | add u w _ _ hu hw => rw [loopLie_add]; exact add_mem hu hw
    | smul r u _ hu => rw [loopLie_smul]; exact Submodule.smul_mem _ r hu
  | add x y hx hy =>
    obtain ⟨M₁, h₁⟩ := hx
    obtain ⟨M₂, h₂⟩ := hy
    exact ⟨max M₁ M₂, fun v hv => by
      rw [loopAdd_lie]
      exact add_mem
        (h₁ v (LieAlgebra.loopCongruence_antitone g (le_max_left _ _) hv))
        (h₂ v (LieAlgebra.loopCongruence_antitone g (le_max_right _ _) hv))⟩

private theorem LieAlgebra.lie_mem_loopCongruence {N : ℕ} {u v : LieAlgebra.formalLoopAlgebra k g}
    (hu : u ∈ LieAlgebra.loopCongruence k g N) (hv : v ∈ LieAlgebra.loopCongruence k g N) :
    ⁅u, v⁆ ∈ LieAlgebra.loopCongruence k g N := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, a, hf, rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨h, b, hh, rfl⟩ := hv
      exact Submodule.subset_span ⟨f * h, ⁅a, b⁆, fun n hn =>
        LaurentSeries.coeff_mul_eq_zero hf hh n (by omega), rfl⟩
    | zero => rw [loopLie_zero]; exact zero_mem _
    | add u w _ _ hu hw => rw [loopLie_add]; exact add_mem hu hw
    | smul r u _ hu => rw [loopLie_smul]; exact Submodule.smul_mem _ r hu
  | zero => rw [loopZero_lie]; exact zero_mem _
  | add u w _ _ hu hw => rw [loopAdd_lie]; exact add_mem hu hw
  | smul r u _ hu => rw [loopSmul_lie]; exact Submodule.smul_mem _ r hu

private theorem LieAlgebra.exists_add_mem_of_isOpen {s : Set (LieAlgebra.formalLoopAlgebra k g)}
    (hs : @IsOpen _ (LieAlgebra.loopTopology k g) s) {z : LieAlgebra.formalLoopAlgebra k g}
    (hz : z ∈ s) : ∃ N : ℕ, ∀ c ∈ LieAlgebra.loopCongruence k g N, z + c ∈ s := by
  change TopologicalSpace.GenerateOpen _ s at hs
  induction hs generalizing z with
  | basic s hs =>
    obtain ⟨L, ⟨N, hN⟩, m, rfl⟩ := hs
    refine ⟨N, fun c hc => ?_⟩
    have := L.add_mem hz (hN hc)
    simp only [Set.mem_ofPred_eq] at this ⊢
    convert this using 1
    abel
  | univ => exact ⟨0, fun _ _ => trivial⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨N₁, h₁⟩ := ihs hz.1
    obtain ⟨N₂, h₂⟩ := iht hz.2
    exact ⟨max N₁ N₂, fun c hc =>
      ⟨h₁ c (LieAlgebra.loopCongruence_antitone g (le_max_left _ _) hc),
        h₂ c (LieAlgebra.loopCongruence_antitone g (le_max_right _ _) hc)⟩⟩
  | sUnion S _ ih =>
    obtain ⟨t, htS, hzt⟩ := hz
    obtain ⟨N, hN⟩ := ih t htS hzt
    exact ⟨N, fun c hc => ⟨t, htS, hN c hc⟩⟩

/-- Every continuous coboundary `-f ∘ [·, ·]` is a continuous cocycle: the sign conventions of
`d₁₂` and of the cocycle identity agree, and `[·, ·]` is continuous for the topology of
`𝔤((t))`. -/
theorem LieAlgebra.loopContinuousCoboundary_le_loopContinuousTwoCocycle :
    LieAlgebra.loopContinuousCoboundary k g ≤ LieAlgebra.loopContinuousTwoCocycle k g := by
  rintro c ⟨f, hf, e⟩
  refine ⟨fun x => by rw [e, loopLie_self, map_zero, neg_zero],
    fun x y z => by rw [e, e, e, loopLeibniz, map_add, neg_add], ?_⟩
  let _ := LieAlgebra.loopTopology k g
  let _ : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  obtain ⟨N₀, hN₀⟩ := LieAlgebra.exists_add_mem_of_isOpen g
    (hf.isOpen_preimage {0} (isOpen_discrete _))
    (show (0 : LieAlgebra.formalLoopAlgebra k g) ∈ f ⁻¹' {0} by
      rw [Set.mem_preimage, map_zero, Set.mem_singleton_iff])
  show Continuous fun p : _ × _ => c p.1 p.2
  refine continuous_discrete_rng.2 fun b => isOpen_iff_mem_nhds.2 fun p hp => ?_
  obtain ⟨M₁, h₁⟩ := LieAlgebra.exists_lie_mem_loopCongruence g p.1 N₀
  obtain ⟨M₂, h₂⟩ := LieAlgebra.exists_lie_mem_loopCongruence g p.2 N₀
  have ho : ∀ x : LieAlgebra.formalLoopAlgebra k g,
      IsOpen {z | z - x ∈ LieAlgebra.loopCongruence k g (max N₀ (max M₁ M₂))} := fun x =>
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, ⟨max N₀ (max M₁ M₂), le_rfl⟩, x, rfl⟩
  refine Filter.mem_of_superset (prod_mem_nhds ((ho p.1).mem_nhds (by
      simp only [Set.mem_ofPred_eq, sub_self, zero_mem])) ((ho p.2).mem_nhds (by
      simp only [Set.mem_ofPred_eq, sub_self, zero_mem]))) ?_
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hp hu hv ⊢
  rw [← hp, e, e, neg_inj, ← sub_eq_zero, ← map_sub]
  have key : ⁅u, v⁆ - ⁅p.1, p.2⁆ =
      ⁅p.1, v - p.2⁆ + -⁅p.2, u - p.1⁆ + ⁅u - p.1, v - p.2⁆ := by
    rw [loopLie_skew, loopLie_sub, loopLie_sub, loopSub_lie, loopSub_lie]
    abel
  have hmem : ⁅u, v⁆ - ⁅p.1, p.2⁆ ∈ LieAlgebra.loopCongruence k g N₀ := by
    rw [key]
    refine add_mem (add_mem (h₁ _ (LieAlgebra.loopCongruence_antitone g ?_ hv))
      (neg_mem (h₂ _ (LieAlgebra.loopCongruence_antitone g ?_ hu)))) ?_
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact LieAlgebra.loopCongruence_antitone g (le_max_left _ _)
        (LieAlgebra.lie_mem_loopCongruence g hu hv)
  have := hN₀ _ hmem
  rwa [zero_add, Set.mem_preimage, Set.mem_singleton_iff] at this

/-- Agreement with Mathlib: `c` is a continuous 2-cocycle iff it is a 2-cochain lying in
`LieModule.Cohomology.twoCocycle` for the trivial module `k` and is continuous. -/
theorem LieAlgebra.mem_loopContinuousTwoCocycle_iff_twoCocycle
    (c : 𝓛 →ₗ[k] 𝓛 →ₗ[k] TrivialLieModule k 𝓛 k) :
    c ∈ LieAlgebra.loopContinuousTwoCocycle k g ↔
      ∃ h : c ∈ LieModule.Cohomology.twoCochain k 𝓛 (TrivialLieModule k 𝓛 k),
        (⟨c, h⟩ : LieModule.Cohomology.twoCochain k 𝓛 (TrivialLieModule k 𝓛 k)) ∈
          LieModule.Cohomology.twoCocycle k 𝓛 (TrivialLieModule k 𝓛 k) ∧
        LieAlgebra.IsLoopContinuous k g c :=
  ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, (LieModule.Cohomology.mem_twoCocycle_iff_of_trivial k 𝓛 _ _).2 h₂, h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, (LieModule.Cohomology.mem_twoCocycle_iff_of_trivial k 𝓛 _ _).1 h₂, h₃⟩⟩

/-- Agreement with Mathlib: the continuous coboundaries are the `d₁₂ f`
(`LieModule.Cohomology.d₁₂`, trivial module `k`) of the continuous 1-cochains `f`. -/
theorem LieAlgebra.mem_loopContinuousCoboundary_iff_d₁₂
    (c : 𝓛 →ₗ[k] 𝓛 →ₗ[k] TrivialLieModule k 𝓛 k) :
    c ∈ LieAlgebra.loopContinuousCoboundary k g ↔
      ∃ f : LieModule.Cohomology.oneCochain k 𝓛 (TrivialLieModule k 𝓛 k),
        @Continuous _ _ (LieAlgebra.loopTopology k g) ⊥ f ∧
          (LieModule.Cohomology.d₁₂ k 𝓛 (TrivialLieModule k 𝓛 k) f).1 = c := by
  constructor
  · rintro ⟨f, hf, e⟩
    refine ⟨f, hf, LinearMap.ext₂ fun x y => ?_⟩
    show (0 : k) - 0 - f ⁅x, y⁆ = c x y
    rw [sub_self, zero_sub]
    exact (e x y).symm
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, fun x y => LieModule.Cohomology.d₁₂_apply_apply_ofTrivial k 𝓛 _ f x y⟩

/-- Non-member: for `φ(x) ≠ 0` the symmetric form `(x, y) ↦ φ(x) φ(y)` is not a cocycle (it is
not alternating). -/
theorem LieAlgebra.mul_compl₁₂_not_mem_loopContinuousTwoCocycle
    (φ : LieAlgebra.formalLoopAlgebra k g →ₗ[k] k) {x : LieAlgebra.formalLoopAlgebra k g}
    (hx : φ x ≠ 0) :
    (LinearMap.mul k k).compl₁₂ φ φ ∉ LieAlgebra.loopContinuousTwoCocycle k g := fun h =>
  hx (mul_self_eq_zero.1 (by
    simpa only [LinearMap.compl₁₂_apply, LinearMap.mul_apply'] using h.1 x))

/-- Non-member: a cochain with `c(tⁿ ⊗ x, w) ≠ 0` for infinitely many `n` is not a continuous
cocycle, whatever its algebraic properties. -/
theorem LieAlgebra.not_mem_loopContinuousTwoCocycle_of_frequently
    (c : LieAlgebra.formalLoopAlgebra k g →ₗ[k] LieAlgebra.formalLoopAlgebra k g →ₗ[k] k) (x : g)
    (w : LieAlgebra.formalLoopAlgebra k g)
    (h : ∃ᶠ n : ℕ in Filter.atTop,
      c ((HahnSeries.single (n : ℤ) (1 : k) : LaurentSeries k) ⊗ₜ[k] x) w ≠ 0) :
    c ∉ LieAlgebra.loopContinuousTwoCocycle k g := fun hc =>
  LieAlgebra.not_isLoopContinuous_of_frequently g c x w h hc.2.2

variable {g}

/-- `tᵐ φ ∈ 𝔤*[[t]]_{(m)}` iff `φ ∈ 𝔟₊^⊥ = 𝔫*`. -/
theorem LieAlgebra.single_mem_dualLoopFiltration_iff (b : Submodule k g) (m : ℤ)
    (φ : Module.Dual k g) :
    HahnSeries.single m φ ∈ LieAlgebra.dualLoopFiltration b m ↔ φ ∈ b.dualAnnihilator :=
  ⟨fun h => by simpa only [Submodule.mem_dualAnnihilator, HahnSeries.coeff_single_same] using h.2,
    fun h => ⟨fun _ hn => HahnSeries.coeff_single_of_ne hn.ne, by
      simpa only [HahnSeries.coeff_single_same, Submodule.mem_dualAnnihilator] using h⟩⟩

/-- `tᵐ⁻¹ φ ∉ 𝔤*[[t]]_{(m)}` for `φ ≠ 0`: nothing below `tᵐ`. -/
theorem LieAlgebra.single_pred_not_mem_dualLoopFiltration (b : Submodule k g) (m : ℤ)
    {φ : Module.Dual k g} (hφ : φ ≠ 0) :
    HahnSeries.single (m - 1) φ ∉ LieAlgebra.dualLoopFiltration b m :=
  fun h => hφ (by
    simpa only [HahnSeries.coeff_single_same] using h.1 (m - 1) (by omega))

end Loop

section SecondCohomology

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "φ[" n "]" => (LinearMap.comp (HahnSeries.coeff.linearMap n)
  (LinearEquiv.toLinearMap (TensorProduct.rid k (LaurentSeries k))) :
    LieAlgebra.formalLoopAlgebra k k →ₗ[k] k)
local notation "ω₁₂" => LinearMap.compl₁₂ (LinearMap.mul k k) φ[-1] φ[-2] -
  LinearMap.compl₁₂ (LinearMap.mul k k) φ[-2] φ[-1]

/-- The loop algebra `k((t)) ⊗ k` of the one-dimensional abelian Lie algebra `k` is abelian. -/
theorem LieAlgebra.formalLoopAlgebra_self_lie_eq_zero (x y : LieAlgebra.formalLoopAlgebra k k) :
    ⁅x, y⁆ = 0 := by
  let L := LieAlgebra.formalLoopAlgebra k k
  induction x using TensorProduct.induction_on with
  | zero => exact zero_lie (L := L) (M := L) y
  | tmul f a =>
    induction y using TensorProduct.induction_on with
    | zero => exact lie_zero (L := L) (M := L) _
    | tmul h b =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, Ring.lie_def, mul_comm a b, sub_self, tmul_zero]
    | add u v hu hv => rw [lie_add (L := L) (M := L), hu, hv, add_zero]
  | add u v hu hv => rw [add_lie (L := L) (M := L), hu, hv, add_zero]

/-- A linear form on `𝔤((t))` vanishing on some `𝔤 ⊗ tᴺ k[[t]]` is continuous (`k` discrete). -/
theorem LieAlgebra.continuous_of_loopCongruence_le_ker (g : Type*) [LieRing g] [LieAlgebra k g]
    {N : ℕ} (f : LieAlgebra.formalLoopAlgebra k g →ₗ[k] k)
    (hf : LieAlgebra.loopCongruence k g N ≤ LinearMap.ker f) :
    @Continuous _ _ (LieAlgebra.loopTopology k g) ⊥ f := by
  let := LieAlgebra.loopTopology k g; let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  refine continuous_discrete_rng.2 fun b => ?_
  by_cases h : ∃ m, f m = b
  · obtain ⟨m, rfl⟩ := h
    have e : f ⁻¹' {f m} = {z | z - m ∈ LinearMap.ker f} := Set.ext fun z => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, LinearMap.mem_ker,
        map_sub, sub_eq_zero]
    rw [e]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, ⟨N, hf⟩, m, rfl⟩
  · convert isOpen_empty
    exact Set.eq_empty_of_forall_notMem fun z hz => h ⟨z, hz⟩

/-- The `tⁿ`-coefficient `φₙ` of `k((t)) ⊗ k`, `n < 0`, vanishes on `k[[t]] = k ⊗ t⁰ k[[t]]`. -/
theorem LieAlgebra.loopCongruence_zero_le_ker_coeff {n : ℤ} (hn : n < 0) :
    LieAlgebra.loopCongruence k k 0 ≤ LinearMap.ker φ[n] := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, a, hf, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, rid_tmul, map_smul, HahnSeries.coeff.linearMap_apply,
    ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, HahnSeries.coeff.addMonoidHom_apply,
    hf n (by exact_mod_cast hn), smul_eq_mul, mul_zero]

/-- The residue-type form `φ₋₁ ∧ φ₋₂` on `k((t)) ⊗ k` (`g = k` abelian) is a continuous 2-cocycle:
alternating, the cocycle identity is `0 = 0`, and it is constant on cosets of `k[[t]]`. -/
theorem LieAlgebra.coeff_wedge_mem_loopContinuousTwoCocycle :
    ω₁₂ ∈ LieAlgebra.loopContinuousTwoCocycle k k := by
  refine ⟨fun x => by
    simp only [Int.reduceNeg, LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, HahnSeries.coeff.linearMap_apply,
      ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, HahnSeries.coeff.addMonoidHom_apply,
      LinearMap.mul_apply_apply, mul_comm, sub_self], fun x y z => by
    simp only [LieAlgebra.formalLoopAlgebra_self_lie_eq_zero, map_zero, LinearMap.zero_apply,
      add_zero], ?_⟩
  let := LieAlgebra.loopTopology k k; let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  have h1 : Continuous φ[-1] := LieAlgebra.continuous_of_loopCongruence_le_ker k _
    (LieAlgebra.loopCongruence_zero_le_ker_coeff (by norm_num))
  have h2 : Continuous φ[-2] := LieAlgebra.continuous_of_loopCongruence_le_ker k _
    (LieAlgebra.loopCongruence_zero_le_ker_coeff (by norm_num))
  show Continuous fun p : _ × _ => ω₁₂ p.1 p.2
  exact ((continuous_of_discreteTopology
    (f := fun q : (k × k) × (k × k) => q.1.1 * q.1.2 - q.2.1 * q.2.2)).comp
    (((h1.comp continuous_fst).prodMk (h2.comp continuous_snd)).prodMk
      ((h2.comp continuous_fst).prodMk (h1.comp continuous_snd)))).congr fun p => by
    simp only [Function.comp_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply']

/-- The class of `φ₋₁ ∧ φ₋₂` in `H²_cont(k((t)), k)` is nonzero (for `g = k` abelian every
continuous coboundary `-f ∘ [·, ·]` is `0`, and `(φ₋₁ ∧ φ₋₂)(t⁻¹, t⁻²) = 1`). -/
theorem LieAlgebra.loopContinuousSecondCohomology_mk_coeff_wedge_ne_zero :
    (Submodule.Quotient.mk ⟨ω₁₂, LieAlgebra.coeff_wedge_mem_loopContinuousTwoCocycle⟩ :
      LieAlgebra.loopContinuousSecondCohomology k k) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
  rintro ⟨f, _, e⟩
  have := e (HahnSeries.single (-1) 1 ⊗ₜ 1) (HahnSeries.single (-2) 1 ⊗ₜ 1)
  rw [LieAlgebra.formalLoopAlgebra_self_lie_eq_zero, map_zero, neg_zero] at this
  simp only [Int.reduceNeg, LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, rid_tmul, one_smul,
    HahnSeries.coeff.linearMap_apply, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe,
    HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_single_same, LinearMap.mul_apply_apply,
    mul_one, ne_eq, neg_inj, OfNat.ofNat_ne_one, not_false_eq_true, HahnSeries.coeff_single_of_ne,
    map_zero, OfNat.one_ne_ofNat, sub_zero, one_ne_zero] at this

/-- `H²_cont(k((t)), k) ≠ 0` for the one-dimensional abelian Lie algebra `k`. -/
theorem LieAlgebra.nontrivial_loopContinuousSecondCohomology_self :
    Nontrivial (LieAlgebra.loopContinuousSecondCohomology k k) :=
  ⟨⟨_, 0, LieAlgebra.loopContinuousSecondCohomology_mk_coeff_wedge_ne_zero⟩⟩

/-- Degenerate: `𝔤 = 0` gives `H²_cont = 0`. -/
theorem LieAlgebra.subsingleton_loopContinuousSecondCohomology (g : Type*) [LieRing g]
    [LieAlgebra k g] [Subsingleton g] :
    Subsingleton (LieAlgebra.loopContinuousSecondCohomology k g) := by
  have : Subsingleton (LieAlgebra.formalLoopAlgebra k g) := ⟨fun x y => by
    have h : ∀ z : LieAlgebra.formalLoopAlgebra k g, z = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul f a => rw [Subsingleton.elim a 0, tmul_zero]
      | add u v hu hv => rw [hu, hv, add_zero]
    rw [h x, h y]⟩
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  congr 1
  exact Subtype.ext (LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero])

end SecondCohomology

section Weyl
variable {R : Type*} [CommRing R] {A Δ : Type*} [Ring A] [Algebra R A] (a aStar : Δ → ℤ → A)

/-- `a*_{β,m} a_{α,n} ∈ A_g¹` (the `A_g⁰`-factor on the left). -/
theorem BetaGamma.aStar_mul_a_mem_weylOne (α β : Δ) (m n : ℤ) :
    aStar β m * a α n ∈ BetaGamma.weylOne R a aStar :=
  Submodule.subset_span ⟨aStar β m, Algebra.subset_adjoin ⟨(β, m), rfl⟩, α, n, rfl⟩

variable {a aStar}

/-- The completion of `{0}` is `{0}`: every component is prescribed. -/
theorem BetaGamma.completedWeylAlgebra.eq_zero_of_mem_completionOf_zero
    (P : BetaGamma.completedWeylAlgebra a aStar)
    (h : P ∈ BetaGamma.completedWeylAlgebra.completionOf ({0} : Set A)) : P = 0 := by
  apply Subtype.ext; funext p
  obtain ⟨y, hy, e⟩ := h p
  rw [← e, Set.mem_singleton_iff.1 hy, Submodule.Quotient.mk_zero]
  rfl

/-- The completion of all of `A_g` is all of `Ã_g` (every component `P mod I_{N,M}` is the
class of an element of `A_g`). -/
theorem BetaGamma.completedWeylAlgebra.completionOf_univ :
    BetaGamma.completedWeylAlgebra.completionOf (a := a) (aStar := aStar) (Set.univ : Set A) =
      Set.univ :=
  Set.eq_univ_of_forall fun P p =>
    ⟨_, Set.mem_univ _, (Submodule.Quotient.mk_surjective _ (P.1 p)).choose_spec⟩

/-- `0 ∈ completionOf {0}`: with `eq_zero_of_mem_completionOf_zero`, the completion of `{0}` is
exactly `{0}`. -/
theorem BetaGamma.completedWeylAlgebra.zero_mem_completionOf_zero :
    (0 : BetaGamma.completedWeylAlgebra a aStar) ∈
      BetaGamma.completedWeylAlgebra.completionOf ({0} : Set A) :=
  fun _ => ⟨0, rfl, Submodule.Quotient.mk_zero _⟩

/-- Degenerate: with `a* = 0`, `A⁰ = R·1` (the subalgebra `⊥`). -/
theorem BetaGamma.weylZero_zero : BetaGamma.weylZero R (0 : Δ → ℤ → A) = ⊥ :=
  eq_bot_iff.2 (Algebra.adjoin_le fun _ ⟨_, e⟩ => e ▸ zero_mem _)

/-- Degenerate: with `a = 0`, `A¹ = 0`. -/
theorem BetaGamma.weylOne_zero : BetaGamma.weylOne R (0 : Δ → ℤ → A) aStar = ⊥ :=
  eq_bot_iff.2 (Submodule.span_le.2 fun x ⟨P, _, α, n, e⟩ => by
    rw [e, Pi.zero_apply, Pi.zero_apply, mul_zero]; exact zero_mem (⊥ : Submodule R A))

end Weyl

section Completed
variable {g : Type*} [LieRing g] [LieAlgebra k g] [TopologicalSpace g] {B : Type*} [Ring B]
  [Algebra k B] (ι : g →ₗ[k] B)

/-- Degenerate: for `𝔤` discrete, `⊥` is the least open subalgebra and `B̄ ≅ B`. -/
theorem LieAlgebra.completedAlong.nonempty_linearEquiv_of_discrete [DiscreteTopology g] :
    Nonempty (LieAlgebra.completedAlong k g ι ≃ₗ[B] B) := by
  let a₀ : {a : LieSubalgebra k g // IsOpen (a : Set g)} := ⟨⊥, isOpen_discrete _⟩
  have h0 : Submodule.span B (ι '' (a₀.1 : Set g)) = ⊥ := by
    rw [LieSubalgebra.bot_coe, Set.image_singleton, map_zero, Submodule.span_zero_singleton]
  let e : LieAlgebra.completedAlong k g ι ≃ₗ[B] B ⧸ Submodule.span B (ι '' (a₀.1 : Set g)) :=
    { toFun := fun x => x.1 a₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z => ⟨fun a => Submodule.factor
          (Submodule.span_mono (Set.image_mono (bot_le : a₀.1 ≤ a.1))) z, fun a a' h => by
        induction z using Submodule.Quotient.induction_on
        rfl⟩
      left_inv := fun x => Subtype.ext (funext fun a => x.2 a a₀ bot_le)
      right_inv := fun z => by
        induction z using Submodule.Quotient.induction_on
        rfl }
  exact ⟨e.trans (Submodule.quotEquivOfEqBot _ h0)⟩

open scoped Classical in
/-- A non-compatible family is excluded: for `𝔤 ≠ 0` discrete and `ι = 0`, the family equal to `0`
at `⊥` and to `1` elsewhere is not in `B̄`. -/
theorem LieAlgebra.completedAlong.not_mem_of_discrete [DiscreteTopology g] [Nontrivial g]
    [Nontrivial B] :
    (fun a : {a : LieSubalgebra k g // IsOpen (a : Set g)} =>
      if a.1 = ⊥ then 0 else Submodule.Quotient.mk 1) ∉
        LieAlgebra.completedAlong k g (0 : g →ₗ[k] B) := by
  intro hx
  have htop : (⊤ : LieSubalgebra k g) ≠ ⊥ := fun h => by
    obtain ⟨x, hx⟩ := exists_ne (0 : g)
    exact hx ((LieSubalgebra.mem_bot x).1 (h ▸ LieSubalgebra.mem_top x))
  have h := hx ⟨⊤, isOpen_univ⟩ ⟨⊥, isOpen_discrete _⟩ bot_le
  dsimp only at h
  rw [if_pos rfl, map_zero, if_neg htop, eq_comm, Submodule.Quotient.mk_eq_zero,
    Submodule.span_eq_bot.2 fun z hz => by obtain ⟨y, _, hy⟩ := hz; rw [← hy]; rfl,
    Submodule.mem_bot] at h
  exact one_ne_zero h

/-- The inverse-limit topology: the kernels `{x | x_a = 0}` of the projections `B̄ → B/(B·a)` are a
basis of neighbourhoods of `0` (neither the discrete nor the indiscrete topology). -/
theorem LieAlgebra.completedAlong.hasBasis_nhds_zero :
    (nhds (0 : LieAlgebra.completedAlong k g ι)).HasBasis
      (fun _ : {a : LieSubalgebra k g // IsOpen (a : Set g)} => True)
      (fun a => {x | x.1 a = 0}) := by
  let _ : ∀ a : {a : LieSubalgebra k g // IsOpen (a : Set g)},
      TopologicalSpace (B ⧸ Submodule.span B (ι '' (a.1 : Set g))) := fun _ => ⊥
  have _ : ∀ a : {a : LieSubalgebra k g // IsOpen (a : Set g)},
      DiscreteTopology (B ⧸ Submodule.span B (ι '' (a.1 : Set g))) := fun _ => ⟨rfl⟩
  have h : nhds (0 : LieAlgebra.completedAlong k g ι) = Filter.comap Subtype.val
      (nhds (0 : ∀ a : {a : LieSubalgebra k g // IsOpen (a : Set g)},
        B ⧸ Submodule.span B (ι '' (a.1 : Set g)))) := nhds_induced _ _
  rw [h, nhds_pi]
  have hb := (Filter.hasBasis_pi fun a : {a : LieSubalgebra k g // IsOpen (a : Set g)} =>
    (nhds_discrete (B ⧸ Submodule.span B (ι '' (a.1 : Set g)))).symm ▸ Filter.hasBasis_pure 0).comap
      (Subtype.val : LieAlgebra.completedAlong k g ι → _)
  refine hb.to_hasBasis (fun I hI => ?_) (fun a _ => ⟨({a}, fun _ => ()),
    ⟨Set.finite_singleton a, fun _ _ => trivial⟩, fun x hx => hx a rfl⟩)
  have : Nonempty {a : LieSubalgebra k g // IsOpen (a : Set g)} := ⟨⟨⊤, isOpen_univ⟩⟩
  obtain ⟨z, hz⟩ := Directed.finset_le (r := (· ≥ ·))
    (f := fun a : {a : LieSubalgebra k g // IsOpen (a : Set g)} => a.1)
    (fun a₁ a₂ => ⟨⟨a₁.1 ⊓ a₂.1, by rw [LieSubalgebra.coe_inf]; exact a₁.2.inter a₂.2⟩,
      inf_le_left, inf_le_right⟩) hI.1.toFinset
  refine ⟨z, trivial, fun x (hx : x.1 z = 0) a ha => ?_⟩
  show x.1 a = 0
  rw [← x.2 a z (hz a (hI.1.mem_toFinset.2 ha)), hx, map_zero]

variable [LieAlgebra.IsRightContinuousAlong k g ι]

/-- `y ∈ 𝔨` lies in the closure `I` of `B̄·𝔨`. -/
theorem LieAlgebra.completedAlong.const_mem_closedIdeal (𝔨 : LieSubalgebra k g) {y : g}
    (hy : y ∈ 𝔨) :
    (⟨fun _ => Submodule.Quotient.mk (ι y), fun _ _ _ => Submodule.factor_mk _ _⟩ :
      LieAlgebra.completedAlong k g ι) ∈ LieAlgebra.completedAlong.closedIdeal (ι := ι) 𝔨 :=
  fun _ => ⟨ι y, Submodule.subset_span ⟨y, hy, rfl⟩, rfl⟩

/-- Degenerate: `I_(𝔤,0) = 0`, so every element normalizes it: `D̃_(𝔤,0) = B̄`. -/
theorem LieAlgebra.completedAlong.normalizer_bot :
    LieAlgebra.completedAlong.normalizer (ι := ι) ⊥ = ⊤ := by
  refine eq_top_iff.2 fun x _ y hy => ?_
  have : y = 0 := Subtype.ext (funext fun a => by
    obtain ⟨s, hs, e⟩ := hy a
    rw [LieSubalgebra.bot_coe, Set.image_singleton, map_zero, Submodule.span_zero_singleton,
      SetLike.mem_coe, Submodule.mem_bot] at hs
    rw [← e, hs, map_zero]
    rfl)
  rw [this, zero_mul]
  exact zero_mem _

/-- Degenerate: `I_(𝔤,0) = 0`, the closure of `B̄·0` is `0`. -/
theorem LieAlgebra.completedAlong.closedIdeal_bot :
    LieAlgebra.completedAlong.closedIdeal (ι := ι) ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun y hy => (Submodule.mem_bot _).2 (Subtype.ext (funext fun a => ?_))
  obtain ⟨s, hs, e⟩ := hy a
  rw [LieSubalgebra.bot_coe, Set.image_singleton, map_zero, Submodule.span_zero_singleton,
    SetLike.mem_coe, Submodule.mem_bot] at hs
  rw [← e, hs, map_zero]
  rfl

/-- Degenerate: `D_(𝔤,0) = D̃_(𝔤,0)/I_(𝔤,0) ≅ B̄` as rings. -/
theorem LieAlgebra.completedAlong.nonempty_reduction_bot_ringEquiv :
    Nonempty (LieAlgebra.completedAlong.reduction (ι := ι) ⊥ ≃+*
      LieAlgebra.completedAlong k g ι) := by
  have hN : (⊤ : Subalgebra k (LieAlgebra.completedAlong k g ι)) ≤
      LieAlgebra.completedAlong.normalizer (ι := ι) ⊥ := fun x _ y hy => by
    rw [LieAlgebra.completedAlong.closedIdeal_bot ι, Submodule.mem_bot] at hy ⊢
    rw [hy, zero_mul]
  let ψ : LieAlgebra.completedAlong k g ι →+* LieAlgebra.completedAlong.reduction (ι := ι) ⊥ :=
    (RingCon.mk' _).comp ((Subalgebra.inclusion hN).toRingHom.comp
      (Subalgebra.topEquiv (R := k)).symm.toRingHom)
  refine ⟨(RingEquiv.ofBijective ψ ⟨fun x y hxy => ?_, fun z => ?_⟩).symm⟩
  · have := (RingCon.eq _).1 hxy
    rw [TwoSidedIdeal.rel_iff, TwoSidedIdeal.mem_mk'] at this
    have h0 := (Submodule.mem_bot _).1
      ((LieAlgebra.completedAlong.closedIdeal_bot ι).le this)
    exact sub_eq_zero.1 h0
  · obtain ⟨n, rfl⟩ := RingCon.mk'_surjective _ z
    exact ⟨n.1, rfl⟩

end Completed

section CompletedComm
variable {g : Type*} [LieRing g] [LieAlgebra k g] [TopologicalSpace g] {B : Type*} [CommRing B]
  [Algebra k B] (ι : g →ₗ[k] B)
open private mul_val_eq from Canon.LinearAlgebra.TateVectorSpace.LieAlgebra

/-- For `B` commutative (`B = Sym 𝔤`) the constant family `ι y` lies in `D̃_(𝔤,K)`: at each `a`,
`(z · ι y)_a = s · ι y` with `s ∈ B·𝔨` a lift of `z_a`, and `B·𝔨` is an ideal. -/
theorem LieAlgebra.completedAlong.const_mem_normalizer (𝔨 : LieSubalgebra k g) (y : g) :
    (⟨fun _ => Submodule.Quotient.mk (ι y), fun _ _ _ => Submodule.factor_mk _ _⟩ :
      LieAlgebra.completedAlong k g ι) ∈ LieAlgebra.completedAlong.normalizer (ι := ι) 𝔨 :=
  fun z hz a => by
    obtain ⟨s, hs, e⟩ := hz a
    exact ⟨s * ι y, by rw [mul_comm]; exact Submodule.smul_mem _ _ hs,
      (mul_val_eq z _ rfl (fun j hj => by rw [mul_comm]; exact Submodule.smul_mem _ _ hj)
        e).symm⟩

/-- For `B` commutative and `y ∈ 𝔨` the class of `ι y ∈ D̃_(𝔤,K)` in
`D_(𝔤,K) = D̃/(I ∩ D̃)` is `0` (the quotient by `I` is taken). -/
theorem LieAlgebra.completedAlong.reduction_mk_const_eq_zero (𝔨 : LieSubalgebra k g) {y : g}
    (hy : y ∈ 𝔨) :
    (RingCon.mk' _ ⟨_, LieAlgebra.completedAlong.const_mem_normalizer ι 𝔨 y⟩ :
      LieAlgebra.completedAlong.reduction (ι := ι) 𝔨) = 0 := by
  refine ((RingCon.eq _).2 ?_).trans (map_zero (RingCon.mk' _))
  rw [TwoSidedIdeal.rel_iff, sub_zero, TwoSidedIdeal.mem_mk']
  exact fun _ => ⟨ι y, Submodule.subset_span ⟨y, hy, rfl⟩, rfl⟩

end CompletedComm

section Poisson
variable {g : Type*} [LieRing g] [LieAlgebra k g] [TopologicalSpace g]
open private kk_ι_ι kk_mk_mem_of_lift from Canon.LinearAlgebra.TateVectorSpace.LieAlgebra

/-- Degenerate: `I^cl_(𝔤,0) = 0`, so every element Poisson-normalizes it: `P̃_(𝔤,0) = Sym̄g`. -/
theorem LieAlgebra.completedAlong.poissonNormalizer_bot :
    LieAlgebra.completedAlong.poissonNormalizer k g ⊥ = ⊤ :=
  eq_top_iff.2 fun _ _ y hy _ _ _ _ _ _ => by
    rw [(LieSubalgebra.mem_bot y).1 hy, map_zero, map_zero, Submodule.Quotient.mk_zero]
    exact zero_mem _

/-- `ι(𝔨) ⊆ P̃_(𝔤,K)`: `{ι y, ι y'} = ι [y, y'] ∈ Sym 𝔤·𝔨` for `y, y' ∈ 𝔨` (`𝔨` a subalgebra). -/
theorem LieAlgebra.completedAlong.const_mem_poissonNormalizer (𝔨 : LieSubalgebra k g) {y : g}
    (hy : y ∈ 𝔨) :
    (⟨fun _ => Submodule.Quotient.mk (SymmetricAlgebra.ι k g y), fun _ _ _ =>
      Submodule.factor_mk _ _⟩ : LieAlgebra.completedAlong k g (SymmetricAlgebra.ι k g)) ∈
        LieAlgebra.completedAlong.poissonNormalizer k g 𝔨 :=
  fun y' hy' _ _ hle had _ hb => kk_mk_mem_of_lift hle had hb (by
    rw [kk_ι_ι]
    exact ⟨_, Submodule.subset_span ⟨_, 𝔨.lie_mem hy hy', rfl⟩, rfl⟩)

/-- Test (exclusion): for `𝔤` discrete, `y ∈ 𝔨` and `[x, y] ∉ 𝔨`, `ι x ∉ P̃_(𝔤,K)`: then
`Sym̄g = Sym 𝔤` and `{ι x, ι y} = ι [x, y] ∉ Sym 𝔤·𝔨`. -/
theorem LieAlgebra.completedAlong.not_mem_poissonNormalizer_of_discrete [DiscreteTopology g]
    {𝔨 : LieSubalgebra k g} {x y : g} (hy : y ∈ 𝔨) (hxy : ⁅x, y⁆ ∉ 𝔨) :
    (⟨fun _ => Submodule.Quotient.mk (SymmetricAlgebra.ι k g x), fun _ _ _ =>
      Submodule.factor_mk _ _⟩ : LieAlgebra.completedAlong k g (SymmetricAlgebra.ι k g)) ∉
        LieAlgebra.completedAlong.poissonNormalizer k g 𝔨 := by
  intro h
  obtain ⟨s, hs, e⟩ := h y hy ⟨⊥, isOpen_discrete _⟩ ⟨⊥, isOpen_discrete _⟩ le_rfl
    (fun u hu => by rw [(LieSubalgebra.mem_bot u).1 hu, zero_lie]; exact zero_mem _) _ rfl
  rw [kk_ι_ι] at e
  have h0 := (Submodule.Quotient.eq _).1 e
  rw [LieSubalgebra.bot_coe, Set.image_singleton, map_zero, Submodule.span_zero_singleton,
    Submodule.mem_bot, sub_eq_zero] at h0
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_notMem (p := 𝔨.toSubmodule) hxy
  have hΦ : ∀ z ∈ Submodule.span (SymmetricAlgebra k g) (SymmetricAlgebra.ι k g '' 𝔨),
      SymmetricAlgebra.lift φ z = 0 := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, hu, rfl⟩ := hz
      rw [SymmetricAlgebra.lift_ι_apply]
      exact hle hu
    | zero => exact map_zero _
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul r u _ hu => rw [smul_eq_mul, map_mul, hu, mul_zero]
  exact hφ (by rw [← SymmetricAlgebra.lift_ι_apply φ, ← h0]; exact hΦ s hs)

/-- For `y ∈ 𝔨` the class of `ι y ∈ P̃_(𝔤,K)` in `P_(𝔤,K) = P̃/I^cl` is `0` (the quotient by
`I^cl` is taken). -/
theorem LieAlgebra.completedAlong.poissonReduction_mk_const_eq_zero (𝔨 : LieSubalgebra k g)
    {y : g} (hy : y ∈ 𝔨) :
    (RingCon.mk' _ ⟨_, LieAlgebra.completedAlong.const_mem_poissonNormalizer 𝔨 hy⟩ :
      LieAlgebra.completedAlong.poissonReduction k g 𝔨) = 0 := by
  refine ((RingCon.eq _).2 ?_).trans (map_zero (RingCon.mk' _))
  rw [TwoSidedIdeal.rel_iff, sub_zero, TwoSidedIdeal.mem_mk']
  exact LieAlgebra.completedAlong.const_mem_closedIdeal _ 𝔨 hy

/-- Degenerate: `P_(𝔤,0) = P̃_(𝔤,0)/I^cl_(𝔤,0) ≅ Sym̄g` as rings. -/
theorem LieAlgebra.completedAlong.nonempty_poissonReduction_bot_ringEquiv :
    Nonempty (LieAlgebra.completedAlong.poissonReduction k g ⊥ ≃+*
      LieAlgebra.completedAlong k g (SymmetricAlgebra.ι k g)) := by
  have hN := (LieAlgebra.completedAlong.poissonNormalizer_bot (k := k) (g := g)).ge
  let ψ : LieAlgebra.completedAlong k g (SymmetricAlgebra.ι k g) →+*
      LieAlgebra.completedAlong.poissonReduction k g ⊥ :=
    (RingCon.mk' _).comp ((Subalgebra.inclusion hN).toRingHom.comp
      (Subalgebra.topEquiv (R := k)).symm.toRingHom)
  refine ⟨(RingEquiv.ofBijective ψ ⟨fun x y hxy => ?_, fun z => ?_⟩).symm⟩
  · have := (RingCon.eq _).1 hxy
    rw [TwoSidedIdeal.rel_iff, TwoSidedIdeal.mem_mk'] at this
    have h0 := (Submodule.mem_bot _).1
      ((LieAlgebra.completedAlong.closedIdeal_bot (SymmetricAlgebra.ι k g)).le this)
    exact sub_eq_zero.1 h0
  · obtain ⟨n, rfl⟩ := RingCon.mk'_surjective _ z
    exact ⟨n.1, rfl⟩

end Poisson

section Renormalized
variable {R : Type*} [CommRing R] (h : R) {A : Type*} [Ring A] [Algebra R A]
  (D : Subalgebra R (A ⊗[R] Localization.Away h))

/-- If `h ∈ S` then `1 = h/h ∈ U₁^♮`. -/
theorem Algebra.one_mem_renormalizedDegreeOne (S : Set A)
    (hS : ∀ a ∈ S, a ⊗ₜ (IsLocalization.Away.invSelf h : Localization.Away h) ∈ D)
    (hh : algebraMap R A h ∈ S) : 1 ∈ Algebra.renormalizedDegreeOne h D S hS := by
  have e : (⟨_, hS _ hh⟩ : D) = 1 := Subtype.ext <| by
    show algebraMap R A h ⊗ₜ[R] (IsLocalization.Away.invSelf h : Localization.Away h) = 1
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def,
      IsLocalization.Away.mul_invSelf, ← Algebra.TensorProduct.one_def]
  exact ⟨_, hh, by rw [e, map_one]⟩

/-- Degenerate: `S = ∅` gives `U₁^♮ = ∅`. -/
theorem Algebra.renormalizedDegreeOne_empty :
    Algebra.renormalizedDegreeOne h D ∅ (fun a ha => ((Set.mem_empty_iff_false a).1 ha).elim) =
      ∅ :=
  Set.subset_empty_iff.1 fun _ ⟨_, ha, _⟩ => ((Set.mem_empty_iff_false _).1 ha).elim

end Renormalized

section ClosedIdeal

/-- For the indiscrete topology the closed left ideal generated by `∅` is everything (the
closure is taken, not just the span). -/
theorem Submodule.closedIdealSpan_empty_of_indiscrete :
    @Submodule.closedIdealSpan ℚ _ ⊤ ∅ = ⊤ := by
  let _ : TopologicalSpace ℚ := ⊤
  refine eq_top_iff.2 (le_sInf fun W hW => ?_)
  rcases (TopologicalSpace.isOpen_top_iff _).1 hW.1.isOpen_compl with hc | hc
  · intro x _
    show x ∈ (W : Set ℚ)
    rw [Set.compl_empty_iff.1 hc]
    trivial
  · intro x _
    have h0 : (0 : ℚ) ∈ (W : Set ℚ)ᶜ := by rw [hc]; trivial
    exact absurd W.zero_mem h0

/-- For the discrete topology the closed left ideal generated by `S` is the left ideal `A·S`. -/
theorem Submodule.closedIdealSpan_of_discrete (A : Type*) [Ring A] (S : Set A) :
    @Submodule.closedIdealSpan A _ ⊥ S = Submodule.span A S := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  exact le_antisymm (sInf_le ⟨isClosed_discrete _, Submodule.subset_span⟩)
    (le_sInf fun W hW => Submodule.span_le.2 hW.2)

/-- Agreement with Mathlib: in a topological ring the closed left ideal generated by `S` is
`Ideal.closure` of `Ideal.span S`. -/
theorem Submodule.closedIdealSpan_eq_closure_span {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] (S : Set A) :
    Submodule.closedIdealSpan S = (Ideal.span S).closure :=
  le_antisymm
    (sInf_le ⟨by rw [Ideal.coe_closure]; exact isClosed_closure,
      Ideal.subset_span.trans subset_closure⟩)
    (le_sInf fun W hW => show closure (Ideal.span S : Set A) ⊆ W from
      closure_minimal (Submodule.span_le.2 hW.2) hW.1)

/-- `z ∈ 𝓘 = I ∩ Z` iff `z ∈ I`. -/
theorem Submodule.mem_centerIdeal {A : Type*} [Ring A] (I : Submodule A A) (z : Subring.center A) :
    z ∈ I.centerIdeal ↔ (z : A) ∈ I :=
  Iff.rfl

/-- Degenerate: `𝓘 = 0 ∩ Z = 0`. -/
theorem Submodule.centerIdeal_bot (A : Type*) [Ring A] :
    (⊥ : Submodule A A).centerIdeal = ⊥ :=
  eq_bot_iff.2 fun _ hz => (Submodule.mem_bot _).2 (Subtype.ext ((Submodule.mem_bot A).1 hz))

/-- `𝓘 = I ∩ Z` for `I` the unit ideal is the unit ideal of `Z`. -/
theorem Submodule.centerIdeal_top (A : Type*) [Ring A] :
    Submodule.centerIdeal (⊤ : Submodule A A) = ⊤ :=
  eq_top_iff.2 fun z _ => (Submodule.mem_top : (z : A) ∈ (⊤ : Submodule A A))

end ClosedIdeal

section HarishChandra

/-- The trivial group `Spec k` has `Lie K = 0`. -/
theorem HopfAlgebra.epsDerivations_self_tateLie : HopfAlgebra.epsDerivations k k = ⊥ := by
  refine eq_bot_iff.2 fun δ hδ => (Submodule.mem_bot k).2 (LinearMap.ext_ring ?_)
  have h1 := hδ 1 1
  simp only [mul_one, Bialgebra.counit_one, one_mul] at h1
  simp only [LinearMap.zero_apply]
  linear_combination -h1

/-- Every `(𝔥, K)` carries the trivial Harish-Chandra pair structure (`K` acting trivially,
`i = 0`): `i` need not be injective. -/
theorem LieAlgebra.AlgebraicHarishChandraPair.nonempty (H : Type _) [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (h : Type*) [LieRing h] [LieAlgebra k h] [FiniteDimensional k h] :
    Nonempty (LieAlgebra.AlgebraicHarishChandraPair k H h) :=
  ⟨{ ad :=
      { coact := (TensorProduct.mk k h H).flip 1
        coassoc := by
          ext x
          simp only [LinearMap.rTensor_comp_flip_mk, LinearMap.coe_comp, LinearEquiv.coe_coe,
            Function.comp_apply, LinearMap.flip_apply, mk_apply, assoc_tmul,
            LinearMap.lTensor_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
        coact_counit := by
          ext x
          simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
            LinearMap.flip_apply, mk_apply, LinearMap.lTensor_tmul, Bialgebra.counit_one, rid_tmul,
            one_smul, LinearMap.id_coe, id_eq] }
     ad_bracket := by
       ext x y
       simp only [AlgebraTensorModule.curry_apply,
         LinearMap.restrictScalars_self, curry_apply, LinearMap.coe_comp,
         LieModuleHom.coe_toLinearMap, Function.comp_apply, LieModule.toModuleHom_apply,
         LinearMap.flip_apply, mk_apply, LinearEquiv.coe_coe, map_tmul,
         tensorTensorTensorComm_tmul, LinearMap.mul'_apply, mul_one]
     ι := 0
     bracket_ι := fun ξ x => by
       have h1 := ξ.2 1 1
       simp only [mul_one, Bialgebra.counit_one, one_mul] at h1
       have h0 : (ξ : H →ₗ[k] k) 1 = 0 := by linear_combination -h1
       simp only [LieHom.coe_zero, Pi.zero_apply, zero_lie, LinearMap.flip_apply, mk_apply,
         LinearMap.lTensor_tmul, h0, tmul_zero, map_zero]
     isEquivariant := fun _ =>
       (map_zero _).trans (LinearMap.congr_fun (LinearMap.rTensor_zero H) _).symm }⟩

end HarishChandra
