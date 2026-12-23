import Canon.NumberTheory.PAdicHodge.Overconvergent.Representation

open TensorProduct Filter Topology

noncomputable section

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {F : Type*} [CommRing F] [CharP F p] [PerfectRing F p]
  (v : AddValuation F (WithTop ℝ))

/-- `1 = [1] ∈ Ã^{(0,r]}` (its Teichmüller coordinates vanish beyond the first). -/
theorem one_mem_overconvergent (r : ℝ) : (1 : WittVector p F) ∈ overconvergent v r := by
  rw [mem_overconvergent]
  intro M
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [show teichmullerCoeff p (1 : WittVector p F) k = 0 by
    rw [teichmullerCoeff, one_coeff_eq_of_pos p F k hk, map_zero], AddValuation.map_zero, top_add]
  exact le_top

end WittVector

section Fields

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p] [PerfectRing F p]
  (v : AddValuation F (WithTop ℝ))

/-- For `B = B̃`, `A^{(0,r]} = Ã^{(0,r]} ∩ B̃` is `Ã^{(0,r]}`. -/
theorem WittVector.overconvergentOf_top (r : ℝ) :
    WittVector.overconvergentOf v (⊤ : Subfield (BTilde p F)) r = WittVector.overconvergent v r :=
  Set.inter_eq_left.2 fun x _ => Subfield.mem_top (algebraMap (WittVector p F) (BTilde p F) x)

/-- `A^{(0,r]} ⊆ A†` for every `r > 0`. -/
theorem WittVector.overconvergentOf_subset_overconvergentDaggerOf (B : Subfield (BTilde p F))
    {r : ℝ} (hr : 0 < r) :
    WittVector.overconvergentOf v B r ⊆ WittVector.overconvergentDaggerOf v B :=
  Set.inter_subset_inter_left _ fun _ hx => Set.mem_iUnion₂_of_mem hr hx

/-- For `B = B̃`, `B† = B̃† ∩ B̃` is `B̃†`. -/
theorem BTilde.overconvergentDaggerOf_top :
    BTilde.overconvergentDaggerOf p v (⊤ : Subfield (BTilde p F)) =
      BTilde.overconvergentDagger p v :=
  Set.inter_eq_left.2 fun x _ => Subfield.mem_top x

/-- `x ∈ Λ_{K,n} = ϕ⁻ⁿ(Λ_K)` iff `ϕⁿ(x) ∈ Λ_K`. -/
theorem BTilde.mem_frobeniusTwist_iff (n : ℕ) (S : Set (BTilde p F)) (x : BTilde p F) :
    x ∈ BTilde.frobeniusTwist p F n S ↔ (BTilde.frobenius p F)^[n] x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [Function.LeftInverse.iterate (fun z => (BTilde.frobenius p F).apply_symm_apply z) n y]
  · intro h
    exact ⟨_, h,
      Function.LeftInverse.iterate (fun z => (BTilde.frobenius p F).symm_apply_apply z) n x⟩

/-- `Λ_K = Λ^{H_K}` for `Λ = K̄` is the cyclotomic `ℤ_p`-extension `K^∞ = K̄^{H_K}`, not `K`. -/
theorem Set.zpInvariants_univ (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] :
    Set.zpInvariants p K Kbar (Set.univ : Set Kbar) =
      (IntermediateField.cyclotomicZpExtension p K Kbar : Set Kbar) := by
  ext x
  simp only [Set.zpInvariants, Set.univ_inter, MulAction.mem_fixedPoints, Subtype.forall,
    Subgroup.mk_smul, SetLike.mem_coe, IntermediateField.cyclotomicZpExtension,
    IntermediateField.mem_fixedField_iff, AlgEquiv.smul_def]

/-- `p⁻¹ ∈ B̃^{(0,r]}`: `B̃^{(0,r]}` is `Ã^{(0,r]}[1/p]`, not `Ã^{(0,r]}`. -/
theorem BTilde.inv_p_mem_overconvergent (r : ℝ) :
    (p : BTilde p F)⁻¹ ∈ BTilde.overconvergent p v r :=
  Set.mem_iUnion.2 ⟨1, 1, WittVector.one_mem_overconvergent v r, by
    show algebraMap (WittVector p F) (BTilde p F) 1 / (p : BTilde p F) ^ 1 = _
    rw [map_one, pow_one, one_div]⟩

/-- `B̃^{(0,r]} ⊆ B̃†` for every `r > 0`. -/
theorem BTilde.overconvergent_subset_overconvergentDagger {r : ℝ} (hr : 0 < r) :
    BTilde.overconvergent p v r ⊆ BTilde.overconvergentDagger p v :=
  fun _ hx => Set.mem_iUnion₂_of_mem hr hx

/-- The balls `{x | v^{(0,r]}(x - a) > n}` of `Ã^{(0,r]}` are open. -/
theorem WittVector.isOpen_overconvergentBall (r : ℝ) (a : WittVector.overconvergent (p := p) v r)
    (n : ℝ) : IsOpen[WittVector.overconvergentTopology p v r]
      {x : WittVector.overconvergent (p := p) v r |
        (n : EReal) <
          WittVector.overconvergentVal v r ((x : WittVector p F) - (a : WittVector p F))} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, n, rfl⟩

/-- The universal property of the inductive-limit topology of `B̃^{(0,r]}`: a map out of it is
continuous iff its composites with every `p⁻ⁿ : Ã^{(0,r]} → B̃^{(0,r]}` are. -/
theorem BTilde.continuous_overconvergent_iff (r : ℝ) {Y : Type*} [t : TopologicalSpace Y]
    (g : BTilde.overconvergent p v r → Y) :
    Continuous[BTilde.overconvergentTopology p v r, t] g ↔
      ∀ n : ℕ, Continuous[WittVector.overconvergentTopology p v r, t]
        (g ∘ fun x : WittVector.overconvergent (p := p) v r =>
          (⟨_, Set.mem_iUnion.2 ⟨n, x, x.2, rfl⟩⟩ : BTilde.overconvergent p v r)) :=
  continuous_iSup_dom.trans (forall_congr' fun _ => continuous_coinduced_dom)

/-- The universal property of the inductive-limit topology of `B̃†`: a map out of it is
continuous iff its restrictions to every `B̃^{(0,r]}`, `r > 0`, are. -/
theorem BTilde.continuous_overconvergentDagger_iff {Y : Type*} [t : TopologicalSpace Y]
    (g : BTilde.overconvergentDagger p v → Y) :
    Continuous[BTilde.overconvergentDaggerTopology p v, t] g ↔
      ∀ (r : ℝ) (hr : 0 < r), Continuous[BTilde.overconvergentTopology p v r, t]
        (g ∘ fun x : BTilde.overconvergent p v r =>
          (⟨x, Set.mem_iUnion₂_of_mem hr x.2⟩ : BTilde.overconvergentDagger p v)) :=
  continuous_iSup_dom.trans (forall_congr' fun _ =>
    continuous_iSup_dom.trans (forall_congr' fun _ => continuous_coinduced_dom))

end Fields

namespace Representation

variable (p : ℕ) [Fact p.Prime] (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
  {F : Type*} [CommRing F] [CharP F p] [PerfectRing F p] (v : AddValuation F (WithTop ℝ))

section General

variable {R : Type*} [CommRing R] {Λ : Type*} [CommRing Λ] [Algebra Λ R]
  {B : Type*} [CommRing B] [Algebra R B] [Algebra Λ B] [IsScalarTower Λ R B]
  [DistribMulAction Gal(Kbar/K) B] [SMulCommClass Gal(Kbar/K) Λ B]
  [SMulCommClass (IntermediateField.cyclotomicZpGal p K Kbar) R B] (ι : B →+* WittVector p F)
  {V : Type*} [AddCommGroup V] [Module Λ V] (ρ : Representation Λ Gal(Kbar/K) V)

/-- `D^{(0,r]}(V) ⊆ D(V)`: its elements are `H_K`-invariant. -/
theorem overconvergentPhiModule_le (r : ℝ) :
    overconvergentPhiModule p K Kbar v (R := R) ι ρ r ≤
      (cyclotomicPhiModule p K Kbar (R := R) B ρ).restrictScalars Λ :=
  inf_le_right

/-- An `H_K`-invariant `b ⊗ w` with `ι b ∈ Ã^{(0,r]}` lies in `D^{(0,r]}(V)`. -/
theorem tmul_mem_overconvergentPhiModule (r : ℝ) (b : B) (w : V)
    (hb : ι b ∈ WittVector.overconvergent v r)
    (hD : b ⊗ₜ[Λ] w ∈ cyclotomicPhiModule p K Kbar (R := R) B ρ) :
    b ⊗ₜ[Λ] w ∈ overconvergentPhiModule p K Kbar v (R := R) ι ρ r :=
  ⟨Submodule.subset_span ⟨b, hb, w, rfl⟩, hD⟩

/-- `D^{(0,r]}(V)` grows as `r` decreases: `D^{(0,r]}(V) ⊆ D^{(0,s]}(V)` for `0 < s ≤ r`. -/
theorem overconvergentPhiModule_antitone {r s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    overconvergentPhiModule p K Kbar v (R := R) ι ρ r ≤
      overconvergentPhiModule p K Kbar v (R := R) ι ρ s := by
  refine inf_le_inf_right _ (Submodule.span_mono ?_)
  rintro _ ⟨b, hb, w, rfl⟩
  refine ⟨b, ?_, w, rfl⟩
  rw [WittVector.mem_overconvergent] at hb ⊢
  intro M
  filter_upwards [hb M] with k hk
  exact hk.trans (add_le_add le_rfl (WithTop.coe_le_coe.2
    (div_le_div_of_nonneg_left (Nat.cast_nonneg k) hs hsr)))

/-- The Frobenius of `D^{(0,r]}(V)` is the Frobenius of `D(V)` restricted. -/
theorem coe_overconvergentPhiModuleFrobenius (r : ℝ) {σ : R →+* R}
    (hΛ : ∀ c : Λ, σ (algebraMap Λ R c) = algebraMap Λ R c) (σB : B →ₛₗ[σ] B)
    (hG : ∀ (g : Gal(Kbar/K)) (b : B), σB (g • b) = g • σB b)
    (hι : ∀ b, ι (σB b) = WittVector.frobenius (ι b))
    (x : overconvergentPhiModule p K Kbar v (R := R) ι ρ r) :
    (overconvergentPhiModuleFrobenius p K Kbar v ι ρ r hΛ σB hG hι x : B ⊗[Λ] V) =
      (cyclotomicPhiModuleFrobenius p K Kbar B ρ hΛ σB hG
        ⟨x, (Submodule.mem_inf.1 x.2).2⟩ : B ⊗[Λ] V) :=
  rfl

/-- Degenerate case `V = 0`: `D^{(0,r]}(0) = 0`. -/
theorem overconvergentPhiModule_eq_bot_of_subsingleton [Subsingleton V] (r : ℝ) :
    overconvergentPhiModule p K Kbar v (R := R) ι ρ r = ⊥ := by
  have : Subsingleton (B ⊗[Λ] V) := by
    refine ⟨fun x y => ?_⟩
    have h : ∀ z : B ⊗[Λ] V, z = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul b w => rw [Subsingleton.elim w 0, tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    rw [h x, h y]
  exact Subsingleton.elim _ _

/-- No representation is overconvergent for a radius `r_K ≤ 0`: `0 < r_V ≤ r_K` is required. -/
theorem not_isOverconvergent_of_nonpos {rK : ℝ} (hrK : rK ≤ 0) :
    ¬ IsOverconvergent p K Kbar v (R := R) ι ρ rK := by
  rintro ⟨rV, h0, h1, -⟩
  linarith

end General

/-- The trivial representation `V = ℤ` is overconvergent (`A = A_K`, `H_K` acting trivially,
any `0 < r ≤ r_K`): `D(V) = A ⊗ 1`, `D^{(0,r]}(V) = A_K^{(0,r]} ⊗ 1` and
`A_K ⊗ A_K^{(0,r]} = A_K`. -/
theorem isOverconvergent_trivial {B : Type*} [CommRing B] [DistribMulAction Gal(Kbar/K) B]
    [SMulCommClass (IntermediateField.cyclotomicZpGal p K Kbar) B B] (ι : B →+* WittVector p F)
    {rK r : ℝ} (hr : 0 < r) (hrK : r ≤ rK)
    (hH : ∀ h ∈ IntermediateField.cyclotomicZpGal p K Kbar, ∀ b : B, h • b = b) :
    IsOverconvergent p K Kbar v (R := B) ι (Representation.trivial ℤ Gal(Kbar/K) ℤ) rK := by
  refine ⟨r, hr, hrK, ?_⟩
  intro S N
  have hD : ∀ x : B ⊗[ℤ] ℤ,
      x ∈ cyclotomicPhiModule p K Kbar (R := B) B (Representation.trivial ℤ Gal(Kbar/K) ℤ) := by
    intro x
    simp only [cyclotomicPhiModule, phiModule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    intro g
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b w =>
      simp only [tprod_apply, map_tmul, ofDistribMulAction_apply_apply, MonoidHom.coe_comp,
        Function.comp_apply, Subgroup.coe_subtype, trivial_apply,
        Subgroup.smul_def, hH _ g.2]
    | add x y hx hy => rw [map_add, hx, hy]
  have hS : ∀ b : B, ι b ∈ WittVector.overconvergent v r → b ∈ S := fun b hb =>
    Subring.subset_closure (show ι (algebraMap B B b) ∈ _ from hb)
  have h1 : (1 : B) ⊗ₜ[ℤ] (1 : ℤ) ∈ overconvergentPhiModule p K Kbar v (R := B) ι
      (Representation.trivial ℤ Gal(Kbar/K) ℤ) r :=
    ⟨Submodule.subset_span
      ⟨1, by rw [map_one]; exact WittVector.one_mem_overconvergent v r, 1, rfl⟩,
      hD _⟩
  let e : N := ⟨_, Submodule.subset_span h1⟩
  have hN : ∀ n : N, ∃ s : S, n = s • e := by
    rintro ⟨n, hn⟩
    have hle : N ≤ Submodule.span S {(e : B ⊗[ℤ] ℤ)} := by
      refine Submodule.span_le.2 fun x hx => ?_
      have hx1 := (Submodule.mem_inf.1 hx).1
      clear hx
      induction hx1 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b, hb, w, rfl⟩ := hx
        refine Submodule.mem_span_singleton.2 ⟨⟨algebraMap ℤ B w * b, S.mul_mem
          (by rw [eq_intCast]; exact intCast_mem S w) (hS b hb)⟩, ?_⟩
        change (algebraMap ℤ B w * b) • ((1 : B) ⊗ₜ[ℤ] (1 : ℤ)) = b ⊗ₜ[ℤ] w
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← Algebra.smul_def,
          TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul c x _ hx => exact Submodule.smul_of_tower_mem _ c hx
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hle hn)
    exact ⟨s, Subtype.ext hs.symm⟩
  have key : ∀ t : B ⊗[S] N, ∃ c : B, t = c ⊗ₜ e := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
    | tmul c n =>
      obtain ⟨s, rfl⟩ := hN n
      exact ⟨s • c, (TensorProduct.smul_tmul s c e).symm⟩
    | add x y hx hy =>
      obtain ⟨⟨c, rfl⟩, ⟨c', rfl⟩⟩ := And.intro hx hy
      exact ⟨c + c', (TensorProduct.add_tmul _ _ _).symm⟩
  have hg : ∀ c : B, N.subtype.liftBaseChange B (c ⊗ₜ e) = c ⊗ₜ[ℤ] (1 : ℤ) := by
    intro c
    rw [LinearMap.liftBaseChange_tmul]
    change c • ((1 : B) ⊗ₜ[ℤ] (1 : ℤ)) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨c, rfl⟩ := key t
    rw [hg] at ht
    have hc : c = 0 := by simpa using congrArg (_root_.TensorProduct.rid ℤ B) ht
    rw [hc, TensorProduct.zero_tmul]
  · refine (LinearMap.range_eq_top.2 fun m => ⟨_root_.TensorProduct.rid ℤ B m ⊗ₜ e, ?_⟩).trans
      (eq_top_iff.2 fun x _ => hD x).symm
    rw [hg, ← _root_.TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]

end Representation

