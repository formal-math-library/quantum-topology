/-
Straightening of bounded cocycles of degree three.
-/
import Canon.Lemmas.SingularHomology.Bounded.Fillings
import Canon.Lemmas.SingularHomology.Bounded.TupleMean
import Canon.Lemmas.SingularHomology.Bounded.TupleVanishing
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Straightening of bounded cocycles

Let a group act freely on a space `E` with fillings and invisible three-cycles, and let the
simplices of `X` lift to `E` uniquely up to the group. Cones give straight simplices of dimension up
to three, equivariantly, and a homotopy of straightening to the identity in dimension up to two.
So a bounded cocycle of degree three on `X` is, up to the coboundary of a bounded cochain, an
invariant cocycle at the vertices of a lift, of no larger bound. With means of the stabilisers of
labels it becomes an alternating cocycle at the labels of the vertices.

## Main results

* `SingularSubdivision.exists_vertex_cochain`: straightening.
* `SingularSubdivision.exists_label_cocycle`: straightening followed by averaging.
-/

noncomputable section

open Finsupp Set TupleCochain

namespace SingularSubdivision

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- The coboundary of cochains as a linear map. -/
def cobdryLinear (E : Type*) [TopologicalSpace E] (k : ℕ) :
    (C(Splx k, E) → ℝ) →ₗ[ℝ] (C(Splx (k + 1), E) → ℝ) where
  toFun := cobdry E k
  map_add' f g := funext fun σ => cobdry_add f g σ
  map_smul' r f := funext fun σ => by simp [cobdry, Finset.mul_sum, mul_left_comm]

/-- A bound on a cochain bounds its coboundary. -/
theorem abs_cobdry_le {k : ℕ} {f : C(Splx k, E) → ℝ} {C : ℝ} (hC : ∀ σ, |f σ| ≤ C)
    (σ : C(Splx (k + 1), E)) : |cobdry E k f σ| ≤ (k + 2 : ℝ) * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
    (show ∑ _i : Fin (k + 2), C = (k + 2 : ℝ) * C by simp))
  rw [abs_mul, abs_neg_one_pow, one_mul]
  exact hC _

/-- The straight simplex on a tuple, built by cones from the first point. -/
def straight (cone : ∀ k, E → C(Splx k, E) → C(Splx (k + 1), E)) :
    ∀ k, (Fin (k + 1) → E) → C(Splx k, E)
  | 0, v => ContinuousMap.const _ (v 0)
  | k + 1, v => cone k (v 0) (straight cone k (Fin.tail v))

/-- The faces of straight simplices are straight, as far as the cones have their faces. -/
theorem straight_comp_face {cone : ∀ k, E → C(Splx k, E) → C(Splx (k + 1), E)}
    (h₀ : ∀ u σ, (cone 0 u σ).comp (face 0 0) = σ ∧
      (cone 0 u σ).comp (face 0 1) = ContinuousMap.const _ u)
    (hs : ∀ k < 2, ∀ u σ, (cone (k + 1) u σ).comp (face (k + 1) 0) = σ ∧
      ∀ i : Fin (k + 2), (cone (k + 1) u σ).comp (face (k + 1) i.succ) =
        cone k u (σ.comp (face k i))) :
    ∀ k < 3, ∀ (v : Fin (k + 2) → E) (i : Fin (k + 2)),
      (straight cone (k + 1) v).comp (face k i) = straight cone k (v ∘ i.succAbove) := by
  intro k
  induction k with
  | zero =>
    intro _ v i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ((h₀ _ _).1).trans (congrArg (straight cone 0) (funext fun l => by simp [Fin.tail]))
    · rw [Fin.fin_one_eq_zero j]
      exact ((h₀ _ _).2).trans (by simp [straight])
  | succ k ih =>
    intro hk v i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ((hs k (by omega) _ _).1).trans
        (congrArg (straight cone (k + 1)) (funext fun l => by simp [Fin.tail]))
    · refine ((hs k (by omega) _ _).2 j).trans ?_
      rw [ih (by omega)]
      show cone k (v 0) _ = cone k ((v ∘ j.succ.succAbove) 0) _
      rw [show (v ∘ j.succ.succAbove) 0 = v 0 by simp]
      exact congrArg (fun w => cone k (v 0) (straight cone k w))
        (funext fun l => by simp [Fin.tail])

/-- A cocycle that vanishes on the cycles is a coboundary. -/
theorem exists_cobdry_eq (h3 : CocyclesVanish E) {f : C(Splx 3, E) → ℝ}
    (hf : ∀ σ, cobdry E 3 f σ = 0) : ∃ η : C(Splx 2, E) → ℝ, cobdry E 2 η = f := by
  let φ : SChain E 3 →ₗ[ℤ] ℝ := linearCombination ℤ f
  have hker : LinearMap.ker (sbdry E 2) ≤ LinearMap.ker φ := fun z hz => h3 f hf z hz
  let g : LinearMap.range (sbdry E 2) →ₗ[ℤ] ℝ :=
    (LinearMap.ker (sbdry E 2)).liftQ φ hker ∘ₗ (sbdry E 2).quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible ℝ).extension_property
    (LinearMap.range (sbdry E 2)).subtype Subtype.val_injective g
  refine ⟨fun τ => ψ (single τ 1), funext fun σ => ?_⟩
  have hlc : linearCombination ℤ (fun τ => ψ (single τ 1)) = ψ :=
    schain_hom_ext fun τ => by simp
  rw [cobdry_eq_linearCombination, hlc,
    show sbdry E 2 (single σ 1) =
      (LinearMap.range (sbdry E 2)).subtype ⟨_, LinearMap.mem_range_self _ (single σ 1)⟩ from rfl,
    show ψ ((LinearMap.range (sbdry E 2)).subtype ⟨_, LinearMap.mem_range_self _ (single σ 1)⟩) =
      g ⟨_, LinearMap.mem_range_self _ (single σ 1)⟩ from LinearMap.congr_fun hψ _]
  simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  simp [φ]

variable {G : Type*} [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- The action of a group element as a continuous map. -/
abbrev smulMap (g : G) : C(E, E) := ⟨(g • ·), continuous_const_smul g⟩

/-- **Equivariant cones** over the simplices of dimension up to two, for a free action. -/
theorem exists_equivariant_cones (hE : HasFillings E)
    (hfree : ∀ (g : G) (e : E), g • e = e → g = 1) :
    ∃ cone : ∀ k, E → C(Splx k, E) → C(Splx (k + 1), E),
      (∀ u σ, (cone 0 u σ).comp (face 0 0) = σ ∧
        (cone 0 u σ).comp (face 0 1) = ContinuousMap.const _ u) ∧
      (∀ k < 2, ∀ u σ, (cone (k + 1) u σ).comp (face (k + 1) 0) = σ ∧
        ∀ i : Fin (k + 2), (cone (k + 1) u σ).comp (face (k + 1) i.succ) =
          cone k u (σ.comp (face k i))) ∧
      ∀ k (g : G) u σ, cone k (g • u) ((smulMap g).comp σ) = (smulMap g).comp (cone k u σ) := by
  obtain ⟨c, h₀, hs⟩ := hE.exists_cones
  let r : E → E := fun u => (Quotient.mk (MulAction.orbitRel G E) u).out
  have hex : ∀ u : E, ∃ g : G, g • r u = u := fun u => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.mk_out (s := MulAction.orbitRel G E) u)
    exact ⟨g⁻¹, by rw [show r u = g • u from hg.symm, inv_smul_smul]⟩
  choose γ hγ using hex
  have hγmul : ∀ (g : G) u, γ (g • u) = g * γ u := fun g u => by
    have hr : r (g • u) = r u := congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
    have h1 : (g * γ u)⁻¹ * γ (g • u) = 1 := hfree _ (r u) (by
      rw [mul_smul, ← hr, hγ, hr, inv_smul_eq_iff, mul_smul, hγ])
    exact (inv_mul_eq_one.1 h1).symm
  have hsc : ∀ (a b : G) {n : ℕ} (σ : C(Splx n, E)),
      (smulMap a).comp ((smulMap b).comp σ) = (smulMap (a * b)).comp σ := fun a b n σ =>
    ContinuousMap.ext fun t => (mul_smul a b (σ t)).symm
  let cone : ∀ k, E → C(Splx k, E) → C(Splx (k + 1), E) := fun k u σ =>
    (smulMap (γ u)).comp (c k ((γ u)⁻¹ • u) ((smulMap (γ u)⁻¹).comp σ))
  refine ⟨cone, fun u σ => ⟨?_, ?_⟩, fun k hk u σ => ⟨?_, fun i => ?_⟩, fun k g u σ => ?_⟩
  · simp only [cone, ContinuousMap.comp_assoc, (h₀ _ _).1]
    exact ContinuousMap.ext fun t => smul_inv_smul (γ u) (σ t)
  · simp only [cone, ContinuousMap.comp_assoc, (h₀ _ _).2]
    exact ContinuousMap.ext fun t => smul_inv_smul (γ u) u
  · simp only [cone, ContinuousMap.comp_assoc, (hs k hk _ _).1]
    exact ContinuousMap.ext fun t => smul_inv_smul (γ u) (σ t)
  · simp only [cone, ContinuousMap.comp_assoc, (hs k hk _ _).2]
  · simp only [cone, hγmul, hsc, mul_inv_rev, mul_smul, inv_smul_smul, mul_assoc, inv_mul_cancel,
      mul_one]

variable (q : C(E, X))

/-- **Straightening.** A bounded cocycle of degree three on `X` is, up to the coboundary of a
bounded cochain, an invariant cocycle of no larger bound at the vertices of a lift. -/
theorem exists_vertex_cochain (hE : HasFillings E) (h3 : CocyclesVanish E)
    (hfree : ∀ (g : G) (e : E), g • e = e → g = 1) (hq : ∀ (g : G) e, q (g • e) = q e)
    (hlift : ∀ {n} (σ : C(Splx n, X)), ∃ τ : C(Splx n, E), q.comp τ = σ)
    (huniq : ∀ {n} (τ τ' : C(Splx n, E)), q.comp τ = q.comp τ' →
      ∃ g : G, τ' = (smulMap g).comp τ)
    {f : C(Splx 3, X) → ℝ} (hf : ∀ σ, cobdry X 3 f σ = 0) {C : ℝ} (hC : ∀ σ, |f σ| ≤ C) :
    ∃ φ : (Fin 4 → E) → ℝ, (∀ v, |φ v| ≤ C) ∧ coboundary E 3 φ = 0 ∧
      (∀ (g : G) v, φ (fun i => g • v i) = φ v) ∧
      ∃ b : C(Splx 2, X) → ℝ, (∃ B, ∀ σ, |b σ| ≤ B) ∧
        ∀ τ : C(Splx 3, E), f (q.comp τ) - φ (vertexTuple τ) = cobdry X 2 b (q.comp τ) := by
  obtain ⟨cone, h₀, hs, hnat⟩ := exists_equivariant_cones hE hfree
  let s := straight cone
  have hsface := straight_comp_face h₀ hs
  have hsnat : ∀ (g : G) k (v : Fin (k + 1) → E),
      s k (fun i => g • v i) = (smulMap g).comp (s k v) := by
    intro g k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      show cone k (g • v 0) (s k fun i => g • Fin.tail v i) = _
      rw [ih (Fin.tail v), hnat]
      rfl
  let F : C(Splx 3, E) → ℝ := fun τ => f (q.comp τ)
  have hFcyc : ∀ τ, cobdry E 3 F τ = 0 := fun τ => by
    refine Eq.trans ?_ (hf (q.comp τ))
    exact Finset.sum_congr rfl fun i _ => by rw [ContinuousMap.comp_assoc]
  obtain ⟨η, hη⟩ := exists_cobdry_eq h3 hFcyc
  let φ : (Fin 4 → E) → ℝ := fun v => F (s 3 v)
  have hφ : φ = coboundary E 2 fun v => η (s 2 v) := funext fun v => by
    rw [coboundary_apply, show φ v = F (s 3 v) from rfl, ← hη]
    exact Finset.sum_congr rfl fun i _ => by rw [hsface 2 (by norm_num)]
  -- straightening against the identity
  let R : ∀ k, (C(Splx k, E) → ℝ) →ₗ[ℝ] (C(Splx k, E) → ℝ) := fun k =>
    LinearMap.id - LinearMap.funLeft ℝ ℝ fun σ => s k (vertexTuple σ)
  have hR : ∀ k < 3, ∀ x : C(Splx k, E) → ℝ,
      R (k + 1) (cobdryLinear E k x) = cobdryLinear E k (R k x) := fun k hk x => funext fun σ => by
    show cobdry E k x σ - cobdry E k x (s (k + 1) (vertexTuple σ)) =
      cobdry E k (fun τ => x τ - x (s k (vertexTuple τ))) σ
    rw [cobdry_sub]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    simp only [vertexTuple_comp_face]
    rw [hsface k hk]
  let base : ∀ k, C(Splx k, E) → E := fun _ σ => σ (stdSimplex.vertex 0)
  let K := ConeHomotopy.homotopy (cobdryLinear E) cone base R
  have hKinv : ∀ (g : G) (σ : C(Splx 2, E)), K 2 F ((smulMap g).comp σ) = K 2 F σ := by
    intro g σ
    have h := ConeHomotopy.homotopy_comp (dT := cobdryLinear E) (cone := cone) (base := base)
      (R := R) (γS := fun k (τ : C(Splx k, E)) => (smulMap g).comp τ)
      (γT := fun k (τ : C(Splx k, E)) => (smulMap g).comp τ) (γU := (g • ·))
      (fun k u τ => (hnat k g u τ).symm) (fun k τ => rfl)
      (fun k x => funext fun τ => by
        show cobdry E k x ((smulMap g).comp τ) = cobdry E k (fun τ' => x ((smulMap g).comp τ')) τ
        exact Finset.sum_congr rfl fun i _ => by rw [ContinuousMap.comp_assoc])
      (fun k x => funext fun τ => congrArg (x ((smulMap g).comp τ) - ·)
        (congrArg x (hsnat g k (vertexTuple τ)))) 2 F
    rw [show F ∘ (fun τ : C(Splx 3, E) => (smulMap g).comp τ) = F from funext fun τ =>
      congrArg f (ContinuousMap.ext fun t => hq g (τ t))] at h
    exact congrFun h σ
  obtain ⟨B, hB⟩ := ConeHomotopy.homotopy_bound (dT := cobdryLinear E) (cone := cone)
    (base := base) (R := R) (fun k x C' h => abs_cobdry_le h) (D := 2)
    (fun k x C' h σ => by
      show |x σ - x (s k (vertexTuple σ))| ≤ 2 * C'
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (h _) (h _))) 2
  have hK : R 3 F = cobdryLinear E 2 (K 2 F) := by
    have key := fun η' => ConeHomotopy.map_coboundary_eq (dS := cobdryLinear E)
      (dT := cobdryLinear E) (cone := cone) (base := base) (R := R) (N := 1)
      (fun k x => funext fun σ => cobdry_cobdry x σ) (fun k hk x => hR k (by omega) x)
      (fun c => funext fun σ => by simp [R])
      (fun u x => ⟨x (ContinuousMap.const _ u), funext fun σ => by
        show cobdry E 0 x (cone 0 u σ) = x σ - x (ContinuousMap.const _ u)
        rw [cobdry, Fin.sum_univ_two, (h₀ u σ).1, (h₀ u σ).2]
        simp [sub_eq_add_neg]⟩)
      (fun k hk u x => funext fun σ => by
        show cobdry E (k + 1) x (cone (k + 1) u σ) =
          x σ - cobdry E k (fun τ => x (cone k u τ)) σ
        rw [cobdry, Fin.sum_univ_succ, (hs k (by omega) u σ).1, cobdry, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ => ?_)
        rw [(hs k (by omega) u σ).2, Fin.val_succ, pow_succ', neg_one_mul, neg_mul]) η'
    simp only [Nat.reduceAdd] at key
    calc R 3 F = R 3 (cobdryLinear E 2 η) := congrArg (R 3) hη.symm
      _ = cobdryLinear E 2 (K 2 (cobdryLinear E 2 η)) := key η
      _ = cobdryLinear E 2 (K 2 F) := congrArg (fun x => cobdryLinear E 2 (K 2 x)) hη
  choose lift hlift' using fun σ : C(Splx 2, X) => hlift σ
  refine ⟨φ, fun v => hC _, by rw [hφ, coboundary_coboundary], fun g v => ?_,
    fun σ => K 2 F (lift σ), ⟨B * C, fun σ => hB F C (fun τ => hC _) _⟩, fun τ => ?_⟩
  · show f (q.comp (s 3 fun i => g • v i)) = f (q.comp (s 3 v))
    rw [hsnat]
    exact congrArg f (ContinuousMap.ext fun t => hq g _)
  · refine (congrFun hK τ).trans ?_
    show cobdry E 2 (K 2 F) τ = cobdry X 2 (fun σ => K 2 F (lift σ)) (q.comp τ)
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    obtain ⟨g, hg⟩ := huniq (τ.comp (face 2 i)) (lift ((q.comp τ).comp (face 2 i)))
      (by rw [hlift', ContinuousMap.comp_assoc])
    show K 2 F (τ.comp (face 2 i)) = K 2 F (lift _)
    rw [hg, hKinv]

/-- **Straightening and averaging.** With invariant means of the stabilisers of the labels a
bounded cocycle of degree three on `X` is, up to the coboundary of a bounded cochain, an invariant
alternating cocycle of no larger bound at the labels of the vertices of a lift. -/
theorem exists_label_cocycle [Nonempty E] (hE : HasFillings E) (h3 : CocyclesVanish E)
    (hfree : ∀ (g : G) (e : E), g • e = e → g = 1) (hq : ∀ (g : G) e, q (g • e) = q e)
    (hlift : ∀ {n} (σ : C(Splx n, X)), ∃ τ : C(Splx n, E), q.comp τ = σ)
    (huniq : ∀ {n} (τ τ' : C(Splx n, E)), q.comp τ = q.comp τ' →
      ∃ g : G, τ' = (smulMap g).comp τ)
    {S : Type*} [MulAction G S] (lab : E → S) (hlab : ∀ (g : G) e, lab (g • e) = g • lab e)
    (hstab : ∀ s : S, HasInvariantMean ↥(MulAction.stabilizer G s))
    {f : C(Splx 3, X) → ℝ} (hf : ∀ σ, cobdry X 3 f σ = 0) {C : ℝ} (hC : ∀ σ, |f σ| ≤ C) :
    ∃ Φ : (Fin 4 → S) → ℝ, (∀ s, |Φ s| ≤ C) ∧ coboundary S 3 Φ = 0 ∧
      (∀ (g : G) s, Φ (fun i => g • s i) = Φ s) ∧
      (∀ s i j, i ≠ j → s i = s j → Φ s = 0) ∧
      ∃ b : C(Splx 2, X) → ℝ, (∃ B, ∀ σ, |b σ| ≤ B) ∧
        ∀ τ : C(Splx 3, E),
          f (q.comp τ) - Φ (lab ∘ vertexTuple τ) = cobdry X 2 b (q.comp τ) := by
  obtain ⟨φ, hφC, hφ, hφinv, b₁, ⟨B₁, hB₁⟩, hb₁⟩ :=
    exists_vertex_cochain q hE h3 hfree hq hlift huniq hf hC
  obtain ⟨m, hm⟩ := exists_isMeanFamily (G := G) (V := E) hstab
  obtain ⟨Φ, hΦC, hΦ, hΦinv, hΦalt, b₂, ⟨B₂, hB₂⟩, hb₂inv, hb₂⟩ :=
    exists_label_cochain hm lab hlab hφ hφC hφinv
  choose lift hlift' using fun σ : C(Splx 2, X) => hlift σ
  refine ⟨Φ, hΦC, hΦ, hΦinv, hΦalt, fun σ => b₁ σ + b₂ (vertexTuple (lift σ)),
    ⟨B₁ + B₂, fun σ => (abs_add_le _ _).trans (add_le_add (hB₁ σ) (hB₂ _))⟩, fun τ => ?_⟩
  rw [cobdry_add, ← hb₁]
  have h : cobdry X 2 (fun σ => b₂ (vertexTuple (lift σ))) (q.comp τ) =
      coboundary E 2 b₂ (vertexTuple τ) := by
    rw [coboundary_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    obtain ⟨g, hg⟩ := huniq (τ.comp (face 2 i)) (lift ((q.comp τ).comp (face 2 i)))
      (by rw [hlift', ContinuousMap.comp_assoc])
    show b₂ (vertexTuple (lift ((q.comp τ).comp (face 2 i)))) = _
    rw [hg, ← vertexTuple_comp_face]
    exact hb₂inv g (vertexTuple (τ.comp (face 2 i)))
  rw [h, ← hb₂]
  ring

end SingularSubdivision
