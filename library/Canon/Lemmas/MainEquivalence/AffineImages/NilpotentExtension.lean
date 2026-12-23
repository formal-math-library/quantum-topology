import Canon.Lemmas.MainEquivalence.AffineImages.InversePolynomials
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Extension of maps that are locally nilpotent along an endomorphism

Let `D` be a left noetherian ring and `J` an injective module.  A map to `J` that kills the large
iterates of an endomorphism on each vector extends, with this property, to larger modules.

## Main results

* `Module.Baer.exists_nilpotent_extension`
-/

noncomputable section

open Polynomial

namespace Module

variable {D J V W : Type*} [Ring D] [AddCommGroup J] [Module D J] [AddCommGroup V] [Module D V]
  [AddCommGroup W] [Module D W]

/-- A module with an endomorphism as a module over the polynomials in a central variable. -/
abbrev polynomialAction (σ : Module.End D V) : Module D[X] V :=
  Module.compHom V (eval₂RingHom' (Module.toAddMonoidEnd D V) (σ.toAddMonoidHom : AddMonoid.End V)
    fun d => AddMonoidHom.ext fun v => (σ.map_smul d v).symm)

theorem polynomialAction_monomial (σ : Module.End D V) (n : ℕ) (d : D) (v : V) :
    letI := polynomialAction σ
    (monomial n d : D[X]) • v = d • (σ ^ n) v := by
  let s : AddMonoid.End V := σ.toAddMonoidHom
  have h (n : ℕ) : (s ^ n) v = (σ ^ n) v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      exact congrArg σ ih
  exact (DFunLike.congr_fun (eval₂_monomial (Module.toAddMonoidEnd D V) s) v).trans
    (congrArg (d • ·) (h n))

/-- Maps that commute with the endomorphisms are linear over the polynomials. -/
def polynomialMap (σ : Module.End D V) (τ : Module.End D W) (g : V →ₗ[D] W)
    (hg : ∀ v, g (σ v) = τ (g v)) :
    letI := polynomialAction σ
    letI := polynomialAction τ
    V →ₗ[D[X]] W :=
  letI := polynomialAction σ
  letI := polynomialAction τ
  { toFun := g
    map_add' := map_add g
    map_smul' p v := by
      have h (n : ℕ) : g ((σ ^ n) v) = (τ ^ n) (g v) := (LinearMap.congr_fun
        (Module.End.commute_pow_left_of_commute (LinearMap.ext fun v => (hg v).symm) n) v).symm
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [add_smul, map_add, hp, hq]
        exact (add_smul p q (g v)).symm
      | monomial n d =>
        exact (congrArg g (polynomialAction_monomial σ n d v)).trans ((map_smul g _ _).trans
          ((congrArg (d • ·) (h n)).trans (polynomialAction_monomial τ n d (g v)).symm)) }

/-- **Extension of locally nilpotent maps** to an injective module over a noetherian ring. -/
theorem Baer.exists_nilpotent_extension [IsNoetherianRing D] (hJ : Module.Baer D J)
    (σ : Module.End D V) (τ : Module.End D W) (h : V →ₗ[D] W) (hh : ∀ v, h (σ v) = τ (h v))
    (l : V →ₗ[D] J) (hl : ∀ v, ∃ n, ∀ m, n ≤ m → l ((σ ^ m) v) = 0)
    (hker : ∀ v, h v = 0 → l v = 0) :
    ∃ L : W →ₗ[D] J, (∀ v, L (h v) = l v) ∧ ∀ w, ∃ n, ∀ m, n ≤ m → L ((τ ^ m) w) = 0 := by
  let ρ : Module.End D (ℕ →₀ J) := Finsupp.lcomapDomain (· + 1) (add_left_injective 1)
  have hρ (n m : ℕ) (x : ℕ →₀ J) : (ρ ^ n) x m = x (m + n) := by
    induction n generalizing m with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      exact (ih (m + 1)).trans (congrArg x (by omega))
  let φ : V →ₗ[D] ℕ →₀ J :=
    { toFun v := Finsupp.ofSupportFinite (fun m => l ((σ ^ m) v)) <| by
        obtain ⟨n, hn⟩ := hl v
        exact (Set.finite_lt_nat n).subset fun m hm => not_le.1 fun h => hm (hn m h)
      map_add' v w := Finsupp.ext fun m => by simp [Finsupp.ofSupportFinite_coe]
      map_smul' d v := Finsupp.ext fun m => by simp [Finsupp.ofSupportFinite_coe] }
  have hφ (v : V) : φ (σ v) = ρ (φ v) := Finsupp.ext fun m => by
    change l ((σ ^ m) (σ v)) = l ((σ ^ (m + 1)) v)
    rw [pow_succ, Module.End.mul_apply]
  let _ := polynomialAction σ
  let _ := polynomialAction τ
  let _ := polynomialAction ρ
  have hX (n m : ℕ) (x : ℕ →₀ J) : ((X ^ n : D[X]) • x) m = x (m + n) := by
    rw [X_pow_eq_monomial, polynomialAction_monomial, one_smul, hρ]
  have hx (x : ℕ →₀ J) (m : ℕ) (hm : x.support.sup id + 1 ≤ m) : x m = 0 :=
    Finsupp.notMem_support_iff.1 fun h => (Finset.le_sup (f := id) h).not_gt hm
  have hM : Module.Baer D[X] (ℕ →₀ J) := by
    refine hJ.of_inversePolynomials (Finsupp.applyAddHom 0) (fun d x => ?_) (fun x => ?_)
      (fun x hz => Finsupp.ext fun n => ?_) fun n j hj => ?_
    · exact congrArg (· 0) (polynomialAction_monomial ρ 0 d x)
    · exact ⟨_, Finsupp.ext fun m => (hX _ m x).trans (hx _ _ (Nat.le_add_left _ m))⟩
    · simpa using (hX n 0 x).symm.trans (hz n)
    · refine ⟨Finsupp.ofSupportFinite j ?_, fun m => (hX m 0 _).trans (by rw [zero_add]; rfl)⟩
      exact (Set.finite_lt_nat n).subset fun m hm => not_le.1 fun h => hm (hj m h)
  obtain ⟨ψ, hψ⟩ := hM.exists_comp_eq (polynomialMap σ τ h hh) (polynomialMap σ ρ φ hφ)
    fun v hv => Finsupp.ext fun m => hker _ <| (congrArg h (one_smul D ((σ ^ m) v)).symm).trans <|
      (congrArg h (polynomialAction_monomial σ m 1 v).symm).trans <|
      ((polynomialMap σ τ h hh).map_smul _ v).trans <| (congrArg _ hv).trans (smul_zero _)
  have hψ' (n : ℕ) (d : D) (w : W) : ψ (d • (τ ^ n) w) 0 = d • ψ w n := by
    rw [← polynomialAction_monomial, map_smul, polynomialAction_monomial, Finsupp.smul_apply, hρ,
      zero_add]
  exact ⟨⟨⟨fun w => ψ w 0, fun v w => by rw [map_add]; rfl⟩, hψ' 0⟩,
    fun v => congrArg (· 0) (LinearMap.congr_fun hψ v),
    fun w => ⟨(ψ w).support.sup id + 1, fun m hm => by
      have h := hψ' m 1 w
      rwa [one_smul, one_smul, hx _ m hm] at h⟩⟩

end Module
