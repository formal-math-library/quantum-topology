import Canon.Lemmas.SatakeTheory.Tori.Modification.LineUnique

/-!
# The order of a modification of line bundles at a rational point

Two line bundles on a curve with one restriction off a point have generators near the point that
differ by a power of a local equation, and the exponent is the difference of the degrees.

## Main results

* `SatakeTheory.Tori.exists_eq_mul_pow`: divisors of powers of a local equation.
* `SatakeTheory.Tori.exists_pow_smul_eq_pow_smul`: the generators and the exponents.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Autoduality
open LanglandsTheory

namespace SatakeTheory.Tori

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A divisor of a power of the equation of a point is, near the point, a power of it times a
unit. -/
theorem exists_eq_mul_pow {Z Y : Scheme.{u}} {i : Z ⟶ Y} [IsReduced Z] [Subsingleton Z] {z : Z}
    {V : Y.Opens} (hV : IsAffineOpen V) {q : Γ(idealModule i, V)}
    (hq : IsGenerator (idealModule i) q) (hz : i z ∈ V) {n : ℕ} {a b : Γ(Y, V)}
    (h : a * b = idealFun i q ^ n) :
    ∃ (W : Y.Opens) (hW : W ≤ V) (c : ℕ) (u : Γ(Y, W)), IsAffineOpen W ∧ i z ∈ W ∧ IsUnit u ∧
      Y.presheaf.map (homOfLE hW).op a =
        u * idealFun i ((idealModule i).res hW q) ^ c := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero] at h
    exact ⟨V, le_rfl, 0, _, hV, hz, (IsUnit.of_mul_eq_one b h).map (Y.presheaf.map (𝟙 _)).hom, by
      rw [pow_zero, mul_one]; rfl⟩
  | succ n ih =>
    by_cases hz' : i z ∈ Y.basicOpen a
    · exact ⟨Y.basicOpen a, Y.basicOpen_le a, 0, _, hV.basicOpen a, hz',
        Y.toRingedSpace.isUnit_res_basicOpen a, by rw [pow_zero, mul_one]; rfl⟩
    · have hzero : i.app V a = 0 := by
        refine (basicOpen_eq_bot_iff (i.app V a)).1 (eq_bot_iff.2 fun t ht => (hz' ?_).elim)
        rw [← Scheme.preimage_basicOpen, Subsingleton.elim t z] at ht
        exact ht
      obtain ⟨s, hs⟩ := (mem_range_idealModuleι_app i a).2 hzero
      obtain ⟨c, hc⟩ := (hq V le_rfl).2 s
      have hca : c * idealFun i q = a := by
        refine Eq.trans ?_ ((congrArg (idealFun i) hc).trans hs)
        exact (((idealModuleι i).app_smul c _).trans
          (congrArg (fun x => c * idealFun i x) (res_self q))).symm
      have hcb : c * b = idealFun i q ^ n := by
        have key : ∀ r : Γ(Y, V), Y.presheaf.map (homOfLE le_rfl).op r = r := fun r =>
          ConcreteCategory.congr_hom (Y.presheaf.map_id _) r
        refine hq.eq_of_mul_idealFun_eq le_rfl ?_
        rw [key, ← pow_succ, ← h, ← hca]
        ring
      obtain ⟨W, hW, e, u, hWa, hzW, hu, he⟩ := ih hcb
      refine ⟨W, hW, e + 1, u, hWa, hzW, hu, ?_⟩
      rw [← hca, map_mul, he, idealFun_res]
      ring

variable {k : Type u} [Field k] [IsAlgClosed k] {X S : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (z : S ⟶ X) {U : Scheme.{u}} {j : U ⟶ (X ⊗ S).left}
  [IsOpenImmersion j] (hj : Set.range j.base = (Set.range (lift z (𝟙 S)).left.base)ᶜ)
  {L M : (X ⊗ S).left.Modules} (hL : L.IsInvertible) (hM : M.IsInvertible) {N : U.Modules}
  {φ : L ⟶ (Scheme.Modules.pushforward j).obj N} {ψ : M ⟶ (Scheme.Modules.pushforward j).obj N}
  (hφ : ∀ {W : (X ⊗ S).left.Opens} {l : Γ(L, W)}, IsGenerator L l →
    IsGenerator N (pushApp j φ W l))
  (hψ : ∀ {W : (X ⊗ S).left.Opens} {m : Γ(M, W)}, IsGenerator M m →
    IsGenerator N (pushApp j ψ W m))

include hj hL hM hφ hψ

/-- The difference of the exponents of a local equation is that of the degrees. -/
theorem add_eq_add_of_pow_smul_eq {d d' : ℤ} (dL : HasFibreDegree L d) (dM : HasFibreDegree M d')
    {V : (X ⊗ S).left.Opens} {l : Γ(L, V)} {m : Γ(M, V)}
    {q : Γ(idealModule (lift z (𝟙 S)).left, V)} (hl : IsGenerator L l) (hm : IsGenerator M m)
    (hq : IsGenerator (idealModule (lift z (𝟙 S)).left) q) {n c : ℕ}
    (h : pushApp j φ V (idealFun (lift z (𝟙 S)).left q ^ n • l) =
      pushApp j ψ V (idealFun (lift z (𝟙 S)).left q ^ c • m)) {t : S.left}
    (ht : (lift z (𝟙 S)).left t ∈ V) : d + c = d' + n := by
  induction n generalizing c with
  | zero =>
    rw [pow_zero, one_smul] at h
    simpa using (degree_eq_add_of_pow_smul_eq z hj hM hL hψ hφ dM dL hm hl hq h.symm ht).symm
  | succ n ih =>
    cases c with
    | zero =>
      rw [pow_zero, one_smul] at h
      simpa using degree_eq_add_of_pow_smul_eq z hj hL hM hφ hψ dL dM hl hm hq h ht
    | succ c =>
      rw [pow_succ _ c] at h
      have := ih (pow_smul_eq_smul_of_succ hj hq h)
      push_cast
      omega

/-- **Near a rational point generators of the two bundles differ by a power of a local equation**,
and the exponent is the difference of the degrees. -/
theorem exists_pow_smul_eq_pow_smul [IsReduced S.left] [Subsingleton S.left] (t : S.left)
    {d d' : ℤ} (dL : HasFibreDegree L d) (dM : HasFibreDegree M d') :
    ∃ (V : (X ⊗ S).left.affineOpens) (l : Γ(L, V.1)) (m : Γ(M, V.1))
      (q : Γ(idealModule (lift z (𝟙 S)).left, V.1)) (n c : ℕ), (lift z (𝟙 S)).left t ∈ V.1 ∧
        IsGenerator L l ∧ IsGenerator M m ∧ IsGenerator (idealModule (lift z (𝟙 S)).left) q ∧
        pushApp j φ V.1 (idealFun (lift z (𝟙 S)).left q ^ n • l) =
          pushApp j ψ V.1 (idealFun (lift z (𝟙 S)).left q ^ c • m) ∧ d + c = d' + n := by
  let i := (lift z (𝟙 S)).left
  have hI : (idealModule i).IsInvertible :=
    DetCohomology.isInvertible_idealModule_section (lift_left_snd z)
  obtain ⟨V₁, h₁, l, hl⟩ := hL.exists_isGenerator (i t)
  obtain ⟨V₂, h₂, m, hm⟩ := hM.exists_isGenerator (i t)
  obtain ⟨V₃, h₃, q, hq⟩ := hI.exists_isGenerator (i t)
  obtain ⟨V, hV, hy, hle⟩ := Opens.isBasis_iff_nbhd.1 (X ⊗ S).left.isBasis_affineOpens
    (show i t ∈ V₁ ⊓ V₂ ⊓ V₃ from ⟨⟨h₁, h₂⟩, h₃⟩)
  replace hl := hl.res (hle.trans (inf_le_left.trans inf_le_left))
  replace hm := hm.res (hle.trans (inf_le_left.trans inf_le_right))
  replace hq := hq.res (hle.trans inf_le_right)
  set l := L.res (hle.trans (inf_le_left.trans inf_le_left)) l
  set m := M.res (hle.trans (inf_le_left.trans inf_le_right)) m
  set q := (idealModule i).res (hle.trans inf_le_right) q
  obtain ⟨n, a, ha⟩ := exists_pow_smul_eq_smul (φ := φ) (ψ := ψ) hj hq hV l (hψ hm)
  obtain ⟨n', a', ha'⟩ := exists_pow_smul_eq_smul (φ := ψ) (ψ := φ) hj hq hV m (hφ hl)
  have hmul : a * a' = idealFun i q ^ (n + n') := by
    refine injective_app_of_range_eq_compl hI hj V ((hψ hm _ le_rfl).1 ?_)
    dsimp only
    rw [res_self, ← app_smul_pushforward, ← app_smul_pushforward, pow_add, mul_smul, mul_smul,
      app_smul_pushforward (r := idealFun i q ^ n), ha', ← app_smul_pushforward, smul_smul,
      mul_comm, ← smul_smul, app_smul_pushforward, smul_comm, ← ha, ← app_smul_pushforward,
      smul_comm]
  obtain ⟨W, hW, c, u, hWa, hiW, hu, he⟩ := exists_eq_mul_pow hV hq hy hmul
  have key : pushApp j φ W (idealFun i ((idealModule i).res hW q) ^ n • L.res hW l) =
      pushApp j ψ W (idealFun i ((idealModule i).res hW q) ^ c • u • M.res hW m) := by
    rw [idealFun_res, ← map_pow, ← res_smul, ← res_app_pushforward j φ, ha,
      res_app_pushforward j ψ hW, res_smul, he, idealFun_res, smul_smul, mul_comm]
  exact ⟨⟨W, hWa⟩, _, _, _, n, c, hiW, hl.res hW, (hm.res hW).smul hu, hq.res hW, key,
    add_eq_add_of_pow_smul_eq z hj hL hM hφ hψ dL dM (hl.res hW) ((hm.res hW).smul hu)
      (hq.res hW) key hiW⟩

end SatakeTheory.Tori

end
