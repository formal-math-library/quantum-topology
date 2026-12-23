import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClassPoint
import Canon.Lemmas.SatakeTheory.Tori.Modification.LinePair

/-!
# Modifications of line bundles at a moving point are determined by their degree

Let `X` be a smooth projective curve, `S` a reduced scheme and `z` an `S`-point of `X`. Two line
bundles on `X × S` of one degree on the fibres that have one restriction off the graph of `z` have
common generators there: a function comparing generators has no zero and no pole along the graph,
since at a field-valued point of `S` its order is the difference of the degrees.

## Main results

* `SatakeTheory.Tori.degree_eq_add_of_pow_smul_eq`: the order at a point of the graph.
* `SatakeTheory.Tori.exists_common_generator_of_degree`: common generators everywhere.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Autoduality
open LanglandsTheory

namespace SatakeTheory.Tori

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

/-- **The order at a point of the graph is the difference of the degrees.** -/
theorem degree_eq_add_of_pow_smul_eq {d d' : ℤ} (dL : HasFibreDegree L d)
    (dM : HasFibreDegree M d') {V : (X ⊗ S).left.Opens} {l : Γ(L, V)} {m : Γ(M, V)}
    {q : Γ(idealModule (lift z (𝟙 S)).left, V)} (hl : IsGenerator L l) (hm : IsGenerator M m)
    (hq : IsGenerator (idealModule (lift z (𝟙 S)).left) q) {n : ℕ}
    (h : pushApp j φ V (idealFun (lift z (𝟙 S)).left q ^ n • l) = pushApp j ψ V m) {t : S.left}
    (ht : (lift z (𝟙 S)).left t ∈ V) : d = d' + n := by
  have hI : (idealModule (lift z (𝟙 S)).left).IsInvertible :=
    DetCohomology.isInvertible_idealModule_section (lift_left_snd z)
  let s : Over.mk (S.left.fromSpecResidueField t ≫ S.hom) ⟶ S :=
    Over.homMk (S.left.fromSpecResidueField t) rfl
  have hw : ∀ y, ∃ (V : (X ⊗ S).left.Opens) (l : Γ(L, V)) (m : Γ(M, V))
      (q : Γ(idealModule (lift z (𝟙 S)).left, V)), (X ◁ s).left y ∈ V ∧ IsGenerator L l ∧
        IsGenerator M m ∧ IsGenerator (idealModule (lift z (𝟙 S)).left) q ∧
        pushApp j φ V (idealFun (lift z (𝟙 S)).left q ^ n • l) = pushApp j ψ V m := fun y => by
    by_cases hy : (X ◁ s).left y ∈ Set.range (lift z (𝟙 S)).left.base
    · obtain ⟨t', ht'⟩ := hy
      have h₁ : (snd X S).left ((lift z (𝟙 S)).left t') = t' := by
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
        rfl
      have h₂ : (snd X S).left ((X ◁ s).left y) = s.left ((snd X _).left y) := by
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerLeft_snd]
        rfl
      have : t' = t := h₁.symm.trans ((congrArg (snd X S).left ht').trans
        (h₂.trans (S.left.fromSpecResidueField_apply t _)))
      exact ⟨V, l, m, q, by rw [← ht', this]; exact ht, hl, hm, hq, h⟩
    · exact exists_common_generator hj hI hψ hL hM hφ n hy
  choose V' l' m' q' hy hl' hm' hq' h' using hw
  obtain ⟨hIn, e⟩ := exists_mk_tensorPower_eq_pow hI n
  obtain ⟨ε⟩ := nonempty_pullback_iso_of_relatedAlike (hL.tensorObj hIn).isQuasicoherent
    hM.isQuasicoherent (fun p => (hl' p).tmul ((hq' p).powSection n)) hm'
    (relatedAlike_tmul_powSection hj hI hψ n hl' hm' hq' h') (X ◁ s).left fun y => ⟨y, hy y⟩
  have hd : IsDegreeClass (Scheme.LineClass.mk L hL * graphIdealClass z ^ n) (d + n * -1) := by
    rw [← zpow_natCast]
    exact IsDegreeClass.mul ⟨L, hL, rfl, dL⟩ ((isDegreeClass_graphIdealClass z).zpow n)
  have key : HasFibreDegree ((Scheme.Modules.pullback (X ◁ s).left).obj M) (d + n * -1) := by
    refine (hd.along s).hasFibreDegree (hL := hM.pullback _) ?_
    refine (Scheme.LineClass.mk_eq_mk_iff (hM := (hL.tensorObj hIn).pullback _)
      |>.2 ⟨ε.symm⟩).trans ?_
    exact congrArg (Scheme.LineClass.along (X ◁ s))
      ((Scheme.LineClass.mk_mul_mk hL hIn).symm.trans (congrArg (_ * ·) e))
  have := HasFibreDegree.eq (hM.pullback _) (IsLocalRing.closedPoint (S.left.residueField t)) key
    (dM.pullback s)
  omega

variable {d : ℤ} (dL : HasFibreDegree L d) (dM : HasFibreDegree M d) [IsReduced S.left]

include dL dM

/-- Over a reduced base a generator of one bundle is a multiple of one of the other. -/
theorem exists_smul_eq_of_degree {V : (X ⊗ S).left.Opens} (hV : IsAffineOpen V) {l : Γ(L, V)}
    {m : Γ(M, V)} {q : Γ(idealModule (lift z (𝟙 S)).left, V)} (hl : IsGenerator L l)
    (hm : IsGenerator M m) (hq : IsGenerator (idealModule (lift z (𝟙 S)).left) q) :
    ∃ a : Γ((X ⊗ S).left, V), pushApp j φ V l = pushApp j ψ V (a • m) := by
  obtain ⟨n, a, h⟩ := exists_pow_smul_eq_smul (φ := φ) hj hq hV l (hψ hm)
  induction n generalizing a with
  | zero => exact ⟨a, by rwa [pow_zero, one_smul] at h⟩
  | succ n ih =>
    have hzero : (lift z (𝟙 S)).left.app V a = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2
        fun e => hne ((basicOpen_eq_bot_iff ((lift z (𝟙 S)).left.app V a)).1 e))
      rw [← Scheme.preimage_basicOpen] at ht
      have hle := (X ⊗ S).left.basicOpen_le a
      have := degree_eq_add_of_pow_smul_eq z hj hL hM hφ hψ dL dM (n := n + 1) (hl.res hle)
        ((hm.res hle).smul (RingedSpace.isUnit_res_basicOpen (X ⊗ S).left.toRingedSpace a))
        (hq.res hle) ?_ ht.1
      · omega
      rw [idealFun_res, ← map_pow, ← res_smul, ← res_app_pushforward j φ, h,
        res_app_pushforward j ψ hle, res_smul]
      rfl
    obtain ⟨b, hb⟩ := (mem_range_idealModuleι_app (lift z (𝟙 S)).left a).2 hzero
    obtain ⟨c, hc⟩ := (hq V le_rfl).2 b
    have hca : c * idealFun (lift z (𝟙 S)).left q = a := by
      refine Eq.trans ?_ ((congrArg (idealFun (lift z (𝟙 S)).left) hc).trans hb)
      exact (((idealModuleι (lift z (𝟙 S)).left).app_smul c _).trans
        (congrArg (fun x => c * idealFun (lift z (𝟙 S)).left x) (res_self q))).symm
    exact ih c (pow_smul_eq_smul_of_succ hj hq (hca.symm ▸ h))

/-- **Line bundles of one degree with one restriction off the graph have common generators.** -/
theorem exists_common_generator_of_degree (y : (X ⊗ S).left) :
    ∃ (V : (X ⊗ S).left.Opens) (l : Γ(L, V)) (m : Γ(M, V)), y ∈ V ∧ IsGenerator L l ∧
      IsGenerator M m ∧ pushApp j φ V l = pushApp j ψ V m := by
  have hI : (idealModule (lift z (𝟙 S)).left).IsInvertible :=
    DetCohomology.isInvertible_idealModule_section (lift_left_snd z)
  obtain ⟨V₁, h₁, l, hl⟩ := hL.exists_isGenerator y
  obtain ⟨V₂, h₂, m, hm⟩ := hM.exists_isGenerator y
  obtain ⟨V₃, h₃, q, hq⟩ := hI.exists_isGenerator y
  obtain ⟨V, hV, hy, hle⟩ := Opens.isBasis_iff_nbhd.1 (X ⊗ S).left.isBasis_affineOpens
    (show y ∈ V₁ ⊓ V₂ ⊓ V₃ from ⟨⟨h₁, h₂⟩, h₃⟩)
  have l₁ : V ≤ V₁ := hle.trans (inf_le_left.trans inf_le_left)
  have l₂ : V ≤ V₂ := hle.trans (inf_le_left.trans inf_le_right)
  have l₃ : V ≤ V₃ := hle.trans inf_le_right
  obtain ⟨a, ha⟩ := exists_smul_eq_of_degree z hj hL hM hφ hψ dL dM hV (hl.res l₁) (hm.res l₂)
    (hq.res l₃)
  obtain ⟨a', ha'⟩ := exists_smul_eq_of_degree z hj hM hL hψ hφ dM dL hV (hm.res l₂) (hl.res l₁)
    (hq.res l₃)
  exact ⟨V, _, _, hy, hl.res l₁, isGenerator_smul_of_smul_eq hj hI hψ (hm.res l₂) ha ha', ha⟩

end SatakeTheory.Tori

end
