import Canon.Lemmas.Supergeometry.TensorSheaf.Glue
import Canon.Lemmas.Supergeometry.TensorSheaf.Sections

/-!
# Sections of tensor products extend by zero

## Main results

* `Supermanifold.ModuleSheaf.TensorSections.extendable`: a multiple of each section of a tensor
  product extends by zero near every point, and smallness of sections is a condition on finitely
  many members of each cover; so the completed projective tensor products of the sections form a
  sheaf.
-/

open TopologicalSpace
open scoped Topology

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S : Supermanifold.{u}} {A V V' : ModuleSheaf S}

section SmulRight

variable {U : Opens S.space} {a : S.functions U} (ha : (S.functions U).parity a = a)
include ha

theorem smulRight_even_mul (b : S.functions U) (x : V.sections U) :
    V.smulRight (a * b) x = a • V.smulRight b x := by
  rw [smulRight, smulRight, evenPart, oddComponent, evenPart, oddComponent, map_mul, ha, ← mul_add,
    ← mul_sub, ← mul_smul_comm, ← mul_smul_comm, mul_smul, mul_smul, ← smul_add]

theorem smulRight_even (x : V.sections U) : V.smulRight a x = a • x := by
  rw [← mul_one a, smulRight_even_mul ha]
  simp [smulRight, evenPart, oddComponent, ← two_smul ℝ]

end SmulRight

/-- For even `a` the multiplication by functions from the right is compatible with the extensions
up to a factor `a`. -/
theorem smulRight_extend {W O : Opens S.space} (hO : W ⊔ O = ⊤) {a : S.functions ⊤}
    (ha : S.restrict (le_top : O ≤ ⊤) a = 0) (ha' : (S.functions ⊤).parity a = a)
    {U : Opens S.space} (b : S.functions (W ⊓ U)) (x : V.sections (W ⊓ U)) :
    V.smulRight (show S.functions U from (functionsSheaf S).extend hO ha U b)
        (V.extend hO ha U x) =
      S.restrict (le_top : U ≤ ⊤) a • V.extend hO ha U (V.smulRight b x) := by
  refine V.ext_sup hO U ?_ ?_
  · rw [V.restrict_smulRight, V.restrict_extend, V.restrict_smul, V.restrict_extend,
      show S.restrict (inf_le_right : W ⊓ U ≤ U) ((functionsSheaf S).extend hO ha U b) =
        S.restrict (le_top : W ⊓ U ≤ ⊤) a * b from (functionsSheaf S).restrict_extend hO ha U b,
      S.restrict_restrict, smulRight_even_mul (by rw [← (S.restrict _).map_parity, ha']),
      smulRight_smul]
  · rw [V.restrict_smulRight, V.restrict_extend_eq_zero, V.restrict_smul,
      V.restrict_extend_eq_zero, smulRight, map_zero, smul_zero, smul_zero, smul_zero, add_zero]

namespace TensorSections

variable (r : Bilinear V A V) (l : Bilinear A V' V')

section Extend

variable {r l} {W O : Opens S.space} (hO : W ⊔ O = ⊤) {a : S.functions ⊤}
  (ha : S.restrict (le_top : O ≤ ⊤) a = 0) (ha' : (S.functions ⊤).parity a = a) (U : Opens S.space)

include ha'

theorem tmul_extend_smul (b : S.functions (W ⊓ U)) (x : V.sections (W ⊓ U))
    (y : V'.sections (W ⊓ U)) : (tmul (S.restrict (le_top : U ≤ ⊤) a • V.extend hO ha U x)
      (V'.extend hO ha U (b • y)) : TensorSections r l U) =
        tmul (S.restrict (le_top : U ≤ ⊤) a • V.extend hO ha U (V.smulRight b x))
          (V'.extend hO ha U y) := by
  rw [← smulRight_even (by rw [← (S.restrict _).map_parity, ha']), ← tmul_smul,
    V'.smul_extend_smul hO ha ha', tmul_smul, V.smulRight_extend hO ha ha']

theorem tmul_extend_app (b : A.sections (W ⊓ U)) (x : V.sections (W ⊓ U))
    (y : V'.sections (W ⊓ U)) : (tmul (S.restrict (le_top : U ≤ ⊤) a • V.extend hO ha U
      (r.app _ x b)) (V'.extend hO ha U y) : TensorSections r l U) =
        tmul (S.restrict (le_top : U ≤ ⊤) a • V.extend hO ha U x)
          (V'.extend hO ha U (l.app _ b y)) := by
  rw [← r.app_extend hO ha ha', tmul_app, l.app_extend hO ha ha', tmul_smul,
    smulRight_even (by rw [← (S.restrict _).map_parity, ha'])]

/-- The extension of sections of the tensor product by zero, after multiplication by `a ^ 3`. -/
def extend : TensorSections r l (W ⊓ U) →L[ℝ] TensorSections r l U :=
  map ((Algebra.lsmul ℝ ℝ (V.sections U) (S.restrict (le_top : U ≤ ⊤) a)).comp
      (V.extend hO ha U).toLinearMap) (V'.extend hO ha U).toLinearMap
    ((V.continuous_const_smul U _).comp (V.extend hO ha U).continuous)
    (V'.extend hO ha U).continuous (tmul_extend_smul hO ha ha' U) (tmul_extend_app hO ha ha' U)

theorem extend_tmul (x : V.sections (W ⊓ U)) (y : V'.sections (W ⊓ U)) :
    extend hO ha ha' U (tmul x y : TensorSections r l (W ⊓ U)) =
      tmul (S.restrict (le_top : U ≤ ⊤) a • V.extend hO ha U x) (V'.extend hO ha U y) :=
  map_tmul _ _ _ _ _ _ x y

end Extend

theorem extendable :
    Extendable (T := TensorSections r l) fun h => (restrict h).toLinearMap where
  restrict_restrict h h' t := DFunLike.congr_fun (hom_ext (L := (restrict h).comp (restrict h'))
    (L' := restrict (h.trans h')) fun x y => by
      rw [ContinuousLinearMap.comp_apply, restrict_tmul, restrict_tmul, restrict_tmul,
        V.restrict_restrict, V'.restrict_restrict]) t
  restrict_smul h a t := DFunLike.congr_fun (hom_ext (L := (restrict h).comp (act a))
    (L' := (act (S.restrict h a)).comp (restrict h)) fun x y => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, restrict_tmul, act_tmul,
        act_tmul, restrict_tmul, V.restrict_smul]) t
  continuous_restrict h := (restrict h).continuous
  continuous_smul U a := (act a).continuous
  exists_extension W x hx := by
    obtain ⟨a, N, O, ha', hx, hO, h₁, h₀⟩ := exists_even_bump hx
    refine ⟨a * (a * a), N, hx, ?_, extend hO h₀ ha', fun {U U'} h t => ?_, fun U t => ?_⟩
    · rw [map_mul (S.restrict _).toAlgHom, map_mul (S.restrict _).toAlgHom, h₁, one_mul, one_mul]
    · refine DFunLike.congr_fun (hom_ext (L := (restrict h).comp (extend hO h₀ ha' U))
        (L' := (extend hO h₀ ha' U').comp (restrict (inf_le_inf_left W h))) fun x y => ?_) t
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, extend_tmul,
        restrict_tmul, restrict_tmul, extend_tmul, V.restrict_smul, V.restrict_extend_of_le,
        V'.restrict_extend_of_le, S.restrict_restrict]
    · refine DFunLike.congr_fun (hom_ext (L := (extend hO h₀ ha' U).comp (restrict inf_le_right))
        (L' := act (S.restrict (le_top : U ≤ ⊤) (a * (a * a)))) fun x y => ?_) t
      have hU : (S.functions U).parity (S.restrict (le_top : U ≤ ⊤) a) = S.restrict le_top a := by
        rw [← (S.restrict _).map_parity, ha']
      rw [ContinuousLinearMap.comp_apply, restrict_tmul, extend_tmul, V.extend_restrict,
        V'.extend_restrict, tmul_smul, smulRight_even hU, act_tmul,
        map_mul (S.restrict _).toAlgHom, map_mul (S.restrict _).toAlgHom, mul_smul, mul_smul]
  exists_finset O U hU G hG := by
    obtain ⟨s, ε, hε, hs⟩ :=
      ((PolynormableSpace.withSeminorms ℝ (TensorSections r l U)).mem_nhds_iff 0 G).1 hG
    let p : Seminorm ℝ (TensorSections r l U) :=
      s.sup fun p : {p : Seminorm ℝ (TensorSections r l U) // Continuous p} => p.1
    have hp : Continuous p :=
      (PolynormableSpace.withSeminorms ℝ _).finset_sups.continuous_seminorm s
    obtain ⟨q, q', hq, -, h⟩ := ProjectiveTensorProduct.exists_seminorm_bound
      (tmul : V.sections U →ₗ[ℝ] V'.sections U →ₗ[ℝ] TensorSections r l U)
      (continuous_tmul continuous_fst continuous_snd).continuousAt hp
    obtain ⟨M, hM⟩ := V.exists_finset_seminorm_eq_zero hU hq
    refine ⟨M, fun g hg t => hs ?_⟩
    rw [Seminorm.mem_ball_zero]
    suffices p (g • t) = 0 from this.trans_lt hε
    refine induction_on (P := fun t => p (g • t) = 0) t
      (isClosed_eq (hp.comp (act g).continuous) continuous_const) (fun x y => ?_)
      fun t t' h h' => ?_
    · rw [smul_tmul]
      refine le_antisymm ((h _ _).trans ?_) (apply_nonneg _ _)
      rw [hM (g • x) fun i hi => by rw [V.restrict_smul, hg i hi, zero_smul], zero_mul]
    · rw [smul_add]
      exact le_antisymm ((map_add_le_add p _ _).trans_eq (by rw [h, h', add_zero]))
        (apply_nonneg _ _)

end TensorSections

end Supermanifold.ModuleSheaf

end
