import Canon.Lemmas.StableMappingClass.RationalLoop.TensorRank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The rank of a power of a tensor product of endomorphisms

## Main results

* `StableMappingClass.RationalLoop.exists_rankLE_pow_tensor`: if `H_i(e)` has rank at most `a i`
  and `H_i(f)` has rank at most `b i`, then a power of `H_d(e ⊗ f)` has rank at most
  `∑ a i * b (d - i)`.
-/

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial MonoidalCategory TensorProduct

noncomputable section

namespace StableMappingClass.RationalLoop

variable {U V : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

/-- Powers of intertwined endomorphisms are intertwined. -/
theorem comp_pow_of_comm {i : U →ₗ[ℚ] V} {a : U →ₗ[ℚ] U} {b : V →ₗ[ℚ] V}
    (h : i ∘ₗ a = b ∘ₗ i) (N : ℕ) : i ∘ₗ (a ^ N) = (b ^ N) ∘ₗ i := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      ih, LinearMap.comp_assoc, h, LinearMap.comp_assoc]

/-- A bound for a power is a bound for every higher power. -/
theorem RankLE.pow_mono {f : V →ₗ[ℚ] V} {N N' r : ℕ} (h : RankLE (f ^ N) r) (hN : N ≤ N') :
    RankLE (f ^ N') r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [pow_add, Module.End.mul_eq_comp]
  exact h.comp_right _

/-- A map into the constant object tensored with `T`: tensoring with a fixed vector. -/
def constTensorLeft {W : ModuleCat.{0} ℚ} (v : W) (T : SMod) :
    T ⟶ (SimplicialObject.const _).obj W ⊗ T where
  app n := ModuleCat.ofHom (TensorProduct.mk ℚ W (T.obj n) v)
  naturality a b φ := by
    ext t
    rfl

/-- A map out of the constant object tensored with `T`: applying a functional. -/
def constTensorEval {W : ModuleCat.{0} ℚ} (l : W →ₗ[ℚ] ℚ) (T : SMod) :
    (SimplicialObject.const _).obj W ⊗ T ⟶ T where
  app n := ModuleCat.ofHom ((TensorProduct.lid ℚ (T.obj n)).toLinearMap ∘ₗ
    TensorProduct.map l LinearMap.id)
  naturality a b φ := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun w t => ?_)
    show l w • (T.map φ).hom t = (T.map φ).hom (l w • t)
    rw [map_smul]

/-- Evaluation of a sum of maps of vector spaces. -/
theorem hom_sum_apply {ι : Type} {X Y : ModuleCat.{0} ℚ} (s : Finset ι) (g : ι → (X ⟶ Y)) (x : X) :
    (∑ i ∈ s, g i).hom x = ∑ i ∈ s, (g i).hom x := by
  rw [ModuleCat.hom_sum]
  exact LinearMap.sum_apply _ _ _

/-- A bound on the rank, on a tensor product with a constant object. -/
theorem rankLE_const_tensor {W : ModuleCat.{0} ℚ} (e : W ⟶ W) {T : SMod} (f : T ⟶ T) {a b d : ℕ}
    (he : RankLE e.hom a) (hf : RankLE (homolMap f d) b) :
    RankLE (homolMap ((SimplicialObject.const _).map e ⊗ₘ f) d) (a * b) := by
  classical
  have : Module.Finite ℚ (LinearMap.range e.hom) :=
    Module.rank_lt_aleph0_iff.1 (he.trans_lt (Cardinal.natCast_lt_aleph0 (n := a)))
  have hr : Module.finrank ℚ (LinearMap.range e.hom) ≤ a := by
    have := he
    rw [RankLE, ← Module.finrank_eq_rank] at this
    exact_mod_cast this
  let β := Module.finBasis ℚ (LinearMap.range e.hom)
  let l : Fin (Module.finrank ℚ (LinearMap.range e.hom)) → (W →ₗ[ℚ] ℚ) := fun k =>
    (β.coord k) ∘ₗ e.hom.rangeRestrict
  have hsum : ((SimplicialObject.const _).map e ⊗ₘ f) =
      ∑ k, constTensorEval (l k) T ≫ f ≫ constTensorLeft ((β k : LinearMap.range e.hom) : W) T := by
    refine NatTrans.ext (funext fun n => ?_)
    rw [NatTrans.app_sum]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun w t => ?_)
    refine Eq.trans ?_ (hom_sum_apply _ _ _).symm
    show e.hom w ⊗ₜ[ℚ] (f.app n).hom t =
      ∑ k, ((β k : LinearMap.range e.hom) : W) ⊗ₜ[ℚ] (f.app n).hom (l k w • t)
    simp only [map_smul, TensorProduct.tmul_smul]
    simp only [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    congr 1
    have h := congrArg Subtype.val (β.sum_repr (e.hom.rangeRestrict w))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    simp only [l, LinearMap.comp_apply, Module.Basis.coord_apply]
    exact h.symm
  have hmap : ∀ (s : Finset (Fin (Module.finrank ℚ (LinearMap.range e.hom))))
      (g : Fin (Module.finrank ℚ (LinearMap.range e.hom)) →
        ((SimplicialObject.const _).obj W ⊗ T ⟶ (SimplicialObject.const _).obj W ⊗ T)),
      homolMap (∑ k ∈ s, g k) d = ∑ k ∈ s, homolMap (g k) d := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simpa using homolMap_zero d
    | @insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, homolMap_add, ih]
  rw [hsum, hmap]
  refine (rankLE_sum _ _ b fun k _ => ?_).mono ?_
  · rw [homolMap_comp, homolMap_comp]
    exact (hf.comp_left _).comp_right _
  · simpa using Nat.mul_le_mul_right b hr

/-- The endomorphism induced on the part of positive degree. -/
def posMap {M : SMod} (e : M ⟶ M) : kerObj (toZero M) ⟶ kerObj (toZero M) :=
  kerLift (toZero M) (kerIncl (toZero M) ≫ e) (by
    rw [Category.assoc, toZero_natural, ← Category.assoc, kerIncl_comp, Limits.zero_comp])

/-- The map of tensored sequences that split off the homology of degree zero. -/
def zeroSESHom {M T : SMod} (e : M ⟶ M) (f : T ⟶ T) :
    SES.Hom ((zeroSES M).tensor T) ((zeroSES M).tensor T) where
  sub := posMap e ⊗ₘ f
  mid := e ⊗ₘ f
  quo := (SimplicialObject.const _).map (ModuleCat.ofHom (homolMap e 0)) ⊗ₘ f
  comm_incl := by
    show (posMap e ⊗ₘ f) ≫ kerIncl (toZero M) ▷ T = kerIncl (toZero M) ▷ T ≫ (e ⊗ₘ f)
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, posMap, kerLift_incl,
      Category.comp_id, Category.id_comp]
  comm_proj := by
    show (e ⊗ₘ f) ≫ toZero M ▷ T = toZero M ▷ T ≫ (_ ⊗ₘ f)
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, toZero_natural,
      Category.comp_id, Category.id_comp]
    rfl

/-- A map of sequences commutes with the connecting map, as linear maps. -/
theorem SES.δ_comm {S : SES} (φ : SES.Hom S S) (n : ℕ) :
    S.δ n ∘ₗ homolMap φ.quo (n + 1) = homolMap φ.sub n ∘ₗ S.δ n :=
  LinearMap.ext fun x => SES.δ_natural φ n x

/-- A map of sequences commutes with the inclusion, on homology. -/
theorem SES.incl_comm {S : SES} (φ : SES.Hom S S) (n : ℕ) :
    homolMap φ.mid n ∘ₗ homolMap S.incl n = homolMap S.incl n ∘ₗ homolMap φ.sub n := by
  rw [← homolMap_comp, ← homolMap_comp, φ.comm_incl]

/-- A map of sequences commutes with the projection, on homology. -/
theorem SES.proj_comm {S : SES} (φ : SES.Hom S S) (n : ℕ) :
    homolMap φ.quo n ∘ₗ homolMap S.proj n = homolMap S.proj n ∘ₗ homolMap φ.mid n := by
  rw [← homolMap_comp, ← homolMap_comp, φ.comm_proj]

/-- The rank of the endomorphism of the loop object is that of the map one degree up. -/
theorem rankLE_loopMap {M : SMod} (h : ∀ c : homol M 0, c = 0) (e : M ⟶ M) {n r : ℕ}
    (he : RankLE (homolMap e (n + 1)) r) : RankLE (homolMap (loopMap e) n) r := by
  let E : homol M (n + 1) ≃ₗ[ℚ] homol (loopObj M) n :=
    LinearEquiv.ofBijective ((loopSES M h).δ n) (loopSES_δ_bijective h n)
  let φ : SES.Hom (loopSES M h) (loopSES M h) :=
    { sub := loopMap e, mid := redPathMap e, quo := e
      comm_incl := kerLift_incl _ _ _
      comm_proj := redPathMap_end e }
  refine he.of_injective E.symm.toLinearMap E.symm.toLinearMap E.symm.injective ?_
  ext x
  obtain ⟨y, rfl⟩ := E.surjective x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [LinearEquiv.symm_apply_eq]
  exact (SES.δ_natural φ n y).symm

/-- On the part of positive degree the rank in each positive degree is at most the rank of the
whole. -/
theorem rankLE_posMap {M : SMod} (e : M ⟶ M) {n r : ℕ} (he : RankLE (homolMap e (n + 1)) r) :
    RankLE (homolMap (posMap e) (n + 1)) r := by
  refine he.of_injective (homolMap (kerIncl (toZero M)) (n + 1))
    (homolMap (kerIncl (toZero M)) (n + 1)) ?_ ?_
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨c, rfl⟩ := (zeroSES M).exists_δ_eq x hx
    rw [show c = 0 from homol_const_succ_eq_zero _ (n + 1) c, map_zero]
    rfl
  · rw [← homolMap_comp, ← homolMap_comp, posMap, kerLift_incl]

/-- A power of a tensor product of endomorphisms has on homology in degree `d` rank at most the
sum of the products of the ranks of the factors in degrees adding up to `d`. -/
theorem exists_rankLE_pow_tensor (d : ℕ) : ∀ {M T : SMod} (e : M ⟶ M) (f : T ⟶ T) (a b : ℕ → ℕ),
    (∀ i ≤ d, RankLE (homolMap e i) (a i)) → (∀ i ≤ d, RankLE (homolMap f i) (b i)) →
      ∃ N, RankLE (homolMap (e ⊗ₘ f) d ^ N) (∑ i ∈ Finset.range (d + 1), a i * b (d - i)) := by
  induction d with
  | zero =>
    intro M T e f a b he hf
    refine ⟨0 + 1, RankLE.mono (r := 0 + a 0 * b 0) ?_ (by simp)⟩
    exact RankLE.middle ((zeroSES M).tensor T).exists_incl_eq
      (SES.incl_comm (zeroSESHom e f) 0) (SES.proj_comm (zeroSESHom e f) 0) (N := 0)
      (rankLE_zero.of_range_le (by
        rintro _ ⟨x, rfl⟩
        exact ⟨(0 : homol (kerObj (toZero M) ⊗ T) 0), (map_zero _).trans
          (homol_tensor_zero_eq_zero homol_ker_toZero_eq_zero T _).symm⟩))
      (rankLE_const_tensor _ f (he 0 le_rfl) (hf 0 le_rfl))
  | succ d ih =>
    intro M T e f a b he hf
    obtain ⟨N, hN⟩ := ih (loopMap (posMap e)) f (fun i => a (i + 1)) b
      (fun i hi => rankLE_loopMap homol_ker_toZero_eq_zero _
        (rankLE_posMap e (he (i + 1) (by omega))))
      (fun i hi => hf i (by omega))
    have hA : RankLE (homolMap (posMap e ⊗ₘ f) (d + 1) ^ N)
        (∑ i ∈ Finset.range (d + 1), a (i + 1) * b (d - i)) :=
      hN.of_injective _ _ (loopSES_tensor_δ_injective homol_ker_toZero_eq_zero T d)
        (comp_pow_of_comm (SES.δ_comm (loopSESHom homol_ker_toZero_eq_zero (posMap e) f) d) N)
    refine ⟨N + 1, (RankLE.middle ((zeroSES M).tensor T).exists_incl_eq
      (SES.incl_comm (zeroSESHom e f) (d + 1)) (SES.proj_comm (zeroSESHom e f) (d + 1)) hA
      (rankLE_const_tensor _ f (he 0 (by omega)) (hf (d + 1) le_rfl))).mono ?_⟩
    rw [Finset.sum_range_succ' _ (d + 1)]
    simp

end StableMappingClass.RationalLoop
