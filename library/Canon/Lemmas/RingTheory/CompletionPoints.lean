/-
Homomorphisms from the completion at a point.
-/
import Canon.Lemmas.RingTheory.RegularCompletion
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Homomorphisms from the completion at a point

A homomorphism from an algebra `O` to a complete algebra extends to the completion of `O` at a
rational point, and an endomorphism of the completion is bijective if it is injective on tangent
vectors.
-/

/-- **Surjective endomorphisms of noetherian rings** are bijective. -/
theorem RingHom.bijective_of_surjective_endomorphism {S : Type*} [CommRing S] [IsNoetherianRing S]
    {F : S →+* S} (hF : Function.Surjective F) : Function.Bijective F := by
  let K : ℕ →o Ideal S := ⟨fun n => RingHom.ker (F ^ n), monotone_nat_of_le_succ fun n x hx => by
    rw [RingHom.mem_ker, pow_succ', RingHom.mul_def, RingHom.comp_apply, RingHom.mem_ker.1 hx,
      map_zero]⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherianRing S› K
  refine ⟨(injective_iff_map_eq_zero F).2 fun x hx => ?_, hF⟩
  obtain ⟨y, rfl⟩ := (RingHom.coe_pow F n ▸ hF.iterate n : Function.Surjective (F ^ n)) x
  refine RingHom.mem_ker.1 ((hn (n + 1) n.le_succ).ge (RingHom.mem_ker.2 ?_))
  rwa [pow_succ', RingHom.mul_def, RingHom.comp_apply]

namespace AdicCompletion

variable {k O : Type*} [Field k] [CommRing O] [IsNoetherianRing O] [Algebra k O] {χ : O →ₐ[k] k}

/-- **Homomorphisms from a completion at a point** to a complete algebra. -/
theorem existsUnique_algHom {T : Type*} [CommRing T] [Algebra k T] {I : Ideal T}
    [IsAdicComplete I T] {f : O →ₐ[k] T} (hf : RingHom.ker χ ≤ I.comap f) :
    ∃! F : AdicCompletion (RingHom.ker χ) O →ₐ[k] T, ∀ a, F (algebraMap O _ a) = f a := by
  have h (n : ℕ) : RingHom.ker χ ^ n ≤ (I ^ n).comap f := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hf) n
  let g (n : ℕ) : AdicCompletion (RingHom.ker χ) O →ₐ[k] T ⧸ I ^ n :=
    (Ideal.quotientMapₐ (I ^ n) f (h n)).comp ((evalₐ (RingHom.ker χ) n).restrictScalars k)
  have hg (n : ℕ) (x : AdicCauchySequence (RingHom.ker χ) O) :
      g n (mk _ O x) = Ideal.Quotient.mk (I ^ n) (f (x n)) := by
    change Ideal.quotientMapₐ (I ^ n) f (h n) (evalₐ (RingHom.ker χ) n (mk _ O x)) = _
    rw [evalₐ_mk]
    rfl
  have heq (x y : T) (hxy : ∀ n, Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) y) :
      x = y := (IsHausdorff.eq_iff_smodEq (I := I)).2 fun n => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact Ideal.Quotient.eq.1 (hxy n)
  have hcomp {m n : ℕ} (hle : m ≤ n) :
      (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right hle)).comp (g n) = g m := by
    refine AlgHom.ext fun s => ?_
    obtain ⟨x, rfl⟩ := mk_surjective _ _ s
    have h1 := x.2 hle
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
    have h2 := h m h1
    rw [Ideal.mem_comap, map_sub] at h2
    rw [AlgHom.comp_apply, hg, hg]
    exact (Ideal.Quotient.eq.2 h2).symm
  refine ⟨IsAdicComplete.liftAlgHom I g hcomp, fun a => heq _ _ fun n => ?_,
    fun F hF => AlgHom.ext fun s => heq _ _ fun n => ?_⟩
  · rw [IsAdicComplete.mk_liftAlgHom]
    exact hg n (AdicCauchySequence.mk _ _ (fun _ => a) fun _ => rfl)
  · rw [IsAdicComplete.mk_liftAlgHom]
    obtain ⟨x, rfl⟩ := mk_surjective _ _ s
    rw [hg, ← hF, Ideal.Quotient.eq, ← map_sub]
    have h1 : mk (RingHom.ker χ) O x - algebraMap O _ (x n) ∈
        (RingHom.ker χ ^ n • ⊤ : Submodule O (AdicCompletion (RingHom.ker χ) O)) := by
      rw [pow_smul_top_eq_ker_eval (IsNoetherian.noetherian _), LinearMap.mem_ker, map_sub,
        sub_eq_zero]
      rfl
    refine Submodule.smul_induction_on h1 (fun a ha s _ => ?_) fun s t hs ht => ?_
    · rw [Algebra.smul_def, map_mul, hF]
      exact Ideal.mul_mem_right _ _ (h n ha)
    · rw [map_add]
      exact add_mem hs ht

/-- **Endomorphisms of a completion at a point** are bijective if they are injective on tangent
vectors. -/
theorem bijective_of_dualNumber
    {F : AdicCompletion (RingHom.ker χ) O →ₐ[k] AdicCompletion (RingHom.ker χ) O}
    (hF : ∀ t : AdicCompletion (RingHom.ker χ) O →ₐ[k] DualNumber k,
      (∀ s, (t (F s)).snd = 0) → ∀ s, (t s).snd = 0) : Function.Bijective F := by
  have hfg : (RingHom.ker χ).FG := IsNoetherian.noetherian _
  have hmax : (RingHom.ker χ).IsMaximal := RingHom.ker_isMaximal_of_surjective χ fun c =>
    ⟨algebraMap k O c, χ.commutes c⟩
  have := isNoetherianRing (RingHom.ker χ)
  let M := (RingHom.ker χ).map (algebraMap O (AdicCompletion (RingHom.ker χ) O))
  have hM : M.IsMaximal := isMaximal_map_of_le _ _ le_rfl hfg
  have : IsAdicComplete M (AdicCompletion (RingHom.ker χ) O) := isAdicComplete_self _ hfg
  have := isLocalRing_of_isAdicComplete_maximal M
  -- the point of the completion
  obtain ⟨e, -, -⟩ := existsUnique_algHom (χ := χ) (T := k) (I := ⊥) (f := χ) le_rfl
  have hker (e' : AdicCompletion (RingHom.ker χ) O →ₐ[k] k) : RingHom.ker e' = M :=
    (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective e' fun c =>
      ⟨algebraMap k _ c, e'.commutes c⟩)).trans (IsLocalRing.eq_maximalIdeal hM).symm
  have hsub (s) : s - algebraMap k _ (e s) ∈ M := by
    rw [← hker e, RingHom.sub_mem_ker_iff]
    exact (e.commutes _).symm
  have hFM : M.map F ≤ M := Ideal.map_le_iff_le_comap.2 fun s hs =>
    (hker e).le (RingHom.mem_ker.1 ((hker (e.comp F)).ge hs) : e (F s) = 0)
  -- tangent vectors: the image of `M` generates `M`
  have hle : M ≤ M.map F ⊔ M * M := by
    by_contra hcon
    obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 hcon
    obtain ⟨c, hc, hc'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (p := (M.map F ⊔ M * M).restrictScalars k) hx' inferInstance
    have hc0 {y} (hy : y ∈ M.map F ⊔ M * M) : c y = 0 :=
      (Submodule.mem_bot k).1 (hc' ▸ Submodule.mem_map_of_mem (f := c) hy)
    let d : AdicCompletion (RingHom.ker χ) O →ₗ[k] k :=
      c ∘ₗ (LinearMap.id - Algebra.linearMap k _ ∘ₗ e.toLinearMap)
    have hd (s) : d s = c (s - algebraMap k _ (e s)) := rfl
    have hdm (x y) : d (x * y) = e x * d y + d x * e y := by
      have h1 : x * y - algebraMap k _ (e (x * y)) =
          (x - algebraMap k _ (e x)) * (y - algebraMap k _ (e y)) +
            (e x • (y - algebraMap k _ (e y)) + e y • (x - algebraMap k _ (e x))) := by
        rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
        ring
      rw [hd, h1, _root_.map_add, hc0 (le_sup_right (a := M.map F)
        (Ideal.mul_mem_mul (hsub x) (hsub y))), zero_add, _root_.map_add, map_smul, map_smul,
        ← hd, ← hd, smul_eq_mul, smul_eq_mul, mul_comm (d x)]
    let t : AdicCompletion (RingHom.ker χ) O →ₐ[k] DualNumber k :=
      AlgHom.ofLinearMap
        ((TrivSqZeroExt.inlAlgHom k k k).toLinearMap ∘ₗ e.toLinearMap +
          TrivSqZeroExt.inrHom k k ∘ₗ d)
        (TrivSqZeroExt.ext (by simp) (by simp [hd]))
        fun x y => TrivSqZeroExt.ext (by simp) (by simp [hdm])
    have ht (s) : (t s).snd = d s := by simp [t]
    refine hc ?_
    have h1 := hF t (fun s => ?_) x
    · rwa [ht, hd, (hker e).ge hx, _root_.map_zero, sub_zero] at h1
    · have h2 : F s - algebraMap k _ (e s) ∈ M.map F := by
        rw [← F.commutes, ← _root_.map_sub]
        exact Ideal.mem_map_of_mem F (hsub s)
      have h3 : e (F s - algebraMap k _ (e s)) = 0 := (hker e).ge (hFM h2)
      rw [_root_.map_sub, e.commutes, sub_eq_zero] at h3
      rw [ht, hd, h3]
      exact hc0 (le_sup_left (b := M * M) h2)
  have heq : M.map F = M := le_antisymm hFM (Submodule.le_of_le_smul_of_le_jacobson_bot
    (IsNoetherian.noetherian M) (IsAdicComplete.le_jacobson_bot M) hle)
  have : IsHausdorff (M.map F.toRingHom) (AdicCompletion (RingHom.ker χ) O) := by
    change IsHausdorff (M.map F) _
    rw [heq]
    infer_instance
  refine RingHom.bijective_of_surjective_endomorphism (F := F.toRingHom)
    (surjective_of_mk_map_comp_surjective (I := M) F.toRingHom fun y => ?_)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨algebraMap k _ (e s), Ideal.Quotient.eq.2 ?_⟩
  change F (algebraMap k _ (e s)) - s ∈ M.map F
  rw [heq, F.commutes, ← neg_sub]
  exact neg_mem (hsub s)

end AdicCompletion
