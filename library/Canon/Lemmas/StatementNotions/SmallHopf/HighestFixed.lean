/-
Group-like elements of the small quantum group that fix highest weight vectors.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.HighestScalar
import Canon.Lemmas.StatementNotions.SmallHopf.RankOne
import Canon.Lemmas.StatementNotions.SmallHopf.TwistElement

/-!
# Group-like elements that fix highest weight vectors

Let a group-like element of the small quantum group act on every object of `Rep_q(G)` by a morphism,
and let it fix, for every dominant weight, one highest weight vector of this weight.  Then it fixes
all highest weight vectors: tensor with one of large weight.  As it has finite order it is the
identity on every object.

* `StatementNotions.SmallHopf.rep_eq_one`
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

/-- A map with `f ^ n = 1` fixes a vector `v` if it fixes `f v - v`. -/
theorem apply_eq_self_of_pow_eq_one {k V : Type*} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] {f : Module.End k V} {n : ℕ} (hn : n ≠ 0) (h1 : f ^ n = 1) {v : V}
    (h : f (f v - v) = f v - v) : f v = v := by
  have h2 (m : ℕ) : (f ^ m) v = v + m • (f v - v) := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [pow_succ', Module.End.mul_apply, hm, map_add, map_nsmul, h, succ_nsmul]
      abel
  have h3 := h2 n
  rw [h1, Module.End.one_apply, left_eq_add, ← Nat.cast_smul_eq_nsmul k, smul_eq_zero] at h3
  exact sub_eq_zero.1 (h3.resolve_left (Nat.cast_ne_zero.2 hn))

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A vector moved by an endomorphism of an object of `Rep_q(G)`, of a highest weight. -/
theorem exists_apply_ne_self {V : FreeLusztigRep G ℂ q} {z : V ⟶ V} (hz : z ≠ 𝟙 V) :
    ∃ x, ∃ v ∈ V.obj.weight x, z.hom.1 v ≠ v ∧ ∀ i n, n ≠ 0 →
      V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i n) (z.hom.1 v - v) = 0 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let T : Set Λ := {x | ∃ v ∈ V.obj.weight x, z.hom.1 v ≠ v}
  have hT : T.Finite := (WellFoundedGT.finite_ne_bot_of_iSupIndep
    V.obj.iSupIndep_weight).subset fun x ⟨v, hv, h⟩ => (Submodule.ne_bot_iff _).2
      ⟨v, hv, fun h0 => h (by rw [h0, map_zero])⟩
  have hT0 : T.Nonempty := by
    by_contra h
    refine hz (ObjectProperty.hom_ext _ (LusztigRep.hom_ext
      (V.obj.linearMap_ext fun x v hv => ?_)))
    by_contra h'
    exact h ⟨x, v, hv, h'⟩
  obtain ⟨x, ⟨v, hv, hzv⟩, hmax⟩ := hT.exists_maximalFor G.twoRhoCoweight T hT0
  refine ⟨x, v, hv, hzv, fun i n hn => ?_⟩
  have hE : V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i n) (z.hom.1 v) =
      z.hom.1 (V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i n) v) :=
    (LinearMap.congr_fun (z.hom.2.1 _) v).symm
  rw [map_sub, hE, sub_eq_zero]
  by_contra h
  have h1 : 0 < n * (2 * (G.cartan.d i : ℤ)) :=
    mul_pos (by omega) (mul_pos two_pos (by exact_mod_cast G.cartan.d_pos i))
  have h2 : G.twoRhoCoweight (x + n • G.root i) = G.twoRhoCoweight x + n * (2 * G.cartan.d i) := by
    rw [map_add, map_nsmul, G.twoRhoCoweight_root, nsmul_eq_mul]
  have h3 := hmax ⟨_, V.obj.E_mem i n x v hv, h⟩ (by omega)
  omega

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- A group-like element of the small quantum group that acts by morphisms and fixes, for each
dominant weight, one highest vector, is one. -/
theorem rep_eq_one {h : SmallHopf G q} (hh : IsGroupLikeElem ℂ h)
    (hz : ∀ V : FreeLusztigRep G ℂ q, ∃ z : V ⟶ V, z.hom.1 = rep V h) (h1 : ∀ x : Λ,
      (∀ i, 0 ≤ G.coroot i x) → ∃ (V : FreeLusztigRep G ℂ q) (v : V.obj.V), v ≠ 0 ∧
        v ∈ V.obj.weight x ∧ (∀ i, rep V (E G q i) v = 0) ∧ rep V h v = v)
    (V : FreeLusztigRep G ℂ q) : rep V h = 1 := by
  have h2 {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) {V : FreeLusztigRep G ℂ q} {v : V.obj.V}
      (hv : v ∈ V.obj.weight x) (hE : ∀ i, rep V (E G q i) v = 0) : rep V h v = v := by
    obtain ⟨c, hc⟩ := exists_proj_rep_apply h x
    obtain ⟨W, w, hw0, hw, hEw, hhw⟩ := h1 x hx
    obtain ⟨z, hz⟩ := hz V
    have h3 := hc W w hw hEw
    have h4 := hc V v hv hE
    rw [hhw, W.obj.proj_of_mem hw] at h3
    have h5 : rep V h v ∈ V.obj.weight x := hz ▸ z.hom.2.2 x v hv
    have hc1 : c = 1 := smul_left_injective ℂ hw0 (h3.symm.trans (one_smul ℂ w).symm)
    rwa [V.obj.proj_of_mem h5, hc1, one_smul] at h4
  have h3 {x : Λ} {V : FreeLusztigRep G ℂ q} {v : V.obj.V} (hv : v ∈ V.obj.weight x)
      (hE : ∀ i, rep V (E G q i) v = 0) : rep V h v = v := by
    let m : ℕ := ∑ i, (G.coroot i x).natAbs
    have hm (i : I) : (G.coroot i x).natAbs ≤ m :=
      Finset.single_le_sum (f := fun i => (G.coroot i x).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2ρ (i : I) : G.coroot i (m • G.twoRho) = 2 * m := by
      rw [map_nsmul, ReductiveDatum.twoRho, G.coroot_sum_twoRho_smul_root, nsmul_eq_mul, mul_comm]
    obtain ⟨W, w, hw0, hw, hEw, hhw⟩ := h1 (m • G.twoRho) fun i => by rw [h2ρ]; omega
    have h4 : TensorProduct.map (rep V h) (rep W h) (v ⊗ₜ[ℂ] w) = v ⊗ₜ[ℂ] w := by
      rw [← Hopf.tensorRep_of_isGroupLikeElem _ _ hh, ← rep_tensorObj]
      exact h2 (V := V ⊗ W) (x := x + m • G.twoRho)
        (fun i => by rw [map_add, h2ρ]; have := hm i; omega)
        (Submodule.tmul_mem_tensorGrading hv hw) fun i => rep_E_tmul_eq_zero (hE i) (hEw i)
    rw [TensorProduct.map_tmul, hhw] at h4
    obtain ⟨f, hf⟩ := not_forall.1 fun hf => hw0 ((Module.forall_dual_apply_eq_zero_iff ℂ w).1 hf)
    have h6 := congrArg (fun t => TensorProduct.rid ℂ _ (f.lTensor _ t)) h4
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h6
    exact smul_right_injective _ hf h6
  obtain ⟨z, hz⟩ := hz V
  by_contra h4
  obtain ⟨x, v, hv, hzv, hE⟩ := exists_apply_ne_self (z := z) fun h5 => h4 (by rw [← hz, h5]; rfl)
  obtain ⟨n, hn, hn1⟩ := exists_pow_eq_one hh
  have h5 := h3 (Submodule.sub_mem _ (z.hom.2.2 x v hv) hv) fun i => hE i 1 one_ne_zero
  rw [hz] at hzv h5
  exact hzv (apply_eq_self_of_pow_eq_one hn (by rw [← map_pow, hn1, map_one]) h5)

end StatementNotions.SmallHopf

end
