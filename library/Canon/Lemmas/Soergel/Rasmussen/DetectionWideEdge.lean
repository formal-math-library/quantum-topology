import Canon.Lemmas.Braid.WordInduction
import Canon.Lemmas.Soergel.BraidTowers
import Canon.Lemmas.Soergel.ExtendSoergel
import Canon.Lemmas.Soergel.Rasmussen.DetectionExtend
import Canon.Lemmas.Soergel.Rasmussen.ModelConcentrated
import Canon.Lemmas.Soergel.Rasmussen.WideEdge

/-!
# Detection for one wide edge, and for every tower

Let `W` be a balanced complex of bimodules on `n` strands and `u` a list of generators such that
the tower of `u` over `W` is detected. The tower `V` of `u` over `B ⊗ W[y]`, `B` the wide edge on
an old strand `a` and the new strand, has as kernel and as cokernel of the operator `θ` of the
new strand the tower `T` over `W[y]`, and the composite of the two maps `T → V → T` is `x_a - y`,
which is injective on the classes of `T`. So an undetected element of `V` differs from the image
of a lifted cycle by the image of an element of the image of the first rows, and `V` is detected.
With the induction on braid words that proves concentration, every tower of Bott–Samelson
functors over the polynomials is detected.

## Main results

* `Soergel.BimoduleComplex.isDetected_bsOn_bfun_extend`: one wide edge on the last two strands.
* `Soergel.isDetected_bsOn_regular`: every tower over the polynomial ring is detected.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

/-- A map induced on towers by a locally nilpotent map is locally nilpotent. -/
theorem exists_pow_bsOnMap_eq_zero (u : List (Fin (n - 1))) {Y : BimoduleComplex k n}
    {f : Y.carrier →ₗ[k] Y.carrier} (hf : ∀ y, ∃ J : ℕ, ∀ j, J ≤ j → (f ^ j) y = 0)
    (x : (bsOn u Y).carrier) : ∃ J : ℕ, ∀ j, J ≤ j → (bsOnMap u f ^ j) x = 0 := by
  induction u with
  | nil => exact hf x
  | cons i u ih =>
    obtain ⟨J₁, h₁⟩ := ih (Bfun.fst x)
    obtain ⟨J₂, h₂⟩ := ih (Bfun.snd x)
    refine ⟨max J₁ J₂, fun j hj => Bfun.ext ?_ ?_⟩
    · exact ((pow_apply_of_comm (A := bsOnMap (i :: u) f) (B := bsOnMap u f) (g := Bfun.fst)
        (fun _ => rfl) j x).trans (h₁ j (le_of_max_le_left hj))).trans (map_zero _).symm
    · exact ((pow_apply_of_comm (A := bsOnMap (i :: u) f) (B := bsOnMap u f) (g := Bfun.snd)
        (fun _ => rfl) j x).trans (h₂ j (le_of_max_le_right hj))).trans (map_zero _).symm

/-- Dividing by the variable is locally nilpotent. -/
theorem exists_pow_divDiff_eq_zero {V : Type} [AddCommGroup V] [Module k V] (x : ℕ →₀ V) :
    ∃ J : ℕ, ∀ j, J ≤ j → ((divDiff (0 : V →ₗ[k] V)) ^ j) x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, fun j _ => map_zero _⟩
  | add x y hx hy =>
    obtain ⟨J₁, h₁⟩ := hx
    obtain ⟨J₂, h₂⟩ := hy
    exact ⟨max J₁ J₂, fun j hj => by
      rw [map_add, h₁ j (le_of_max_le_left hj), h₂ j (le_of_max_le_right hj), add_zero]⟩
  | single m v =>
    refine ⟨m + 1, ?_⟩
    induction m with
    | zero =>
      intro j hj
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [pow_succ, Module.End.mul_apply, divDiff_single_zero, map_zero]
    | succ m ih =>
      intro j hj
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [pow_succ, Module.End.mul_apply, ← mulVar_single (k := k), divDiff_zero_mulVar]
      exact ih j (by omega)

/-- An element congruent to its image under a locally nilpotent map, modulo a submodule that the
map preserves, lies in the submodule. -/
theorem mem_of_sub_apply_mem {V : Type} [AddCommGroup V] [Module k V] {S : Submodule k V}
    {G : V →ₗ[k] V} (hS : ∀ x ∈ S, G x ∈ S) {x : V} (hx : x - G x ∈ S)
    (hG : ∃ j, (G ^ j) x = 0) : x ∈ S := by
  obtain ⟨j, hj⟩ := hG
  have key : ∀ j, x - (G ^ j) x ∈ S := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := add_mem hx (hS _ ih)
      rw [map_sub, sub_add_sub_cancel] at h
      rwa [pow_succ', Module.End.mul_apply]
  simpa [hj] using key j

/-- **One wide edge on the last two strands.** If `W` is balanced and the tower of a list `u` of
generators over `W` is detected, then so is the tower of `u`, read on one more strand, over
`B ⊗ W[y]`, where `B` is the wide edge on the strand `a` and the new strand. -/
theorem isDetected_bsOn_bfun_extend (N : ℕ) (hN : IsUnit ((N + 1 : ℕ) : k))
    (W : BimoduleComplex k n) (hW : W.IsBalanced N) (a : Fin n) (u : List (Fin (n - 1)))
    (h : (bsOn u W).IsDetected N) :
    (bsOn (u.map liftGen) (Bfun a.castSucc (Fin.last n) W.extend)).IsDetected N := by
  have hab : a.castSucc ≠ Fin.last n := Fin.castSucc_ne_last a
  have hE : W.extend.xl (Fin.last n) = W.extend.xr (Fin.last n) := extend_xl_last_eq_xr_last W
  have hv : ∀ i ∈ u.map liftGen, lo (n + 1) i ≠ Fin.last n ∧ hi (n + 1) i ≠ Fin.last n :=
    fun i hi => lo_ne_last_and_hi_ne_last_of_mem_map_liftGen hi
  set T := bsOn (u.map liftGen) W.extend
  set V := bsOn (u.map liftGen) (Bfun a.castSucc (Fin.last n) W.extend)
  set ι : T.carrier →ₗ[k] V.carrier :=
    bsOnMap (u.map liftGen) (bfunKer a.castSucc (Fin.last n) W.extend)
  set q : V.carrier →ₗ[k] T.carrier :=
    bsOnMap (u.map liftGen) (bfunMul a.castSucc (Fin.last n) W.extend)
  set S : T.carrier →ₗ[k] T.carrier := bsOnMap (u.map liftGen) (Y := W.extend) (Z := W.extend)
    (divDiff (0 : W.carrier →ₗ[k] W.carrier))
  set Ξ : T.carrier →ₗ[k] T.carrier := bsOnMap (u.map liftGen) (W.extend.xl a.castSucc)
  set B := rowImage (fun i : Fin n => T.theta i.castSucc) fun i : Fin n => T.arcOp N i.castSucc
  have hι : IsBimodLinear T V ι :=
    ⟨fun p x => bsOnMap_bfunKer_xl _ hab p x, fun p x => bsOnMap_bfunKer_xr _ p x⟩
  have hq : IsBimodLinear V T q :=
    ⟨fun p x => bsOnMap_bfunMul_xl _ hab p x, fun p x => bsOnMap_bfunMul_xr _ p x⟩
  have hιinj : Function.Injective ι := bsOnMap_injective _ bfunKer_injective
  have hTlast : T.theta (Fin.last n) = 0 := by
    rw [bsOn_theta_eq_bsOnMap _ _ _ hv, theta, hE, bsOnMap_sub, sub_self]
  have hsurj : T.IsDetected N := by
    have he : IsBimodLinear (bsOn u W).extend T (bsOnExtendEquiv u W).toLinearMap :=
      ⟨fun i x => bsOnExtendEquiv_xl u W i x, fun i x => bsOnExtendEquiv_xr u W i x⟩
    exact (h.extend hN).of_retract (bsOnExtendEquiv u W).apply_symm_apply he.symm he
  -- the composite of the two maps
  have hqι : ∀ x, q (ι x) = Ξ x - T.xl (Fin.last n) x := by
    intro x
    rw [bsOn_xl_eq_bsOnMap _ _ _ hv, ← LinearMap.sub_apply, ← bsOnMap_sub, ← LinearMap.comp_apply,
      ← bsOnMap_comp]
    congr 2
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.comp_apply, bfunMul_apply, fst_bfunKer, snd_bfunKer, LinearMap.sub_apply,
      neg_add_eq_sub]
  have hΞ : IsBimodLinear T T Ξ :=
    IsBimodLinear.bsOnMap ⟨fun i x => W.extend.xl_comm_apply _ i x,
      fun i x => W.extend.xl_xr_comm_apply _ i x⟩ _
  have hSΞ : Commute S Ξ := by
    refine (bsOnMap_comp _ _ _).symm.trans (Eq.trans ?_ (bsOnMap_comp _ _ _))
    congr 1
    exact LinearMap.ext fun z => divDiff_zero_extend_xl W a z
  have hSY : ∀ x, S (T.xl (Fin.last n) x) = x := fun x =>
    LinearMap.congr_fun (bsOnMap_divDiff_comp_xl_last u W) x
  have hBS : ∀ x ∈ B, S x ∈ B := fun x hx => map_mem_rowImage S
    (fun i y => LinearMap.congr_fun (bsOnMap_divDiff_comp_theta_castSucc u W i) y)
    (fun i y => LinearMap.congr_fun (bsOnMap_divDiff_comp_arcOp_castSucc u W N i) y) hx
  have hBΞ : ∀ x ∈ B, Ξ x ∈ B := fun x hx => map_mem_rowImage Ξ
    (fun i y => hΞ.theta i.castSucc y) (fun i y => hΞ.arcOp N i.castSucc y) hx
  -- the composite is injective on the classes
  have hcancel : ∀ x, q (ι x) ∈ B → x ∈ B := by
    intro x hx
    refine mem_of_sub_apply_mem (G := S * Ξ) (fun y hy => hBS _ (hBΞ y hy)) ?_ ?_
    · have h1 := neg_mem (hBS _ hx)
      rw [hqι, map_sub, hSY, neg_sub] at h1
      exact h1
    · obtain ⟨J, hJ⟩ := exists_pow_bsOnMap_eq_zero (u.map liftGen) (Y := W.extend)
        (f := divDiff (0 : W.carrier →ₗ[k] W.carrier))
        (fun y => exists_pow_divDiff_eq_zero (k := k) (V := W.carrier) y) x
      refine ⟨J, ?_⟩
      rw [hSΞ.mul_pow, (hSΞ.pow_pow J J).eq, Module.End.mul_apply, hJ J le_rfl, map_zero]
  intro v hθ hu
  -- the element of the kernel of the last operator
  obtain ⟨v₁, rfl⟩ : v ∈ LinearMap.range ι := by
    rw [range_bsOnMap_bfunKer _ hab hE hv, LinearMap.mem_ker]
    exact hθ (Fin.last n)
  obtain ⟨z, hz, hsum⟩ := hsurj _ (hq.theta_eq_zero hθ) (hu.map hq)
  set m₀ := z (Fin.last n) with hm₀
  have hm : ∀ i : Fin n, T.theta i.castSucc m₀ = 0 := fun i => by
    rw [hm₀, hz i.castSucc (Fin.last n), hTlast, LinearMap.zero_apply]
  -- the lift of its last coefficient
  have hψ : koszulDiff (fun i : Fin n => T.theta i.castSucc)
      (fun J : Finset (Fin n) => if J = Finset.univ then m₀ else 0) = 0 := by
    funext J
    rw [koszulDiff_apply', Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs <;> simp [hm]
  obtain ⟨φ, hφ, hφq⟩ := exists_koszulDiff_eq_zero_bsOnMap W.extend hE a.castSucc hab _ hv _
    (fun w => bfunMul_freeLeftToBfun hab w)
    (fun J : Finset (Fin n) => if J = Finset.univ then m₀ else 0) hψ
  let z' : Fin (n + 1) → V.carrier := fun s =>
    ((-1 : ℤ) ^ n * (-1 : ℤ) ^ (s : ℕ)) • φ (Finset.univ.erase s)
  have hz' : ∀ s t, V.theta s (z' t) = V.theta t (z' s) := fun s t => by
    simp only [z', mul_smul, map_zsmul]
    rw [← map_zsmul, ← map_zsmul (V.theta t)]
    exact congrArg _ (theta_smul_erase_comm V.theta hφ s t)
  have hz'last : q (z' (Fin.last n)) = m₀ := by
    have hup : Finset.univ.erase (Fin.last n) = up (Finset.univ : Finset (Fin n)) := by
      ext i
      induction i using Fin.lastCases with
      | last => simp [last_notMem_up]
      | cast i => simp [mem_up, Fin.castSucc_ne_last]
    have h1 := congrFun hφq Finset.univ
    simp only [if_true] at h1
    simp only [z', Fin.val_last, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, hup]
    exact h1
  have hr : ∑ s, V.arcOp N s (z' s) ∈ rowImage V.theta (V.arcOp N) := ⟨z', hz', rfl⟩
  obtain ⟨r, hr'⟩ : ∑ s, V.arcOp N s (z' s) ∈ LinearMap.range ι := by
    rw [range_bsOnMap_bfunKer _ hab hE hv, LinearMap.mem_ker]
    refine apply_eq_zero_of_mem_rowImage (theta_comp_arcOp_comm V N) ?_ hr (Fin.last n)
    rw [Finset.sum_congr rfl fun i _ => theta_comp_arcOp V N i]
    exact (hW.extend.bfun hab).bsOn _
  have hdiff : q (ι (v₁ - r)) ∈ B := by
    refine ⟨fun i => z i.castSucc - q (z' i.castSucc), fun i j => ?_, ?_⟩
    · simp only [map_sub, ← hq.theta, hz' i.castSucc j.castSucc, hz i.castSucc j.castSucc]
    · rw [map_sub ι, map_sub q, hr', map_sum, ← hsum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [hq.arcOp, map_sub, Finset.sum_sub_distrib, hz'last, ← hm₀]
      abel
  have hfin : ι (v₁ - r) ∈ rowImage V.theta (V.arcOp N) :=
    mem_rowImage_of_init ι (fun i y => hι.theta i.castSucc y)
      (fun i y => hι.arcOp N i.castSucc y)
      (fun y => by rw [← hι.theta, hTlast, LinearMap.zero_apply, map_zero]) (hcancel _ hdiff)
  have h2 := add_mem hfin hr
  rwa [← hr', map_sub, sub_add_cancel] at h2

end BimoduleComplex

open BimoduleComplex

/-- **Every tower of Bott–Samelson functors over the polynomial ring over the rational numbers
is detected.** -/
theorem isDetected_bsOn_regular (N : ℕ) (n : ℕ) (v : List (Fin (n - 1))) :
    (BimoduleComplex.bsOn v (regular ℚ n)).IsDetected N := by
  have hN : IsUnit ((N + 1 : ℕ) : ℚ) := (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)).isUnit
  induction n with
  | zero =>
    cases v with
    | nil => exact isDetected_regular N hN 0
    | cons i v => exact i.elim0
  | succ m ih =>
    revert v
    refine Braid.forall_list_of_count_last_le_one _ (fun v hv => ?_) fun x x' hxx' h' h =>
      isDetected_bsOn_of_htpyEquiv N x x' (rouquierModel_htpyEquiv_of_mk_eq ℚ (m + 1) x x' hxx')
        h' h
    have he : IsBimodLinear (regular ℚ m).extend (regular ℚ (m + 1))
        (extendRegularEquiv ℚ m).toLinearMap :=
      IsBimodLinear.of_isBimodHom (extendRegularEquiv_isBimodHom ℚ m)
    have hreg : ∀ w : List (Fin (m + 1 - 1)), (bsOn w (regular ℚ m).extend).IsDetected N →
        (bsOn w (regular ℚ (m + 1))).IsDetected N := fun w hw =>
      hw.of_retract (ρ := bsOnMap w (extendRegularEquiv ℚ m).toLinearMap)
        (fun x => by
          rw [← LinearMap.comp_apply, ← bsOnMap_comp, LinearEquiv.comp_symm, bsOnMap_id,
            LinearMap.id_apply])
        (he.symm.bsOnMap w) (he.bsOnMap w)
    have hlift : ∀ (w₁ : List (Fin (m + 1 - 1))) (u : List (Fin (m - 1))),
        (bsOn w₁ (bsOn u (regular ℚ m)).extend).IsDetected N →
        (bsOn (w₁ ++ u.map liftGen) (regular ℚ (m + 1))).IsDetected N := fun w₁ u hw => by
      refine hreg _ ?_
      rw [bsOn_append]
      have hb : IsBimodLinear (bsOn u (regular ℚ m)).extend
          (bsOn (u.map liftGen) (regular ℚ m).extend)
          (bsOnExtendEquiv u (regular ℚ m)).toLinearMap :=
        ⟨fun i x => bsOnExtendEquiv_xl u _ i x, fun i x => bsOnExtendEquiv_xr u _ i x⟩
      exact hw.of_retract (ρ := bsOnMap w₁ (bsOnExtendEquiv u (regular ℚ m)).toLinearMap)
        (fun x => by
          rw [← LinearMap.comp_apply, ← bsOnMap_comp, LinearEquiv.comp_symm, bsOnMap_id,
            LinearMap.id_apply])
        (hb.symm.bsOnMap w₁) (hb.bsOnMap w₁)
    by_cases hlast : ∃ t ∈ v, t.1 + 2 = m + 1
    · obtain ⟨t, ht, htl⟩ := hlast
      obtain ⟨v₁, v₂, rfl⟩ := List.append_of_mem ht
      have hc := hv t htl
      rw [List.count_append, List.count_cons_self] at hc
      have hne : ∀ s, s ∈ v₁ ∨ s ∈ v₂ → s.1 + 2 ≠ m + 1 := by
        intro s hs hsl
        obtain rfl : s = t := Fin.ext (by omega)
        rcases hs with hs | hs <;>
        · have := List.count_pos_iff.mpr hs
          omega
      obtain ⟨u₁, rfl⟩ := exists_eq_map_liftGen v₁ fun s hs => hne s (Or.inl hs)
      obtain ⟨u₂, rfl⟩ := exists_eq_map_liftGen v₂ fun s hs => hne s (Or.inr hs)
      have ht' := t.2
      have key := isDetected_bsOn_bfun_extend N hN (bsOn u₂ (regular ℚ m))
        ((isBalanced_regular ℚ m N).bsOn u₂) ⟨t.1, by omega⟩ u₁ (by
          rw [← bsOn_append]
          exact ih (u₁ ++ u₂))
      have hhi : hi (m + 1) t = Fin.last m := Fin.ext (by
        change t.1 + 1 = m
        omega)
      rw [List.append_cons]
      refine hlift _ _ ?_
      rw [bsOn_append, bsOn_cons, bsOn_nil, hhi]
      exact key
    · obtain ⟨u, rfl⟩ := exists_eq_map_liftGen v fun s hs hsl => hlast ⟨s, hs, hsl⟩
      exact hlift [] u ((ih u).extend hN)

end Soergel
