/-
Separation and commutants for the objects of `O_int`.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Basic
import Canon.Lemmas.QuantumGroup.HighestWeight.Classification
import Canon.Lemmas.QuantumGroup.KMatrix.Integrable
import Canon.Lemmas.QuantumGroup.QuantumWeyl.SemisimpleDescent
import Canon.Lemmas.QuantumGroup.OfUq.Injective

/-!
# Separation and commutants for the objects of `O_int`

For a Cartan datum of finite type and `q` not a root of unity the objects of `O_int` separate the
quantum group.

## Main results

* `QuantumGroup.OIntRep.commute_E_of_commute`: an operator that commutes with `F i` and
  `K i` commutes with `E i`.
* `QuantumGroup.OIntRep.ofUq_injective`: the map from the quantum group to its completion
  is injective.
-/

universe u

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

section NotRoot

variable [hfin : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- An operator that commutes with `F i` and `K i` commutes with `E i`. -/
theorem commute_E_of_commute (M : OIntRep C q) (G : Module.End k M.V) (i : I)
    (hF : Commute G (M.ρ (Uq.F k q (RootDatum.rootLattice C) i)))
    (hK : Commute G (M.ρ (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)))) :
    Commute G (M.ρ (Uq.E k q (RootDatum.rootLattice C) i)) := by
  set e : Module.End k M.V := M.ρ (Uq.E k q (RootDatum.rootLattice C) i)
  set f : Module.End k M.V := M.ρ (Uq.F k q (RootDatum.rootLattice C) i)
  let W : ℤ → Submodule k M.V := fun m =>
    Uq.rootEigenspace q (RootDatum.rootLattice C) (RepModule M.ρ) i m
  set c : ℤ → k := qInt (q ^ C.d i)
  have hWe : ∀ m x, x ∈ W m → e x ∈ W (m + 2) := fun m x hx =>
    Uq.E_smul_mem_rootEigenspace (V := RepModule M.ρ) hx
  have hWf : ∀ m x, x ∈ W m → f x ∈ W (m - 2) := fun m x hx =>
    Uq.F_smul_mem_rootEigenspace (V := RepModule M.ρ) hx
  have hef : ∀ m x, x ∈ W m → e (f x) - f (e x) = c m • x := fun m x hx =>
    Uq.E_smul_F_smul_sub (V := RepModule M.ρ) hq.out hx
  have hpow : ∀ (a : Uq k q (RootDatum.rootLattice C)) (n : ℕ) (x : RepModule M.ρ),
      a ^ n • x = (M.ρ a ^ n) x := fun a n x => by
    rw [← map_pow]; rfl
  have hWG : ∀ m x, x ∈ W m → G x ∈ W m := fun m x hx => by
    change M.ρ (Uq.K k q _ ((RootDatum.rootLattice C).root i)) (G x) = _ • G x
    have hx' : M.ρ (Uq.K k q _ ((RootDatum.rootLattice C).root i)) x =
        ((q ^ ((C.d i : ℤ) * m) : kˣ) : k) • x := hx
    rw [LatticeDatum.rootLattice_root] at hx' ⊢
    rw [← Module.End.mul_apply, ← hK.eq, Module.End.mul_apply, hx', map_smul]
    rfl
  set d : Module.End k M.V := G * e - e * G with hd
  have hWd : ∀ m x, x ∈ W m → d x ∈ W (m + 2) := fun m x hx =>
    (W (m + 2)).sub_mem (hWG _ _ (hWe _ _ hx)) (hWe _ _ (hWG _ _ hx))
  have hdf : ∀ m x, x ∈ W m → d (f x) = f (d x) := fun m x hx => by
    have hGf : ∀ y, G (f y) = f (G y) := fun y => LinearMap.congr_fun hF.eq y
    simp only [hd, LinearMap.sub_apply, Module.End.mul_apply, map_sub]
    rw [eq_add_of_sub_eq (hef m x hx), hGf x, eq_add_of_sub_eq (hef m _ (hWG m x hx)),
      map_add, map_smul, hGf]
    abel
  have hdfn : ∀ (b : ℕ) m x, x ∈ W m → d ((f ^ b) x) = (f ^ b) (d x) := by
    intro b m x hx
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        hdf _ _ (WeightString.F_pow_mem hWf hx b), ih]
  -- the top of a string
  have htop : ∀ (n : ℕ) (y : M.V), y ∈ W n → e y = 0 → d y = 0 := by
    intro n y hy hey
    have h1 : (f ^ (n + 1)) y = 0 := by
      have hz : e ((f ^ (n + 1)) y) = 0 := by
        rw [WeightString.E_F_pow_succ_apply hWf hef hy hey, sum_qInt_string, sub_self,
          qInt_zero, mul_zero, zero_smul]
      refine Uq.eq_zero_of_E_pow_smul_eq_zero (V := RepModule M.ρ) hq.out (m := n + 2) ?_
        ((nilF_eq_top M i).symm ▸ Submodule.mem_top) ?_
      · have := WeightString.F_pow_mem hWf hy (n + 1)
        have e1 : (n : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) = -((n + 2 : ℕ) : ℤ) := by push_cast; ring
        rwa [e1] at this
      · refine (hpow _ _ _).trans ?_
        change (e ^ (n + 1 + 1)) _ = 0
        rw [pow_succ, Module.End.mul_apply, hz, map_zero]
    have h2 : d y ∈ W ((n + 2 : ℕ) : ℤ) := by
      have := hWd _ _ hy
      rwa [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring]
    refine Uq.eq_zero_of_F_pow_smul_eq_zero (V := RepModule M.ρ) hq.out h2
      ((nilE_eq_top M i).symm ▸ Submodule.mem_top) ?_
    refine (hpow _ _ _).trans ?_
    change (f ^ (n + 1 + 1)) (d y) = 0
    rw [← hdfn _ _ _ hy, pow_succ', Module.End.mul_apply, h1, map_zero, map_zero]
  -- every string
  have hall : ∀ (N : ℕ) (m : ℤ) (x : M.V), x ∈ W m → (e ^ N) x = 0 → d x = 0 := by
    intro N
    induction N with
    | zero =>
      intro m x _ hx
      rw [pow_zero, Module.End.one_apply] at hx
      rw [hx, map_zero]
    | succ N ih =>
      intro m x hx hN
      rcases lt_or_ge (m + (N : ℤ)) 0 with hneg | hpos
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, m = -((j + (N + 1) : ℕ) : ℤ) :=
          ⟨(-m - (N + 1)).toNat, by omega⟩
        rw [hj] at hx
        have hx0 : x = 0 := Uq.eq_zero_of_E_pow_smul_eq_zero (V := RepModule M.ρ) hq.out hx
          ((nilF_eq_top M i).symm ▸ Submodule.mem_top)
          ((hpow _ _ _).trans (by
            change (e ^ (j + (N + 1))) x = 0
            rw [pow_add, Module.End.mul_apply, hN, map_zero]))
        rw [hx0, map_zero]
      · obtain ⟨n, hn⟩ : ∃ n : ℕ, m + 2 * (N : ℤ) = n := ⟨(m + 2 * (N : ℤ)).toNat, by omega⟩
        have hy : (e ^ N) x ∈ W n := hn ▸ WeightString.E_pow_mem hWe hx N
        have hey : e ((e ^ N) x) = 0 := by rwa [← Module.End.mul_apply, ← pow_succ']
        set p := ∏ t ∈ Finset.range N, ∑ s ∈ Finset.range (t + 1), c ((n : ℤ) - 2 * s) with hp
        have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun t ht =>
          sum_qInt_string_ne_zero _ (Uq.pow_d_zpow_eq_one (C := C) hq.out i) n t
            (by have := Finset.mem_range.1 ht; omega)
        have h0 : (f ^ N) ((e ^ N) x) ∈ W m := by
          have := WeightString.F_pow_mem hWf hy N
          rwa [← hn, add_sub_cancel_right] at this
        have h1 := ih m (x - p⁻¹ • (f ^ N) ((e ^ N) x))
          (Submodule.sub_mem _ hx (Submodule.smul_mem _ _ h0)) (by
            rw [map_sub, map_smul, WeightString.E_pow_F_pow_apply hWf hef hy hey, ← hp,
              inv_smul_smul₀ hp0, sub_self])
        rwa [map_sub, map_smul, hdfn _ _ _ hy, htop n _ hy hey, map_zero, smul_zero,
          sub_zero] at h1
  refine sub_eq_zero.1 (ext_weightPiece (M := M) (f := d) fun x v hv => ?_)
  obtain ⟨N, hN⟩ := M.nilpotent_E i v
  exact hall N (x i) v
    (weightSpace_le_rootEigenspace (V := RepModule M.ρ)
      (LatticeDatum.weight_rootLattice_root C x i) hv) hN

/-- **The objects of `O_int` separate the quantum group.** -/
theorem ofUq_injective (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType) :
    Function.Injective (ofUq C q) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun u hu =>
    Uq.eq_zero_of_forall_smul_simpleModule_eq_zero hC hq.out h2 fun x v => ?_
  obtain ⟨d, b, y, hb⟩ := Uq.exists_basis_weight_simpleModule (k := k) (q := q) hC hq.out x
  have hx : (RootDatum.rootLattice C).IsDominant (C.weight fun i => (x i : ℤ)) :=
    (LatticeDatum.isDominant_weight_iff C _).2 fun i => Int.natCast_nonneg _
  set e := b.equivFun
  let ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k (Fin d → k) :=
    (e.conjAlgEquiv k).toAlgHom.comp (Algebra.lsmul k k _)
  have hρ : ∀ a w, ρ a (e w) = e (a • w) := fun a w => by
    change e (a • e.symm (e w)) = _
    rw [e.symm_apply_apply]
  have hw : ∀ a, e (b a) ∈
      weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight (y a)) := fun a μ => by
    change ρ _ (e (b a)) = _ • e (b a)
    rw [hρ, hb a μ, map_smul]
    rfl
  have hV : ⨆ wt ∈ Set.range fun a => C.weight (y a),
      weightSpace q (RootDatum.rootLattice C) (RepModule ρ) wt = ⊤ := by
    rw [eq_top_iff]
    intro (w : Fin d → k) _
    have h : w = ∑ a, b.repr (e.symm w) a • e (b a) := by
      simp only [← map_smul, ← map_sum, b.sum_repr, LinearEquiv.apply_symm_apply]
    rw [h]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ⟨a, rfl⟩ (hw a)))
  have hfd : FiniteDimensional k (RepModule ρ) :=
    inferInstanceAs (FiniteDimensional k (Fin d → k))
  let M : OIntRep C q :=
    { V := Fin d → k
      ρ := ρ
      iSup_weightSpace := by
        rw [eq_top_iff, ← hV]
        refine iSup₂_le ?_
        rintro _ ⟨a, rfl⟩
        exact le_iSup_of_le (y a) le_rfl
      finiteDimensional := hfd }
  have h : ρ u = 0 := congrArg (fun X : completion C q => X.1 M) hu
  exact e.injective (by rw [map_zero, ← hρ, h, LinearMap.zero_apply])

end NotRoot

end QuantumGroup.OIntRep
