import Canon.Lemmas.MatrixFactorization.WeightedCechSwitch
import Canon.Lemmas.OblomkovRozansky.FinitenessFiltration

/-!
# Finiteness of the homology of Čech complexes with weights

Localisation and the passage to a weight are exact. So a short exact sequence of modules with
weights bounds the homology of the quotient in a weight by that of the middle term in the same
weight and that of the submodule in the next one. When every module of a class is a quotient of
one with finite-dimensional homology in all weights by one of the class, and the homology of the
class is finite-dimensional `k` steps later, it is finite-dimensional in the weight at hand: this
is the descending induction on the cohomological degree for coherent sheaves.

## Main results

* `LocalizedCech.WeightedModule.finiteDimensional_homology_of_shortExact`.
* `LocalizedCech.WeightedModule.finiteDimensional_homology_of_shortExact_middle`.
* `LocalizedCech.WeightedModule.finiteDimensional_homology_of_resolutions`.
-/

noncomputable section

open MvPolynomial

namespace LocalizedCech

namespace WeightedModule

variable {ι : Type} [LinearOrder ι] {Γ : Type*} [CommMonoid Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ}
  {K N M : WeightedModule χ δ} {I : Finset ι}

omit [LinearOrder ι] in
/-- A map that keeps the action shifts the weights by the trivial character. -/
theorem shiftsWeights_one {f : M.carrier →ₗ[MvPolynomial ι ℂ] N.carrier}
    (hf : ∀ s m, N.action s (f m) = f (M.action s m)) : ShiftsWeights f 1 := fun s m => by
  simp [hf s m]

/-- The homology of a quotient is finite-dimensional when that of the middle term is and that of
the submodule is in the next weight. -/
theorem finiteDimensional_homology_of_shortExact
    (g : K.carrier →ₗ[MvPolynomial ι ℂ] N.carrier) (f : N.carrier →ₗ[MvPolynomial ι ℂ] M.carrier)
    (hg : Function.Injective g) (hf : Function.Surjective f)
    (hgf : LinearMap.ker f = LinearMap.range g)
    (hga : ∀ s m, N.action s (g m) = g (K.action s m))
    (hfa : ∀ s m, M.action s (f m) = f (N.action s m))
    (hgd : ∀ m, g (K.differential m) = N.differential (g m))
    (hfd : ∀ m, f (N.differential m) = M.differential (f m))
    (hsq : N.differential * N.differential = 0) {c e : Γ →* ℂˣ} (he : e * δ = c)
    (hN : FiniteDimensional ℂ (N.Homology I c)) (hK : FiniteDimensional ℂ (K.Homology I e)) :
    FiniteDimensional ℂ (M.Homology I c) := by
  classical
  obtain ⟨SN, hSN, hleN⟩ := Submodule.finite_quotient_submoduleOf_iff.1 hN
  obtain ⟨SK, hSK, hleK⟩ := Submodule.finite_quotient_submoduleOf_iff.1 hK
  let gC : K.Cochain →ₗ[ℂ] N.Cochain := (cochainMap g).restrictScalars ℂ
  let fC : N.Cochain →ₗ[ℂ] M.Cochain := (cochainMap f).restrictScalars ℂ
  have hgg : ∀ {c : Γ →* ℂˣ} {z : K.Cochain}, z ∈ K.graded I c → gC z ∈ N.graded I c := by
    intro c z hz
    exact (MulOneClass.mul_one c) ▸ (shiftsWeights_one hga).cochainMap_mem_graded hz
  have hff : ∀ {c : Γ →* ℂˣ} {z : N.Cochain}, z ∈ N.graded I c → fC z ∈ M.graded I c := by
    intro c z hz
    exact (MulOneClass.mul_one c) ▸ (shiftsWeights_one hfa).cochainMap_mem_graded hz
  have hgd' : ∀ z, gC (K.coverDifferential I z) = N.coverDifferential I (gC z) :=
    fun z => cochainMap_coverDifferential hgd I z
  have hfd' : ∀ z, fC (N.coverDifferential I z) = M.coverDifferential I (fC z) :=
    fun z => cochainMap_coverDifferential hfd I z
  have hdd : ∀ {c : Γ →* ℂˣ} {z : N.Cochain}, z ∈ N.graded I c →
      N.coverDifferential I (N.coverDifferential I z) = 0 := by
    intro c z hz
    rw [coverDifferential_coverDifferential (x := 0) (u := 0) (by rw [hsq, zero_mul]) hz.1]
    funext J
    simp [cochainMap_apply]
  let L : Submodule ℂ N.Cochain :=
    N.graded I c ⊓ LinearMap.ker (fC ∘ₗ N.coverDifferential I)
  have hd : ∀ x ∈ L, ∃ z ∈ K.cycles I e, gC z = N.coverDifferential I x := by
    intro x hx
    have hxd : N.coverDifferential I x ∈ N.graded I (e * 1) :=
      (MulOneClass.mul_one e).symm ▸ N.coverDifferential_mem_graded I (he.symm ▸ hx.1)
    obtain ⟨z, hz, hzx⟩ :=
      exists_cochainMap_eq_of_mem_ker (shiftsWeights_one hga) hg hgf hxd hx.2
    refine ⟨z, ⟨hz, cochainMap_injective hg ?_⟩, hzx⟩
    show gC (K.coverDifferential I z) = gC 0
    rw [hgd', show gC z = N.coverDifferential I x from hzx, hdd hx.1, map_zero]
  let B : Submodule ℂ N.Cochain := (K.boundaries I e).map gC
  obtain ⟨S, hS, hSL, hL⟩ := Submodule.exists_fg_le_sup_of_fg_map
    (B.mkQ ∘ₗ N.coverDifferential I) (P := L) (B := L ⊓ B.comap (N.coverDifferential I))
    (by
      have hnoeth : IsNoetherian ℂ ((SK.map gC).map B.mkQ) :=
        isNoetherian_of_fg_of_noetherian _ ((hSK.map gC).map B.mkQ)
      refine Submodule.FG.of_le ((hSK.map gC).map B.mkQ) ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hd x hx
      obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.1 (hleK hz)
      refine ⟨gC s, Submodule.mem_map_of_mem hs, (Submodule.Quotient.eq B).2 ?_⟩
      rw [← hzx, map_add, sub_add_cancel_left]
      exact neg_mem (Submodule.mem_map_of_mem hb))
    fun x hx h0 => ⟨hx, (Submodule.Quotient.mk_eq_zero B).1 h0⟩
  refine Submodule.finite_quotient_submoduleOf_iff.2
    ⟨(S ⊔ SN).map fC, (hS.sup hSN).map fC, fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := exists_cochainMap_eq_of_surjective hfa hf hy.1
  have hxL : x ∈ L := ⟨hx, show fC (N.coverDifferential I x) = 0 by
    rw [hfd', show fC x = y from hxy]; exact hy.2⟩
  obtain ⟨s, hs, r, ⟨hr, hrd⟩, rfl⟩ := Submodule.mem_sup.1 (hL hxL)
  obtain ⟨b, hb, hbr⟩ := hrd
  obtain ⟨u, hu, rfl⟩ := hb
  rw [he] at hu
  have hcyc : r - gC u ∈ N.cycles I c :=
    ⟨sub_mem hr.1 (hgg hu), show N.coverDifferential I (r - gC u) = 0 by
      rw [map_sub, ← hgd', hbr, sub_self]⟩
  obtain ⟨t, ht, b, ⟨v, hv, rfl⟩, e'⟩ := Submodule.mem_sup.1 (hleN hcyc)
  refine Submodule.mem_sup.2 ⟨fC (s + t), Submodule.mem_map_of_mem (Submodule.add_mem_sup hs ht),
    M.coverDifferential I (fC v), Submodule.mem_map_of_mem (hff hv), ?_⟩
  have hfg : fC (gC u) = 0 := by
    show cochainMap f (cochainMap g u) = 0
    funext J
    rw [cochainMap_apply, cochainMap_apply, ← LinearMap.comp_apply, ← IsLocalizedModule.map_comp']
    rw [show f ∘ₗ g = 0 from LinearMap.range_le_ker_iff.1 hgf.ge, map_zero]
    rfl
  rw [← hxy, ← hfd', show cochainMap f (s + r) = fC (s + r) from rfl, map_add, map_add,
    add_assoc, ← map_add fC t, e', map_sub, hfg, sub_zero]

/-- The homology of the middle term of a short exact sequence is finite-dimensional when those
of the submodule and of the quotient are. -/
theorem finiteDimensional_homology_of_shortExact_middle
    (g : K.carrier →ₗ[MvPolynomial ι ℂ] N.carrier) (f : N.carrier →ₗ[MvPolynomial ι ℂ] M.carrier)
    (hg : Function.Injective g) (hf : Function.Surjective f)
    (hgf : LinearMap.ker f = LinearMap.range g)
    (hga : ∀ s m, N.action s (g m) = g (K.action s m))
    (hfa : ∀ s m, M.action s (f m) = f (N.action s m))
    (hgd : ∀ m, g (K.differential m) = N.differential (g m))
    (hfd : ∀ m, f (N.differential m) = M.differential (f m))
    (hsq : N.differential * N.differential = 0) {c : Γ →* ℂˣ}
    (hK : FiniteDimensional ℂ (K.Homology I c)) (hM : FiniteDimensional ℂ (M.Homology I c)) :
    FiniteDimensional ℂ (N.Homology I c) := by
  classical
  obtain ⟨SM, hSM, hleM⟩ := Submodule.finite_quotient_submoduleOf_iff.1 hM
  obtain ⟨SK, hSK, hleK⟩ := Submodule.finite_quotient_submoduleOf_iff.1 hK
  let gC : K.Cochain →ₗ[ℂ] N.Cochain := (cochainMap g).restrictScalars ℂ
  let fC : N.Cochain →ₗ[ℂ] M.Cochain := (cochainMap f).restrictScalars ℂ
  have hgg : ∀ {c : Γ →* ℂˣ} {z : K.Cochain}, z ∈ K.graded I c → gC z ∈ N.graded I c := by
    intro c z hz
    exact (MulOneClass.mul_one c) ▸ (shiftsWeights_one hga).cochainMap_mem_graded hz
  have hgd' : ∀ z, gC (K.coverDifferential I z) = N.coverDifferential I (gC z) :=
    fun z => cochainMap_coverDifferential hgd I z
  have hfd' : ∀ z, fC (N.coverDifferential I z) = M.coverDifferential I (fC z) :=
    fun z => cochainMap_coverDifferential hfd I z
  have hdd : ∀ {c : Γ →* ℂˣ} {z : N.Cochain}, z ∈ N.graded I c →
      N.coverDifferential I (N.coverDifferential I z) = 0 := by
    intro c z hz
    rw [coverDifferential_coverDifferential (x := 0) (u := 0) (by rw [hsq, zero_mul]) hz.1]
    funext J
    simp [cochainMap_apply]
  let Z := N.cycles I c
  obtain ⟨S, hS, -, hle⟩ := Submodule.exists_fg_le_sup_of_fg_map
    ((M.boundaries I c).mkQ ∘ₗ fC) (P := Z) (B := Z ⊓ (M.boundaries I c).comap fC)
    (by
      have hnoeth : IsNoetherian ℂ (SM.map (M.boundaries I c).mkQ) :=
        isNoetherian_of_fg_of_noetherian _ (hSM.map _)
      refine Submodule.FG.of_le (hSM.map (M.boundaries I c).mkQ) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hcyc : fC x ∈ M.cycles I c :=
        ⟨(MulOneClass.mul_one c) ▸ (shiftsWeights_one hfa).cochainMap_mem_graded hx.1,
          show M.coverDifferential I (fC x) = 0 by
            rw [← hfd', show N.coverDifferential I x = 0 from hx.2, map_zero]⟩
      obtain ⟨s, hs, b, hb, e⟩ := Submodule.mem_sup.1 (hleM hcyc)
      refine ⟨s, hs, (Submodule.Quotient.eq _).2 ?_⟩
      rw [← e, sub_add_cancel_left]
      exact neg_mem hb)
    fun x hx h0 => ⟨hx, (Submodule.Quotient.mk_eq_zero (M.boundaries I c)).1 h0⟩
  refine Submodule.finite_quotient_submoduleOf_iff.2
    ⟨S ⊔ SK.map gC, hS.sup (hSK.map gC), hle.trans (sup_le (le_sup_of_le_left le_sup_left) ?_)⟩
  rintro x ⟨hx, hxb⟩
  obtain ⟨y, hy, hyx⟩ := hxb
  obtain ⟨u, hu, rfl⟩ := exists_cochainMap_eq_of_surjective hfa hf hy
  have hxu : x - N.coverDifferential I u ∈ N.graded I (c * 1) :=
    (MulOneClass.mul_one c).symm ▸ sub_mem hx.1 (N.coverDifferential_mem_graded I hu)
  obtain ⟨z, hz, hzx⟩ := exists_cochainMap_eq_of_mem_ker (shiftsWeights_one hga) hg hgf hxu
    (show fC (x - N.coverDifferential I u) = 0 by
      rw [map_sub, hfd', show M.coverDifferential I (fC u) = fC x from hyx, sub_self])
  have hzc : z ∈ K.cycles I c := ⟨hz, cochainMap_injective hg (by
    show gC (K.coverDifferential I z) = gC 0
    rw [hgd', show gC z = x - N.coverDifferential I u from hzx, map_sub,
      show N.coverDifferential I x = 0 from hx.2, hdd hu, sub_self, map_zero])⟩
  obtain ⟨s, hs, b, hb, e⟩ := Submodule.mem_sup.1 (hleK hzc)
  obtain ⟨v, hv, rfl⟩ := hb
  refine Submodule.mem_sup.2 ⟨gC s, Submodule.mem_sup_right (Submodule.mem_map_of_mem hs),
    N.coverDifferential I (u + gC v), Submodule.mem_map_of_mem (add_mem hu (hgg hv)), ?_⟩
  rw [map_add, ← hgd', add_left_comm, ← map_add, e, show gC z = x - N.coverDifferential I u from hzx,
    add_sub_cancel]

/-- **Descending induction.**  If each module of a class is a quotient of one with
finite-dimensional homology in all weights by one of the class, the homology of the class in a
weight is finite-dimensional as soon as it is `k` steps later. -/
theorem finiteDimensional_homology_of_resolutions (P : WeightedModule χ δ → Prop)
    (hP : ∀ M, P M → ∃ (K N : WeightedModule χ δ)
      (g : K.carrier →ₗ[MvPolynomial ι ℂ] N.carrier)
      (f : N.carrier →ₗ[MvPolynomial ι ℂ] M.carrier),
      P K ∧ Function.Injective g ∧ Function.Surjective f ∧
        LinearMap.ker f = LinearMap.range g ∧
        (∀ s m, N.action s (g m) = g (K.action s m)) ∧
        (∀ s m, M.action s (f m) = f (N.action s m)) ∧
        (∀ m, g (K.differential m) = N.differential (g m)) ∧
        (∀ m, f (N.differential m) = M.differential (f m)) ∧
        N.differential * N.differential = 0 ∧
        ∀ c, FiniteDimensional ℂ (N.Homology I c))
    (k : ℕ) {c : Γ →* ℂˣ}
    (hk : ∀ M, P M → ∀ e, e * δ ^ k = c → FiniteDimensional ℂ (M.Homology I e))
    (M : WeightedModule χ δ) (hM : P M) : FiniteDimensional ℂ (M.Homology I c) := by
  induction k generalizing M c with
  | zero => exact hk M hM c (MonoidHom.ext fun s => by simp)
  | succ k ih =>
    obtain ⟨K, N, g, f, hK, hg, hf, hgf, hga, hfa, hgd, hfd, hsq, hN⟩ := hP M hM
    have he : c * δ⁻¹ * δ = c := inv_mul_cancel_right c δ
    exact finiteDimensional_homology_of_shortExact g f hg hf hgf hga hfa hgd hfd hsq he (hN c)
      (ih (fun M' hM' e hee => hk M' hM' e (by
        conv_rhs => rw [← he, ← hee]
        exact MonoidHom.ext fun s => by simp [pow_succ, mul_assoc])) K hK)

end WeightedModule

end LocalizedCech
