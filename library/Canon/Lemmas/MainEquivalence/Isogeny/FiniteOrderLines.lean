import Canon.Lemmas.MainEquivalence.Reduced.LineDegree

/-!
# Sums of lines of finite order

A torsor on a curve and a faithful sum of characters of finite order give a sum of lines of finite
order. Their degrees vanish, so the first cohomology of their twists by a large multiple of a point
vanishes.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.surjective_cech_of_pow_eq_one`: the first cohomology.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_surjective_cech_of_pow_eq_one`: one twist for all.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra RightComodule TensorProduct

namespace HopfAlgebra.AffineTorsor

variable {k H B F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [Field F] [Algebra k F] {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
  (hd : ∀ i j, i ≠ j → c i j = 0) {N : ℕ} (hN : ∀ i, c i i ^ (N + 1) = 1)

include hd

/-- The entries of a section for a diagonal comatrix. -/
theorem mem_rows_iff_of_diagonal {P : AffineTorsor k H B} {v : Fin n → P} :
    v ∈ P.rows c ↔ ∀ i, P.coaction.coact (v i) = v i ⊗ₜ c i i := by
  refine (IsAlgebraCoaction.mem_equivariantRows _ _).trans (forall_congr' fun i ↦ ?_)
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hd j i hj, tmul_zero]) (by simp)]

/-- The sections of one line. -/
theorem single_mem_rows {P : AffineTorsor k H B} {v : Fin n → P} (hv : v ∈ P.rows c) (i : Fin n) :
    Pi.single i (v i) ∈ P.rows c := by
  refine (mem_rows_iff_of_diagonal hd).2 fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same, (mem_rows_iff_of_diagonal hd).1 hv]
  · rw [Pi.single_eq_of_ne hj, map_zero, zero_tmul]

include hN

/-- For lines of finite order products of sections are functions on the base. -/
theorem exists_algebraMap_eq_mul_pow {P : AffineTorsor k H B} {v w : Fin n → P} (hv : v ∈ P.rows c)
    (hw : w ∈ P.rows c) (i : Fin n) : ∃ b, algebraMap B P b = w i * v i ^ N :=
  P.isTorsor.mem_range_algebraMap <| mem_invariants.2 <| by
    have h := map_mul P.isAlgebraCoaction.algHom (w i) (v i ^ N)
    rw [map_pow, IsAlgebraCoaction.algHom_apply, IsAlgebraCoaction.algHom_apply,
      IsAlgebraCoaction.algHom_apply, (mem_rows_iff_of_diagonal hd).1 hv i,
      (mem_rows_iff_of_diagonal hd).1 hw i, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul, ← pow_succ', hN] at h
    exact h

include hc in
/-- The powers of the sections of a line of finite order generate the base. -/
theorem span_pow_eq_top (P : AffineTorsor k H B) (i : Fin n) :
    Ideal.span {b : B | ∃ v ∈ P.rows c, algebraMap B P b = v i ^ (N + 1)} = ⊤ := by
  have h (t) : P.isTorsor.rowsMap c t i ∈ Ideal.span {a : P | ∃ v ∈ P.rows c, v i = a} := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' h h' => exact map_add (P.isTorsor.rowsMap c) t t' ▸ add_mem h h'
    | tmul a v => exact Ideal.mul_mem_left _ a (Ideal.subset_span ⟨v, v.2, rfl⟩)
  obtain ⟨t, ht⟩ := (P.isTorsor.bijective_rowsMap hc).2 (Pi.single i 1)
  have h₁ := Ideal.span_pow_eq_top _ ((Ideal.eq_top_iff_one _).2 (by simpa [ht] using h t)) (N + 1)
  have := P.isTorsor.faithfullyFlat
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := P.A) (Ideal.span _),
    Ideal.comap_eq_top_iff, eq_top_iff, ← h₁, Ideal.span_le]
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  obtain ⟨b, hb⟩ := exists_algebraMap_eq_mul_pow hd hN hv hv i
  rw [← pow_succ'] at hb
  change v i ^ (N + 1) ∈ _
  rw [← hb]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨v, hv, hb⟩)

include hc in
/-- Some section of a line of finite order has a unit as its power at a given place. -/
theorem exists_pow_eq_unit (P : AffineTorsor k H B) {χ : B →ₐ[k] F} {x : Place k F}
    (hx : ∀ b, χ b ∈ x.ring) (i : Fin n) : ∃ v ∈ P.rows c, ∃ b,
      algebraMap B P b = v i ^ (N + 1) ∧ χ b ≠ 0 ∧ ord x (χ b) = 0 := by
  let φ : B →+* x.ring := χ.toRingHom.codRestrict x.ring.toSubring hx
  have h : ¬ Ideal.span {b : B | ∃ v ∈ P.rows c, algebraMap B P b = v i ^ (N + 1)} ≤
      (IsLocalRing.maximalIdeal x.ring).comap φ := fun h ↦ by
    rw [span_pow_eq_top hc hd hN, top_le_iff] at h
    exact Ideal.comap_ne_top φ (IsLocalRing.maximalIdeal.isMaximal _).ne_top h
  obtain ⟨b, ⟨v, hv, hb⟩, hu⟩ := Set.not_subset.1 fun h' ↦ h (Ideal.span_le.2 h')
  obtain ⟨g, hg⟩ := (IsLocalRing.notMem_maximalIdeal.1 hu).exists_right_inv
  have hg' : χ b * g = 1 := congrArg Subtype.val hg
  have h₀ : χ b ≠ 0 := left_ne_zero_of_mul_eq_one hg'
  have h₁ : (g : F) ≠ 0 := right_ne_zero_of_mul_eq_one hg'
  have h₂ := ord_mul x h₀ h₁
  rw [hg', ord_one] at h₂
  have h₃ := (mem_ring_iff x h₀).1 (hx b)
  have h₄ := (mem_ring_iff x h₁).1 g.2
  exact ⟨v, hv, b, hb, h₀, by omega⟩

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra.AffineTorsor

variable {k H B F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [Field F] [Algebra k F] {C : TwoChartCurve k} (T : TwoChartTorsor H C k)
  {ψ : k ⊗[k] C.A →ₐ[k] F} {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
  (hd : ∀ i j, i ≠ j → c i j = 0) {N : ℕ} (hN : ∀ i, c i i ^ (N + 1) = 1)

include hc hd hN

/-- The lattice of a sum of lines of finite order is generated by sections whose powers are
units. -/
theorem exists_mem_generatedLattice_iff {P : AffineTorsor k H B} {χ : B →ₐ[k] F}
    (h : AffineTorsor.Hom χ P (T.generic ψ)) {x : Place k F} (hx : ∀ b, χ b ∈ x.ring) :
    ∃ u : T.Fibre ψ c, (∀ i, ∃ t ≠ 0, ord x t = 0 ∧
        algebraMap F (T.generic ψ) t = u.1 i ^ (N + 1)) ∧
      ∀ v : T.Fibre ψ c, v ∈ generatedLattice (V := T.Fibre ψ c) h.mapRows x ↔
        ∀ i, ∃ f ∈ x.ring, v.1 i = f • u.1 i := by
  choose v hv b hb hb₀ hb₁ using exists_pow_eq_unit hc hd hN P hx
  let u (i : Fin n) : T.generic ψ := h.toAlgHom (v i i)
  have hinv (i) : (χ (b i))⁻¹ ∈ x.ring :=
    (mem_ring_iff x (inv_ne_zero (hb₀ i))).2 (by rw [ord_inv, hb₁, neg_zero])
  have hpow (i) : algebraMap F (T.generic ψ) (χ (b i)) = u i ^ (N + 1) :=
    (h.map_algebraMap _).symm.trans ((congrArg h.toAlgHom (hb i)).trans (map_pow _ _ _))
  refine ⟨⟨u, (mem_rows_iff_of_diagonal hd).2 fun i ↦
    (mem_rows_iff_of_diagonal hd).1 (h.comp_mem_rows (hv i)) i⟩,
    fun i ↦ ⟨χ (b i), hb₀ i, hb₁ i, hpow i⟩, fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
  · change ∀ i, ∃ f ∈ x.ring, w.1 i = f • u i
    induction hw using Submodule.span_induction with
    | zero => exact fun i ↦ ⟨0, zero_mem _, (zero_smul F _).symm⟩
    | add w w' _ _ hw hw' =>
      intro i
      obtain ⟨f, hf, h₁⟩ := hw i
      obtain ⟨f', hf', h₂⟩ := hw' i
      exact ⟨f + f', add_mem hf hf', (congrArg₂ (· + ·) h₁ h₂).trans (add_smul _ _ _).symm⟩
    | smul r w _ hw =>
      intro i
      obtain ⟨f, hf, h₁⟩ := hw i
      exact ⟨algebraMap k F r * f, mul_mem (x.algebraMap_mem r) hf,
        (congrArg (algebraMap k F r • ·) h₁).trans (smul_smul _ _ _)⟩
    | mem w hw =>
      obtain ⟨f, hf, w, rfl⟩ := hw
      intro i
      obtain ⟨b', hb'⟩ := exists_algebraMap_eq_mul_pow hd hN (hv i) w.2 i
      have h₁ : χ (b i) • h.toAlgHom (w.1 i) = χ b' • u i := by
        rw [Algebra.smul_def, Algebra.smul_def, hpow, ← h.map_algebraMap, hb', map_mul, map_pow]
        ring
      refine ⟨f * ((χ (b i))⁻¹ * χ b'), mul_mem hf (mul_mem (hinv i) (hx b')), ?_⟩
      rw [mul_smul, mul_smul, ← h₁, inv_smul_smul₀ (hb₀ i)]
      rfl
  · choose f hf h₁ using hw
    have h₂ : w = ∑ i, f i • (h.mapRows ⟨_, single_mem_rows hd (hv i) i⟩ : T.Fibre ψ c) := by
      refine Subtype.ext (funext fun j ↦ (h₁ j).trans ?_)
      refine Eq.trans ?_ (congrFun (Submodule.coe_sum ((T.generic ψ).rows c) _ _) j).symm
      rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hi ↦ ?_) (by simp)]
      · exact congrArg (f j • h.toAlgHom ·) (Pi.single_eq_same (M := fun _ ↦ P.A) j (v j j)).symm
      · refine (congrArg (f i • h.toAlgHom ·) (Pi.single_eq_of_ne (M := fun _ ↦ P.A)
          hi.symm (v i i))).trans ?_
        rw [map_zero, smul_zero]
    rw [h₂]
    exact sum_mem fun i _ ↦ smul_mem_generatedLattice _ (hf i) _

variable [IsAlgClosed k] (hψ : TwoChartCurve.IsFunctionField ψ)

include hψ

/-- The lattices of a sum of lines of finite order. -/
theorem exists_mem_lattice_iff (x : Place k F) :
    ∃ u : T.Fibre ψ c, (∀ i, ∃ t ≠ 0, ord x t = 0 ∧
        algebraMap F (T.generic ψ) t = u.1 i ^ (N + 1)) ∧
      ∀ v : T.Fibre ψ c, v ∈ T.lattice ψ c x ↔ ∀ i, ∃ f ∈ x.ring, v.1 i = f • u.1 i := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  rcases x.ring.mem_or_inv_mem (ψ (C.coord k)) with hx | hx
  · rw [T.lattice_eq₀ hx]
    exact T.exists_mem_generatedLattice_iff hc hd hN (T.genericHom₀ ψ)
      fun b ↦ (hψ.mem_range_iff₀ _).1 ⟨b, rfl⟩ x hx
  · rw [T.lattice_eq₁ hψ hc hx]
    exact T.exists_mem_generatedLattice_iff hc hd hN (T.genericHom₁ ψ)
      fun b ↦ (hψ.mem_range_iff₁ _).1 ⟨b, rfl⟩ x hx

/-- **Sums of lines of finite order have no first cohomology** in twists of large degree. -/
theorem surjective_cech_of_pow_eq_one [CharZero k] [IsCurveField k F] {m : ℤ}
    (hm : 2 * (genus k F : ℤ) - 2 < m * degree (poleDivisor (k := k) (ψ (C.coord k)))) :
    Function.Surjective (T.cech c m) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨hP₀, hP₁, -⟩ := poleDivisor_spec (k := k) hψ.transcendental
  choose u h hu using T.exists_mem_lattice_iff hc hd hN hψ
  choose t ht₀ ht₁ ht using h
  -- the sections at one place are coordinates
  obtain ⟨x₀, -⟩ := exists_notMem_ring (k := k) hψ.transcendental
  let e := u x₀
  have he (i) : e.1 i ≠ 0 := fun h ↦ by
    have h₁ := ht x₀ i
    rw [show (u x₀).1 i = 0 from h, zero_pow N.succ_ne_zero] at h₁
    exact ht₀ x₀ i (injective_algebraMap (T.generic ψ) (h₁.trans (map_zero _).symm))
  have hs (w : T.Fibre ψ c) (i) : ∃ s : F, w.1 i = s • e.1 i := by
    obtain ⟨b, hb⟩ := exists_algebraMap_eq_mul_pow hd hN e.2 w.2 i
    refine ⟨(t x₀ i)⁻¹ * b, ?_⟩
    rw [mul_smul, eq_inv_smul_iff₀ (ht₀ x₀ i), Algebra.smul_def, Algebra.smul_def, ht, hb]
    ring
  let φ : (Fin n → F) →ₗ[F] T.Fibre ψ c :=
    { toFun a := ⟨fun i ↦ a i • e.1 i, (mem_rows_iff_of_diagonal hd).2 fun i ↦
        (((T.generic ψ).isAlgebraCoaction.relAlgHom
          (T.generic ψ).isTorsor.isInvariantOver).toLinearMap.map_smul (a i) (e.1 i)).trans
          (congrArg (a i • ·) ((mem_rows_iff_of_diagonal hd).1 e.2 i))⟩
      map_add' a a' := Subtype.ext (funext fun i ↦ add_smul _ _ _)
      map_smul' r a := Subtype.ext (funext fun i ↦ mul_smul _ _ _) }
  have hφ : Function.Bijective φ := by
    refine ⟨fun a a' h ↦ funext fun i ↦
      smul_left_injective F (he i) (congrFun (congrArg Subtype.val h) i), fun w ↦ ?_⟩
    choose a ha using hs w
    exact ⟨a, Subtype.ext (funext fun i ↦ (ha i).symm)⟩
  let E : T.Fibre ψ c ≃ₗ[F] Fin n → F := (LinearEquiv.ofBijective φ hφ).symm
  choose s hs using fun x ↦ hs (u x)
  -- the orders of the generators in these coordinates
  have hst (x) (i) : t x i = s x i ^ (N + 1) * t x₀ i := by
    refine injective_algebraMap (T.generic ψ) ?_
    rw [ht, hs, smul_pow, map_mul, ht, Algebra.smul_def]
  have hs₀ (x) (i) : s x i ≠ 0 := fun h ↦
    ht₀ x i (by rw [hst, h, zero_pow N.succ_ne_zero, zero_mul])
  have hord (x) (i) : ((N : ℤ) + 1) * -ord x (s x i) = ord x (t x₀ i) := by
    have h := ht₁ x i
    rw [hst, ord_mul x (pow_ne_zero _ (hs₀ x i)) (ht₀ x₀ i), ord_pow] at h
    push_cast at h
    linarith
  have hfin (i) : (Function.support fun x ↦ -ord x (s x i)).Finite :=
    (finite_setOf_ord_ne_zero (k := k) (t x₀ i)).subset fun x hx h ↦ hx
      ((mul_eq_zero.1 ((hord x i).trans h)).resolve_left (by positivity))
  have hdeg (i) : ∑ᶠ x, -ord x (s x i) = 0 := by
    have h := mul_finsum (fun x ↦ -ord x (s x i)) ((N : ℤ) + 1)
    rw [finsum_congr (hord · i), finsum_ord_eq_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (by positivity)
  let P := m • poleDivisor (k := k) (ψ (C.coord k))
  have H : IsTriangular (twist (T.lattice ψ c) P) E 0 1
      fun i ↦ P + .ofSupportFinite _ (hfin i) := by
    refine ⟨fun x v ↦ ?_, fun _ _ _ _ ↦ rfl⟩
    obtain ⟨a, rfl⟩ := hφ.2 v
    have h₁ (f : F) : f • φ a ∈ T.lattice ψ c x ↔ ∀ j, f * (a j * (s x j)⁻¹) ∈ x.ring := by
      refine (hu x _).trans (forall_congr' fun j ↦ ⟨fun ⟨g, hg, h⟩ ↦ ?_, fun h ↦ ⟨_, h, ?_⟩⟩)
      · have h' : (f * a j) • e.1 j = (g * s x j) • e.1 j := by
          rw [mul_smul, mul_smul, ← hs]
          exact h
        rwa [← mul_assoc, smul_left_injective F (he j) h', mul_inv_cancel_right₀ (hs₀ x j)]
      · rw [hs, smul_smul, ← mul_assoc, inv_mul_cancel_right₀ (hs₀ x j), mul_smul]
        rfl
    have h₂ (j) : a j * (s x j)⁻¹ ∈ ordGE x (-P x) ↔
        a j ∈ divisorLattice (P + .ofSupportFinite _ (hfin j)) x := by
      rw [mul_mem_ordGE_iff (inv_ne_zero (hs₀ x j)), ord_inv, ← neg_add']
      rfl
    have h₃ : E (φ a) = a := (LinearEquiv.ofBijective φ hφ).symm_apply_apply a
    rw [h₃, Pi.one_apply, Matrix.vecMul_one]
    exact ⟨fun h j ↦ (h₂ j).1 (mem_ordGE_neg_iff.2 fun f hf ↦ (h₁ f).1 (h f hf) j),
      fun h f hf ↦ (h₁ f).2 fun j ↦ mem_ordGE_neg_iff.1 ((h₂ j).2 (h j)) f hf⟩
  exact (T.surjective_cech_iff hψ hc hP₀ hP₁ m).2 (H.subsingleton_H1
    ((T.isLatticeFamily_lattice hψ hc).twist _) fun i ↦ by
      rwa [degree_zsmul_add_ofSupportFinite, hdeg, add_zero])

omit hψ T in
include hc hd hN in
/-- One twist removes the first cohomology of all sums of lines of finite order. -/
theorem exists_surjective_cech_of_pow_eq_one [CharZero k] :
    ∃ m : ℤ, ∀ T : TwoChartTorsor H C k, Function.Surjective (T.cech c m) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have := C.isDomain (K := k)
  let F := FractionRing (k ⊗[k] C.A)
  let ψ : k ⊗[k] C.A →ₐ[k] F := IsScalarTower.toAlgHom k (k ⊗[k] C.A) F
  have hψ : TwoChartCurve.IsFunctionField ψ := C.isFunctionField_fractionRing
  have := hψ.isCurveField
  have h := (poleDivisor_spec (k := k) hψ.transcendental).2.2
  exact ⟨2 * genus k F, fun T ↦ T.surjective_cech_of_pow_eq_one hc hd hN hψ (by nlinarith)⟩

end ClassicalLanglands.BunG.TwoChartTorsor

end
