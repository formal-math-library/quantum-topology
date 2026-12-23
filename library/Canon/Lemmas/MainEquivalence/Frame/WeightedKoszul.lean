import Canon.Lemmas.MainEquivalence.Frame.CharacteristicPrimes
import Canon.Lemmas.MainEquivalence.Frame.WeightedFinite

/-!
# The Koszul complex of weighted coordinates

Let the eigenvectors of the Euler operator of weighted coordinates span a module, and let the
symbols of the operators of these coordinates vanish on its characteristic variety only where those
of their partners do. Then the Koszul complex of the operators is exact below the top, and its top
cohomology is not zero if the characteristic variety has such points.
-/

noncomputable section

open Module MvPolynomial

universe u v w

namespace DifferentialFrame.WeightedCoordinates

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates A)
  {M : Type*} [AddCommGroup M] [Module A M] [Module D M] [IsScalarTower A D M]
  [Algebra ℚ A] [Module ℚ M] [IsNoetherianRing R]

/-- The symbols of the operators vanish on the characteristic variety of a module only where those
of their partners do. -/
def IsTransverse (M : Type*) [AddCommGroup M] [Module D M] : Prop :=
  ∀ P ∈ Φ.characteristicPrimes M, (∀ i, W.symbol i ∈ P.asIdeal) →
    ∀ i, W.partnerSymbol i ∈ P.asIdeal

variable {W}

omit [Module A M] [IsScalarTower A D M] [Algebra ℚ A] [Module ℚ M] in
theorem IsTransverse.mem_radical (hM : W.IsTransverse M) {G : Φ.Filtration M} (hG : G.IsGood)
    (i : Fin n) : W.partnerSymbol i ∈
      (Ideal.span (Set.range W.symbol) ⊔ Module.annihilator _ G.Gr).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hP, hP'⟩
  have h1 : (⟨P, hP'⟩ : PrimeSpectrum _) ∈ Φ.characteristicPrimes M := by
    rw [hG.characteristicPrimes_eq]
    exact le_sup_right.trans hP
  exact hM _ h1 (fun j => hP (Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩))) i

section Finite

variable [Module.Finite D M] (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤)
include hE

/-- **Symbols for the operators.** They are linear over the constants. In low degrees cocycles are
coboundaries of cochains of the same degree, and in high degrees the symbols of the operators
generate all symbols if the characteristic variety is transverse. -/
theorem exists_isSymbol : ∃ (G : Φ.Filtration M) (K : ℤ → AddSubgroup M) (𝒢 : ℤ → AddSubgroup G.Gr)
    (σ : ℤ → M → G.Gr), G.IsGood ∧
      Koszul.IsSymbol (fun i => W.toEnd M i) W.drop W.symbol K 𝒢 σ ∧
      (∀ (a : A) (m : ℤ), ∀ v ∈ K m, a • v ∈ K m ∧
        σ m (a • v) = algebraMap A (MvPolynomial (Fin n) R) a • σ m v) ∧
      (∃ q, ∀ m ≤ q, ∀ a : Finset (Fin n) → M, (∀ t, a t ∈ K (Koszul.shift W.drop m t)) →
        Koszul.deriv (W.toEnd M) a = 0 → ∃ c, (∀ t, c t ∈ K (Koszul.shift W.drop m t)) ∧
          Koszul.deriv (W.toEnd M) c = a) ∧
      (W.IsTransverse M → ∃ b, ∀ m > b, ∀ a ∈ K m, σ m a ∈ W.symbolSpan G) := by
  obtain ⟨G, π, hG, h⟩ := W.exists_isWeightProjection hE
  obtain ⟨σ, hσ⟩ := h.exists_symbolMap
  obtain ⟨q, hq⟩ := h.exists_lower_mem_range hG
  refine ⟨G, degreeLE G π, h.piece, σ, hG, h.isSymbol hσ, fun a m v hv => ?_,
    ⟨q, fun m hm => h.exists_deriv_eq_of_shift (hq m hm)⟩, fun hM => ?_⟩
  · rw [← algebraMap_smul D a v]
    exact ⟨h.algebraMap_smul_mem a hv, h.symbol_algebraMap_smul hσ a hv⟩
  · obtain ⟨b, hb⟩ := h.exists_forall_mem_symbolSpan hG (hM.mem_radical hG)
    exact ⟨b, fun m hm a ha => hb m hm _ (h.symbol_mem_piece hσ ha)⟩

variable (hM : W.IsTransverse M)
include hM

theorem exists_deriv_eq_of_finite {w : Finset (Fin n) → M} (hw : Koszul.deriv (W.toEnd M) w = 0)
    (h0 : w Finset.univ = 0) : ∃ c, Koszul.deriv (W.toEnd M) c = w := by
  obtain ⟨G, K, 𝒢, σ, hG, h, -, ⟨q, hq⟩, hb⟩ := exists_isSymbol hE
  obtain ⟨b, hb⟩ := hb hM
  replace hq := fun a ha h0 => (hq q le_rfl a ha h0).imp fun _ => And.right
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  refine h.exists_deriv_eq (W.commute_toEnd M)
    (v := fun i => DistribSMul.toAddMonoidHom M (W.partner i)) (fun i j a => ?_) hb hq hw h0
  change W.operator i • W.partner j • a = W.partner j • W.operator i • a + _
  rw [← mul_smul, W.operator_mul_partner, add_smul, mul_smul]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

/-- The top cohomology vanishes if and only if the symbols have no common zeros. -/
theorem exists_sum_eq_iff_of_finite : (∀ v : M, ∃ c : Fin n → M, ∑ i, W.operator i • c i = v) ↔
    ∀ P ∈ Φ.characteristicPrimes M, ∃ i, W.symbol i ∉ P.asIdeal := by
  obtain ⟨G, K, 𝒢, σ, hG, h, -, ⟨q, hq⟩, hb⟩ := exists_isSymbol hE
  obtain ⟨b, hb⟩ := hb hM
  replace hq := fun a ha h0 => (hq q le_rfl a ha h0).imp fun _ => And.right
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  rw [hG.characteristicPrimes_eq]
  constructor
  · intro hv P hP
    by_contra! hP'
    obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span (Set.range W.symbol)) (⊤ : Submodule (MvPolynomial (Fin n) R) G.Gr)
      Module.Finite.fg_top (h.smul_top_eq (W.commute_toEnd M) hb hv).ge
    refine P.isPrime.one_notMem ?_
    have h1 := sub_mem (hP (Module.mem_annihilator.2 fun y => hr' y trivial))
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hP' i) hr)
    rwa [sub_sub_cancel] at h1
  · intro hP v
    have h1 : Ideal.span (Set.range W.symbol) ⊔ Module.annihilator _ G.Gr = ⊤ := by
      by_contra h1
      obtain ⟨P, hP1, hP2⟩ := Ideal.exists_le_maximal _ h1
      obtain ⟨i, hi⟩ := hP ⟨P, hP1.isPrime⟩ (le_sup_right.trans hP2)
      exact hi (hP2 (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)))
    have h2 : W.symbolSpan G = ⊤ := by
      refine eq_top_iff.2 fun y _ => ?_
      obtain ⟨j, hj, a, ha, hja⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h1)
      rw [← one_smul (MvPolynomial (Fin n) R) y, ← hja, add_smul, Module.mem_annihilator.1 ha,
        add_zero]
      exact Submodule.smul_mem_smul hj Submodule.mem_top
    obtain ⟨c, hc⟩ := h.exists_deriv_eq_of_smul_top_eq (W.commute_toEnd M) h2 hq
      (Koszul.deriv_single_univ _ v)
    refine ⟨fun i => CochainComplex.koszulSign Finset.univ i • c (Finset.univ.erase i), ?_⟩
    have h3 := congrFun hc Finset.univ
    rw [Pi.single_eq_same, Koszul.deriv_apply] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun i _ => map_zsmul (W.toEnd M i) _ _

end Finite

/-! ### Submodules and quotients -/

section Submodule

variable (N : Submodule D M)

omit [Module A M] [IsScalarTower A D M] [IsNoetherianRing R] in
theorem iSup_eigenspace_submodule [Module ℚ N] (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) :
    ⨆ μ, (W.eulerEnd N).eigenspace μ = ⊤ := by
  let N' : Submodule ℚ M :=
    { toAddSubmonoid := N.toAddSubmonoid
      smul_mem' := fun q m hm => by
        rw [← algebraMap_algebraMap_smul (A := A) (D := D)]
        exact N.smul_mem _ hm }
  refine eq_top_iff.2 fun v _ => ?_
  have h1 : ∃ hv : (v : M) ∈ N, (⟨v, hv⟩ : N) ∈ ⨆ μ, (W.eulerEnd N).eigenspace μ := by
    refine Submodule.iSup_induction _
      (motive := fun x => ∃ hx : x ∈ N, (⟨x, hx⟩ : N) ∈ ⨆ μ, (W.eulerEnd N).eigenspace μ)
      (Module.End.iSup_eigenspace_inf (N := N') hE (fun v hv => N.smul_mem _ hv) v.2)
      (fun μ x hx => ⟨hx.2, Submodule.mem_iSup_of_mem μ ?_⟩) ⟨N.zero_mem, zero_mem _⟩ ?_
    · rw [mem_eigenspace]
      refine Subtype.ext ((W.mem_eigenspace.1 hx.1).trans ?_)
      exact (map_rat_smul N.subtype.toAddMonoidHom μ ⟨x, hx.2⟩).symm
    · rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      exact ⟨N.add_mem hx hy, add_mem hx' hy'⟩
  exact h1.2

omit [Module A M] [IsScalarTower A D M] [Algebra ℚ A] [IsNoetherianRing R] in
theorem iSup_eigenspace_quotient [Module ℚ (M ⧸ N)] (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) :
    ⨆ μ, (W.eulerEnd (M ⧸ N)).eigenspace μ = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨x, rfl⟩ := N.mkQ_surjective y
  refine Submodule.iSup_induction _
    (motive := fun x => N.mkQ x ∈ ⨆ μ, (W.eulerEnd (M ⧸ N)).eigenspace μ)
    (hE ▸ Submodule.mem_top : x ∈ ⨆ μ, (W.eulerEnd M).eigenspace μ)
    (fun μ x hx => Submodule.mem_iSup_of_mem μ ?_) (by rw [map_zero]; exact zero_mem _)
    fun x y hx hy => by rw [map_add]; exact add_mem hx hy
  rw [mem_eigenspace, ← map_smul, W.mem_eigenspace.1 hx]
  exact map_rat_smul N.mkQ.toAddMonoidHom μ x

end Submodule

omit [IsNoetherianRing R] [Algebra ℚ A] [Module ℚ M] in
/-- The differential commutes with linear maps. -/
theorem deriv_comp {N : Type*} [AddCommGroup N] [Module A N] [Module D N] [IsScalarTower A D N]
    (f : N →ₗ[D] M) (a : Finset (Fin n) → N) :
    Koszul.deriv (W.toEnd M) (fun t => f (a t)) = fun t => f (Koszul.deriv (W.toEnd N) a t) := by
  funext t
  rw [Koszul.deriv_apply, Koszul.deriv_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  exact congrArg _ (map_smul f (W.operator i) _).symm

omit [Module A M] [IsScalarTower A D M] [Algebra ℚ A] [Module ℚ M] in
theorem IsTransverse.of_injective (hM : W.IsTransverse M) {N : Type*} [AddCommGroup N] [Module D N]
    (f : N →ₗ[D] M) (hf : Function.Injective f) : W.IsTransverse N :=
  fun P hP => hM P (characteristicPrimes_subset_of_injective f hf hP)

omit [Module A M] [IsScalarTower A D M] [Algebra ℚ A] [Module ℚ M] [IsNoetherianRing R] in
theorem IsTransverse.of_surjective (hM : W.IsTransverse M) {N : Type*} [AddCommGroup N] [Module D N]
    (f : M →ₗ[D] N) (hf : Function.Surjective f) : W.IsTransverse N :=
  fun P hP => hM P (characteristicPrimes_subset_of_surjective f hf hP)

/-- **The Koszul complex is exact below the top.** -/
theorem exists_deriv_eq (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) (hM : W.IsTransverse M)
    {w : Finset (Fin n) → M} (hw : Koszul.deriv (W.toEnd M) w = 0) (h0 : w Finset.univ = 0) :
    ∃ c, Koszul.deriv (W.toEnd M) c = w := by
  let N := Submodule.span D (Set.range w)
  have : Module.Finite D N := Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range w))
  let _ : Module ℚ N := Module.compHom N ((algebraMap A D).comp (algebraMap ℚ A))
  let a (t : Finset (Fin n)) : N := ⟨w t, Submodule.subset_span ⟨t, rfl⟩⟩
  have ha : Koszul.deriv (W.toEnd N) a = 0 := funext fun t =>
    Subtype.ext ((congrFun (deriv_comp N.subtype a) t).symm.trans (congrFun hw t))
  obtain ⟨c, hc⟩ := exists_deriv_eq_of_finite (iSup_eigenspace_submodule N hE)
    (hM.of_injective N.subtype N.injective_subtype) ha (Subtype.ext h0)
  exact ⟨fun t => N.subtype (c t), (deriv_comp N.subtype c).trans (by rw [hc]; rfl)⟩

/-- **The top cohomology vanishes** if and only if the symbols of the operators have no common zeros
on the characteristic variety. -/
theorem exists_sum_eq_iff (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) (hM : W.IsTransverse M) :
    (∀ v : M, ∃ c : Fin n → M, ∑ i, W.operator i • c i = v) ↔
      ∀ P ∈ Φ.characteristicPrimes M, ∃ i, W.symbol i ∉ P.asIdeal := by
  have hN (N : Submodule D M) [Module.Finite D N] :
      (∀ v : N, ∃ c : Fin n → N, ∑ i, W.operator i • c i = v) ↔
        ∀ P ∈ Φ.characteristicPrimes N, ∃ i, W.symbol i ∉ P.asIdeal := by
    let _ : Module ℚ N := Module.compHom N ((algebraMap A D).comp (algebraMap ℚ A))
    exact exists_sum_eq_iff_of_finite (iSup_eigenspace_submodule N hE)
      (hM.of_injective N.subtype N.injective_subtype)
  constructor
  · rintro h P ⟨N, G, hG, hP⟩
    have := hG.finite
    refine (hN N).1 (fun v => ?_) P (hG.characteristicPrimes_eq ▸ hP)
    obtain ⟨m, hm⟩ := h v
    obtain ⟨w, hw0, hw⟩ := Koszul.exists_deriv_eq_single (W.toEnd M) m
    rw [show ∑ i, W.toEnd M i (m i) = v from hm] at hw
    let _ : Module ℚ (M ⧸ N) := Module.compHom (M ⧸ N) ((algebraMap A D).comp (algebraMap ℚ A))
    obtain ⟨e, he⟩ := exists_deriv_eq (M := M ⧸ N) (W := W) (iSup_eigenspace_quotient N hE)
      (hM.of_surjective N.mkQ N.mkQ_surjective) (w := fun t => N.mkQ (w t)) (by
        rw [deriv_comp, hw]
        funext t
        obtain rfl | ht := eq_or_ne t Finset.univ
        · rw [Pi.single_eq_same]
          exact (Submodule.Quotient.mk_eq_zero N).2 v.2
        · rw [Pi.single_eq_of_ne ht, map_zero]
          rfl) (by rw [hw0, map_zero])
    choose e' he' using fun t => N.mkQ_surjective (e t)
    obtain rfl : (fun t => N.mkQ (e' t)) = e := funext he'
    rw [deriv_comp] at he
    have h1 (t : Finset (Fin n)) : w t - Koszul.deriv (W.toEnd M) e' t ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact (congrFun he t).symm
    refine ⟨fun i => CochainComplex.koszulSign Finset.univ i • ⟨_, h1 (Finset.univ.erase i)⟩,
      Subtype.ext ?_⟩
    have h2 : Koszul.deriv (W.toEnd M) (w - Koszul.deriv (W.toEnd M) e') Finset.univ = v := by
      rw [map_sub, Koszul.deriv_deriv (W.commute_toEnd M), sub_zero, hw, Pi.single_eq_same]
    rw [← h2, Koszul.deriv_apply, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul (W.toEnd M i) _ _)
  · intro h v
    have : Module.Finite D (Submodule.span D {v}) := inferInstance
    obtain ⟨c, hc⟩ := (hN (Submodule.span D {v})).2 (fun P hP => h P
      (characteristicPrimes_subset_of_injective _ (Submodule.injective_subtype _) hP))
      ⟨v, Submodule.mem_span_singleton_self v⟩
    refine ⟨fun i => c i, ?_⟩
    simpa using congrArg Subtype.val hc

end DifferentialFrame.WeightedCoordinates

end
