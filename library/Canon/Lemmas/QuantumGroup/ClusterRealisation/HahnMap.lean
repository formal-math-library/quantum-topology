import Canon.Lemmas.QuantumGroup.ClusterRealisation.HahnFactorisation

/-!
# Maps between completed quantum tori

A homomorphism of coefficient rings acts on Hahn series coefficient by coefficient. For the map
of quantum tori of a form preserving map `M` of lattices with `ψ ∘ M = φ` this carries the
completion along `φ` to that along `ψ`: monomials to monomials, quantum dilogarithms to quantum
dilogarithms.

## Main results

* `hahnMapRingHom`: the homomorphism of Hahn series.
* `hahnMapRingHom_torusToHahn`, `hahnMapRingHom_hahnDilog`: its values for a map of tori.
-/

open Skein

namespace QuasiRFactorisation

section General

variable {A B : Type*} [Semiring A] [Semiring B]

/-- A ring homomorphism applied to the coefficients of Hahn series. -/
noncomputable def hahnMapRingHom (f : A →+* B) : HahnSeries ℤ A →+* HahnSeries ℤ B where
  toFun x := x.map f
  map_one' := HahnSeries.map_one (f.toMonoidWithZeroHom)
  map_mul' _ _ := HahnSeries.map_mul (f : A →ₙ+* B)
  map_zero' := by
    ext
    simp
  map_add' _ _ := by
    ext
    simp

/-- The coefficients of the image. -/
@[simp] theorem coeff_hahnMapRingHom (f : A →+* B) (x : HahnSeries ℤ A) (n : ℤ) :
    (hahnMapRingHom f x).coeff n = f (x.coeff n) :=
  rfl

/-- The homomorphism on single terms. -/
theorem hahnMapRingHom_single (f : A →+* B) (n : ℤ) (a : A) :
    hahnMapRingHom f (HahnSeries.single n a) = HahnSeries.single n (f a) :=
  HahnSeries.map_single (f : A →+ B).toZeroHom

end General

variable {k : Type*} [Field k] {t : kˣ} {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
  {ω : Λ →+ Λ →+ ℤ} {ω' : Λ' →+ Λ' →+ ℤ} {φ : Λ →+ ℤ} {ψ : Λ' →+ ℤ} (M : Λ →+ Λ')
  (hM : ∀ a b, ω' (M a) (M b) = ω a b)

/-- The image of an element of the torus is the completion of its image. -/
theorem hahnMapRingHom_torusToHahn (hψ : ∀ a, ψ (M a) = φ a) (x : QuantumTorus k t ω) :
    hahnMapRingHom (QuantumTorus.map M hM).toRingHom (torusToHahn t ω φ x) =
      torusToHahn t ω' ψ (QuantumTorus.map M hM x) := by
  have h : ((hahnMapRingHom (QuantumTorus.map (q := t) M hM).toRingHom).comp
      (torusToHahn t ω φ).toRingHom) =
      ((torusToHahn t ω' ψ).comp (QuantumTorus.map M hM)).toRingHom := by
    refine RingHom.ext fun z => ?_
    have hz : z ∈ Submodule.span k (Set.range (QuantumTorus.e t ω)) := by
      rw [QuantumTorus.span_e]
      trivial
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, rfl⟩ := hw
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, torusToHahn_e, QuantumTorus.map_e]
      rw [hahnMono, hahnMapRingHom_single, hahnMono, hψ]
      exact congrArg _ (QuantumTorus.map_e M hM a)
    | zero => simp only [map_zero]
    | add v w _ _ hv hw => simp only [map_add, hv, hw]
    | smul r v _ hv =>
      ext n
      have hn := congrArg (fun y => y.coeff n) hv
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, coeff_hahnMapRingHom, map_smul, HahnSeries.coeff_smul] at hn ⊢
      rw [hn]
  exact DFunLike.congr_fun h x

/-- The image of a quantum dilogarithm is the quantum dilogarithm of the image. -/
theorem hahnMapRingHom_hahnDilog (hψ : ∀ a, ψ (M a) = φ a) {c : Λ} (hc : 0 < φ c) :
    hahnMapRingHom (QuantumTorus.map M hM).toRingHom (hahnDilog t ω φ c) =
      hahnDilog t ω' ψ (M c) := by
  ext n
  rw [coeff_hahnMapRingHom]
  rcases lt_or_ge n 0 with hn | hn
  · rw [hahnDilog, hahnDilog, HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range, HahnSeries.embDomain_of_notMem_range, map_zero] <;>
    · rintro ⟨j, hj⟩
      simp only [Nat.castOrderEmbedding_apply] at hj
      omega
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [coeff_hahnDilog hc, coeff_hahnDilog (hψ c ▸ hc), hψ]
  split_ifs
  · simp [map_smul, map_pow, QuantumTorus.map_e]
  · exact map_zero _

/-- The image of a product of quantum dilogarithms. -/
theorem hahnMapRingHom_prod_hahnDilog (hψ : ∀ a, ψ (M a) = φ a) {l : List Λ}
    (hl : ∀ c ∈ l, 0 < φ c) :
    hahnMapRingHom (QuantumTorus.map M hM).toRingHom (l.map (hahnDilog t ω φ)).prod =
      ((l.map M).map (hahnDilog t ω' ψ)).prod := by
  rw [map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun c hc =>
    hahnMapRingHom_hahnDilog M hM hψ (hl c hc))

end QuasiRFactorisation
