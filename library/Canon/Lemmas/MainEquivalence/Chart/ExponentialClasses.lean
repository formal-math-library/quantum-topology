import Canon.Lemmas.MainEquivalence.Chart.ExponentialFamily
import Canon.Lemmas.MainEquivalence.Chart.IsotropyFields

/-!
# Kodaira–Spencer classes of families along exponentials

Let a family of torsors be glued along exponentials of `c i • η i`, where the `η i` come from
derivations of a family over fewer parameters. A derivation of the parameters that vanishes on these
has the class `∑ i, D (c i) • η i` at a point, up to terms of higher weight, if the multiplicative
group acts on the torsor there and the `η i` have positive weight, except for those with `c i` zero at
the point.

## Main definitions

* `SatakeTheory.CoarseFunctor.twistParamExp`: the value of a family along exponentials.

## Main results

* `SatakeTheory.CoarseFunctor.exists_apply_expWord`: derivatives of words of exponentials.
* `SatakeTheory.CoarseFunctor.exists_isKodairaSpencer_paramExp`
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- The exponential of a locally nilpotent endomorphism that commutes with its commutator `μ` with
another one. -/
theorem Module.End.apply_locExp {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {ε δ μ : Module.End k V} (hδ : ∀ v, ∃ n, (δ ^ n) v = 0) (h : ε * δ = δ * ε + μ)
    (hμ : Commute μ δ) (v : V) :
    ε (locExp δ hδ v) = locExp δ hδ (ε v) + μ (locExp δ hδ v) := by
  obtain ⟨N, hN⟩ := hδ v
  obtain ⟨M, hM⟩ := hδ (ε v)
  have hp (n : ℕ) : ε * δ ^ (n + 1) = δ ^ (n + 1) * ε + (n + 1) • (μ * δ ^ n) := by
    induction n with
    | zero => simp [h]
    | succ n ih =>
      rw [pow_succ δ (n + 1), ← mul_assoc, ih, add_mul, smul_mul_assoc, mul_assoc, h, mul_add,
        ← (hμ.pow_right (n + 1)).eq, mul_assoc μ, ← pow_succ, ← mul_assoc, add_assoc,
        ← succ_nsmul']
  have h₁ (n : ℕ) : ε (((n + 1).factorial : k)⁻¹ • (δ ^ (n + 1)) v) =
      ((n + 1).factorial : k)⁻¹ • (δ ^ (n + 1)) (ε v) + (n.factorial : k)⁻¹ • μ ((δ ^ n) v) := by
    rw [map_smul, ← mul_apply, hp, LinearMap.add_apply, smul_add, LinearMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv,
      mul_right_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero), one_mul]
    rfl
  have h₂ : ε (truncExp δ (N + M + 1) v) =
      truncExp δ (N + M + 1) (ε v) + μ (truncExp δ (N + M) v) := by
    simp only [truncExp_apply, Finset.sum_range_succ' _ (N + M), map_add, map_sum, h₁,
      Finset.sum_add_distrib, map_smul, pow_zero, one_apply]
    abel
  rwa [← locExp_apply_eq_truncExp hδ hM (show M ≤ N + M + 1 by omega),
    ← locExp_apply_eq_truncExp hδ hN (Nat.le_add_right N M),
    ← locExp_apply_eq_truncExp hδ hN (show N ≤ N + M + 1 by omega)] at h₂

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Word

variable {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
  {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}

/-- Multiples by functions on the base raise the weights as much. -/
theorem smul_mem_raising {e : Module.End k P} (he : e ∈ verticalDerivations P) (b : B) {r : ℤ}
    {η : Module.End k P} (hη : η ∈ e.raising r) : algebraMap B P b • η ∈ e.raising r := by
  intro m v hv
  refine Submodule.iSup_induction _
    (motive := fun v ↦ algebraMap B P b * v ∈ e.eigenspaceGE (m + r)) (hη m v hv)
    (fun i v hv ↦ Module.End.eigenspace_le_eigenspaceGE i.2 ?_) ?_ fun x y hx hy ↦ ?_
  · rw [Module.End.mem_eigenspace_iff, apply_algebraMap_mul he, Module.End.mem_eigenspace_iff.1 hv,
      mul_smul_comm]
  · rw [mul_zero]
    exact zero_mem _
  · rw [mul_add]
    exact add_mem hx hy

variable [CharZero k]

/-- The derivative of the exponential of a multiple of `η` along a derivation that commutes with
`η`. -/
theorem apply_expHom_scale_of_commute {D : B →ₗ[k] B} {ε : Module.End k P}
    (hε : IsTorsorDerivation (AffineTorsor.Hom.id P) D ε) {η : nilpotentDerivations P}
    (h : ∀ a, ε (η.1 a) = η.1 (ε a)) (b : B) (a : P) :
    ε ((expHom (scale b η)).toAlgHom a) = (expHom (scale b η)).toAlgHom (ε a) +
      algebraMap B P (D b) * η.1 ((expHom (scale b η)).toAlgHom a) := by
  refine Module.End.apply_locExp (μ := algebraMap B P (D b) • η.1) (scale b η).2.2
    (LinearMap.ext fun a ↦ ?_) (LinearMap.ext fun a ↦ ?_) a
  · show ε (algebraMap B P b * η.1 a) = algebraMap B P b * η.1 (ε a) + algebraMap B P (D b) * η.1 a
    rw [hε.leibniz, hε.apply_algebraMap, h]
    simp [mul_comm]
  · show algebraMap B P (D b) * η.1 (algebraMap B P b * η.1 a) =
      algebraMap B P b * η.1 (algebraMap B P (D b) * η.1 a)
    rw [apply_algebraMap_mul η.2.1, apply_algebraMap_mul η.2.1]
    ring

variable [Algebra.FiniteType k H]

/-- **Derivatives of words of exponentials**: along a derivation `D` of the base that lifts to one
which commutes with all `η i`, the word moves by a vertical derivation, at a point with an action of
the multiplicative group. This is the sum of the `D (c i) • η i` up to terms of higher weight. -/
theorem exists_apply_expWord {q : AffineTorsor.Hom ψ P P'} {e : Module.End k P'}
    (he : IsGrading P' e) {D : B →ₗ[k] B} {ε : Module.End k P}
    (hε : IsTorsorDerivation (AffineTorsor.Hom.id P) D ε) {m : ℤ}
    {L : List (B × nilpotentDerivations P)} (hL : ∀ p ∈ L, ∀ a, ε (p.2.1 a) = p.2.1 (ε a))
    (h₁ : ∀ p ∈ L, ψ p.1 = 0 ∨ (pushNilpotent q p.2).1 ∈ e.raising 1)
    (h₂ : ∀ p ∈ L, ψ (D p.1) = 0 ∨ (pushNilpotent q p.2).1 ∈ e.raising m) :
    ∃ κ ∈ verticalDerivations P', (∀ a, q.toAlgHom (ε ((expWord L).toAlgHom a)) =
      q.toAlgHom ((expWord L).toAlgHom (ε a)) + κ (q.toAlgHom ((expWord L).toAlgHom a))) ∧
      κ - (L.map fun p ↦ algebraMap B' P' (ψ (D p.1)) • (pushNilpotent q p.2).1).sum ∈
        e.raising (m + 1) := by
  induction L with
  | nil =>
    refine ⟨0, zero_mem _, fun a ↦ (add_zero _).symm, ?_⟩
    rw [List.map_nil, List.sum_nil, sub_zero]
    exact zero_mem _
  | cons p L ih =>
    obtain ⟨κ', hκ', hr, hκ'm⟩ := ih (fun p hp ↦ hL p (List.mem_cons_of_mem _ hp))
      (fun p hp ↦ h₁ p (List.mem_cons_of_mem _ hp)) fun p hp ↦ h₂ p (List.mem_cons_of_mem _ hp)
    set S := (L.map fun p ↦ algebraMap B' P' (ψ (D p.1)) • (pushNilpotent q p.2).1).sum
    set ν := pushNilpotent q p.2
    have hS : S ∈ e.raising m := list_sum_mem fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain h | h := h₂ p (List.mem_cons_of_mem _ hp)
      · rw [h, map_zero, zero_smul]
        exact zero_mem _
      · exact smul_mem_raising he.mem _ h
    have hκm : κ' ∈ e.raising m := by
      rw [← sub_add_cancel κ' S]
      exact add_mem (Module.End.raising_anti (by omega) hκ'm) hS
    have hq (a : P) : q.toAlgHom ((expHom (scale p.1 p.2)).toAlgHom a) =
        (expHom (scale (ψ p.1) ν)).toAlgHom (q.toAlgHom a) :=
      apply_expHom q (fun a ↦ (map_mul _ _ _).trans
        (congrArg₂ (· * ·) (q.map_algebraMap _) (pushNilpotent_apply q _ a).symm)) a
    obtain ⟨κ, ⟨hκ, -⟩, hκE⟩ := exists_mem_extensions_comp (i := AffineTorsor.Hom.id P')
      (expHom (scale (ψ p.1) ν)) (δ := κ') ⟨hκ', κ', hκ', fun _ ↦ rfl⟩
    have hκκ : κ - κ' ∈ e.raising (m + 1) := by
      obtain ⟨r, hr⟩ := Module.End.exists_mem_eigenspaceGE (he.verticalDerivations_le hκ)
      refine Module.End.sub_mem_raising le_rfl ?_ hκE hκm
        ⟨r, Module.End.mem_raising_of_mem_eigenspaceGE hr⟩
      have h : (scale (ψ p.1) ν).1 ∈ e.raising 1 := by
        show algebraMap B' P' (ψ p.1) • ν.1 ∈ _
        obtain h | h := h₁ p List.mem_cons_self
        · rw [h, map_zero, zero_smul]
          exact zero_mem _
        · exact smul_mem_raising he.mem _ h
      have h₃ := Module.End.locExp_sub_one_sub_mem_raising zero_le_one h (scale (ψ p.1) ν).2.2
      have h₄ := add_mem (Module.End.raising_anti (by omega) h₃) h
      rwa [sub_add_cancel] at h₄
    refine ⟨κ + algebraMap B' P' (ψ (D p.1)) • ν.1, add_mem hκ (scale (ψ (D p.1)) ν).2.1,
      fun a ↦ ?_, ?_⟩
    · show q.toAlgHom (ε ((expHom (scale p.1 p.2)).toAlgHom ((expWord L).toAlgHom a))) =
        q.toAlgHom ((expHom (scale p.1 p.2)).toAlgHom ((expWord L).toAlgHom (ε a))) +
          (κ + algebraMap B' P' (ψ (D p.1)) • ν.1)
            (q.toAlgHom ((expHom (scale p.1 p.2)).toAlgHom ((expWord L).toAlgHom a)))
      have hκE' (x : P') : κ ((expHom (scale (ψ p.1) ν)).toAlgHom x) =
          (expHom (scale (ψ p.1) ν)).toAlgHom (κ' x) := LinearMap.congr_fun hκE x
      rw [apply_expHom_scale_of_commute hε (hL p List.mem_cons_self), map_add, hq, hr, map_add,
        map_mul, q.map_algebraMap, ← pushNilpotent_apply q p.2, LinearMap.add_apply, hq, hq, hκE',
        add_assoc]
      rfl
    · rw [List.map_cons, List.sum_cons, add_comm κ, add_sub_add_left_eq_sub]
      have := add_mem hκκ hκ'm
      rwa [sub_add_sub_cancel] at this

end Word

variable {C : TwoChartCurve k} {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] [CommRing R''] [Algebra k R''] {ψ : R →ₐ[k] R'} {χ : R' →ₐ[k] R''}
  {ω : R →ₐ[k] R''} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
  {T'' : TwoChartTorsor H C R''} {n : ℕ}

section

variable (g : TwoChartTorsor.Hom χ T' T'') {q : TwoChartTorsor.Hom ψ T T'}
  {p : TwoChartTorsor.Hom ω T T''} (hp : ∀ a, g.map (q.map a) = p.map a)

include hp in
/-- Extensions of a vertical derivation along two maps. -/
theorem pushNilpotent_pushNilpotent (η : nilpotentDerivations T.P) :
    (pushNilpotent g.homOverlap (pushNilpotent q.homOverlap η)).1 =
      (pushNilpotent p.homOverlap η).1 := by
  have h : IsTorsorDerivation (AffineTorsor.Hom.id T''.P) 0 _ :=
    (pushNilpotent g.homOverlap (pushNilpotent q.homOverlap η)).2.1
  have h' : IsTorsorDerivation (AffineTorsor.Hom.id T''.P) 0 _ := (pushNilpotent p.homOverlap η).2.1
  refine h.ext_of_apply p.homOverlap h' fun a ↦ ?_
  refine (congrArg _ (hp a).symm).trans (((pushNilpotent_apply g.homOverlap _ (q.map a)).trans
    (congrArg g.map (pushNilpotent_apply q.homOverlap η a))).trans ((hp _).trans ?_))
  exact (pushNilpotent_apply p.homOverlap η a).symm

/-- **The value of a family along exponentials** at a point. -/
def twistParamExp [CharZero k] (η : Fin n → nilpotentDerivations T.P) (c : Fin n → R') :
    TwoChartTorsor.Hom χ (T'.twist (paramExp q η c)) (T''.twist (paramExp p η fun i ↦ χ (c i))) :=
  g.twist <| apply_paramExp g fun i a ↦ congrArg (_ * ·) <| (hp _).trans <|
    (pushNilpotent_apply p.homOverlap (η i) a).symm.trans (congrArg _ (hp a).symm)

end

variable {F : TwoChartTorsor H C k} {ζ : R' →ₐ[k] k} {π : R →ₐ[k] k} [CharZero k]
  [Algebra.FiniteType k H]

/-- **Kodaira–Spencer classes of a family along exponentials.** -/
theorem exists_isKodairaSpencer_paramExp {g : TwoChartTorsor.Hom ζ T' F}
    {q : TwoChartTorsor.Hom ψ T T'} {p : TwoChartTorsor.Hom π T F}
    (hp : ∀ a, g.map (q.map a) = p.map a) {η : Fin n → nilpotentDerivations T.P} {c : Fin n → R'}
    {e : Module.End k F.P} (he : IsGrading F.P e) {m : ℤ} {D : Derivation k R' R'}
    (hD : ∀ r, D (ψ r) = 0)
    (h₁ : ∀ i, ζ (c i) = 0 ∨ (pushNilpotent p.homOverlap (η i)).1 ∈ e.raising 1)
    (h₂ : ∀ i, ζ (D (c i)) = 0 ∨ (pushNilpotent p.homOverlap (η i)).1 ∈ e.raising m) :
    ∃ κ : Module.End k F.P, IsKodairaSpencer (twistParamExp g hp η c) D κ ∧
      κ - ∑ i, ζ (D (c i)) • (pushNilpotent p.homOverlap (η i)).1 ∈ e.raising (m + 1) := by
  obtain ⟨E₀, E₁, h, hr₀, hr₁⟩ := (ExtendChartLifts.zero T).exists_extend q (D' := D)
    fun r ↦ by simp [hD]
  have hE : E₀ = E₁ := h.isDerivation₀.ext_of_apply q.homOverlap h.isDerivation₁ fun a ↦
    (hr₀ a).trans (hr₁ a).symm
  subst hE
  obtain ⟨(E₁' : Module.End k T'.P), h', hr⟩ := h.exists_twist (paramExp q η c)
  let L := (List.ofFn fun i ↦ (c i, pushNilpotent q.homOverlap (η i))).map
    fun p ↦ (p.1 ⊗ₜ[k] (1 : C.A), p.2)
  have hL : ∀ x ∈ L, ∃ i, x = (c i ⊗ₜ 1, pushNilpotent q.homOverlap (η i)) := by
    simp only [L, List.map_ofFn, List.mem_ofFn, Function.comp_apply]
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  have hL₀ : ∀ x ∈ L, ∀ a, E₀ (x.2.1 a) = x.2.1 (E₀ a) := fun x hx a ↦ by
    obtain ⟨i, rfl⟩ := hL x hx
    induction a using q.homOverlap.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x a =>
      have hE (b : T.P) : E₀ (algebraMap _ T'.P x * q.map b) =
          q.map b * algebraMap _ T'.P ((D : R' →ₗ[k] R').rTensor C.A x) := by
        refine (h.isDerivation₀.leibniz _ _).trans ?_
        rw [h.isDerivation₀.apply_algebraMap, hr₀, LinearMap.zero_apply, map_zero, mul_zero,
          zero_add]
        rfl
      have hη (b : R' ⊗[k] C.A) : (pushNilpotent q.homOverlap (η i)).1 (algebraMap _ T'.P b *
          q.map a) = algebraMap _ T'.P b * q.map ((η i).1 a) :=
        (apply_algebraMap_mul (pushNilpotent q.homOverlap (η i)).2.1 _ _).trans
          (congrArg _ (pushNilpotent_apply q.homOverlap (η i) a))
      show E₀ ((pushNilpotent q.homOverlap (η i)).1 (algebraMap _ T'.P x * q.map a)) =
        (pushNilpotent q.homOverlap (η i)).1 (E₀ (algebraMap _ T'.P x * q.map a))
      rw [hη, hE, hE, mul_comm (q.map a), hη, mul_comm]
  obtain ⟨κ, hκ, hκr, hκm⟩ := exists_apply_expWord (q := g.homOverlap) he (ε := E₀) (m := m)
    ⟨h.isDerivation₀.leibniz, h.isDerivation₀.isEquivariant, h.isDerivation₀.apply_algebraMap⟩
    hL₀ (fun x hx ↦ by
      obtain ⟨i, rfl⟩ := hL x hx
      rw [pushNilpotent_pushNilpotent g hp]
      exact (h₁ i).imp_left fun h ↦ by simp [h]) fun x hx ↦ by
      obtain ⟨i, rfl⟩ := hL x hx
      rw [pushNilpotent_pushNilpotent g hp]
      exact (h₂ i).imp_left fun h ↦ by simp [h]
  refine ⟨κ, isKodairaSpencer_iff.2 ⟨hκ, E₀, E₁', h', fun a ↦ ?_⟩, ?_⟩
  · obtain ⟨b, rfl⟩ := ((paramExp q η c).bijective fun _ ↦ rfl).2 a
    have h₃ : E₁' ((paramExp q η c).toAlgHom b) = (paramExp q η c).toAlgHom (E₀ b) := hr b
    have h₄ : g.map (E₀ ((paramExp q η c).toAlgHom b)) = g.map ((paramExp q η c).toAlgHom (E₀ b)) +
      κ (g.map ((paramExp q η c).toAlgHom b)) := hκr b
    show g.map (E₀ ((paramExp q η c).toAlgHom b) - E₁' ((paramExp q η c).toAlgHom b)) =
      κ (g.map ((paramExp q η c).toAlgHom b))
    rw [h₃, map_sub, h₄, add_sub_cancel_left]
  · convert hκm using 2
    rw [List.map_map, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ ↦ LinearMap.ext fun a ↦ ?_
    simp only [Function.comp_apply, pushNilpotent_pushNilpotent g hp, LinearMap.smul_apply,
      LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul, map_one]
    rw [Algebra.smul_def, smul_eq_mul]
    exact congrArg (· * _) (paramHom_algebraMap F.P _).symm

end SatakeTheory.CoarseFunctor
