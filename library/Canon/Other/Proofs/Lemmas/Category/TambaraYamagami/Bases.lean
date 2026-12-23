import Canon.Other.Proofs.Lemmas.Category.FusionBases.Change
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Symbols
import Canon.Other.Proofs.Lemmas.Category.TambaraYamagami.Normalised

/-!
# Bases in which Tambara–Yamagami 6j-symbols take their standard form

A choice of bases of the fusion spaces with Tambara–Yamagami fusion rules can be rescaled so that
its 6j-symbols are those of a datum, and two data with gauge equivalent symbols along an
isomorphism of the groups agree along that isomorphism.
-/

open CategoryTheory MonoidalCategory

universe v u w v'

namespace Canon.TambaraYamagamiDatum

variable {k : Type v'} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {A : Type w} [Group A]
  [Fintype A] (B : FusionBases k C (fusion (A := A)) (some 1))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The label `1` is a left unit of the fusion rules. -/
theorem unit_fusion (x : Option A) : fusion (some (1 : A)) x = {x} := by
  rcases x with _ | x <;> simp [fusion]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The label `1` is a right unit of the fusion rules. -/
theorem fusion_unit (x : Option A) : fusion x (some (1 : A)) = {x} := by
  rcases x with _ | x <;> simp [fusion]

/-- Bases with these fusion rules can be rescaled to have the symbols of a datum. -/
theorem exists_rescale_symbol_eq :
    ∃ (B' : FusionBases k C (fusion (A := A)) (some 1)) (D : TambaraYamagamiDatum k A),
      B'.obj = B.obj ∧ ∀ x y z w p q, B'.symbol x y z w p q = D.symbols x y z w p q := by
  classical
  let S : FusionSymbols k (Option A) := B.fusionSymbols unit_fusion fusion_unit
  have hS : ∀ x y z w p q, S.F x y z w p q = B.symbol x y z w p q := fun _ _ _ _ _ _ => rfl
  have hU₁ : ∀ y z w, w ∈ fusion y z → B.symbol (some 1) y z w y w = 1 := fun y z w h =>
    S.F_unit_first h
  have hU₂ : ∀ x y w, w ∈ fusion x y → B.symbol x y (some 1) w w y = 1 := fun x y w h =>
    S.F_unit_last h
  have n₁ : ∀ a b, B.symbol (some a) (some b) none none (some (a * b)) none ≠ 0 := fun a b =>
    S.F_ne_zero_of_unique (by simp [S, fusion]) (by simp [S, fusion]) (by simp [S, fusion])
      fun q h _ => by simpa [S, fusion] using h
  have n₂ : ∀ c, B.symbol (some c) none none (some c) none (some 1) ≠ 0 := fun c =>
    S.F_ne_zero_of_unique (by simp [S, fusion]) (by simp [S, fusion]) (by simp [S, fusion])
      fun q h h' => by
        rcases q with _ | q <;> simp [S, fusion] at h h'
        simpa using h'
  have n₃ : ∀ b, B.symbol none none (some b) (some b) (some 1) none ≠ 0 := fun b =>
    S.F_ne_zero_of_unique (by simp [S, fusion]) (by simp [S, fusion]) (by simp [S, fusion])
      fun q h _ => by simpa [S, fusion] using h
  let P : A → kˣ := fun c => Units.mk0 _ (n₂ c)
  let Q : A → kˣ := fun b => Units.mk0 _ (n₃ b)
  let u : Option A → Option A → Option A → kˣ
    | some a, some b, some c => if c = a * b then (Units.mk0 _ (n₁ a b))⁻¹ else 1
    | none, none, some c => (P c)⁻¹
    | none, some b, none => P b * Q b
    | _, _, _ => 1
  have hP : P 1 = 1 := Units.ext (hU₁ none none (some 1) (by simp [fusion]))
  have hQ : Q 1 = 1 := Units.ext (hU₂ none none (some 1) (by simp [fusion]))
  have hA : ∀ b, B.symbol (some 1) (some b) none none (some b) none = 1 := fun b =>
    hU₁ (some b) none none (by simp [fusion])
  have hA' : ∀ a, B.symbol (some a) (some 1) none none (some a) none = 1 := fun a =>
    S.F_unit (some a) none none (by simp [S, fusion])
  have hl : ∀ x, u (some 1) x x = 1 := fun x => by
    rcases x with _ | x
    · rfl
    · simp only [u, one_mul, if_true]
      exact inv_eq_one.2 (Units.ext (hA x))
  have hr : ∀ x, u x (some 1) x = 1 := fun x => by
    rcases x with _ | x
    · simp only [u, hP, hQ, mul_one]
    · simp only [u, mul_one, if_true]
      exact inv_eq_one.2 (Units.ext (hA' x))
  let S' : FusionSymbols k (Option A) :=
    (B.rescale u hl hr).fusionSymbols unit_fusion fusion_unit
  have hS' : ∀ x y z w p q, S'.F x y z w p q =
      (u p z w : k) * u x y p * ((u y z q)⁻¹ : kˣ).val * ((u x q w)⁻¹ : kˣ).val *
        B.symbol x y z w p q := fun x y z w p q => B.symbol_rescale u hl hr x y z w p q
  obtain ⟨D, hD⟩ := exists_symbols_eq (S := S') rfl rfl
    (fun a b => by simp [hS', u, n₁ a b])
    (fun c => by
      rw [hS']
      simp [u, P, hU₁ none none (some 1) (by simp [fusion]), hA', n₂ c])
    (fun b => by
      rw [hS']
      simp [u, P, Q, hU₁ none none (some 1) (by simp [fusion]), hA]
      field_simp [n₂ b, n₃ b])
  exact ⟨B.rescale u hl hr, D, rfl, hD⟩

section Rigidity

variable {A' : Type*} [Group A'] [Fintype A'] {D : TambaraYamagamiDatum k A}
  {D' : TambaraYamagamiDatum k A'}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Gauge equivalent symbols of data along an isomorphism of the groups determine the data. -/
theorem eq_of_gauge (f : A ≃* A') (u : Option A → Option A → Option A → k)
    (hu : ∀ x y z, z ∈ fusion x y → u x y z ≠ 0)
    (h : ∀ x y z w p q, u x q w * u y z q * D.symbols x y z w p q =
      u p z w * u x y p * D'.symbols (x.map f) (y.map f) (z.map f) (w.map f) (p.map f) (q.map f)) :
    D'.tau = D.tau ∧ ∀ a b, D'.chi (f a) (f b) = D.chi a b := by
  have n₁ : ∀ a, u (some a) none none ≠ 0 := fun a => hu _ _ _ (by simp [fusion])
  have n₂ : ∀ a, u none (some a) none ≠ 0 := fun a => hu _ _ _ (by simp [fusion])
  have n₃ : u none none (some 1) ≠ 0 := hu _ _ _ (by simp [fusion])
  refine ⟨?_, fun a b => Units.ext ?_⟩
  · have hswap := h none (some 1) none (some 1) none none
    have htau := h none none none none (some 1) (some 1)
    simp [symbols] at hswap htau
    have he : u none (some 1) none = u (some 1) none none :=
      (hswap.resolve_right n₃).symm
    rw [he] at htau
    exact (mul_left_cancel₀ (mul_ne_zero (n₁ 1) n₃) htau).symm
  · have he := h (some a) none (some b) none none none
    simp [symbols] at he
    exact (mul_left_cancel₀ (mul_ne_zero (n₁ a) (n₂ b)) (by linear_combination he)).symm

end Rigidity

/-- A bijection of labels respecting Tambara–Yamagami fusion rules comes from an isomorphism of
the groups. -/
theorem exists_mulEquiv_of_mem_fusion_iff {A A' : Type*} [Group A] [Fintype A] [Group A']
    [Fintype A'] (σ : Option A → Option A') (hσ : Function.Bijective σ)
    (h : ∀ x y z, σ z ∈ fusion (σ x) (σ y) ↔ z ∈ fusion x y) :
    ∃ f : A ≃* A', ∀ x, σ x = x.map f := by
  have hnone : σ none = none := by
    cases hm : σ none with
    | none => rfl
    | some m =>
      obtain ⟨x, hx⟩ := hσ.2 none
      rcases x with _ | g
      · rw [hm] at hx
        exact absurd hx (Option.some_ne_none m)
      · have hg := (h none none (some g)).2 (by simp [fusion])
        simp [hm, hx, fusion] at hg
  have hsome : ∀ a, ∃ a', σ (some a) = some a' := fun a => Option.ne_none_iff_exists'.1
    fun e => absurd (hσ.1 (e.trans hnone.symm)) (Option.some_ne_none a)
  choose f hf using hsome
  have hbij : Function.Bijective f := by
    refine ⟨fun a b e => Option.some_inj.1 (hσ.1 (by rw [hf, hf, e])), fun c => ?_⟩
    obtain ⟨x, hx⟩ := hσ.2 (some c)
    rcases x with _ | g
    · simp [hnone] at hx
    · exact ⟨g, Option.some_inj.1 ((hf g).symm.trans hx)⟩
  have hmul : ∀ a b, f (a * b) = f a * f b := fun a b => by
    have := (h (some a) (some b) (some (a * b))).2 (by simp [fusion])
    simpa [hf, fusion] using this
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' f hmul) hbij, fun x => ?_⟩
  rcases x with _ | a
  · exact hnone
  · exact hf a

end Canon.TambaraYamagamiDatum
