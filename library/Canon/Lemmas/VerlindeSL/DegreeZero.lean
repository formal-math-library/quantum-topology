/-
The part of trivial degree of the Verlinde category and its centralizer.
-/
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.VerlindeSL.CurrentGrading
import Canon.TensorCat.Centralizer.Subcategory

/-!
# The part of trivial degree and the pointed part

Let `n` and `K = l - n` be coprime and let `J` be the object of the row of length `K`.  Every
simple object of the braided Verlinde category is the product of an invertible one and one of
trivial degree, that is, one centralised by `J`.  For `γ q = x` a primitive `2 n l`-th root of
unity and `q = x ^ (-n)` only the unit among the simple objects of trivial degree centralises
all of them, and the simple objects centralising all of them are exactly the invertible ones.

## Main results

* `VerlindeSL.Ver.exists_rect_tensor`: the product decomposition of a simple object.
* `VerlindeSL.Ver.centralizer_current_iff`: the diagrams of trivial degree.
* `VerlindeSL.Ver.centralizer_degreeZero_iff_isInvertible`: the simples of its centralizer.
-/

open CategoryTheory MonoidalCategory Limits QuantumGroup KazhdanWenzl YoungDiagram
open TensorCat (centralizer Centralize)

namespace VerlindeSL

variable {q : ℂˣ} {n l : ℕ} [BraidedCategory (Ver q n).1]
  {P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)}

/-- The objects centralising a single object. -/
theorem Ver.centralizer_singleton_iff (J X : (Ver q n).1) :
    centralizer (ObjectProperty.singleton J) X ↔ Centralize X J :=
  ⟨fun h => h J ((ObjectProperty.singleton_iff J J).2 rfl), fun h Y hY => by
    rwa [← (ObjectProperty.singleton_iff J Y).1 hY]⟩

omit [BraidedCategory (Ver q n).1] in
/-- A diagram without cells gives the unit object. -/
theorem Ver.nonempty_iso_unit_of_eq_zero : ∀ (m : ℕ) (κ : Alc n l m), m = 0 →
    Nonempty (P.T m κ ≅ 𝟙_ (Ver q n).1) := by
  rintro _ κ rfl
  exact ⟨eqToIso (congrArg (P.T 0) (P.root_unique κ)) ≪≫ P.unitIso⟩

variable (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
  (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
    P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
  (γ : ℂ) (hγ : γ ≠ 0) (hβ : (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom =
    γ • ((q : ℂ) ^ 2 • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) -
      (1 + (q : ℂ) ^ 2) • Ver.squareAntisym q n))
  (hP : P.IsCyclicType n (Alc.colLabel n l hnl le_rfl))

include hl hnl hidem hγ hβ in
/-- Tensoring `j` times with `J` is tensoring with the rectangle `(K^j)`. -/
theorem Ver.nonempty_current_power_iso_rect (X : (Ver q n).1) : ∀ (j : ℕ), j ≤ n →
    ∀ κ : Alc n l (j * (l - n)), (∀ i, κ.1.1.rowLen i = if i < j then l - n else 0) →
      Nonempty ((fun Z => Ver.current P hn ⊗ Z)^[j] X ≅ P.T _ κ ⊗ X) := by
  intro j
  induction j with
  | zero =>
    intro _ κ _
    obtain ⟨e⟩ := Ver.nonempty_iso_unit_of_eq_zero (P := P) _ κ (Nat.zero_mul _)
    exact ⟨(λ_ X).symm ≪≫ whiskerRightIso e.symm X⟩
  | succ j ih =>
    intro hj κ hκ
    obtain ⟨κ₀, hκ₀⟩ := Alc.exists_rotate_iterate_root hn P.root j (by omega)
    obtain ⟨e⟩ := ih (by omega) κ₀ hκ₀
    obtain ⟨e'⟩ := Ver.nonempty_current_tensor_rect hn hl hnl hidem γ hγ hβ (by omega) κ₀ κ hκ₀ hκ
    refine ⟨?_⟩
    rw [Function.iterate_succ_apply']
    exact whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e' X

variable (hcop : Nat.Coprime n (l - n))

include hn hl hnl hidem hγ hβ hP hcop in
/-- **The product decomposition of a simple object**: a rectangle times a diagram of trivial
degree, which in turn is a rectangle times the given object. -/
theorem Ver.exists_rect_tensor {m : ℕ} (μ : Alc n l m) :
    ∃ (j₁ j₂ : ℕ) (κ₁ : Alc n l (j₁ * (l - n))) (κ₂ : Alc n l (j₂ * (l - n))) (m' : ℕ)
      (ν : Alc n l m'), j₁ ≤ n ∧ j₂ ≤ n ∧
      (∀ i, κ₁.1.1.rowLen i = if i < j₁ then l - n else 0) ∧
      (∀ i, κ₂.1.1.rowLen i = if i < j₂ then l - n else 0) ∧ n ∣ m' ∧
      Nonempty (P.T m μ ≅ P.T _ κ₁ ⊗ P.T m' ν) ∧ Nonempty (P.T m' ν ≅ P.T _ κ₂ ⊗ P.T m μ) := by
  obtain ⟨j, ⟨hj, hd⟩, -⟩ := existsUnique_shift (n := n) (by omega) hcop m
  obtain ⟨ν, ⟨f⟩⟩ := Ver.exists_current_power hn hl hnl hidem γ hγ hβ μ j
  obtain ⟨κ₁, hκ₁⟩ := Alc.exists_rotate_iterate_root hn P.root (n - j) (Nat.sub_le n j)
  obtain ⟨κ₂, hκ₂⟩ := Alc.exists_rotate_iterate_root hn P.root j hj.le
  obtain ⟨κ₃, hκ₃⟩ := Alc.exists_rotate_iterate_root hn P.root n le_rfl
  obtain ⟨e₁⟩ := Ver.nonempty_current_power_iso_rect hn hl hnl hidem γ hγ hβ
    ((fun Z => Ver.current P hn ⊗ Z)^[j] (P.T m μ)) _ (Nat.sub_le n j) κ₁ hκ₁
  obtain ⟨e₂⟩ := Ver.nonempty_current_power_iso_rect hn hl hnl hidem γ hγ hβ (P.T m μ) j hj.le
    κ₂ hκ₂
  obtain ⟨e₃⟩ := Ver.nonempty_current_power_iso_rect hn hl hnl hidem γ hγ hβ (P.T m μ) n le_rfl
    κ₃ hκ₃
  obtain ⟨u⟩ := Ver.nonempty_fullRect_iso_unit hn hl hnl hidem hP κ₃ hκ₃
  refine ⟨n - j, j, κ₁, κ₂, _, ν, Nat.sub_le n j, hj.le, hκ₁, hκ₂, hd, ?_, ⟨f.symm ≪≫ e₂⟩⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj.le] at e₁
  exact ⟨(λ_ _).symm ≪≫ whiskerRightIso u.symm _ ≪≫ e₃.symm ≪≫ e₁ ≪≫ whiskerLeftIso _ f⟩

variable {x : ℂ} (hx : IsPrimitiveRoot x (2 * n * l)) (hγx : γ * q = x)
  (hq : (q : ℂ) = (x ^ n)⁻¹)

include hn hl hnl hidem hβ hx hγx hq in
/-- The objects of the diagrams of trivial degree are the ones centralising `J`. -/
theorem Ver.centralizer_current_iff {m : ℕ} (μ : Alc n l m) :
    centralizer (ObjectProperty.singleton (Ver.current P hn)) (P.T m μ) ↔ n ∣ m := by
  rw [Ver.centralizer_singleton_iff, TensorCat.centralize_comm]
  exact Ver.centralize_current_iff hn hl hnl hidem γ hβ
    (isPrimitiveRoot_currentScalar hn hnl hx hγx hq) μ

include hn hl hnl hidem hγ hβ hP hx hγx hq in
/-- The rectangles centralise the objects centralising `J`. -/
theorem Ver.centralizer_rect {j : ℕ} (hj : j ≤ n) (κ : Alc n l (j * (l - n)))
    (hκ : ∀ i, κ.1.1.rowLen i = if i < j then l - n else 0) :
    centralizer (centralizer (ObjectProperty.singleton (Ver.current P hn))) (P.T _ κ) := by
  have : TensorCat.IsFusion ℂ (Ver q n).1 := Ver.isFusion q n hn (by omega)
  rw [TensorCat.centralizer_iff_forall_simpleClass ℂ]
  intro a ha
  obtain ⟨μ, h₁, h₂, ⟨e⟩⟩ :=
    Ver.exists_reduced_of_simple hn hl hnl hP hidem a.out inferInstance
  refine Centralize.of_iso_right e.symm ?_
  have hd := (Ver.centralizer_current_iff hn hl hnl hidem γ hβ hx hγx hq _).1
    (TensorCat.centralizer_of_iso e ha)
  have h := Ver.doubleBraiding_rect_T hn hl hnl hidem γ hγ hβ j hj κ hκ _
    (Alc.ofReduced μ h₁ h₂)
  rwa [((isPrimitiveRoot_currentScalar hn hnl hx hγx hq).pow_eq_one_iff_dvd _).2
    (hd.mul_left j), one_smul] at h

include hn hl hnl hidem hγ hβ hP hcop hx hγx hq in
/-- **The part of trivial degree has trivial Müger centre.** -/
theorem Ver.nonempty_iso_unit_of_degreeZero {X : (Ver q n).1} (hX : Simple X)
    (hK : centralizer (ObjectProperty.singleton (Ver.current P hn)) X)
    (hc : centralizer (centralizer (ObjectProperty.singleton (Ver.current P hn))) X) :
    Nonempty (X ≅ 𝟙_ (Ver q n).1) := by
  have : TensorCat.IsFusion ℂ (Ver q n).1 := Ver.isFusion q n hn (by omega)
  have : TensorCat.IsSemisimple (Ver q n).1 := Ver.isSemisimple
  have : Simple (𝟙_ (Ver q n).1) := Ver.simple_unit
  refine (TensorCat.hasTrivialMugerCenter_iff_forall_simple ℂ).1
    (Ver.hasTrivialMugerCenter hn hl hnl γ hβ hx hγx hq) X hX ?_
  change centralizer ⊤ X
  rw [TensorCat.centralizer_iff_forall_simpleClass ℂ]
  intro a _
  obtain ⟨μ, h₁, h₂, ⟨e⟩⟩ :=
    Ver.exists_reduced_of_simple hn hl hnl hP hidem a.out inferInstance
  obtain ⟨j₁, -, κ₁, -, m', ν, hj₁, -, hκ₁, -, hd, ⟨f⟩, -⟩ :=
    Ver.exists_rect_tensor hn hl hnl hidem γ hγ hβ hP hcop (Alc.ofReduced μ h₁ h₂)
  exact Centralize.of_iso_right (e ≪≫ f).symm
    ((Ver.centralizer_rect hn hl hnl hidem γ hγ hβ hP hx hγx hq hj₁ κ₁ hκ₁ X hK).symm.tensor_right
      (hc _ ((Ver.centralizer_current_iff hn hl hnl hidem γ hβ hx hγx hq ν).2 hd)))

include hn hl hnl hidem hγ hβ hP hcop hx hγx hq in
/-- **The simple objects of the centralizer of the part of trivial degree are the invertible
ones.** -/
theorem Ver.centralizer_degreeZero_iff_isInvertible {X : (Ver q n).1} (hX : Simple X) :
    centralizer (centralizer (ObjectProperty.singleton (Ver.current P hn))) X ↔
      TensorCat.IsInvertible X := by
  have : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  have : TensorCat.IsSemisimple (Ver q n).1 := Ver.isSemisimple
  obtain ⟨μ, h₁, h₂, ⟨e⟩⟩ := Ver.exists_reduced_of_simple hn hl hnl hP hidem X hX
  constructor
  · intro h
    obtain ⟨j₁, j₂, κ₁, κ₂, m', ν, hj₁, hj₂, hκ₁, hκ₂, hd, ⟨f⟩, ⟨g⟩⟩ :=
      Ver.exists_rect_tensor hn hl hnl hidem γ hγ hβ hP hcop (Alc.ofReduced μ h₁ h₂)
    obtain ⟨u⟩ := Ver.nonempty_iso_unit_of_degreeZero hn hl hnl hidem γ hγ hβ hP hcop hx hγx hq
      (P.simple_T _ ν) ((Ver.centralizer_current_iff hn hl hnl hidem γ hβ hx hγx hq ν).2 hd)
      (TensorCat.centralizer_of_iso g.symm (TensorCat.centralizer_tensor
        (Ver.centralizer_rect hn hl hnl hidem γ hγ hβ hP hx hγx hq hj₂ κ₂ hκ₂)
        (TensorCat.centralizer_of_iso e h)))
    exact (Ver.isInvertible_rect hn hl hnl hidem γ hγ hβ hP j₁ hj₁ κ₁ hκ₁).of_iso
      ((ρ_ _).symm ≪≫ whiskerLeftIso _ u.symm ≪≫ f.symm ≪≫ e.symm)
  · intro h
    have h0 : μ.rowLen (n - 1) = 0 := by
      by_contra hne
      have h3 : (n - 1, 0) ∈ μ := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
      rw [mem_iff_lt_colLen] at h3
      omega
    obtain ⟨j, hj, hrow⟩ := Ver.exists_rect_of_isInvertible hn hl hnl
      (Alc.ofReduced μ h₁ h₂) h0 (h.of_iso e)
    obtain ⟨κ, hκ⟩ := Alc.exists_rotate_iterate_root hn P.root j hj.le
    have hμκ : (Alc.ofReduced μ h₁ h₂).1.1 = κ.1.1 :=
      eq_of_forall_rowLen fun i => by rw [hrow, hκ]
    obtain ⟨f⟩ := Ver.nonempty_iso_of_rowLen (P := P) (Alc.ofReduced μ h₁ h₂) κ
      (by rw [← (Alc.ofReduced μ h₁ h₂).1.2.1, hμκ, κ.1.2.1]) fun i => by rw [hμκ]
    exact TensorCat.centralizer_of_iso (e ≪≫ f).symm
      (Ver.centralizer_rect hn hl hnl hidem γ hγ hβ hP hx hγx hq hj.le κ hκ)

end VerlindeSL
