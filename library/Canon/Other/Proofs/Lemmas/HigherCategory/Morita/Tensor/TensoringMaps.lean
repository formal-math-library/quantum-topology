import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.EckmannHilton

/-!
# Tensoring with objects

A tensor product of constant maps is constant. So tensoring on both sides with two objects in a
direction absorbs further tensoring with objects on either side, the identity is tensoring with
units, and with two directions tensoring on both sides is tensoring on one side only.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon

namespace EnMonoidalQuasicategory

open MultiSimplex SSet

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n} {A : SSet.{u}}

/-- A map factoring through a point is constant. -/
theorem point_comp (f : Δ[0] ⟶ C.underlying) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[0]) ≫ f =
      SSet.const (f.app _ (stdSimplex.obj₀Equiv.symm 0)) :=
  SSet.const_comp _ f

/-- A tensor product of constant maps is constant. -/
theorem IsTensor.exists_const {a : Fin n → ℕ} {f : (Fin n → ℕ) → (A ⟶ C.underlying)}
    {g : A ⟶ C.underlying} (h : C.IsTensor a f g)
    (hf : ∀ c, (∀ i, c i < a i) → ∃ x, AreEquivalentMaps (f c) (SSet.const x)) :
    ∃ x, AreEquivalentMaps g (SSet.const x) := by
  choose x hx using hf
  obtain ⟨Φ, hΦ, hg⟩ := h
  obtain ⟨Ψ, hΨ⟩ := exists_lift_cells (C := C) (A := Δ[0]) (k := box a)
    fun c ↦ SSet.const (x (fun i ↦ c i) fun i ↦ (c i).2)
  let p : A ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have e : AreEquivalentMaps Φ (p ≫ Ψ) := areEquivalentMaps_of_cells fun c ↦
    ((hΦ c).trans (hx _ _)).trans (by simpa [p, SSet.comp_const] using ((hΨ c).precomp p).symm)
  exact ⟨_, hg.symm.trans ((e.postcomp _).trans (.of_eq ((Category.assoc _ _ _).trans (point_comp
      _))))⟩

/-- Tensoring on both sides with objects, in a direction. -/
def IsTwoSidedTensoring (i : Fin n) (x y : C.underlying _⦋0⦌) (g : C.underlying ⟶ C.underlying) :
    Prop :=
  ∃ h, C.IsBinaryTensor i (SSet.const x) (𝟙 _) h ∧ C.IsBinaryTensor i h (SSet.const y) g

namespace IsTwoSidedTensoring

variable {i : Fin n} {x y z : C.underlying _⦋0⦌} {f g : C.underlying ⟶ C.underlying}

variable (C) in
/-- The identity is tensoring with units. -/
theorem exists_id (i : Fin n) : ∃ u v, C.IsTwoSidedTensoring i u v (𝟙 _) := by
  have : NeZero n := ⟨fun e ↦ (e ▸ i).elim0⟩
  obtain ⟨u, hu⟩ := exists_isUnitMap C Δ[0]
  let p : C.underlying ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hu' : IsUnitMap (SSet.const (u.app _ (stdSimplex.obj₀Equiv.symm 0)) :
      C.underlying ⟶ C.underlying) := point_comp u ▸ hu.precomp p
  exact ⟨_, _, 𝟙 _, .left_unit hu' _, .right_unit hu' _⟩

/-- Tensoring once more on the left. -/
theorem cons_left (h : C.IsTwoSidedTensoring i x y f)
    (hg : C.IsBinaryTensor i (SSet.const z) f g) : ∃ w, C.IsTwoSidedTensoring i w y g := by
  obtain ⟨m, hm, hf⟩ := h
  obtain ⟨m', hm'⟩ := IsBinaryTensor.exists_tensor (C := C) i (SSet.const z) m
  obtain ⟨v, hv⟩ := IsBinaryTensor.exists_tensor (C := C) i
    (SSet.const z : C.underlying ⟶ C.underlying) (SSet.const x)
  obtain ⟨g', hg'⟩ := IsBinaryTensor.exists_tensor (C := C) i m' (SSet.const y)
  obtain ⟨w, hw⟩ := IsTensor.exists_const hv fun c _ ↦ by
    split_ifs <;> exact ⟨_, .refl _⟩
  have hv' := hv.congr (.refl _) (.refl _) hw
  obtain ⟨t, ht⟩ := IsBinaryTensor.exists_tensor (C := C) i
    (SSet.const w : C.underlying ⟶ C.underlying) (𝟙 _)
  have e₁ : AreEquivalentMaps t m' := (hv'.assoc ht hm).unique hm'
  have e₂ : AreEquivalentMaps g' g := (hm'.assoc hg' hf).unique hg
  exact ⟨w, m', ht.congr (.refl _) (.refl _) e₁, hg'.congr (.refl _) (.refl _) e₂⟩

/-- Tensoring once more on the right. -/
theorem cons_right (h : C.IsTwoSidedTensoring i x y f)
    (hg : C.IsBinaryTensor i f (SSet.const z) g) : ∃ w, C.IsTwoSidedTensoring i x w g := by
  obtain ⟨m, hm, hf⟩ := h
  obtain ⟨v, hv⟩ := IsBinaryTensor.exists_tensor (C := C) i
    (SSet.const y : C.underlying ⟶ C.underlying) (SSet.const z)
  obtain ⟨w, hw⟩ := IsTensor.exists_const hv fun c _ ↦ by
    split_ifs <;> exact ⟨_, .refl _⟩
  exact ⟨w, m, hm, hf.assoc hg (hv.congr (.refl _) (.refl _) hw)⟩

/-- With two directions tensoring on both sides is tensoring on the left. -/
theorem exists_left (h : C.IsTwoSidedTensoring i x y f) {j : Fin n} (hij : i ≠ j) :
    ∃ w, C.IsBinaryTensor i (SSet.const w) (𝟙 _) f := by
  obtain ⟨m, hm, hf⟩ := h
  have hf' := ((hf.comm hij).change_direction i)
  obtain ⟨v, hv⟩ := IsBinaryTensor.exists_tensor (C := C) i
    (SSet.const y : C.underlying ⟶ C.underlying) (SSet.const x)
  obtain ⟨w, hw⟩ := IsTensor.exists_const hv fun c _ ↦ by
    split_ifs <;> exact ⟨_, .refl _⟩
  obtain ⟨t, ht⟩ := IsBinaryTensor.exists_tensor (C := C) i
    (SSet.const w : C.underlying ⟶ C.underlying) (𝟙 _)
  exact ⟨w, ht.congr (.refl _) (.refl _)
    (((hv.congr (.refl _) (.refl _) hw).assoc ht hm).unique hf')⟩

end IsTwoSidedTensoring

end EnMonoidalQuasicategory

end Canon
