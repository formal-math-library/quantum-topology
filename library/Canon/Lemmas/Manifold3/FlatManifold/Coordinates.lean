/-
Coordinates for the groups of two flat three-manifolds.
-/
import Canon.Lemmas.Manifold3.FlatManifold.HalfTurn
import Canon.Manifold3.HantzscheWendt
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# The groups of the half-turn manifold and of the Hantzsche–Wendt manifold

A discrete cocompact group of orientation preserving isometries of three-space that acts freely and
whose rotation parts form a group `ℤ/2` (or `ℤ/2 × ℤ/2`) is determined up to an affine change of
coordinates.

## Main definition

* `Manifold3.FlatManifold.halfTurnRel`: the orbits of the group of the half-turn manifold.

## Main results

* `Manifold3.FlatManifold.exists_homeomorph_halfTurnRel`: coordinates in which the orbits of a group
  with rotation parts `ℤ/2` are those of the group of the half-turn manifold.
* `Manifold3.FlatManifold.exists_homeomorph_hantzscheWendtRel`: coordinates in which the orbits of a
  group with rotation parts `ℤ/2 × ℤ/2` are those of the Hantzsche–Wendt group.
-/

open Module FurtherTheory

namespace Manifold3.FlatManifold

/-- The points `x` and `y` of `ℝ³` lie in one orbit of the group of the half-turn manifold: `y` is
the image of `x` under the identity or the screw motion `(x, y, z) ↦ (x + 1/2, -y, -z)`, followed by
a translation by an integral vector `n`. -/
def halfTurnRel (x y : Fin 3 → ℝ) : Prop :=
  ∃ n : Fin 3 → ℤ, y = ![x 0 + n 0, x 1 + n 1, x 2 + n 2] ∨
    y = ![x 0 + 1 / 2 + n 0, -x 1 + n 1, -x 2 + n 2]

/-- The orbits of the group of the half-turn manifold in shifted coordinates. -/
private theorem halfTurnRel_sub_iff {ξ η α : Fin 3 → ℝ} {m : ℤ} (h : α 0 = m + 1 / 2) :
    halfTurnRel (ξ - ![0, α 1 / 2, α 2 / 2]) (η - ![0, α 1 / 2, α 2 / 2]) ↔
      (∃ k : Fin 3 → ℤ, ∀ j, η j = ξ j + k j) ∨
        ∃ k : Fin 3 → ℤ, ∀ j, η j = ![1, -1, -1] j * ξ j + α j + k j := by
  rw [halfTurnRel, exists_or]
  refine or_congr (exists_congr fun k => ?_) ⟨fun ⟨n, hn⟩ => ⟨n - ![m, 0, 0], ?_⟩,
    fun ⟨k, hk⟩ => ⟨k + ![m, 0, 0], ?_⟩⟩
  · constructor <;> intro h <;> simp [funext_iff, Fin.forall_fin_succ, -Matrix.sub_cons] at h ⊢ <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith [h.1, h.2.1, h.2.2]
  · simp [funext_iff, Fin.forall_fin_succ, -Matrix.sub_cons] at hn ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hn.1, hn.2.1, hn.2.2]
  · simp [funext_iff, Fin.forall_fin_succ, -Matrix.sub_cons] at hk ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hk.1, hk.2.1, hk.2.2]

/-- The orbits of the Hantzsche–Wendt group in shifted coordinates. -/
private theorem hantzscheWendtRel_sub_iff {ξ η α β : Fin 3 → ℝ} {m n k : ℤ} (hα : α 0 = m + 1 / 2)
    (hβ : β 1 = n + 1 / 2) (hαβ : α 2 - β 2 = k + 1 / 2) :
    hantzscheWendtRel (ξ - ![β 0 / 2, α 1 / 2 - 1 / 4, α 2 / 2])
      (η - ![β 0 / 2, α 1 / 2 - 1 / 4, α 2 / 2]) ↔
      (∃ k : Fin 3 → ℤ, ∀ j, η j = ξ j + k j) ∨
      (∃ k : Fin 3 → ℤ, ∀ j, η j = ![1, -1, -1] j * ξ j + α j + k j) ∨
      (∃ k : Fin 3 → ℤ, ∀ j, η j = ![-1, 1, -1] j * ξ j + β j + k j) ∨
        ∃ k : Fin 3 → ℤ, ∀ j, η j = ![1, -1, -1] j * (![-1, 1, -1] j * ξ j + β j) + α j + k j := by
  rw [hantzscheWendtRel, exists_or, exists_or, exists_or]
  refine or_congr (exists_congr fun k => ?_) (or_congr ⟨fun ⟨l, hl⟩ => ⟨l - ![m, 0, 0], ?_⟩,
    fun ⟨l, hl⟩ => ⟨l + ![m, 0, 0], ?_⟩⟩ (or_congr ⟨fun ⟨l, hl⟩ => ⟨l - ![0, n, -k - 1], ?_⟩,
    fun ⟨l, hl⟩ => ⟨l + ![0, n, -k - 1], ?_⟩⟩ ⟨fun ⟨l, hl⟩ => ⟨l - ![m, -n, k], ?_⟩,
    fun ⟨l, hl⟩ => ⟨l + ![m, -n, k], ?_⟩⟩))
  · constructor <;> intro h <;> simp [funext_iff, Fin.forall_fin_succ, -Matrix.sub_cons] at h ⊢ <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith [h.1, h.2.1, h.2.2]
  all_goals
    simp [funext_iff, Fin.forall_fin_succ, -Matrix.sub_cons] at hl ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hl.1, hl.2.1, hl.2.2]

variable {Γ : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))}

/-- Elements with the same rotation part differ by a translation. -/
theorem apply_eq_add_of_rotationPart_eq {f g : Γ} (h : rotationPart Γ f = rotationPart Γ g)
    (x : EuclideanSpace ℝ (Fin 3)) : f.1 x = g.1 x + (f.1 0 - g.1 0) := by
  rw [apply_eq_rotationPart f x, apply_eq_rotationPart g x, h]
  abel

/-- Representatives of the rotation parts and the lattice of translations describe the orbits. -/
theorem exists_apply_eq_iff {ι : Type*}
    {F : ι → EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)} (hF : ∀ i, F i ∈ Γ)
    (hΓ : ∀ f ∈ Γ, ∃ i, ∀ x, f x = F i x + (f 0 - F i 0))
    {b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))}
    (hb : ∀ v, IsometryEquiv.addRight v ∈ Γ ↔ ∃ k : Fin 3 → ℤ, v = ∑ j, (k j : ℝ) • b j)
    (x y : EuclideanSpace ℝ (Fin 3)) : (∃ f ∈ Γ, f x = y) ↔
      ∃ i, ∃ k : Fin 3 → ℤ, ∀ j, b.equivFun y j = b.equivFun (F i x) j + k j := by
  have key : ∀ i (k : Fin 3 → ℤ), (∀ j, b.equivFun y j = b.equivFun (F i x) j + k j) ↔
      y = F i x + ∑ j, (k j : ℝ) • b j := fun i k => by
    have h : b.equivFun (∑ j, (k j : ℝ) • b j) = fun j => (k j : ℝ) := by
      rw [← b.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
    rw [← b.equivFun.injective.eq_iff (a := y), map_add, h, funext_iff]
    rfl
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨i, hi⟩ := hΓ f hf
    have hfi : IsometryEquiv.addRight (f 0 - F i 0) = f * (F i)⁻¹ := IsometryEquiv.ext fun z => by
      rw [IsometryEquiv.mul_apply, hi ((F i)⁻¹ z), IsometryEquiv.apply_inv_self]
      rfl
    obtain ⟨k, hk⟩ := (hb (f 0 - F i 0)).1 (hfi ▸ Γ.mul_mem hf (Γ.inv_mem (hF i)))
    exact ⟨i, k, (key i k).2 (hk ▸ hi x)⟩
  · rintro ⟨i, k, h⟩
    exact ⟨_, Γ.mul_mem ((hb _).2 ⟨k, rfl⟩) (hF i), ((key i k).1 h).symm⟩

/-- A linear map that multiplies the vectors of a basis multiplies the coordinates. -/
theorem equivFun_apply_of_eigen {b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))}
    {A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)} {s : Fin 3 → ℝ}
    (hs : ∀ j, A (b j) = s j • b j) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    b.equivFun (A x) j = s j * b.equivFun x j := by
  have h : (LinearMap.proj j ∘ₗ b.equivFun.toLinearMap) ∘ₗ A.toLinearEquiv.toLinearMap =
      s j • (LinearMap.proj j ∘ₗ b.equivFun.toLinearMap) := b.ext fun i => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      hs, map_smul, LinearMap.smul_apply, LinearMap.proj_apply, Basis.equivFun_self, smul_eq_mul]
    split_ifs with h <;> simp [h]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => L x) h

section Lattice

variable (hdisc : ∀ R : ℝ, {f : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) |
    f ∈ Γ ∧ dist (f 0) 0 ≤ R}.Finite) (hcc : ∃ R : ℝ, ∀ x, ∃ f ∈ Γ, dist x (f 0) ≤ R)

include hdisc hcc

/-- If the translations have integral components along the axis of a half turn, they split into
those along the axis and those across it. -/
theorem exists_basis {A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} (hc : c ≠ 0) (hAc : A c = c)
    (hcΓ : IsometryEquiv.addRight c ∈ Γ)
    (hL : ∀ v, IsometryEquiv.addRight v ∈ Γ → ∃ m : ℤ, v + A v = (2 * m : ℝ) • c) :
    ∃ b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), b 0 = c ∧ A (b 1) = -b 1 ∧ A (b 2) = -b 2 ∧
      ∀ v, IsometryEquiv.addRight v ∈ Γ ↔ ∃ k : Fin 3 → ℤ, v = ∑ j, (k j : ℝ) • b j := by
  have := discreteTopology_translationVectors hdisc
  have : IsZLattice ℝ (translationVectors Γ) := ⟨span_translationVectors hdisc hcc⟩
  have : Module.Free ℤ (translationVectors Γ) := ZLattice.module_free ℝ _
  have : Module.Finite ℤ (translationVectors Γ) := ZLattice.module_finite ℝ _
  let N : Submodule ℤ (translationVectors Γ) := LinearMap.ker
    (((LinearMap.id + A.toLinearEquiv.toLinearMap).restrictScalars ℤ :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℤ] _) ∘ₗ (translationVectors Γ).subtype)
  have hN : ∀ v, v ∈ N ↔ (v : EuclideanSpace ℝ (Fin 3)) + A v = 0 := fun v => Iff.rfl
  obtain ⟨n, ⟨bN⟩⟩ := N.nonempty_basis_of_pid (Free.chooseBasis ℤ (translationVectors Γ))
  let b₀ : Basis (Fin (n + 1)) ℤ (translationVectors Γ) := Basis.mkFinCons ⟨c, hcΓ⟩ bN
    (fun k x hx h => by
      have h' : (k : ℝ) • c + (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
        rw [Int.cast_smul_eq_zsmul]
        exact congrArg Subtype.val h
      have h3 := (hN x).1 hx
      rw [eq_neg_of_add_eq_zero_right h', map_neg, map_smul, hAc] at h3
      have h4 : (2 * k : ℝ) • c = 0 := by
        rw [← neg_eq_zero, ← h3]
        module
      simpa [hc] using h4)
    (fun v => by
      obtain ⟨m, hm⟩ := hL v v.2
      refine ⟨-m, (hN _).2 ?_⟩
      show (v : EuclideanSpace ℝ (Fin 3)) + (-m) • c + A (v + (-m) • c) = 0
      rw [map_add, map_zsmul, hAc, ← Int.cast_smul_eq_zsmul ℝ, add_add_add_comm, hm]
      push_cast
      module)
  have hb : ∀ j, b₀.ofZLatticeBasis ℝ _ j = (b₀ j : EuclideanSpace ℝ (Fin 3)) :=
    b₀.ofZLatticeBasis_apply ℝ _
  obtain rfl : n = 2 := by
    have h := finrank_eq_card_basis (b₀.ofZLatticeBasis ℝ)
    rw [finrank_euclideanSpace_fin, Fintype.card_fin] at h
    omega
  have hsucc : ∀ j : Fin 2, A (b₀ j.succ) = -(b₀ j.succ : EuclideanSpace ℝ (Fin 3)) := fun j => by
    rw [show b₀ j.succ = bN j by simp [b₀]]
    exact eq_neg_of_add_eq_zero_right ((hN _).1 (bN j).2)
  refine ⟨b₀.ofZLatticeBasis ℝ, ?_, ?_, ?_, fun v => ?_⟩
  · rw [hb]
    simp [b₀]
  · rw [hb]
    exact hsucc 0
  · rw [hb]
    exact hsucc 1
  · simp only [hb]
    rw [← mem_translationVectors]
    constructor
    · intro hv
      refine ⟨b₀.repr ⟨v, hv⟩, (congrArg Subtype.val (b₀.sum_repr ⟨v, hv⟩).symm).trans ?_⟩
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun j _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm
    · rintro ⟨k, rfl⟩
      exact Submodule.sum_mem _ fun j _ => by
        rw [Int.cast_smul_eq_zsmul]
        exact (translationVectors Γ).smul_mem _ (b₀ j).2

variable (hfree : ∀ f ∈ Γ, ∀ x, f x = x → f = 1)
  (hdet : ∀ f : Γ, 0 < LinearMap.det
    ((rotationPart Γ f).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _))

include hfree hdet

/-- **The group of the half-turn manifold** is determined by its rotation parts. -/
theorem exists_homeomorph_halfTurnRel
    (hH : Nonempty ((rotationPart Γ).range ≃* Multiplicative (ZMod 2))) :
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 3 → ℝ), ∀ x y,
      (∃ f ∈ Γ, f x = y) ↔ halfTurnRel (T x) (T y) := by
  obtain ⟨e⟩ := hH
  obtain ⟨f₀, hf₀⟩ := (e.symm (Multiplicative.ofAdd 1)).2
  have hcases : ∀ f : Γ, rotationPart Γ f = 1 ∨ rotationPart Γ f = rotationPart Γ f₀ := fun f => by
    have h2 : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
    obtain h | h := h2 (e ⟨_, f, rfl⟩)
    · exact .inl (congrArg Subtype.val (e.map_eq_one_iff.1 h))
    · exact .inr ((congrArg Subtype.val (e.eq_symm_apply.2 h)).trans hf₀.symm)
  have h1 : rotationPart Γ f₀ ≠ 1 := fun h => by
    have h3 : e.symm (Multiplicative.ofAdd 1) = 1 := Subtype.ext (hf₀.symm.trans h)
    rw [MulEquiv.map_eq_one_iff] at h3
    exact absurd h3 (by decide)
  have h2 : ∀ x, rotationPart Γ f₀ (rotationPart Γ f₀ x) = x := fun x => by
    obtain h | h := hcases (f₀ * f₀)
    · rw [map_mul] at h
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) => L x) h
    · rw [map_mul, mul_eq_left] at h
      exact absurd h h1
  obtain ⟨c, hc, hAc, hcΓ, -, hodd, hL⟩ := exists_step hdisc hfree h2 h1 (hdet f₀)
    ⟨f₀, f₀.2, apply_eq_rotationPart f₀⟩
  obtain ⟨b, rfl, hb1, hb2, hb⟩ := exists_basis hdisc hcc hc hAc hcΓ hL
  obtain ⟨m, hm⟩ := hodd f₀ f₀.2 (apply_eq_rotationPart f₀)
  have hρ := equivFun_apply_of_eigen (b := b) (A := rotationPart Γ f₀) (s := ![1, -1, -1])
    (by simp [Fin.forall_fin_succ, hAc, hb1, hb2])
  have hρ₀ : ∀ x j, b.equivFun (f₀.1 x) j =
      ![1, -1, -1] j * b.equivFun x j + b.equivFun (f₀.1 0) j := fun x j => by
    rw [apply_eq_rotationPart f₀ x, map_add, Pi.add_apply, hρ]
  have hm' : b.equivFun (f₀.1 0) 0 = m + 1 / 2 := by
    have h := congrFun (congrArg b.equivFun hm) 0
    rw [map_add, Pi.add_apply, hρ, map_smul, Pi.smul_apply, Basis.equivFun_self, if_pos rfl,
      Matrix.cons_val_zero, smul_eq_mul] at h
    linarith
  let T : EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 3 → ℝ) := b.equivFunL.toHomeomorph.trans
    (Homeomorph.subRight ![0, b.equivFun (f₀.1 0) 1 / 2, b.equivFun (f₀.1 0) 2 / 2])
  refine ⟨T, fun x y => (exists_apply_eq_iff (F := ![1, f₀.1]) ?_ ?_ hb x y).trans ?_⟩
  · simp [Fin.forall_fin_two, Γ.one_mem]
  · intro f hf
    obtain h | h := hcases ⟨f, hf⟩
    · exact ⟨0, apply_eq_add_of_rotationPart_eq (f := ⟨f, hf⟩) (g := 1) (h.trans (map_one _).symm)⟩
    · exact ⟨1, apply_eq_add_of_rotationPart_eq (f := ⟨f, hf⟩) h⟩
  · refine Fin.exists_fin_two.trans (Iff.trans ?_ (halfTurnRel_sub_iff hm').symm)
    exact or_congr Iff.rfl (exists_congr fun k => forall_congr' fun j => by
      rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, hρ₀]
      rfl)

omit hdisc hcc hfree hdet in
/-- Of two different commuting half turns each inverts the axis of the other. -/
theorem apply_axis_eq_neg {A B : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA2 : ∀ x, A (A x) = x) (hB2 : ∀ x, B (B x) = x) (hAB : ∀ x, A (B x) = B (A x)) (hne : A ≠ B)
    {c d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0) (hAc : A c = c) (hBd : B d = d)
    (hA : ∀ x, ∃ r : ℝ, x + A x = r • c) (hB : ∀ x, ∃ r : ℝ, x + B x = r • d) : A d = -d := by
  obtain ⟨r, hr⟩ := hB (A d)
  have h1 : A d = (r / 2) • d := by
    rw [← hAB, hBd] at hr
    rw [div_eq_inv_mul, mul_smul, ← hr]
    module
  have h2 : (r / 2) * (r / 2) = 1 := by
    have h3 := hA2 d
    rw [h1, map_smul, h1, smul_smul] at h3
    exact smul_left_injective ℝ hd (h3.trans (one_smul ℝ d).symm)
  obtain h3 | h3 := mul_self_eq_one_iff.1 h2
  · exfalso
    rw [h3, one_smul] at h1
    obtain ⟨s, hs⟩ := hA d
    have hdc : d = (s / 2) • c := by
      rw [h1] at hs
      rw [div_eq_inv_mul, mul_smul, ← hs]
      module
    refine hne (LinearIsometryEquiv.ext fun x => ?_)
    obtain ⟨t, ht⟩ := hA x
    obtain ⟨t', ht'⟩ := hB x
    -- the two half turns have the same axis, and differ by a vector `τ • c` on it
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, B x = A x + τ • c := by
      refine ⟨t' * (s / 2) - t, ?_⟩
      rw [sub_smul, mul_smul, ← hdc, ← ht, ← ht']
      abel
    have hs0 : s / 2 ≠ 0 := fun h => hd (by rw [hdc, h, zero_smul])
    have hBc : B c = c := by
      rw [hdc, map_smul] at hBd
      exact smul_right_injective _ hs0 hBd
    have h4 := hAB x
    rw [hτ, map_add, hA2, map_smul, hAc, ← sub_eq_iff_eq_add.2 hτ, map_sub, hB2, map_smul, hBc,
      ← sub_eq_zero, add_sub_sub_cancel, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h4
    rw [hτ, h4, add_zero]
  · rw [h1, h3, neg_one_smul]

omit hcc in
/-- **The Hantzsche–Wendt group** is determined by its rotation parts. -/
theorem exists_homeomorph_hantzscheWendtRel
    (hH : Nonempty ((rotationPart Γ).range ≃* Multiplicative (ZMod 2 × ZMod 2))) :
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 3 → ℝ), ∀ x y,
      (∃ f ∈ Γ, f x = y) ↔ hantzscheWendtRel (T x) (T y) := by
  obtain ⟨e⟩ := hH
  obtain ⟨f, hf⟩ := (e.symm (Multiplicative.ofAdd (1, 0))).2
  obtain ⟨g, hg⟩ := (e.symm (Multiplicative.ofAdd (0, 1))).2
  have hfg : rotationPart Γ (f * g) = e.symm (Multiplicative.ofAdd (1, 1)) := by
    rw [map_mul, hf, hg, ← Subgroup.coe_mul, ← map_mul]
    rfl
  have hcases : ∀ h : Γ, rotationPart Γ h = 1 ∨ rotationPart Γ h = rotationPart Γ f ∨
      rotationPart Γ h = rotationPart Γ g ∨ rotationPart Γ h = rotationPart Γ (f * g) := fun h => by
    have h4 : ∀ z : Multiplicative (ZMod 2 × ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd (1, 0) ∨
      z = Multiplicative.ofAdd (0, 1) ∨ z = Multiplicative.ofAdd (1, 1) := by decide
    refine (h4 (e ⟨_, h, rfl⟩)).imp (fun h => congrArg Subtype.val (e.map_eq_one_iff.1 h))
      (Or.imp (fun h => ?_) (Or.imp (fun h => ?_) fun h => ?_))
    · exact (congrArg Subtype.val (e.eq_symm_apply.2 h)).trans hf.symm
    · exact (congrArg Subtype.val (e.eq_symm_apply.2 h)).trans hg.symm
    · exact (congrArg Subtype.val (e.eq_symm_apply.2 h)).trans hfg.symm
  have hne : ∀ {h : Γ} {z : Multiplicative (ZMod 2 × ZMod 2)}, rotationPart Γ h = e.symm z →
      z ≠ 1 → rotationPart Γ h ≠ 1 := fun hz hz1 h => hz1 (by
    have h3 : e.symm _ = 1 := Subtype.ext (hz.symm.trans h)
    rwa [MulEquiv.map_eq_one_iff] at h3)
  have hsq : ∀ {h : Γ} {z : Multiplicative (ZMod 2 × ZMod 2)}, rotationPart Γ h = e.symm z →
      ∀ x, rotationPart Γ h (rotationPart Γ h x) = x := fun {h z} hz x => by
    have h3 : ∀ z : Multiplicative (ZMod 2 × ZMod 2), z * z = 1 := by decide
    have h4 : rotationPart Γ h * rotationPart Γ h = 1 := by
      rw [hz, ← Subgroup.coe_mul, ← map_mul, h3, map_one, Subgroup.coe_one]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) => L x) h4
  have hcomm : ∀ {h k : Γ} {z w : Multiplicative (ZMod 2 × ZMod 2)}, rotationPart Γ h = e.symm z →
      rotationPart Γ k = e.symm w → ∀ x, rotationPart Γ h (rotationPart Γ k x) =
        rotationPart Γ k (rotationPart Γ h x) := fun {h k z w} hz hw x => by
    have h4 : rotationPart Γ h * rotationPart Γ k = rotationPart Γ k * rotationPart Γ h := by
      rw [hz, hw, ← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_mul, ← map_mul, mul_comm]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) => L x) h4
  have hne' : ∀ {h k : Γ} {z w : Multiplicative (ZMod 2 × ZMod 2)}, rotationPart Γ h = e.symm z →
      rotationPart Γ k = e.symm w → z ≠ w → rotationPart Γ h ≠ rotationPart Γ k :=
    fun hz hw hzw h => hzw (e.symm.injective (Subtype.ext (hz.symm.trans (h.trans hw))))
  obtain ⟨c₀, h0, hA0, h0Γ, hA, hAodd, hAL⟩ := exists_step hdisc hfree (hsq hf)
    (hne hf (by decide)) (hdet f) ⟨f, f.2, apply_eq_rotationPart f⟩
  obtain ⟨c₁, h1, hB1, h1Γ, hB, hBodd, hBL⟩ := exists_step hdisc hfree (hsq hg)
    (hne hg (by decide)) (hdet g) ⟨g, g.2, apply_eq_rotationPart g⟩
  obtain ⟨c₂, h2, hC2, h2Γ, hC, hCodd, hCL⟩ := exists_step hdisc hfree (hsq hfg)
    (hne hfg (by decide)) (hdet (f * g)) ⟨(f * g :), (f * g).2, apply_eq_rotationPart (f * g)⟩
  have hA1 := apply_axis_eq_neg (hsq hf) (hsq hg) (hcomm hf hg) (hne' hf hg (by decide)) h1 hA0 hB1
    hA hB
  have hA2 := apply_axis_eq_neg (hsq hf) (hsq hfg) (hcomm hf hfg) (hne' hf hfg (by decide)) h2 hA0
    hC2 hA hC
  have hB0 := apply_axis_eq_neg (hsq hg) (hsq hf) (hcomm hg hf) (hne' hg hf (by decide)) h0 hB1 hA0
    hB hA
  have hB2 := apply_axis_eq_neg (hsq hg) (hsq hfg) (hcomm hg hfg) (hne' hg hfg (by decide)) h2 hB1
    hC2 hB hC
  have hC0 := apply_axis_eq_neg (hsq hfg) (hsq hf) (hcomm hfg hf) (hne' hfg hf (by decide)) h0 hC2
    hA0 hC hA
  have hC1 := apply_axis_eq_neg (hsq hfg) (hsq hg) (hcomm hfg hg) (hne' hfg hg (by decide)) h1 hC2
    hB1 hC hB
  have hsA : ∀ j, rotationPart Γ f (![c₀, c₁, c₂] j) =
      (![1, -1, -1] : Fin 3 → ℝ) j • ![c₀, c₁, c₂] j := by
    simp [Fin.forall_fin_succ, hA0, hA1, hA2]
  have hsB : ∀ j, rotationPart Γ g (![c₀, c₁, c₂] j) =
      (![-1, 1, -1] : Fin 3 → ℝ) j • ![c₀, c₁, c₂] j := by
    simp [Fin.forall_fin_succ, hB0, hB1, hB2]
  have hsC : ∀ j, rotationPart Γ (f * g) (![c₀, c₁, c₂] j) =
      (![-1, -1, 1] : Fin 3 → ℝ) j • ![c₀, c₁, c₂] j := by
    simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, hC0, hC1, hC2]
    simp
  have hli : LinearIndependent ℝ ![c₀, c₁, c₂] := by
    rw [Fintype.linearIndependent_iff]
    intro r hr
    have key : ∀ {h : Γ} {s : Fin 3 → ℝ}, (∀ j, rotationPart Γ h (![c₀, c₁, c₂] j) =
        s j • ![c₀, c₁, c₂] j) → ∑ j, (r j * (1 + s j)) • ![c₀, c₁, c₂] j = 0 := fun {h s} hs => by
      have h3 := congrArg (fun v => v + rotationPart Γ h v) hr
      simp only [map_sum, map_smul, hs, map_zero, add_zero] at h3
      rw [← h3, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by module
    have e0 := key hsA
    have e1 := key hsB
    have e2 := key hsC
    simp [Fin.sum_univ_three, h0, h1, h2] at e0 e1 e2
    exact Fin.forall_fin_succ.2 ⟨e0, Fin.forall_fin_two.2 ⟨e1, e2⟩⟩
  obtain ⟨b, hbc⟩ : ∃ b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), ⇑b = ![c₀, c₁, c₂] :=
    ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp), by simp⟩
  rw [← hbc] at hsA hsB hsC
  have hρA := equivFun_apply_of_eigen hsA
  have hρB := equivFun_apply_of_eigen hsB
  have hρC := equivFun_apply_of_eigen hsC
  have hcoord : ∀ {h : Γ} {s : Fin 3 → ℝ} {i : Fin 3} {v : EuclideanSpace ℝ (Fin 3)} {r : ℝ},
      (∀ x j, b.equivFun (rotationPart Γ h x) j = s j * b.equivFun x j) → s i = 1 →
        v + rotationPart Γ h v = r • b i → b.equivFun v i = r / 2 := fun {h s i v r} hs hi hv => by
    have h3 := congrFun (congrArg b.equivFun hv) i
    rw [map_add, Pi.add_apply, hs, hi, map_smul, Pi.smul_apply, Basis.equivFun_self, if_pos rfl,
      smul_eq_mul] at h3
    linarith
  have hb0 : b 0 = c₀ := congrFun hbc 0
  have hb1 : b 1 = c₁ := congrFun hbc 1
  have hb2 : b 2 = c₂ := congrFun hbc 2
  rw [← hb0] at hAodd hAL h0Γ
  rw [← hb1] at hBodd hBL h1Γ
  rw [← hb2] at hCodd hCL h2Γ
  have hb : ∀ v, IsometryEquiv.addRight v ∈ Γ ↔ ∃ k : Fin 3 → ℤ, v = ∑ j, (k j : ℝ) • b j := by
    refine fun v => ⟨fun hv => ?_, ?_⟩
    · obtain ⟨m₀, hm₀⟩ := hAL v hv
      obtain ⟨m₁, hm₁⟩ := hBL v hv
      obtain ⟨m₂, hm₂⟩ := hCL v hv
      refine ⟨![m₀, m₁, m₂], (b.sum_equivFun v).symm.trans ?_⟩
      rw [Fin.sum_univ_three, Fin.sum_univ_three, hcoord hρA rfl hm₀, hcoord hρB rfl hm₁,
        hcoord hρC rfl hm₂]
      simp
    · rintro ⟨k, rfl⟩
      have h3 : ∀ j, b j ∈ translationVectors Γ := Fin.forall_fin_succ.2
        ⟨h0Γ, Fin.forall_fin_two.2 ⟨h1Γ, h2Γ⟩⟩
      exact Submodule.sum_mem (translationVectors Γ) fun j _ => by
        rw [Int.cast_smul_eq_zsmul]
        exact (translationVectors Γ).smul_mem _ (h3 j)
  obtain ⟨m, hm⟩ := hAodd f f.2 (apply_eq_rotationPart f)
  obtain ⟨n, hn⟩ := hBodd g g.2 (apply_eq_rotationPart g)
  obtain ⟨k, hk⟩ := hCodd (f * g :) (f * g).2 (apply_eq_rotationPart (f * g))
  have hf3 : ∀ x j, b.equivFun (f.1 x) j =
      ![1, -1, -1] j * b.equivFun x j + b.equivFun (f.1 0) j := fun x j => by
    rw [apply_eq_rotationPart f x, map_add, Pi.add_apply, hρA]
  have hg3 : ∀ x j, b.equivFun (g.1 x) j =
      ![-1, 1, -1] j * b.equivFun x j + b.equivFun (g.1 0) j := fun x j => by
    rw [apply_eq_rotationPart g x, map_add, Pi.add_apply, hρB]
  have hα : b.equivFun (f.1 0) 0 = m + 1 / 2 := by
    rw [hcoord hρA rfl hm]
    ring
  have hβ : b.equivFun (g.1 0) 1 = n + 1 / 2 := by
    rw [hcoord hρB rfl hn]
    ring
  have hγ : b.equivFun (f.1 0) 2 - b.equivFun (g.1 0) 2 = k + 1 / 2 := by
    have h3 := hcoord hρC rfl hk
    rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, hf3] at h3
    simp only [Matrix.cons_val] at h3
    linarith
  let T : EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 3 → ℝ) := b.equivFunL.toHomeomorph.trans
    (Homeomorph.subRight ![b.equivFun (g.1 0) 0 / 2, b.equivFun (f.1 0) 1 / 2 - 1 / 4,
      b.equivFun (f.1 0) 2 / 2])
  refine ⟨T, fun x y => (exists_apply_eq_iff (F := ![1, f.1, g.1, f.1 * g.1]) ?_ ?_ hb x y).trans
    (Iff.trans ?_ (hantzscheWendtRel_sub_iff hα hβ hγ).symm)⟩
  · simp [Fin.forall_fin_succ, Γ.one_mem, Γ.mul_mem]
  · intro h hh
    obtain h3 | h3 | h3 | h3 := hcases ⟨h, hh⟩
    · exact ⟨0, apply_eq_add_of_rotationPart_eq (f := ⟨h, hh⟩) (g := 1) (h3.trans (map_one _).symm)⟩
    · exact ⟨1, apply_eq_add_of_rotationPart_eq (f := ⟨h, hh⟩) h3⟩
    · exact ⟨2, apply_eq_add_of_rotationPart_eq (f := ⟨h, hh⟩) h3⟩
    · exact ⟨3, apply_eq_add_of_rotationPart_eq (f := ⟨h, hh⟩) h3⟩
  · have h3 : ∀ j, b.equivFun ((f.1 * g.1) x) j = ![1, -1, -1] j * (![-1, 1, -1] j *
        b.equivFun x j + b.equivFun (g.1 0) j) + b.equivFun (f.1 0) j := fun j => by
      rw [IsometryEquiv.mul_apply, hf3, hg3]
    constructor
    · rintro ⟨i, l, hl⟩
      fin_cases i
      · exact .inl ⟨l, hl⟩
      · exact .inr (.inl ⟨l, fun j => (hl j).trans (congrArg (· + (l j : ℝ)) (hf3 x j))⟩)
      · exact .inr (.inr (.inl ⟨l, fun j => (hl j).trans (congrArg (· + (l j : ℝ)) (hg3 x j))⟩))
      · exact .inr (.inr (.inr ⟨l, fun j => (hl j).trans (congrArg (· + (l j : ℝ)) (h3 j))⟩))
    · rintro (⟨l, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩)
      · exact ⟨0, l, hl⟩
      · exact ⟨1, l, fun j => (hl j).trans (congrArg (· + (l j : ℝ)) (hf3 x j)).symm⟩
      · exact ⟨2, l, fun j => (hl j).trans (congrArg (· + (l j : ℝ)) (hg3 x j)).symm⟩
      · exact ⟨3, l, fun j => (hl j).trans (congrArg (· + (l j : ℝ)) (h3 j)).symm⟩

end Lattice

end Manifold3.FlatManifold
