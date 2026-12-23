/-
Commutativity of the algebras at the twist free vertices.
-/
import Canon.Lemmas.Ostrik.DiagramVertex
import Canon.Lemmas.Ostrik.RigidAlgebra.EndProducts
import Canon.Lemmas.Ostrik.RigidAlgebra.Twist

/-!
# Commutativity at level `K`

Let `s = exp (π i / (2 (K + 2)))` and let `A` be an algebra in the Verlinde category at `s` whose
components `W c` are, once each, those at the returns of the walk of a twist free vertex
(`SmallNormGraph.ReturnSteps`), and in which products of non-zero morphisms are not zero.

* `TensorCat.Ostrik.commute_weylSeq_self`: a component commutes with itself if the braiding is
  trivial on its channels that occur in `A`.
* `TensorCat.Ostrik.isCommMonObj_of_returnSteps`: `A` is commutative.

For `E₈` the generators are the components `x` of weight `10` and `z` of weight `28`. The scalar
of commutation of `x` with `z` is multiplicative, and it is `1` because the square of `x` does
not lie in the unit alone.
-/

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory MonObj QuantumSl2
  QuantumSl2.WeightModuleB

namespace TensorCat.Ostrik

variable {K : ℕ} {s : ℂˣ}
  (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * ((K : ℂ) + 2))))
  (hℓ : 2 ≤ K + 2) (hp : IsPrimitiveRoot ((s : ℂ) ^ 4) (K + 2))
  {A : VerlindeCat s} [MonObj A]

include hℓ hp

omit [MonObj A] in
/-- A morphism out of a component that does not occur is zero. -/
theorem eq_zero_of_weylSeq {c : ℕ} (hc : c ≤ K) {Z : VerlindeCat s}
    (h : Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ Z) = 0)
    (f : VerlindeCat.weylSeq hℓ hp c ⟶ Z) : f = 0 := by
  have := VerlindeCat.finite_hom_weylSeq hℓ hp K rfl c hc Z
  have := Module.finrank_zero_iff.1 h
  exact Subsingleton.elim _ _

omit [MonObj A] in
/-- A component that occurs once is spanned by any non-zero morphism. -/
theorem exists_eq_smul_of_weylSeq {c : ℕ} (hc : c ≤ K) {Z : VerlindeCat s}
    (h : Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ Z) ≤ 1)
    {x : VerlindeCat.weylSeq hℓ hp c ⟶ Z} (hx : x ≠ 0) (g : VerlindeCat.weylSeq hℓ hp c ⟶ Z) :
    ∃ r : ℂ, g = r • x := by
  have := VerlindeCat.finite_hom_weylSeq hℓ hp K rfl c hc Z
  have h1 : Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ Z) = 1 :=
    h.antisymm (Nat.one_le_iff_ne_zero.2 fun h0 => hx (eq_zero_of_weylSeq hℓ hp hc h0 x))
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' x hx).1 h1 g
  exact ⟨r, hr.symm⟩

omit [MonObj A] in
/-- A non-zero morphism is non-zero on some component. -/
theorem exists_weylSeq_comp_ne_zero {Y Z : VerlindeCat s} {F : Y ⟶ Z} (hF : F ≠ 0) :
    ∃ (c : Fin (K + 1)) (f : VerlindeCat.weylSeq hℓ hp c ⟶ Y), f ≫ F ≠ 0 := by
  obtain ⟨D⟩ := VerlindeCat.nonempty_decomposition_weylSeq hℓ hp K rfl Y
  by_contra hall
  simp only [not_exists, not_not] at hall
  refine hF ?_
  rw [← Category.id_comp F, ← D.total, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun j _ => by rw [Category.assoc, hall _ (D.ι j), Limits.comp_zero]

omit [MonObj A] in
/-- The channels of `W a ⊗ W b` allowed by a non-zero morphism. -/
theorem fusion_of_ne_zero {a b c : ℕ} (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K)
    {f : VerlindeCat.weylSeq hℓ hp c ⟶
      VerlindeCat.weylSeq hℓ hp a ⊗ VerlindeCat.weylSeq hℓ hp b} (hf : f ≠ 0) :
    a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * K ∧ (a + b + c) % 2 = 0 := by
  by_contra hcon
  exact hf (eq_zero_of_weylSeq hℓ hp hc
    ((VerlindeCat.finrank_hom_weylSeq_tensor hℓ hp K rfl a b c ha hb hc).trans (if_neg hcon)) f)

/-- **A component commutes with itself** if the braiding is trivial on each of its channels that
occurs in the algebra. -/
theorem commute_weylSeq_self {a : ℕ} (ha : a ≤ K)
    (h : ∀ j ≤ a, 2 * a - 2 * j ≤ K → 2 * a + (2 * a - 2 * j) ≤ 2 * K →
      Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp (2 * a - 2 * j) ⟶ A) ≠ 0 →
        channelScalar s a j = 1)
    (x : VerlindeCat.weylSeq hℓ hp a ⟶ A) : Commute x x := by
  obtain ⟨D⟩ := VerlindeCat.nonempty_decomposition_weylSeq hℓ hp K rfl
    (VerlindeCat.weylSeq hℓ hp a ⊗ VerlindeCat.weylSeq hℓ hp a)
  have hsum : ∀ F : VerlindeCat.weylSeq hℓ hp a ⊗ VerlindeCat.weylSeq hℓ hp a ⟶ A,
      F = ∑ t, D.π t ≫ D.ι t ≫ F := fun F => by
    conv_lhs => rw [← Category.id_comp F, ← D.total, Preadditive.sum_comp]
    simp only [Category.assoc]
  unfold Commute
  refine (hsum _).trans ((Finset.sum_congr rfl fun t _ => ?_).trans (hsum _).symm)
  congr 1
  have hc : (D.idx t : ℕ) ≤ K := by omega
  by_cases hι : D.ι t = 0
  · rw [hι, Limits.zero_comp, Limits.zero_comp]
  by_cases hA : Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp (D.idx t) ⟶ A) = 0
  · exact (eq_zero_of_weylSeq hℓ hp hc hA _).trans (eq_zero_of_weylSeq hℓ hp hc hA _).symm
  obtain ⟨-, -, hle, hsum, hpar⟩ := fusion_of_ne_zero hℓ hp ha ha hc hι
  obtain ⟨j, hj⟩ : ∃ j, (D.idx t : ℕ) = 2 * a - 2 * j ∧ j ≤ a :=
    ⟨a - (D.idx t : ℕ) / 2, by omega, by omega⟩
  have h1 : channelScalar s a j = 1 :=
    h j hj.2 (by omega) (by omega) (by rw [← hj.1]; exact hA)
  rw [← Category.assoc, comp_braiding_weylSeq hℓ hp (c := (D.idx t : ℕ)) (j := j) (by omega)
    hj.2 ha hc (D.ι t), h1, one_smul]

/-- An algebra is commutative if its non-zero components of positive weight commute. -/
theorem isCommMonObj_of_components (h0 : Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp 0 ⟶ A) = 1)
    (h : ∀ c d : ℕ, c ≤ K → d ≤ K → c ≠ 0 → d ≠ 0 →
      ∀ (g : VerlindeCat.weylSeq hℓ hp c ⟶ A) (g' : VerlindeCat.weylSeq hℓ hp d ⟶ A),
        g ≠ 0 → g' ≠ 0 → Commute g g') : IsCommMonObj A := by
  obtain ⟨e⟩ := VerlindeCat.nonempty_weylSeq_zero_iso hℓ hp
  have hη : e.hom ≫ η[A] ≠ 0 := fun h' => by
    have hη0 : η[A] = 0 := by
      rw [← cancel_epi e.hom, h', Limits.comp_zero]
    have hid : 𝟙 A = 0 := by
      rw [← cancel_epi (λ_ A).hom, Category.comp_id, ← MonObj.one_mul, hη0,
        MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
    have : Subsingleton (VerlindeCat.weylSeq hℓ hp 0 ⟶ A) := ⟨fun f g => by
      rw [← Category.comp_id f, ← Category.comp_id g, hid, Limits.comp_zero, Limits.comp_zero]⟩
    rw [Module.finrank_zero_of_subsingleton] at h0
    exact zero_ne_one h0
  have hunit : ∀ g : VerlindeCat.weylSeq hℓ hp 0 ⟶ A, ∃ r : ℂ, g = r • (e.hom ≫ η[A]) :=
    exists_eq_smul_of_weylSeq hℓ hp (Nat.zero_le _) h0.le hη
  obtain ⟨D⟩ := VerlindeCat.nonempty_decomposition_weylSeq hℓ hp K rfl A
  refine isCommMonObj_of_decomposition D fun i j => ?_
  have key : ∀ (c d : ℕ) (g : VerlindeCat.weylSeq hℓ hp c ⟶ A)
      (g' : VerlindeCat.weylSeq hℓ hp d ⟶ A), c ≤ K → d ≤ K → Commute g g' := by
    intro c d g g' hc hd
    by_cases hg : g = 0
    · subst hg
      simp [Commute]
    by_cases hg' : g' = 0
    · subst hg'
      simp [Commute]
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨r, rfl⟩ := hunit g
      simpa using ((commute_one_left g').comp_left e.hom).smul r (1 : ℂ)
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨r, rfl⟩ := hunit g'
      simpa using ((commute_one_right g).comp_right e.hom).smul (1 : ℂ) r
    exact h c d hc hd hc0 hd0 g g' hg hg'
  exact key _ _ _ _ (by omega) (by omega)

omit [MonObj A] in
/-- The twist of a component is trivial when `4 (K + 2)` divides `c (c + 2)`. -/
theorem twist_weylSeq_eq_id (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * ((K : ℂ) + 2))))
    {c : ℕ} (hc : c ≤ K) (h : 4 * (K + 2) ∣ c * (c + 2)) :
    (VerlindeCat.twist s).hom.app (VerlindeCat.weylSeq hℓ hp c) =
      𝟙 (VerlindeCat.weylSeq hℓ hp c) := by
  rw [twist_weylSeq hℓ hp (by omega), (isPrimitiveRoot_level hs).pow_eq_one_iff_dvd _ |>.2 h,
    one_smul]

include hs

/-- At level `28` the components of weights `10` and `28` commute if every product of non-zero
morphisms is non-zero and the components are those of `E₈`. -/
theorem commute_ten_twentyEight (hK : K = 28)
    (hA : ∀ c ≤ K, (Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ A) ≠ 0 ↔
      c = 0 ∨ c = 10 ∨ c = 18 ∨ c = 28) ∧
        Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ A) ≤ 1)
    (hdom : ∀ {X Y : VerlindeCat s} {g : X ⟶ A} {g' : Y ⟶ A}, g ≠ 0 → g' ≠ 0 →
      (g ⊗ₘ g') ≫ μ[A] ≠ 0)
    {x : VerlindeCat.weylSeq hℓ hp 10 ⟶ A} {z : VerlindeCat.weylSeq hℓ hp 28 ⟶ A}
    (hx : x ≠ 0) (hz : z ≠ 0) :
    Commute x z ∧ Commute z x := by
  have := VerlindeCat.isFusion hℓ hp
  subst hK
  have hzz : Commute z z := commute_weylSeq_self hℓ hp (by omega) (fun j hj _ hle _ => by
    obtain rfl : j = 28 := by omega
    exact channelScalar_eq_one (zpow_two_level hs) (n := -14) (by norm_num) (by decide)) z
  have hle1 : ∀ c ≤ 28, Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ A) ≤ 1 :=
    fun c hc => (hA c hc).2
  -- the scalar of commutation
  obtain ⟨l, hl⟩ : ∃ l : ℂ, (β_ (VerlindeCat.weylSeq hℓ hp 10) (VerlindeCat.weylSeq hℓ hp 28)).hom ≫
      (z ⊗ₘ x) ≫ μ[A] = l • ((x ⊗ₘ z) ≫ μ[A]) := by
    obtain ⟨D⟩ := VerlindeCat.nonempty_decomposition_weylSeq hℓ hp 28 rfl
      (VerlindeCat.weylSeq hℓ hp 10 ⊗ VerlindeCat.weylSeq hℓ hp 28)
    have : ∀ c : Fin (28 + 1), Module.Finite ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ A) := fun c =>
      VerlindeCat.finite_hom_weylSeq hℓ hp 28 rfl c (by omega) A
    have hdim : Module.finrank ℂ
        (VerlindeCat.weylSeq hℓ hp 10 ⊗ VerlindeCat.weylSeq hℓ hp 28 ⟶ A) ≤ 1 := by
      have oW := VerlindeCat.homOrthogonal_weylSeq hℓ hp 28 rfl
      have sW := fun (c : Fin (28 + 1)) (f : VerlindeCat.weylSeq hℓ hp c ⟶ _) =>
        VerlindeCat.end_weylSeq hℓ hp c f
      have nW := VerlindeCat.id_weylSeq_ne_zero hℓ hp 28 rfl
      rw [D.finrank_hom_eq_sum_mul oW sW nW A, Finset.sum_eq_single (18 : Fin (28 + 1))
        (fun c _ hc => by
          rw [D.finrank_hom_comm oW sW nW c, VerlindeCat.finrank_hom_weylSeq_tensor hℓ hp 28 rfl
            10 28 c (by omega) (by omega) (by omega), if_neg (fun h => hc (Fin.ext (by
              simp only [show ((18 : Fin (28 + 1)) : ℕ) = 18 from rfl]; omega))), zero_mul])
        (fun e => absurd (Finset.mem_univ _) e), D.finrank_hom_comm oW sW nW,
        VerlindeCat.finrank_hom_weylSeq_tensor hℓ hp 28 rfl 10 28 _ (by omega) (by omega)
          (by omega)]
      have := hle1 ((18 : Fin (28 + 1)) : ℕ) (by omega)
      split_ifs <;> omega
    have : Module.Finite ℂ (VerlindeCat.weylSeq hℓ hp 10 ⊗ VerlindeCat.weylSeq hℓ hp 28 ⟶ A) :=
      IsLocallyFinite.finite_hom _ _
    have h1 : Module.finrank ℂ
        (VerlindeCat.weylSeq hℓ hp 10 ⊗ VerlindeCat.weylSeq hℓ hp 28 ⟶ A) = 1 := by
      refine hdim.antisymm (Nat.one_le_iff_ne_zero.2 fun h0 => hdom hx hz ?_)
      have := Module.finrank_zero_iff.1 h0
      exact Subsingleton.elim _ _
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ (hdom hx hz)).1 h1
      ((β_ _ _).hom ≫ (z ⊗ₘ x) ≫ μ[A])
    exact ⟨r, hr.symm⟩
  have hl0 : l ≠ 0 := by
    intro h
    subst h
    rw [zero_smul] at hl
    exact hdom hz hx (by rw [← cancel_epi (β_ _ _).hom, hl, Limits.comp_zero])
  -- the square of `x` is not in the unit alone
  obtain ⟨e⟩ := VerlindeCat.nonempty_weylSeq_zero_iso hℓ hp
  have hxx := hdom hx hx
  obtain ⟨c, f, hfc, hf⟩ : ∃ (c : ℕ) (f : VerlindeCat.weylSeq hℓ hp c ⟶
      VerlindeCat.weylSeq hℓ hp 10 ⊗ VerlindeCat.weylSeq hℓ hp 10),
      (c = 10 ∨ c = 18) ∧ f ≫ (x ⊗ₘ x) ≫ μ[A] ≠ 0 := by
    by_contra hall
    obtain ⟨D⟩ := VerlindeCat.nonempty_decomposition_weylSeq hℓ hp 28 rfl
      (VerlindeCat.weylSeq hℓ hp 10 ⊗ VerlindeCat.weylSeq hℓ hp 10)
    have hexp : ∀ t, ∃ φ : VerlindeCat.weylSeq hℓ hp (D.idx t) ⟶ 𝟙_ (VerlindeCat s),
        D.ι t ≫ (x ⊗ₘ x) ≫ μ[A] = φ ≫ η[A] := fun t => by
      by_cases hne : D.ι t ≫ (x ⊗ₘ x) ≫ μ[A] = 0
      · exact ⟨0, hne.trans Limits.zero_comp.symm⟩
      have hc : (D.idx t : ℕ) ≤ 28 := by omega
      have hin := (hA _ hc).1.1 fun h0 => hne (eq_zero_of_weylSeq hℓ hp hc h0 _)
      have hι : D.ι t ≠ 0 := fun h => hne (by rw [h, Limits.zero_comp])
      have hfus := fusion_of_ne_zero hℓ hp (by omega) (by omega) hc hι
      have h0 : D.idx t = 0 := by
        rcases hin with h | h | h | h
        · exact Fin.ext h
        · exact (hall ⟨_, D.ι t, Or.inl h, hne⟩).elim
        · exact (hall ⟨_, D.ι t, Or.inr h, hne⟩).elim
        · omega
      have hη : eqToHom (congrArg (fun i : Fin (28 + 1) => VerlindeCat.weylSeq hℓ hp i) h0) ≫
          e.hom ≫ η[A] ≠ 0 := fun h => by
        have hη0 : η[A] = 0 := by
          rw [← cancel_epi e.hom, ← cancel_epi (eqToHom (congrArg
            (fun i : Fin (28 + 1) => VerlindeCat.weylSeq hℓ hp i) h0)), h, Limits.comp_zero,
            Limits.comp_zero]
        refine hx ?_
        rw [← cancel_epi (λ_ _).hom, ← leftUnitor_naturality, ← MonObj.one_mul, hη0,
          MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero,
          Limits.comp_zero]
      obtain ⟨r, hr⟩ := exists_eq_smul_of_weylSeq hℓ hp hc (hle1 _ hc) hη
        (D.ι t ≫ (x ⊗ₘ x) ≫ μ[A])
      exact ⟨r • (eqToHom (congrArg (fun i : Fin (28 + 1) => VerlindeCat.weylSeq hℓ hp i) h0) ≫
        e.hom), by rw [hr, Linear.smul_comp, Category.assoc]⟩
    choose φ hφ using hexp
    have hsum : (x ⊗ₘ x) ≫ μ[A] = (∑ t, D.π t ≫ φ t) ≫ η[A] := by
      conv_lhs => rw [← Category.id_comp ((x ⊗ₘ x) ≫ μ[A]), ← D.total, Preadditive.sum_comp]
      rw [Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun t _ => by rw [Category.assoc, Category.assoc, hφ]
    have hφ0 : ∑ t, D.π t ≫ φ t ≠ 0 := fun h => hxx (by rw [hsum, h, Limits.zero_comp])
    obtain ⟨f, hf⟩ : ∃ f : VerlindeCat.weylSeq hℓ hp 18 ⟶
        VerlindeCat.weylSeq hℓ hp 10 ⊗ VerlindeCat.weylSeq hℓ hp 10, f ≠ 0 := by
      by_contra hnone
      simp only [not_exists, not_not] at hnone
      have : Subsingleton (VerlindeCat.weylSeq hℓ hp 18 ⟶
          VerlindeCat.weylSeq hℓ hp 10 ⊗ VerlindeCat.weylSeq hℓ hp 10) :=
        ⟨fun a b => (hnone a).trans (hnone b).symm⟩
      have h18 := VerlindeCat.finrank_hom_weylSeq_tensor hℓ hp 28 rfl 10 10 18 (by omega)
        (by omega) (by omega)
      rw [Module.finrank_zero_of_subsingleton, if_pos (by omega)] at h18
      exact zero_ne_one h18
    have h18 : Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp 18 ⟶ 𝟙_ (VerlindeCat s)) = 0 := by
      rw [← (Linear.homCongr ℂ (Iso.refl _) e).finrank_eq,
        VerlindeCat.finrank_hom_weylSeq hℓ hp 28 rfl 18 0 (by omega) (by omega)]
      rfl
    exact tensorHom_mul_ne_comp_one (fun g hg => exists_retraction_of_ne_zero
      (fun q => VerlindeCat.end_weylSeq hℓ hp 10 q) g hg) hx hφ0 hf
      (eq_zero_of_weylSeq hℓ hp (by omega) h18 _) hsum
  -- so the scalar is `1`
  have hx1 := braiding_comp_left_smul (braiding_mul_left_smul hl hl) f
  have hone : l = 1 := by
    have hrel : ∀ {W : VerlindeCat s} {y : W ⟶ A} {a b : ℂ}, y ≠ 0 →
        (β_ W _).hom ≫ (z ⊗ₘ y) ≫ μ[A] = a • ((y ⊗ₘ z) ≫ μ[A]) →
        (β_ W _).hom ≫ (z ⊗ₘ y) ≫ μ[A] = b • ((y ⊗ₘ z) ≫ μ[A]) → a = b := by
      intro W y a b hy ha hb
      have h : (a - b) • ((y ⊗ₘ z) ≫ μ[A]) = 0 := by rw [sub_smul, ← ha, ← hb, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right (hdom hy hz))
    suffices h : l * l = l from mul_left_cancel₀ hl0 (h.trans (_root_.mul_one l).symm)
    rcases hfc with rfl | rfl
    · obtain ⟨r, hr⟩ := exists_eq_smul_of_weylSeq hℓ hp (by omega) (hle1 10 (by omega)) hx
        (f ≫ (x ⊗ₘ x) ≫ μ[A])
      refine hrel hf hx1 ?_
      rw [hr, tensorHom_smul, smul_tensorHom, Linear.smul_comp, Linear.smul_comp,
        Linear.comp_smul, hl, smul_comm]
    · obtain ⟨c, g, hg⟩ := exists_weylSeq_comp_ne_zero hℓ hp (hdom hx hz)
      have hc : c = 18 := by
        have hι : g ≠ 0 := fun h => hg (by rw [h, Limits.zero_comp])
        have := fusion_of_ne_zero hℓ hp (by omega) (by omega) (by omega) hι
        exact Fin.ext (by simp only [show ((18 : Fin (28 + 1)) : ℕ) = 18 from rfl]; omega)
      subst hc
      obtain ⟨r, hr⟩ := exists_eq_smul_of_weylSeq hℓ hp (Z := A) (by omega) (hle1 18 (by omega)) hg
        (f ≫ (x ⊗ₘ x) ≫ μ[A])
      have hz1 : (β_ _ _).hom ≫ (z ⊗ₘ z) ≫ μ[A] = (1 : ℂ) • ((z ⊗ₘ z) ≫ μ[A]) := by
        rw [one_smul]; exact hzz
      have hg1 := braiding_comp_left_smul (braiding_mul_left_smul hl hz1) g
      rw [_root_.mul_one] at hg1
      refine hrel hf hx1 ?_
      rw [hr, tensorHom_smul, smul_tensorHom, Linear.smul_comp, Linear.smul_comp,
        Linear.comp_smul]
      exact (congrArg (r • ·) hg1).trans (smul_comm r l _)
  have hxz : Commute x z := by
    unfold Commute
    rw [hl, hone, one_smul]
  refine ⟨hxz, hxz.symm_of_monodromy (braiding_comp_braiding_eq_id
    (twist_weylSeq_eq_id hℓ hp hs (by omega) (by norm_num))
    (twist_weylSeq_eq_id hℓ hp hs (by omega) (by norm_num))
    ((twist_eq_id_iff hs hℓ hp _).2 fun c hc hne => ?_))⟩
  rw [VerlindeCat.finrank_hom_weylSeq_tensor hℓ hp 28 rfl 28 10 c (by omega) (by omega) hc] at hne
  have : c = 18 := by
    by_contra h
    exact hne (if_neg (by omega))
  subst this
  norm_num

/-- **Commutativity.** An algebra without zero products whose components are, once each, those at
the returns of the walk of a twist free vertex is commutative. -/
theorem isCommMonObj_of_returnSteps
    (hA : SmallNormGraph.ReturnSteps K
      (fun c (_ : Unit) => Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ A)) ())
    (hdom : ∀ {X Y : VerlindeCat s} {g : X ⟶ A} {g' : Y ⟶ A}, g ≠ 0 → g' ≠ 0 →
      (g ⊗ₘ g') ≫ μ[A] ≠ 0) : IsCommMonObj A := by
  -- two generators of the same weight commute once one commutes with itself
  have same : ∀ {c : ℕ}, c ≤ K → Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ A) ≤ 1 →
      (∀ x : VerlindeCat.weylSeq hℓ hp c ⟶ A, Commute x x) →
      ∀ g g' : VerlindeCat.weylSeq hℓ hp c ⟶ A, g ≠ 0 → Commute g g' := by
    intro c hc hle hself g g' hg
    obtain ⟨r, rfl⟩ := exists_eq_smul_of_weylSeq hℓ hp hc hle hg g'
    simpa using (hself g).smul (1 : ℂ) r
  have occurs : ∀ {c : ℕ}, c ≤ K → ∀ g : VerlindeCat.weylSeq hℓ hp c ⟶ A, g ≠ 0 →
      Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ A) ≠ 0 := fun hc g hg h =>
    hg (eq_zero_of_weylSeq hℓ hp hc h g)
  have unit : ∀ {P : ℕ → Prop},
      (∀ n ≤ K, (Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp n ⟶ A) ≠ 0 ↔ P n) ∧
        Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp n ⟶ A) ≤ 1) → P 0 →
      Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp 0 ⟶ A) = 1 := fun h h0 => by
    have := (h 0 (Nat.zero_le _)).1.2 h0
    have := (h 0 (Nat.zero_le _)).2
    omega
  have sc := fun {a j : ℕ} (n : ℤ) => channelScalar_eq_one (a := a) (j := j) (n := n)
    (zpow_two_level hs)
  rcases hA with h | ⟨⟨q, rfl⟩, h4, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact isCommMonObj_of_components hℓ hp (unit h rfl) fun c d hc hd hc0 hd0 g g' hg hg' =>
      (hc0 ((h c hc).1.1 (occurs hc g hg))).elim
  · refine isCommMonObj_of_components hℓ hp (unit h (Or.inl rfl))
      fun c d hc hd hc0 hd0 g g' hg hg' => ?_
    obtain rfl : c = 4 * q := ((h c hc).1.1 (occurs hc g hg)).resolve_left hc0
    obtain rfl : d = 4 * q := ((h d hd).1.1 (occurs hd g' hg')).resolve_left hd0
    refine same hc (h _ hc).2 (fun x => commute_weylSeq_self hℓ hp hc (fun j hj hjK hle _ => ?_) x)
      g g' hg
    obtain rfl : j = 4 * q := by omega
    exact sc (-2 * (q : ℤ)) (by push_cast; ring) ⟨q, by push_cast; ring⟩
  · refine isCommMonObj_of_components hℓ hp (unit h (Or.inl rfl))
      fun c d hc hd hc0 hd0 g g' hg hg' => ?_
    obtain rfl : c = 6 := ((h c hc).1.1 (occurs hc g hg)).resolve_left hc0
    obtain rfl : d = 6 := ((h d hd).1.1 (occurs hd g' hg')).resolve_left hd0
    refine same hc (h _ hc).2 (fun x => commute_weylSeq_self hℓ hp hc (fun j hj hjK hle hne => ?_) x)
      g g' hg
    rcases (h _ hjK).1.1 hne with hj0 | hj0
    · obtain rfl : j = 6 := by omega
      exact sc (-2) (by norm_num) (by decide)
    · obtain rfl : j = 3 := by omega
      exact sc (-1) (by norm_num) (by decide)
  · refine isCommMonObj_of_components hℓ hp (unit h (Or.inl rfl))
      fun c d hc hd hc0 hd0 g g' hg hg' => ?_
    have hle : ∀ c ≤ 28, Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ A) ≤ 1 :=
      fun c hc => (h c hc).2
    have self : ∀ {a : ℕ}, (a = 10 ∨ a = 18 ∨ a = 28) →
        ∀ x : VerlindeCat.weylSeq hℓ hp a ⟶ A, Commute x x := by
      intro a ha x
      refine commute_weylSeq_self hℓ hp (by omega) (fun j hj hjK hsum hne => ?_) x
      have hmem := (h _ hjK).1.1 hne
      rcases ha with rfl | rfl | rfl
      · rcases (show j = 10 ∨ j = 5 ∨ j = 1 by omega) with rfl | rfl | rfl
        · exact sc (-2) (by norm_num) (by decide)
        · exact sc (-1) (by norm_num) (by decide)
        · exact sc 1 (by norm_num) (by decide)
      · rcases (show j = 18 ∨ j = 13 ∨ j = 9 by omega) with rfl | rfl | rfl
        · exact sc (-6) (by norm_num) (by decide)
        · exact sc (-5) (by norm_num) (by decide)
        · exact sc (-3) (by norm_num) (by decide)
      · obtain rfl : j = 28 := by omega
        exact sc (-14) (by norm_num) (by decide)
    obtain ⟨x, hx⟩ : ∃ x : VerlindeCat.weylSeq hℓ hp 10 ⟶ A, x ≠ 0 := by
      by_contra hnone
      simp only [not_exists, not_not] at hnone
      have : Subsingleton (VerlindeCat.weylSeq hℓ hp 10 ⟶ A) :=
        ⟨fun a b => (hnone a).trans (hnone b).symm⟩
      exact (h 10 (by omega)).1.2 (by omega) Module.finrank_zero_of_subsingleton
    obtain ⟨z, hz⟩ : ∃ z : VerlindeCat.weylSeq hℓ hp 28 ⟶ A, z ≠ 0 := by
      by_contra hnone
      simp only [not_exists, not_not] at hnone
      have : Subsingleton (VerlindeCat.weylSeq hℓ hp 28 ⟶ A) :=
        ⟨fun a b => (hnone a).trans (hnone b).symm⟩
      exact (h 28 (by omega)).1.2 (by omega) Module.finrank_zero_of_subsingleton
    obtain ⟨hxz, hzx⟩ := commute_ten_twentyEight hs hℓ hp rfl h hdom hx hz
    have hxx := self (Or.inl rfl) x
    have hzz := self (Or.inr (Or.inr rfl)) z
    -- the component of weight `18` is the product of the other two
    obtain ⟨c₀, e, he⟩ := exists_weylSeq_comp_ne_zero hℓ hp (hdom hx hz)
    have hc₀ : (c₀ : ℕ) = 18 := by
      have he0 : e ≠ 0 := fun h => he (by rw [h, Limits.zero_comp])
      have := fusion_of_ne_zero hℓ hp (by omega) (by omega) (by omega) he0
      omega
    have gen : ∀ {c : ℕ}, c ≤ 28 → c ≠ 0 → ∀ g : VerlindeCat.weylSeq hℓ hp c ⟶ A, g ≠ 0 →
        ∀ {U : VerlindeCat s} (g' : U ⟶ A), Commute x g' → Commute z g' → Commute g g' := by
      intro c hc hc0 g hg U g' h1 h2
      rcases ((h c hc).1.1 (occurs hc g hg)).resolve_left hc0 with rfl | rfl | rfl
      · obtain ⟨r, rfl⟩ := exists_eq_smul_of_weylSeq hℓ hp hc (hle _ hc) hx g
        simpa using h1.smul r (1 : ℂ)
      · have : ∀ (c : ℕ), c = 18 → ∀ (e : VerlindeCat.weylSeq hℓ hp c ⟶
            VerlindeCat.weylSeq hℓ hp 10 ⊗ VerlindeCat.weylSeq hℓ hp 28),
            e ≫ (x ⊗ₘ z) ≫ μ[A] ≠ 0 → Commute g g' := by
          rintro c rfl e he
          obtain ⟨r, rfl⟩ := exists_eq_smul_of_weylSeq hℓ hp hc (hle _ hc) he g
          simpa using ((h1.mul_left h2).comp_left e).smul r (1 : ℂ)
        exact this _ hc₀ e he
      · obtain ⟨r, rfl⟩ := exists_eq_smul_of_weylSeq hℓ hp hc (hle _ hc) hz g
        simpa using h2.smul r (1 : ℂ)
    refine gen hc hc0 g hg g' ?_ ?_
    all_goals
      rcases ((h d hd).1.1 (occurs hd g' hg')).resolve_left hd0 with rfl | rfl | rfl
    · obtain ⟨r, rfl⟩ := exists_eq_smul_of_weylSeq hℓ hp hd (hle _ hd) hx g'
      simpa using hxx.smul (1 : ℂ) r
    · have : ∀ (c : ℕ), c = 18 → ∀ (e : VerlindeCat.weylSeq hℓ hp c ⟶
          VerlindeCat.weylSeq hℓ hp 10 ⊗ VerlindeCat.weylSeq hℓ hp 28),
          e ≫ (x ⊗ₘ z) ≫ μ[A] ≠ 0 → Commute x g' := by
        rintro c rfl e he
        obtain ⟨r, rfl⟩ := exists_eq_smul_of_weylSeq hℓ hp hd (hle _ hd) he g'
        simpa using ((hxx.mul_right hxz).comp_right e).smul (1 : ℂ) r
      exact this _ hc₀ e he
    · obtain ⟨r, rfl⟩ := exists_eq_smul_of_weylSeq hℓ hp hd (hle _ hd) hz g'
      simpa using hxz.smul (1 : ℂ) r
    · obtain ⟨r, rfl⟩ := exists_eq_smul_of_weylSeq hℓ hp hd (hle _ hd) hx g'
      simpa using hzx.smul (1 : ℂ) r
    · have : ∀ (c : ℕ), c = 18 → ∀ (e : VerlindeCat.weylSeq hℓ hp c ⟶
          VerlindeCat.weylSeq hℓ hp 10 ⊗ VerlindeCat.weylSeq hℓ hp 28),
          e ≫ (x ⊗ₘ z) ≫ μ[A] ≠ 0 → Commute z g' := by
        rintro c rfl e he
        obtain ⟨r, rfl⟩ := exists_eq_smul_of_weylSeq hℓ hp hd (hle _ hd) he g'
        simpa using ((hzx.mul_right hzz).comp_right e).smul (1 : ℂ) r
      exact this _ hc₀ e he
    · obtain ⟨r, rfl⟩ := exists_eq_smul_of_weylSeq hℓ hp hd (hle _ hd) hz g'
      simpa using hzz.smul (1 : ℂ) r

end TensorCat.Ostrik
