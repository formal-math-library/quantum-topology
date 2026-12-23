import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.FactorizationSums
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeMorphism
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.KoszulMaps

/-!
# Maps between shifted factorizations and between their sums

A map between shifts of two factorizations is a map of these of the difference of the degrees
that commutes with the differentials up to the sign of the parity. The maps up to homotopy form a
line when an additive function to `ℚ` detects the null ones and is onto; between finite sums they
do as soon as one pair of summands has a line and the others have none.

## Main definitions

* `MatrixFactorization.HasLine`, `MatrixFactorization.HasNone`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

/-- The maps up to homotopy form a copy of `ℚ`: an additive function onto `ℚ` vanishes just on
the null ones. -/
def HasLine (X Y : MatrixFactorization n w) : Prop :=
  ∃ top : (X ⟶ Y) →+ ℚ, Function.Surjective top ∧ ∀ f, top f = 0 ↔ IsNullHomotopic f

/-- All maps are null-homotopic. -/
def HasNone (X Y : MatrixFactorization n w) : Prop := ∀ f : X ⟶ Y, IsNullHomotopic f

section Transport

variable {X X' Y Y' : MatrixFactorization n w} (e : X ≅ X') (e' : Y ≅ Y')

include e e' in
/-- Isomorphic factorizations have no maps alike. -/
lemma HasNone.of_iso (h : HasNone X Y) : HasNone X' Y' := fun f => by
  have := ((h (e.hom ≫ f ≫ e'.inv)).comp_left e.inv).comp_right e'.hom
  simpa using this

include e e' in
/-- Isomorphic factorizations have lines alike. -/
lemma HasLine.of_iso (h : HasLine X Y) : HasLine X' Y' := by
  obtain ⟨top, hsurj, htop⟩ := h
  refine ⟨AddMonoidHom.mk' (fun f => top (e.hom ≫ f ≫ e'.inv)) fun f g => by
    rw [Preadditive.add_comp, Preadditive.comp_add, map_add], fun r => ?_, fun f => ?_⟩
  · obtain ⟨g, hg⟩ := hsurj r
    exact ⟨e.inv ≫ g ≫ e'.hom, by simpa using hg⟩
  · refine (htop _).trans ⟨fun hf => ?_, fun hf => (hf.comp_right e'.inv).comp_left e.hom⟩
    simpa using (hf.comp_left e.inv).comp_right e'.hom

end Transport

section Shift

variable {M N : MatrixFactorization n w} {p₁ p₂ p₃ : ZMod 2} {q₁ q₂ q₃ : ℤ}

/-- A map into a shift of a shift has the degree and parity of the differences. -/
lemma isHomogeneousMap_shift_shift_iff (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (k : ℤ)
    (p : ZMod 2) :
    IsHomogeneousMap (M := (M.shift p₁ q₁).toGradedFreeModule)
        (N := ((N.shift p₂ q₂).shift p₃ q₃).toGradedFreeModule) f k p ↔
      IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule) f
        (k + (q₁ - q₂ - q₃)) (p + (p₁ + p₂ + p₃)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  constructor <;> intro h i j m hm <;> obtain ⟨h₁, h₂⟩ := h i j m hm
  · change N.parity j + p₂ + p₃ = M.parity i + p₁ + p at h₁
    change 2 * (m.degree : ℤ) + (N.degree j + q₂ + q₃) = M.degree i + q₁ + k at h₂
    exact ⟨by linear_combination h₁ - (p₂ + p₃) * h2, by omega⟩
  · refine ⟨?_, ?_⟩
    · show N.parity j + p₂ + p₃ = M.parity i + p₁ + p
      linear_combination h₁ + (p₂ + p₃) * h2
    · show 2 * (m.degree : ℤ) + (N.degree j + q₂ + q₃) = M.degree i + q₁ + k
      omega

lemma neg_one_pow_val_add {R : Type*} [CommRing R] (p q : ZMod 2) :
    (-1 : R) ^ (p + q).val = (-1) ^ p.val * (-1) ^ q.val := by
  have hz : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  rcases hz p with rfl | rfl <;> rcases hz q with rfl | rfl <;>
    simp [show ((1 : ZMod 2) + 1).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]

/-- The differential of a shift is that of the factorization up to the sign of the parity. -/
lemma shift_differential_eq_sign_smul (p : ZMod 2) (q : ℤ) :
    ((M.shift p q).differential : M.Carrier →ₗ[MvPolynomial σ ℚ] M.Carrier) =
      (-1 : MvPolynomial σ ℚ) ^ p.val • M.differential := by
  have hz : ∀ r : ZMod 2, r = 0 ∧ r.val = 0 ∨ r ≠ 0 ∧ r.val = 1 := by decide
  rcases hz p with ⟨h, hv⟩ | ⟨h, hv⟩
  · rw [hv, pow_zero, one_smul]
    exact if_pos h
  · rw [hv, pow_one, neg_one_smul]
    exact if_neg h

lemma comp_eq_smul_comp_iff {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {d : V →ₗ[R] V} {d' : W →ₗ[R] W} {g : V →ₗ[R] W} {s t : R}
    (ht : t * t = 1) : (t • d') ∘ₗ g = g ∘ₗ (s • d) ↔ d' ∘ₗ g = (s * t) • (g ∘ₗ d) := by
  rw [LinearMap.smul_comp, LinearMap.comp_smul]
  constructor <;> intro h
  · rw [mul_comm, ← smul_smul, ← h, smul_smul, ht, one_smul]
  · rw [h, smul_smul, mul_left_comm, ht, mul_one]

lemma comp_add_smul_comp_eq {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (d : V →ₗ[R] V) (d' : W →ₗ[R] W) (g : V →ₗ[R] W) {s t : R}
    (ht : t * t = 1) :
    (t • d') ∘ₗ g + g ∘ₗ (s • d) = d' ∘ₗ (t • g) + (s * t) • ((t • g) ∘ₗ d) := by
  rw [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_smul, LinearMap.smul_comp,
    smul_smul, mul_assoc, ht, mul_one]

/-- The differential of a shift of a shift. -/
lemma shift_shift_differential :
    (((N.shift p₂ q₂).shift p₃ q₃).differential : N.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) =
      (-1 : MvPolynomial σ ℚ) ^ (p₂ + p₃).val • N.differential := by
  refine (shift_differential_eq_sign_smul (M := N.shift p₂ q₂) p₃ q₃).trans ?_
  refine (congrArg ((-1 : MvPolynomial σ ℚ) ^ p₃.val • ·)
    (shift_differential_eq_sign_smul (M := N) p₂ q₂)).trans ?_
  rw [add_comm p₂ p₃, neg_one_pow_val_add]
  exact smul_smul _ _ _

/-- A map into a shift of a shift commutes with the differentials of `M` and `N` up to sign. -/
lemma comm_of_shift_shift (f : M.shift p₁ q₁ ⟶ (N.shift p₂ q₂).shift p₃ q₃) :
    N.differential ∘ₗ f.1 =
      (-1 : MvPolynomial σ ℚ) ^ (p₁ + p₂ + p₃).val • (f.1 ∘ₗ M.differential) := by
  let g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier := f.1
  have h : ((-1 : MvPolynomial σ ℚ) ^ (p₂ + p₃).val • N.differential) ∘ₗ g =
      g ∘ₗ ((-1 : MvPolynomial σ ℚ) ^ p₁.val • M.differential) := by
    rw [← shift_shift_differential (N := N) (q₂ := q₂) (q₃ := q₃),
      ← shift_differential_eq_sign_smul (M := M) p₁ q₁]
    exact f.2.2
  rw [add_assoc, neg_one_pow_val_add]
  exact (comp_eq_smul_comp_iff (neg_one_pow_mul_self _)).1 h

/-- A map of degree and parity the differences that commutes up to sign is one of the shifts. -/
def homOfComm (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier)
    (hf : IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule) f
      (q₁ - q₂ - q₃) (p₁ + p₂ + p₃))
    (hc : N.differential ∘ₗ f =
      (-1 : MvPolynomial σ ℚ) ^ (p₁ + p₂ + p₃).val • (f ∘ₗ M.differential)) :
    M.shift p₁ q₁ ⟶ (N.shift p₂ q₂).shift p₃ q₃ :=
  ⟨f, (isHomogeneousMap_shift_shift_iff f 0 0).2 (by rwa [zero_add, zero_add]), by
    have h := (comp_eq_smul_comp_iff (d := M.differential) (d' := N.differential) (g := f)
      (s := (-1 : MvPolynomial σ ℚ) ^ p₁.val) (neg_one_pow_mul_self (p₂ + p₃).val)).2
      (by rwa [← neg_one_pow_val_add, ← add_assoc])
    rw [← shift_shift_differential (N := N) (q₂ := q₂) (q₃ := q₃),
      ← shift_differential_eq_sign_smul (M := M) p₁ q₁] at h
    exact h⟩

/-- A map into a shift of a shift is null-homotopic just when a map of the degree below splits it
with the sign of its parity. -/
lemma isNullHomotopic_shift_shift_iff (f : M.shift p₁ q₁ ⟶ (N.shift p₂ q₂).shift p₃ q₃) :
    IsNullHomotopic f ↔ ∃ h : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier,
      IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule) h
        (q₁ - q₂ - q₃ - (n + 1)) (p₁ + p₂ + p₃ + 1) ∧
      (f.1 : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) = N.differential ∘ₗ h +
        (-1 : MvPolynomial σ ℚ) ^ (p₁ + p₂ + p₃).val • (h ∘ₗ M.differential) := by
  set s : MvPolynomial σ ℚ := (-1) ^ (p₂ + p₃).val with hs
  have hss : s * s = 1 := neg_one_pow_mul_self _
  have hC : s = C ((-1 : ℚ) ^ (p₂ + p₃).val) := by rw [hs, map_pow, map_neg, map_one]
  have hhom : ∀ {k p} {g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier},
      IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule) g k p →
      IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule) (s • g) k p := by
    intro k p g hg i j m hm
    refine hg i j m fun h0 => hm ?_
    rw [hC, LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_C_mul, h0,
      mul_zero]
  have hd : ∀ g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier,
      (s • N.differential) ∘ₗ g + g ∘ₗ ((-1 : MvPolynomial σ ℚ) ^ p₁.val • M.differential) =
      N.differential ∘ₗ (s • g) +
        (-1 : MvPolynomial σ ℚ) ^ (p₁ + p₂ + p₃).val • ((s • g) ∘ₗ M.differential) := by
    intro g
    rw [add_assoc, neg_one_pow_val_add]
    exact comp_add_smul_comp_eq _ _ g hss
  rw [hs, ← shift_shift_differential (N := N) (q₂ := q₂) (q₃ := q₃),
    ← shift_differential_eq_sign_smul (M := M) p₁ q₁] at hd
  have hdeg : -((n : ℤ) + 1) + (q₁ - q₂ - q₃) = q₁ - q₂ - q₃ - (n + 1) := by ring
  constructor
  · rintro ⟨h, hh, he⟩
    refine ⟨s • (h : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier), hhom ?_, he.trans (hd h)⟩
    have := (isHomogeneousMap_shift_shift_iff (M := M) (N := N) h _ _).1 hh
    rwa [hdeg, add_comm (1 : ZMod 2)] at this
  · rintro ⟨h, hh, he⟩
    refine ⟨s • h, (isHomogeneousMap_shift_shift_iff _ _ _).2 ?_, he.trans ?_⟩
    · rw [hdeg, add_comm (1 : ZMod 2)]
      exact hhom hh
    · refine Eq.trans ?_ (hd (s • h)).symm
      rw [← hs, smul_smul, hss, one_smul]

end Shift

section Sums

variable {α β : Type} [Fintype α] [Fintype β] {A : α → MatrixFactorization n w}
  {B : β → MatrixFactorization n w} {p : ZMod 2} {q : ℤ}

/-- A map into a shift of a sum is null-homotopic if its components are. -/
lemma isNullHomotopic_of_shift_components {X : MatrixFactorization n w}
    {f : X ⟶ (pi B).shift p q}
    (h : ∀ j, IsNullHomotopic (f ≫ shiftHom (piProj B j) rfl rfl)) : IsNullHomotopic f := by
  choose k hk he using h
  refine ⟨LinearMap.pi k, fun a ⟨j, c⟩ m hm => hk j a c m hm,
    LinearMap.ext fun v => funext fun j => ?_⟩
  refine (LinearMap.congr_fun (he j) v).trans ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, shift_differential]
  split_ifs <;> rfl

/-- The component of a map between sums. -/
def component (i : α) (j : β) : (pi A ⟶ (pi B).shift p q) →+ (A i ⟶ (B j).shift p q) :=
  AddMonoidHom.mk' (fun f => piIncl A i ≫ f ≫ shiftHom (piProj B j) rfl rfl) fun f g => by
    rw [Preadditive.add_comp, Preadditive.comp_add]

/-- A map between sums is null-homotopic if its components are. -/
lemma isNullHomotopic_of_component {f : pi A ⟶ (pi B).shift p q}
    (h : ∀ i j, IsNullHomotopic (component i j f)) : IsNullHomotopic f := by
  have hf : f = ∑ i, piProj A i ≫ piIncl A i ≫ f := by
    conv_lhs => rw [← Category.id_comp f, ← sum_piProj_piIncl A, Preadditive.sum_comp]
    simp only [Category.assoc]
  rw [hf]
  refine Finset.sum_induction _ IsNullHomotopic (fun _ _ => IsNullHomotopic.add)
    (isNullHomotopic_zero _ _) fun i _ => ?_
  refine IsNullHomotopic.comp_left _ (isNullHomotopic_of_shift_components fun j => ?_)
  rw [Category.assoc]
  exact h i j

/-- Sums without maps between their summands have none. -/
theorem hasNone_pi (h : ∀ i j, HasNone (A i) ((B j).shift p q)) :
    HasNone (pi A) ((pi B).shift p q) :=
  fun _ => isNullHomotopic_of_component fun i j => h i j _

/-- Sums have a line when one pair of summands has one and the other pairs have none. -/
theorem hasLine_pi (i₀ : α) (j₀ : β) (h₀ : HasLine (A i₀) ((B j₀).shift p q))
    (h : ∀ i j, i ≠ i₀ ∨ j ≠ j₀ → HasNone (A i) ((B j).shift p q)) :
    HasLine (pi A) ((pi B).shift p q) := by
  obtain ⟨top, hsurj, htop⟩ := h₀
  refine ⟨top.comp (component i₀ j₀), fun r => ?_, fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · obtain ⟨g, hg⟩ := hsurj r
    refine ⟨piProj A i₀ ≫ g ≫ shiftHom (piIncl B j₀) rfl rfl, ?_⟩
    refine Eq.trans (congrArg top ?_) hg
    show piIncl A i₀ ≫ (piProj A i₀ ≫ g ≫ shiftHom (piIncl B j₀) rfl rfl) ≫
      shiftHom (piProj B j₀) rfl rfl = g
    simp only [Category.assoc]
    rw [← Category.assoc (piIncl A i₀), piIncl_piProj_self, Category.id_comp]
    refine (congrArg (g ≫ ·) ?_).trans (Category.comp_id g)
    exact MatrixFactorization.hom_ext
      (show (piIncl B j₀ ≫ piProj B j₀).1 = _ by rw [piIncl_piProj_self]; rfl)
  · refine isNullHomotopic_of_component fun i j => ?_
    by_cases hij : i = i₀ ∧ j = j₀
    · obtain ⟨rfl, rfl⟩ := hij
      exact (htop _).1 hf
    · exact h i j (by tauto) _
  · exact (htop _).2 ((hf.comp_right _).comp_left _)

end Sums

end MatrixFactorization

end Canon.LinkHomology.KhovanovRozansky

end
