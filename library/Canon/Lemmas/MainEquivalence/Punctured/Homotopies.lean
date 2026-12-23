import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.FreeExtension
import Canon.Lemmas.MainEquivalence.Punctured.UnimodularCover

/-!
# Straight homotopies on affine spaces and punctured affine spaces

Two maps from an affine space over `R` to an algebra, equal on `R`, are the values at zero and one
of a map to the polynomials over this algebra. The same holds for maps out of the chart of a
punctured affine space, if the coordinates of the first and those of the second map satisfy a linear
equation.

## Main definitions and results

* `MainEquivalence.toUnimodular`: the map to the chart.
* `MainEquivalence.evalPolynomial`: the value of polynomials at an element.
* `BunUnipotent.IsFreeExtension.exists_homotopy`: affine spaces.
* `BunUnipotent.IsFreeExtension.exists_unimodularHomotopy`: punctured affine spaces.
* `BunUnipotent.IsFreeExtension.exists_homotopies`: where a coordinate is invertible, the chart of a
  punctured space of dimension at least two is homotopic to the base in two steps.
-/

noncomputable section

universe u

open CategoryTheory
open Polynomial (C X aeval aeval_C)

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- The map to the chart where the coordinates have no common zero. -/
abbrev toUnimodular {A : CommAlgCat.{u} k} {n : ℕ} (x : Fin n → A) :
    A ⟶ .of k (UnimodularCover x) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (UnimodularCover x))

/-- The value of polynomials over an algebra at an element. -/
abbrev evalPolynomial {D : CommAlgCat.{u} k} (a : D) : CommAlgCat.of k (Polynomial D) ⟶ D :=
  CommAlgCat.ofHom ((aeval a).restrictScalars k)

end MainEquivalence

open MainEquivalence

namespace BunUnipotent.IsFreeExtension

variable {k : Type u} [Field k] {R A D : CommAlgCat.{u} k} {p : R ⟶ A} {n : ℕ} {x : Fin n → A}

/-- The values of a map at the coordinates of a punctured affine space. -/
private theorem sum_map_mul_map (φ : CommAlgCat.of k (UnimodularCover x) ⟶ D) :
    ∑ j, φ (toUnimodular x (x j)) * φ (UnimodularCover.coordinate x j) = 1 := by
  have h := congrArg φ.hom (UnimodularCover.sum_mul_coordinate (f := x))
  rw [map_one, map_sum] at h
  exact (Finset.sum_congr rfl fun j _ => (map_mul φ.hom _ _).symm).trans h

/-- The values of constant polynomials. -/
private theorem comp_evalPolynomial (i : R ⟶ D) (c : D) :
    (i ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k D (Polynomial D))) ≫ evalPolynomial c = i := by
  ext r
  exact aeval_C _ _

variable (hx : IsFreeExtension p x)

include hx

/-- A free extension of a domain is a domain. -/
theorem isDomain [IsDomain R] : IsDomain A :=
  let ⟨ε, _⟩ := hx.exists_iso_mvPolynomial
  (CommAlgCat.algEquivOfIso ε).symm.toMulEquiv.isDomain (MvPolynomial (Fin n) R)

/-- The variables of a free extension are not zero. -/
theorem ne_zero [Nontrivial R] (j : Fin n) : x j ≠ 0 := fun h₀ => by
  obtain ⟨w, ⟨-, hw⟩, -⟩ := hx R (𝟙 _) 1
  exact zero_ne_one ((map_zero w.hom).symm.trans ((congrArg w.hom h₀).symm.trans (hw j)))

/-- **Straight homotopies** between two maps out of an affine space. -/
theorem exists_homotopy {φ ψ : A ⟶ D} (hp : p ≫ φ = p ≫ ψ) :
    ∃ χ : A ⟶ .of k (Polynomial D), χ ≫ evalPolynomial 0 = φ ∧ χ ≫ evalPolynomial 1 = ψ := by
  let a (j : Fin n) : Polynomial D := (1 - X) * C (φ (x j)) + X * C (ψ (x j))
  obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := hx (.of k (Polynomial D))
    ((p ≫ φ) ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k D (Polynomial D))) a
  have key (t : D) (θ : A ⟶ D) (hθ : p ≫ φ = p ≫ θ) (ht : ∀ j, aeval t (a j) = θ (x j)) :
      χ ≫ evalPolynomial t = θ := by
    refine (hx D (p ≫ θ) fun j => θ (x j)).unique ⟨?_, fun j => ?_⟩ ⟨rfl, fun _ => rfl⟩
    · rw [← hθ, ← comp_evalPolynomial (p ≫ φ) t, ← h₁, Category.assoc]
    · exact (congrArg (aeval t) (h₂ j)).trans (ht j)
  exact ⟨χ, key 0 φ rfl fun j => by simp [a], key 1 ψ hp fun j => by simp [a]⟩

/-- Maps out of the chart of a punctured affine space. -/
theorem existsUnique_unimodular (i : R ⟶ D) {a b : Fin n → D} (h : ∑ j, a j * b j = 1) :
    ∃! φ : CommAlgCat.of k (UnimodularCover x) ⟶ D, p ≫ toUnimodular x ≫ φ = i ∧
      (∀ j, φ (toUnimodular x (x j)) = a j) ∧ ∀ j, φ (UnimodularCover.coordinate x j) = b j := by
  obtain ⟨f, ⟨hf, ha⟩, hu⟩ := hx D i a
  have hab : ∑ j, f.hom (x j) * b j = 1 :=
    (Finset.sum_congr rfl fun j _ => congrArg (· * b j) (ha j)).trans h
  refine ⟨CommAlgCat.ofHom (UnimodularCover.lift f.hom b hab), ⟨?_, fun j => ?_, fun j => ?_⟩,
    fun φ ⟨h₁, h₂, h₃⟩ => ?_⟩
  · rw [← hf]
    congr 1
    ext a
    exact UnimodularCover.lift_algebraMap f.hom b hab a
  · exact (UnimodularCover.lift_algebraMap f.hom b hab _).trans (ha j)
  · exact UnimodularCover.lift_coordinate f.hom b hab j
  · have h₄ := hu (toUnimodular x ≫ φ) ⟨h₁, h₂⟩
    refine CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective (UnimodularCover.ringHom_ext
      (fun a => ?_) fun j => ?_))
    · exact (congr($(h₄).hom a)).trans (UnimodularCover.lift_algebraMap f.hom b hab a).symm
    · exact (h₃ j).trans (UnimodularCover.lift_coordinate f.hom b hab j).symm

/-- **Straight homotopies** between two maps out of the chart of a punctured affine space. -/
theorem exists_unimodularHomotopy {φ ψ : CommAlgCat.of k (UnimodularCover x) ⟶ D}
    (hp : p ≫ toUnimodular x ≫ φ = p ≫ toUnimodular x ≫ ψ)
    (h : ∑ j, (φ (toUnimodular x (x j)) * ψ (UnimodularCover.coordinate x j) +
      ψ (toUnimodular x (x j)) * φ (UnimodularCover.coordinate x j)) = 2) :
    ∃ χ : CommAlgCat.of k (UnimodularCover x) ⟶ .of k (Polynomial D),
      χ ≫ evalPolynomial 0 = φ ∧ χ ≫ evalPolynomial 1 = ψ := by
  let s (u v : Fin n → D) (j : Fin n) : Polynomial D := (1 - X) * C (u j) + X * C (v j)
  let a := s (fun j => φ (toUnimodular x (x j))) fun j => ψ (toUnimodular x (x j))
  let b := s (fun j => φ (UnimodularCover.coordinate x j)) fun j =>
    ψ (UnimodularCover.coordinate x j)
  have hab : ∑ j, a j * b j = 1 := by
    have h₁ (j) : a j * b j = (1 - X) ^ 2 *
        C (φ (toUnimodular x (x j)) * φ (UnimodularCover.coordinate x j)) + X * (1 - X) *
          C (φ (toUnimodular x (x j)) * ψ (UnimodularCover.coordinate x j) +
            ψ (toUnimodular x (x j)) * φ (UnimodularCover.coordinate x j)) +
              X ^ 2 * C (ψ (toUnimodular x (x j)) * ψ (UnimodularCover.coordinate x j)) := by
      simp only [a, b, s, map_add, map_mul]
      ring
    rw [Finset.sum_congr rfl fun j _ => h₁ j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, ← map_sum, ← map_sum,
      sum_map_mul_map, sum_map_mul_map, h, map_one, map_ofNat]
    ring
  obtain ⟨χ, ⟨h₁, h₂, h₃⟩, -⟩ := hx.existsUnique_unimodular (D := .of k (Polynomial D))
    ((p ≫ toUnimodular x ≫ φ) ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k D (Polynomial D))) hab
  have key (t : D) (θ : CommAlgCat.of k (UnimodularCover x) ⟶ D)
      (hθ : p ≫ toUnimodular x ≫ φ = p ≫ toUnimodular x ≫ θ)
      (ht : ∀ j, aeval t (a j) = θ (toUnimodular x (x j)))
      (ht' : ∀ j, aeval t (b j) = θ (UnimodularCover.coordinate x j)) :
      χ ≫ evalPolynomial t = θ := by
    refine (hx.existsUnique_unimodular _ (sum_map_mul_map θ)).unique ⟨?_, fun j => ?_, fun j => ?_⟩
      ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    · rw [← hθ, ← comp_evalPolynomial (p ≫ toUnimodular x ≫ φ) t, ← h₁]
      simp only [Category.assoc]
    · exact (congrArg (aeval t) (h₂ j)).trans (ht j)
    · exact (congrArg (aeval t) (h₃ j)).trans (ht' j)
  exact ⟨χ, key 0 φ rfl (fun j => by simp [a, s]) fun j => by simp [b, s],
    key 1 ψ hp (fun j => by simp [a, s]) fun j => by simp [b, s]⟩

/-- **The chart of a punctured affine space** of dimension at least two, where a coordinate is
invertible, is homotopic to the base in two steps. -/
theorem exists_homotopies (hn : 2 ≤ n) {φ : CommAlgCat.of k (UnimodularCover x) ⟶ D}
    (hφ : IsUnit (φ (toUnimodular x (x ⟨0, by omega⟩)))) :
    ∃ (s : CommAlgCat.of k (UnimodularCover x) ⟶ R) (ψ : CommAlgCat.of k (UnimodularCover x) ⟶ D)
      (χ χ' : CommAlgCat.of k (UnimodularCover x) ⟶ .of k (Polynomial D)),
      χ ≫ evalPolynomial 0 = φ ∧ χ ≫ evalPolynomial 1 = ψ ∧ χ' ≫ evalPolynomial 0 = ψ ∧
        χ' ≫ evalPolynomial 1 = s ≫ p ≫ toUnimodular x ≫ φ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
  have he {S : CommAlgCat.{u} k} (i : Fin n) (a : S) (f : Fin n → S) :
      ∑ j, (Pi.single i a : Fin n → S) j * f j = a * f i := by simp [Pi.single_apply]
  obtain ⟨v, hv⟩ := hφ.exists_right_inv
  let β : D := (2 - φ (toUnimodular x (x i₁)) - φ (UnimodularCover.coordinate x i₁)) * v
  let e (S : CommAlgCat.{u} k) : Fin n → S := Pi.single i₁ 1
  obtain ⟨s, ⟨hs, hs₁, hs₂⟩, -⟩ := hx.existsUnique_unimodular (𝟙 R) (a := e R) (b := e R)
    ((he i₁ 1 _).trans (by simp [e]))
  let w : Fin n → D := e D + Pi.single i₀ β
  have hw : w i₁ = 1 := by simp [w, e, hi.symm]
  obtain ⟨ψ, ⟨hψ, hψ₁, hψ₂⟩, -⟩ := hx.existsUnique_unimodular (p ≫ toUnimodular x ≫ φ) (a := e D)
    (b := w) ((he i₁ 1 w).trans (by rw [hw, one_mul]))
  obtain ⟨χ, h₁, h₂⟩ := hx.exists_unimodularHomotopy (φ := φ) (ψ := ψ) hψ.symm (by
    simp only [hψ₁, hψ₂, w, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    simp only [mul_comm (φ _), e, he]
    linear_combination (2 - φ (toUnimodular x (x i₁)) - φ (UnimodularCover.coordinate x i₁)) * hv)
  have hq (j) : (p ≫ toUnimodular x ≫ φ) (e R j) = e D j := by
    simp only [e, Pi.single_apply]
    split_ifs
    exacts [map_one _, map_zero _]
  obtain ⟨χ', h₃, h₄⟩ := hx.exists_unimodularHomotopy (φ := ψ) (ψ := s ≫ p ≫ toUnimodular x ≫ φ)
    (by rw [hψ, reassoc_of% hs]) (by
      have h₁ (j) : (s ≫ p ≫ toUnimodular x ≫ φ) (toUnimodular x (x j)) = e D j :=
        (congrArg (p ≫ toUnimodular x ≫ φ) (hs₁ j)).trans (hq j)
      have h₂ (j) : (s ≫ p ≫ toUnimodular x ≫ φ) (UnimodularCover.coordinate x j) = e D j :=
        (congrArg (p ≫ toUnimodular x ≫ φ) (hs₂ j)).trans (hq j)
      simp only [hψ₁, hψ₂, h₁, h₂, Finset.sum_add_distrib]
      refine (congrArg₂ (· + ·) (he i₁ 1 (e D)) (he i₁ 1 w)).trans ?_
      norm_num [e, hw])
  exact ⟨s, ψ, χ, χ', h₁, h₂, h₃, h₄⟩

end BunUnipotent.IsFreeExtension

end
