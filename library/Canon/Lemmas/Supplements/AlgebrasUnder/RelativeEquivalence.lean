import Canon.Lemmas.InfinityCat.Straightening.HomotopyEdges

/-!
# Equivalence relative to a simplicial subset

Two maps to a coCartesian fibration `q` are equivalent relative to a simplicial subset if a homotopy
over the base with invertible components leads from one to the other and is constant on the subset.
This is an equivalence relation.

## Main definitions and results

* `InfinityCat.AreEquivalentRel`
* `InfinityCat.AreEquivalentRel.symm`, `InfinityCat.AreEquivalentRel.trans`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.Straightening

namespace InfinityCat

variable {Z Z' Y T : SSet.{u}} {q : Y ⟶ T} {A : Z.Subcomplex} {A' : Z'.Subcomplex} {f g k : Z ⟶ Y}

/-- Two maps are *equivalent relative to* `A` if a homotopy over the base, whose components are
coCartesian, leads from one to the other and is constant on `A`. -/
def AreEquivalentRel (q : Y ⟶ T) (A : Z.Subcomplex) (f g : Z ⟶ Y) : Prop :=
  ∃ H, IsVerticalHomotopy q (f ≫ q) H ∧ ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧
    A.ι ▷ Δ[1] ≫ H = fst _ _ ≫ A.ι ≫ f

namespace AreEquivalentRel

/-- Equivalent maps lie over the same map to the base. -/
theorem comp_eq (h : AreEquivalentRel q A f g) : f ≫ q = g ≫ q := by
  obtain ⟨H, hH, -, rfl, -⟩ := h
  exact hH.ι₁_comp.symm

/-- Equivalent maps agree on the subset. -/
theorem ι_comp (h : AreEquivalentRel q A f g) : A.ι ≫ f = A.ι ≫ g := by
  obtain ⟨H, -, -, rfl, hA⟩ := h
  rw [← ι₁_comp_assoc, hA, ι₁_fst_assoc]

/-- A map is equivalent to itself. -/
theorem refl (hq : IsCoCartesianFibration q) (A : Z.Subcomplex) (f : Z ⟶ Y) :
    AreEquivalentRel q A f f :=
  ⟨fst _ _ ≫ f, isVerticalHomotopy_fst hq f, ι₀_fst_assoc _ f, ι₁_fst_assoc _ f,
    whiskerRight_fst_assoc _ _ _⟩

/-- Maps that are equivalent to the same map are equivalent. -/
theorem of_common_end (hq : IsCoCartesianFibration q) (h : AreEquivalentRel q A f k)
    (h' : AreEquivalentRel q A g k) : AreEquivalentRel q A f g := by
  have hA : A.ι ≫ f = A.ι ≫ g := h.ι_comp.trans h'.ι_comp.symm
  have hb : g ≫ q = f ≫ q := h'.comp_eq.trans h.comp_eq.symm
  obtain ⟨H₀, k₀, rfl, e₀, a₀⟩ := h
  obtain ⟨H₁, k₁, rfl, e₁, a₁⟩ := h'
  obtain ⟨G, -, hG, h⟩ := exists_square_of_eqOn hq A k₀ (hb ▸ k₁) (e₀.trans e₁.symm)
    (a₀.trans ((congrArg (fst _ _ ≫ ·) hA).trans a₁.symm))
  refine ⟨ι₀ ≫ G, hG, ?_, ?_, ?_⟩
  · ext d z
    exact (h d z _ _).1 rfl
  · ext d z
    exact (h d z _ _).2.1 rfl
  · ext d ⟨z, σ⟩
    exact (h d z.1 _ _).2.2.1 z.2

/-- Equivalence is symmetric. -/
theorem symm (hq : IsCoCartesianFibration q) (h : AreEquivalentRel q A f g) :
    AreEquivalentRel q A g f :=
  (refl hq A g).of_common_end hq h

/-- Equivalence is transitive. -/
theorem trans (hq : IsCoCartesianFibration q) (h : AreEquivalentRel q A f g)
    (h' : AreEquivalentRel q A g k) : AreEquivalentRel q A f k :=
  h.of_common_end hq (h'.symm hq)

/-- Equivalent maps are equivalent after a map that keeps the subsets. -/
theorem comp_left (h : AreEquivalentRel q A f g) {r : Z' ⟶ Z}
    (hr : ∀ d x, x ∈ A'.obj d → r.app d x ∈ A.obj d) :
    AreEquivalentRel q A' (r ≫ f) (r ≫ g) := by
  obtain ⟨H, hH, rfl, rfl, hA⟩ := h
  refine ⟨r ▷ Δ[1] ≫ H, ?_, ι₀_comp_assoc r H, ι₁_comp_assoc r H, ?_⟩
  · rw [Category.assoc]
    exact hH.whiskerRight r
  · ext d ⟨z, t⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hA d)
      ((⟨r.app d z.1, hr d z.1 z.2⟩, t) : ((A : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d)

/-- The subset can be made smaller. -/
theorem mono (h : AreEquivalentRel q A f g) {B : Z.Subcomplex} (hB : B ≤ A) :
    AreEquivalentRel q B f g := by
  obtain ⟨H, hH, h₀, h₁, hA⟩ := h
  exact ⟨H, hH, h₀, h₁, congrArg (Subcomplex.homOfLE hB ▷ Δ[1] ≫ ·) hA⟩

end AreEquivalentRel

end InfinityCat
