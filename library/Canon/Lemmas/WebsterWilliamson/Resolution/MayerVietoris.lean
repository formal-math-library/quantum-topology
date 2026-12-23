import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.Square

/-!
# Mayer–Vietoris sequences of extensions

A square in an abelian category that is both a pullback and a pushout gives a long exact sequence of
groups of extensions.

## Main results

* `CategoryTheory.Square.IsPullback.exists_comp_eq`: classes on the first of two such squares that
  come from the second one.
-/

universe w v u

open CategoryTheory Limits Abelian

namespace CategoryTheory.Square

variable {A : Type u} [Category.{v} A] [Abelian A] {s t : Square A}

variable (s) in
/-- The short complex of a square. -/
noncomputable abbrev toShortComplex : ShortComplex A :=
  .mk (biprod.lift s.f₁₂ s.f₁₃) (biprod.desc s.f₂₄ (-s.f₃₄)) (by simp [s.fac])

variable (s) in
/-- The morphisms to the last object of a square are jointly epimorphic. -/
def IsCovered : Prop :=
  ∀ ⦃B : A⦄ (g : s.X₄ ⟶ B), s.f₂₄ ≫ g = 0 → s.f₃₄ ≫ g = 0 → g = 0

theorem IsPullback.shortExact (h : s.IsPullback) (h' : s.IsCovered) :
    s.toShortComplex.ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ h.isLimitKernelFork
  mono_f := mono_of_isLimit_fork h.isLimitKernelFork
  epi_g := Preadditive.epi_of_cancel_zero _ fun g hg ↦ h' g
    (by simpa using congr(biprod.inl ≫ $hg)) (by simpa using congr(biprod.inr ≫ $hg))

/-- The map of short complexes of a map of squares. -/
noncomputable def mapShortComplex (f : s ⟶ t) : s.toShortComplex ⟶ t.toShortComplex where
  τ₁ := f.τ₁
  τ₂ := biprod.map f.τ₂ f.τ₃
  τ₃ := f.τ₄
  comm₁₂ := by ext <;> simp
  comm₂₃ := by ext <;> simp

variable [HasExt.{w} A] {V : A} {n : ℕ}

/-- Let a class on the last object of a square vanish on the second and the third one. If the
classes in lower degrees on the first object come from another square, then so does the class. -/
theorem IsPullback.exists_comp_eq (hs : s.IsPullback) (hs' : s.IsCovered) (ht : t.IsPullback)
    (ht' : t.IsCovered) (f : s ⟶ t) (h : ∀ (m : ℕ) (_ : m < n) (x : Ext s.X₁ V m),
      ∃ y, (Ext.mk₀ f.τ₁).comp y (zero_add m) = x) (x : Ext s.X₄ V n)
    (h₂ : (Ext.mk₀ s.f₂₄).comp x (zero_add n) = 0) (h₃ : (Ext.mk₀ s.f₃₄).comp x (zero_add n) = 0) :
    ∃ y : Ext t.X₄ V n, (Ext.mk₀ f.τ₄).comp y (zero_add n) = x := by
  have hx : (Ext.mk₀ s.toShortComplex.g).comp x (zero_add n) = 0 :=
    Ext.biprod_ext (by simp [h₂]) (by simp [h₃])
  cases n with
  | zero =>
    have := (hs.shortExact hs').epi_g
    refine ⟨0, ?_⟩
    rw [Ext.comp_zero]
    exact Ext.precomp_mk₀_injective_of_epi V s.toShortComplex.g ((map_zero _).trans hx.symm)
  | succ n =>
    obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ (hs.shortExact hs') V x hx (add_comm 1 n)
    obtain ⟨z, rfl⟩ := h n n.lt_succ_self z
    refine ⟨(ht.shortExact ht').extClass.comp z (add_comm 1 n), ?_⟩
    have := (hs.shortExact hs').extClass_naturality (ht.shortExact ht') (mapShortComplex f)
    have := congr(($this).comp z (add_comm 1 n))
    rwa [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc _ _ _ _ (add_comm 1 n) (by lia),
      eq_comm] at this

end CategoryTheory.Square
