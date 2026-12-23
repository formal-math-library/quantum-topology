import Canon.Lemmas.MainEquivalence.FieldPoints.Hearts
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Bounded objects killed by a power of an ideal

Let `U` be a generator of a triangulated category over a ring `A` such that the objects with maps
from `U` in degree zero alone are the modules over `A`.  Then a class of objects that is closed
under triangles and contains the modules killed by an ideal `m` contains the bounded objects on
which a power of `m` acts by zero.

## Main results

* `SatakeTheory.MainEquivalence.prop_of_pow_smul_eq_zero`
-/

universe w v u

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.MainEquivalence

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {U : C}
  {A : Type w} [CommRing A] [Linear A C] {Φ : ModuleCat.{w} A ⥤ C} [Φ.PreservesZeroMorphisms]

omit [HasZeroObject C] [Pretriangulated C] in
/-- Vanishing of the multiples of maps from a shift is stable under shifts. -/
theorem forall_smul_hom_shift_eq_zero [∀ n : ℤ, (shiftFunctor C n).Linear A] (r : A) {X : C}
    {m k m' : ℤ} (h : m + k = m') (hX : ∀ f : U⟦m⟧ ⟶ X, r • f = 0) (f : U⟦m'⟧ ⟶ X⟦k⟧) :
    r • f = 0 := by
  let s : (U⟦m⟧)⟦k⟧ ≅ U⟦m'⟧ := (shiftFunctorAdd' C m k m' h).symm.app U
  obtain ⟨g, hg⟩ := (shiftFunctor C k).map_surjective (s.hom ≫ f)
  rw [← cancel_epi s.hom, Linear.comp_smul, ← hg, ← Functor.map_smul, hX g, Functor.map_zero,
    comp_zero]

variable (hgen : ∀ X : C, (∀ (n : ℤ) (f : U⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (e : ∀ V, (U⟦(0 : ℤ)⟧ ⟶ Φ.obj V) ≃ₗ[A] V)
  (he : ∀ {V W : ModuleCat.{w} A} (f : V ⟶ W) (a : U⟦(0 : ℤ)⟧ ⟶ Φ.obj V),
    e W (a ≫ Φ.map f) = f (e V a))
  (hdeg : ∀ (n : ℤ), n ≠ 0 → ∀ (V : ModuleCat.{w} A) (f : U⟦n⟧ ⟶ Φ.obj V), f = 0)
  (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms] {m : Ideal A}
  (hm : ∀ V : ModuleCat.{w} A, (∀ a ∈ m, ∀ v : V, a • v = 0) → Q (Φ.obj V))

include hgen he hdeg hm

/-- Modules killed by a power of the ideal. -/
theorem prop_obj_of_pow_smul_eq_zero (n : ℕ) : ∀ V : ModuleCat.{w} A,
    (∀ a ∈ m ^ n, ∀ v : V, a • v = 0) → Q (Φ.obj V) := by
  induction n with
  | zero =>
    intro V hV
    exact hm V fun a _ v => by
      rw [← one_smul A v, hV 1 (by simp) v, smul_zero]
  | succ n ih =>
    intro V hV
    let W : Submodule A V := m • ⊤
    obtain ⟨δ, hδ⟩ := exists_triangle_of_shortExact (U := U) hgen (fun V => (e V).toAddEquiv) he
      hdeg (ShortComplex.mk (ModuleCat.ofHom W.subtype) (ModuleCat.ofHom W.mkQ)
        (ModuleCat.hom_ext (LinearMap.ext fun r => (Submodule.Quotient.mk_eq_zero _).2 r.2)))
      { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx =>
          ⟨⟨x, (Submodule.Quotient.mk_eq_zero _).1 hx⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective _).2 W.injective_subtype
        epi_g := (ModuleCat.epi_iff_surjective _).2 W.mkQ_surjective }
    refine Q.ext_of_isTriangulatedClosed₂ _ hδ (ih _ fun a ha v => Subtype.ext ?_)
      (hm _ fun a ha v => ?_)
    · refine Submodule.smul_induction_on v.2 (p := fun v => a • v = 0) (fun b hb x _ => ?_)
        fun x y hx hy => by rw [smul_add, hx, hy, add_zero]
      rw [smul_smul]
      exact hV _ (pow_succ m n ▸ Ideal.mul_mem_mul ha hb) x
    · obtain ⟨v, rfl⟩ := W.mkQ_surjective v
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ha trivial)

variable (hess : ∀ X : C, (∀ n : ℤ, n ≠ 0 → ∀ f : U⟦n⟧ ⟶ X, f = 0) → Φ.essImage X)
  (htr : ∀ (X : C) (n : ℤ), ∃ T ∈ distTriang C, Nonempty (T.obj₂ ≅ X) ∧
    (∀ m < n, ∀ a : U⟦m⟧ ⟶ T.obj₁, a = 0) ∧ ∀ m, n ≤ m → ∀ a : U⟦m⟧ ⟶ T.obj₃, a = 0)

include hess htr

/-- **Bounded objects killed by a power of an ideal** are built from the modules killed by the
ideal. -/
theorem prop_of_pow_smul_eq_zero [∀ n : ℤ, (shiftFunctor C n).Linear A] (n l : ℕ) :
    ∀ (a : ℤ) (X : C), (∀ i < a, ∀ f : U⟦i⟧ ⟶ X, f = 0) → (∀ i, a + l ≤ i → ∀ f : U⟦i⟧ ⟶ X, f = 0) →
    (∀ r ∈ m ^ n, ∀ (i : ℤ) (f : U⟦i⟧ ⟶ X), r • f = 0) → Q X := by
  induction l with
  | zero =>
    intro a X h₁ h₂ _
    exact Q.prop_of_isZero (hgen X fun n f => (lt_or_ge n a).elim (fun h => h₁ n h f)
      fun h => h₂ n (by simpa using h) f)
  | succ l ih =>
    intro a X h₁ h₂ h₃
    obtain ⟨T, hT, ⟨i⟩, hP, hB⟩ := htr X (a + 1)
    have hi : ∀ m : ℤ, (∀ f : U⟦m⟧ ⟶ X, f = 0) → ∀ f : U⟦m⟧ ⟶ T.obj₂, f = 0 := fun m hm f =>
      (cancel_mono i.hom).1 ((hm _).trans zero_comp.symm)
    have hi' : ∀ r ∈ m ^ n, ∀ (j : ℤ) (f : U⟦j⟧ ⟶ T.obj₂), r • f = 0 := fun r hr j f =>
      (cancel_mono i.hom).1 ((Linear.smul_comp _ _ _ r f i.hom).trans
        ((h₃ r hr j _).trans zero_comp.symm))
    have hfac : ∀ j < a + 1, ∀ x : U⟦j⟧ ⟶ T.obj₃, ∃ y, x = y ≫ T.mor₂ := fun j hj x =>
      Triangle.coyoneda_exact₃ _ hT x
        (forall_hom_shift_eq_zero (sub_add_cancel j 1) (fun y => hP (j - 1) (by omega) y) _)
    refine Q.prop_of_iso i (Q.ext_of_isTriangulatedClosed₂ _ hT
      (ih (a + 1) T.obj₁ hP (fun j hj x => ?_) fun r hr j x => ?_) ?_)
    · obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) x
        (hi j (h₂ j (by push_cast; omega)) _)
      rw [hy, forall_hom_shift_eq_zero (show j + 1 + -1 = j by omega)
        (fun z => hB (j + 1) (by omega) z) y]
      exact zero_comp
    · by_cases hj : j < a + 1
      · rw [hP j hj x, smul_zero]
      · obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (r • x)
          ((Linear.smul_comp _ _ _ r x T.mor₁).trans (hi' r hr j _))
        rw [hy, forall_hom_shift_eq_zero (show j + 1 + -1 = j by omega)
          (fun z => hB (j + 1) (by omega) z) y]
        exact zero_comp
    · obtain ⟨V, ⟨v⟩⟩ := hess (T.obj₃⟦-a⟧) fun n hn x =>
        forall_hom_shift_eq_zero (show n + a + -a = n by omega) (fun y =>
          (lt_or_ge (n + a) (a + 1)).elim (fun h => by
            obtain ⟨z, hz⟩ := hfac _ h y
            rw [hz, hi _ (h₁ (n + a) (by omega)) z, zero_comp]) fun h => hB (n + a) h y) x
      have hV := prop_obj_of_pow_smul_eq_zero hgen e he hdeg Q hm n V fun r hr x => by
        obtain ⟨f, rfl⟩ := (e V).surjective x
        have hf : r • f = 0 := (cancel_mono v.hom).1 ((Linear.smul_comp _ _ _ r f v.hom).trans
          ((forall_smul_hom_shift_eq_zero r (add_neg_cancel a) (fun g => by
            obtain ⟨y, rfl⟩ := hfac a (lt_add_one a) g
            rw [← Linear.smul_comp, hi' r hr, zero_comp]) _).trans zero_comp.symm))
        rw [← map_smul, hf, map_zero]
      exact Q.prop_of_iso ((shiftFunctorCompIsoId C (-a) a (by omega)).app _)
        (Q.le_shift a _ (Q.prop_of_iso v hV))

end SatakeTheory.MainEquivalence
