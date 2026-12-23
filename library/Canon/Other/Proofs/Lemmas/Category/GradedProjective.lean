import Canon.Other.Proofs.Category.GradedProjective.Rank

/-!
# Free modules of rank one among graded projective modules
-/

noncomputable section

namespace Canon.GradedProjective

open CategoryTheory

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜]

/-- The free module `A{a}`. -/
def free (a : ℤ) : GradedProjective 𝒜 :=
  ofIdempotent a 1 (SetLike.GradedOne.one_mem (A := 𝒜)) (mul_one 1)

/-- A map `A{a} ⟶ A{b}` is an element of degree `a - b`. -/
def freeHomEquiv (a b : ℤ) : (free (𝒜 := 𝒜) a ⟶ free b) ≃ₗ[k] 𝒜 (a - b) where
  toFun f := ⟨matrix f () (), matrix_mem f () ()⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := homMk (Matrix.of fun _ _ => c.1) (fun _ _ => c.2)
    (Matrix.ext fun _ _ => by
      show ∑ _l : Unit, (1 : A) * c.1 = c.1
      simp)
    (Matrix.ext fun _ _ => by
      show ∑ _l : Unit, c.1 * (1 : A) = c.1
      simp)
  left_inv _ := hom_ext rfl
  right_inv _ := rfl

/-- The shift of a free module is free. -/
def shiftFreeIso (a n : ℤ) : (shift n).obj (free (𝒜 := 𝒜) a) ≅ free (a + n) :=
  isoOfEquiv (X := (shift n).obj (free (𝒜 := 𝒜) a)) (Y := free (a + n)) (Equiv.refl Unit)
    (fun _ => rfl) rfl

/-- `gdim HOM(A{a}, A{b})` has coefficient `dim A_(a + n - b)` at `q ^ n`. -/
lemma coeff_homRank_free {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} [SetLike.GradedMonoid 𝒜] (hbdd : ∃ b, ∀ n < b, 𝒜 n = ⊥) (a b n : ℤ) :
    (homRank hbdd (free (𝒜 := 𝒜) a) (free b)).coeff n = Module.finrank k (𝒜 (a + n - b)) := by
  rw [coeff_homRank, (Linear.homCongr k (shiftFreeIso a n) (Iso.refl (free b))).finrank_eq,
    (freeHomEquiv (a + n) b).finrank_eq]

section rows

open Matrix

/-- A degree preserving linear map of the modules comes from exactly one map. -/
lemma existsUnique_hom {X Y : GradedProjective 𝒜} (f : rowModule X →ₗ[A] rowModule Y)
    (hf : ∀ (v : rowModule X) (n : ℤ), v.1 ∈ rowPiece X n → (f v).1 ∈ rowPiece Y n) :
    ∃! g : X ⟶ Y, ∀ v : rowModule X, (f v).1 = v.1 ᵥ* matrix g := by
  have hrow (i : X.index) : X.idem i ∈ rowModule X := by
    show X.idem i ᵥ* X.idem = X.idem i
    rw [← mul_apply_eq_vecMul, X.idem_mul_idem]
  have hsum (v : rowModule X) : v = ∑ i, v.1 i • (⟨X.idem i, hrow i⟩ : rowModule X) := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [Submodule.coe_smul]
    rw [← vecMul_eq_sum]
    exact v.2.symm
  let M : Matrix X.index Y.index A := Matrix.of fun i => (f ⟨X.idem i, hrow i⟩).1
  have happly (v : rowModule X) : (f v).1 = v.1 ᵥ* M := by
    conv_lhs => rw [hsum v, map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [map_smul, Submodule.coe_smul]
    rw [vecMul_eq_sum]
    rfl
  let g : X ⟶ Y := homMk M
    (fun i j => hf ⟨X.idem i, hrow i⟩ (X.deg i) (fun l _ => X.idem_mem i l) j trivial)
    (Matrix.ext fun i => congrFun
      ((mul_apply_eq_vecMul _ _ i).trans (happly ⟨X.idem i, hrow i⟩).symm))
    (Matrix.ext fun i => congrFun
      ((mul_apply_eq_vecMul _ _ i).trans (f ⟨X.idem i, hrow i⟩).2))
  refine ⟨g, happly, fun g' hg' => GradedProjective.hom_ext (Matrix.ext fun i => congrFun ?_)⟩
  rw [← idem_mul_matrix g', mul_apply_eq_vecMul, ← hg' ⟨X.idem i, hrow i⟩]
  rfl

/-- Presentations whose modules are isomorphic by a degree preserving map are isomorphic. -/
lemma nonempty_iso_of_rowEquiv {X Y : GradedProjective 𝒜} (f : rowModule X ≃ₗ[A] rowModule Y)
    (hf : ∀ (v : rowModule X) (n : ℤ), v.1 ∈ rowPiece X n ↔ (f v).1 ∈ rowPiece Y n) :
    Nonempty (X ≅ Y) := by
  obtain ⟨g, (hg : ∀ v, (f v).1 = v.1 ᵥ* matrix g), -⟩ :=
    existsUnique_hom f.toLinearMap fun v n h => (hf v n).1 h
  obtain ⟨g', (hg' : ∀ v, (f.symm v).1 = v.1 ᵥ* matrix g'), -⟩ :=
    existsUnique_hom f.symm.toLinearMap fun v n h =>
      (hf (f.symm v) n).2 (by rwa [f.apply_symm_apply])
  have hid (Z : GradedProjective 𝒜) (h : Z ⟶ Z)
      (hh : ∀ v : rowModule Z, v.1 = v.1 ᵥ* matrix h) : h = 𝟙 Z := by
    obtain ⟨u, -, hu⟩ := existsUnique_hom (X := Z) (Y := Z) LinearMap.id fun _ _ h => h
    exact (hu h hh).trans (hu (𝟙 Z) fun v => v.2.symm).symm
  refine ⟨⟨g, g', hid X _ fun v => ?_, hid Y _ fun v => ?_⟩⟩
  · rw [matrix_comp, ← vecMul_vecMul, ← hg v, ← hg' (f v)]
    exact congrArg Subtype.val (f.symm_apply_apply v).symm
  · rw [matrix_comp, ← vecMul_vecMul, ← hg' v, ← hg (f.symm v)]
    exact congrArg Subtype.val (f.apply_symm_apply v).symm

end rows

variable (θ : A →ₐ[k] Aᵐᵒᵖ) (hθ : ∀ ⦃n : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 n → (θ a).unop ∈ 𝒜 n)

/-- The dual of `A{a}` is `A{-a}`. -/
def dualFreeIso (a : ℤ) : dualObj θ hθ (free a) ≅ free (-a) :=
  isoOfEquiv (X := dualObj θ hθ (free a)) (Y := free (-a)) (Equiv.refl Unit) (fun _ => rfl)
    (Matrix.ext fun _ _ => by
      show (1 : A) = (θ 1).unop
      simp)

end Canon.GradedProjective
