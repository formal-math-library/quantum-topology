import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Unitary.MonoidalDagger
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Non-negative objects for a monoidal dagger

Let a monoidal dagger act on a category split by a family `s`. An object is non-negative when
`f ≫ f†` is a non-negative scalar for every morphism `f` from the family into it. The dagger has no
isotropic morphisms out of such objects, and they are closed under tensor products as soon as the
products of the members of the family with a set of generators are non-negative.

## Main statements

* `Canon.MonoidalDagger.IsNonnegObject.exists_resolution`: orthonormal resolutions of the identity.
* `Canon.MonoidalDagger.IsNonnegObject.tensor`,
  `Canon.MonoidalDagger.isNonnegObject_tensor_of_generators`.
-/

open CategoryTheory MonoidalCategory ComplexConjugate

noncomputable section

namespace Canon.MonoidalDagger

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  (U : MonoidalDagger C) {ι : Type} {s : ι → C}

/-- The squares `f ≫ f†` of the morphisms from the family into `X` are non-negative scalars. -/
def IsNonnegObject (s : ι → C) (X : C) : Prop :=
  ∀ (i : ι) (f : s i ⟶ X), ∃ c : ℝ, 0 ≤ c ∧ f ≫ U.dagger f = (c : ℂ) • 𝟙 (s i)

variable {U} {X Y : C}

/-- An object that embeds isometrically in a non-negative one is non-negative. -/
theorem IsNonnegObject.of_isometry (hX : U.IsNonnegObject s X) {e : Y ⟶ X}
    (he : e ≫ U.dagger e = 𝟙 Y) : U.IsNonnegObject s Y := fun i f => by
  obtain ⟨c, hc, h⟩ := hX i (f ≫ e)
  refine ⟨c, hc, ?_⟩
  rw [← h, U.dagger_comp, Category.assoc, ← Category.assoc e, he, Category.id_comp]

/-- If the identity of `X` is a sum of `f ≫ f†` through non-negative objects, `X` is
non-negative. -/
theorem IsNonnegObject.of_resolution {J : Type} [Fintype J] {W : J → C}
    (u : ∀ a, W a ⟶ X) (hu : ∑ a, U.dagger (u a) ≫ u a = 𝟙 X)
    (hW : ∀ a, U.IsNonnegObject s (W a)) : U.IsNonnegObject s X := fun i f => by
  choose c hc h using fun a => hW a i (f ≫ U.dagger (u a))
  refine ⟨∑ a, c a, Finset.sum_nonneg fun a _ => hc a, ?_⟩
  rw [Complex.ofReal_sum, Finset.sum_smul]
  conv_lhs => rw [← Category.id_comp (U.dagger f), ← hu, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← h a]
  simp [U.dagger_comp, U.dagger_dagger]

variable (hs : IsSplittingFamily ℂ s)

include hs

/-- A morphism of square zero into a non-negative object is zero. -/
theorem IsNonnegObject.eq_zero_of_comp_dagger (hX : U.IsNonnegObject s X) {i : ι} {f : s i ⟶ X}
    (hf : f ≫ U.dagger f = 0) : f = 0 := by
  refine hs.eq_zero_of_forall_comp_eq_zero f fun j u => ?_
  by_cases hij : i = j
  swap; · exact hs.eq_zero i j hij _
  subst hij
  obtain ⟨b, hb⟩ := hs.exists_smul i (f ≫ u)
  obtain ⟨d, hd0, hd⟩ := hX i (U.dagger u)
  rw [U.dagger_dagger] at hd
  have hb' : U.dagger u ≫ U.dagger f = conj b • 𝟙 (s i) := by
    rw [← U.dagger_comp, hb, U.dagger_smul, U.dagger_id]
  rw [hb]
  suffices Complex.normSq b = 0 by rw [Complex.normSq_eq_zero.1 this, zero_smul]
  by_contra hn
  have hpos : 0 < Complex.normSq b := lt_of_le_of_ne (Complex.normSq_nonneg b) (Ne.symm hn)
  obtain ⟨c', hc', h'⟩ := hX i
    (U.dagger u + ((-(d + 1) / Complex.normSq b : ℝ) * conj b : ℂ) • f)
  have key' : (c' : ℂ) = (d : ℂ) + 2 * ((-(d + 1) / Complex.normSq b : ℝ) : ℂ) * (b * conj b) := by
    refine (smul_left_injective ℂ (hs.id_ne_zero i)) ?_
    show (c' : ℂ) • 𝟙 (s i) = _ • 𝟙 (s i)
    rw [← h', U.dagger_add, U.dagger_smul, U.dagger_dagger]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
      hd, hb, hb', hf, smul_zero, smul_smul, add_zero, map_mul, Complex.conj_ofReal,
      Complex.conj_conj]
    module
  rw [Complex.mul_conj] at key'
  have e : c' = d + 2 * (-(d + 1) / Complex.normSq b) * Complex.normSq b := by exact_mod_cast key'
  rw [mul_assoc, div_mul_cancel₀ _ hn] at e
  linarith

/-- The members of the family are non-negative. -/
theorem isNonnegObject_self (j : ι) : U.IsNonnegObject s (s j) := fun i f => by
  by_cases hij : i = j
  · subst hij
    obtain ⟨c, rfl⟩ := hs.exists_smul i f
    refine ⟨Complex.normSq c, Complex.normSq_nonneg c, ?_⟩
    rw [U.dagger_smul, U.dagger_id, Linear.comp_smul, Linear.smul_comp, Category.id_comp, smul_smul,
      mul_comm, Complex.mul_conj]
  · exact ⟨0, le_rfl, by simp [hs.eq_zero i j hij f]⟩

/-- The dagger has no isotropic morphisms into a non-negative object. -/
theorem IsNonnegObject.eq_zero_of_dagger_comp_self (hX : U.IsNonnegObject s X) {f : X ⟶ Y}
    (hf : U.dagger f ≫ f = 0) : f = 0 := by
  obtain ⟨n, idx, u, v, huv⟩ := hs.exists_sum_eq_id Y
  have h0 : U.dagger f = 0 := by
    rw [← Category.id_comp (U.dagger f), ← huv, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Category.assoc, hX.eq_zero_of_comp_dagger hs (f := v a ≫ U.dagger f) ?_,
      Limits.comp_zero]
    rw [U.dagger_comp, U.dagger_dagger, Category.assoc, ← Category.assoc (U.dagger f), hf,
      Limits.zero_comp, Limits.comp_zero]
  rw [← U.dagger_dagger f, h0, U.dagger_zero]

/-- The identity of a non-negative object is the sum of `f ≫ f†` over orthonormal morphisms from
the family. -/
theorem IsNonnegObject.exists_resolution (hX : U.IsNonnegObject s X) :
    ∃ (J : Type) (_ : Fintype J) (idx : J → ι) (u : ∀ a, s (idx a) ⟶ X),
      ∑ a, U.dagger (u a) ≫ u a = 𝟙 X := by
  classical
  obtain ⟨T, hT⟩ := hs.exists_finset X
  choose c hc using fun (x : ι) (f g : s x ⟶ X) => hs.exists_smul x (g ≫ U.dagger f)
  have hinj := fun x => smul_left_injective ℂ (hs.id_ne_zero x)
  let core := fun x : ι => ({
    inner := c x
    conj_inner_symm := fun f g => hinj x <| by
      show conj (c x g f) • 𝟙 (s x) = c x f g • 𝟙 (s x)
      rw [← hc, ← U.dagger_id, ← U.dagger_smul, ← hc, U.dagger_comp, U.dagger_dagger]
    re_inner_nonneg := fun f => by
      obtain ⟨r, hr, h⟩ := hX x f
      rw [hinj x ((hc x f f).symm.trans h)]
      simpa using hr
    add_left := fun f g h => hinj x <| by
      show c x (f + g) h • 𝟙 (s x) = (c x f h + c x g h) • 𝟙 (s x)
      rw [add_smul, ← hc, ← hc, ← hc, U.dagger_add, Preadditive.comp_add]
    smul_left := fun f g r => hinj x <| by
      show c x (r • f) g • 𝟙 (s x) = (conj r * c x f g) • 𝟙 (s x)
      rw [mul_smul, ← hc, ← hc, U.dagger_smul, Linear.comp_smul]
    definite := fun f h => hX.eq_zero_of_comp_dagger hs (by rw [hc, h, zero_smul]) } :
      InnerProductSpace.Core ℂ (s x ⟶ X))
  let : ∀ x : ι, NormedAddCommGroup (s x ⟶ X) := fun x =>
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (core x)
  let : ∀ x : ι, InnerProductSpace ℂ (s x ⟶ X) := fun x =>
    InnerProductSpace.ofCore (core x).toCore
  have : ∀ x, FiniteDimensional ℂ (s x ⟶ X) := fun x => hs.finite_hom x X
  let b := fun x : ι => stdOrthonormalBasis ℂ (s x ⟶ X)
  let J := Σ x : T, Fin (Module.finrank ℂ (s x ⟶ X))
  let u : ∀ a : J, s a.1 ⟶ X := fun a => b _ a.2
  obtain ⟨n, jdx, p, q, htot⟩ := hs.exists_sum_eq_id X
  refine ⟨J, inferInstance, fun a => a.1, u, ?_⟩
  rw [← Category.id_comp (∑ a, U.dagger (u a) ≫ u a), ← htot, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Category.assoc]
  by_cases hq : q r = 0
  · rw [hq, Limits.zero_comp]
  congr 1
  have hr : jdx r ∈ T := by
    by_contra hr
    exact hq (hT _ hr _)
  conv_rhs => rw [← (b (jdx r)).sum_repr' (q r)]
  rw [Preadditive.comp_sum, Fintype.sum_sigma,
    Finset.sum_eq_single (⟨jdx r, hr⟩ : T) _ (by simp)]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Category.assoc, hc, Linear.smul_comp, Category.id_comp]
    rfl
  · intro x _ hx
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← Category.assoc, hs.eq_zero (jdx r) _ (fun h => hx (Subtype.ext h.symm))
      (q r ≫ _), Limits.zero_comp]

variable [MonoidalPreadditive C]

/-- Products of non-negative objects are non-negative if those of the family are. -/
theorem IsNonnegObject.tensor (hX : U.IsNonnegObject s X) (hY : U.IsNonnegObject s Y)
    (h : ∀ i j, U.IsNonnegObject s (s i ⊗ s j)) : U.IsNonnegObject s (X ⊗ Y) := by
  obtain ⟨J, _, idx, u, hu⟩ := hX.exists_resolution hs
  obtain ⟨K, _, jdx, w, hw⟩ := hY.exists_resolution hs
  refine .of_resolution (fun a : J × K => u a.1 ⊗ₘ w a.2) ?_ fun a => h _ _
  simp only [U.dagger_tensorHom, tensorHom_comp_tensorHom]
  rw [Fintype.sum_prod_type]
  simp only [← tensor_sum, hw, ← sum_tensor, hu, id_tensorHom_id]

/-- The product of a non-negative object with a fixed one is non-negative if those of the family
are. -/
theorem IsNonnegObject.tensor_right (hX : U.IsNonnegObject s X) (W : C)
    (h : ∀ i, U.IsNonnegObject s (s i ⊗ W)) : U.IsNonnegObject s (X ⊗ W) := by
  obtain ⟨J, _, idx, u, hu⟩ := hX.exists_resolution hs
  refine .of_resolution (fun a : J => u a ⊗ₘ 𝟙 W) ?_ fun a => h _
  simp only [U.dagger_tensorHom, U.dagger_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [← sum_tensor, hu, id_tensorHom_id]

/-- If every member of the family outside `G` maps into the product of a smaller member and one in
`G`, it is enough that the products of the family with `G` are non-negative. -/
theorem isNonnegObject_tensor_of_generators (G : Set ι) (μ : ι → ℕ)
    (hG : ∀ i, ∀ g ∈ G, U.IsNonnegObject s (s i ⊗ s g))
    (hgen : ∀ j ∉ G, ∃ j', μ j' < μ j ∧ ∃ g ∈ G, ∃ f : s j ⟶ s j' ⊗ s g, f ≠ 0) (i j : ι) :
    U.IsNonnegObject s (s i ⊗ s j) := by
  induction hn : μ j using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
    by_cases hj : j ∈ G
    · exact hG i j hj
    obtain ⟨j', hlt, g, hg, f, hf⟩ := hgen j hj
    have hmid : U.IsNonnegObject s (s j' ⊗ s g) := hG j' g hg
    obtain ⟨c, hc, hcf⟩ := hmid j f
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hf (hmid.eq_zero_of_comp_dagger hs (by simpa using hcf))
    have he : ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • f) ≫ U.dagger ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • f) =
        𝟙 (s j) := by
      rw [U.dagger_smul, Linear.comp_smul, Linear.smul_comp, hcf, Complex.conj_ofReal, smul_smul,
        smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      conv_rhs => rw [← one_smul ℂ (𝟙 (s j))]
      rw [← mul_inv, Real.mul_self_sqrt hc, inv_mul_cancel₀ hc0, Complex.ofReal_one]
    have hbig : U.IsNonnegObject s ((s i ⊗ s j') ⊗ s g) :=
      (ih _ (hn ▸ hlt) i j' rfl).tensor_right hs _ fun a => hG a g hg
    have hbig' : U.IsNonnegObject s (s i ⊗ s j' ⊗ s g) :=
      hbig.of_isometry (e := (α_ (s i) (s j') (s g)).inv) <| by
        rw [← U.dagger_associator, U.dagger_dagger, U.dagger_associator, Iso.inv_hom_id]
    refine hbig'.of_isometry (e := 𝟙 (s i) ⊗ₘ ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • f)) ?_
    rw [U.dagger_tensorHom, U.dagger_id, tensorHom_comp_tensorHom, Category.id_comp, he,
      id_tensorHom_id]

end Canon.MonoidalDagger

end
