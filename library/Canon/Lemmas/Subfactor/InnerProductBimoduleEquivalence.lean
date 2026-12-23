import Canon.Lemmas.Subfactor.InnerProductBimoduleCat
import Canon.Lemmas.Subfactor.UnitaryLift
import Canon.Lemmas.TensorCat.CStar.HomTrace
import Canon.Lemmas.TensorCat.CStar.Polar
import Canon.TensorCat.UnitaryEquivalence
import Mathlib.Analysis.Real.Sqrt

/-!
# Lifts to bimodules with inner products

Let `A` be a complex algebra with a definite involution, `K` a monoidal class of
`A`-`A`-bimodules, `D` a unitary fusion category in the sense of C*-categories and
`Φ` a full and faithful linear monoidal functor from `D` to the `A`-`A`-bimodules with values in
`K`. A choice of inner products with finite frames on the bimodules `Φ d` lifts `Φ` to a functor
`Subfactor.FormBimod.lift` from `D` to the category `Subfactor.FormBimod K` of the bimodules of
`K` with inner products. When the inner products form a unitary lift of `Φ`
(`Subfactor.UnitaryLift`: `Φ` carries daggers to adjoints and its structure maps preserve the
inner products), the lifted functor is unitary monoidal
(`Subfactor.FormBimod.isUnitaryMonoidalFunctor_lift`).

The point is that a bimodule `Y` with an inner product that is isomorphic to `Φ d` is unitarily
isomorphic to it: for an isomorphism `i : Φ d ≅ Y` the endomorphism `i ≫ i†` of `Φ d` is `Φ k`
with `k` self-adjoint and positive on the morphisms out of simple objects, because the inner
products are definite (`Subfactor.BimodPairing.exists_real_of_comp_adjoint_eq_smul`); such a `k` is
`g ≫ g†` for an isomorphism `g`, and `Φ g⁻¹ ≫ i` is unitary
(`Subfactor.FormBimod.exists_unitary_iso_lift`).
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory TensorProduct MulOpposite ModuleCat.Algebra
open TensorCat TensorCat.DaggerCategory

namespace Subfactor

/-- If `h ≫ h† = z • 𝟙` for a map `h` of bimodules with inner products whose source is not zero,
and the involution of `A` is definite, the scalar `z` is real and non-negative. -/
theorem BimodPairing.exists_real_of_comp_adjoint_eq_smul {A : Type u} [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A] [IsStarDefinite A] {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}
    (φ : BimodPairing X) (ψ : BimodPairing Y) (h : X ⟶ Y) {z : ℂ}
    (hz : h ≫ adjoint φ ψ h = z • 𝟙 X) {x : X} (hx : x ≠ 0) : ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  have key : ψ (h.hom x) (h.hom x) = z • φ x x := by
    rw [← adjoint_apply_right φ ψ h x (h.hom x), ← LinearMap.comp_apply, ← ModuleCat.hom_comp, hz,
      ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply,
      φ.map_smul_right]
  have hne : φ x x ≠ 0 := fun h0 => hx (φ.eq_zero_of_self_eq_zero h0)
  have hstar : star z = z := by
    have h1 := congrArg star key
    rw [ψ.star_apply, star_smul, φ.star_apply, key] at h1
    have h2 : (z - star z) • φ x x = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact (sub_eq_zero.1 h3).symm
    · exact absurd h3 hne
  have hzre : z = (z.re : ℂ) := (Complex.conj_eq_iff_re.1 hstar).symm
  refine ⟨z.re, ?_, hzre⟩
  by_contra hneg
  push Not at hneg
  have hs0 : 0 < Real.sqrt (-z.re) := Real.sqrt_pos.2 (by linarith)
  have hss : star ((Real.sqrt (-z.re) : ℝ) : ℂ) * ((Real.sqrt (-z.re) : ℝ) : ℂ) = -z := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by linarith), Complex.ofReal_neg, ← hzre]
  have hsum : ψ (h.hom x) (h.hom x) +
      φ (((Real.sqrt (-z.re) : ℝ) : ℂ) • x) (((Real.sqrt (-z.re) : ℝ) : ℂ) • x) = 0 := by
    rw [key, φ.map_smul_left, φ.map_smul_right, smul_smul, ← add_smul, hss, add_neg_cancel,
      zero_smul]
  have h0 := eq_zero_of_sum_self_eq_zero' (ι := Bool) (X := fun b => bif b then Y else X)
    (fun b => match b with
      | true => ψ
      | false => φ)
    (fun b => match b with
      | true => h.hom x
      | false => ((Real.sqrt (-z.re) : ℝ) : ℂ) • x)
    (by rw [Fintype.sum_bool]; exact hsum) false
  rcases smul_eq_zero.1 h0 with h3 | h3
  · exact hs0.ne' (Complex.ofReal_eq_zero.1 h3)
  · exact hx h3

/-- A map of bimodules with inner products whose adjoint is a retraction of it preserves the
inner products. -/
theorem BimodPairing.apply_apply_of_adjoint_eq {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
    {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} (φ : BimodPairing X) (ψ : BimodPairing Y) {f : X ⟶ Y}
    {g : Y ⟶ X} (h : adjoint φ ψ f = g) (hfg : f ≫ g = 𝟙 X) (s t : X) :
    ψ (f.hom s) (f.hom t) = φ s t := by
  have h1 : g.hom (f.hom s) = s := congrArg (fun k : X ⟶ X => k.hom s) hfg
  have h2 := adjoint_apply_left φ ψ f (f.hom s) t
  rw [h, h1] at h2
  exact h2.symm

namespace FormBimod

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
  (K : ObjectProperty (BimodCatB ℂ A))
  {D : Type u₁} [Category.{v₁} D]
  (Φ : D ⥤ BimodCatB ℂ A) (hK : ∀ d, K (Φ.obj d))
  (φ : ∀ d, BimodPairing (Φ.obj d).toModuleCat)

/-- The lift of a functor `Φ` to bimodules with values in the class `K`, together with an inner
product on every value, to the category of the bimodules of `K` with inner products. -/
def lift : D ⥤ FormBimod K where
  obj d := ⟨⟨Φ.obj d, hK d⟩, φ d⟩
  map g := InducedCategory.homMk (ObjectProperty.homMk (Φ.map g))
  map_id d := by
    ext : 1
    exact Φ.map_id d
  map_comp f g := by
    ext : 1
    exact Φ.map_comp f g

section Monoidal

variable [MonoidalCategory D] [K.IsMonoidal] [Φ.Monoidal]

/-- The lift of a monoidal functor to the bimodules with inner products is monoidal, with the
unit and tensor isomorphisms of the functor. -/
noncomputable instance : (lift K Φ hK φ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := InducedCategory.isoMk (K.isoMk (Functor.Monoidal.εIso Φ))
      μIso := fun c d => InducedCategory.isoMk (K.isoMk (Functor.Monoidal.μIso Φ c d))
      μIso_hom_natural_left := fun f X' => by
        ext : 1
        exact Functor.LaxMonoidal.μ_natural_left Φ f X'
      μIso_hom_natural_right := fun X' f => by
        ext : 1
        exact Functor.LaxMonoidal.μ_natural_right Φ X' f
      associativity := fun X Y Z => by
        ext : 1
        exact Functor.LaxMonoidal.associativity Φ X Y Z
      left_unitality := fun X => by
        ext : 1
        exact Functor.LaxMonoidal.left_unitality Φ X
      right_unitality := fun X => by
        ext : 1
        exact Functor.LaxMonoidal.right_unitality Φ X }

end Monoidal

/-- The lift of a faithful functor is faithful. -/
instance [Φ.Faithful] : (lift K Φ hK φ).Faithful where
  map_injective h := Φ.map_injective (congrArg (fun k => k.hom.hom) h)

/-- The lift of a full functor is full: the morphisms of bimodules with inner products are all
the maps of bimodules. -/
instance [Φ.Full] : (lift K Φ hK φ).Full where
  map_surjective h := ⟨Φ.preimage h.hom.hom, by
    ext : 1
    exact Φ.map_preimage h.hom.hom⟩

/-- The lift of an additive functor is additive. -/
instance [Preadditive D] [Φ.Additive] : (lift K Φ hK φ).Additive where
  map_add := by
    intros
    ext : 1
    exact Φ.map_add

/-- The lift of a linear functor is linear. -/
instance [Preadditive D] [Linear ℂ D] [Φ.Linear ℂ] : (lift K Φ hK φ).Linear ℂ where
  map_smul f r := by
    ext : 1
    exact Φ.map_smul r f

section Dagger

variable [StarModule ℂ A]

variable {K} in
/-- In the category of bimodules with inner products the adjoint of a tensor product of maps is
the tensor product of the adjoints. -/
theorem dagger_tensorHom [K.IsMonoidal] {W X Y Z : FormBimod K} (f : W ⟶ X) (g : Y ⟶ Z) :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g := by
  ext : 1
  exact BimodPairing.adjoint_map W.form Y.form X.form Z.form f.hom.hom g.hom.hom

variable [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [DaggerCategory D] [Φ.Monoidal]
  (L : UnitaryLift Φ)

omit [StarModule ℂ A] in
/-- For a unitary lift of `Φ`, the adjoint of `Φ g` is `Φ (g†)`. -/
theorem adjoint_map_of_unitaryLift {c d : D} (g : c ⟶ d) :
    BimodPairing.adjoint (L.form c) (L.form d) (Φ.map g) = Φ.map (dagger g) :=
  (BimodPairing.eq_adjoint fun y x => L.map_dagger g y x).symm

/-- The lift of `Φ` by a unitary lift commutes with the daggers. -/
theorem isDaggerFunctor_lift : IsDaggerFunctor (lift K Φ hK L.form) := fun c d g => by
  ext : 1
  exact (adjoint_map_of_unitaryLift Φ L g).symm

/-- The lift of `Φ` by a unitary lift is a unitary monoidal functor: it commutes with the
daggers, and its tensor and unit isomorphisms are unitary since they preserve the inner
products. -/
theorem isUnitaryMonoidalFunctor_lift [K.IsMonoidal] :
    IsUnitaryMonoidalFunctor (lift K Φ hK L.form) := by
  refine ⟨isDaggerFunctor_lift K Φ hK L, fun c d => ?_, ?_⟩
  · ext : 1
    exact BimodPairing.adjoint_of_isometry _ _ (Functor.Monoidal.μIso Φ c d) (L.μ_isometry c d)
  · ext : 1
    exact BimodPairing.adjoint_of_isometry _ _ (Functor.Monoidal.εIso Φ) L.ε_isometry

/-- Inner products `φ` on the values of a monoidal functor `Φ` to bimodules are those of a
unitary lift of `Φ` exactly when the lift of `Φ` by `φ` to the bimodules with inner products is a
unitary monoidal functor for the adjoint as the dagger. -/
theorem exists_unitaryLift_form_eq_iff [K.IsMonoidal] :
    (∃ L : UnitaryLift Φ, L.form = φ) ↔ IsUnitaryMonoidalFunctor (lift K Φ hK φ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨L, rfl⟩
    exact isUnitaryMonoidalFunctor_lift K Φ hK L
  rintro ⟨hdag, hμ, hε⟩
  refine ⟨⟨φ, fun {c d} g y x => ?_, fun c d s t => ?_, fun s t => ?_⟩, rfl⟩
  · have h : Φ.map (dagger g) = BimodPairing.adjoint (φ c) (φ d) (Φ.map g) :=
      congrArg (fun f => f.hom.hom) (hdag g)
    rw [h]
    exact BimodPairing.adjoint_apply_left (φ c) (φ d) (Φ.map g) y x
  · exact BimodPairing.apply_apply_of_adjoint_eq (BimodPairing.tensor (φ c) (φ d)) (φ (c ⊗ d))
      (congrArg (fun f => f.hom.hom) (hμ c d)) (Functor.Monoidal.μ_δ Φ c d) s t
  · exact BimodPairing.apply_apply_of_adjoint_eq (BimodPairing.unit A) (φ (𝟙_ D))
      (congrArg (fun f => f.hom.hom) hε) (Functor.Monoidal.ε_η Φ) s t

end Dagger

section Equivalence

variable [StarModule ℂ A] [IsStarDefinite A] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [IsFusion ℂ D] [DaggerCategory D] [IsCStarFusion D] [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]
  [Φ.Full] [Φ.Faithful] (L : UnitaryLift Φ)

/-- A bimodule with an inner product that is isomorphic, as a bimodule, to a value `Φ d` of a
full and faithful functor `Φ` on a unitary fusion category in the sense of C*-categories is
unitarily isomorphic to the value at `d` of the lift of `Φ` by a unitary lift. For an isomorphism
`i`, the endomorphism `i ≫ i†` is `Φ k` for a self-adjoint isomorphism `k` that is positive on
the morphisms out of simple objects, so `k = g ≫ g†` and `Φ g⁻¹ ≫ i` is unitary. -/
theorem exists_unitary_iso_lift (Y : FormBimod K) {d : D} (i₀ : Φ.obj d ≅ Y.obj.obj) :
    ∃ u : (lift K Φ hK L.form).obj d ≅ Y, dagger u.hom = u.inv := by
  have hΨd : IsDaggerFunctor (lift K Φ hK L.form) := isDaggerFunctor_lift K Φ hK L
  let i : (lift K Φ hK L.form).obj d ≅ Y := InducedCategory.isoMk (K.isoMk i₀)
  let k₀ : d ⟶ d := (lift K Φ hK L.form).preimage (i.hom ≫ dagger i.hom)
  have hk₀ : (lift K Φ hK L.form).map k₀ = i.hom ≫ dagger i.hom :=
    (lift K Φ hK L.form).map_preimage _
  have hself : dagger k₀ = k₀ := by
    apply (lift K Φ hK L.form).map_injective
    rw [hΨd, hk₀, dagger_comp, dagger_dagger]
  have : IsIso ((lift K Φ hK L.form).map k₀) := by
    rw [hk₀]
    exact (i ≪≫ daggerIso i).isIso_hom
  have : IsIso k₀ := isIso_of_fully_faithful (lift K Φ hK L.form) k₀
  have hpos : ∀ (S : D) [Simple S] (w : S ⟶ d),
      ∃ r : ℝ, 0 ≤ r ∧ w ≫ k₀ ≫ dagger w = (r : ℂ) • 𝟙 S := by
    intro S _ w
    obtain ⟨z, hz⟩ := exists_eq_smul_id_of_simple_complex S inferInstance (w ≫ k₀ ≫ dagger w)
    have hx : ∃ x : Φ.obj S, x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h0 : 𝟙 (Φ.obj S) = 0 :=
        ModuleCat.hom_ext (M := (Φ.obj S).toModuleCat) (N := (Φ.obj S).toModuleCat)
          (LinearMap.ext fun _ => (hcon _).trans (hcon _).symm)
      exact id_nonzero S (Φ.map_injective (by rw [Φ.map_id, h0, Φ.map_zero]))
    obtain ⟨x, hx⟩ := hx
    obtain ⟨j, hj⟩ : ∃ j : Y.obj.obj ⟶ Φ.obj d,
      j = BimodPairing.adjoint (L.form d) Y.form i₀.hom := ⟨_, rfl⟩
    obtain ⟨h, hh⟩ : ∃ h : Y.obj.obj ⟶ Φ.obj S,
      h = BimodPairing.adjoint (L.form S) Y.form (Φ.map w ≫ i₀.hom) := ⟨_, rfl⟩
    have h1 : Φ.map k₀ = i₀.hom ≫ j := by
      rw [hj]
      exact congrArg (fun f => f.hom.hom) hk₀
    have h2 : h = j ≫ Φ.map (dagger w) := by
      rw [hh, hj, ← adjoint_map_of_unitaryLift Φ L w]
      exact BimodPairing.adjoint_comp (L.form S) (L.form d) Y.form (Φ.map w) i₀.hom
    have hmap : (Φ.map w ≫ i₀.hom) ≫ h = z • 𝟙 (Φ.obj S) := by
      rw [h2, Category.assoc, ← Category.assoc i₀.hom, ← h1, ← Φ.map_comp, ← Φ.map_comp, hz,
        Φ.map_smul, Φ.map_id]
    rw [hh] at hmap
    obtain ⟨r, hr, hzr⟩ := BimodPairing.exists_real_of_comp_adjoint_eq_smul (L.form S) Y.form
      (Φ.map w ≫ i₀.hom) hmap hx
    exact ⟨r, hr, by rw [hz, hzr]⟩
  obtain ⟨g, hg, hkg⟩ := exists_isIso_eq_comp_dagger_of_forall_simple k₀ hself hpos
  have hi : dagger i.hom = i.inv ≫ (lift K Φ hK L.form).map (g ≫ dagger g) := by
    rw [← hkg, hk₀, Iso.inv_hom_id_assoc]
  refine ⟨((lift K Φ hK L.form).mapIso (asIso g)).symm ≪≫ i, ?_⟩
  show dagger ((lift K Φ hK L.form).map (inv g) ≫ i.hom) = i.inv ≫ (lift K Φ hK L.form).map g
  rw [dagger_comp, hi, ← hΨd, Category.assoc, ← Functor.map_comp, Category.assoc, ← dagger_comp,
    IsIso.inv_hom_id, dagger_id, Category.comp_id]

end Equivalence

end FormBimod

end Subfactor
