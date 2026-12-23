/-
Graded vector spaces in the matrix model: the tensorator of a functor on the one-dimensional
objects, and the commutator of its scalars.
-/
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.TensoratorCochain

/-!
# The scalars of a monoidal functor on the one-dimensional objects

A monoidal functor between categories of graded vector spaces with trivial associators which
sends every one-dimensional object to a one-dimensional object has, on each product of two
one-dimensional objects, a scalar `c g h`; these scalars form a 2-cocycle. For commuting degrees
`z`, `y` the ratio `c (z * z) y / c y (z * z)` is therefore the square of `c z y / c y z`.

* `TensorCat.VecG.singleMulIso`: the product of two one-dimensional objects.
* `TensorCat.VecG.nonempty_unique_ι_obj_single`: a fully faithful linear functor sends a
  one-dimensional object to an object with one basis vector.
* `TensorCat.VecG.exists_cocycle_of_monoidal`: the scalars of a monoidal functor.
* `TensorCat.VecG.commutator_mul_self`: the square law for a 2-cocycle.
-/

universe u v v'

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

variable {k : Type u} [Field k] {G : Type v} [Group G] {G' : Type v'} [Group G']

/-- The product of the one-dimensional objects of degrees `g` and `h` is the one of degree
`l = g * h`. -/
def singleMulIso {ω : groupCohomology.mulCocycles₃ G kˣ} (g h l : G) (hl : l = g * h) :
    single k ω g ⊗ single k ω h ≅ single k ω l :=
  monoIso (X := single k ω g ⊗ single k ω h) (Y := single k ω l) (Equiv.prodPUnit PUnit)
    (fun _ => hl) fun _ => 1

/-- The one entry of `singleMulIso` is `1`. -/
theorem mat_singleMulIso_hom {ω : groupCohomology.mulCocycles₃ G kˣ} (g h l : G) (hl : l = g * h)
    (p : PUnit × PUnit) (q : PUnit) :
    mat (singleMulIso (k := k) (ω := ω) g h l hl).hom p q = 1 :=
  if_pos (t := (1 : k)) (e := 0) (c := (Equiv.prodPUnit PUnit) p = q) rfl

/-- A fully faithful linear functor between categories of graded vector spaces sends a
one-dimensional object to an object with exactly one basis vector. -/
theorem nonempty_unique_ι_obj_single {ω : groupCohomology.mulCocycles₃ G kˣ}
    {ω' : groupCohomology.mulCocycles₃ G' kˣ} (F : VecG k ω ⥤ VecG k ω')
    [F.Additive] [F.Linear k] [F.Full] [F.Faithful] (g : G) :
    Nonempty (Unique (F.obj (single k ω g)).ι) := by
  have hne : Nonempty (F.obj (single k ω g)).ι := by
    by_contra hemp
    refine id_single_ne_zero (k := k) (ω := ω) g (F.map_injective (hom_ext fun i j => ?_))
    exact absurd ⟨i⟩ hemp
  obtain ⟨i⟩ := hne
  refine ⟨@Unique.mk' _ ⟨i⟩ ⟨fun a b => ?_⟩⟩
  by_contra hab
  let X := F.obj (single k ω g)
  let P : X ⟶ X :=
    mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X) fun c => if c = a then 1 else 0
  obtain ⟨f, hf⟩ := F.map_surjective P
  rw [single_hom_eq_smul_id f, F.map_smul, CategoryTheory.Functor.map_id] at hf
  have ha := congrArg (fun t => mat t a a) hf
  have hb := congrArg (fun t => mat t b b) hf
  simp only [P, mat_smul_apply, mat_id_apply_self, mat_mono_apply, mul_one] at ha hb
  exact one_ne_zero (α := k)
    (((ha.trans ((if_pos rfl).trans (if_pos trivial))).symm).trans
      (hb.trans ((if_pos rfl).trans (if_neg (Ne.symm hab)))))

section Monoidal

variable (F : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ) ⥤
    VecG k (1 : groupCohomology.mulCocycles₃ G' kˣ))

/-- The one-dimensional object of degree `g`, with trivial associator. -/
abbrev trivLine (g : G) : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ) :=
  single k 1 g

/-- **The scalars of a monoidal functor.** If every `F δ_g` has one basis vector, the scalar
`c g h` of `F δ_g ⊗ F δ_h ⟶ F δ_(g * h)` is a nonzero 2-cocycle. -/
theorem exists_cocycle_of_monoidal [F.Monoidal]
    (hu : ∀ g, Nonempty (Unique (F.obj (trivLine g)).ι)) :
    ∃ c : G → G → k, (∀ g h, c g h ≠ 0) ∧
      (∀ a b d, c a b * c (a * b) d = c b d * c a (b * d)) ∧
      ∀ (g h l : G) (hl : l = g * h) p q,
        mat (μ F (trivLine g) (trivLine h) ≫ F.map (singleMulIso g h l hl).hom) p q = c g h := by
  let u : ∀ g, Unique (F.obj (trivLine g)).ι := fun g => (hu g).some
  let pt : ∀ g, (F.obj (trivLine g)).ι := fun g => (u g).default
  have hpt : ∀ g (i : (F.obj (trivLine g)).ι), i = pt g := fun g => (u g).uniq
  have hpt₂ : ∀ g h (p : (F.obj (trivLine g)).ι × (F.obj (trivLine h)).ι), p = (pt g, pt h) :=
    fun g h p => Prod.ext (hpt g p.1) (hpt h p.2)
  let m : ∀ g h l, l = g * h → (F.obj (trivLine g) ⊗ F.obj (trivLine h) ≅ F.obj (trivLine l)) :=
    fun g h l hl =>
    Functor.Monoidal.μIso F (trivLine g) (trivLine h) ≪≫ F.mapIso (singleMulIso g h l hl)
  let c : G → G → k := fun g h => mat (m g h (g * h) rfl).hom (pt g, pt h) (pt (g * h))
  have hc : ∀ (g h l : G) (hl : l = g * h) p q, mat (m g h l hl).hom p q = c g h := by
    rintro g h l rfl p q
    obtain rfl := hpt₂ g h p
    obtain rfl := hpt (g * h) q
    rfl
  refine ⟨c, fun g h hgh => ?_, fun a b d => ?_, fun g h l hl p q => hc g h l hl p q⟩
  · have h1 := congrArg (fun t => mat t (pt g, pt h) (pt g, pt h))
      (m g h (g * h) rfl).hom_inv_id
    rw [mat_comp_of_forall_eq _ _ _ _ _ (hpt (g * h))] at h1
    change c g h * _ = _ at h1
    rw [hgh, zero_mul, mat_id_apply_self] at h1
    exact zero_ne_one h1
  · have hσ : (singleMulIso (k := k) a b (a * b) rfl).hom ▷ trivLine d ≫
        (singleMulIso (a * b) d (a * b * d) rfl).hom =
      (α_ (trivLine a) (trivLine b) (trivLine d)).hom ≫
        trivLine a ◁ (singleMulIso b d (b * d) rfl).hom ≫
        (singleMulIso a (b * d) (a * b * d) (mul_assoc a b d)).hom := by
      refine hom_ext fun p q => ?_
      rw [mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
        mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, (PUnit.unit, PUnit.unit)) (fun _ => rfl),
        mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
        mat_whiskerRight, mat_whiskerLeft, mat_associator_hom, mat_singleMulIso_hom,
        mat_singleMulIso_hom, mat_singleMulIso_hom, mat_singleMulIso_hom]
      simp
    have key : (m a b (a * b) rfl).hom ▷ F.obj (trivLine d) ≫ (m (a * b) d (a * b * d) rfl).hom =
        (α_ (F.obj (trivLine a)) (F.obj (trivLine b)) (F.obj (trivLine d))).hom ≫
          F.obj (trivLine a) ◁ (m b d (b * d) rfl).hom ≫
            (m a (b * d) (a * b * d) (mul_assoc a b d)).hom := by
      simp only [m, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
        comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        μ_natural_left_assoc, μ_natural_right_assoc, ← Functor.map_comp]
      rw [hσ]
      simp
    have h1 := congrArg (fun t => mat t ((pt a, pt b), pt d) (pt (a * b * d))) key
    rw [mat_comp_of_forall_eq _ _ _ _ _ (hpt₂ (a * b) d),
      mat_comp_of_forall_eq _ _ _ _ (pt a, (pt b, pt d))
        (fun p : (F.obj (trivLine a)).ι × ((F.obj (trivLine b)).ι × (F.obj (trivLine d)).ι) =>
          Prod.ext (hpt a p.1) (hpt₂ b d p.2)),
      mat_comp_of_forall_eq _ _ _ _ _ (hpt₂ a (b * d)),
      mat_whiskerRight, mat_whiskerLeft, mat_associator_hom, hc, hc, hc, hc] at h1
    simpa using h1

end Monoidal

/-- For a nonzero 2-cocycle and commuting `z`, `y`, the commutator at `z * z` and `y` is the
square of the commutator at `z` and `y`. -/
theorem commutator_mul_self {c : G → G → k} (h0 : ∀ g h, c g h ≠ 0)
    (hc : ∀ a b d, c a b * c (a * b) d = c b d * c a (b * d)) {z y : G} (hzy : Commute z y) :
    c (z * z) y * c y z ^ 2 = c y (z * z) * c z y ^ 2 := by
  have e₁ := hc z z y
  have e₂ := hc z y z
  have e₃ := hc y z z
  rw [← hzy.eq] at e₂ e₃
  refine mul_left_cancel₀ (h0 z z) ?_
  linear_combination c y z ^ 2 * e₁ + c z y ^ 2 * e₃ - c z y * c y z * e₂

end VecG

end TensorCat
