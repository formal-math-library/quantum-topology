/-
Finitely many constraints on a fixed tensor product up to gauge.
-/
import Canon.Lemmas.Ocneanu.Defect
import Canon.Lemmas.Ocneanu.GaugeActPoly
import Canon.Lemmas.Ocneanu.Twist
import Canon.Lemmas.Ocneanu.Tangent
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# Finitely many multifusion structures on a fixed tensor product

On the tensor product of a multifusion category `C` over an algebraically closed field of
characteristic zero there are, up to tensor equivalence, only finitely many systems of
constraints whose monoidal category is multifusion
(`TensorCat.Ocneanu.exists_finset_constraint`): the constraints are points of the zero set of
the polynomial defect map on the finite-dimensional space of natural families, the units of the
finite-dimensional algebra of gauges act on them, and by infinitesimal rigidity every tangent
vector at such a point is tangent to its orbit.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [IsMultifusion k C]

/-- **Finitely many multifusion structures on a fixed tensor product.** -/
theorem exists_finset_constraint :
    ∃ s : Finset (Constraint C), ∀ x : Constraint C, IsMultifusion k (Twisted x) →
      ∃ y ∈ s, IsTensorEquivalent k (Twisted x) (Twisted y) := by
  classical
  have : Module.Finite k (Change C) := Change.finite k
  have : Module.Finite k (Gauge C) := Gauge.finite k
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  have : Module.Finite k (DefectSpace C) := inferInstance
  -- the constraints of multifusion categories, as points of the space of natural families
  let Ξ : Set (Change C) := {y | ∃ x : Constraint C, IsMultifusion k (Twisted x) ∧ x.toChange = y}
  choose dp hdp hdp' using exists_hasPolyDeriv_defect k (C := C)
  choose da hda hda' using exists_hasPolyDeriv_gaugeAct k (C := C)
  obtain ⟨s, hs, hcov⟩ := PolyMap.finite_orbits_of_tangent_surjective (k := k)
    (defect : Change C → DefectSpace C) (isPolyMap_defect k)
    (gaugeAct : Gauge C × Gauge C × Change C → Change C) (isPolyMap_gaugeAct k) Ξ
    (by
      rintro _ ⟨x, -, rfl⟩
      refine Prod.ext (funext fun a => funext fun b => funext fun c => funext fun d => ?_)
        (funext fun a => funext fun b => ?_)
      · exact sub_eq_zero.2 (x.pentagon _ _ _ _)
      · exact sub_eq_zero.2 (x.triangle _ _))
    (fun x _ => gaugeAct_one x)
    (fun u v x _ => gaugeAct_mul u v x)
    (by
      rintro u _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := exists_constraint_gaugeAct k x u
      exact ⟨y, hxy.isMultifusion, hy⟩)
    dp (fun x _ => hdp x) da (fun x _ => hda x)
    (by
      rintro _ ⟨x, hx, rfl⟩ δ hδ
      have h1 := (hdp' x.toChange δ).1
      have h2 := (hdp' x.toChange δ).2
      rw [hδ] at h1 h2
      obtain ⟨η, hηa, hηl, hηr⟩ := exists_gauge_of_linearised k x δ
        (fun a b c d => by
          have := h1 a b c d
          simp only [Prod.fst_zero, Pi.zero_apply] at this
          rw [eq_comm, sub_sub, sub_eq_zero] at this
          exact this)
        (fun a b => by
          have := h2 a b
          simp only [Prod.snd_zero, Pi.zero_apply] at this
          rw [eq_comm, sub_eq_zero] at this
          exact this)
      refine ⟨η, ?_⟩
      obtain ⟨ha, hl, hr⟩ := hda' x.toChange η
      refine Change.ext (funext fun X => funext fun Y => funext fun Z => ?_)
        (funext fun X => ?_) (funext fun X => ?_)
      · rw [ha, hηa]; rfl
      · rw [hl, hηl]; rfl
      · rw [hr, hηr]; rfl)
  -- choose constraints for the representatives
  have hsΞ : ∀ y ∈ s, ∃ x : Constraint C, IsMultifusion k (Twisted x) ∧ x.toChange = y :=
    fun y hy => hs hy
  let f : Change C → Constraint C := fun y =>
    if h : ∃ x : Constraint C, IsMultifusion k (Twisted x) ∧ x.toChange = y then h.choose
    else Constraint.std C
  refine ⟨s.image f, fun x hx => ?_⟩
  obtain ⟨y, hy, u, hu⟩ := hcov x.toChange ⟨x, hx, rfl⟩
  have hfy : IsMultifusion k (Twisted (f y)) ∧ (f y).toChange = y := by
    have hf : f y = (hsΞ y hy).choose := dif_pos (hsΞ y hy)
    rw [hf]
    exact (hsΞ y hy).choose_spec
  obtain ⟨z, hz, hyz⟩ := exists_constraint_gaugeAct k (f y) u
  rw [hfy.2, hu] at hz
  have hzx : z = x := Constraint.toChange_injective hz
  subst hzx
  exact ⟨f y, Finset.mem_image_of_mem f hy, hyz.symm⟩

end TensorCat.Ocneanu
