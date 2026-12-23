/-
Free realisations in the centre: the unit object and lines.
-/
import Canon.Lemmas.FurtherNotions.CentralLines
import Canon.Lemmas.FurtherNotions.TwistTrace
import Canon.RelativeModular.CentralRealization

/-!
# Examples of free realisations in the centre

## Main results

* `RelativeModular.isCentralRealization_unit`: the unit object realises the trivial group.
* `RelativeModular.isCentralRealization_centralLine`,
  `RelativeModular.exists_isCentralRealization_range`: lines indexed by the integers.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open FurtherTheory.IntegerLines FurtherNotions

namespace RelativeModular

/-- The unit object realises the trivial group. -/
theorem isCentralRealization_unit (C : Type*) [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] (Z : Type*) [AddCommGroup Z] [Subsingleton Z] :
    IsCentralRealization fun _ : Z => 𝟙_ (Center C) where
  monoidal := Discrete.nonempty_monoidal_functor _ (Iso.refl _) (fun _ _ => λ_ _)
    (fun _ _ _ => by simp [unitors_equal]) (fun _ => by simp) fun _ => by simp [unitors_equal]
  dim_eq _ := PivotalCategoryB.dim_unit
  braiding_braiding _ _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.id_comp]
  twist_eq _ := partialTracePlus_braiding_unit C
  isEmpty_iso t ht := (ht (Subsingleton.elim _ _)).elim

/-- Lines in the centre realise an abelian group when their pairs depend multiplicatively on its
elements, none of them but that of `0` has the degree `0`, and their dimensions and twists are
trivial. -/
theorem isCentralRealization_centralLine {Z : Type*} [AddCommGroup Z] {a : ℚˣ} {p : Z → ℤ × ℚˣ}
    (hp : ∀ s t, p (s + t) = ((p s).1 + (p t).1, (p s).2 * (p t).2)) (h0 : ∀ t, (p t).1 = 0 → t = 0)
    (ha : ∀ t, a ^ (p t).1 = 1) (hx : ∀ t, (p t).2 ^ (p t).1 = 1) :
    letI := pivotal a
    IsCentralRealization fun t => centralLine (p t) :=
  let _ := pivotal a
  { monoidal := nonempty_monoidal_centralLine hp
    dim_eq := fun t => Pointed.hom_ext ((scalar_dim_centralLine a _).trans (by simp [ha]))
    braiding_braiding := fun s t => braiding_braiding_centralLine_iff.2 (by
      have h := hx (s + t)
      rwa [hp, mul_zpow, zpow_add, zpow_add, hx, hx, one_mul, mul_one] at h)
    twist_eq := fun t => Pointed.hom_ext ((scalar_twist_centralLine a _).trans (by
      rw [hx, ← Units.val_zpow_eq_zpow_val, ha]
      simp))
    isEmpty_iso := fun t ht V _ => ⟨fun e =>
      ht (h0 t (add_eq_right.1 (Pointed.deg_eq_of_iso e : (p t).1 + V.deg = V.deg)))⟩ }

/-- The lines of the pairs `(m t, x ^ t)` are the objects of a free realisation when their
dimensions and twists are trivial: of the integers, or of the trivial group if `m = 0` and `x = 1`.
-/
theorem exists_isCentralRealization_range {a x : ℚˣ} {m : ℤ} (ha : a ^ m = 1) (hx : x ^ m = 1)
    (h0 : m = 0 → x = 1) {P : ObjectProperty Line} (hP : ∀ t : ℤ, P (line (m * t))) :
    letI := pivotal a
    ∃ (Z : Type) (_ : AddCommGroup Z) (ε : Z → Center Line), IsCentralRealization ε ∧
      centralLines (Set.range fun t : ℤ => (m * t, x ^ t)) = .ofObj ε ∧ ∀ t, P (ε t).1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain rfl := h0 rfl
    refine ⟨PUnit, inferInstance, fun _ => centralLine (0, 1),
      isCentralRealization_centralLine (fun _ _ => by simp) (fun _ _ => rfl) (fun _ => ha)
        fun _ => hx, ?_, fun _ => mul_zero (0 : ℤ) ▸ hP 0⟩
    ext E
    simp [centralLines, ObjectProperty.ofObj_iff]
  · refine ⟨ℤ, inferInstance, fun t => centralLine (m * t, x ^ t),
      isCentralRealization_centralLine (fun s t => by rw [mul_add, zpow_add])
        (fun t ht => (mul_eq_zero.1 ht).resolve_left hm) (fun t => by rw [zpow_mul, ha, one_zpow])
        fun t => by rw [← zpow_mul, mul_left_comm, zpow_mul, hx, one_zpow], ?_, hP⟩
    ext E
    simp [centralLines, ObjectProperty.ofObj_iff]

end RelativeModular
