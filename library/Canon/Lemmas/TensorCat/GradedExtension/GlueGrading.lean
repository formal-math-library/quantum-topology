/-
The grading of the glued category of gluing data, which is a fusion category once it is rigid.
-/
import Canon.Lemmas.TensorCat.GradedExtension.GlueSemisimple
import Canon.Lemmas.TensorCat.Grading

/-!
# The grading of glued bimodule categories

* `TensorCat.GluingData.grading`: the glued category is graded by the families concentrated in
  one degree, the component of degree `g` being the image of the category of degree `g`
  (`TensorCat.GluingData.grading_component_iff`), and faithfully so over a fusion category
  (`TensorCat.GluingData.isFaithful_grading`).
* `TensorCat.GluingData.isFusion_total`: a rigid glued category over a fusion category is fusion.
* `TensorCat.GluingData.total`: it as a finite tensor category.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {M : G → FinBimodCat k C C}

namespace GluingData

variable (Γ : GluingData M)

/-- The families that vanish away from degree `g`. -/
def homogeneous (g : G) : ObjectProperty Γ.Total :=
  fun X => ∀ j, g ≠ j → IsZero (X.obj j)

variable {Γ}

/-- A family concentrated in degree `g` is homogeneous of degree `g`. -/
theorem homogeneous_single (g : G) (x : (M g).carrier) :
    Γ.homogeneous g ((Γ.single g).obj x) :=
  fun _ hj => Γ.isZero_single hj x

variable [Finite G]

variable (Γ) in
/-- The grading of the glued category by degree. -/
def grading : Grading G Γ.Total :=
  Grading.ofTensorAdditive Γ.homogeneous
    (fun {g h} _ _ hX hY j hj => isZero_tensorObj fun ⟨(a, b), q⟩ => by
      by_cases ha : g = a
      · exact isZero_box_right q _ (hY b fun hb => hj (by rw [ha, hb]; exact q))
      · exact isZero_box_left q (hX a ha) _)
    (fun {g h} hgh _ _ hX hY f => hom_ext fun j => by
      by_cases hg : g = j
      · exact (hY j fun hh => hgh (hg.trans hh.symm)).eq_of_tgt _ _
      · exact (hX j hg).eq_of_src _ _)
    (fun X => by
      classical
      have := Fintype.ofFinite G
      let e := Fintype.equivFin G
      let π (g : G) : X ⟶ (Γ.single g).obj (X.obj g) := Γ.toSingle (𝟙 _)
      let ι (g : G) : (Γ.single g).obj (X.obj g) ⟶ X := Γ.fromSingle (𝟙 _)
      refine ⟨_, fun i => e.symm i, fun i => (Γ.single (e.symm i)).obj (X.obj (e.symm i)),
        { pt := X, π := fun i => π (e.symm i), ι := fun i => ι (e.symm i), ι_π := ?_ },
        fun i => homogeneous_single _ _, ⟨isBilimitOfTotal _ (hom_ext fun m => ?_)⟩,
        ⟨Iso.refl X⟩⟩
      · intro i j
        split_ifs with h
        · subst h
          exact fromSingle_hom_ext (by simp [π, ι])
        · exact single_hom_eq_zero (fun h' => h (e.symm.injective h')) _
      · change (∑ i, π (e.symm i) ≫ ι (e.symm i)) m = 𝟙 (X.obj m)
        rw [Equiv.sum_comp e.symm fun g => π g ≫ ι g, sum_apply, Finset.sum_eq_single m]
        · simp [π, ι]
        · intro g _ hg
          change π g m ≫ ι g m = 0
          rw [(Γ.isZero_single hg _).eq_of_tgt (π g m) 0, zero_comp]
        · simp)
    (fun g {n Y} b hb hY j hj => (IsZero.iff_id_eq_zero _).2 (by
      classical
      have h := congrArg (fun f : b.pt ⟶ b.pt => f j) (IsBilimit.total hb)
      refine h.symm.trans ((sum_apply _ _ j).trans (Finset.sum_eq_zero fun i _ => ?_))
      change b.π i j ≫ b.ι i j = 0
      rw [(hY i j hj).eq_of_tgt (b.π i j) 0, zero_comp]))

/-- The component of degree `g` is the image of the category of degree `g`. -/
theorem grading_component_iff (g : G) (X : Γ.Total) :
    Γ.grading.component g X ↔ (Γ.single g).essImage X :=
  ⟨fun h => ⟨X.obj g, ⟨isoSingle h (Iso.refl _)⟩⟩,
    fun ⟨x, ⟨i⟩⟩ => Γ.grading.of_iso i (homogeneous_single g x)⟩

/-- Over a fusion category the glued category is faithfully graded. -/
theorem isFaithful_grading (hC : IsFusion k C.carrier) : Γ.grading.IsFaithful := fun g => by
  obtain ⟨x, hx⟩ := Γ.exists_not_isZero hC g
  exact ⟨(Γ.single g).obj x, homogeneous_single g x,
    fun h => hx (IsZero.of_full_of_faithful_of_isZero (Γ.single g) x h)⟩

/-- A rigid glued category over a fusion category is a fusion category. -/
theorem isFusion_total (hC : IsFusion k C.carrier)
    (hrig : Nonempty (RigidCategory Γ.Total)) : IsFusion k Γ.Total := by
  obtain ⟨I, _, d, x, -, hschur, hfin, hdec⟩ := Γ.exists_simple_family hC
  exact SemisimpleAbelian.isFusion_of_family k (fun i => (Γ.single (d i)).obj (x i)) hschur hfin
    hdec hrig inferInstance inferInstance
    (bijective_algebraMap_end_single (bijective_algebraMap_end hC Γ.isEquivalence_action_idem))

variable (Γ) in
/-- A rigid glued category over a fusion category as a finite tensor category. -/
def total (hC : IsFusion k C.carrier) (hrig : Nonempty (RigidCategory Γ.Total)) :
    FinTensorCat.{w, w, w + 1} k where
  carrier := Γ.Total
  isFiniteAbelian := Γ.isFiniteAbelian_total hC
  tensor_bilinear :=
    have := Γ.isSemisimple_total hC
    have := Γ.isFiniteAbelian_total hC
    ⟨fun X =>
      ⟨inferInstanceAs (tensorLeft X).Additive, inferInstanceAs ((tensorLeft X).Linear k),
        preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k (tensorLeft X)⟩,
    fun Y =>
      ⟨inferInstanceAs (tensorRight Y).Additive, inferInstanceAs ((tensorRight Y).Linear k),
        preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k (tensorRight Y)⟩⟩
  rigid := hrig

end GluingData

end TensorCat

end
