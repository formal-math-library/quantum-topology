/-
The constraint measure and the integrand of a disjoint union.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic

/-!
# Face variables of a disjoint union

The faces of a disjoint union are those of the two summands.  Its constraint measure is the product
of theirs, and so is its integrand.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.constraintMeasure_disjointUnion`
* `QuantumTeichmuller.OrderedTriangulation.Shape.integrand_disjointUnion`
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped Real SchwartzMap

namespace MeasureTheory

/-- Exchanging the two middle factors of a product of four preserves the product measure. -/
theorem measurePreserving_prodProdProdComm {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    (θ : Measure D) [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite θ] :
    MeasurePreserving (fun p : (A × B) × C × D => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ.prod ν).prod (ρ.prod θ)) ((μ.prod ρ).prod (ν.prod θ)) := by
  have h1 := (measurePreserving_prodAssoc ν ρ θ).symm MeasurableEquiv.prodAssoc
  have h2 : MeasurePreserving (fun p : (B × C) × D => ((p.1.2, p.1.1), p.2))
      ((ν.prod ρ).prod θ) ((ρ.prod ν).prod θ) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id θ)
  have h3 := ((measurePreserving_prodAssoc ρ ν θ).comp h2).comp h1
  exact (((measurePreserving_prodAssoc μ ρ (ν.prod θ)).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id μ).prod h3)).comp (measurePreserving_prodAssoc μ ν (ρ.prod θ))

end MeasureTheory

namespace QuantumTeichmuller

namespace OrderedTriangulation

/-- The faces of a disjoint union are those of the two summands. -/
def unionFaceEquiv (X Y : OrderedTriangulation) : X.Face ⊕ Y.Face ≃ (X.disjointUnion Y).Face where
  toFun := Sum.elim
    (Quot.lift (fun s : X.Tet × Fin 4 => (X.disjointUnion Y).face (.inl s.1) s.2)
      fun a c (h : X.partner a = c) => Quot.sound
        (show (X.disjointUnion Y).partner (.inl a.1, a.2) = (.inl c.1, c.2) by rw [← h]; rfl))
    (Quot.lift (fun s : Y.Tet × Fin 4 => (X.disjointUnion Y).face (.inr s.1) s.2)
      fun a c (h : Y.partner a = c) => Quot.sound
        (show (X.disjointUnion Y).partner (.inr a.1, a.2) = (.inr c.1, c.2) by rw [← h]; rfl))
  invFun := Quot.lift
    (fun s : (X.Tet ⊕ Y.Tet) × Fin 4 =>
      match s with
      | (.inl t, i) => .inl (X.face t i)
      | (.inr t, i) => .inr (Y.face t i))
    (by
      rintro ⟨t | t, i⟩ c (h : (X.disjointUnion Y).partner _ = c) <;> subst h
      · exact congrArg Sum.inl (Quot.sound rfl)
      · exact congrArg Sum.inr (Quot.sound rfl))
  left_inv a := by
    rcases a with a | a <;> induction a using Quot.ind <;> rfl
  right_inv a := by
    induction a using Quot.ind with
    | mk s => rcases s with ⟨t | t, i⟩ <;> rfl

variable {X Y : OrderedTriangulation}

/-- Face variables of the summands as face variables of the union. -/
def combineFaces (p : (X.Face → ℝ) × (Y.Face → ℝ)) : (X.disjointUnion Y).Face → ℝ :=
  fun a => Sum.elim p.1 p.2 ((unionFaceEquiv X Y).symm a)

/-- Values of the forms of the summands as values of those of the union. -/
def combineTets (p : (X.Tet → ℝ) × (Y.Tet → ℝ)) : (X.disjointUnion Y).Tet → ℝ :=
  Sum.elim p.1 p.2

theorem measurePreserving_combineFaces :
    MeasurePreserving (combineFaces (X := X) (Y := Y)) (volume.prod volume) volume := by
  have h1 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : X.Face ⊕ Y.Face => ℝ)
  have h2 := volume_measurePreserving_piCongrLeft (fun _ => ℝ) (unionFaceEquiv X Y)
  have e : combineFaces (X := X) (Y := Y) =
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (unionFaceEquiv X Y)) ∘
        (MeasurableEquiv.sumPiEquivProdPi fun _ : X.Face ⊕ Y.Face => ℝ).symm := by
    funext p a
    obtain ⟨a, rfl⟩ := (unionFaceEquiv X Y).surjective a
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    rcases a with a | a <;> simp [combineFaces, MeasurableEquiv.sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi]
  rw [e]
  exact h2.comp h1

theorem measurePreserving_combineTets :
    MeasurePreserving (combineTets (X := X) (Y := Y)) (volume.prod volume) volume := by
  have e : combineTets (X := X) (Y := Y) =
      (MeasurableEquiv.sumPiEquivProdPi fun _ : X.Tet ⊕ Y.Tet => ℝ).symm := by
    funext p a
    rcases a with a | a <;>
      simp [combineTets, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  rw [e]
  exact volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : X.Tet ⊕ Y.Tet => ℝ)

theorem faceForms_combineFaces (p : (X.Face → ℝ) × (Y.Face → ℝ)) :
    (X.disjointUnion Y).faceForms (combineFaces p) =
      combineTets (X.faceForms p.1, Y.faceForms p.2) := by
  funext t
  rcases t with t | t <;> rfl

theorem faceForms_surjective_disjointUnion (hX : Function.Surjective X.faceForms)
    (hY : Function.Surjective Y.faceForms) :
    Function.Surjective (X.disjointUnion Y).faceForms := fun w => by
  obtain ⟨x, hx⟩ := hX fun t => w (.inl t)
  obtain ⟨y, hy⟩ := hY fun t => w (.inr t)
  refine ⟨combineFaces (x, y), ?_⟩
  rw [faceForms_combineFaces, hx, hy]
  funext t
  rcases t with t | t <;> rfl

/-- The constraint measure of a disjoint union is the product of those of the summands. -/
theorem constraintMeasure_disjointUnion (hX : Function.Surjective X.faceForms)
    (hY : Function.Surjective Y.faceForms) :
    (X.disjointUnion Y).constraintMeasure =
      (X.constraintMeasure.prod Y.constraintMeasure).map combineFaces := by
  obtain ⟨μ, hμ⟩ := exists_isSliceMeasure hX
  obtain ⟨ν, hν⟩ := exists_isSliceMeasure hY
  have := hμ.sfinite
  have := hν.sfinite
  rw [hμ.eq_constraintMeasure hX, hν.eq_constraintMeasure hY]
  have hC := measurePreserving_combineFaces (X := X) (Y := Y)
  obtain ⟨s, hs⟩ := X.faceForms.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hX)
  obtain ⟨r, hr⟩ := Y.faceForms.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hY)
  let σ : ((X.disjointUnion Y).Tet → ℝ) →ₗ[ℝ] (X.disjointUnion Y).Face → ℝ :=
    { toFun := fun w => combineFaces (s fun t => w (.inl t), r fun t => w (.inr t))
      map_add' := fun w w' => by
        funext a
        obtain ⟨a, rfl⟩ := (unionFaceEquiv X Y).surjective a
        have h1 : (fun t => (w + w') (Sum.inl t)) = (fun t => w (.inl t)) + fun t => w' (.inl t) :=
          rfl
        have h2 : (fun t => (w + w') (Sum.inr t)) = (fun t => w (.inr t)) + fun t => w' (.inr t) :=
          rfl
        rcases a with a | a <;> simp [combineFaces, h1, h2]
      map_smul' := fun c w => by
        funext a
        obtain ⟨a, rfl⟩ := (unionFaceEquiv X Y).surjective a
        have h1 : (fun t => (c • w) (Sum.inl t)) = c • fun t => w (.inl t) := rfl
        have h2 : (fun t => (c • w) (Sum.inr t)) = c • fun t => w (.inr t) := rfl
        rcases a with a | a <;> simp [combineFaces, h1, h2] }
  have hσ : ∀ p, σ (combineTets p) = combineFaces (s p.1, r p.2) := fun p => rfl
  refine IsSliceMeasure.eq_constraintMeasure (faceForms_surjective_disjointUnion hX hY)
    (IsSliceMeasure.of_section ((ae_map_iff hC.measurable.aemeasurable (measurableSet_eq_fun
      (X.disjointUnion Y).faceForms.continuous_of_finiteDimensional.measurable
      measurable_const)).2 ?_) (s := σ) (LinearMap.ext fun w => ?_) ?_)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.ae_eq_zero,
      Measure.quasiMeasurePreserving_snd.ae hν.ae_eq_zero] with p h1 h2
    rw [faceForms_combineFaces, h1, h2]
    funext t
    rcases t with t | t <;> rfl
  · show (X.disjointUnion Y).faceForms (combineFaces (s _, r _)) = _
    rw [faceForms_combineFaces,
      show X.faceForms (s fun t => w (.inl t)) = _ from LinearMap.congr_fun hs _,
      show Y.faceForms (r fun t => w (.inr t)) = _ from LinearMap.congr_fun hr _]
    funext t
    rcases t with t | t <;> rfl
  · have h4 := (hC.comp ((hμ.measurePreserving s hs).prod (hν.measurePreserving r hr))).comp
      (measurePreserving_prodProdProdComm μ ν (volume : Measure (X.Tet → ℝ))
        (volume : Measure (Y.Tet → ℝ)))
    have hp : MeasurePreserving
        (Prod.map (combineFaces (X := X) (Y := Y)) (combineTets (X := X) (Y := Y)))
        ((μ.prod ν).prod (volume.prod volume)) (((μ.prod ν).map combineFaces).prod volume) :=
      MeasurePreserving.prod ⟨hC.measurable, rfl⟩ measurePreserving_combineTets
    have hm : Measurable fun p : ((X.disjointUnion Y).Face → ℝ) ×
        ((X.disjointUnion Y).Tet → ℝ) => p.1 + σ p.2 :=
      measurable_fst.add (σ.continuous_of_finiteDimensional.measurable.comp measurable_snd)
    refine ⟨hm, ?_⟩
    rw [← hp.map_eq, Measure.map_map hm hp.measurable, ← h4.map_eq]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.map_apply]
    change combineFaces (p.1.1, p.1.2) + combineFaces (s p.2.1, r p.2.2) = _
    funext a
    obtain ⟨a, rfl⟩ := (unionFaceEquiv X Y).surjective a
    rcases a with a | a <;> simp [combineFaces]

/-- The integrand of a disjoint union is the product of the integrands. -/
theorem Shape.integrand_disjointUnion (α : X.Shape) (β : Y.Shape) (b : ℂ)
    (p : (X.Face → ℝ) × (Y.Face → ℝ)) :
    (α.disjointUnion β).integrand b (combineFaces p) = α.integrand b p.1 * β.integrand b p.2 :=
  Fintype.prod_sum_type fun t => tetrahedralFactor b ((X.disjointUnion Y).sign t)
    ((α.disjointUnion β).angle t 0 / π) ((α.disjointUnion β).angle t 2 / π)
    fun i => combineFaces p ((X.disjointUnion Y).face t i)

theorem boundaryValues_combineFaces_inl (p : (X.Face → ℝ) × (Y.Face → ℝ)) (s : X.BoundaryFace) :
    (X.disjointUnion Y).boundaryValues (combineFaces p) (boundaryFaceSum X Y (.inl s)) =
      X.boundaryValues p.1 s :=
  rfl

theorem boundaryValues_combineFaces_inr (p : (X.Face → ℝ) × (Y.Face → ℝ)) (s : Y.BoundaryFace) :
    (X.disjointUnion Y).boundaryValues (combineFaces p) (boundaryFaceSum X Y (.inr s)) =
      Y.boundaryValues p.2 s :=
  rfl

end OrderedTriangulation

end QuantumTeichmuller

end
