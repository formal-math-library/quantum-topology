import Canon.Lemmas.MainEquivalence.Zeros.Division
import Canon.Lemmas.MainEquivalence.Zeros.LineFunctions

/-!
# Ideals with regular equations

The ideal of finitely many points of a curve over any base has regular equations. Two functions that
generate an ideal with regular equations have a quotient, an invertible function.

## Main results

* `MainEquivalence.HasRegularEquations.comap`: flat inverse images.
* `MainEquivalence.exists_mul_lineUnitsInclusion_eq`: the quotient of two functions.
* `MainEquivalence.hasRegularEquations_graphsIdeal_family`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace MainEquivalence

namespace HasRegularEquations

variable {X Y : Scheme.{u}} {I J : Y.IdealSheafData}

theorem mul (hI : HasRegularEquations I) (hJ : HasRegularEquations J) :
    HasRegularEquations (I * J) := fun z => by
  obtain ⟨U, hU, h⟩ := hI z
  obtain ⟨V, hV, h'⟩ := hJ z
  refine ⟨U ⊓ V, ⟨hU, hV⟩, fun W hW => ?_⟩
  obtain ⟨t, ht, e⟩ := h W (hW.trans inf_le_left)
  obtain ⟨t', ht', e'⟩ := h' W (hW.trans inf_le_right)
  refine ⟨t * t', ht.mul ht', ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, e, e', Ideal.span_singleton_mul_span_singleton]

variable (hJ : HasRegularEquations J)

include hJ

theorem exists_le {y : Y} {U : Y.Opens} (hy : y ∈ U) :
    ∃ V : Y.affineOpens, y ∈ V.1 ∧ V.1 ≤ U ∧ ∃ t, IsSMulRegular Γ(Y, V.1) t ∧
      J.ideal V = Ideal.span {t} := by
  obtain ⟨W, hW, h⟩ := hJ y
  obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := U ⊓ W) ⟨hy, hW⟩
  replace hVU : V ≤ U ⊓ W := hVU
  exact ⟨⟨V, hV⟩, hyV, hVU.trans inf_le_left, h ⟨V, hV⟩ (hVU.trans inf_le_right)⟩

/-- Flat inverse images have regular equations. -/
theorem comap (f : X ⟶ Y) [Flat f] : HasRegularEquations (J.comap f) := fun x => by
  obtain ⟨W, hW, -, t, ht, h⟩ := hJ.exists_le (U := ⊤) (y := f x) trivial
  refine ⟨f ⁻¹ᵁ W.1, hW, fun V e => ⟨f.appLE W.1 V.1 e t, ?_, ?_⟩⟩
  · have hf : (f.appLE W.1 V.1 e).hom.Flat := HasRingHomProperty.appLE @Flat f inferInstance W V e
    algebraize [(f.appLE W.1 V.1 e).hom]
    exact IsSMulRegular.of_flat ht
  · rw [Scheme.IdealSheafData.ideal_comap_eq_map _ _ W V e, h, Ideal.map_span, Set.image_singleton]

variable {a b : Γ(Y, ⊤)}
  (hb : ∀ U : Y.affineOpens, J.ideal U = Ideal.span {Y.presheaf.map (homOfLE le_top).op b})

include hb

/-- A function that generates the ideal is not a zero divisor on any open. -/
theorem eq_of_mul_eq {V : Y.Opens} {c c' : Γ(Y, V)}
    (h : Y.presheaf.map (homOfLE le_top).op b * c = Y.presheaf.map (homOfLE le_top).op b * c') :
    c = c' := by
  choose W hyW hWV f hf hJW using fun y : V => hJ.exists_le y.2
  refine Y.sheaf.eq_of_locally_eq' (fun y => (W y).1) V (fun y => homOfLE (hWV y))
    (fun y hy => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyW _⟩) _ _ fun y => hf y ?_
  show f y * Y.presheaf.map (homOfLE (hWV y)).op c = f y * Y.presheaf.map (homOfLE (hWV y)).op c'
  have hm : f y ∈ J.ideal (W y) := by
    rw [hJW]
    exact Ideal.mem_span_singleton_self _
  rw [hb] at hm
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hm
  have h' := congrArg (Y.presheaf.map (homOfLE (hWV y)).op) h
  rw [map_mul, map_mul, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h'
  rw [← hd, mul_assoc, mul_assoc]
  exact congrArg (d * ·) h'

/-- Members of the ideal are multiples. -/
theorem exists_mul_eq
    (ha : ∀ U : Y.affineOpens, Y.presheaf.map (homOfLE le_top).op a ∈ J.ideal U) :
    ∃ c, c * b = a := by
  choose c hc using fun U => Ideal.mem_span_singleton'.1 (hb U ▸ ha U)
  have h (U : Y.affineOpens) {V : Y.Opens} (hV : V ≤ U.1) :
      Y.presheaf.map (homOfLE le_top).op b * Y.presheaf.map (homOfLE hV).op (c U) =
        Y.presheaf.map (homOfLE le_top).op a := by
    have h := congrArg (Y.presheaf.map (homOfLE hV).op) (hc U)
    rw [map_mul, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      at h
    exact (mul_comm _ _).trans h
  have hcov : (⊤ : Y.Opens) ≤ ⨆ U : Y.affineOpens, U.1 := (iSup_affineOpens_eq_top Y).ge
  obtain ⟨d, hd, -⟩ := Y.sheaf.existsUnique_gluing' (fun U : Y.affineOpens => U.1) ⊤
    (fun _ => homOfLE le_top) hcov c fun U U' => hJ.eq_of_mul_eq hb
      ((h U inf_le_left).trans (h U' inf_le_right).symm)
  refine ⟨d, Y.sheaf.eq_of_locally_eq' (fun U : Y.affineOpens => U.1) ⊤
    (fun _ => homOfLE le_top) hcov _ _ fun U => ?_⟩
  refine (map_mul (Y.presheaf.map (homOfLE le_top).op).hom d b).trans ?_
  exact (congrArg (fun z : Γ(Y, U.1) => z * _) (hd U)).trans (hc U)

end HasRegularEquations

section Quotient

open scoped MonObj

variable {k : Type u} [CommRing k] {Z : Over (Spec (CommRingCat.of k))} {f g : Z ⟶ lineMonoid k}
  (hg : HasRegularEquations ((lineZero k).comap g.left))

include hg

/-- Invertible functions are known from their products with an equation. -/
theorem eq_of_mul_lineUnitsInclusion_eq {u v : Z ⟶ lineUnits k}
    (h : g * u ≫ lineUnitsInclusion k = g * v ≫ lineUnitsInclusion k) : u = v := by
  refine MultiplicativePoint.coordinate_injective ?_
  have h' := congrArg coordinateOfMap h
  rw [coordinateOfMap_mul, coordinateOfMap_mul, coordinateOfMap_lineUnitsInclusion,
    coordinateOfMap_lineUnitsInclusion] at h'
  refine hg.eq_of_mul_eq (ideal_comap_lineZero g) ?_
  simpa using h'

/-- **Two equations of an ideal differ by an invertible function.** -/
theorem exists_mul_lineUnitsInclusion_eq
    (h : (lineZero k).comap f.left = (lineZero k).comap g.left) :
    ∃ u : Z ⟶ lineUnits k, g * u ≫ lineUnitsInclusion k = f := by
  have hm {f g : Z ⟶ lineMonoid k}
      (h : (lineZero k).comap f.left = (lineZero k).comap g.left) (U : Z.left.affineOpens) :
      Z.left.presheaf.map (homOfLE le_top).op (coordinateOfMap f) ∈
        ((lineZero k).comap g.left).ideal U := by
    rw [← h, ideal_comap_lineZero]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := hg.exists_mul_eq (ideal_comap_lineZero g) (hm h)
  obtain ⟨d, hd⟩ := (h ▸ hg).exists_mul_eq (ideal_comap_lineZero f) (hm h.symm)
  have hcd : d * c = 1 := hg.eq_of_mul_eq (ideal_comap_lineZero g) (by
    have h : coordinateOfMap g * (d * c) = coordinateOfMap g * 1 := by
      rw [mul_one, mul_left_comm, mul_comm _ c, hc, hd]
    simpa using h)
  obtain ⟨u, hu⟩ := MultiplicativePoint.exists_coordinate_eq (Units.mkOfMulEqOne c d
    ((mul_comm _ _).trans hcd))
  refine ⟨u, coordinateOfMap_injective ?_⟩
  rw [coordinateOfMap_mul, coordinateOfMap_lineUnitsInclusion, hu, mul_comm]
  exact hc

end Quotient

section Graphs

open ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X S : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι : Type*} [Fintype ι]

/-- **The ideal of finitely many points of a curve** over any base has regular equations. -/
theorem hasRegularEquations_graphsIdeal_family (x : ι → (S ⟶ X)) :
    HasRegularEquations (graphsIdeal x) := by
  refine Finset.prod_induction _ _ (fun _ _ => .mul)
    (fun z => ⟨⊤, trivial, fun V _ => ⟨1, .one _, Ideal.span_singleton_one.symm⟩⟩) fun i _ => ?_
  have h := hasRegularEquations_graphsIdeal (x i)
  rwa [graphsIdeal, Fintype.prod_unique] at h

end Graphs

end MainEquivalence

end
