/-
The disc bounded by a circle of a cylinder, and its boundary.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereGenerator
import Canon.Lemmas.SkeinCount.DiscTurn
import Canon.Lemmas.SkeinCount.PuncturedPlane

/-!
# The disc of a cylinder

Let the first coordinate of `ℂ³ × ℝ` have no zero on `L`, and let the disc `z ↦ (z, 0, 0)` at time
`s` have its boundary in `L`.

* `SkeinsOnBranes.Cylinder.turn_boundary_flatDisc`: the boundary of the disc turns once about zero.
-/

open AlgebraicTopology CategoryTheory JHolomorphic Metric Set

noncomputable section

namespace SkeinsOnBranes.Cylinder

/-- The boundary of the disc `z ↦ (z, 0, 0)` turns once, in the positive sense. -/
theorem turn_boundary_flatDisc {L : Set ((Fin 3 → ℂ) × ℝ)} (ψ : C(L, Circle))
    (hψ : ∀ p : L, (ψ p : ℂ) = p.1.1 0) (s : ℝ) (hs : ∀ z : ℂ, ‖z‖ = 1 → (![z, 0, 0], s) ∈ L) :
    turn ψ ((relativeHomology.boundary ℤ univ L (subset_univ _) 1).hom
      (discClass L fun z => (![z, 0, 0], s))) = 2 * Real.pi := by
  let f : C((Fin 3 → ℂ) × ℝ, ℂ) := ⟨fun q => q.1 0, by fun_prop⟩
  have hf : MapsTo f L ({0}ᶜ : Set ℂ) := fun q hq h0 =>
    (ψ ⟨q, hq⟩).coe_ne_zero ((hψ ⟨q, hq⟩).trans h0)
  have hu : Continuous fun z : ℂ => ((![z, 0, 0] : Fin 3 → ℂ), s) :=
    (continuous_pi fun k => by fin_cases k <;> simp <;> fun_prop).prodMk continuous_const
  have e : direction.comp (restrictPair f hf) = ψ := ContinuousMap.ext fun p => Circle.ext <| by
    have h : ‖p.1.1 0‖ = 1 := hψ p ▸ (ψ p).norm_coe
    show p.1.1 0 / (‖p.1.1 0‖ : ℂ) = _
    rw [h, hψ, Complex.ofReal_one, div_one]
  have hd := SkeinCount.map_discClass f hf hu.continuousOn fun z hz =>
    hs z (mem_sphere_zero_iff_norm.1 hz)
  have hb := congrArg (fun g => g.hom (discClass L fun z => (![z, 0, 0], s)))
    (relativeHomology.boundary_naturality ℤ f (subset_univ L) (subset_univ ({0}ᶜ : Set ℂ))
      (mapsTo_univ _ _) hf 1)
  rw [← e, ← turn_map]
  exact (congrArg (turn direction) (hb.trans (congrArg (fun x => (relativeHomology.boundary ℤ univ
    ({0}ᶜ : Set ℂ) (subset_univ _) 1).hom x) hd))).trans turn_boundary_discClass_id

/-- The round cylinder of radius one. -/
def unitCylinder : Set (Fin 3 → ℂ) := {z | ‖z 0‖ = 1 ∧ (z 1).im = 0 ∧ (z 2).im = 0}

/-- The first coordinate maps the cylinder to the punctured plane. -/
theorem mapsTo_unitCylinder :
    MapsTo (⟨fun z => z 0, by fun_prop⟩ : C(Fin 3 → ℂ, ℂ)) unitCylinder ({0}ᶜ : Set ℂ) :=
  fun _ hz h0 => one_ne_zero (hz.1.symm.trans (norm_eq_zero.2 h0))

/-- The first coordinate is a homotopy equivalence from the cylinder to the punctured plane. -/
theorem quasiIso_unitCylinder :
    QuasiIso (singularChainMap ℤ (restrictPair _ mapsTo_unitCylinder)) := by
  have h0 : ∀ w : ({0}ᶜ : Set ℂ), (‖(w : ℂ)‖ : ℂ) ≠ 0 := fun w => by
    exact_mod_cast norm_ne_zero_iff.2 (show (w : ℂ) ≠ 0 from w.2)
  let g : C(({0}ᶜ : Set ℂ), unitCylinder) :=
    ⟨fun w => ⟨![(w : ℂ) / (‖(w : ℂ)‖ : ℂ), 0, 0], by
      refine ⟨?_, rfl, rfl⟩
      show ‖(w : ℂ) / (‖(w : ℂ)‖ : ℂ)‖ = 1
      rw [norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (show (w : ℂ) ≠ 0 from w.2))]⟩, by
      refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
      fin_cases k
      · exact Continuous.div (by fun_prop) (by fun_prop) h0
      · exact continuous_const
      · exact continuous_const⟩
  have hl : ∀ p : unitInterval × unitCylinder,
      ![p.2.1 0, (p.1 : ℝ) * p.2.1 1, (p.1 : ℝ) * p.2.1 2] ∈ unitCylinder := fun p =>
    ⟨p.2.2.1, by simp [p.2.2.2.1], by simp [p.2.2.2.2]⟩
  have hr : ∀ p : unitInterval × ({0}ᶜ : Set ℂ),
      (((1 - (p.1 : ℝ)) / ‖(p.2 : ℂ)‖ + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ) ∈ ({0}ᶜ : Set ℂ) := by
    intro p
    have hp : 0 < ‖(p.2 : ℂ)‖ := norm_pos_iff.2 p.2.2
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) p.2.2
    rcases p.1.2.1.eq_or_lt with h | h
    · rw [← h]
      positivity
    · exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.2 p.1.2.2) hp.le) h
  let e : ContinuousMap.HomotopyEquiv unitCylinder ({0}ᶜ : Set ℂ) :=
    { toFun := restrictPair _ mapsTo_unitCylinder
      invFun := g
      left_inv := ⟨{
        toFun := fun p => ⟨_, hl p⟩
        continuous_toFun := by
          have hc : ∀ k, Continuous fun a : unitInterval × unitCylinder => a.2.1 k := fun k =>
            (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
          have ht : Continuous fun a : unitInterval × unitCylinder => ((a.1 : ℝ) : ℂ) := by fun_prop
          refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
          fin_cases k
          exacts [hc 0, ht.mul (hc 1), ht.mul (hc 2)]
        map_zero_left := fun z => Subtype.ext <| funext fun k => by
          have h : ‖z.1 0‖ = 1 := z.2.1
          fin_cases k
          · show z.1 0 = z.1 0 / (‖z.1 0‖ : ℂ)
            rw [h, Complex.ofReal_one, div_one]
          · simp [g]
          · simp [g]
        map_one_left := fun z => Subtype.ext <| funext fun k => by
          fin_cases k <;> simp }⟩
      right_inv := ⟨{
        toFun := fun p => ⟨_, hr p⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.mul (Complex.continuous_ofReal.comp
            (Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)
              (by fun_prop))) (by fun_prop)) _
          exact norm_ne_zero_iff.2 p.2.2
        map_zero_left := fun w => Subtype.ext <| by
          show (((1 - ((0 : unitInterval) : ℝ)) / ‖(w : ℂ)‖ + ((0 : unitInterval) : ℝ) : ℝ) : ℂ) *
            (w : ℂ) = (w : ℂ) / (‖(w : ℂ)‖ : ℂ)
          simp [div_eq_inv_mul]
        map_one_left := fun w => Subtype.ext <| by simp }⟩ }
  exact quasiIso_singularChainMap_of_homotopyEquiv ℤ _ e fun _ => rfl

/-- **The boundary of the disc generates** the first homology of the cylinder. -/
theorem bijective_zsmul_boundary_flatDisc :
    Function.Bijective fun k : ℤ => k • (relativeHomology.boundary ℤ univ unitCylinder
      (subset_univ _) 1).hom (discClass unitCylinder fun z => ![z, 0, 0]) := by
  have hu : Continuous fun z : ℂ => (![z, 0, 0] : Fin 3 → ℂ) :=
    continuous_pi fun k => by fin_cases k <;> simp <;> fun_prop
  have hq := (quasiIsoAt_iff_isIso_homologyMap _ 1).1 (quasiIso_unitCylinder.quasiIsoAt 1)
  have hd := SkeinCount.map_discClass _ mapsTo_unitCylinder hu.continuousOn fun z hz =>
    (⟨mem_sphere_zero_iff_norm.1 hz, rfl, rfl⟩ : (![z, 0, 0] : Fin 3 → ℂ) ∈ unitCylinder)
  have hb := congrArg (fun g => g.hom (discClass unitCylinder fun z => ![z, 0, 0]))
    (relativeHomology.boundary_naturality ℤ _ (subset_univ unitCylinder)
      (subset_univ ({0}ᶜ : Set ℂ)) (mapsTo_univ _ _) mapsTo_unitCylinder 1)
  refine (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap
      (singularChainMap ℤ (restrictPair _ mapsTo_unitCylinder)) 1)) _).1 ?_
  convert PuncturedPlane.bijective_boundary.comp SkeinCount.bijective_zsmul_discClass using 1
  funext k
  refine (map_zsmul _ k _).trans (Eq.trans ?_ (map_zsmul _ k _).symm)
  exact congrArg (k • ·) (hb.trans (congrArg (fun x => (relativeHomology.boundary ℤ univ
    ({0}ᶜ : Set ℂ) (subset_univ _) 1).hom x) hd))

end SkeinsOnBranes.Cylinder
