/-
The weak topology on the realisation of a simplicial complex.
-/
import Canon.AlgebraicTopology.SimplicialComplex.Basic
import Canon.Lemmas.GarsideBaxter.Polyhedron.Realization
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Realisations with the weak topology

A proof on Artin groups uses the realisation of a simplicial complex as a space: its points are
weights on the vertices, and its topology is the finest for which the closed simplices map
continuously into it. The points are those of the standard realisation
`PreAbstractSimplicialComplex.realization`, and as a space it is the official quotient
`AbstractSimplicialComplex.realization` of the disjoint union of the simplices.

## Main results

* `Published3.Links.WeakRealisation.equivSpace`: the points are those of the standard realisation.
* `Published3.Links.WeakRealisation.homeomorph`: the space is the official one.
* `Published3.Links.WeakRealisation.exists_homeomorph_equiv`: both together.
-/

open Set Topology GarsideBaxter.Polyhedron

namespace Published3.Links.WeakRealisation

variable {V : Type*}

section Points

variable (K : PreAbstractSimplicialComplex V)

theorem finite_support (z : Realization K) : z.weight.support.Finite := by
  obtain ⟨σ, -, h⟩ := mem_carrier.1 z.mem
  exact σ.finite_toSet.subset fun v hv => by_contra fun hσ => hv (h.2.1 v hσ)

/-- **The points of the realisation.** They are the points of the standard realisation, with the
same coordinates. -/
noncomputable def equivSpace [DecidableEq V] : Realization K ≃ K.realization.space where
  toFun z := ⟨Finsupp.ofSupportFinite z.weight (finite_support K z),
    (Geometry.SimplicialComplex.mem_space_onFinsupp K _).2 <| by
      obtain ⟨σ, hσ, h⟩ := mem_carrier.1 z.mem
      exact ⟨σ, hσ, h.1, h.2.2, h.2.1⟩⟩
  invFun y := ⟨y.1, by
    obtain ⟨σ, hσ, h⟩ := (Geometry.SimplicialComplex.mem_space_onFinsupp K _).1 y.2
    exact mem_carrier.2 ⟨σ, hσ, h.1, h.2.2, h.2.1⟩⟩
  left_inv z := rfl
  right_inv y := Subtype.ext (Finsupp.ext fun _ => rfl)

@[simp]
theorem coe_equivSpace_apply [DecidableEq V] (z : Realization K) (v : V) :
    (equivSpace K z : V →₀ ℝ) v = z.weight v :=
  rfl

end Points

section Space

variable (K : AbstractSimplicialComplex V)

open Classical in
/-- The point of the realisation with given coordinates on a simplex. -/
noncomputable def ofSum (a : K.SimplexSum) : Realization K.toPreAbstractSimplicialComplex where
  weight v := if h : v ∈ a.1.1 then a.2.1 ⟨v, h⟩ else 0
  mem := mem_carrier.2 ⟨a.1.1, a.1.2, fun v => by
    dsimp only
    split_ifs
    exacts [a.2.2.1 _, le_rfl], fun v hv => dif_neg hv, by
      rw [← Finset.sum_coe_sort]
      simpa using a.2.2.2⟩

theorem ofSum_weight_of_mem (a : K.SimplexSum) {v : V} (h : v ∈ a.1.1) :
    (ofSum K a).weight v = a.2.1 ⟨v, h⟩ := dif_pos h

theorem ofSum_weight_of_notMem (a : K.SimplexSum) {v : V} (h : v ∉ a.1.1) :
    (ofSum K a).weight v = 0 := dif_neg h

/-- Points of the simplices have the same image exactly when they are glued. -/
theorem ofSum_eq_iff (a b : K.SimplexSum) :
    ofSum K a = ofSum K b ↔ Quot.mk K.FaceRel a = Quot.mk K.FaceRel b := by
  have hrel : ∀ a b, K.FaceRel a b → ofSum K a = ofSum K b := fun a b h => by
    ext v
    by_cases hb : v ∈ b.1.1
    · rw [ofSum_weight_of_mem K b hb]
      by_cases ha : v ∈ a.1.1
      · rw [ofSum_weight_of_mem K a ha, (h.2 ⟨v, hb⟩).1 ha]
      · rw [ofSum_weight_of_notMem K a ha, (h.2 ⟨v, hb⟩).2 ha]
    · rw [ofSum_weight_of_notMem K b hb, ofSum_weight_of_notMem K a fun ha => hb (h.1 ha)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨σ, hσ, hz, hpos⟩ := exists_support (ofSum K a).mem
    let c : K.SimplexSum := ⟨⟨σ, hσ⟩, fun v => (ofSum K a).weight v, fun v => hz.1 v,
      (Finset.sum_coe_sort σ _).trans hz.2.2⟩
    have hc : ∀ d, ofSum K d = ofSum K a → K.FaceRel c d := fun d hd => by
      refine ⟨fun v hv => ?_, fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
      · by_contra hvd
        have := hpos v hv
        rw [← hd, ofSum_weight_of_notMem K d hvd] at this
        exact lt_irrefl _ this
      · show d.2.1 w = (ofSum K a).weight w
        rw [← hd, ofSum_weight_of_mem K d w.2]
      · rw [← ofSum_weight_of_mem K d w.2, hd]
        exact hz.2.1 _ hw
    exact (Quot.sound (hc a rfl)).symm.trans (Quot.sound (hc b h.symm))
  · exact congrArg (Quot.lift (ofSum K) hrel) h

/-- The coordinates on a simplex of a point of it. -/
def restrict {σ : Finset V} (hσ : σ ∈ K.faces) (z : simplex σ) : K.SimplexSum :=
  ⟨⟨σ, hσ⟩, fun v => z.1 v, fun v => z.2.1 v, (Finset.sum_coe_sort σ _).trans z.2.2.2⟩

theorem ofSum_restrict {σ : Finset V} (hσ : σ ∈ K.faces) (z : simplex σ) :
    ofSum K (restrict K hσ z) = ofSimplex (K := K.toPreAbstractSimplicialComplex) hσ z := by
  ext v
  by_cases hv : v ∈ σ
  · exact ofSum_weight_of_mem K (restrict K hσ z) hv
  · exact (ofSum_weight_of_notMem K (restrict K hσ z) hv).trans (z.2.2.1 v hv).symm

theorem continuous_ofSum : Continuous (ofSum K) := by
  classical
  refine continuous_sigma fun σ => ?_
  let f : stdSimplex ℝ σ.1 → simplex σ.1 := fun x =>
    ⟨fun v => if h : v ∈ σ.1 then x.1 ⟨v, h⟩ else 0, fun v => by
      dsimp only
      split_ifs
      exacts [x.2.1 _, le_rfl], fun v hv => dif_neg hv, by
      rw [← Finset.sum_coe_sort]
      simpa using x.2.2⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    by_cases h : v ∈ σ.1
    · simp only [dif_pos h]
      exact (continuous_apply (⟨v, h⟩ : σ.1)).comp continuous_subtype_val
    · simp only [dif_neg h]
      exact continuous_const
  exact ((continuous_ofSimplex (K := K.toPreAbstractSimplicialComplex) σ.2).comp hf).congr
    fun x => Realization.ext (funext fun v => by simp [f, ofSum, ofSimplex])

/-- The quotient of the disjoint union of the simplices, as weights. -/
noncomputable def equivQuot : K.realization ≃ Realization K.toPreAbstractSimplicialComplex :=
  Equiv.ofBijective (Quot.lift (ofSum K) fun a b h => (ofSum_eq_iff K a b).2 (Quot.sound h))
    ⟨fun x y => by
      induction x using Quot.ind
      induction y using Quot.ind
      exact (ofSum_eq_iff K _ _).1, fun z => by
      obtain ⟨σ, hσ, hz⟩ := mem_carrier.1 z.mem
      exact ⟨Quot.mk _ (restrict K hσ ⟨_, hz⟩), ofSum_restrict K hσ ⟨_, hz⟩⟩⟩

/-- **The space of the realisation.** For a complex that contains its vertices it is the official
quotient of the disjoint union of the simplices. -/
noncomputable def homeomorph : K.realization ≃ₜ Realization K.toPreAbstractSimplicialComplex where
  toEquiv := equivQuot K
  continuous_toFun := continuous_quot_lift _ (continuous_ofSum K)
  continuous_invFun := continuous_iff_simplex.2 fun σ hσ => by
    have h : Continuous fun z : simplex σ => Quot.mk K.FaceRel (restrict K hσ z) := by
      have hc : Continuous fun z : simplex σ => fun v : σ => z.1 v :=
        continuous_pi fun v => (continuous_apply (v : V)).comp continuous_subtype_val
      exact continuous_quot_mk.comp (continuous_sigmaMk.comp (hc.subtype_mk _))
    refine h.congr fun z => ?_
    rw [Function.comp_apply, ← ofSum_restrict]
    exact ((equivQuot K).symm_apply_apply _).symm

/-- The homeomorphism keeps the coordinates on each simplex. -/
theorem homeomorph_mk_weight (a : K.SimplexSum) {v : V} (h : v ∈ a.1.1) :
    (homeomorph K (Quot.mk _ a)).weight v = a.2.1 ⟨v, h⟩ :=
  ofSum_weight_of_mem K a h

/-- **The realisation as a space.** It is homeomorphic to the official quotient of the disjoint
union of the simplices, and its points are those of the standard realisation; both keep the
coordinates on every simplex. -/
theorem exists_homeomorph_equiv [DecidableEq V] :
    ∃ (e : K.realization ≃ₜ Realization K.toPreAbstractSimplicialComplex)
      (f : Realization K.toPreAbstractSimplicialComplex ≃
        K.toPreAbstractSimplicialComplex.realization.space),
      ∀ (a : K.SimplexSum) (v : V) (h : v ∈ a.1.1),
        (f (e (Quot.mk _ a)) : V →₀ ℝ) v = a.2.1 ⟨v, h⟩ :=
  ⟨homeomorph K, equivSpace _, homeomorph_mk_weight K⟩

end Space

end Published3.Links.WeakRealisation
