import Canon.AlgebraicGeometry.Adic.ValuedSpace.Sanity
import Mathlib.Topology.Sheaves.Functors

/-!
# An object of `(V)` whose space is not T0

The space with two points and the indiscrete topology carries the constant sheaf `k`: a section
over a nonempty open set, which is the whole space, is an element of `k`. With the norm of `k`
as valuation of both stalks this is an object of the category `(V)` over `k`. Its two points
have the same neighbourhoods, so its space is not T0.

## Main results

* `AlgebraicGeometry.ValuedSpaceOver.Test.indiscretePair`: the object of `(V)` over `k`.
* `AlgebraicGeometry.ValuedSpaceOver.Test.IndiscretePair.not_t0Space`: its space is not T0.
-/

noncomputable section

universe u

namespace AlgebraicGeometry.ValuedSpaceOver.Test

open CategoryTheory TopologicalSpace Opposite Topology

/-- A type with two points, which is given the indiscrete topology. -/
def IndiscretePair : Type u := ULift.{u} Bool

instance : TopologicalSpace IndiscretePair.{u} := ⊤

/-- An open set of the indiscrete pair that contains a point contains every point. -/
theorem IndiscretePair.mem_of_mem {U : Opens (TopCat.of IndiscretePair.{u})}
    {y : IndiscretePair.{u}} (hy : y ∈ U) (z : IndiscretePair.{u}) : z ∈ U := by
  rcases (TopologicalSpace.isOpen_top_iff (U : Set IndiscretePair.{u})).1 U.isOpen with h | h
  · exact absurd (show y ∈ (U : Set IndiscretePair.{u}) from hy) (h ▸ Set.notMem_empty y)
  · exact show z ∈ (U : Set IndiscretePair.{u}) from h ▸ Set.mem_univ z

/-- The indiscrete pair is not a T0 space. -/
theorem IndiscretePair.not_t0Space : ¬ T0Space (TopCat.of IndiscretePair.{u}) := fun h => by
  have hi : Inseparable (X := TopCat.of IndiscretePair.{u}) (ULift.up true) (ULift.up false) :=
    inseparable_iff_forall_isOpen.2 fun s hs =>
      ⟨fun ht => IndiscretePair.mem_of_mem (U := ⟨s, hs⟩) ht _,
        fun hf => IndiscretePair.mem_of_mem (U := ⟨s, hs⟩) hf _⟩
  exact Bool.noConfusion (ULift.up.inj (hi.eq))

variable (k : Type u) [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]

/-- The inclusion of a point in the indiscrete pair. -/
def pointToPair : TopCat.of PUnit.{u + 1} ⟶ TopCat.of IndiscretePair.{u} :=
  TopCat.ofHom ⟨fun _ => ULift.up true, continuous_const⟩

/-- The constant sheaf `k` on the indiscrete pair: the functions on a point with values in `k`,
pushed forward along the inclusion of the point. -/
abbrev pairPresheaf : TopCat.Presheaf CommRingCat.{u} (TopCat.of IndiscretePair.{u}) where
  obj U := CommRingCat.of ((Opens.map pointToPair).obj U.unop → k)
  map {U V} i := CommRingCat.ofHom
    (RingHom.pi fun x : (Opens.map pointToPair).obj V.unop =>
      Pi.evalRingHom (fun _ : (Opens.map pointToPair).obj U.unop => k) ⟨x.1, i.unop.le x.2⟩)

omit [IsUltrametricDist k] [CompleteSpace k] in
/-- The constant presheaf `k` on the indiscrete pair is a sheaf. -/
theorem pairPresheaf_isSheaf : (pairPresheaf k).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) :
      (TopCat.Presheaf.pushforward CommRingCat pointToPair).obj (fnPresheaf PUnit.{u + 1} k) ≅
        pairPresheaf k)
    (TopCat.Sheaf.pushforward_sheaf_of_sheaf _ (fnPresheaf_isSheaf PUnit.{u + 1} k))

/-- The value in `k` of a germ of the constant sheaf at a point of the indiscrete pair. -/
def pairStalkEval (y : IndiscretePair.{u}) : (pairPresheaf k).stalk y ⟶ CommRingCat.of k :=
  Limits.colimit.desc ((OpenNhds.inclusion (X := TopCat.of IndiscretePair.{u}) y).op ⋙
      pairPresheaf k)
    { pt := CommRingCat.of k
      ι :=
        { app := fun U => CommRingCat.ofHom
            (Pi.evalRingHom (fun _ : (Opens.map pointToPair).obj (unop U).1 => k)
              ⟨PUnit.unit, IndiscretePair.mem_of_mem (unop U).2 _⟩)
          naturality := fun _ _ _ => rfl } }

omit [IsUltrametricDist k] [CompleteSpace k] in
/-- The value of the germ of a section is the value of the section. -/
theorem pairStalkEval_germ (y : IndiscretePair.{u}) (U : Opens (TopCat.of IndiscretePair.{u}))
    (hy : y ∈ U) (s : (Opens.map pointToPair).obj U → k) :
    pairStalkEval k y ((pairPresheaf k).germ U y hy s) =
      s ⟨PUnit.unit, IndiscretePair.mem_of_mem hy _⟩ := by
  have h : (pairPresheaf k).germ U y hy ≫ pairStalkEval k y = CommRingCat.ofHom
      (Pi.evalRingHom (fun _ : (Opens.map pointToPair).obj U => k)
        ⟨PUnit.unit, IndiscretePair.mem_of_mem hy _⟩) := by
    unfold pairStalkEval TopCat.Presheaf.germ
    exact Limits.colimit.ι_desc _ _
  rw [← ConcreteCategory.comp_apply, h]
  rfl

omit [IsUltrametricDist k] [CompleteSpace k] in
/-- Both stalks of the constant sheaf on the indiscrete pair are `k`. -/
theorem pairStalkEval_bijective (y : IndiscretePair.{u}) :
    Function.Bijective (pairStalkEval k y) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨U, hyU, s, rfl⟩ := (pairPresheaf k).exists_germ_eq t
    rw [pairStalkEval_germ] at ht
    have hs : s = 0 := funext fun z => (congrArg s (Subtype.ext rfl)).trans ht
    rw [hs, map_zero]
  · intro a
    exact ⟨(pairPresheaf k).germ ⊤ y trivial fun _ => a, pairStalkEval_germ k y ⊤ trivial _⟩

/-- The locally ringed space of the indiscrete pair with the constant sheaf `k`. -/
abbrev pairSpace : LocallyRingedSpace.{u} where
  carrier := TopCat.of IndiscretePair.{u}
  presheaf := pairPresheaf k
  IsSheaf := pairPresheaf_isSheaf k
  isLocalRing y :=
    (RingEquiv.ofBijective (pairStalkEval k y).hom (pairStalkEval_bijective k y)).symm.isLocalRing

/-- The indiscrete pair with the constant sheaf `k` and, on both stalks, the valuation
`c ↦ ‖c‖`: an object of `(V)` over `k` whose space is not T0. -/
def indiscretePair : ValuedSpaceOver.{u, 0} k where
  toLocallyRingedSpace := pairSpace k
  topology U := inferInstanceAs (TopologicalSpace ((Opens.map pointToPair).obj U → k))
  isTopologicalRing U := inferInstanceAs (IsTopologicalRing ((Opens.map pointToPair).obj U → k))
  algebra U := inferInstanceAs (Algebra k ((Opens.map pointToPair).obj U → k))
  continuousSMul U := inferInstanceAs (ContinuousSMul k ((Opens.map pointToPair).obj U → k))
  t2Space U := inferInstanceAs (T2Space ((Opens.map pointToPair).obj U → k))
  completeSpace U := completeSpace_pi _ k
    (by rw [IsUniformAddGroup.rightUniformSpace_eq (G := k)]; infer_instance)
  continuous_map i := continuous_pi fun x => continuous_apply _
  map_algebraMap i c := rfl
  topology_iSup V := by
    refine le_antisymm (le_iInf fun i => Continuous.le_induced
      (continuous_pi fun x => continuous_apply _)) ?_
    refine le_iInf fun y => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 y.2
    refine iInf_le_of_le i ?_
    refine (induced_mono (iInf_le _ (⟨y.1, hi⟩ : (Opens.map pointToPair).obj (V i)))).trans ?_
    rw [induced_compose]
    exact le_rfl
  Γ₀ _ := NNReal
  valuation y := (NormedField.valuation (K := k)).comap (pairStalkEval k y).hom
  isOpen_valuation_lt y U hy γ := by
    have h : {f : (Opens.map pointToPair).obj U → k |
        (NormedField.valuation (K := k)).comap (pairStalkEval k y).hom
          ((pairPresheaf k).germ U y hy f) < γ} =
        (fun f : (Opens.map pointToPair).obj U → k =>
          f ⟨PUnit.unit, IndiscretePair.mem_of_mem hy _⟩) ⁻¹'
            {a | NormedField.valuation (K := k) a < γ} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Valuation.comap_apply]
      rw [← pairStalkEval_germ k y U hy f]
    have hv : IsOpen {a : k | NormedField.valuation (K := k) a < γ} :=
      isOpen_lt continuous_nnnorm continuous_const
    have ho : IsOpen ((fun f : (Opens.map pointToPair).obj U → k =>
        f ⟨PUnit.unit, IndiscretePair.mem_of_mem hy _⟩) ⁻¹'
          {a | NormedField.valuation (K := k) a < γ}) :=
      hv.preimage (continuous_apply (A := fun _ : (Opens.map pointToPair).obj U => k)
        ⟨PUnit.unit, IndiscretePair.mem_of_mem hy _⟩)
    exact h ▸ ho

end AlgebraicGeometry.ValuedSpaceOver.Test
