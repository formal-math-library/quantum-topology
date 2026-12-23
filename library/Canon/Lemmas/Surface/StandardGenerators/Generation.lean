/-
Generators of a surface group with the surface relation present it.
-/
import Canon.Lemmas.Export.Manifold.SurfaceRelator
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Lemmas.GroupTheory.LinearResiduallyFinite
import Canon.Lemmas.GroupTheory.PresentedGroupFree
import Canon.Lemmas.FurtherNotions.Hopfian
import Canon.Lemmas.QuantumRep.HexagonSurfaceGroup
import Canon.Surface.StandardGenerators
import Mathlib.RingTheory.OrzechProperty

/-!
# Generators with the surface relation

Surface groups are Hopfian. With a boundary loop they are free of finite rank. Without one they are
commutative for genus at most one and groups of matrices for greater genus, so residually finite. So
generators that satisfy the surface relation satisfy no others.

## Main results

* `Surface.IsPresentedBySurfaceRelation.exists_mulEquiv_freeGroup`: with a boundary loop the group
  is free.
* `Surface.IsPresentedBySurfaceRelation.injective_of_surjective`: surface groups are Hopfian.
* `Surface.IsPresentedBySurfaceRelation.of_closure_eq_top`: any generators that satisfy the surface
  relation satisfy no others.
-/

open Function
open scoped commutatorElement

/-- A surjective endomorphism of a finitely generated commutative group is injective. -/
theorem CommGroup.injective_of_surjective_endomorphism {G : Type*} [CommGroup G] [Group.FG G]
    {f : G →* G} (hf : Surjective f) : Injective f := by
  have : Module.Finite ℤ (Additive G) :=
    Module.Finite.iff_addGroup_fg.2 (GroupFG.iff_add_fg.1 ‹_›)
  exact OrzechProperty.injective_of_surjective_endomorphism f.toAdditive.toIntLinearMap hf

namespace Surface.IsPresentedBySurfaceRelation

variable {π : Type*} [Group π] {g r : ℕ} {a b : Fin g → π} {c : Fin r → π}

/-- A group with a surface relation that contains a boundary loop is free. -/
theorem exists_mulEquiv_freeGroup (h : IsPresentedBySurfaceRelation a b c) (hr : r ≠ 0) :
    ∃ ι : Type, Finite ι ∧ Nonempty (π ≃* FreeGroup ι) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  let d : (Fin g ⊕ Fin g) ⊕ Fin (m + 1) := Sum.inr (Fin.last m)
  let N := (FreeGroup.map fun i : {i : (Fin g ⊕ Fin g) ⊕ Fin (m + 1) // i ≠ d} => i.1).range
  have hN : ∀ i ≠ d, FreeGroup.of i ∈ N := fun i hi => ⟨FreeGroup.of ⟨i, hi⟩, by simp⟩
  let A : Fin g → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin (m + 1)) := fun i => .of (.inl (.inl i))
  let B : Fin g → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin (m + 1)) := fun i => .of (.inl (.inr i))
  let C : Fin (m + 1) → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin (m + 1)) := fun j => .of (.inr j)
  have hA : ∀ i, A i ∈ N ∧ B i ∈ N := fun i => ⟨hN _ Sum.inl_ne_inr, hN _ Sum.inl_ne_inr⟩
  have hC : ∀ j : Fin m, C j.castSucc ∈ N := fun j =>
    hN _ fun h => (Fin.castSucc_lt_last j).ne (Sum.inr_injective h)
  obtain ⟨e⟩ := PresentedGroup.nonempty_mulEquiv_freeGroup_of_mem_range d
    ((List.ofFn fun i => ⁅A i, B i⁆).prod * (List.ofFn fun j : Fin m => C j.castSucc).prod) 1
    (mul_mem (Subgroup.list_prod_mem _ fun x hx => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact mul_mem (mul_mem (mul_mem (hA i).1 (hA i).2) (inv_mem (hA i).1)) (inv_mem (hA i).2))
      (Subgroup.list_prod_mem _ fun x hx => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact hC j)) (one_mem _)
  have hR : (List.ofFn fun i => ⁅A i, B i⁆).prod * (List.ofFn fun j : Fin m => C j.castSucc).prod *
      FreeGroup.of d * 1 = (List.ofFn fun i => ⁅A i, B i⁆).prod * (List.ofFn C).prod := by
    rw [mul_one, List.ofFn_succ_last (f := C), List.prod_append, List.prod_singleton, mul_assoc]
  rw [hR] at e
  exact ⟨_, inferInstance, ⟨((QuotientGroup.quotientKerEquivOfSurjective _ h.1).symm.trans
    (QuotientGroup.quotientMulEquivOfEq h.2)).trans e⟩⟩

/-- The generators generate the group. -/
theorem closure_eq_top (h : IsPresentedBySurfaceRelation a b c) :
    Subgroup.closure (Set.range a ∪ Set.range b ∪ Set.range c) = ⊤ := by
  rw [← Set.Sum.elim_range, ← Set.Sum.elim_range, ← FreeGroup.range_lift_eq_closure]
  exact MonoidHom.range_eq_top.2 h.1

/-- The generators of the group of the sphere or the torus commute. -/
theorem mul_comm_of_lt_two {c : Fin 0 → π} (h : IsPresentedBySurfaceRelation a b c) (hg : g < 2) :
    ∀ x ∈ Set.range a ∪ Set.range b ∪ Set.range c,
      ∀ y ∈ Set.range a ∪ Set.range b ∪ Set.range c, x * y = y * x := by
  have hrel : (List.ofFn fun i => ⁅a i, b i⁆).prod = 1 := by
    simpa [map_list_prod, List.map_ofFn, comp_def, map_commutatorElement] using
      MonoidHom.mem_ker.1 (h.2.ge (Subgroup.subset_normalClosure rfl))
  have hab : ∀ i j, a i * b j = b j * a i := fun i j => by
    interval_cases g
    · exact i.elim0
    · obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact commutatorElement_eq_one_iff_mul_comm.1 (by simpa using hrel)
  have : Subsingleton (Fin g) := ⟨fun i j => Fin.ext (by omega)⟩
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨k, -⟩) _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨l, -⟩)
  · rw [Subsingleton.elim i j]
  · exact hab i j
  · exact l.elim0
  · exact (hab j i).symm
  · rw [Subsingleton.elim i j]
  · exact l.elim0
  all_goals exact k.elim0

/-- Surface groups are Hopfian. -/
theorem injective_of_surjective (h : IsPresentedBySurfaceRelation a b c) {f : π →* π}
    (hf : Surjective f) : Injective f := by
  by_cases hg : r = 0 ∧ g < 2
  · obtain ⟨rfl, hg⟩ := hg
    have := Subgroup.isMulCommutative_closure (h.mul_comm_of_lt_two hg)
    rw [h.closure_eq_top] at this
    let _ : CommGroup π := { ‹Group π› with
      mul_comm := fun x y => congrArg Subtype.val (this.is_comm.comm ⟨x, trivial⟩ ⟨y, trivial⟩) }
    have : Group.FG π := Group.fg_of_surjective h.1
    exact CommGroup.injective_of_surjective_endomorphism hf
  suffices H : ∃ (G : Type) (_ : Group G) (e : π ≃* G), ∀ f : G →* G, Surjective f → Injective f by
    obtain ⟨G, _, e, H⟩ := H
    refine (Injective.of_comp_iff e.injective f).1
      ((Injective.of_comp_iff' (e ∘ f) e.symm.bijective).1 ?_)
    exact H ((e.toMonoidHom.comp f).comp e.symm.toMonoidHom)
      ((e.surjective.comp hf).comp e.symm.surjective)
  rcases eq_or_ne r 0 with rfl | hr
  · let e := Equiv.sumEmpty (Fin g ⊕ Fin g) (Fin 0)
    let v := Sum.elim (Sum.elim a b) c ∘ e.symm
    have hv : Sum.elim (Sum.elim a b) c = v ∘ e := by simp [v, comp_assoc]
    obtain ⟨hs, hk⟩ := h
    rw [hv] at hs hk
    have hk' := (Export.presentation_relabel e v).2.1 hk
    have hw : FreeGroup.map e ((List.ofFn fun i : Fin g =>
        ⁅(FreeGroup.of (Sum.inl (Sum.inl i)) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin 0)),
          FreeGroup.of (Sum.inl (Sum.inr i))⁆).prod *
        (List.ofFn fun j : Fin 0 => FreeGroup.of (Sum.inr j)).prod) = surfaceRelator g := by
      simp [map_list_prod, List.map_ofFn, comp_def, e, surfaceRelator, commutatorElement_def]
    rw [Set.image_singleton, hw] at hk'
    obtain ⟨θ, -⟩ := Export.exists_mulEquiv_of_presentation
      ((Export.presentation_relabel e v (R := ∅)).1.1 hs) hk'
    obtain ⟨ρ, hρ, -⟩ := QuantumRep.SUn.Hexagon.exists_isDiscreteFaithful_mk_comp
      (not_lt.1 fun h => hg ⟨rfl, h⟩)
    have : Group.FG (surfaceGroup g) := inferInstanceAs (Group.FG (_ ⧸ _))
    have := Group.residuallyFinite_of_injective_matrix
      (Matrix.SpecialLinearGroup.coeMonoidHom.comp ρ)
      (Matrix.SpecialLinearGroup.coeMonoidHom_injective.comp (Injective.of_comp hρ))
    exact ⟨_, _, θ.symm, fun f => FurtherNotions.injective_of_surjective_endomorphism⟩
  · obtain ⟨ι, _, ⟨e⟩⟩ := h.exists_mulEquiv_freeGroup hr
    exact ⟨_, _, e, fun f => FreeGroup.injective_of_surjective_endomorphism⟩

/-- Any generators of a surface group that satisfy the surface relation present it. -/
theorem of_closure_eq_top (h : IsPresentedBySurfaceRelation a b c) {a' b' : Fin g → π}
    {c' : Fin r → π} (hgen : Subgroup.closure (Set.range a' ∪ Set.range b' ∪ Set.range c') = ⊤)
    (hrel : (List.ofFn fun i => ⁅a' i, b' i⁆).prod * (List.ofFn c').prod = 1) :
    IsPresentedBySurfaceRelation a' b' c' := by
  set φ := FreeGroup.lift (Sum.elim (Sum.elim a b) c)
  set ψ := FreeGroup.lift (Sum.elim (Sum.elim a' b') c')
  have hs : Surjective ψ := MonoidHom.range_eq_top.1 <| by
    rw [FreeGroup.range_lift_eq_closure, Set.Sum.elim_range, Set.Sum.elim_range, hgen]
  have hker : φ.ker ≤ ψ.ker := by
    rw [h.2]
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 ?_))
    simpa [ψ, map_list_prod, List.map_ofFn, comp_def, map_commutatorElement] using hrel
  let f : π →* π := φ.liftOfSurjective h.1 ⟨ψ, hker⟩
  have hf : ∀ w, f (φ w) = ψ w := fun w =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨ψ, hker⟩ w
  have hi := h.injective_of_surjective (f := f) fun y => by
    obtain ⟨w, rfl⟩ := hs y
    exact ⟨φ w, hf w⟩
  refine ⟨hs, h.2 ▸ Subgroup.ext fun w => ?_⟩
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← hf, map_eq_one_iff f hi]

end Surface.IsPresentedBySurfaceRelation
