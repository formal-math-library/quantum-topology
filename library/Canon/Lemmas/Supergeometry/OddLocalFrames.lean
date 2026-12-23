import Canon.Lemmas.Supergeometry.OddFrames
import Mathlib.Topology.Covering.Basic

/-!
# Families of odd lines are locally trivial

## Main results

* `Supermanifold.OddFamily.exists_frame`: near each point of the parameters a proper family is a
  disjoint union of finitely many odd lines.
* `Supermanifold.OddFamily.Frame.exists_change`: two frames differ locally by a permutation and by
  isometries of the odd line.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

/-- A proper local homeomorphism is a finite covering: near a point of its target it is a disjoint
union of homeomorphisms, whose sources lie in given neighbourhoods of the points of the fibre. -/
theorem IsProperMap.exists_sheets {E X : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace X] {f : E → X} (hf : IsProperMap f) (h : IsLocalHomeomorph f) (x : X)
    {N : E → Set E} (hN : ∀ y, N y ∈ 𝓝 y) :
    ∃ (V : Opens X) (k : ℕ) (y : Fin k → E) (U : Fin k → Opens E), x ∈ V ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧ f ⁻¹' V = ⋃ i, (U i : Set E) ∧
      ∀ i, y i ∈ U i ∧ f (y i) = x ∧ (U i : Set E) ⊆ N (y i) ∧ BijOn f (U i) V := by
  have hfin : (f ⁻¹' {x}).Finite := by
    refine (hf.isCompact_preimage isCompact_singleton).finite
      (IsDiscrete.of_openPartialHomeomorph f subset_rfl fun e _ => ?_)
    obtain ⟨φ, hφ, e'⟩ := h e
    exact ⟨φ, hφ, e'.symm⟩
  obtain ⟨hd, B, hxB, hB, hfB, H, hH⟩ := hf.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
    hfin fun e _ => by
      obtain ⟨φ, hφ, e'⟩ := h e
      exact ⟨φ, hφ, e'.symm⟩
  have : Finite (f ⁻¹' {x}) := hfin
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (f ⁻¹' {x})
  let y : Fin k → E := fun i => H.symm (⟨x, hxB⟩, e.symm i)
  have hy (i) : f (y i) = x := by
    rw [← hH, H.apply_symm_apply]
  let sheet : Fin k → Set E := fun i => Subtype.val '' {z : f ⁻¹' B | e (H z).2 = i}
  have hsheet (i) : IsOpen (sheet i) := hfB.isOpenMap_subtype_val _
    ((isOpen_discrete {j | e j = i}).preimage (continuous_snd.comp H.continuous))
  have hyi (i) : y i ∈ sheet i := ⟨_, by simp [H.apply_symm_apply], rfl⟩
  have hinj (i) : InjOn f (sheet i) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hzz
    refine congrArg Subtype.val (H.injective (Prod.ext (Subtype.ext ?_) (e.injective ?_)))
    · rw [hH, hH, hzz]
    · exact hz.trans hz'.symm
  have hsurj (i) {b : X} (hb : b ∈ B) : ∃ z ∈ sheet i, f z = b :=
    ⟨H.symm (⟨b, hb⟩, e.symm i), ⟨_, by simp [H.apply_symm_apply], rfl⟩, by
      rw [← hH, H.apply_symm_apply]⟩
  let W : Fin k → Set E := fun i => sheet i ∩ interior (N (y i))
  let V : Set X := B ∩ ⋂ i, f '' W i
  have hV : IsOpen V := hB.inter (isOpen_iInter_of_finite fun i =>
    h.isOpenMap _ ((hsheet i).inter isOpen_interior))
  have hVW (i) {z : E} (hz : z ∈ sheet i) (hzV : f z ∈ V) : z ∈ W i := by
    obtain ⟨z', hz', e'⟩ := mem_iInter.1 hzV.2 i
    exact hinj i hz'.1 hz e' ▸ hz'
  refine ⟨⟨V, hV⟩, k, y, fun i => ⟨sheet i ∩ f ⁻¹' V, (hsheet i).inter (hV.preimage hf.continuous)⟩,
    ⟨hxB, mem_iInter.2 fun i => ⟨y i, ⟨hyi i, mem_interior_iff_mem_nhds.2 (hN _)⟩, hy i⟩⟩, ?_, ?_,
    fun i => ⟨⟨hyi i, ?_⟩, hy i, fun z hz => interior_subset (hVW i hz.1 hz.2).2,
      fun z hz => hz.2, (hinj i).mono inter_subset_left, fun b hb => ?_⟩⟩
  · refine fun i j hij => Opens.coe_disjoint.1 (disjoint_left.2 ?_)
    rintro _ ⟨⟨z, hz, rfl⟩, -⟩ ⟨⟨z', hz', hzz⟩, -⟩
    exact hij (hz.symm.trans ((congrArg (fun z => e (H z).2) (Subtype.ext hzz.symm)).trans hz'))
  · refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun i => inter_subset_right)
    exact mem_iUnion.2 ⟨e (H ⟨z, hz.1⟩).2, ⟨⟨z, hz.1⟩, rfl, rfl⟩, hz⟩
  · change f (y i) ∈ V
    rw [hy i]
    exact ⟨hxB, mem_iInter.2 fun i => ⟨y i, ⟨hyi i, mem_interior_iff_mem_nhds.2 (hN _)⟩, hy i⟩⟩
  · obtain ⟨z, hz, rfl⟩ := hsurj i hb.1
    exact ⟨z, ⟨hz, hb⟩, rfl⟩

namespace Supermanifold

open SuperCommAlgebra (OddIsometry)

variable {R S T T' : Supermanifold.{u}}

namespace OddFamily

variable {Y : OddFamily S}

/-- A proper family is near each point of the parameters a disjoint union of finitely many odd
lines. -/
theorem exists_frame (hY : IsProperMap Y.proj.toContinuousMap) (s : S.space) :
    ∃ (V : Opens S.space) (k : ℕ) (φ : Y.Frame (S.sub V) k), s ∈ V ∧ φ.base = S.incl V := by
  choose c hc hyc using Y.exists_chart
  obtain ⟨V, k, y, U, hsV, hU, hV, h⟩ := hY.exists_sheets Y.isLocalHomeomorph_proj s
    fun y => (c y).domain.2.mem_nhds (hyc y)
  choose e he using fun i => exists_isometry (hc (y i)) (S.incl V) fun t => by
    obtain ⟨z, hz, e⟩ := (h i).2.2.2.surjOn t.2
    exact ⟨z, (h i).2.2.1 hz, e⟩
  have hp (i) (t : V) : Y.proj.toContinuousMap ((e i).map.toContinuousMap t) = t.1 :=
    congrArg (fun k : Hom (oddLine (S.sub V)) S => k.toContinuousMap t) (e i).proj_comp
  have hi (i) (t : V) {z} (hz : z ∈ U i) (hzt : Y.proj.toContinuousMap z = t.1) :
      (e i).map.toContinuousMap t = z :=
    congrArg Subtype.val ((Y.isOpenEmbedding _ (hc (y i))).1.injective
      (a₁ := ⟨_, (he i).1 (x := t) trivial⟩) (a₂ := ⟨z, (h i).2.2.1 hz⟩) ((hp i t).trans hzt.symm))
  refine ⟨V, k, ⟨⟨S.incl V, e⟩, fun t z hz => ?_⟩, hsV, rfl⟩
  obtain ⟨i, hzi⟩ := mem_iUnion.1 (hV.subset (show Y.proj.toContinuousMap z ∈ V from hz ▸ t.2))
  refine ⟨i, hi i t hzi hz, fun j hj => by_contra fun hij => ?_⟩
  obtain ⟨w, hw, hwt⟩ := (h j).2.2.2.surjOn t.2
  obtain rfl := (hi j t hw hwt).symm.trans hj
  exact disjoint_left.1 (Opens.coe_disjoint.2 (hU hij)) hw hzi

variable {k k' : ℕ} {n : ℤ}

/-- At each point two frames over the same map of parameters have the same members. -/
theorem Frame.exists_bijective (φ : Y.Frame T k) (φ' : Y.Frame T' k') {r : Hom T' T}
    (hr : φ'.base = φ.base.comp r) (t : T'.space) : ∃ σ : Fin k' → Fin k, Function.Bijective σ ∧
      ∀ i, (φ'.map i).map.toContinuousMap t =
        (φ.map (σ i)).map.toContinuousMap (r.toContinuousMap t) := by
  have hp (i) : Y.proj.toContinuousMap ((φ'.map i).map.toContinuousMap t) =
      φ'.base.toContinuousMap t :=
    congrArg (fun k : Hom (oddLine T') S => k.toContinuousMap t) (φ'.map i).proj_comp
  have hp' (i) : Y.proj.toContinuousMap ((φ.map i).map.toContinuousMap (r.toContinuousMap t)) =
      φ.base.toContinuousMap (r.toContinuousMap t) :=
    congrArg (fun k : Hom (oddLine T) S => k.toContinuousMap (r.toContinuousMap t))
      (φ.map i).proj_comp
  have hr' : φ'.base.toContinuousMap t = φ.base.toContinuousMap (r.toContinuousMap t) :=
    congrArg (fun k : Hom T' S => k.toContinuousMap t) hr
  choose σ hσ hu using fun i => φ.2 _ _ ((hp i).trans hr')
  refine ⟨σ, ⟨fun i j hij => ?_, fun j => ?_⟩, fun i => (hσ i).symm⟩
  · have e : (φ'.map i).map.toContinuousMap t = (φ'.map j).map.toContinuousMap t := by
      rw [← hσ i, ← hσ j, hij]
    exact (φ'.2 t _ (hp j)).unique e rfl
  · obtain ⟨i, hi, -⟩ := φ'.2 t _ ((hp' j).trans hr'.symm)
    exact ⟨i, (hu i j hi.symm).symm⟩

/-- The frame `φ'`, over the composite of the map of parameters with `r`, consists of the members of
the frame `φ` with the numbers `σ i`, composed with the isometries `g i` of the odd line. -/
def Frame.IsChange (φ : Y.Frame T k) (φ' : Y.Frame T' k) (r : Hom T' T) (σ : Equiv.Perm (Fin k))
    (g : Fin k → OddIsometry (T'.functions ⊤)) : Prop :=
  φ'.base = φ.base.comp r ∧ ∀ i, (φ'.map i).map = (φ.map (σ i)).map.comp (oddLineMap r (g i))

/-- Two frames over the same map of parameters differ, near each point, by a permutation and by
isometries of the odd line. -/
theorem Frame.exists_change (φ : Y.Frame T k) (φ' : Y.Frame T' k) {r : Hom T' T}
    (hr : φ'.base = φ.base.comp r) (t : T'.space) : ∃ W : Opens T'.space, t ∈ W ∧
      ∃ (σ : Equiv.Perm (Fin k)) (g : Fin k → OddIsometry ((T'.sub W).functions ⊤)),
        φ.IsChange (φ'.comp (T'.incl W)) (r.comp (T'.incl W)) σ g := by
  obtain ⟨σ, hσ, h⟩ := φ.exists_bijective φ' hr t
  choose W hW H using fun i => (φ.map (σ i)).exists_comp_eq (φ'.map i) hr (h i)
  let W' : Opens T'.space := ⟨⋂ i, W i, isOpen_iInter_of_finite fun i => (W i).2⟩
  choose g hg using fun i => H i W' fun x hx => mem_iInter.1 hx i
  exact ⟨W', mem_iInter.2 hW, .ofBijective σ hσ, g, congrArg (Hom.comp · (T'.incl W')) hr, hg⟩

/-- Two frames with one member over the same map of parameters differ by exactly one isometry of the
odd line. -/
theorem Frame.existsUnique_oddIsometry (φ : Y.Frame T 1) (φ' : Y.Frame T' 1) {r : Hom T' T}
    (hr : φ'.base = φ.base.comp r) : ∃! g : OddIsometry (T'.functions ⊤),
      (φ'.map 0).map = (φ.map 0).map.comp (oddLineMap r g) :=
  (φ.map 0).existsUnique_comp_eq (φ'.map 0) hr fun t => by
    obtain ⟨σ, -, h⟩ := φ.exists_bijective φ' hr t
    rw [h 0, Subsingleton.elim (σ 0) 0]

end OddFamily

end Supermanifold

end
