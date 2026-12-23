import Canon.Lemmas.Supergeometry.Line.CoreCharts
import Canon.Lemmas.Supergeometry.Line.Direction
import Canon.Lemmas.Supergeometry.Line.FamilyPullback
import Canon.Lemmas.Supergeometry.OddPullbacks

/-!
# Pullbacks of objects

## Main definitions

* `Supermanifold.LineObject.IsPullback φ j`: the isometry `φ` of the families and the morphism `j`
  of the cores make an object the pullback of another.

## Main results

* `Supermanifold.LineObject.exists_pullback`: an object over `S` has a pullback along every morphism
  to `S`.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

namespace Supermanifold

variable {S' S : Supermanifold.{0}} {f : Hom S' S}

namespace LineObject

/-- The isometry `φ` of the families and the morphism `j` of the cores make the object `Y'` the
pullback of the object `Y`: they are those of fibre products with the parameters, and the sides are
the preimages of the sides. -/
structure IsPullback {Y' : LineObject S'} {Y : LineObject S}
    (φ : LineFamily.Isometry f Y'.toLineFamily Y.toLineFamily) (j : Hom Y'.core Y.core) :
    Prop where
  isProductOn : IsProductOn f Y.proj ⊤ Y'.proj φ.map
  isProductOn_core : IsProductOn f (Y.proj.comp Y.incl) ⊤ (Y'.proj.comp Y'.incl) j
  comp_incl : φ.map.comp Y'.incl = Y.incl.comp j
  mem_plus : ∀ x, x ∈ Y'.plus ↔ φ.map x ∈ Y.plus
  mem_minus : ∀ x, x ∈ Y'.minus ↔ φ.map x ∈ Y.minus

/-- The core of a pullback is the preimage of the core. -/
theorem IsPullback.mem_core {Y' : LineObject S'} {Y : LineObject S}
    {φ : LineFamily.Isometry f Y'.toLineFamily Y.toLineFamily} {j : Hom Y'.core Y.core}
    (h : IsPullback φ j) (x) : x ∈ range Y'.incl ↔ φ.map x ∈ range Y.incl := by
  rw [← notMem_compl_iff, Y'.compl_core, ← notMem_compl_iff (x := φ.map x), Y.compl_core]
  exact not_congr (or_congr (h.mem_plus x) (h.mem_minus x))

/-- **Objects have pullbacks** along all morphisms of parameters. -/
theorem exists_pullback (f : Hom S' S) (Y : LineObject S) : ∃ (Y' : LineObject S')
    (φ : LineFamily.Isometry f Y'.toLineFamily Y.toLineFamily) (j : Hom Y'.core Y.core),
      IsPullback φ j := by
  obtain ⟨F, φ, hφ, hA⟩ := Y.toLineFamily.exists_pullback f
  let p := Y.proj.comp Y.incl
  choose c hc hy using fun x : FibrePoints f p => Y.exists_chart (Y.incl x.1.2)
  choose O b U hU h using fun x => (Y.isOpenEmbedding_coreChart (hc x)).exists_isProductOn f
  let P : ProductAtlas f p S'.evenDim (S'.oddDim + 1) := ⟨fun x => oddLine (S'.sub (O x)), _, b,
    U, h, fun x => (hU x x).2 (hy x), fun _ => rfl, fun _ => rfl⟩
  have hP := P.isProductOn_glued
  obtain ⟨i, ⟨hi, hi'⟩, -⟩ := hφ.existsUnique _ P.left (Y.incl.comp P.right) hP.comm
    fun _ => trivial
  have hpi (k) : F.proj (i k) = P.left k := congrArg (fun g : Hom P.glued S' => g k) hi
  have hφi (k) : φ.map (i k) = Y.incl (P.right k) :=
    congrArg (fun g : Hom P.glued Y.total => g k) hi'
  have hr : range i = φ.map ⁻¹' range Y.incl := by
    refine Subset.antisymm (range_subset_iff.2 fun k => ⟨_, (hφi k).symm⟩) ?_
    rintro x ⟨k, hk⟩
    have hx : Y.proj (φ.map x) = f (F.proj x) :=
      congrArg (fun g : Hom F.total S => g x) φ.proj_comp
    obtain ⟨k', ⟨h₁, h₂⟩, -⟩ := hP.existsUnique_point (F.proj x) k ((congrArg Y.proj hk).trans hx)
    exact ⟨k', (hφ.existsUnique_point _ _ hx).unique ⟨(hpi k').trans h₁,
      (hφi k').trans ((congrArg Y.incl h₂).trans hk)⟩ ⟨rfl, rfl⟩⟩
  have hemb : i.IsEmbedding := by
    refine .of_local (.of_comp i.toContinuousMap.continuous (g := fun x => (F.proj x, φ.map x))
      (F.proj.toContinuousMap.continuous.prodMk φ.map.toContinuousMap.continuous) ?_) fun k => ?_
    · exact (congrArg IsEmbedding (funext fun k => Prod.ext (hpi k) (hφi k))).mpr
        ((IsEmbedding.id.prodMap Y.isEmbedding_incl.1).comp .subtypeVal)
    · obtain ⟨W, r, hW, hr, hr'⟩ := Y.exists_retraction (P.right k)
      let i' := F.total.incl (Opens.comap φ.map.toContinuousMap W)
      let a := (φ.map.comp i').lift (U := W) fun x => x.2
      have ha : (Y.total.incl W).comp a = φ.map.comp i' := incl_comp_lift _ _
      obtain ⟨r', ⟨h₁, h₂⟩, -⟩ := hP.existsUnique _ (F.proj.comp i') (r.comp a)
        ((congrArg (Hom.comp · i') φ.proj_comp).symm.trans ((congrArg Y.proj.comp ha).symm.trans
          (congrArg (Hom.comp · a) hr).symm)) fun _ => trivial
      let V := Opens.comap i.toContinuousMap (Opens.comap φ.map.toContinuousMap W)
      let j := P.glued.incl V
      let l := (i.comp j).lift (U := Opens.comap φ.map.toContinuousMap W) fun x => x.2
      have hl : i'.comp l = i.comp j := incl_comp_lift _ _
      have hal : (Y.total.incl W).comp (a.comp l) = Y.incl.comp (P.right.comp j) :=
        (congrArg (Hom.comp · l) ha).trans ((congrArg φ.map.comp hl).trans
          (congrArg (Hom.comp · j) hi'))
      have hj : r'.comp l = j := by
        refine hP.ext ((congrArg (Hom.comp · l) h₁).trans ((congrArg F.proj.comp hl).trans
          (congrArg (Hom.comp · j) hi))) ((congrArg (Hom.comp · l) h₂).trans ?_)
        have hW (t) : Y.incl.comp (P.right.comp j) t ∈ W :=
          (congrArg (· ∈ W) (hφi t.1)).mp t.2
        exact (congrArg r.comp (incl_comp_injective (hal.trans (incl_comp_lift _ hW).symm))).trans
          (hr' _ _ hW)
      refine ⟨V, (hφi k ▸ hW : φ.map (i k) ∈ W), hl ▸ (Supermanifold.isEmbedding_incl _ _).comp
        (.of_comp (g := r') (hj ▸ Supermanifold.isEmbedding_incl _ _))⟩
  let Y' : LineObject S' :=
    { toLineFamily := F
      core := P.glued
      incl := i
      isEmbedding_incl := hemb
      evenDim_core := rfl
      oddDim_core := rfl
      time_eq_zero := by
        rw [hA]
        rintro _ ⟨c, hc, rfl⟩
        have key (g : Hom P.glued Y.total) (hg : g = Y.incl.comp P.right) :
            g.pullback c.domain c.coords.time = 0 := by
          subst hg
          exact (congrArg (P.right.pullback _) (Y.time_eq_zero c hc)).trans (map_zero _)
        exact key _ hi'
      isProperMap_core := by
        rw [hi]
        exact hP.isProperMap Y.isProperMap_core
      plus := Opens.comap φ.map.toContinuousMap Y.plus
      minus := Opens.comap φ.map.toContinuousMap Y.minus
      disjoint_sides := Y.disjoint_sides.preimage _
      compl_core := by
        rw [hr, ← preimage_compl, Y.compl_core]
        rfl
      core_subset_closure := by
        rintro _ ⟨k, rfl⟩
        have hk : φ.map (i k) ∈ range Y.incl := ⟨_, (hφi k).symm⟩
        obtain ⟨c, hc, hx⟩ := Y.exists_chart (φ.map (i k))
        have h := φ.map.toContinuousMap.continuous.continuousAt.eventually
          ((Y.eventually_mem_side_iff hc ⟨_, hk⟩ hx).and (c.domain.2.mem_nhds hx))
        have ht (x) (hx : φ.map x ∈ c.domain) : (c.pullback φ.map).time x = c.time (φ.map x) :=
          ((c.pullback φ.map).time_eq F.proj hx).trans ((evalAt_pullback φ.map c.coords.time
            ⟨x, hx⟩).trans (c.time_eq Y.proj hx).symm)
        have key (ε : ℤˣ) := (F.frequently_time (hA ▸ ⟨c, hc, rfl⟩) (c := c.pullback φ.map) hx
          ε).and_eventually h
        rw [ht _ hx, Y.time_of_mem_core hc hk hx] at key
        refine ⟨mem_closure_iff_frequently.2 ((key (Y.direction ⟨_, hk⟩)).mono fun q hq =>
          hq.2.1.1.2 ?_), mem_closure_iff_frequently.2 ((key (-Y.direction ⟨_, hk⟩)).mono
            fun q hq => hq.2.1.2.2 ?_)⟩
        · have h := hq.1.2
          rwa [ht q hq.2.2, sub_zero] at h
        · have h := hq.1.2
          rw [ht q hq.2.2, sub_zero, Units.val_neg, Int.cast_neg, neg_mul] at h
          exact neg_pos.1 h }
  refine ⟨Y', φ, P.right, hφ, ?_, hi', fun _ => .rfl, fun _ => .rfl⟩
  change IsProductOn f _ ⊤ (F.proj.comp i) P.right
  rwa [hi]

end LineObject

end Supermanifold

end
