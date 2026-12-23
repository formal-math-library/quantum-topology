/-
Wedges of well-pointed spaces and their cohomology.
-/
import Canon.Lemmas.RelativeCohomology.Collapse
import Canon.Lemmas.RelativeCohomology.DisjointUnion
import Canon.Lemmas.RelativeCohomology.Pointed
import Canon.Lemmas.Topology.WellPointed
import Canon.Topology.Homotopy.WellPointed

/-!
# Wedges of well-pointed spaces

The wedge `PointedTopCat.iWedge X` is the coproduct of a family of pointed spaces.  If the
spaces are well-pointed, so is the wedge, and a class of the wedge relative to its base point
is zero as soon as its restrictions to all the summands are zero: the base point may be
thickened to the union `U` of the contracted neighbourhoods, excised, and what is left is the
disjoint union of the spaces relative to these neighbourhoods.

## Main results

* `PointedTopCat.iWedgeIsColimit`: the wedge is the coproduct.
* `PointedTopCat.IsWellPointed.iWedge`.
* `PointedTopCat.eq_zero_of_forall_pointedMap_ι_eq_zero`.
-/

universe u v w

open CategoryTheory Limits unitInterval AlgebraicTopology Topology

namespace PointedTopCat

variable {J : Type u} (X : J → PointedTopCat.{u})

/-- The identification that makes the wedge out of a point and the summands. -/
def WedgeRel (a b : PUnit.{u + 1} ⊕ Σ j, (X j).right) : Prop :=
  a = .inl ⟨⟩ ∧ ∃ j, b = .inr ⟨j, (X j).pt⟩

/-- The points that become the base point of the wedge. -/
def wedgeCollapsed : Set (PUnit.{u + 1} ⊕ Σ j, (X j).right) :=
  Set.range Sum.inl ∪ Sum.inr '' {z | z.2 = (X z.1).pt}

/-- The projection to the wedge. -/
def wedgeProj : C(PUnit.{u + 1} ⊕ Σ j, (X j).right, (iWedge X).right) :=
  ⟨Quot.mk (WedgeRel X), continuous_quot_mk⟩

/-- The projection to the wedge is a quotient map. -/
theorem isQuotientMap_wedgeProj : IsQuotientMap (wedgeProj X) :=
  isQuotientMap_quot_mk

/-- Two points have one image in the wedge exactly when they are equal or both are collapsed. -/
theorem wedgeProj_eq_iff (a b : PUnit.{u + 1} ⊕ Σ j, (X j).right) :
    wedgeProj X a = wedgeProj X b ↔
      a = b ∨ (a ∈ wedgeCollapsed X ∧ b ∈ wedgeCollapsed X) := by
  classical
  have hpt : ∀ a ∈ wedgeCollapsed X, wedgeProj X a = wedgeProj X (.inl ⟨⟩) := by
    rintro a (⟨⟨⟩, rfl⟩ | ⟨⟨j, x⟩, hx, rfl⟩)
    · rfl
    · obtain rfl : x = (X j).pt := hx
      exact (Quot.sound ⟨rfl, j, rfl⟩).symm
  refine ⟨fun h => ?_, ?_⟩
  · let N : PUnit.{u + 1} ⊕ (Σ j, (X j).right) → Option (PUnit.{u + 1} ⊕ Σ j, (X j).right) :=
      fun a => if a ∈ wedgeCollapsed X then none else some a
    have hN : ∀ a b, WedgeRel X a b → N a = N b := by
      rintro _ _ ⟨rfl, j, rfl⟩
      have h1 : (.inr ⟨j, (X j).pt⟩ : PUnit.{u + 1} ⊕ Σ j, (X j).right) ∈ wedgeCollapsed X :=
        Or.inr ⟨_, rfl, rfl⟩
      simp only [N, if_pos h1, if_pos (show _ ∈ wedgeCollapsed X from Or.inl ⟨⟨⟩, rfl⟩)]
    have h1 : N a = N b := congrArg (Quot.lift N hN) h
    by_cases ha : a ∈ wedgeCollapsed X <;> by_cases hb : b ∈ wedgeCollapsed X <;>
      simp [N, ha, hb] at h1 ⊢
    exact h1
  · rintro (rfl | ⟨ha, hb⟩)
    · rfl
    · rw [hpt a ha, hpt b hb]

/-- A point of the source gives the base point of the wedge exactly when it is collapsed. -/
theorem wedgeProj_eq_pt_iff (a : PUnit.{u + 1} ⊕ Σ j, (X j).right) :
    wedgeProj X a = (iWedge X).pt ↔ a ∈ wedgeCollapsed X := by
  rw [show (iWedge X).pt = wedgeProj X (.inl ⟨⟩) from rfl, wedgeProj_eq_iff]
  exact ⟨fun h => h.elim (fun e => e ▸ Or.inl ⟨⟨⟩, rfl⟩) And.left,
    fun h => Or.inr ⟨h, Or.inl ⟨⟨⟩, rfl⟩⟩⟩

/-- The disjoint union of the summands, mapped to the wedge. -/
def sigmaToWedge : C(Σ j, (X j).right, (iWedge X).right) :=
  (wedgeProj X).comp ⟨Sum.inr, continuous_inr⟩

/-- The wedge, as a cofan. -/
def iWedgeCofan : Cofan X :=
  Cofan.mk (iWedge X) (iWedge.ι X)

/-- The map of the point and the summands given by a cofan of the family. -/
def cofanElim (s : Cofan X) : C(PUnit.{u + 1} ⊕ Σ j, (X j).right, s.pt.right) :=
  ⟨Sum.elim (fun _ => s.pt.pt) fun z => (s.inj z.1).right.hom z.2,
    continuous_sum_dom.2
      ⟨continuous_const, continuous_sigma fun j => (s.inj j).right.hom.continuous⟩⟩

/-- The wedge is the coproduct of pointed spaces. -/
def iWedgeIsColimit : IsColimit (iWedgeCofan X) :=
  Cofan.IsColimit.mk _
    (fun s => Under.homMk
      (TopCat.ofHom ⟨Quot.lift (cofanElim X s)
          (by
            rintro _ _ ⟨rfl, j, rfl⟩
            exact (ConcreteCategory.congr_hom (Under.w (s.inj j)) PUnit.unit).symm),
        continuous_quot_lift _ (cofanElim X s).continuous⟩)
      (by ext ⟨⟩; rfl))
    (fun s j => by ext x; rfl)
    (fun s m hm => by
      ext z
      induction z using Quot.ind with
      | mk a =>
        rcases a with ⟨⟨⟩⟩ | ⟨j, x⟩
        · exact ConcreteCategory.congr_hom (Under.w m) PUnit.unit
        · exact congrArg (fun f : X j ⟶ s.pt => f.right.hom x) (hm j))

/-- The inclusion of a summand sends the base point to the base point. -/
theorem iWedge_ι_pt (j : J) : (iWedge.ι X j).right.hom (X j).pt = (iWedge X).pt :=
  (wedgeProj_eq_pt_iff X _).2 (Or.inr ⟨_, rfl, rfl⟩)

variable {X}

/-- **A wedge of well-pointed spaces is well-pointed**, by a deformation that restricts to the
given ones on the summands. -/
theorem exists_iWedge_deformation (hX : ∀ j, (X j).IsWellPointed) :
    ∃ (U : Set (iWedge X).right) (K : C(I × (iWedge X).right, (iWedge X).right)),
      IsClosed ({(iWedge X).pt} : Set (iWedge X).right) ∧
      IsOpen U ∧ (iWedge X).pt ∈ U ∧ (∀ z, K (0, z) = z) ∧
      (∀ t, K (t, (iWedge X).pt) = (iWedge X).pt) ∧ (∀ t, ∀ z ∈ U, K (t, z) ∈ U) ∧
      (∀ z ∈ U, K (1, z) = (iWedge X).pt) ∧
      ∀ j, ∃ h : C(I × (X j).right, (X j).right), (∀ x, h (0, x) = x) ∧
        (∀ t, h (t, (X j).pt) = (X j).pt) ∧
        (∀ t, ∀ x, sigmaToWedge X ⟨j, x⟩ ∈ U → sigmaToWedge X ⟨j, h (t, x)⟩ ∈ U) ∧
        ∀ x, sigmaToWedge X ⟨j, x⟩ ∈ U → h (1, x) = (X j).pt := by
  choose hcl V h hVo hV h0 hpt hVV h1 using hX
  let T : Set (PUnit.{u + 1} ⊕ Σ j, (X j).right) :=
    Set.range Sum.inl ∪ Sum.inr '' {z | z.2 ∈ V z.1}
  have hsub : wedgeCollapsed X ⊆ T := by
    rintro a (ha | ⟨z, hz, rfl⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨z, by rw [Set.mem_ofPred_eq, show z.2 = _ from hz]; exact hV z.1, rfl⟩
  have hpre : wedgeProj X ⁻¹' (wedgeProj X '' T) = T := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro a ⟨b, hb, hba⟩
    rcases (wedgeProj_eq_iff X b a).1 hba with rfl | ⟨-, ha⟩
    · exact hb
    · exact hsub ha
  have hmem : ∀ j x, sigmaToWedge X ⟨j, x⟩ ∈ wedgeProj X '' T ↔ x ∈ V j := fun j x => by
    change .inr ⟨j, x⟩ ∈ wedgeProj X ⁻¹' (wedgeProj X '' T) ↔ _
    rw [hpre]
    refine ⟨?_, fun hx => Or.inr ⟨_, hx, rfl⟩⟩
    rintro (⟨_, hc⟩ | ⟨_, hx, hc⟩)
    · cases hc
    · cases hc
      exact hx
  -- the deformation, as a map to the paths of the wedge
  let F : C(PUnit.{u + 1} ⊕ Σ j, (X j).right, C(I, (iWedge X).right)) :=
    ⟨Sum.elim (fun _ => ContinuousMap.const I (iWedge X).pt) fun z =>
        ((sigmaToWedge X).comp ((ContinuousMap.sigmaMk z.1).comp
          ((h z.1).comp ContinuousMap.prodSwap))).curry z.2,
      continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun j =>
        ((sigmaToWedge X).comp ((ContinuousMap.sigmaMk j).comp
          ((h j).comp ContinuousMap.prodSwap))).curry.continuous⟩⟩
  have hF : ∀ a b, WedgeRel X a b → F a = F b := by
    rintro _ _ ⟨rfl, j, rfl⟩
    refine ContinuousMap.ext fun t => ?_
    change (iWedge X).pt = sigmaToWedge X ⟨j, h j (t, (X j).pt)⟩
    rw [hpt]
    exact Quot.sound ⟨rfl, j, rfl⟩
  let K₀ : C((iWedge X).right, C(I, (iWedge X).right)) :=
    ⟨Quot.lift F hF, continuous_quot_lift _ F.continuous⟩
  refine ⟨wedgeProj X '' T, K₀.uncurry.comp ContinuousMap.prodSwap, ?_, ?_,
    ⟨_, Or.inl ⟨⟨⟩, rfl⟩, rfl⟩, fun z => ?_, fun t => rfl, fun t z hz => ?_, fun z hz => ?_,
    fun j => ⟨h j, h0 j, hpt j, fun t x hx => (hmem j _).2 (hVV j t x ((hmem j x).1 hx)),
      fun x hx => h1 j x ((hmem j x).1 hx)⟩⟩
  · refine (isQuotientMap_wedgeProj X).isClosed_preimage.1 ?_
    rw [show wedgeProj X ⁻¹' {(iWedge X).pt} = wedgeCollapsed X from
      Set.ext fun a => wedgeProj_eq_pt_iff X a]
    exact isClosed_range_inl.union
      (IsClosedEmbedding.inr.isClosedMap _ (isClosed_sigma_iff.2 fun j => hcl j))
  · refine (isQuotientMap_wedgeProj X).isOpen_preimage.1 ?_
    rw [hpre]
    exact isOpen_range_inl.union (isOpenMap_inr _ (isOpen_sigma_iff.2 fun j => hVo j))
  · induction z using Quot.ind with
    | mk a =>
      rcases a with ⟨⟨⟩⟩ | ⟨j, x⟩
      · rfl
      · exact congrArg (fun y => sigmaToWedge X ⟨j, y⟩) (h0 j x)
  · obtain ⟨a, ⟨⟨⟩, rfl⟩ | ⟨⟨j, x⟩, hx, rfl⟩, rfl⟩ := hz
    · exact ⟨_, Or.inl ⟨⟨⟩, rfl⟩, rfl⟩
    · exact (hmem j _).2 (hVV j t x hx)
  · obtain ⟨a, ⟨⟨⟩, rfl⟩ | ⟨⟨j, x⟩, hx, rfl⟩, rfl⟩ := hz
    · rfl
    · change sigmaToWedge X ⟨j, h j (1, x)⟩ = _
      rw [h1 j x hx]
      exact (Quot.sound ⟨rfl, j, rfl⟩).symm

/-- A wedge of well-pointed spaces is well-pointed. -/
theorem IsWellPointed.iWedge (hX : ∀ j, (X j).IsWellPointed) : (iWedge X).IsWellPointed := by
  obtain ⟨U, K, hcl, hU, hpt, h0, hb, hUU, h1, -⟩ := exists_iWedge_deformation hX
  exact ⟨hcl, U, K, hU, hpt, h0, hb, hUU, h1⟩

/-- A contracted neighbourhood of the base point does not change the relative cohomology. -/
theorem bijective_map_id_of_deformation (R : Type w) [CommRing R] {Z : Type u}
    [TopologicalSpace Z] (A : Type v) [AddCommGroup A] [Module R A] {z₀ : Z} {U : Set Z}
    (hz₀ : z₀ ∈ U) (K : C(I × Z, Z)) (h0 : ∀ z, K (0, z) = z) (hb : ∀ t, K (t, z₀) = z₀)
    (hUU : ∀ t, ∀ z ∈ U, K (t, z) ∈ U) (h1 : ∀ z ∈ U, K (1, z) = z₀) (n : ℕ) :
    Function.Bijective (relativeCohomology.map R A n (ContinuousMap.id Z)
      (Set.mapsTo_singleton.2 hz₀ : Set.MapsTo (ContinuousMap.id Z) {z₀} U)) := by
  let g : C(Z, Z) := K.comp ((ContinuousMap.const Z (1 : I)).prodMk (ContinuousMap.id Z))
  have hrev : ∀ S : Set Z, (∀ t, ∀ z ∈ S, K (t, z) ∈ S) →
      ContinuousMap.HomotopicOfPairs g (ContinuousMap.id Z) S S := fun S hS =>
    ContinuousMap.homotopicOfPairs_of_map (⟨fun p => K (σ p.1, p.2), by fun_prop⟩ : C(I × Z, Z))
      (fun z => by simp [g]) (fun z => by simp [h0]) fun t z hz => hS (σ t) z hz
  refine relativeCohomology.bijective_map_of_homotopyEquiv R A n _ g _
    (fun z hz => h1 z hz) ?_ ?_
  · rw [ContinuousMap.comp_id]
    exact hrev _ fun t z hz => by
      rw [Set.mem_singleton_iff] at hz ⊢
      rw [hz, hb]
  · rw [ContinuousMap.id_comp]
    exact hrev _ hUU

/-- **Classes of a wedge.**  A class of a wedge of well-pointed spaces relative to the base point
whose restrictions to all the summands are zero is zero. -/
theorem eq_zero_of_forall_pointedMap_ι_eq_zero (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (hX : ∀ j, (X j).IsWellPointed) {n : ℕ}
    {c : relativeCohomology R (PointedTopCat.iWedge X).right A {(iWedge X).pt} n}
    (hc : ∀ j, relativeCohomology.pointedMap R A n (iWedge.ι X j).right.hom (iWedge_ι_pt X j)
      c = 0) :
    c = 0 := by
  obtain ⟨U, K, hcl, hU, hpt, h0, hb, hUU, h1, hloc⟩ := exists_iWedge_deformation hX
  obtain ⟨c', rfl⟩ := (bijective_map_id_of_deformation R A hpt K h0 hb hUU h1 n).2 c
  suffices c' = 0 by rw [this, map_zero]
  -- excision of the base point
  have hC : ({(iWedge X).pt} : Set (iWedge X).right) ⊆ interior U := by
    rw [hU.interior_eq]
    exact Set.singleton_subset_iff.2 hpt
  have hhomeo : IsHomeomorph (Set.restrictPreimage {(iWedge X).pt}ᶜ (sigmaToWedge X)) := by
    refine ⟨(sigmaToWedge X).continuous.restrictPreimage, ?_, fun z z' hzz => ?_, fun z => ?_⟩
    · intro O hO
      obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
      have hC' : IsOpen (sigmaToWedge X ⁻¹' {(iWedge X).pt}ᶜ) :=
        hcl.isOpen_compl.preimage (sigmaToWedge X).continuous
      refine isOpen_induced_iff.2
        ⟨sigmaToWedge X '' (O' ∩ sigmaToWedge X ⁻¹' {(iWedge X).pt}ᶜ), ?_, ?_⟩
      · refine (isQuotientMap_wedgeProj X).isOpen_preimage.1 ?_
        have he : wedgeProj X ⁻¹' (sigmaToWedge X '' (O' ∩ sigmaToWedge X ⁻¹' {(iWedge X).pt}ᶜ)) =
            Sum.inr '' (O' ∩ sigmaToWedge X ⁻¹' {(iWedge X).pt}ᶜ) := by
          refine Set.Subset.antisymm ?_ (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩)
          rintro a ⟨z, hz, hza⟩
          rcases (wedgeProj_eq_iff X (.inr z) a).1 hza with rfl | ⟨hz', -⟩
          · exact ⟨z, hz, rfl⟩
          · exact absurd ((wedgeProj_eq_pt_iff X _).2 hz') hz.2
        rw [he]
        exact isOpenMap_inr _ (hO'.inter hC')
      · ext ⟨w, hw⟩
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff]
        constructor
        · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
          exact ⟨⟨z, hz'⟩, hz, rfl⟩
        · rintro ⟨⟨z, hz'⟩, hz, hzw⟩
          exact ⟨z, ⟨hz, hz'⟩, congrArg Subtype.val hzw⟩
    · rcases (wedgeProj_eq_iff X _ _).1 (congrArg Subtype.val hzz) with he | ⟨hz', -⟩
      · exact Subtype.ext (Sum.inr_injective he)
      · exact absurd ((wedgeProj_eq_pt_iff X _).2 hz') z.2
    · obtain ⟨⟨⟨⟩⟩ | z', hz'⟩ := (isQuotientMap_wedgeProj X).surjective z.1
      · exact absurd hz'.symm z.2
      · exact ⟨⟨z', fun h => z.2 (hz'.symm.trans h)⟩, Subtype.ext hz'⟩
  refine (relativeCohomology.bijective_map_of_isHomeomorph_restrictPreimage R A (sigmaToWedge X)
    hcl hC hhomeo n (Set.mapsTo_preimage _ _)).1 ?_
  rw [map_zero]
  refine relativeCohomology.eq_zero_of_forall_map_sigmaMk_eq_zero fun j => ?_
  obtain ⟨h, g0, gb, gUU, g1⟩ := hloc j
  have hmem : sigmaToWedge X ⟨j, (X j).pt⟩ ∈ U := by
    rw [show sigmaToWedge X ⟨j, (X j).pt⟩ = (iWedge X).pt from
      (wedgeProj_eq_pt_iff X _).2 (Or.inr ⟨_, rfl, rfl⟩)]
    exact hpt
  refine (bijective_map_id_of_deformation R A (Z := (X j).right)
    (U := {x : (X j).right | sigmaToWedge X ⟨j, x⟩ ∈ U}) hmem h g0 gb gUU g1 n).1 ?_
  rw [map_zero]
  refine Eq.trans ?_ (hc j)
  have hcomp : Set.MapsTo ((sigmaToWedge X).comp (ContinuousMap.sigmaMk j))
      {x | sigmaToWedge X ⟨j, x⟩ ∈ U} U := fun _ hx => hx
  have hcomp₁ : Set.MapsTo
      (((sigmaToWedge X).comp (ContinuousMap.sigmaMk j)).comp (ContinuousMap.id (X j).right))
      {(X j).pt} U := Set.mapsTo_singleton.2 hmem
  have hcomp₂ : Set.MapsTo
      ((ContinuousMap.id (PointedTopCat.iWedge X).right).comp (iWedge.ι X j).right.hom)
      {(X j).pt} U := Set.mapsTo_singleton.2 hmem
  refine ((congrArg _ (relativeCohomology.map_map R A n (sigmaToWedge X) (ContinuousMap.sigmaMk j)
      _ _ c' hcomp)).trans
    (relativeCohomology.map_map R A n _ _ hcomp _ c' hcomp₁)).trans ?_
  exact (relativeCohomology.map_map R A n _ (iWedge.ι X j).right.hom _ _ c' hcomp₂).symm

end PointedTopCat
