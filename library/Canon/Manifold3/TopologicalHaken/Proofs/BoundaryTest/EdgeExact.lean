/-
Exactness of mod 2 edge cocycles and the homomorphisms of the fundamental groups to two elements.
-/
import Canon.Lemmas.Covering.KernelCover
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.SegmentClass
import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCover
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face

/-!
# Exact edge cocycles and double covers

The edge cocycles mod 2 of a finite complex are the differences of functions on the vertices when
the components of its space are simply connected: the double cover of a cocycle then has a
section. Conversely, when they are, every homomorphism of the fundamental group of a component to
the group of two elements is trivial: the covering of its kernel has a section, put together
from the lifts of the faces.

## Main definitions

* `NormalSurfaces.Haken.HasExactCocycles`: every edge cocycle mod 2 is a coboundary.

## Main results

* `NormalSurfaces.Haken.hasExactCocycles_of_simplyConnected`.
* `NormalSurfaces.Haken.HasExactCocycles.hom_eq_one`.
-/

open Set Topology Geometry Canon

namespace NormalSurfaces.Haken

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

/-- Every edge cocycle mod 2 of a complex is the difference of a function on the vertices. -/
def HasExactCocycles (K : SimplicialComplex ℝ E) : Prop :=
  ∀ c, IsEdgeCocycle K c →
    ∃ φ : E → ZMod 2, ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, c x y = φ x + φ y

/-- Over simply connected components the double cover of a cocycle has a section, so the cocycle
is exact. -/
theorem hasExactCocycles_of_simplyConnected (hK : K.faces.Finite)
    [LocallyPathConnectedSpace K.space]
    (hsc : ∀ x : K.space, SimplyConnectedSpace (connectedComponent x)) :
    HasExactCocycles K := by
  classical
  intro c hc
  let V : Finset E := hK.toFinset.biUnion id
  have hV : ∀ s ∈ K.faces, s ⊆ V := fun s hs =>
    Finset.subset_biUnion_of_mem id (hK.mem_toFinset.2 hs)
  let p : (DoubleCover.complex V hc hV).space → K.space :=
    (DoubleCover.mapsTo_fst hc hV).restrict Prod.fst _ _
  have cov : IsCoveringMap p := DoubleCover.isCoveringMap_restrict hc hV hK
  have hsurj : ∀ x : K.space, ∃ e, p e = x := fun x => by
    obtain ⟨z, hz, hzx⟩ := (DoubleCover.image_fst hc hV).symm.subset x.2
    exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  let U : ConnectedComponents K.space → Set K.space := fun q => ConnectedComponents.mk ⁻¹' {q}
  have hU : ∀ q, ∃ F : C(U q, (DoubleCover.complex V hc hV).space),
      ∀ x : U q, p (F x) = x.1 := by
    intro q
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    have hUx : U x = connectedComponent x := connectedComponents_preimage_singleton
    have := hsc x
    obtain ⟨e, he⟩ := hsurj x
    have hx : x ∈ U x := rfl
    have : SimplyConnectedSpace (U x) := by rwa [hUx]
    have : LocallyPathConnectedSpace (U x) := by
      rw [hUx]
      exact isOpen_connectedComponent.locallyPathConnectedSpace
    obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U x, K.space)) ⟨x, hx⟩ e he
    exact ⟨F, fun y => congrFun hF y⟩
  choose F hF using hU
  let σ : C(K.space, (DoubleCover.complex V hc hV).space) := ContinuousMap.liftCover U F
    (fun i j x hxi hxj => by
      obtain rfl : i = j := (mem_singleton_iff.1 hxi).symm.trans (mem_singleton_iff.1 hxj)
      rfl)
    fun x => ⟨ConnectedComponents.mk x, by
      have hUx : U x = connectedComponent x := connectedComponents_preimage_singleton
      exact hUx ▸ isOpen_connectedComponent.mem_nhds mem_connectedComponent⟩
  have hσ : ∀ x, p (σ x) = x := fun x => by
    have hx : x ∈ U x := rfl
    rw [show σ x = F x ⟨x, hx⟩ from ContinuousMap.liftCover_coe (⟨x, hx⟩ : U x)]
    exact hF _ ⟨x, hx⟩
  let σ' : E → E × (V × ZMod 2 → ℝ) := fun x =>
    if hx : x ∈ K.space then (σ ⟨x, hx⟩).1 else (x, 0)
  have hσ' : ∀ x (hx : x ∈ K.space), σ' x = (σ ⟨x, hx⟩).1 := fun x hx => dif_pos hx
  have hcont : ContinuousOn σ' K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp σ.continuous).congr fun x => (hσ' x.1 x.2).symm
  obtain ⟨φ, hφ⟩ := DoubleCover.exists_coboundary_of_section hc hV hK hcont
    (fun x hx => by rw [hσ' x hx]; exact (σ _).2)
    fun x hx => by rw [hσ' x hx]; exact congrArg Subtype.val (hσ ⟨x, hx⟩)
  exact ⟨φ, fun s hs => hφ s hs (K.convexHull_subset_space hs)⟩

omit [FiniteDimensional ℝ E] in
/-- In a set that holds each face it meets, the lifts of the faces from points over the vertices
that fit along the edges make a section. -/
theorem exists_section_of_edgeLifts (hK : K.faces.Finite) {D : Set E} (hDK : D ⊆ K.space)
    (hD : ∀ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ D).Nonempty → convexHull ℝ (s : Set E) ⊆ D)
    {X : Type*} [TopologicalSpace X] {p : X → D} (hp : IsCoveringMap p)
    (e : ∀ v : D, p ⁻¹' {v})
    (he : ∀ s ∈ K.faces, ∀ (hs : convexHull ℝ (s : Set E) ⊆ D) (u v : E) (hu : u ∈ s) (hv : v ∈ s),
      hp.monodromy (Knottedness.segmentClass
        (((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hu)
          (subset_convexHull ℝ _ hv)).trans hs)) (e _) = e _) :
    ∃ σ : C(D, X), ∀ x, p (σ x) = x := by
  classical
  let ι := {s : Finset E // s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ D}
  have : Finite ι := (hK.subset fun s hs => hs.1).to_subtype
  let H : ι → Set D := fun s => Subtype.val ⁻¹' convexHull ℝ (s.1 : Set E)
  have hlift : ∀ s : ι, ∃ F : C(H s, X), (∀ x : H s, p (F x) = x.1) ∧
      ∀ v (hv : v ∈ s.1), F ⟨⟨v, s.2.2 (subset_convexHull ℝ _ hv)⟩, subset_convexHull ℝ _ hv⟩ =
        (e ⟨v, s.2.2 (subset_convexHull ℝ _ hv)⟩).1 := by
    rintro ⟨s, hs, hsD⟩
    obtain ⟨u, hu⟩ := K.nonempty_of_mem_faces hs
    have hconv := convex_convexHull ℝ (s : Set E)
    have hne : (convexHull ℝ (s : Set E)).Nonempty := ⟨u, subset_convexHull ℝ _ hu⟩
    have := hconv.contractibleSpace hne
    have := hconv.locallyPathConnectedSpace
    obtain ⟨F, ⟨hFu, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      (⟨inclusion hsD, continuous_inclusion hsD⟩ : C(convexHull ℝ (s : Set E), D))
      ⟨u, subset_convexHull ℝ _ hu⟩ (e ⟨u, hsD (subset_convexHull ℝ _ hu)⟩).1 (e _).2
    refine ⟨F.comp ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩, fun x => congrFun hF _, fun v hv => ?_⟩
    have hseg := hconv.segment_subset (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv)
    let ey : p ⁻¹' {⟨v, hsD (subset_convexHull ℝ _ hv)⟩} :=
      ⟨F ⟨v, subset_convexHull ℝ _ hv⟩, congrFun hF _⟩
    have key : hp.monodromy (Knottedness.segmentClass (hseg.trans hsD)) (e _) = ey := by
      refine hp.monodromy_eq_of_map_eq ((((Path.Homotopic.Quotient.mk
        (Knottedness.segmentPath hseg)).map F).cast hFu.symm rfl)) ?_
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
      exact congrFun hF _
    exact congrArg Subtype.val (key.symm.trans (he s hs hsD u v hu hv))
  choose F hF hFe using hlift
  have hagree : ∀ (s t : ι) (x : D) (hxs : x ∈ H s) (hxt : x ∈ H t),
      F s ⟨x, hxs⟩ = F t ⟨x, hxt⟩ := by
    intro s t x hxs hxt
    have hsub := K.inter_subset_convexHull s.2.1 t.2.1 ⟨hxs, hxt⟩
    obtain ⟨v, hv⟩ : ((s.1 : Set E) ∩ t.1).Nonempty := convexHull_nonempty_iff.1 ⟨x, hsub⟩
    let C := convexHull ℝ ((s.1 : Set E) ∩ t.1)
    have hCs : C ⊆ convexHull ℝ (s.1 : Set E) := convexHull_mono inter_subset_left
    have hCt : C ⊆ convexHull ℝ (t.1 : Set E) := convexHull_mono inter_subset_right
    have : PreconnectedSpace C :=
      Subtype.preconnectedSpace (convex_convexHull ℝ _).isPreconnected
    let gs : C(C, H s) := ⟨fun y => ⟨⟨y, s.2.2 (hCs y.2)⟩, hCs y.2⟩, by fun_prop⟩
    let gt : C(C, H t) := ⟨fun y => ⟨⟨y, s.2.2 (hCs y.2)⟩, hCt y.2⟩, by fun_prop⟩
    have := hp.eq_of_comp_eq ((F s).comp gs).continuous ((F t).comp gt).continuous
      (funext fun y => (hF s (gs y)).trans (hF t (gt y)).symm) ⟨v, subset_convexHull ℝ _ hv⟩
      ((hFe s v hv.1).trans (hFe t v hv.2).symm)
    exact congrFun this ⟨x, hsub⟩
  have hcover : ⋃ s, H s = univ := eq_univ_of_forall fun x => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hDK x.2)
    exact mem_iUnion.2 ⟨⟨s, hs, hD s hs ⟨x.1, hxs, x.2⟩⟩, hxs⟩
  let σ : D → X := Set.liftCover H (fun s => F s) hagree hcover
  refine ⟨⟨σ, (locallyFinite_of_finite H).continuous hcover
    (fun s => (Set.Finite.isClosed_convexHull (𝕜 := ℝ) s.1.finite_toSet).preimage
      continuous_subtype_val)
    fun s => continuousOn_iff_continuous_domRestrict.2 ((F s).continuous.congr fun x =>
      (Set.liftCover_coe (S := H) (f := fun s => F s) (hf := hagree) (hS := hcover) x).symm)⟩,
    fun x => ?_⟩
  obtain ⟨s, hs⟩ := mem_iUnion.1 (hcover.symm.subset (mem_univ x))
  show p (σ x) = x
  rw [show σ x = F s ⟨x, hs⟩ from Set.liftCover_coe (⟨x, hs⟩ : H s)]
  exact hF s ⟨x, hs⟩

omit [FiniteDimensional ℝ E] in
/-- **Exact cocycles kill the homomorphisms to two elements** on a part of the space that holds
each face it meets. -/
theorem HasExactCocycles.hom_eq_one (hex : HasExactCocycles K) (hK : K.faces.Finite) {D : Set E}
    (hDK : D ⊆ K.space)
    (hD : ∀ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ D).Nonempty → convexHull ℝ (s : Set E) ⊆ D)
    [PathConnectedSpace D] [LocallyPathConnectedSpace D] (hsl : SemilocallySimplyConnected D)
    (x₀ : D) (φ : FundamentalGroup D x₀ →* Multiplicative (ZMod 2)) : φ = 1 := by
  classical
  by_contra hne
  obtain ⟨X, _, p, hp, y, hy, hX, hker, -⟩ :=
    exists_isCoveringMap_range_mapOfEq_eq_ker hsl φ
  subst hy
  let y₀ : p ⁻¹' {p y} := ⟨y, rfl⟩
  have hstab : ∀ γ : FundamentalGroup D (p y), hp.monodromy γ y₀ = y₀ ↔ φ γ = 1 := fun γ => by
    rw [← hp.mem_range_mapOfEq_iff, ← MonoidHom.mem_ker, ← hker]
  have hlift : ∀ i : ZMod 2, ∃ γ, φ γ = Multiplicative.ofAdd i := by
    obtain ⟨γ, hγ⟩ : ∃ γ, φ γ ≠ 1 := by
      by_contra! h
      exact hne (MonoidHom.ext h)
    have h2 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    intro i
    rcases h2 i with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · exact ⟨γ, ((h2 (φ γ).toAdd).resolve_left fun h => hγ (toAdd_eq_zero.1 h) :)⟩
  choose h hh using hlift
  let c : E → E → ZMod 2 := fun u v => if hs : segment ℝ u v ⊆ D then
    (φ (Knottedness.basedLoop (p y) (Knottedness.segmentClass hs))).toAdd else 0
  have hc : IsEdgeCocycle K c := by
    intro s hs u hu v hv w hw
    have hconv := convex_convexHull ℝ (s : Set E)
    have hu' := subset_convexHull ℝ _ (Finset.mem_coe.2 hu)
    have hv' := subset_convexHull ℝ _ (Finset.mem_coe.2 hv)
    have hw' := subset_convexHull ℝ _ (Finset.mem_coe.2 hw)
    by_cases hsD : convexHull ℝ (s : Set E) ⊆ D
    · simp only [c, dif_pos ((hconv.segment_subset hu' hv').trans hsD),
        dif_pos ((hconv.segment_subset hv' hw').trans hsD),
        dif_pos ((hconv.segment_subset hu' hw').trans hsD),
        ← Knottedness.segmentClass_trans hconv hsD hu' hv' hw', Knottedness.basedLoop_trans,
        map_mul, toAdd_mul]
      exact add_comm _ _
    · have hno : ∀ a b, a ∈ convexHull ℝ (s : Set E) → ¬ segment ℝ a b ⊆ D := fun a b ha hab =>
        hsD (hD s hs ⟨a, ha, hab (left_mem_segment ℝ a b)⟩)
      simp [c, hno _ _ hu', hno _ _ hv']
  obtain ⟨f, hf⟩ := hex c hc
  let e : ∀ v : D, p ⁻¹' {v} := fun v => hp.monodromy
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (p y) v))
    (hp.monodromy (h (f v.1)) y₀)
  obtain ⟨σ, hσ⟩ := exists_section_of_edgeLifts hK hDK hD hp e fun s hs hsD u v hu hv => by
    have hseg := ((convex_convexHull ℝ (s : Set E)).segment_subset (subset_convexHull ℝ _ hu)
      (subset_convexHull ℝ _ hv)).trans hsD
    set q := Knottedness.segmentClass hseg
    set g := Path.Homotopic.Quotient.mk
      (PathConnectedSpace.somePath (p y) (⟨v, hseg (right_mem_segment ℝ u v)⟩ : D))
    have hc' : (φ (Knottedness.basedLoop (p y) q)).toAdd = f u + f v := by
      rw [← hf s hs u hu v hv]
      simp only [c, dif_pos hseg]
      rfl
    have key : hp.monodromyPerm (p y) (Knottedness.basedLoop (p y) q * h (f u)) y₀ =
        hp.monodromyPerm (p y) (h (f v)) y₀ := by
      rw [← Equiv.eq_symm_apply, ← Equiv.Perm.inv_def, ← map_inv, ← Equiv.Perm.mul_apply,
        ← map_mul, eq_comm]
      refine (hstab _).2 (Multiplicative.toAdd.injective ?_)
      simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, hh, toAdd_ofAdd, toAdd_one, hc']
      have : ∀ a b : ZMod 2, -(a + b + a) + b = 0 := by decide
      exact this _ _
    rw [map_mul, Equiv.Perm.mul_apply, hp.coe_monodromyPerm, hp.coe_monodromyPerm,
      Knottedness.basedLoop] at key
    simp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
      hp.monodromy_trans_apply] at key
    refine ((hp.monodromy_bijective g.symm).1 ?_)
    rw [← hp.monodromy_trans_apply g g.symm, Path.Homotopic.Quotient.trans_symm,
      hp.monodromy_refl]
    exact key
  refine hne (MonoidHom.ext fun γ => ?_)
  have hfix : ∀ γ, hp.monodromy γ (⟨σ (p y), hσ _⟩ : p ⁻¹' {p y}) = ⟨σ (p y), hσ _⟩ := fun γ => by
    induction γ using Path.Homotopic.Quotient.ind with
    | mk δ =>
      refine hp.monodromy_eq_of_map_eq ((Path.Homotopic.Quotient.mk δ).map σ) ?_
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hσ (δ t)))
  obtain ⟨(g : FundamentalGroup D (p y)), hg⟩ :=
    hp.monodromy_surjective_of_pathConnected y₀ ⟨σ (p y), hσ _⟩
  have hg' : hp.monodromy g y₀ = ⟨σ (p y), hσ _⟩ := hg
  have := (hstab (g⁻¹ * γ * g)).1 (by
    show hp.monodromyPerm (p y) (g⁻¹ * γ * g) y₀ = y₀
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq, hp.coe_monodromyPerm, hp.coe_monodromyPerm, hg', hfix])
  rw [map_mul, map_mul, map_inv] at this
  rwa [MonoidHom.one_apply, ← mul_right_inj (φ g)⁻¹, mul_one, ← mul_left_inj (φ g), inv_mul_cancel]

end NormalSurfaces.Haken
