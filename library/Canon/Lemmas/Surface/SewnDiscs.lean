/-
The genus of a surface with boundary is the genus of the closed surface with discs sewn in.
-/
import Canon.Lemmas.FurtherTheory.SurfaceGenusUnique
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Topology.RadialExtension

/-!
# Sewing discs into a surface

The genus of a surface with boundary is defined in the literature as the genus of the closed
surface that one gets by sewing in a disc along each boundary circle.  In the library a surface of
genus `g` is the closed surface of genus `g` less the interiors of some disjoint discs
(`Surface.HasGenus`).  The two definitions agree.

## Main definition

* `Surface.SewnDiscs b`: the surface with discs sewn in along its boundary circles.

## Main results

* `Surface.hasGenus_iff_sewnDiscs`: a compact surface has genus `g` exactly when the surface with
  discs sewn in is the closed surface of genus `g`.
* `Surface.genus_eq_of_sewnDiscs`: the same for the function `Surface.genus`.
-/

open Set Metric Topology
open Canon.Skein (ClosedSurface BorderedSurface)
open FurtherTheory.SurfaceGenus
open scoped Manifold

noncomputable section

namespace Surface

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {k : ℕ}

/-- The closed surface that one gets from a surface `S` by sewing in a disc along each boundary
circle.  The boundary of `S` is a disjoint union of `k` circles, by the homeomorphism `b`, and the
point `z` of the unit circle of the `i`-th disc is glued to the point `b (i, z)` of `S`.

See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.3.5. -/
def SewnDiscs (b : Fin k × sphere (0 : ℂ) 1 ≃ₜ (𝓡∂ 2).boundary S) : Type u :=
  Quot fun x y : S ⊕ Fin k × closedBall (0 : ℂ) 1 => ∃ (i : Fin k) (z : sphere (0 : ℂ) 1),
    x = .inl (b (i, z)) ∧ y = .inr (i, inclusion sphere_subset_closedBall z)

namespace SewnDiscs

variable (b : Fin k × sphere (0 : ℂ) 1 ≃ₜ (𝓡∂ 2).boundary S)

instance : TopologicalSpace (SewnDiscs b) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The map of the surface into the surface with discs sewn in. -/
def ofSurface (x : S) : SewnDiscs b := Quot.mk _ (.inl x)

/-- The map of the discs into the surface with discs sewn in. -/
def ofDisc (p : Fin k × closedBall (0 : ℂ) 1) : SewnDiscs b := Quot.mk _ (.inr p)

theorem continuous_ofSurface : Continuous (ofSurface b) :=
  continuous_quot_mk.comp continuous_inl

theorem continuous_ofDisc : Continuous (ofDisc b) :=
  continuous_quot_mk.comp continuous_inr

/-- The rims of the discs are glued to the boundary circles. -/
theorem ofDisc_eq {p : Fin k × closedBall (0 : ℂ) 1} (hp : (p.2 : ℂ) ∈ sphere (0 : ℂ) 1) :
    ofDisc b p = ofSurface b (b (p.1, ⟨p.2, hp⟩)) :=
  (Quot.sound ⟨p.1, ⟨p.2, hp⟩, rfl, rfl⟩).symm

open scoped Classical in
/-- The point of the surface or of an open disc that represents a point. -/
def rep : SewnDiscs b → S ⊕ Fin k × closedBall (0 : ℂ) 1 :=
  Quot.lift (Sum.elim Sum.inl fun p =>
      if h : (p.2 : ℂ) ∈ sphere (0 : ℂ) 1 then .inl (b (p.1, ⟨p.2, h⟩)) else .inr p) <| by
    rintro - - ⟨i, z, rfl, rfl⟩
    simp

theorem ofSurface_injective : Function.Injective (ofSurface b) := fun _ _ h =>
  Sum.inl_injective (congrArg (rep b) h)

theorem rep_ofDisc {p : Fin k × closedBall (0 : ℂ) 1} (hp : (p.2 : ℂ) ∉ sphere (0 : ℂ) 1) :
    rep b (ofDisc b p) = .inr p :=
  dif_neg hp

/-- A point of an open disc is no point of the surface. -/
theorem mem_sphere_of_ofDisc_eq {p : Fin k × closedBall (0 : ℂ) 1} {x : S}
    (h : ofDisc b p = ofSurface b x) : (p.2 : ℂ) ∈ sphere (0 : ℂ) 1 := by
  by_contra hp
  have := congrArg (rep b) h
  rw [rep_ofDisc b hp] at this
  exact Sum.inr_ne_inl this

/-- The discs sewn in are disjoint. -/
theorem ofDisc_injective : Function.Injective (ofDisc b) := by
  intro p q h
  by_cases hp : (p.2 : ℂ) ∈ sphere (0 : ℂ) 1
  · have hq := mem_sphere_of_ofDisc_eq b (h.symm.trans (ofDisc_eq b hp))
    rw [ofDisc_eq b hp, ofDisc_eq b hq] at h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (b.injective (Subtype.ext (ofSurface_injective b h)))
    exact Prod.ext h₁ (Subtype.ext (congrArg (fun z : sphere (0 : ℂ) 1 => (z : ℂ)) h₂))
  · have hq : (q.2 : ℂ) ∉ sphere (0 : ℂ) 1 := fun hq =>
      hp (mem_sphere_of_ofDisc_eq b (h.trans (ofDisc_eq b hq)))
    have := congrArg (rep b) h
    rw [rep_ofDisc b hp, rep_ofDisc b hq] at this
    exact Sum.inr_injective this

/-- Every point comes from the surface or from a disc. -/
theorem exists_eq (y : SewnDiscs b) : (∃ x, ofSurface b x = y) ∨ ∃ p, ofDisc b p = y := by
  obtain ⟨x | p, rfl⟩ := Quot.exists_rep y
  exacts [.inl ⟨x, rfl⟩, .inr ⟨p, rfl⟩]

/-- If sewing in discs gives the closed surface of genus `g`, then the surface has genus `g`. -/
theorem hasGenus [CompactSpace S] {g : ℕ} (e : SewnDiscs b ≃ₜ ClosedSurface g) :
    HasGenus S g := by
  have := t2Space_closedSurface g
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hinj := e.injective.comp (ofDisc_injective b)
  let B : BorderedSurface :=
    { genus := g
      holes := k
      hole i z := e (ofDisc b (i, z))
      isEmbedding_hole i := ((e.continuous.comp (continuous_ofDisc b)).comp
        (Continuous.prodMk_right i)).isClosedEmbedding
          (hinj.comp (Prod.mk_right_injective i)) |>.isEmbedding
      pairwise_disjoint_hole i j hij := by
        refine Set.disjoint_left.2 ?_
        rintro - ⟨z, rfl⟩ ⟨w, hw⟩
        exact hij (congrArg Prod.fst (hinj hw)).symm }
  have : T2Space B.Carrier := inferInstanceAs (T2Space (Subtype _))
  let f : S → B.Carrier := fun x => ⟨e (ofSurface b x), fun i z hz h =>
    hz.ne (mem_sphere_zero_iff_norm.1 (mem_sphere_of_ofDisc_eq b (e.injective h)))⟩
  have hf : Continuous f := (e.continuous.comp (continuous_ofSurface b)).subtype_mk _
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h => ofSurface_injective b (e.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩
    rcases exists_eq b (e.symm y) with ⟨x, hx⟩ | ⟨p, hp⟩
    · exact ⟨x, Subtype.ext ((congrArg e hx).trans (e.apply_symm_apply y))⟩
    · have hs : (p.2 : ℂ) ∈ sphere (0 : ℂ) 1 := by
        refine mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 p.2.2)
          (not_lt.1 fun h => hy p.1 p.2 h ?_))
        show e (ofDisc b p) = y
        rw [hp, e.apply_symm_apply]
      refine ⟨b (p.1, ⟨p.2, hs⟩), Subtype.ext ?_⟩
      show e (ofSurface b _) = y
      rw [← ofDisc_eq b hs, hp, e.apply_symm_apply]
  exact ⟨B, rfl, ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)⟩⟩

/-- A homeomorphism between disjoint unions of circles permutes the circles. -/
theorem exists_equiv_homeomorph {X : Type*} [TopologicalSpace X] [ConnectedSpace X] {m n : ℕ}
    (Φ : Fin m × X ≃ₜ Fin n × X) :
    ∃ (σ : Fin m ≃ Fin n) (φ : Fin m → (X ≃ₜ X)), ∀ p, Φ p = (σ p.1, φ p.1 p.2) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have key : ∀ {m n : ℕ} (Ψ : Fin m × X ≃ₜ Fin n × X) (i : Fin m) (x : X),
      (Ψ (i, x)).1 = (Ψ (i, x₀)).1 := fun Ψ i x =>
    PreconnectedSpace.constant inferInstance
      (continuous_fst.comp (Ψ.continuous.comp (Continuous.prodMk_right i)))
  have hσ : ∀ {m n : ℕ} (Ψ : Fin m × X ≃ₜ Fin n × X) (i : Fin m) (x : X),
      (Ψ.symm ((Ψ (i, x₀)).1, x)).1 = i := fun Ψ i x => by
    rw [key Ψ.symm, ← key Ψ.symm _ (Ψ (i, x₀)).2, Prod.mk.eta, Ψ.symm_apply_apply]
  let σ : Fin m ≃ Fin n :=
    { toFun i := (Φ (i, x₀)).1
      invFun j := (Φ.symm (j, x₀)).1
      left_inv i := hσ Φ i x₀
      right_inv j := hσ Φ.symm j x₀ }
  refine ⟨σ, fun i =>
    { toFun x := (Φ (i, x)).2
      invFun x := (Φ.symm (σ i, x)).2
      left_inv x := ?_
      right_inv x := ?_
      continuous_toFun := continuous_snd.comp (Φ.continuous.comp (Continuous.prodMk_right i))
      continuous_invFun :=
        continuous_snd.comp (Φ.symm.continuous.comp (Continuous.prodMk_right _)) },
    fun p => Prod.ext (key Φ p.1 p.2) rfl⟩
  · have : (σ i, (Φ (i, x)).2) = Φ (i, x) := Prod.ext (key Φ i x).symm rfl
    exact congrArg Prod.snd ((congrArg Φ.symm this).trans (Φ.symm_apply_apply _))
  · have : (i, (Φ.symm (σ i, x)).2) = Φ.symm (σ i, x) := Prod.ext (hσ Φ i x).symm rfl
    exact congrArg Prod.snd ((congrArg Φ this).trans (Φ.apply_symm_apply _))

/-- Two injective continuous maps of compact spaces to a Hausdorff space with the same range differ
by a homeomorphism. -/
theorem exists_homeomorph_of_range_eq {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [CompactSpace Y] [T2Space Z] {f : X → Z} {f' : Y → Z}
    (hf : Continuous f) (hf' : Continuous f') (hi : Function.Injective f)
    (hi' : Function.Injective f') (h : range f = range f') : ∃ Φ : X ≃ₜ Y, ∀ x, f' (Φ x) = f x := by
  let e' := (hf'.isClosedEmbedding hi').isEmbedding.toHomeomorph
  refine ⟨((hf.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (.setCongr h)).trans e'.symm,
    fun x => ?_⟩
  exact congrArg Subtype.val (e'.apply_symm_apply _)

/-- Sewing discs into a surface of genus `g` gives the closed surface of genus `g`: the boundary
circles are the rims of the missing discs, and a homeomorphism of circles extends over the discs. -/
theorem nonempty_homeomorph [CompactSpace S] {g : ℕ} (hS : HasGenus S g) :
    Nonempty (SewnDiscs b ≃ₜ ClosedSurface g) := by
  obtain ⟨B, rfl, ⟨h⟩⟩ := hS
  have := t2Space_closedSurface B.genus
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : CompactSpace (sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : ConnectedSpace (sphere (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by simp) 0 zero_le_one)
  let ι : sphere (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := inclusion sphere_subset_closedBall
  let d (p : Fin B.holes × closedBall (0 : ℂ) 1) : ClosedSurface B.genus := B.hole p.1 p.2
  have hdc : Continuous d :=
    continuous_prod_of_discrete_left.2 fun i => (B.isEmbedding_hole i).continuous
  have hd : Function.Injective d := by
    rintro ⟨i, z⟩ ⟨j, w⟩ hzw
    have hij : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (B.pairwise_disjoint_hole hij) ⟨z, rfl⟩ ⟨w, hzw.symm⟩
    subst hij
    exact congrArg (Prod.mk i) ((B.isEmbedding_hole i).injective hzw)
  have hs : Function.Injective fun x : S => (h x).1 := Subtype.val_injective.comp h.injective
  have hsc : Continuous fun x : S => (h x).1 := continuous_subtype_val.comp h.continuous
  -- the boundary of `S` consists of the rims of the discs
  have hmem (x : S) : x ∈ (𝓡∂ 2).boundary S ↔ (h x).1 ∈ rims B := by
    rw [boundary_eq_setOf_not_isPlanarAt _ (by simp), ← not_isPlanarAt_iff,
      isPlanarAt_homeomorph_iff h]
    rfl
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_range_eq
    (f := fun p : Fin k × sphere (0 : ℂ) 1 => (h (b p)).1)
    (f' := fun p : Fin B.holes × sphere (0 : ℂ) 1 => d (p.1, ι p.2))
    (hsc.comp (continuous_subtype_val.comp b.continuous))
    (hdc.comp (continuous_fst.prodMk
      ((continuous_inclusion sphere_subset_closedBall).comp continuous_snd)))
    (hs.comp (Subtype.val_injective.comp b.injective))
    (hd.comp (Function.injective_id.prodMap (inclusion_injective sphere_subset_closedBall))) (by
      ext y
      constructor
      · rintro ⟨p, rfl⟩
        obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 ((hmem _).1 (b p).2)
        exact ⟨(i, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩), hzx⟩
      · rintro ⟨⟨i, z⟩, rfl⟩
        have hr : d (i, ι z) ∈ rims B :=
          mem_iUnion.2 ⟨i, ι z, mem_sphere_zero_iff_norm.1 z.2, rfl⟩
        have hk := hr
        rw [← kept_inter_discs] at hk
        have hx : (h (h.symm ⟨_, hk.1⟩)).1 = d (i, ι z) :=
          congrArg Subtype.val (h.apply_symm_apply _)
        refine ⟨b.symm ⟨h.symm ⟨_, hk.1⟩, (hmem _).2 (by rwa [hx])⟩, ?_⟩
        simpa using hx)
  obtain ⟨σ, φ, hσ⟩ := exists_equiv_homeomorph Φ
  let F : SewnDiscs b → ClosedSurface B.genus :=
    Quot.lift (Sum.elim (fun x => (h x).1)
      fun p => d (σ p.1, Homeomorph.radialExtensionClosedBall (φ p.1) p.2)) <| by
        rintro - - ⟨i, z, rfl, rfl⟩
        refine (hΦ (i, z)).symm.trans ?_
        rw [hσ]
        exact congrArg (fun w => d (σ i, w))
          (Subtype.ext (Homeomorph.radialExtension_of_mem_sphere (φ i) z).symm)
  have hF : Continuous F := continuous_quot_lift _ <| hsc.sumElim <| hdc.comp <|
    continuous_prod_of_discrete_left.2 fun i =>
      (Continuous.prodMk_right (σ i)).comp
        (Homeomorph.radialExtensionClosedBall (φ i)).continuous
  have hdisc (p : Fin k × closedBall (0 : ℂ) 1) :
      F (ofDisc b p) = d (σ p.1, Homeomorph.radialExtensionClosedBall (φ p.1) p.2) := rfl
  have hmix (x : S) (p : Fin k × closedBall (0 : ℂ) 1) (hxp : F (ofSurface b x) = F (ofDisc b p)) :
      ofSurface b x = ofDisc b p := by
    have hp : (p.2 : ℂ) ∈ sphere (0 : ℂ) 1 := by
      refine mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 p.2.2)
        (not_lt.1 fun hlt => (h x).2 (σ p.1) _ ?_ hxp.symm))
      rwa [Homeomorph.coe_radialExtensionClosedBall, Homeomorph.norm_radialExtension]
    rw [ofDisc_eq b hp] at hxp ⊢
    exact congrArg (ofSurface b) (hs hxp)
  have hbij : Function.Bijective F := by
    constructor
    · intro y z hyz
      rcases exists_eq b y with ⟨x, rfl⟩ | ⟨p, rfl⟩ <;>
        rcases exists_eq b z with ⟨x', rfl⟩ | ⟨q, rfl⟩
      · exact congrArg (ofSurface b) (hs hyz)
      · exact hmix x q hyz
      · exact (hmix x' p hyz.symm).symm
      · obtain ⟨i, z⟩ := p
        obtain ⟨j, w⟩ := q
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hd hyz)
        obtain rfl : i = j := σ.injective h₁
        exact congrArg (fun z => ofDisc b (i, z)) ((Homeomorph.injective _) h₂)
    · intro y
      by_cases hy : y ∈ kept B
      · exact ⟨ofSurface b (h.symm ⟨y, hy⟩), congrArg Subtype.val (h.apply_symm_apply _)⟩
      · simp only [kept, mem_ofPred_eq, not_forall, not_ne_iff] at hy
        obtain ⟨i, z, -, rfl⟩ := hy
        refine ⟨ofDisc b (σ.symm i,
          (Homeomorph.radialExtensionClosedBall (φ (σ.symm i))).symm z), ?_⟩
        rw [hdisc]
        simp [d]
  have : CompactSpace (SewnDiscs b) := inferInstanceAs (CompactSpace (Quot _))
  exact ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij)⟩

end SewnDiscs

/-- **The genus of a surface with boundary.**  Let the boundary of a compact surface `S` be the
disjoint union of `k` circles, and sew in a disc along each of them: the quotient of the disjoint
union of `S` and `k` discs that glues the point `z` of the rim of the `i`-th disc to the point `z`
of the `i`-th circle.  The surface has genus `g` exactly when this quotient is the closed surface of
genus `g`. -/
theorem hasGenus_iff_sewnDiscs [CompactSpace S]
    (b : Fin k × sphere (0 : ℂ) 1 ≃ₜ (𝓡∂ 2).boundary S) {g : ℕ} :
    HasGenus S g ↔ Nonempty (Quot (fun x y : S ⊕ Fin k × closedBall (0 : ℂ) 1 =>
      ∃ (i : Fin k) (z : sphere (0 : ℂ) 1), x = .inl (b (i, z)) ∧
        y = .inr (i, inclusion sphere_subset_closedBall z)) ≃ₜ ClosedSurface g) :=
  ⟨SewnDiscs.nonempty_homeomorph b, fun ⟨e⟩ => SewnDiscs.hasGenus b e⟩

/-- The genus of a compact surface is the genus of the closed surface that one gets by sewing in a
disc along each boundary circle. -/
theorem genus_eq_of_sewnDiscs [CompactSpace S]
    (b : Fin k × sphere (0 : ℂ) 1 ≃ₜ (𝓡∂ 2).boundary S) {g : ℕ}
    (e : SewnDiscs b ≃ₜ ClosedSurface g) : genus S = g :=
  genus_eq (SewnDiscs.hasGenus b e)

end Surface
