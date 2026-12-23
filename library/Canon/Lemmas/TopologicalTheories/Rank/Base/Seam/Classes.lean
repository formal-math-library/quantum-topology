/-
The classes of the glued four-manifold that come from cocycles across the seam.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Retraction
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Restrictions
import Canon.Lemmas.TopologicalTheories.Rho.Transport

/-!
# Classes across the seam

A twisted cocycle of the solid times the circle supported in an admissible set restricts to the
band in the sphere; if that restriction bounds in the sphere, the cocycle, the cone of the bound
and zero glue to a twisted cocycle of the glued space that vanishes off the support.  Changing the
cocycle by a coboundary supported in an admissible set changes this class by a relative coboundary.

## Main definitions and results

* `FarTopology.Rank.Base.IsSeamClass`: the glued cocycle.
* `FarTopology.Rank.Base.IsSeamGlued.exists_isSeamClass`: existence.
* `FarTopology.Rank.Base.IsSeamClass.exists_primitive_sub`: the change by a relative coboundary.
-/

open Set Metric Topology AlgebraicTopology SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

open Knot.CappedTube (Sphere₃)
open Surface (StandardCut.carrier)
open Rho (extendCochain)

variable {Γ : Type} [Group Γ] {n : ℕ}

/-- A cochain of the sphere along the directions, zero on the simplices through the centre. -/
def radialCochain (l : singularCochain Sphere₃ (MonoidAlgebra ℂ Γ) n) :
    singularCochain Ball₄ (MonoidAlgebra ℂ Γ) n :=
  extendCochain ((ContinuousMap.id Ball₄).restrict punctured) (pullCochain direction l)

/-- Off the centre it is the pull back. -/
theorem restrict_radialCochain (l : singularCochain Sphere₃ (MonoidAlgebra ℂ Γ) n) :
    pullCochain ((ContinuousMap.id Ball₄).restrict punctured) (radialCochain l) =
      pullCochain direction l :=
  Rho.pullCochain_extendCochain IsEmbedding.subtypeVal _

/-- Off the centre the coboundary of it is the pull back of the coboundary. -/
theorem restrict_coboundary_radialCochain (l : singularCochain Sphere₃ (MonoidAlgebra ℂ Γ) n) :
    pullCochain ((ContinuousMap.id Ball₄).restrict punctured)
        (equivariantCoboundary (fun _ => (1 : Γ)) (radialCochain l)) =
      pullCochain direction (equivariantCoboundary (fun _ => (1 : Γ)) l) := by
  rw [← equivariantCoboundary_pullCochain, restrict_radialCochain,
    ← equivariantCoboundary_pullCochain (a := fun _ => (1 : Γ)) direction l]

variable {L : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube L} {g : ℕ}
  {β : C(StandardCut.carrier g × ℝ, T.exterior)} {W : Type} [TopologicalSpace W]
  {j : C(Ball₄, W)} {j₂ : C(Manifold3.smoothHandlebody g × Circle, W)}
  {Z Z' Z'' : Set (Manifold3.smoothHandlebody g × Circle)}

/-- The union of admissible sets is admissible. -/
theorem IsAdmissible.union (hZ : IsAdmissible Z) (hZ' : IsAdmissible Z') :
    IsAdmissible (Z ∪ Z') :=
  ⟨hZ.1.union hZ'.1, fun y hy => hy.elim (hZ.2 y) (hZ'.2 y)⟩

/-- The seam image grows with the set. -/
theorem seamImage_mono (h : Z ⊆ Z') : seamImage β Z ⊆ seamImage β Z' :=
  image_mono (inter_subset_inter_right _ (preimage_mono h))

/-- The support grows with the set. -/
theorem support_mono (h : Z ⊆ Z') : support β j j₂ Z ⊆ support β j j₂ Z' := by
  refine union_subset_union (image_mono h) (image_mono (compl_subset_compl.2 ?_))
  exact image_mono fun b hb => ⟨hb.1, fun hm => hb.2 (seamImage_mono h hm)⟩

/-- **The three sets cover**: near the seam, off the solid, and off the support. -/
theorem IsSeamGlued.cover (h : IsSeamGlued β j j₂) (hZ : IsAdmissible Z) :
    interior (seamNhd β j j₂) ∪ interior (range j₂)ᶜ ∪ interior (support β j j₂ Z)ᶜ = univ := by
  rw [h.isClosedEmbedding_solid.isClosed_range.isOpen_compl.interior_eq,
    (h.isClosed_support hZ).isOpen_compl.interior_eq, eq_univ_iff_forall]
  intro x
  by_cases hx₂ : x ∈ range j₂
  swap
  · exact Or.inl (Or.inr hx₂)
  by_cases hxS : x ∈ support β j j₂ Z
  swap
  · exact Or.inr hxS
  obtain ⟨y, rfl⟩ := hx₂
  rw [h.solid_mem_support_iff] at hxS
  set C := coneOver (bandSphere β '' seamInterior g)
  have hV : IsOpen (j '' Cᶜ)ᶜ := (h.isClosedEmbedding_ball.isClosedMap _
    (isOpen_coneOver h.isOpen_image_seamInterior).isClosed_compl).isOpen_compl
  refine Or.inl (Or.inl (mem_interior.2 ⟨_, fun p hp => ?_, hV, ?_⟩))
  · rcases h.union_range.symm.subset (mem_univ p) with ⟨b, rfl⟩ | hp₂
    · exact Or.inr ⟨b, not_not.1 fun hb => hp ⟨b, hb, rfl⟩, rfl⟩
    · exact Or.inl hp₂
  · rintro ⟨b, hb, he⟩
    obtain ⟨q, -, rfl, rfl⟩ := h.meet b y he
    exact hb (ballPoint_mem_coneOver_iff.2 ⟨q, hZ.mem_seamInterior hxS, rfl⟩)

variable {r : C(seamNhd β j j₂, Manifold3.smoothHandlebody g × Circle)}

/-- A cochain near the seam and a cochain on the ball with the same values on the band agree on
their common part and are zero off the support. -/
theorem IsSeamGlued.agree (h : IsSeamGlued β j j₂)
    (hr₂ : ∀ y (hy : j₂ y ∈ seamNhd β j j₂), r ⟨j₂ y, hy⟩ = y)
    (hr₁ : ∀ b q (hb : j b ∈ seamNhd β j j₂) (hb₀ : b ∈ punctured),
      direction ⟨b, hb₀⟩ = bandSphere β q → r ⟨j b, hb⟩ = bandSolid g q)
    (hZ : IsAdmissible Z)
    {η : singularCochain (Manifold3.smoothHandlebody g × Circle) (MonoidAlgebra ℂ Γ) n}
    (hη : η ∈ vanishingCochains Zᶜ n) {κ : singularCochain Sphere₃ (MonoidAlgebra ℂ Γ) n}
    (hκ : κ ∈ vanishingCochains (seamImage β Z)ᶜ n)
    (hband : pullCochain ((bandSphere β).restrict (seamInterior g)) κ =
      pullCochain ((bandSolid g).restrict (seamInterior g)) η)
    {ψ : singularCochain Ball₄ (MonoidAlgebra ℂ Γ) n}
    (hψ : pullCochain ((ContinuousMap.id Ball₄).restrict punctured) ψ = pullCochain direction κ) :
    extendCochain ((ContinuousMap.id W).restrict (seamNhd β j j₂)) (pullCochain r η) -
        extendCochain j ψ ∈ vanishingCochains (seamNhd β j j₂ ∩ (range j₂)ᶜ) n ∧
      extendCochain ((ContinuousMap.id W).restrict (seamNhd β j j₂)) (pullCochain r η) ∈
        vanishingCochains (seamNhd β j j₂ ∩ (support β j j₂ Z)ᶜ) n ∧
      extendCochain j ψ ∈ vanishingCochains ((range j₂)ᶜ ∩ (support β j j₂ Z)ᶜ) n := by
  have hj := h.isClosedEmbedding_ball.isEmbedding
  have hbe := isEmbedding_bandSphere h.isOpenEmbedding_band
  set ι₁ := (ContinuousMap.id W).restrict (seamNhd β j j₂)
  have hι₁ : IsEmbedding ι₁ := IsEmbedding.subtypeVal
  refine ⟨?_, ?_, ?_⟩
  · set C := coneOver (bandSphere β '' seamInterior g)
    refine vanishing_mono (V := j '' C) ?_ ((Rho.mem_vanishingCochains_image_iff hj).2
      ((mem_vanishingCochains_iff_restrict C).2 ?_))
    · rintro x ⟨hx | hx, hx₂⟩
      exacts [absurd hx hx₂, hx]
    let c₁ : C(C, seamNhd β j j₂) :=
      ⟨fun b => ⟨j b, Or.inr ⟨b, b.2, rfl⟩⟩,
        (j.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let c₀ : C(C, punctured) :=
      ⟨fun b => ⟨b, coneOver_subset_punctured b.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hsP : IsEmbedding ((bandSphere β).restrict (seamInterior g)) :=
      hbe.comp IsEmbedding.subtypeVal
    have hmem : ∀ b : C, direction (c₀ b) ∈ range ((bandSphere β).restrict (seamInterior g)) :=
      fun b => by
        obtain ⟨q, hq, hqe⟩ := direction_mem_of_mem_coneOver b.2
        exact ⟨⟨q, hq⟩, hqe⟩
    let u : C(C, seamInterior g) := Rho.liftThrough hsP (direction.comp c₀) hmem
    have hu : ((bandSphere β).restrict (seamInterior g)).comp u = direction.comp c₀ :=
      ContinuousMap.ext fun b => Rho.apply_liftThrough hsP (direction.comp c₀) hmem b
    have hru : r.comp c₁ = ((bandSolid g).restrict (seamInterior g)).comp u :=
      ContinuousMap.ext fun b => hr₁ b.1 (u b) (c₁ b).2 (coneOver_subset_punctured b.2)
        (DFunLike.congr_fun hu b).symm
    have e₁ : pullCochain ((ContinuousMap.id Ball₄).restrict C)
        (pullCochain j (extendCochain ι₁ (pullCochain r η))) =
          pullCochain c₁ (pullCochain ι₁ (extendCochain ι₁ (pullCochain r η))) := rfl
    have e₂ : pullCochain ((ContinuousMap.id Ball₄).restrict C) ψ =
        pullCochain c₀ (pullCochain ((ContinuousMap.id Ball₄).restrict punctured) ψ) := rfl
    show pullCochain ((ContinuousMap.id Ball₄).restrict C)
        (pullCochain j (extendCochain ι₁ (pullCochain r η))) -
      pullCochain ((ContinuousMap.id Ball₄).restrict C) (pullCochain j (extendCochain j ψ)) = 0
    rw [e₁, Rho.pullCochain_extendCochain hι₁, Rho.pullCochain_extendCochain hj, e₂, hψ,
      Rho.pullCochain_pullCochain, Rho.pullCochain_pullCochain, hru, ← hu,
      ← Rho.pullCochain_pullCochain, ← Rho.pullCochain_pullCochain, hband, sub_self]
  · have e : seamNhd β j j₂ ∩ (support β j j₂ Z)ᶜ = ι₁ '' (ι₁ ⁻¹' (support β j j₂ Z)ᶜ) := by
      rw [image_preimage_eq_inter_range]
      exact (inter_comm _ _).trans (congrArg _ Subtype.range_coe.symm)
    rw [e, Rho.mem_vanishingCochains_image_iff hι₁, Rho.pullCochain_extendCochain hι₁]
    refine Rho.pullCochain_mem_vanishingCochains r (S := Zᶜ) (fun x hx hxZ => ?_) hη
    obtain ⟨x, hxU⟩ := x
    rcases hxU with ⟨y, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hx ((h.solid_mem_support_iff y).2
        (hr₂ y (Or.inl (mem_range_self y)) ▸ hxZ :))
    · obtain ⟨q, hq, hqe⟩ := direction_mem_of_mem_coneOver hb
      have hxZ' : bandSolid g q ∈ Z :=
        hr₁ b q (Or.inr (mem_image_of_mem j hb)) (coneOver_subset_punctured hb) hqe.symm ▸ hxZ
      refine hx ((h.ball_mem_support_iff hZ b).2 fun hb' => ?_)
      exact direction_mem_of_mem_coneOver hb' (hqe ▸ ⟨q, ⟨hq, hxZ'⟩, rfl⟩)
  · set C := coneOver (seamImage β Z)ᶜ
    refine vanishing_mono (V := j '' C) ?_ ((Rho.mem_vanishingCochains_image_iff hj).2
      ((mem_vanishingCochains_iff_restrict C).2 ?_))
    · rintro x ⟨hx₂, hxS⟩
      rcases h.union_range.symm.subset (mem_univ x) with ⟨b, rfl⟩ | hx
      · exact ⟨b, not_not.1 fun hb => hxS ((h.ball_mem_support_iff hZ b).2 hb), rfl⟩
      · exact absurd hx hx₂
    let c₀ : C(C, punctured) :=
      ⟨fun b => ⟨b, coneOver_subset_punctured b.2⟩, continuous_subtype_val.subtype_mk _⟩
    rw [Rho.pullCochain_extendCochain hj]
    have e₂ : pullCochain ((ContinuousMap.id Ball₄).restrict C) ψ =
        pullCochain c₀ (pullCochain ((ContinuousMap.id Ball₄).restrict punctured) ψ) := rfl
    rw [e₂, hψ, Rho.pullCochain_pullCochain]
    exact funext fun σ => mem_relativeCochains_iff_forall.1
      (Rho.pullCochain_mem_vanishingCochains (direction.comp c₀) (T := univ)
        (fun b _ => direction_mem_of_mem_coneOver b.2) hκ) σ fun _ => trivial

variable {a : singularCochain W Γ 1}

/-- **The class of a cocycle across the seam**, with a bound `l` of its band. -/
def IsSeamClass (r : C(seamNhd β j j₂, Manifold3.smoothHandlebody g × Circle))
    (a : singularCochain W Γ 1) (Z : Set (Manifold3.smoothHandlebody g × Circle))
    (x : singularCochain (Manifold3.smoothHandlebody g × Circle) (MonoidAlgebra ℂ Γ) 2)
    (l : singularCochain Sphere₃ (MonoidAlgebra ℂ Γ) 1)
    (φ : singularCochain W (MonoidAlgebra ℂ Γ) 2) : Prop :=
  equivariantCoboundary a φ = 0 ∧
    φ - extendCochain ((ContinuousMap.id W).restrict (seamNhd β j j₂)) (pullCochain r x) ∈
      vanishingCochains (seamNhd β j j₂) 2 ∧
    φ - extendCochain j (equivariantCoboundary (fun _ => (1 : Γ)) (radialCochain l)) ∈
      vanishingCochains (range j₂)ᶜ 2 ∧
    φ ∈ vanishingCochains (support β j j₂ Z)ᶜ 2

/-- **Existence of the class.** -/
theorem IsSeamGlued.exists_isSeamClass (h : IsSeamGlued β j j₂) (ha : IsGroupCocycle a)
    (haj : pullCochain j a = fun _ => 1)
    (hra : pullCochain ((ContinuousMap.id W).restrict (seamNhd β j j₂)) a =
      pullCochain r (pullCochain j₂ a))
    (hr₂ : ∀ y (hy : j₂ y ∈ seamNhd β j j₂), r ⟨j₂ y, hy⟩ = y)
    (hr₁ : ∀ b q (hb : j b ∈ seamNhd β j j₂) (hb₀ : b ∈ punctured),
      direction ⟨b, hb₀⟩ = bandSphere β q → r ⟨j b, hb⟩ = bandSolid g q)
    (hZ : IsAdmissible Z)
    {x : singularCochain (Manifold3.smoothHandlebody g × Circle) (MonoidAlgebra ℂ Γ) 2}
    (hx : equivariantCoboundary (pullCochain j₂ a) x = 0) (hxZ : x ∈ vanishingCochains Zᶜ 2)
    {l : singularCochain Sphere₃ (MonoidAlgebra ℂ Γ) 1}
    {w : singularCochain Sphere₃ (MonoidAlgebra ℂ Γ) 2}
    (hlw : equivariantCoboundary (fun _ => (1 : Γ)) l = w)
    (hwZ : w ∈ vanishingCochains (seamImage β Z)ᶜ 2)
    (hband : pullCochain ((bandSphere β).restrict (seamInterior g)) w =
      pullCochain ((bandSolid g).restrict (seamInterior g)) x) :
    ∃ φ, IsSeamClass r a Z x l φ := by
  set ι₁ := (ContinuousMap.id W).restrict (seamNhd β j j₂)
  have hι₁ : IsEmbedding ι₁ := IsEmbedding.subtypeVal
  have hj := h.isClosedEmbedding_ball.isEmbedding
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := h.agree hr₂ hr₁ hZ hxZ hwZ hband
    (ψ := equivariantCoboundary (fun _ => (1 : Γ)) (radialCochain l))
    (by rw [restrict_coboundary_radialCochain, hlw])
  have hd₁ : equivariantCoboundary a (extendCochain ι₁ (pullCochain r x)) ∈
      vanishingCochains (seamNhd β j j₂) 3 := by
    rw [mem_vanishingCochains_iff_restrict, ← equivariantCoboundary_pullCochain,
      Rho.pullCochain_extendCochain hι₁, hra, equivariantCoboundary_pullCochain, hx]
    rfl
  have hd₂ : equivariantCoboundary a
      (extendCochain j (equivariantCoboundary (fun _ => (1 : Γ)) (radialCochain l))) ∈
        vanishingCochains (range j₂)ᶜ 3 := by
    refine vanishing_mono (V := range j) (fun p hp =>
      (h.union_range.symm.subset (mem_univ p)).resolve_right hp) ?_
    rw [Rho.mem_vanishingCochains_range_iff hj, ← equivariantCoboundary_pullCochain,
      Rho.pullCochain_extendCochain hj, haj]
    exact twistedCoboundary_twistedCoboundary (fun _ => one_mul 1) _
  obtain ⟨φ, hφ, h₁, h₂, h₃⟩ := exists_cocycle_of_three ha (h.cover hZ) hd₁ hd₂ h₁₂ h₁₃ h₂₃
  exact ⟨φ, hφ, h₁, h₂, h₃⟩

/-- A seam class is zero on the boundary. -/
theorem IsSeamClass.mem_equivariantCocycles [T2Space W] [CompactSpace W]
    (h : IsSeamGlued β j j₂) (hZ : IsAdmissible Z)
    {x : singularCochain (Manifold3.smoothHandlebody g × Circle) (MonoidAlgebra ℂ Γ) 2}
    {l : singularCochain Sphere₃ (MonoidAlgebra ℂ Γ) 1}
    {φ : singularCochain W (MonoidAlgebra ℂ Γ) 2} (hφ : IsSeamClass r a Z x l φ) :
    φ ∈ equivariantCocycles a (boundary 4 W) :=
  ⟨vanishing_mono (h.disjoint_boundary_support hZ).subset_compl_right hφ.2.2.2, hφ.1⟩

/-- **Cohomologous cocycles have classes that differ by a relative coboundary.** -/
theorem IsSeamClass.exists_primitive_sub [T2Space W] [CompactSpace W] (h : IsSeamGlued β j j₂)
    (ha : IsGroupCocycle a) (haj : pullCochain j a = fun _ => 1)
    (hra : pullCochain ((ContinuousMap.id W).restrict (seamNhd β j j₂)) a =
      pullCochain r (pullCochain j₂ a))
    (hr₂ : ∀ y (hy : j₂ y ∈ seamNhd β j j₂), r ⟨j₂ y, hy⟩ = y)
    (hr₁ : ∀ b q (hb : j b ∈ seamNhd β j j₂) (hb₀ : b ∈ punctured),
      direction ⟨b, hb₀⟩ = bandSphere β q → r ⟨j b, hb⟩ = bandSolid g q)
    (hZ : IsAdmissible Z) (hZ' : IsAdmissible Z') (hZ'' : IsAdmissible Z'')
    {x x' : singularCochain (Manifold3.smoothHandlebody g × Circle) (MonoidAlgebra ℂ Γ) 2}
    {l l' : singularCochain Sphere₃ (MonoidAlgebra ℂ Γ) 1}
    (hlZ : equivariantCoboundary (fun _ => (1 : Γ)) l ∈ vanishingCochains (seamImage β Z)ᶜ 2)
    (hlZ' : equivariantCoboundary (fun _ => (1 : Γ)) l' ∈ vanishingCochains (seamImage β Z')ᶜ 2)
    (hband : pullCochain ((bandSphere β).restrict (seamInterior g))
        (equivariantCoboundary (fun _ => (1 : Γ)) l) =
      pullCochain ((bandSolid g).restrict (seamInterior g)) x)
    (hband' : pullCochain ((bandSphere β).restrict (seamInterior g))
        (equivariantCoboundary (fun _ => (1 : Γ)) l') =
      pullCochain ((bandSolid g).restrict (seamInterior g)) x')
    {φ φ' : singularCochain W (MonoidAlgebra ℂ Γ) 2} (hφ : IsSeamClass r a Z x l φ)
    (hφ' : IsSeamClass r a Z' x' l' φ')
    {η : singularCochain (Manifold3.smoothHandlebody g × Circle) (MonoidAlgebra ℂ Γ) 1}
    (hη : η ∈ vanishingCochains Z''ᶜ 1)
    (hd : equivariantCoboundary (pullCochain j₂ a) η = x' - x) :
    ∃ θ ∈ vanishingCochains (boundary 4 W) 1, equivariantCoboundary a θ = φ' - φ := by
  set Y := Z ∪ Z' ∪ Z''
  have hY : IsAdmissible Y := (hZ.union hZ').union hZ''
  have hYZ : Z ⊆ Y := subset_union_left.trans subset_union_left
  have hYZ' : Z' ⊆ Y := subset_union_right.trans subset_union_left
  have h1 : IsGroupCocycle (fun _ => (1 : Γ) : singularCochain Sphere₃ Γ 1) := fun _ => one_mul 1
  set bS := (bandSphere β).restrict (seamInterior g)
  set bH := (bandSolid g).restrict (seamInterior g)
  have hbS : IsEmbedding bS :=
    (isEmbedding_bandSphere h.isOpenEmbedding_band).comp IsEmbedding.subtypeVal
  set O := bandSphere β '' seamInterior g
  have hO : range bS = O := by
    show range (bandSphere β ∘ ((↑) : seamInterior g → _)) = O
    rw [range_comp, Subtype.range_coe]
  -- the band of the primitive, and the comparison of the bounds
  set ηs := extendCochain bS (pullCochain bH η)
  have hηs : pullCochain bS ηs = pullCochain bH η := Rho.pullCochain_extendCochain hbS _
  have hηsY : ηs ∈ vanishingCochains (O ∩ (seamImage β Y)ᶜ) 1 := by
    rw [← hO, inter_comm, ← image_preimage_eq_inter_range, Rho.mem_vanishingCochains_image_iff hbS,
      hηs]
    exact Rho.pullCochain_mem_vanishingCochains bH (S := Z''ᶜ)
      (T := bS ⁻¹' (seamImage β Y)ᶜ) (fun q hq hqZ => hq ⟨q.1, ⟨q.2, Or.inr hqZ⟩, rfl⟩) hη
  let D : singularCochain Sphere₃ (MonoidAlgebra ℂ Γ) 1 := l' - l
  have hDY : equivariantCoboundary (fun _ => (1 : Γ)) D ∈
      vanishingCochains (seamImage β Y)ᶜ 2 := by
    rw [← twistedCoboundary_apply, map_sub]
    exact sub_mem_vanishing
      (vanishing_mono (compl_subset_compl.2 (seamImage_mono hYZ')) hlZ')
      (vanishing_mono (compl_subset_compl.2 (seamImage_mono hYZ)) hlZ)
  have hDband : pullCochain bS (equivariantCoboundary (fun _ => (1 : Γ)) (D - ηs)) = 0 := by
    rw [← equivariantCoboundary_pullCochain]
    show equivariantCoboundary (fun _ => (1 : Γ)) (pullCochain bS D - pullCochain bS ηs) = 0
    rw [hηs, ← twistedCoboundary_apply, map_sub, twistedCoboundary_apply, twistedCoboundary_apply]
    show equivariantCoboundary (pullCochain bS fun _ => (1 : Γ)) (pullCochain bS D) -
      equivariantCoboundary (fun _ => (1 : Γ)) (pullCochain bH η) = 0
    rw [equivariantCoboundary_pullCochain, ← twistedCoboundary_apply, map_sub]
    show pullCochain bS (equivariantCoboundary (fun _ => (1 : Γ)) l') -
      pullCochain bS (equivariantCoboundary (fun _ => (1 : Γ)) l) -
      equivariantCoboundary (fun _ => (1 : Γ)) (pullCochain bH η) = 0
    rw [hband, hband']
    have ea : (fun _ => (1 : Γ) : singularCochain (seamInterior g) Γ 1) =
        pullCochain bH (pullCochain j₂ a) := by
      have hq : j₂.comp bH = j.comp (ballPoint.comp bS) := ContinuousMap.ext fun q =>
        (h.seam q.1 (Ioo_subset_Icc_self q.2.2)).symm
      rw [Rho.pullCochain_pullCochain, hq, ← Rho.pullCochain_pullCochain, haj]
    rw [ea, equivariantCoboundary_pullCochain, hd]
    exact sub_self _
  obtain ⟨v, hv⟩ : ∃ v, ∀ σ : Twisted.Simplex Sphere₃ 1,
      ((∀ t, toMap σ t ∈ O) ∨ ∀ t, toMap σ t ∈ (seamImage β Y)ᶜ) →
        equivariantCoboundary (fun _ => (1 : Γ)) v σ = (D - ηs) σ := by
    have hcov : interior O ∪ interior (seamImage β Y)ᶜ ∪ interior (∅ : Set Sphere₃) = univ := by
      rw [h.isOpen_image_seamInterior.interior_eq,
        (isClosed_seamImage hY).isOpen_compl.interior_eq, interior_empty, union_empty,
        eq_univ_iff_forall]
      intro p
      by_cases hp : p ∈ seamImage β Y
      · exact Or.inl (image_mono inter_subset_left hp)
      · exact Or.inr hp
    obtain ⟨ζ, hζ, hζO, hζY, -⟩ := exists_cocycle_of_three h1 hcov
      (φ := D - ηs) (ψ := D)
      (by rw [← hO, Rho.mem_vanishingCochains_range_iff hbS, hDband]) hDY
      (by
        rw [sub_sub_cancel_left]
        exact (relativeCochains ℤ Sphere₃ (MonoidAlgebra ℂ Γ)
          (O ∩ (seamImage β Y)ᶜ) 1).neg_mem hηsY)
      (mem_relativeCochains_iff_forall.2 fun σ hσ =>
        absurd (hσ (stdSimplex.vertex 0)).2 (notMem_empty _))
      (mem_relativeCochains_iff_forall.2 fun σ hσ =>
        absurd (hσ (stdSimplex.vertex 0)).2 (notMem_empty _))
    obtain ⟨v, hv⟩ := exists_eq_coboundary_sphere hζ
    refine ⟨v, fun σ hσ => ?_⟩
    rw [hv]
    by_cases hσO : ∀ t, toMap σ t ∈ O
    · exact apply_eq_of_sub_mem hζO hσO
    · have hσY := hσ.resolve_left hσO
      rw [apply_eq_of_sub_mem hζY hσY]
      show D σ = D σ - ηs σ
      rw [show ηs σ = 0 from Function.extend_apply' _ _ _ (by
        rintro ⟨τ, rfl⟩
        exact hσO fun t => hO ▸ ⟨_, rfl⟩), sub_zero]
  -- the primitive
  set κ := D - equivariantCoboundary (fun _ => (1 : Γ)) v
  have hκY : κ ∈ vanishingCochains (seamImage β Y)ᶜ 1 :=
    mem_relativeCochains_iff_forall.2 fun σ hσ => by
      have hs : ηs σ = 0 := by
        by_cases hσO : ∀ t, toMap σ t ∈ O
        · exact mem_relativeCochains_iff_forall.1 hηsY σ fun t => ⟨hσO t, hσ t⟩
        · exact Function.extend_apply' _ _ _ (by
            rintro ⟨τ, rfl⟩
            exact hσO fun t => hO ▸ ⟨_, rfl⟩)
      simp [κ, hv σ (Or.inr hσ), hs]
  have hκband : pullCochain bS κ = pullCochain bH η := funext fun τ => by
    rw [← hηs]
    show D _ - equivariantCoboundary (fun _ => (1 : Γ)) v _ = ηs _
    rw [hv _ (Or.inl fun t => hO ▸ ⟨_, rfl⟩)]
    exact sub_sub_cancel _ _
  set ψ := radialCochain l' - radialCochain l -
    equivariantCoboundary (fun _ => (1 : Γ)) (radialCochain v)
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := h.agree hr₂ hr₁ hY
    (vanishing_mono (compl_subset_compl.2 subset_union_right) hη) hκY hκband (ψ := ψ) (by
      show pullCochain _ (radialCochain l') - pullCochain _ (radialCochain l) -
        pullCochain _ (equivariantCoboundary (fun _ => (1 : Γ)) (radialCochain v)) = _
      rw [restrict_radialCochain, restrict_radialCochain, restrict_coboundary_radialCochain]
      rfl)
  set ι₁ := (ContinuousMap.id W).restrict (seamNhd β j j₂)
  have hι₁ : IsEmbedding ι₁ := IsEmbedding.subtypeVal
  have hj := h.isClosedEmbedding_ball.isEmbedding
  have hdiff : equivariantCoboundary a (φ' - φ) = 0 := by
    rw [← twistedCoboundary_apply, map_sub, twistedCoboundary_apply, twistedCoboundary_apply,
      hφ.1, hφ'.1, sub_self]
  have hθ₁ : equivariantCoboundary a (extendCochain ι₁ (pullCochain r η)) - (φ' - φ) ∈
      vanishingCochains (seamNhd β j j₂) 2 := by
    have e : ∀ {x₀} {φ₀ : singularCochain W (MonoidAlgebra ℂ Γ) 2},
        φ₀ - extendCochain ι₁ (pullCochain r x₀) ∈
        vanishingCochains (seamNhd β j j₂) 2 → pullCochain ι₁ φ₀ = pullCochain r x₀ := by
      intro x₀ φ₀ h₀
      have h₀' := (mem_vanishingCochains_iff_restrict _).1 h₀
      change pullCochain ι₁ φ₀ - pullCochain ι₁ (extendCochain ι₁ (pullCochain r x₀)) = 0 at h₀'
      rwa [Rho.pullCochain_extendCochain hι₁, sub_eq_zero] at h₀'
    rw [mem_vanishingCochains_iff_restrict]
    show pullCochain ι₁ (equivariantCoboundary a _) - (pullCochain ι₁ φ' - pullCochain ι₁ φ) = 0
    rw [← equivariantCoboundary_pullCochain, Rho.pullCochain_extendCochain hι₁, hra,
      equivariantCoboundary_pullCochain, hd, e hφ'.2.1, e hφ.2.1]
    exact sub_self _
  have hθ₂ : equivariantCoboundary a (extendCochain j ψ) - (φ' - φ) ∈
      vanishingCochains (range j₂)ᶜ 2 := by
    have hsub : (range j₂)ᶜ ⊆ range j := fun p hp =>
      (h.union_range.symm.subset (mem_univ p)).resolve_right hp
    have e : equivariantCoboundary a (extendCochain j ψ) -
        (extendCochain j (equivariantCoboundary (fun _ => (1 : Γ)) (radialCochain l')) -
          extendCochain j (equivariantCoboundary (fun _ => (1 : Γ)) (radialCochain l))) ∈
        vanishingCochains (range j) 2 := by
      rw [Rho.mem_vanishingCochains_range_iff hj]
      show pullCochain j (equivariantCoboundary a (extendCochain j ψ)) -
        (pullCochain j (extendCochain j _) - pullCochain j (extendCochain j _)) = 0
      rw [← equivariantCoboundary_pullCochain, Rho.pullCochain_extendCochain hj,
        Rho.pullCochain_extendCochain hj, Rho.pullCochain_extendCochain hj, haj,
        ← twistedCoboundary_apply, map_sub, map_sub, twistedCoboundary_apply,
        twistedCoboundary_apply, twistedCoboundary_apply,
        twistedCoboundary_twistedCoboundary (fun _ => one_mul 1), sub_zero, sub_self]
    convert sub_mem_vanishing (vanishing_mono hsub e)
      (sub_mem_vanishing hφ'.2.2.1 hφ.2.2.1) using 1
    abel
  have hθ₃ : φ' - φ ∈ vanishingCochains (support β j j₂ Y)ᶜ 2 :=
    sub_mem_vanishing
      (vanishing_mono (compl_subset_compl.2 (support_mono hYZ')) hφ'.2.2.2)
      (vanishing_mono (compl_subset_compl.2 (support_mono hYZ)) hφ.2.2.2)
  obtain ⟨θ, hθ, hθd⟩ := exists_primitive_of_three ha (h.cover hY) hdiff hθ₁ hθ₂ hθ₃ h₁₂ h₁₃ h₂₃
  exact ⟨θ, vanishing_mono (h.disjoint_boundary_support hY).subset_compl_right hθ, hθd⟩

end FarTopology.Rank.Base

end
