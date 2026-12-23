/-
A crosscut of a closed disc cuts it into two closed discs.
-/
import Canon.Lemmas.MarkedSurface.StateSum.DiskTangle
import Canon.Lemmas.MarkedSurface.CrosscutSchoenflies
import Canon.Lemmas.MarkedSurface.TorusDoubleLoop
import Canon.Lemmas.Jordan.DiscNormal

/-!
# Crosscuts of a disc

A closed disc `B` of a Hausdorff space, with boundary circle `Γ`, is cut by an arc `σ` that lies
in `B` and meets `Γ` exactly in its two end points: the end points divide `Γ` into two arcs, each
of which bounds with `σ` a closed disc; the two discs cover `B` and meet exactly in `σ`, and
their interiors are open when that of `B` is.  The statement is carried to the closed unit disc
by the parametrisation of `B`, where it is the theta-curve theorem together with the Schoenflies
theorem.

## Main results

* `MarkedSurface.isDisk_cell`: the closed Jordan domain of a Jordan curve in the plane is a closed
  disc bounded by the curve.
* `MarkedSurface.exists_isCut_sphere`: an arc in the closed unit disc that meets the unit circle
  exactly in its end points is a crosscut of the unit circle.
* `MarkedSurface.IsDisk.isJordanCurve_image`: the image of the boundary circle of a disc under
  a map to the plane that is continuous and injective on the disc is a Jordan curve.
* `MarkedSurface.IsDisk.exists_param`: the parametrisation of a closed disc as a map of the plane
  with an inverse, which maps open subsets of the open unit disc onto open sets when the interior
  of the disc is open.
* `MarkedSurface.IsDisk.exists_isDisk_of_crosscut`: a crosscut of a disc cuts it into two discs.
-/

open Set Topology Metric

namespace MarkedSurface

/-- The closed Jordan domain of a Jordan curve in the plane is a closed disc, bounded by the
curve. -/
theorem isDisk_cell {J : Set ℂ} (hJ : Jordan.IsJordanCurve J) : IsDisk (Jordan.cell J) J := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  obtain ⟨f, hf, hfC, hfr⟩ := Jordan.exists_isEmbedding_closedBall hγ hinj
  exact ⟨f, hf, hfr, hfC⟩

/-- The closed Jordan domain of the unit circle is the closed unit disc. -/
theorem cell_sphere : Jordan.cell (sphere (0 : ℂ) 1) = closedBall 0 1 := by
  rw [Jordan.cell, Jordan.inside_sphere one_pos]
  exact ball_union_sphere

/-- An arc in the closed unit disc that meets the unit circle exactly in its end points is a
crosscut of the unit circle. -/
theorem exists_isCut_sphere {L : Set ℂ} {p q : ℂ} (hL : Jordan.IsArc L p q)
    (hLB : L ⊆ closedBall 0 1) (hLS : L ∩ sphere 0 1 = {p, q}) :
    ∃ J₁ J₂ : Set ℂ, Jordan.IsCut (sphere 0 1) J₁ J₂ L p q := by
  have hp : p ∈ sphere (0 : ℂ) 1 := (hLS ▸ mem_insert p {q} : p ∈ L ∩ sphere 0 1).2
  have hq : q ∈ sphere (0 : ℂ) 1 :=
    (hLS ▸ mem_insert_of_mem p (mem_singleton q) : q ∈ L ∩ sphere 0 1).2
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ :=
    (Jordan.isJordanCurve_sphere one_pos).exists_arcs hp hq hL.ne
  refine ⟨J₁, J₂, Jordan.isJordanCurve_sphere one_pos, h₁, h₂, hun, hint, hL, fun z hz => ?_⟩
  rw [Jordan.inside_sphere one_pos]
  by_cases hzs : z ∈ sphere (0 : ℂ) 1
  · exact Or.inr (hLS ▸ ⟨hz, hzs⟩)
  · refine Or.inl (mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hLB hz)) ?_))
    exact fun h => hzs (mem_sphere_zero_iff_norm.2 h)

variable {S : Type*} [TopologicalSpace S]

/-- The boundary circle of a closed disc of any space lies in the disc. -/
theorem IsDisk.circle_subset_disc {B Γ : Set S} (hB : IsDisk B Γ) : Γ ⊆ B := by
  obtain ⟨f, -, rfl, rfl⟩ := hB
  exact image_subset_range _ _

/-- The image of the boundary circle of a closed disc under a map to the plane that is continuous
and injective on the disc is a Jordan curve. -/
theorem IsDisk.isJordanCurve_image {B Γ : Set S} (hB : IsDisk B Γ) {ψ : S → ℂ}
    (hψc : ContinuousOn ψ B) (hψi : InjOn ψ B) : Jordan.IsJordanCurve (ψ '' Γ) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hB
  have hmem : ∀ ζ : Circle, (ζ : ℂ) ∈ closedBall (0 : ℂ) 1 := fun ζ =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le
  refine ⟨fun ζ => ψ (f ⟨ζ, hmem ζ⟩), ?_, ?_, ?_⟩
  · exact hψc.comp_continuous (hf.continuous.comp (continuous_subtype_val.subtype_mk hmem))
      fun ζ => mem_range_self _
  · intro ζ ζ' h
    have h1 := hf.injective (hψi (mem_range_self _) (mem_range_self _) h)
    exact Circle.coe_injective (Subtype.mk.inj h1)
  · ext z
    constructor
    · rintro ⟨ζ, rfl⟩
      exact ⟨_, ⟨⟨ζ, hmem ζ⟩, Circle.norm_coe ζ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, rfl⟩

/-- **The parametrisation of a disc as a map of the plane.**  A closed disc `B` with boundary
circle `Γ` is the image of the closed unit disc under a map `φ` of the plane which is continuous
on the closed unit disc, maps the unit circle onto `Γ`, and has an inverse `ψ` that is continuous
on `B`.  If the interior of `B` is open, `φ` maps open subsets of the open unit disc onto open
sets. -/
theorem IsDisk.exists_param {B Γ : Set S} (hB : IsDisk B Γ) :
    ∃ (φ : ℂ → S) (ψ : S → ℂ), ContinuousOn φ (closedBall 0 1) ∧ ContinuousOn ψ B ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ψ (φ z) = z) ∧ (∀ x ∈ B, φ (ψ x) = x) ∧
      (∀ x ∈ B, ψ x ∈ closedBall (0 : ℂ) 1) ∧ φ '' closedBall 0 1 = B ∧
      φ '' sphere 0 1 = Γ ∧
      (IsOpen (B \ Γ) → ∀ U : Set ℂ, IsOpen U → U ⊆ ball 0 1 → IsOpen (φ '' U)) := by
  classical
  obtain ⟨f, hf, hfB, hfΓ⟩ := hB
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have : Nonempty (closedBall (0 : ℂ) 1) := ⟨⟨0, h0⟩⟩
  set φ : ℂ → S := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else f ⟨0, h0⟩ with hφ
  set ψ : S → ℂ := fun x => (Function.invFun f x : closedBall (0 : ℂ) 1) with hψ
  have hφf : ∀ w : closedBall (0 : ℂ) 1, φ w = f w := fun w => by
    simp only [hφ, dif_pos w.2]
  have hψf : ∀ w : closedBall (0 : ℂ) 1, ψ (f w) = w := fun w => by
    simp only [hψ, Function.leftInverse_invFun hf.injective w]
  have hψφ : ∀ z ∈ closedBall (0 : ℂ) 1, ψ (φ z) = z := fun z hz => by
    have h := hψf ⟨z, hz⟩
    rw [← hφf ⟨z, hz⟩] at h
    exact h
  have hφψ : ∀ x ∈ B, φ (ψ x) = x := by
    intro x hx
    rw [← hfB] at hx
    obtain ⟨w, rfl⟩ := hx
    rw [hψf, hφf]
  have hφc : ContinuousOn φ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (closedBall (0 : ℂ) 1).domRestrict φ = f := funext fun w => hφf w
    rw [h]
    exact hf.continuous
  have hφi : InjOn φ (closedBall 0 1) := by
    intro z hz w hw h
    have h' := congrArg ψ h
    rwa [hψφ z hz, hψφ w hw] at h'
  have hψc : ContinuousOn ψ B := by
    have h1 : ContinuousOn (Function.invFun f) B := by
      rw [hf.isInducing.continuousOn_iff]
      refine continuousOn_id.congr fun x hx => ?_
      rw [← hfB] at hx
      exact Function.invFun_eq hx
    exact continuous_subtype_val.comp_continuousOn h1
  have hφB : φ '' closedBall 0 1 = B := by
    rw [← hfB]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hφf ⟨z, hz⟩).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, w.2, hφf w⟩
  have hφΓ : φ '' sphere 0 1 = Γ := by
    rw [← hfΓ]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
      exact ⟨⟨z, hz'⟩, mem_sphere_zero_iff_norm.1 hz, (hφf ⟨z, hz'⟩).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, mem_sphere_zero_iff_norm.2 hw, hφf w⟩
  refine ⟨φ, ψ, hφc, hψc, hψφ, hφψ, fun x _ => (Function.invFun f x).2, hφB, hφΓ, ?_⟩
  -- the image of an open subset of the open unit disc is open
  intro hBo U hU hUb
  obtain ⟨t, ht, hft⟩ := hf.isInducing.isOpen_iff.1 (hU.preimage continuous_subtype_val)
  have h : φ '' U = t ∩ (B \ Γ) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzb := hUb hz
      have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hzb
      refine ⟨?_, hφB ▸ mem_image_of_mem φ hzc, ?_⟩
      · have h1 : (⟨z, hzc⟩ : closedBall (0 : ℂ) 1) ∈ f ⁻¹' t := hft ▸ hz
        rw [mem_preimage, ← hφf ⟨z, hzc⟩] at h1
        exact h1
      · rw [← hφΓ]
        rintro ⟨w, hw, hwz⟩
        have h2 := hφi (sphere_subset_closedBall hw) hzc hwz
        subst h2
        exact (mem_ball_zero_iff.1 hzb).ne (mem_sphere_zero_iff_norm.1 hw)
    · rintro ⟨hxt, hxB, -⟩
      rw [← hfB] at hxB
      obtain ⟨w, rfl⟩ := hxB
      have h1 : w ∈ Subtype.val ⁻¹' U := hft ▸ hxt
      exact ⟨w, h1, hφf w⟩
  rw [h]
  exact ht.inter hBo

variable [T2Space S]

/-- **A crosscut cuts a disc into two discs.**  An arc `σ` from `u` to `v` in a closed disc `B`
that meets the boundary circle `Γ` exactly in `u` and `v`: the circle is the union of two arcs
`Γ₁`, `Γ₂` from `u` to `v` with no other common point, `σ ∪ Γ₁` and `σ ∪ Γ₂` bound closed discs
`E₁`, `E₂` with union `B` and intersection `σ`, and the interiors of `E₁`, `E₂` are open if the
interior of `B` is. -/
theorem IsDisk.exists_isDisk_of_crosscut {B Γ σ : Set S} {u v : S} (hB : IsDisk B Γ)
    (hBo : IsOpen (B \ Γ)) (hσ : Jordan.IsArc σ u v) (hσB : σ ⊆ B) (hσΓ : σ ∩ Γ = {u, v}) :
    ∃ Γ₁ Γ₂ E₁ E₂ : Set S, Jordan.IsArc Γ₁ u v ∧ Jordan.IsArc Γ₂ u v ∧ Γ₁ ∪ Γ₂ = Γ ∧
      Γ₁ ∩ Γ₂ = {u, v} ∧ IsDisk E₁ (σ ∪ Γ₁) ∧ IsDisk E₂ (σ ∪ Γ₂) ∧ E₁ ∪ E₂ = B ∧
      E₁ ∩ E₂ = σ ∧ IsOpen (E₁ \ (σ ∪ Γ₁)) ∧ IsOpen (E₂ \ (σ ∪ Γ₂)) := by
  obtain ⟨φ, ψ, hφc, hψc, hψφ, hφψ, hψmem, hφB, hφΓ, hopen'⟩ := hB.exists_param
  have hopen := hopen' hBo
  have hφi : InjOn φ (closedBall 0 1) := LeftInvOn.injOn hψφ
  have hψi : InjOn ψ B := LeftInvOn.injOn hφψ
  -- the arc in the closed unit disc
  set L : Set ℂ := ψ '' σ with hL
  have hLarc : Jordan.IsArc L (ψ u) (ψ v) := hσ.image (hψc.mono hσB) (hψi.mono hσB)
  have hLB : L ⊆ closedBall 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hψmem x (hσB hx)
  have hφL : φ '' L = σ := by
    rw [hL, image_image]
    exact (image_congr fun x hx => hφψ x (hσB hx)).trans (image_id' σ)
  have hLS : L ∩ sphere 0 1 = {ψ u, ψ v} := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      have hxΓ : x ∈ Γ := by
        rw [← hφΓ]
        exact ⟨ψ x, hz, hφψ x (hσB hx)⟩
      have hxuv : x ∈ ({u, v} : Set S) := hσΓ ▸ ⟨hx, hxΓ⟩
      rcases hxuv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have key : ∀ x ∈ σ ∩ Γ, ψ x ∈ L ∩ sphere 0 1 := by
        rintro x ⟨hx, hxΓ⟩
        refine ⟨mem_image_of_mem ψ hx, ?_⟩
        rw [← hφΓ] at hxΓ
        obtain ⟨w, hw, rfl⟩ := hxΓ
        rwa [hψφ w (sphere_subset_closedBall hw)]
      rintro (rfl | rfl)
      · exact key u (hσΓ ▸ Or.inl rfl)
      · exact key v (hσΓ ▸ Or.inr rfl)
  obtain ⟨J₁, J₂, hcut⟩ := exists_isCut_sphere hLarc hLB hLS
  have hu : φ (ψ u) = u := hφψ u (hσB hσ.left_mem)
  have hv : φ (ψ v) = v := hφψ v (hσB hσ.right_mem)
  have hsub₁ : Jordan.cell (J₁ ∪ L) ⊆ closedBall 0 1 := cell_sphere ▸ hcut.cell_left_subset
  have hsub₂ : Jordan.cell (J₂ ∪ L) ⊆ closedBall 0 1 := cell_sphere ▸ hcut.cell_right_subset
  have hJ₁ : J₁ ⊆ closedBall 0 1 := fun z hz => sphere_subset_closedBall (hcut.left_subset hz)
  have hJ₂ : J₂ ⊆ closedBall 0 1 := fun z hz => sphere_subset_closedBall (hcut.right_subset hz)
  -- the interior of each of the two discs
  have hint : ∀ J' : Set ℂ, Jordan.IsJordanCurve (J' ∪ L) →
      Jordan.cell (J' ∪ L) ⊆ closedBall 0 1 → Jordan.inside (J' ∪ L) ⊆ ball 0 1 →
      IsOpen (φ '' Jordan.cell (J' ∪ L) \ (σ ∪ φ '' J')) := by
    intro J' hJ' hsub hin
    have h : φ '' Jordan.cell (J' ∪ L) \ (σ ∪ φ '' J') = φ '' Jordan.inside (J' ∪ L) := by
      rw [← hφL, ← image_union, union_comm L J',
        ← (hφi.mono hsub).image_sdiff_subset (Jordan.subset_cell _), Jordan.cell,
        union_sdiff_right, (Jordan.disjoint_inside _).sdiff_eq_left]
    rw [h]
    exact hopen _ hJ'.isOpen_inside hin
  refine ⟨φ '' J₁, φ '' J₂, φ '' Jordan.cell (J₁ ∪ L), φ '' Jordan.cell (J₂ ∪ L),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hcut.left.image (hφc.mono hJ₁) (hφi.mono hJ₁)
    rwa [hu, hv] at h
  · have h := hcut.right.image (hφc.mono hJ₂) (hφi.mono hJ₂)
    rwa [hu, hv] at h
  · rw [← image_union, hcut.union_eq, hφΓ]
  · rw [← hφi.image_inter hJ₁ hJ₂, hcut.inter_eq, image_pair, hu, hv]
  · have h := (isDisk_cell hcut.isJordanCurve_left).image_of_injOn (hφc.mono hsub₁)
      (hφi.mono hsub₁)
    rwa [image_union, hφL, union_comm (φ '' J₁) σ] at h
  · have h := (isDisk_cell hcut.isJordanCurve_right).image_of_injOn (hφc.mono hsub₂)
      (hφi.mono hsub₂)
    rwa [image_union, hφL, union_comm (φ '' J₂) σ] at h
  · rw [← image_union, hcut.cell_union, cell_sphere, hφB]
  · rw [← hφi.image_inter hsub₁ hsub₂, hcut.cell_inter_cell, hφL]
  · exact hint J₁ hcut.isJordanCurve_left hsub₁
      (Jordan.inside_sphere one_pos ▸ hcut.inside_left_subset)
  · exact hint J₂ hcut.isJordanCurve_right hsub₂
      (Jordan.inside_sphere one_pos ▸ hcut.inside_right_subset)

end MarkedSurface
