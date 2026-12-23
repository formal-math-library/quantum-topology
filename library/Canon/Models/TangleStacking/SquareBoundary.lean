import Canon.Models.InvarianceOfDomain.Final

open Set Topology
open scoped unitInterval

namespace TangleStacking

/-- A point of the square lies in the open square: both coordinates strictly between `0` and
`1`. -/
def InOpenSquare (p : I × I) : Prop := (p.1 : ℝ) ∈ Ioo 0 1 ∧ (p.2 : ℝ) ∈ Ioo 0 1

/-- A point of the square lies on its boundary: one coordinate is `0` or `1`. -/
def OnSquareBoundary (p : I × I) : Prop := p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1

/-- A map of the square read as a map of the plane, through `projIcc` on both coordinates. -/
noncomputable def planeExt (ρ : I × I → I × I) (x : ℝ × ℝ) : ℝ × ℝ :=
  (((ρ (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2)).1 : ℝ),
    ((ρ (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2)).2 : ℝ))

/-- A point of `I` lies strictly between `0` and `1` exactly when it is neither `0` nor `1`. -/
theorem mem_Ioo_iff_ne (x : I) : (x : ℝ) ∈ Ioo 0 1 ↔ x ≠ 0 ∧ x ≠ 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at h0
      simp at h0
    · rw [h] at h1
      simp at h1
  · rintro ⟨h0, h1⟩
    have a : (x : ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
    have b : (x : ℝ) ≠ 1 := fun h => h1 (Subtype.ext h)
    exact ⟨lt_of_le_of_ne x.2.1 (Ne.symm a), lt_of_le_of_ne x.2.2 b⟩

/-- A point of the square lies on the boundary exactly when it is not in the open square. -/
theorem onSquareBoundary_iff (p : I × I) : OnSquareBoundary p ↔ ¬ InOpenSquare p := by
  rw [InOpenSquare, mem_Ioo_iff_ne, mem_Ioo_iff_ne, OnSquareBoundary]
  tauto

/-- A homeomorphism of the square maps the open square into itself (invariance of domain). -/
theorem inOpenSquare_apply (ρ : I × I ≃ₜ I × I) {p : I × I} (hp : InOpenSquare p) :
    InOpenSquare (ρ p) := by
  set U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hρc : Continuous fun x : ℝ × ℝ =>
      ρ (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2) :=
    ρ.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))
  have hc : Continuous (planeExt ρ) :=
    (continuous_subtype_val.comp (continuous_fst.comp hρc)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp hρc))
  have hval : ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 → ((projIcc 0 1 zero_le_one y : I) : ℝ) = y :=
    fun hy => by rw [projIcc_of_mem _ (Ioo_subset_Icc_self hy)]
  have hi : InjOn (planeExt ρ) U := by
    intro x hx y hy hxy
    have h1 : ρ (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2) =
        ρ (projIcc 0 1 zero_le_one y.1, projIcc 0 1 zero_le_one y.2) := by
      simp only [planeExt, Prod.mk.injEq] at hxy
      exact Prod.ext (Subtype.ext hxy.1) (Subtype.ext hxy.2)
    have h2 := ρ.injective h1
    simp only [Prod.mk.injEq] at h2
    have e1 := congrArg Subtype.val h2.1
    have e2 := congrArg Subtype.val h2.2
    rw [hval hx.1, hval hy.1] at e1
    rw [hval hx.2, hval hy.2] at e2
    exact Prod.ext e1 e2
  have hV : IsOpen (planeExt ρ '' U) :=
    InvarianceOfDomain.isOpen_image_of_injOn rfl hU hc.continuousOn hi
  have hsub : planeExt ρ '' U ⊆ Icc (0 : ℝ) 1 ×ˢ Icc 0 1 := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨(ρ _).1.2, (ρ _).2.2⟩
  have hint := interior_maximal hsub hV
  rw [interior_prod_eq, interior_Icc] at hint
  have hx : ((p.1 : ℝ), (p.2 : ℝ)) ∈ U := hp
  have hmem := hint ⟨_, hx, rfl⟩
  have hq : planeExt ρ ((p.1 : ℝ), (p.2 : ℝ)) = (((ρ p).1 : ℝ), ((ρ p).2 : ℝ)) := by
    simp only [planeExt, projIcc_val]
  rw [hq] at hmem
  exact hmem

/-- A homeomorphism of the square keeps the open square: `ρ p` is in it exactly when `p` is. -/
theorem inOpenSquare_apply_iff (ρ : I × I ≃ₜ I × I) (p : I × I) :
    InOpenSquare (ρ p) ↔ InOpenSquare p := by
  refine ⟨fun h => ?_, inOpenSquare_apply ρ⟩
  have := inOpenSquare_apply ρ.symm h
  rwa [Homeomorph.symm_apply_apply] at this

/-- **A homeomorphism of the square maps boundary to boundary**: `ρ p` lies on the boundary of
`I × I` exactly when `p` does. -/
theorem onSquareBoundary_apply_iff (ρ : I × I ≃ₜ I × I) (p : I × I) :
    OnSquareBoundary (ρ p) ↔ OnSquareBoundary p := by
  rw [onSquareBoundary_iff, onSquareBoundary_iff, inOpenSquare_apply_iff]

end TangleStacking
