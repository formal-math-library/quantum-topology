/-
Closed surfaces of flags have charts from the plane.
-/
import Canon.Lemmas.Links5.Proofs.FlagSphere
import Canon.Lemmas.NormalSurfaces.Surface.PlaneChart

/-!
# Charts of surfaces of flags

The triangles of the flags at a vertex of a closed surface are joined across their sides, so every
point of the space of the surface has a chart from the plane.

## Main results

* `Links5.exists_chart_flagSpace`.
-/

open Set Topology NormalSurfaces FlagSurface

namespace Links5

variable {Φ : Type} [Fintype Φ] {s : Fin 3 → Equiv.Perm Φ}

/-- Triangles with a common vertex are joined across their sides. -/
theorem joinedCorners_trianglePresentation (hs : ∀ i x, s i (s i x) = x) (hne : ∀ i x, s i x ≠ x) :
    JoinedCorners (trianglePresentation hs hne) univ := by
  set P := trianglePresentation hs hne with hP
  let R : P.Side × Bool → P.Side × Bool → Prop :=
    fun c d => d = cornerSwap P c ∨ d = glueEnd P univ c
  have hR : Std.Symm R := ⟨by
    rintro c d (rfl | rfl)
    · exact Or.inl (cornerSwap_cornerSwap c).symm
    · exact Or.inr (glueEnd_glueEnd (mem_univ _)).symm⟩
  have hsymm : ∀ {c d}, Relation.ReflTransGen R c d → Relation.ReflTransGen R d c :=
    fun {c d} => (Relation.ReflTransGen.stdSymm (r := R)).symm c d
  let B : Φ → Fin 3 → Bool → P.Side × Bool := fun x l b => (⟨x, l⟩, b)
  have hA : ∀ x l, cornerSwap P (B x l true) = B x (l + 1) false := fun x l => rfl
  have hglue : ∀ x l b, glueEnd P univ (B x l b) = B (s (l + 2) x) l b := fun x l b => by
    rw [glueEnd_of_mem (mem_univ _)]
    exact Prod.ext rfl (Bool.xor_false b)
  have hpt : ∀ x l, endPoint P (B x l false) 0 = FlagSpace.point s x (sidePoint l 0) := fun x l =>
    congrArg (FlagSpace.point s x)
      (exists_triangle.choose_spec.2.2.2.2 l 0 (left_mem_Icc.2 zero_le_one))
  have hstep : ∀ x (l i : Fin 3), i ≠ l →
      Relation.ReflTransGen R (B x l false) (B (s i x) l false) := by
    intro x l i hi
    obtain rfl | rfl : i = l + 2 ∨ i = l + 1 := by omega
    · exact .single (.inr (hglue x l false).symm)
    · have h1 : l + 2 + 1 = l := by omega
      have h2 : l + 2 + 2 = l + 1 := by omega
      have e : ∀ y, cornerSwap P (B y (l + 2) true) = B y l false := fun y => by rw [hA, h1]
      refine .head (b := B x (l + 2) true) (.inl ?_) (.head (.inr rfl) (.single (.inl ?_)))
      · rw [← e, cornerSwap_cornerSwap]
      · rw [hglue, h2, e]
  have hjoin : ∀ x y l, SharesCells s (sidePoint l 0).1 x y →
      Relation.ReflTransGen R (B x l false) (B y l false) := by
    intro x y l h
    induction h with
    | rel x y h =>
      obtain ⟨i, hi, rfl⟩ := h
      refine hstep x l i fun e => ?_
      rw [sidePoint_apply _ (left_mem_Icc.2 zero_le_one), if_pos e] at hi
      norm_num at hi
    | refl x => exact .refl
    | symm x y _ ih => exact hsymm ih
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  have hend : ∀ e : P.Side × Bool, ∃ x l, Relation.ReflTransGen R e (B x l false) ∧
      endPoint P e 0 = FlagSpace.point s x (sidePoint l 0) := by
    rintro ⟨⟨x, (l : Fin 3)⟩, _ | _⟩
    · exact ⟨x, l, .refl, hpt x l⟩
    · refine ⟨x, l + 1, .single (Or.inl (hA x l).symm), ?_⟩
      refine Eq.trans ?_ (hpt x _)
      show P.point _ (1 - 0) = P.point _ 0
      rw [sub_zero]
      exact P.point_one _
  intro e e' _ _ hee'
  obtain ⟨x, l, hx, hxe⟩ := hend e
  obtain ⟨y, m, hy, hye⟩ := hend e'
  obtain ⟨hlm, hxy⟩ := FlagSpace.point_eq_point_iff.1 (hxe.symm.trans (hee'.trans hye))
  obtain rfl : l = m := by
    have e := congrFun (congrArg Subtype.val hlm) l
    rw [sidePoint_apply _ (left_mem_Icc.2 zero_le_one),
      sidePoint_apply _ (left_mem_Icc.2 zero_le_one)] at e
    by_contra hne
    simp [hne] at e
  exact hx.trans ((hjoin x y l hxy).trans (hsymm hy))

/-- **Every point of a closed surface of flags has a chart from the plane.** -/
theorem exists_chart_flagSpace {r₀ r₁ r₂ : Equiv.Perm Φ} (h : IsFlagSurface r₀ r₁ r₂)
    (p : FlagSpace ![r₀, r₁, r₂]) :
    ∃ e : OpenPartialHomeomorph (FlagSpace ![r₀, r₁, r₂]) ℂ, p ∈ e.source := by
  have hc : carrier (surfacePresentation h) univ = univ := eq_univ_of_forall fun x => by
    obtain ⟨i, z, hz, hx⟩ := (surfacePresentation h).cover x
    exact ⟨i, trivial, z, hz, hx⟩
  let f : FlagSpace ![r₀, r₁, r₂] ≃ₜ carrier (surfacePresentation h) univ :=
    ((Homeomorph.setCongr hc).trans (Homeomorph.Set.univ _)).symm
  obtain ⟨e, he⟩ := exists_planeChart_univ (joinedCorners_trianglePresentation _ _) (f p)
  exact ⟨f.toOpenPartialHomeomorph.trans e.symm, mem_univ _, he⟩

end Links5
