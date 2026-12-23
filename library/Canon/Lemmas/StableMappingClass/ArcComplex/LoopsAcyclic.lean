/-
The complex of loops at one gap of a region of positive genus is acyclic.
-/
import Canon.Lemmas.StableMappingClass.ArcComplex.Acyclic
import Canon.Lemmas.StableMappingClass.ArcComplex.Existence
import Canon.Lemmas.StableMappingClass.ArcComplex.Gaps
import Canon.Lemmas.StableMappingClass.Chord.GenusModel
import Canon.Lemmas.StableMappingClass.Connectivity.Tools

/-!
# Loops at a gap

For a system of arcs and a gap of a region of positive genus, the systems of arcs with both ends at
the gap form a complex that is acyclic in every degree: the chords of the region between lifts of
the gap are a family of loops at one marked point of a surface of positive genus, and such a
surface has a loop.

## Main results

* `loopsAcyclic_arcModel`: the input `LoopsAcyclic` for the arc model of a chord surface.
-/

universe u

namespace StableMappingClass.Chord

open Connectivity

variable {π P : Type u} [Group π] [MulAction π P] [LinearOrder P] {H : Subgroup π} {Q : Set P}
variable {hS : IsSurface H Q}

/-- A simple chord between points over a gap with points of the region on both sides is in the
family of the gap. -/
theorem mem_regionFamily_of_between {ρ : Finset (arcData hS).Arc} {R : Set P}
    {c : (arcData hS).Gap} (hR : IsRegion Q (chordsOf ρ) R) {p q z w : P} (hp : IsOver ρ R c p)
    (hq : IsOver ρ R c q) (hne : p ≠ q) (hsim : IsSimple (regionGroup H R) s(p, q)) (hz : z ∈ R)
    (hpzq : Between p z q) (hw : w ∈ R) (hqwp : Between q w p) :
    s(p, q) ∈ regionFamily ρ R c c :=
  ⟨p, q, rfl, hp, hq, hne, hsim,
    isEssential_of_between ⟨z, hR.subset hz, hpzq⟩ ⟨w, hR.subset hw, hqwp⟩,
    fun h => hR.unseparated hz hw _ h (crosses_mk.mpr (Or.inl ⟨hpzq, hqwp⟩))⟩

/-- **Loops at a gap.**  For the arc model of a chord surface with three marked points, the loops
at a gap of a region of positive genus form an acyclic complex. -/
theorem loopsAcyclic_arcModel (h3 : ∃ a ∈ Q, ∃ b ∈ Q, ∃ c ∈ Q, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hbound : ∃ B, ∀ ρ, (arcData hS).IsSystem ρ → ρ.card ≤ B) :
    (arcModel hS (isRegionGenus_genus hS) hbound).LoopsAcyclic AcyclicUpTo := by
  intro ρ hρ c hc hg n
  change (arcData hS).Gap at c
  change (arcData hS).IsSystem ρ at hρ
  change (arcData hS).IsGap ρ c at hc
  have hA := hS.toIsActing
  have hsys := isSystem_chordsOf hS hρ
  have hess := isEssentialSystem_chordsOf (hS := hS) hA ρ
  set R := gapSet ρ c
  set x := base c.1
  have hthree : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ x ∧ b ≠ x ∧ a ≠ b := by
    obtain ⟨a, ha, b, hb, d, hd, hab, hbd, had⟩ := h3
    by_cases h₁ : a = x
    · exact ⟨b, hb, d, hd, fun e => hab (h₁.trans e.symm), fun e => had (h₁.trans e.symm), hbd⟩
    by_cases h₂ : b = x
    · exact ⟨a, ha, d, hd, h₁, fun e => hbd (h₂.trans e.symm), had⟩
    exact ⟨a, ha, b, hb, h₁, h₂, hab⟩
  have hR : IsRegion Q (chordsOf ρ) R :=
    isRegion_gapRegion hS hsys hess (base_mem _) (gapLow_lower hc) hthree
  have hi : IsOver ρ R c x := isOver_base ρ c
  obtain ⟨E₀, hE₀⟩ := hS.exists_polygonal
  obtain ⟨E, hE, hsub, -⟩ := hsys.exists_polygonal hS hE₀
  have hRS := hR.isSurface hS hsys hE hsub
  replace hg : 1 ≤ genus (regionGroup H R) R := by
    change 1 ≤ orbitGenus (fun T => genus (regionGroup H T) T) (setOrbit H R) at hg
    rwa [orbitGenus_setOrbit (isRegionGenus_genus hS) hρ hR] at hg
  have hRthree : ∃ a ∈ R, ∃ b ∈ R, ∃ d ∈ R, a ≠ b ∧ b ≠ d ∧ a ≠ d := by
    obtain ⟨a, ha, b, hb, hax, hbx, hab⟩ :=
      exists_three_mem_gapRegion hS hsys hess (base_mem c.1) (gapLow_lower hc) hthree
    exact ⟨a, ha, b, hb, x, hi.mem, hab, hbx, hax⟩
  obtain ⟨g, hgK, hgx, hgess, hgsim⟩ := exists_loop_of_genus_pos hRS hRthree hg hi.mem
  obtain ⟨z, hz, hxz⟩ := hgess x (g • x) rfl
  obtain ⟨w, hw, hxw⟩ := hgess (g • x) x Sym2.eq_swap
  have hloop : s(x, g • x) ∈ regionFamily ρ R c c :=
    mem_regionFamily_of_between hR hi (hi.smul hgK) hgx.symm
      (fun h hh hcr => hgsim h hh (crosses_mk.mp hcr)) hz hxz hw hxw
  have hO : IsLoopFamily (regionGroup H R) R x (regionFamily ρ R c c) := by
    refine hRS.isLoopFamily hi.mem ?_ ?_ ?_ ?_
    · rintro p q ⟨a, b, e, ha, hb, -⟩
      rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hi.exists_smul_eq ha, hi.exists_smul_eq hb]
    · rintro p q ⟨a, b, e, -, -, hne, -⟩ rfl
      rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
    · rintro _ ⟨a, b, rfl, -, -, -, hsim, -⟩
      exact hsim
    · rintro k hk l hl hne hsim ⟨i, hiK, hb⟩ ⟨j, hjK, hb'⟩
      exact mem_regionFamily_of_between hR (hi.smul hk) (hi.smul hl) hne hsim
        (hRS.smul_mem i hiK x hi.mem) hb (hRS.smul_mem j hjK x hi.mem) hb'
  classical
  exact acyclic_allSystems_of_loopFaces hρ hR hc hc rfl (hO.acyclic ⟨_, hloop⟩ _)

end StableMappingClass.Chord
