/-
Arcs between two gaps of a region that no side of the region joins.
-/
import Canon.Lemmas.StableMappingClass.ArcComplex.BipartiteFamily
import Canon.Lemmas.StableMappingClass.ArcComplex.ChordExistence
import Canon.Lemmas.StableMappingClass.ArcComplex.Gaps
import Canon.Lemmas.StableMappingClass.Chord.Extension
import Canon.Lemmas.StableMappingClass.Connectivity.Tools

/-!
# The pure case of a pair of gaps

Let two gaps of a system of arcs lie in one region, with lifts `o₀` and `o₁` in the lift `R` of
the region.  If no side of `R` joins the orbits of these, the arcs outside the system from the one
gap to the other are the orbits of all simple chords between the orbits, and the complex of all
systems of such arcs is acyclic in every degree.

## Main results

* `acyclicUpTo_allSystems_of_pure`: the pure half of `PairsAcyclicOrSlide`.
-/

namespace StableMappingClass.Chord

open Connectivity

universe u v

variable {π : Type v} {P : Type u} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {hS : IsSurface H Q}
variable {ρ : Finset (arcData hS).Arc}

/-- A chord of a system between two points of a region has one side empty in it. -/
theorem IsRegion.isNext_or_isNext {E : Set (Sym2 P)} {R : Set P} (hR : IsRegion Q E R) {x y : P}
    (hne : x ≠ y) (hxy : s(x, y) ∈ E) (hx : x ∈ R) (hy : y ∈ R) :
    IsNext R x y ∨ IsNext R y x := by
  by_contra hcon
  simp only [IsNext, hx, hy, hne, hne.symm, ne_eq, not_false_eq_true, true_and, not_or, not_forall,
    not_not, exists_prop] at hcon
  obtain ⟨⟨z, hz, hxzy⟩, w, hw, hywx⟩ := hcon
  exact hR.isUnseparated.not_linked hz hw hxy (.inl ⟨hxzy, hywx⟩)

variable {c₀ c₁ : (arcData hS).Gap}

open scoped Classical in
/-- If two gaps of one region do not follow each other round it, in either order, the systems of
arcs between them form an acyclic complex in all degrees. -/
theorem acyclicUpTo_allSystems_of_pure {gen : Set P → ℕ} (hgen : IsRegionGenus H Q gen)
    (hbound : ∃ B, ∀ ρ, (arcData hS).IsSystem ρ → ρ.card ≤ B)
    (hρ : (arcData hS).IsSystem ρ) (hc₀ : (arcData hS).IsGap ρ c₀)
    (hc₁ : (arcData hS).IsGap ρ c₁) (hne : c₀ ≠ c₁)
    (hreg : setOrbit H (gapSet ρ c₀) = setOrbit H (gapSet ρ c₁))
    (hpure₀ : ¬IsJoinedBySide ρ c₀ c₁)
    (hpure₁ : ¬IsJoinedBySide ρ c₁ c₀) (n : ℤ) :
    AcyclicUpTo ((arcModel hS hgen hbound).allSystems ρ {c₀} {c₁}) n := by
  obtain ⟨g, hg, hgR⟩ := exists_smul_of_setOrbit_eq hreg.symm
  set R := gapSet ρ c₀ with hRdef
  have hA := hS.toIsActing
  have hsys := isSystem_chordsOf hS hρ
  have hi₀ : IsOver ρ R c₀ (base c₀.1) := isOver_base ρ c₀
  have hi₁ : IsOver ρ R c₁ (g • base c₁.1) := ⟨g, hg, rfl, hgR⟩
  -- no point over one of the gaps follows a point over the other
  have hside : ∀ {x y}, IsOver ρ R c₀ x → IsOver ρ R c₁ y → ¬IsNext R x y ∧ ¬IsNext R y x := by
    intro x y hx hy
    refine ⟨fun h => hpure₀ ⟨x, y, hx, hy, h⟩, fun h => hpure₁ ?_⟩
    have back : ∀ {c p}, IsOver ρ R c p → IsOver ρ (gapSet ρ c₁) c (g⁻¹ • p) := by
      rintro c p ⟨j, hj, rfl, hjR⟩
      refine ⟨g⁻¹ * j, H.mul_mem (H.inv_mem hg) hj, mul_smul _ _ _, ?_⟩
      rw [show ((g⁻¹ * j) • · : P → P) = (g⁻¹ • ·) ∘ (j • ·) from funext fun z => mul_smul _ _ z,
        Set.image_comp, hjR, ← hgR, Set.image_image]
      simp
    refine ⟨g⁻¹ • y, g⁻¹ • x, back hy, back hx, (back hy).mem, (back hx).mem,
      fun e => h.2.2.1 (MulAction.injective g⁻¹ e), fun z hz hb => ?_⟩
    have hzR : g • z ∈ R := hgR ▸ Set.mem_image_of_mem _ hz
    have hQ : ∀ {w}, w ∈ R → w ∈ Q := fun hw => hw.1
    refine h.2.2.2 _ hzR ?_
    have := hA.between_smul g hg _ (hA.smul_mem _ (H.inv_mem hg) y (hQ h.1)) _ hz.1 _
      (hA.smul_mem _ (H.inv_mem hg) x (hQ h.2.1)) hb
    rwa [smul_inv_smul, smul_inv_smul] at this
  have hxy : base c₀.1 ≠ g • base c₁.1 := IsOver.ne hρ hc₀ hc₁ hne hi₀ hi₁
  -- the region and its group
  have hthree : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ base c₀.1 ∧ b ≠ base c₀.1 ∧ a ≠ b := by
    have h := (hside hi₀ hi₁).1
    simp only [IsNext, hi₀.mem, hi₁.mem, ne_eq, hxy, not_false_eq_true, true_and, not_forall,
      not_not, exists_prop] at h
    obtain ⟨z, hz, hb⟩ := h
    exact ⟨_, hi₁.mem.1, z, hz.1, hxy.symm, hb.ne_left.symm, hb.ne_right.symm⟩
  have hR : IsRegion Q (chordsOf ρ) R :=
    isRegion_gapRegion hS hsys (isEssentialSystem_chordsOf hA ρ) (base_mem _) (gapLow_lower hc₀)
      hthree
  set K := regionGroup H R
  have horb : ∀ k ∈ K, k • base c₀.1 ≠ g • base c₁.1 := fun k hk =>
    IsOver.ne hρ hc₀ hc₁ hne (hi₀.smul hk) hi₁
  have hover : ∀ c ∈ regionFamily ρ R c₀ c₁, ∀ x ∈ c, x ∈ R := by
    rintro _ ⟨x, y, rfl, hx, hy, -⟩ z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    exacts [hx.mem, hy.mem]
  have hmem : ∀ k ∈ K, ∀ l ∈ K, IsSimple K s(k • base c₀.1, l • g • base c₁.1) →
      s(k • base c₀.1, l • g • base c₁.1) ∈ regionFamily ρ R c₀ c₁ := by
    intro k hk l hl hsim
    have hx := hi₀.smul hk
    have hy := hi₁.smul hl
    have hne' := IsOver.ne hρ hc₀ hc₁ hne hx hy
    obtain ⟨hn₀, hn₁⟩ := hside hx hy
    refine ⟨_, _, rfl, hx, hy, hne', hsim, fun a b hab => ?_, fun h =>
      (hR.isNext_or_isNext hne' h hx.mem hy.mem).elim hn₀ hn₁⟩
    simp only [IsNext, hx.mem, hy.mem, ne_eq, hne', hne'.symm, not_false_eq_true, true_and,
      not_forall, not_not, exists_prop] at hn₀ hn₁
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨z, hz, hzb⟩ := hn₀
      exact ⟨z, hR.subset hz, hzb⟩
    · obtain ⟨z, hz, hzb⟩ := hn₁
      exact ⟨z, hR.subset hz, hzb⟩
  obtain ⟨E₀, hE₀⟩ := hS.exists_polygonal
  obtain ⟨E, hEp, hsub, -⟩ := hsys.exists_polygonal hS hE₀
  obtain ⟨k, hk, hsim⟩ :=
    (hR.isSurface hS hsys hEp hsub).exists_isSimple hi₀.mem hi₁.mem horb
  refine acyclic_allSystems_of_loopFaces hρ hR hc₀ hc₁ rfl ?_
  refine acyclic_bipartiteFaces (hR.isActing hA) hi₀.mem hi₁.mem horb ?_
    (fun c hc => by obtain ⟨x, y, -, -, -, -, hsim, -⟩ := hc; exact hsim) hmem
    (fun p q r t hpq hrt => ?_) ?_ _
  · rintro _ ⟨x, y, rfl, hx, hy, -⟩
    obtain ⟨k, hk, rfl⟩ := hi₀.exists_smul_eq hx
    obtain ⟨l, hl, rfl⟩ := hi₁.exists_smul_eq hy
    exact ⟨k, hk, l, hl, rfl⟩
  · have hQ : ∀ c ∈ regionFamily ρ R c₀ c₁, ∀ x ∈ c, x ∈ Q := fun c hc x hx =>
      hR.subset (hover c hc x hx)
    exact (finite_setOf_linked_smul hA hEp (hQ _ hpq p (Sym2.mem_mk_left p q))
      (hQ _ hpq q (Sym2.mem_mk_right p q)) (hQ _ hrt r (Sym2.mem_mk_left r t))
      (hQ _ hrt t (Sym2.mem_mk_right r t))).subset fun j hj => ⟨hj.1.1, linked_comm.mp hj.2⟩
  · refine ⟨_, hmem k hk 1 K.one_mem ?_⟩
    rwa [one_smul]

end StableMappingClass.Chord
