/-
Chords on given ribbons of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordVertices
import Canon.Lemmas.RibbonGraph.EvalLaws.ErasureDiamond
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponExists

/-!
# Chords on given ribbons

Each of finitely many ribbons that are directed as their parametrisation has a chord of a square
directed upwards, and the squares can be taken disjoint.

## Main results

* `RibbonGraphB.Diagram.exists_hasChords`: the chords exist.
* `RibbonGraphB.Diagram.HasChord.recolour`: a chord of a diagram with other colours.
-/

open CategoryTheory MonoidalCategory Set
open scoped Topology ContDiff

noncomputable section

universe v' u' w v u

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A chord of a diagram is one of every diagram with the same ribbons and squares, whose colours
may be others. -/
theorem HasChord.recolour {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C']
    [RightRigidCategory C'] {A' B' : Boundary C'} {D : Diagram A B} {D' : Diagram A' B'}
    {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {x₀ x₁ : ℝ} {X : C} {up : Bool} (h : D.HasChord κ x₀ x₁ X up) {X' : C'}
    (hpl : ∀ c', ∃ c, ∀ q ∈ unitSquare, D'.plaque c' q = D.plaque c q)
    (hfig : ∀ z ∈ D'.figure.1, ∃ Z, (z.1, z.2.1, z.2.2.1, Z) ∈ D.figure.1)
    (hfig' : ∀ z ∈ D.figure.1, ∃ Z, (z.1, z.2.1, z.2.2.1, Z) ∈ D'.figure.1)
    (hcol : ∀ z ∈ D'.figure.1, ∀ top, z.1 = κ (chord x₀ x₁ (level top)) → z.2.2.2 = X') :
    D'.HasChord κ x₀ x₁ X' up where
  contDiff := h.contDiff
  upward := h.upward
  immersion := h.immersion
  injOn := h.injOn
  mem_openCube := h.mem_openCube
  ne_plaque q hq c' q' hq' := by
    obtain ⟨c, hc⟩ := hpl c'
    rw [hc q' hq']
    exact h.ne_plaque q hq c q' hq'
  mem₀ := h.mem₀
  mem₁ := h.mem₁
  meets z hz q hq e := by
    obtain ⟨Z, hZ⟩ := hfig z hz
    exact h.meets _ hZ q hq e
  chord_mem q hq := by
    obtain ⟨z, hz, e⟩ := h.chord_mem q hq
    obtain ⟨Z, hZ⟩ := hfig' z hz
    exact ⟨_, hZ, e⟩
  front z hz q hq e := by
    obtain ⟨Z, hZ⟩ := hfig z hz
    exact h.front _ hZ q hq e
  foot z hz top e := by
    obtain ⟨Z, hZ⟩ := hfig z hz
    exact ⟨hcol z hz top e, (h.foot _ hZ top e).2⟩

/-- The arc of a cut that leads upwards along a ribbon directed as its parametrisation is a chord
directed upwards. -/
theorem Cut.hasChord {D : Diagram A B} (x : D.Cut) (hx : x.IsChord) (hup : x.up = true)
    (hdir : D.graph.dir x.r = true) :
    D.HasChord x.square x.xbot x.xtop (D.colouring.ribbon x.r) true := by
  obtain ⟨X, up, h, -⟩ := (x.isErasure_diagram hx).hasChord
  rw [x.plaque_coupon] at h
  have hlo : x.lo ∈ Icc (0 : ℝ) 1 := ⟨x.lo_pos.le, (x.lo_lt_hi.trans x.hi_lt_one).le⟩
  have hbot : x.xbot = x.xin := by simp [Cut.xbot, hup]
  have hent : x.square (x.xbot, 0) = D.strand x.r x.lo := by
    rw [hbot]
    simpa [hup, level] using x.square_entry
  have hc : chord x.xbot x.xtop (level false) = (x.xbot, 0) := by simp [chord, level]
  obtain ⟨hX, a, b, hb, e⟩ := h.foot _ (D.mem_figure_fst x.r hlo 0) false (by
    rw [hc, hent])
  obtain ⟨a', b', hb', e'⟩ := x.tangent_lo
  have hup' : up = true := by
    rw [hc] at e
    rw [hup, ← hbot] at e'
    have hq : (x.xbot, (0 : ℝ)) ∈ unitSquare := hc ▸ h.chord_mem_unitSquare (level_mem_Icc false)
    have key := (h.coeff_eq_of_smul_add_eq hq (a := a) (b := b * outward up) (a' := a') (b' := b')
      (e.symm.trans (by simpa [hdir, outward, level] using e'))).2
    cases up
    · simp only [outward, Bool.false_eq_true, if_false] at key
      linarith
    · rfl
  obtain rfl : D.colouring.ribbon x.r = X := hX
  rwa [hup'] at h

/-- **Chords exist on given ribbons**, directed upwards in disjoint squares. -/
theorem exists_hasChords (D : Diagram A B) {ι : Type w} [Finite ι] {κ : ι → Fin D.graph.ribbons}
    (hκ : Function.Injective κ) (hdir : ∀ j, D.graph.dir (κ j) = true) :
    ∃ (s : ι → ℝ × ℝ → ℝ × ℝ × ℝ) (x : ι → Bool → ℝ),
      D.HasChords s x (fun j => D.colouring.ribbon (κ j)) ∧
        ∀ j, (fun q => s j (chord (x j false) (x j true) q)) '' Icc 0 1 ⊆
          D.strand (κ j) '' Icc 0 1 := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let p (j : ι) := D.strand (κ j) (1 / 2)
  have hp : Function.Injective p := fun i j e =>
    hκ (D.strand_injective _ _ _ _ (Ioo_subset_Icc_self h2) (Ioo_subset_Icc_self h2) e).1
  obtain ⟨U, hU, hdU⟩ := (finite_range p).t2_separation
  have key (j : ι) : ∃ x : D.Cut, x.r = κ j ∧ x.up = true ∧ x.square '' unitSquare ⊆ U (p j) ∧
      x.IsChord := by
    obtain ⟨V0, hV0, ς, hς, ρ, a, b, ha, haρ, hb, hlo, hhi, hW, hdet, hmem, hcube, hpl, hrest⟩ :=
      D.exists_shearedSquare_strand (κ j) h2 ((hU (p j)).2.mem_nhds (hU (p j)).1)
    have hγd : Differentiable ℝ (D.strand (κ j)) :=
      (D.strand_contDiff (κ j)).differentiable (by simp)
    have haρ' : a ≤ 2 * ρ := by linarith
    obtain ⟨x, hxr, -, -, hup, hxsq, -, -, hx⟩ := D.exists_cut_shearedSquare (κ j) hV0 hς ha haρ hb
      hlo hhi (injOn_shearedSquare hγd hς hW ha haρ' hb)
      (fun q hq => injective_fderiv_shearedSquare hγd hς hW ha haρ' hb hq)
      (fun q hq s hs => eq_shearedSquare_iff hγd hς hW ha haρ' hb hq hs) hdet hcube hpl
      fun q hq r' s hs h => ⟨(hrest q hq r' s hs h).1, (hrest q hq r' s hs h).2.le⟩
    refine ⟨x, hxr, hup, ?_, hx⟩
    rintro _ ⟨q, hq, rfl⟩
    rw [hxsq]
    exact hmem q hq
  choose c hr hup hsub hc using key
  refine ⟨fun j => (c j).square, fun j top => if top then (c j).xtop else (c j).xbot,
    ⟨fun j => ?_, fun i j hij => ?_⟩, fun j => ?_⟩
  · have := (c j).hasChord (hc j) (hup j) ((hr j).symm ▸ hdir j)
    rwa [hr j] at this
  · exact (hdU (mem_range_self i) (mem_range_self j) (hp.ne hij)).mono (hsub i) (hsub j)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, ⟨r, s, hs, a, -, b, -, c₀, rfl⟩, e⟩ :=
      ((c j).hasChord (hc j) (hup j) ((hr j).symm ▸ hdir j)).chord_mem q hq
    have := ((c j).meets _ (((c j).hasChord (hc j) (hup j)
      ((hr j).symm ▸ hdir j)).chord_mem_unitSquare hq) r s hs e).1
    rw [hr j] at this
    subst this
    exact ⟨s, hs, e⟩

end RibbonGraphB.Diagram

end
