/-
The facts about strata on Deligne–Mumford data.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Transport
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.Detection.StarGroup
import Canon.Lemmas.StableMappingClass.Recon.Givental.ContractedSphere
import Canon.Lemmas.StableMappingClass.Recon.Givental.Facts

/-!
# The strata facts of the Deligne–Mumford spaces

The spaces are compact orbifolds, so push-forwards exist and vanish off the image and the
boundary, a finite union of images, is closed.  A curve glued along a graph either keeps a node
when the last point is forgotten, or that point lies on a sphere with another marked point, and
then the curve is in the section at that point.

## Main results

* `StableMappingClass.Recon.isClosed_boundary`: the boundary is closed.
* `StableMappingClass.Recon.glueGraph_mem_boundary_or_section`: the strata.
* `StableMappingClass.Recon.strataFacts_of_isDeligneMumford`: the facts.
-/

open Set Function Topology AlgebraicTopology CategoryTheory ModuliIntersectionData
open StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n : ℕ}

/-- **The boundary is closed.** -/
theorem isClosed_boundary (hM : M.IsDeligneMumford) (g n : ℕ) :
    IsClosed (M.toModularGluingData.boundary g n) := by
  obtain ⟨e, -⟩ := id hM
  have := t2Space g n
  have := (e g n).symm.t2Space
  have := compactSpace_space hM
  have hfin : ∀ p : ℕ, Finite {x : ℕ × ℕ // x.1 + x.2 = p} := fun p =>
    Finite.of_injective (fun x => (⟨x.1.1, by have := x.2; omega⟩ : Fin (p + 1))) fun x y h => by
      have hx := x.2
      have hy := y.2
      have h' : x.1.1 = y.1.1 := congrArg Fin.val h
      exact Subtype.ext (Prod.ext h' (by omega))
  have hsep : (⋃ (g₁ : ℕ) (n₁ : ℕ) (g₂ : ℕ) (n₂ : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (σ : Equiv.Perm (Fin n)), range (M.glueSep h h' ≫ M.relabel σ)) =
      ⋃ (a : {x : ℕ × ℕ // x.1 + x.2 = g}) (b : {x : ℕ × ℕ // x.1 + x.2 = n})
        (σ : Equiv.Perm (Fin n)), range (M.glueSep a.2 b.2 ≫ M.relabel σ) := by
    ext x
    simp only [mem_iUnion, Subtype.exists, Prod.exists]
    exact ⟨fun ⟨g₁, n₁, g₂, n₂, h, h', σ, hx⟩ => ⟨g₁, g₂, h, n₁, n₂, h', σ, hx⟩,
      fun ⟨g₁, g₂, h, n₁, n₂, h', σ, hx⟩ => ⟨g₁, n₁, g₂, n₂, h, h', σ, hx⟩⟩
  have hnon : Finite {g' : ℕ // g' + 1 = g} :=
    Finite.of_injective (fun _ => ()) fun x y _ => Subtype.ext (by omega)
  have hnonsep : (⋃ (g' : ℕ) (h : g' + 1 = g) (σ : Equiv.Perm (Fin n)),
      range (M.glueNonsep (n := n) h ≫ M.relabel σ)) =
      ⋃ (a : {g' : ℕ // g' + 1 = g}) (σ : Equiv.Perm (Fin n)),
        range (M.glueNonsep (n := n) a.2 ≫ M.relabel σ) := by
    rw [iUnion_subtype]
  rw [ModularGluingData.boundary, hsep, hnonsep]
  refine IsClosed.union ?_ ?_
  · exact isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
      isClosed_iUnion_of_finite fun _ => (isCompact_range (by fun_prop)).isClosed
  · exact isClosed_iUnion_of_finite fun _ =>
      isClosed_iUnion_of_finite fun _ => (isCompact_range (by fun_prop)).isClosed

/-- **The strata**: the gluing map of a graph with edges of `M(g, m + 2)` either lies over the
boundary of `M(g, m + 1)` or takes all its values in one section. -/
theorem glueGraph_mem_boundary_or_section (hM : M.IsDeligneMumford) {m : ℕ}
    (h : 2 < 2 * g + (m + 1)) (pt : M.space 0 3) (Γ : StableGraph g (m + 2))
    (hΓ : Γ.numEdges ≠ 0) :
    (∀ x, M.forget h (M.glueGraph Γ x) ∈ M.toModularGluingData.boundary g (m + 1)) ∨
      ∃ i : Fin (m + 1), ∀ x, M.glueGraph Γ x ∈ range (sectionMap M (g := g) i pt) := by
  obtain ⟨e, hrel, hsep, hnonsep, hglue, hforget, -⟩ := id hM
  have hsec : ∀ (i : Fin (m + 1)) (x : M.space g (m + 1)),
      e g (m + 2) (sectionMap M i pt x) = moduliSection g i (e 0 3 pt) (e g (m + 1) x) := by
    intro i x
    show e g (m + 2) (M.relabel _ (M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2)
      (Nat.add_zero g) rfl (M.relabel _ x, pt))) = _
    rw [relabel_eq_relabelMap hrel, glueSep_eq_glueSepMap hsep, relabel_eq_relabelMap hrel]
    rfl
  have key : ∀ x, ∃ (Cs : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v))
      (C' : StableNodalCurve g (m + 2)) (C : StableNodalCurve g (m + 1)),
      C'.IsGluing Cs (graphJoins Γ) (graphLeg Γ) ∧ C'.IsStabilisation C ∧
        e g (m + 2) (M.glueGraph Γ x) = .mk C' ∧
        e g (m + 1) (M.forget h (M.glueGraph Γ x)) = .mk C := by
    intro x
    choose Cs hCs using fun v => exists_mk_eq (e _ _ (x v))
    obtain rfl : x = fun v => (e _ _).symm (StableNodalCurve.Moduli.mk (Cs v)) :=
      funext fun v => by rw [hCs, Homeomorph.symm_apply_apply]
    obtain ⟨C', hC'⟩ := exists_isGluing (isGluingPattern_graph Γ) Cs
    obtain ⟨C, hC⟩ := exists_isStabilisation h C'
    have he := hglue g (m + 2) Γ Cs C' (graphLeg Γ) (slot_graphLeg Γ) hC'
    refine ⟨Cs, C', C, hC', hC, he, ?_⟩
    rw [← hforget g (m + 1) h C' C hC, ← he, Homeomorph.symm_apply_apply]
  by_cases hshape : ∃ j : Fin (m + 1), Γ.legVertex j.castSucc = Γ.legVertex (Fin.last _) ∧
      Γ.genus (Γ.legVertex (Fin.last _)) = 0 ∧ Γ.valence (Γ.legVertex (Fin.last _)) = 3
  · obtain ⟨j, hjv, hg0, hn3⟩ := hshape
    refine Or.inr ⟨j, fun x => ?_⟩
    obtain ⟨Cs, C', C, hC', hC, he, -⟩ := key x
    have hv := fst_graphLeg (Γ := Γ) (Fin.last (m + 1))
    obtain ⟨hgP, hnP, hlegs⟩ := component_of_smooth_piece hC' (Fin.last (m + 1))
      (nodes_eq_zero_of_zero_three _ (hv ▸ hg0) (hv ▸ hn3))
    have hmk := mk_eq_moduliSection h hC (hgP.trans (hv ▸ hg0)) (hnP.trans (hv ▸ hn3)) j
      ((hlegs _).2 (by rw [fst_graphLeg, fst_graphLeg, hjv])) (e 0 3 pt)
    refine ⟨(e g (m + 1)).symm (.mk C), (e g (m + 2)).injective ?_⟩
    rw [hsec, Homeomorph.apply_symm_apply, ← hmk, he]
  · refine Or.inl fun x => ?_
    obtain ⟨Cs, C', C, hC', hC, -, hf⟩ := key x
    rw [((e g (m + 1)).eq_symm_apply).2 hf]
    refine mem_boundary_of_nodes_ne_zero M e hrel hsep hnonsep C fun h0 => hshape ?_
    have hj : (graphJoins Γ).Nonempty := by
      obtain ⟨a, ha⟩ := (bijective_slot Γ).2 (Sum.inr (⟨0, Nat.pos_of_ne_zero hΓ⟩, false))
      obtain ⟨b, hb⟩ := (bijective_slot Γ).2 (Sum.inr (⟨0, Nat.pos_of_ne_zero hΓ⟩, true))
      exact ⟨_, _, a, b, ha, hb, rfl⟩
    obtain ⟨j, hjv, hg0, hn3⟩ := exists_sphere_piece h hC' hj hC h0
    simp only [fst_graphLeg] at hjv
    exact ⟨j, hjv, fst_graphLeg (Γ := Γ) (Fin.last _) ▸ hg0,
      fst_graphLeg (Γ := Γ) (Fin.last _) ▸ hn3⟩

/-- **The strata facts hold on Deligne–Mumford data.** -/
theorem strataFacts_of_isDeligneMumford (hM : M.IsDeligneMumford) : StrataFacts M where
  exists_pushforward _ _ h α := exists_isPushforward_space hM h _ _ α
  isOpen_smooth g n := (isClosed_boundary hM g n).isOpen_compl
  restrict_eq_zero g n hs X _ f I α β U hU hf hβ := by
    by_cases hd : 3 * g + n - 3 = 0
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
      have := subsingleton_space_zero_three hM
      rcases isEmpty_or_nonempty U with hU' | ⟨⟨u, hu⟩⟩
      · exact ComplexCohomology.pullback_restrict_eq_zero_of_eq_empty
          (isEmpty_coe_sort.1 hU') β
      · let f' : C(X, (∅ : Set (M.space 0 3))) :=
          ⟨fun x => (hf x (Subsingleton.elim u (f x) ▸ hu)).elim,
            continuous_of_const fun x _ => (hf x (Subsingleton.elim u (f x) ▸ hu)).elim⟩
        have h0 : ∀ y, ComplexCohomology.pullback f y = 0 := fun y => by
          rw [show f = ((ContinuousMap.id _).restrict ∅).comp f' from
            ContinuousMap.ext fun x => (hf x (Subsingleton.elim u (f x) ▸ hu)).elim,
            ComplexCohomology.pullback, ← singularCohomologyRingMap_map]
          exact (congrArg _ (ComplexCohomology.pullback_restrict_eq_zero_of_eq_empty rfl y)).trans
            (map_zero _)
        rw [eq_zero_of_integral_mul hM hs (x := β) fun y => by rw [hβ, h0, mul_zero, map_zero],
          map_zero]
    · obtain ⟨hT, hC, weight, chart, h, hint⟩ := exists_isOrbifoldAtlas_space hM hs hd
      exact h.pullback_restrict_isPushforward_of_disjoint hd hU hf (hint ▸ hβ)
  strata g h pt Γ hΓ := glueGraph_mem_boundary_or_section hM (m := 1) h pt Γ hΓ

end StableMappingClass.Recon
