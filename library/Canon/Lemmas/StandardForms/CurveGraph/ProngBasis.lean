/-
There are finitely many prongs up to deck transformations.
-/
import Canon.Lemmas.StandardForms.CurveGraph.Prongs
import Canon.Lemmas.Surface.FlatCover.Star

/-!
# A basis of the prongs

A prong is determined by the quarter along which it starts and there are finitely many quarters up
to deck transformations, so the prongs have a finite basis.

* `StandardForms.CurveGraph.exists_isProngBasis`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [T2Space X]
  {D : FlatCover G X}

/-- **The prongs have a finite basis.** -/
theorem exists_isProngBasis (P : D.IsIrreducible) :
    ∃ (N : ℕ) (r : Fin N → ℝ → X), IsProngBasis D r := by
  classical
  obtain ⟨F, hF, hcov⟩ := D.exists_finite_quarters
  let R : Setoid {h : ℝ → X // IsHProng D h} :=
    { r := fun h h' => ∃ γ : G, EqOn h.1 (fun t => γ • h'.1 t) (Ioi 0)
      iseqv :=
        ⟨fun h => ⟨1, fun t _ => (one_smul G _).symm⟩,
          fun ⟨γ, e⟩ => ⟨γ⁻¹, fun t ht => by simp [e ht]⟩,
          fun ⟨γ, e⟩ ⟨δ, e'⟩ => ⟨γ * δ, fun t ht => by
            show _ = (γ * δ) • _
            rw [e ht, mul_smul]
            exact congrArg _ (e' ht)⟩⟩ }
  set A := {p ∈ F | ∃ h, IsHProng D h ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), h t = D.quarter p.1 p.2 t}
  choose f hf hgerm using fun p : A => p.2.2
  have hA : Finite A := (hF.subset (sep_subset _ _)).to_subtype
  have : Finite (Quotient R) := by
    refine Finite.of_surjective (fun p : A => Quotient.mk R ⟨f p, hf p⟩) fun x => ?_
    obtain ⟨⟨h, hh⟩, rfl⟩ := Quotient.exists_rep x
    obtain ⟨-, q, j, hj⟩ := id hh
    obtain ⟨γ, p, hp, hγ⟩ := hcov q (2 * j)
    have e : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ • h t = D.quarter p.1 p.2 t := by
      filter_upwards [hj, Ioo_mem_nhdsGT D.radius_pos] with t ht ht'
      rw [ht, hγ _ (ofReal_mem_quarterDisc ht')]
    refine ⟨⟨p, hp, _, isHProng_smul hh γ, e⟩, Quotient.sound ⟨γ, ?_⟩⟩
    exact hprong_eqOn_of_germ (hf _).1 (isHProng_smul hh γ).1 (hgerm _) e
  set φ := (Finite.equivFin (Quotient R)).symm
  refine ⟨_, fun i => (φ i).out.1, fun i => (φ i).out.2, fun h hh => ?_,
    fun i j γ t ht e => φ.injective ?_⟩
  · obtain ⟨γ, e⟩ : R ⟨h, hh⟩ (Quotient.mk R ⟨h, hh⟩).out := R.symm (Quotient.mk_out _)
    exact ⟨φ.symm (Quotient.mk R ⟨h, hh⟩), γ, by simpa only [Equiv.apply_symm_apply] using e⟩
  · rw [← Quotient.out_eq (φ i), ← Quotient.out_eq (φ j)]
    exact Quotient.sound (R.symm
      ⟨γ, (hprong_eqOn_of_meet P.noSaddle (isHProng_smul (φ i).out.2 γ) (φ j).out.2
        ht ht e).2.symm⟩)

end StandardForms.CurveGraph
