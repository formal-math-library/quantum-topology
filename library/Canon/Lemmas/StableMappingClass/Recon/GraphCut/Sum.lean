/-
Sums over stable graphs with a chosen edge.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Graft
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.NonSeparating
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Separating
import Mathlib.Analysis.Complex.Basic

/-!
# Cutting the graphs of a weighted sum

A sum over weighted stable graphs and their edges, of terms that only depend on the parts left by
cutting the edge, is half the sum over splits of the weighted sums over the parts plus half the
weighted sum over graphs of genus one less with two more legs.

## Main results

* `sum_weight_smul_sum_edges`.
-/

noncomputable section

namespace StableMappingClass.Recon.Cut

open Function Finset

variable {g n : ℕ}

instance SepCut.fintype {Γ : StableGraph g n} {e : Fin Γ.numEdges} {s : Split g n}
    {L : StableGraph s.genusFst (s.legs.card + 1)}
    {R : StableGraph s.genusSnd (s.legsᶜ.card + 1)} : Fintype (SepCut Γ e s L R) :=
  Fintype.ofFinite _

instance LoopCut.fintype {Γ : StableGraph g n} {e : Fin Γ.numEdges}
    {x : {g' : Fin g // (g' : ℕ) + 1 = g}} {L : StableGraph (x.1 : ℕ) (n + 2)} :
    Fintype (LoopCut Γ e x L) :=
  Fintype.ofFinite _

/-- The weight over the renumberings of the parts, summed over the cuts with given parts. -/
theorem sum_sepCuts_weight (s : Split g n) (L : StableGraph s.genusFst (s.legs.card + 1))
    (R : StableGraph s.genusSnd (s.legsᶜ.card + 1)) :
    ∑ Γ : StableGraph g n, ∑ e : Fin Γ.numEdges, ∑ _d : SepCut Γ e s L R,
      (Γ.weight : ℂ) / (L.numVertices.factorial * R.numVertices.factorial *
        L.numEdges.factorial * R.numEdges.factorial : ℕ) =
      1 / 2 * ((L.weight : ℂ) * R.weight) := by
  have hw : ∀ x : Σ Γ : StableGraph g n, Σ e : Fin Γ.numEdges, SepCut Γ e s L R,
      (x.1.weight : ℂ) = 1 / ((L.numVertices + R.numVertices).factorial *
        (L.numEdges + R.numEdges + 1).factorial * 2 ^ (L.numEdges + R.numEdges + 1) : ℕ) := by
    rintro ⟨Γ, e, d⟩
    have hV := Fintype.card_of_bijective d.bijective_vertex
    have hE := Fintype.card_of_bijective d.bijective_edge
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hV hE
    simp [StableGraph.weight, hV, hE]
  have h := card_sepCuts s L R
  rw [Nat.card_eq_fintype_card] at h
  calc _ = ∑ x : Σ Γ : StableGraph g n, Σ e : Fin Γ.numEdges, SepCut Γ e s L R,
      (x.1.weight : ℂ) / (L.numVertices.factorial * R.numVertices.factorial *
        L.numEdges.factorial * R.numEdges.factorial : ℕ) := by
        simp only [Fintype.sum_sigma]
    _ = _ := by
        rw [Finset.sum_congr rfl fun x _ => by rw [hw x], Finset.sum_const, Finset.card_univ, h]
        simp only [StableGraph.weight, nsmul_eq_mul, pow_succ, pow_add]
        have hne : ∀ k : ℕ, (k.factorial : ℂ) ≠ 0 :=
          fun k => Nat.cast_ne_zero.2 k.factorial_ne_zero
        push_cast
        field_simp [hne]

/-- The same for non-separating cuts. -/
theorem sum_loopCuts_weight (x : {g' : Fin g // (g' : ℕ) + 1 = g})
    (L : StableGraph (x.1 : ℕ) (n + 2)) :
    ∑ Γ : StableGraph g n, ∑ e : Fin Γ.numEdges, ∑ _d : LoopCut Γ e x L,
      (Γ.weight : ℂ) / (L.numVertices.factorial * L.numEdges.factorial : ℕ) =
      1 / 2 * (L.weight : ℂ) := by
  have hw : ∀ y : Σ Γ : StableGraph g n, Σ e : Fin Γ.numEdges, LoopCut Γ e x L,
      (y.1.weight : ℂ) = 1 / (L.numVertices.factorial * (L.numEdges + 1).factorial *
        2 ^ (L.numEdges + 1) : ℕ) := by
    rintro ⟨Γ, e, d⟩
    have hV := Fintype.card_of_bijective d.bijective_vertex
    have hE := Fintype.card_of_bijective d.bijective_edge
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hV hE
    simp [StableGraph.weight, hV, hE]
  have h := card_loopCuts x L
  rw [Nat.card_eq_fintype_card] at h
  calc _ = ∑ y : Σ Γ : StableGraph g n, Σ e : Fin Γ.numEdges, LoopCut Γ e x L,
      (y.1.weight : ℂ) / (L.numVertices.factorial * L.numEdges.factorial : ℕ) := by
        simp only [Fintype.sum_sigma]
    _ = _ := by
        rw [Finset.sum_congr rfl fun y _ => by rw [hw y], Finset.sum_const, Finset.card_univ, h]
        simp only [StableGraph.weight, nsmul_eq_mul, pow_succ]
        have hne : ∀ k : ℕ, (k.factorial : ℂ) ≠ 0 :=
          fun k => Nat.cast_ne_zero.2 k.factorial_ne_zero
        push_cast
        field_simp [hne]

/-- **Cutting the chosen edge in a weighted sum over graphs**: if the term at an edge only depends
on the parts left by the cut, the sum is half the sum over splits plus half the sum over graphs
of genus one less with two more legs. -/
theorem sum_weight_smul_sum_edges {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : ∀ Γ : StableGraph g n, Fin Γ.numEdges → W)
    (K : ∀ s : Split g n, StableGraph s.genusFst (s.legs.card + 1) →
      StableGraph s.genusSnd (s.legsᶜ.card + 1) → W)
    (K' : ∀ x : {g' : Fin g // (g' : ℕ) + 1 = g}, StableGraph (x.1 : ℕ) (n + 2) → W)
    (hK : ∀ Γ e s L R, SepCut Γ e s L R → f Γ e = K s L R)
    (hK' : ∀ Γ e x L, LoopCut Γ e x L → f Γ e = K' x L) :
    ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • ∑ e, f Γ e =
      (1 / 2 : ℂ) • ∑ s, ∑ L, ∑ R, ((L.weight : ℂ) * R.weight) • K s L R +
        (1 / 2 : ℂ) • ∑ x, ∑ L, (L.weight : ℂ) • K' x L := by
  classical
  have key : ∀ (Γ : StableGraph g n) (e : Fin Γ.numEdges), (Γ.weight : ℂ) • f Γ e =
      (∑ s, ∑ L, ∑ R, ∑ _d : SepCut Γ e s L R, ((Γ.weight : ℂ) /
        (L.numVertices.factorial * R.numVertices.factorial * L.numEdges.factorial *
          R.numEdges.factorial : ℕ)) • K s L R) +
      ∑ x, ∑ L, ∑ _d : LoopCut Γ e x L, ((Γ.weight : ℂ) /
        (L.numVertices.factorial * L.numEdges.factorial : ℕ)) • K' x L := by
    intro Γ e
    by_cases hs : IsSeparating Γ e
    · have h0 : ∀ x L, IsEmpty (LoopCut Γ e x L) := fun x L => ⟨fun d => d.not_isSeparating hs⟩
      have h1 := sum_sepCuts_eq_one Γ e hs
      simp only [Fintype.sum_sigma] at h1
      simp only [Fintype.sum_empty, Finset.sum_const_zero, add_zero]
      conv_lhs => rw [← one_smul ℂ (f Γ e), ← h1]
      simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun L _ =>
        Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun d _ => ?_
      rw [hK Γ e s L R d, mul_one_div]
    · have h0 : ∀ s L R, IsEmpty (SepCut Γ e s L R) := fun s L R => ⟨fun d => hs d.isSeparating⟩
      have h1 := sum_loopCuts_eq_one Γ e hs
      simp only [Fintype.sum_sigma] at h1
      simp only [Fintype.sum_empty, Finset.sum_const_zero, zero_add]
      conv_lhs => rw [← one_smul ℂ (f Γ e), ← h1]
      simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun L _ =>
        Finset.sum_congr rfl fun d _ => ?_
      rw [hK' Γ e x L d, mul_one_div]
  calc ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • ∑ e, f Γ e
      = ∑ y : Σ Γ : StableGraph g n, Fin Γ.numEdges, ((∑ s, ∑ L, ∑ R,
          ∑ _d : SepCut y.1 y.2 s L R, ((y.1.weight : ℂ) /
            (L.numVertices.factorial * R.numVertices.factorial * L.numEdges.factorial *
              R.numEdges.factorial : ℕ)) • K s L R) +
          ∑ x, ∑ L, ∑ _d : LoopCut y.1 y.2 x L, ((y.1.weight : ℂ) /
            (L.numVertices.factorial * L.numEdges.factorial : ℕ)) • K' x L) := by
        rw [Fintype.sum_sigma]
        simp only [Finset.smul_sum, key]
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm, Finset.smul_sum]
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.sum_comm, Finset.smul_sum]
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [smul_smul, ← sum_sepCuts_weight, Fintype.sum_sigma]
          simp only [Finset.sum_smul]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm, Finset.smul_sum]
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [smul_smul, ← sum_loopCuts_weight, Fintype.sum_sigma]
          simp only [Finset.sum_smul]

end StableMappingClass.Recon.Cut
