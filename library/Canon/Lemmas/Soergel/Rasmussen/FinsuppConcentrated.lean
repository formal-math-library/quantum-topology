import Canon.Lemmas.Soergel.Rasmussen.Concentrated

/-!
# Concentration for polynomials in one variable with coefficients in a module

If the homology of the homology of the contraction with a family `θ` of endomorphisms of a
module `V`, for the exterior multiplication by a family `π`, vanishes below the top degree
(`Soergel.KoszulConcentrated θ π`), the same holds for the finitely supported functions
`ℕ →₀ V`, the polynomials in one variable with coefficients in `V`, with the operators acting
on the coefficients (`Soergel.KoszulConcentrated.finsupp`): a family of polynomials is the
finite sum of its families of coefficients.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {V : Type} [AddCommGroup V] [Module k V]

/-- Concentration passes to the polynomials in one variable with coefficients in the module,
with the operators acting on the coefficients. -/
theorem KoszulConcentrated.finsupp {θ π : Fin n → V →ₗ[k] V} (h : KoszulConcentrated θ π) :
    KoszulConcentrated (fun i => Finsupp.mapRange.linearMap (θ i) : Fin n → (ℕ →₀ V) →ₗ[k] _)
      (fun i => Finsupp.mapRange.linearMap (π i)) := by
  intro c hc x hx hd hw
  obtain ⟨w, hw⟩ := hw
  -- the coefficient maps and the monomial maps intertwine the operators
  have hevθ : ∀ (m : ℕ) (i : Fin n) (v : ℕ →₀ V),
      Finsupp.lapply (R := k) m (Finsupp.mapRange.linearMap (θ i) v) =
        θ i (Finsupp.lapply (R := k) m v) := fun m i v => rfl
  have hevπ : ∀ (m : ℕ) (i : Fin n) (v : ℕ →₀ V),
      Finsupp.lapply (R := k) m (Finsupp.mapRange.linearMap (π i) v) =
        π i (Finsupp.lapply (R := k) m v) := fun m i v => rfl
  have hsθ : ∀ (m : ℕ) (i : Fin n) (v : V),
      Finsupp.lsingle (R := k) m (θ i v) =
        Finsupp.mapRange.linearMap (θ i) (Finsupp.lsingle (R := k) m v) := fun m i v => by
    simp [Finsupp.mapRange_single]
  have hsπ : ∀ (m : ℕ) (i : Fin n) (v : V),
      Finsupp.lsingle (R := k) m (π i v) =
        Finsupp.mapRange.linearMap (π i) (Finsupp.lsingle (R := k) m v) := fun m i v => by
    simp [Finsupp.mapRange_single]
  -- every family of coefficients is a cycle whose exterior product is a boundary
  have key : ∀ m : ℕ, ∃ y u : Finset (Fin n) → V, koszulDiff θ y = 0 ∧
      (fun I => x I m) = koszulWedge π y + koszulDiff θ u := by
    intro m
    refine h c hc (fun I => x I m) (fun I hI => by rw [hx I hI]; rfl) ?_ ?_
    · funext J
      have h1 := koszulDiff_comp _ θ (Finsupp.lapply (R := k) m) (hevθ m) x J
      rw [hd] at h1
      exact h1
    · refine ⟨fun I => w I m, ?_⟩
      funext J
      have h1 := koszulDiff_comp _ θ (Finsupp.lapply (R := k) m) (hevθ m) w J
      have h2 := congrFun (koszulWedge_compLeft_of_comm _ π (Finsupp.lapply (R := k) m)
        (hevπ m) x) J
      rw [hw] at h1
      exact h1.trans h2.symm
  choose y u hy hxy using key
  -- the finitely many degrees in which the family has a coefficient
  set S : Finset ℕ := Finset.univ.biUnion fun I : Finset (Fin n) => (x I).support with hS
  have hsupp : ∀ I, (x I).support ⊆ S := fun I =>
    Finset.subset_biUnion_of_mem (fun I : Finset (Fin n) => (x I).support) (Finset.mem_univ I)
  refine ⟨∑ m ∈ S, fun I => Finsupp.lsingle (R := k) m (y m I),
    ∑ m ∈ S, fun I => Finsupp.lsingle (R := k) m (u m I), ?_, ?_⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    funext J
    rw [koszulDiff_comp θ _ (Finsupp.lsingle (R := k) m) (hsθ m) (y m) J, hy m]
    exact map_zero _
  · rw [map_sum, map_sum, ← Finset.sum_add_distrib]
    funext I
    rw [Finset.sum_apply]
    have h1 : ∀ m ∈ S, (koszulWedge (fun i => Finsupp.mapRange.linearMap (π i))
          (fun I => Finsupp.lsingle (R := k) m (y m I)) +
        koszulDiff (fun i => Finsupp.mapRange.linearMap (θ i))
          (fun I => Finsupp.lsingle (R := k) m (u m I))) I =
        Finsupp.single m (x I m) := by
      intro m _
      have h2 := congrFun (koszulWedge_compLeft_of_comm π _ (Finsupp.lsingle (R := k) m)
        (hsπ m) (y m)) I
      have h3 := koszulDiff_comp θ _ (Finsupp.lsingle (R := k) m) (hsθ m) (u m) I
      have h4 := congrFun (hxy m) I
      rw [Pi.add_apply, h3]
      refine (congrArg (· + _) h2).trans ?_
      show Finsupp.lsingle (R := k) m (koszulWedge π (y m) I) +
        Finsupp.lsingle (R := k) m (koszulDiff θ (u m) I) = _
      rw [← map_add, ← Pi.add_apply, ← h4]
      rfl
    rw [Finset.sum_congr rfl h1]
    ext m'
    rw [Finsupp.finsetSum_apply]
    by_cases hm : m' ∈ S
    · rw [Finset.sum_eq_single m' (fun b _ hb => Finsupp.single_eq_of_ne' hb)
        (fun hne => absurd hm hne), Finsupp.single_eq_same]
    · have h0 : x I m' = 0 := by
        by_contra hne
        exact hm (hsupp I (Finsupp.mem_support_iff.mpr hne))
      rw [h0]
      refine (Finset.sum_eq_zero fun b hb => ?_).symm
      exact Finsupp.single_eq_of_ne' (fun hbm => hm (hbm ▸ hb))

end Soergel
