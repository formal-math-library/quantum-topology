import Canon.Lemmas.Soergel.Internal
import Canon.Lemmas.Soergel.KoszulWedge
import Canon.Lemmas.Soergel.Yified.Operator

/-!
# The gradings of the Koszul cochains and of their cohomology

The cochains of a set of variables are the direct sum of their tridegrees, the Koszul differential
has tridegree `(0, 1, 0)`, and the homology of an operator of fixed degree on a graded module is
the direct sum of the classes of its homogeneous cycles.

## Main results

* `Soergel.Internal.isInternal_operatorHomology`.
* `Soergel.BimoduleComplex.isInternal_koszulPiece`, `koszulOn_mem_koszulPiece`.
-/

noncomputable section

namespace Soergel

namespace Internal

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {κ : Type*} [DecidableEq κ]

/-- An operator of fixed degree intertwines the projections onto the pieces. -/
theorem proj_apply_of_mapsTo (P : κ → Submodule k V) (h : DirectSum.IsInternal P)
    {f : V →ₗ[k] V} (e : κ ≃ κ) (hf : ∀ i, ∀ v ∈ P i, f v ∈ P (e i)) (i : κ) (v : V) :
    proj P h (e i) (f v) = f (proj P h i v) := by
  refine LinearMap.congr_fun (f := proj P h (e i) ∘ₗ f) (g := f ∘ₗ proj P h i)
    (ext_of_isInternal P h fun j w hw => ?_) v
  simp only [LinearMap.comp_apply]
  by_cases hij : i = j
  · subst hij
    rw [proj_of_mem P h hw, proj_of_mem P h (hf i w hw)]
  · rw [proj_of_mem_ne P h hij hw, map_zero,
      proj_of_mem_ne P h (e.injective.ne hij) (hf j w hw)]

/-- The homology of an operator of fixed degree is the direct sum of the classes of the
homogeneous cycles of the different degrees. -/
theorem isInternal_operatorHomology (P : κ → Submodule k V) (h : DirectSum.IsInternal P)
    (D : Module.End k V) (e : κ ≃ κ) (hD : ∀ i, ∀ v ∈ P i, D v ∈ P (e i)) :
    DirectSum.IsInternal fun i => (((P i).submoduleOf (LinearMap.ker D)).map
      ((LinearMap.range D).submoduleOf (LinearMap.ker D)).mkQ :
        Submodule k (OperatorHomology D)) := by
  have hk : ∀ i, ∀ v ∈ LinearMap.ker D, proj P h i v ∈ LinearMap.ker D := fun i v hv => by
    rw [LinearMap.mem_ker, ← proj_apply_of_mapsTo P h e hD, LinearMap.mem_ker.mp hv, map_zero]
  refine isInternal_of_proj _ (eq_top_iff.mpr fun z _ => ?_)
    (fun i => ((LinearMap.range D).submoduleOf (LinearMap.ker D)).mapQ
      ((LinearMap.range D).submoduleOf (LinearMap.ker D)) ((proj P h i).restrict (hk i)) ?_) ?_ ?_
  · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨s, hs⟩ := exists_finset_sum_proj P h v.1
    rw [show v = ∑ i ∈ s, (proj P h i).restrict (hk i) v from Subtype.ext (by simpa using hs),
      map_sum]
    exact sum_mem fun i _ =>
      Submodule.mem_iSup_of_mem i ⟨_, proj_mem P h i v.1, rfl⟩
  · rintro ⟨_, _⟩ ⟨w, rfl⟩
    refine ⟨proj P h (e.symm i) w, ?_⟩
    have hi := proj_apply_of_mapsTo P h e hD (e.symm i) w
    rw [e.apply_symm_apply] at hi
    exact hi.symm
  · rintro i _ ⟨v, hv, rfl⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext (proj_of_mem P h hv))
  · rintro i j hij _ ⟨v, hv, rfl⟩
    exact (congrArg Submodule.Quotient.mk (Subtype.ext (proj_of_mem_ne P h hij hv))).trans
      (Submodule.Quotient.mk_zero _)

end Internal

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (S : Finset (Fin n))

/-- The cochains are the direct sum of their tridegrees. -/
theorem isInternal_koszulPiece :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ => M.koszulPiece S d.1 d.2.1 d.2.2 := by
  classical
  let π : ℤ × ℤ × ℤ → Module.End k (M.KoszulCochains S) := fun d => LinearMap.pi fun I =>
    if (I.1.card : ℤ) = d.2.1 then
      Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (d.1 + 2 * d.2.1, d.2.2) ∘ₗ
        LinearMap.proj I
    else 0
  refine Internal.isInternal_of_proj _ (eq_top_iff.mpr fun φ _ => ?_) π (fun d φ hφ => ?_)
    (fun d d' hd φ hφ => ?_)
  · rw [← Finset.univ_sum_single φ]
    refine sum_mem fun I _ => ?_
    refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
      (motive := fun m => (Pi.single I m : M.KoszulCochains S) ∈
        ⨆ d : ℤ × ℤ × ℤ, M.koszulPiece S d.1 d.2.1 d.2.2) (by simp) (fun p m hm => ?_)
      (fun v w hv hw => by rw [Pi.single_add]; exact add_mem hv hw) (φ I)
    refine Submodule.mem_iSup_of_mem (p.1 - 2 * I.1.card, (I.1.card : ℤ), p.2) ?_
    rw [mem_koszulPiece]
    intro J
    by_cases hJ : J = I
    · subst hJ
      simp [hm]
    · simp [Pi.single_eq_of_ne hJ]
  · rw [mem_koszulPiece] at hφ
    funext I
    by_cases hI : (I.1.card : ℤ) = d.2.1
    · simp only [π, LinearMap.pi_apply, if_pos hI, LinearMap.comp_apply, LinearMap.proj_apply]
      exact Internal.proj_of_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (hφ I).1
    · simp only [π, LinearMap.pi_apply, if_neg hI, LinearMap.zero_apply, (hφ I).2 hI]
  · rw [mem_koszulPiece] at hφ
    funext I
    by_cases hI : (I.1.card : ℤ) = d.2.1
    · simp only [π, LinearMap.pi_apply, if_pos hI, LinearMap.comp_apply, LinearMap.proj_apply]
      by_cases hj : d.2.1 = d'.2.1
      · refine Internal.proj_of_mem_ne (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
          (j := (d'.1 + 2 * d'.2.1, d'.2.2)) (fun he => ?_) (hφ I).1
        rw [Prod.mk.injEq, hj, add_left_inj] at he
        exact hd (Prod.ext he.1 (Prod.ext hj he.2))
      · rw [(hφ I).2 (fun he => hj (hI.symm.trans he)), map_zero, Pi.zero_apply]
    · simp only [π, LinearMap.pi_apply, if_neg hI, LinearMap.zero_apply, Pi.zero_apply]

/-- An exterior generator has tridegree `(-2, 1, 0)`. -/
theorem exteriorMul_mem_koszulPiece (i : Fin n) {a j b : ℤ} {φ : M.KoszulCochains S}
    (hφ : φ ∈ M.koszulPiece S a j b) : M.exteriorMul S i φ ∈ M.koszulPiece S (a - 2) (j + 1) b := by
  rw [mem_koszulPiece] at hφ ⊢
  intro I
  rw [exteriorMul_apply, show a - 2 + 2 * (j + 1) = a + 2 * j by ring]
  split_ifs with hi
  · refine ⟨Submodule.smul_of_tower_mem _ _ (hφ _).1, fun hI => ?_⟩
    rw [(hφ _).2 fun he => hI ?_, smul_zero]
    rw [← he, Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩)]
    simp
  · exact ⟨zero_mem _, fun _ => rfl⟩

/-- The Koszul differential has tridegree `(0, 1, 0)`. -/
theorem koszulOn_mem_koszulPiece {a j b : ℤ} {φ : M.KoszulCochains S}
    (hφ : φ ∈ M.koszulPiece S a j b) : M.koszulOn S φ ∈ M.koszulPiece S a (j + 1) b := by
  rw [koszulOn, LinearMap.sum_apply]
  refine sum_mem fun i _ => ?_
  rw [Module.End.mul_apply, mem_koszulPiece]
  have h := (M.mem_koszulPiece S).mp (M.exteriorMul_mem_koszulPiece S i hφ)
  intro I
  rw [componentwise_apply]
  refine ⟨?_, fun hI => by rw [(h I).2 hI, map_zero]⟩
  have hθ := M.theta_mem i (h I).1
  rwa [show a - 2 + 2 * (j + 1) + 2 = a + 2 * (j + 1) by ring] at hθ

/-- An operator of bidegree `(p, q)` acting componentwise on the cochains has tridegree
`(p, 0, q)`. -/
theorem componentwise_mem_koszulPiece {f : Module.End k M.carrier} {p q : ℤ}
    (hf : ∀ a b m, m ∈ M.piece a b → f m ∈ M.piece (a + p) (b + q)) {a j b : ℤ}
    {φ : M.KoszulCochains S} (hφ : φ ∈ M.koszulPiece S a j b) :
    M.componentwise S f φ ∈ M.koszulPiece S (a + p) j (b + q) := by
  rw [mem_koszulPiece] at hφ ⊢
  intro I
  rw [componentwise_apply]
  refine ⟨?_, fun hI => by rw [(hφ I).2 hI, map_zero]⟩
  have h := hf _ _ _ (hφ I).1
  rwa [add_right_comm] at h

end BimoduleComplex

end Soergel
