/-
The group of a bundle over the punctured base with the relators of some of the cones.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Invariants
import Canon.Lemmas.NormalSurfaces.SeifertClass.FillingGroup

/-!
# Filling the cones of a twisted free group

The group of a circle bundle over the punctured closed base, with the last puncture read as the
inverse of the product of the others, becomes a bordered Seifert group when the relators of the
first punctures are put in.

## Main results

* `LowDimensionalTopology.SeifertBordered.exists_mulEquiv_of_isTwistedFree`: the presentation.
-/

open NormalSurfaces.SeifertClass

namespace LowDimensionalTopology.SeifertBordered

variable {ε : Bool} {g : ℕ}

/-- A word in the generators read through a map of the generators and one more. -/
theorem lift_liftWord {G : Type*} [Group G] {r : ℕ} (f : Option (Gen ε g r) → G)
    (W : FreeGroup (Gen ε g r)) :
    FreeGroup.lift f (liftWord W) = FreeGroup.lift (fun a => f (some a)) W :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift f).comp liftWord)
    (FreeGroup.lift fun a => f (some a)) fun a => by simp [liftWord]) W

/-- The relator of the base with one puncture more. -/
theorem lift_baseWord_succ {G : Type*} [Group G] {N : ℕ} (f : Gen ε g (N + 1) → G) :
    FreeGroup.lift f (baseWord ε g (N + 1)) =
      ((List.finRange N).map fun i => f (cone i.castSucc)).prod * f (cone (Fin.last N)) *
        FreeGroup.lift (fun a : Gen ε g N => f (Sum.map Fin.castSucc id a))
          (surfaceWord ε g N) := by
  rw [baseWord, map_mul, map_list_prod, List.finRange_succ_last]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.prod_append,
    List.prod_singleton, Function.comp_def, FreeGroup.lift_apply_of]
  congr 1
  cases ε <;> simp [surfaceWord, map_list_prod, List.map_map, Function.comp_def]

variable {r m : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {E P : Type*} [Group E] [Group P]

/-- **The presentation.**  A group onto which a twisted free group maps with exactly the relators
of the first cones is the bordered group. -/
theorem exists_mulEquiv_of_isTwistedFree {x : Option (Gen ε g (r + m)) → E}
    (hx : IsTwistedFree x) {c : Fin (r + m + 1) → E}
    (hc : ∀ i : Fin (r + m), x (some (cone i)) = c i.castSucc)
    (hlast : c (Fin.last (r + m)) = FreeGroup.lift x (liftWord (surfaceWord ε g (r + m))) *
      (FreeGroup.lift x (liftWord (baseWord ε g (r + m))))⁻¹ *
        (FreeGroup.lift x (liftWord (surfaceWord ε g (r + m))))⁻¹)
    (hcomm : ∀ k, Commute (x none) (c k)) (ι : E →* P) (hι : Function.Surjective ι)
    (hkill : ∀ i : Fin r, ι (c (Fin.castAdd (m + 1) i) ^ α i * x none ^ β i) = 1)
    (hext : ∀ {G : Type} [Group G] (θ : E →* G),
      (∀ i : Fin r, θ (c (Fin.castAdd (m + 1) i) ^ α i * x none ^ β i) = 1) →
        ∃ φ : P →* G, ∀ y, φ (ι y) = θ y) :
    ∃ e : P ≃* BorderedGroup ε g (m + 1) α β, e (ι (x none)) = fibre ∧
      ∀ j : Fin (m + 1), e (ι (c (Fin.natAdd r j))) = periph j := by
  -- the generators of the bordered group in the twisted free group
  let y : Option (Gen ε g (r + (m + 1))) → E := fun a => a.elim (x none)
    (Sum.elim c fun p => x (some (Sum.inr p)))
  have hbase : FreeGroup.lift y (liftWord (baseWord ε g (r + (m + 1)))) = 1 := by
    have hB : FreeGroup.lift x (liftWord (baseWord ε g (r + m))) =
        ((List.finRange (r + m)).map fun i => c i.castSucc).prod *
          FreeGroup.lift x (liftWord (surfaceWord ε g (r + m))) := by
      rw [baseWord, map_mul, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map]
      congr 2
      exact List.map_congr_left fun i _ => by simpa [liftWord] using hc i
    rw [lift_liftWord]
    refine (lift_baseWord_succ (N := r + m) fun a => y (some a)).trans ?_
    have hS : FreeGroup.lift (fun a : Gen ε g (r + m) => y (some (Sum.map Fin.castSucc id a)))
        (surfaceWord ε g (r + m)) = FreeGroup.lift x (liftWord (surfaceWord ε g (r + m))) := by
      rw [lift_liftWord]
      congr 2
      funext a
      rcases a with i | p
      exacts [(hc i).symm, rfl]
    rw [hS, show y (some (cone (Fin.last (r + m)))) = c (Fin.last (r + m)) from rfl, hlast, hB]
    show ((List.finRange (r + m)).map fun i => c i.castSucc).prod * _ * _ = 1
    group
  have hrel : ∀ W ∈ borderedRels ε g (m + 1) α β,
      FreeGroup.lift (fun a => ι (y a)) W = 1 := by
    intro W hW
    have hι' : FreeGroup.lift (fun a => ι (y a)) W = ι (FreeGroup.lift y W) :=
      DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun a => ι (y a))
        (ι.comp (FreeGroup.lift y)) fun a => by simp) W
    rw [hι']
    rcases hW with ⟨a, rfl⟩ | rfl | ⟨i, rfl⟩
    · have : y (some a) * x none * (y (some a))⁻¹ = x none ^ (baseSign a : ℤ) := by
        rcases a with k | p
        · simpa [y, baseSign] using mul_inv_eq_iff_eq_mul.2 (hcomm k).eq.symm
        · exact (hx.conj (Sum.inr p)).trans (by cases ε <;> rfl)
      simp only [map_mul, map_inv, map_zpow, fibreGen, FreeGroup.lift_apply_of]
      show ι (y (some a)) * ι (x none) * (ι (y (some a)))⁻¹ * ι (x none) ^ (-(baseSign a : ℤ)) = 1
      rw [← map_inv, ← map_mul, ← map_mul, this, map_zpow, zpow_neg, mul_inv_cancel]
    · rw [hbase, map_one]
    · simpa [y, fibreGen] using hkill i
  let F : BorderedGroup ε g (m + 1) α β →* P := PresentedGroup.toGroup hrel
  have hF : ∀ a, F (PresentedGroup.of a) = ι (y a) := fun a => PresentedGroup.toGroup.of hrel
  -- back
  let f : Option (Gen ε g (r + m)) → BorderedGroup ε g (m + 1) α β := fun a =>
    a.elim fibre fun a => PresentedGroup.of (some (Sum.map Fin.castSucc id a))
  obtain ⟨ψ, hψ⟩ := hx.exists_hom f fun a => by
    refine (conj_fibre_bordered _).trans ?_
    simp only [f, Option.elim_some, Option.elim_none, sign_of]
    rcases a with i | p
    · rfl
    · cases ε <;> rfl
  have hψc : ∀ k, ψ (c k) = PresentedGroup.of (some (cone k)) := fun k => by
    refine Fin.lastCases ?_ (fun i => by rw [← hc, hψ]; rfl) k
    have hψW : ∀ W, ψ (FreeGroup.lift x (liftWord W)) =
        FreeGroup.lift (fun a => f (some a)) W := fun W =>
      DFunLike.congr_fun (FreeGroup.ext_hom ((ψ.comp (FreeGroup.lift x)).comp liftWord)
        (FreeGroup.lift fun a => f (some a)) fun a => by simp [liftWord, hψ]) W
    have hB : FreeGroup.lift (fun a => (PresentedGroup.of (some a) : BorderedGroup ε g (m + 1) α β))
        (baseWord ε g (r + (m + 1))) = 1 := by
      rw [← lift_liftWord, ← PresentedGroup.one_of_mem (rels := borderedRels ε g (m + 1) α β)
        (Or.inr (Set.mem_insert _ _))]
      exact DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift PresentedGroup.of)
        (PresentedGroup.mk _) fun _ => FreeGroup.lift_apply_of) _
    rw [hlast, map_mul, map_mul, map_inv, map_inv, hψW, hψW]
    have hB := (lift_baseWord_succ (N := r + m) _).symm.trans hB
    rw [baseWord, map_mul, map_list_prod, List.map_map]
    simp only [Function.comp_def, FreeGroup.lift_apply_of] at hB ⊢
    set Q := ((List.finRange (r + m)).map fun i => f (some (cone i))).prod
    set S := FreeGroup.lift (fun a : Gen ε g (r + m) => f (some a)) (surfaceWord ε g (r + m))
    have h1 : Q * PresentedGroup.of (some (cone (Fin.last (r + m)))) * S = 1 := hB
    calc S * (Q * S)⁻¹ * S⁻¹ = Q⁻¹ * 1 * S⁻¹ := by group
      _ = _ := by rw [← h1]; group
  obtain ⟨φ, hφ⟩ := hext ψ fun i => by
    rw [map_mul, map_pow, map_zpow, hψc, hψ]
    exact (show PresentedGroup.mk (borderedRels ε g (m + 1) α β) _ = 1 from
      PresentedGroup.one_of_mem (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  have h₁ : φ.comp F = MonoidHom.id _ := PresentedGroup.ext fun a => by
    rw [MonoidHom.comp_apply, hF, hφ]
    rcases a with _ | (k | p)
    · exact hψ none
    · exact hψc k
    · exact hψ (some (Sum.inr p))
  have hE : (F.comp φ).comp ι = ι := MonoidHom.eq_of_eqOn_dense hx.closure_eq (by
    rintro _ ⟨a, rfl⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hφ, hψ]
    rcases a with _ | (i | p)
    · exact hF none
    · exact (hF _).trans (congrArg ι (hc i).symm)
    · exact hF _)
  have h₂ : F.comp φ = MonoidHom.id _ := MonoidHom.ext fun p => by
    obtain ⟨z, rfl⟩ := hι p
    exact DFunLike.congr_fun hE z
  refine ⟨φ.toMulEquiv F h₂ h₁, (hφ _).trans (hψ none), fun j => (hφ _).trans (hψc _)⟩

end LowDimensionalTopology.SeifertBordered
