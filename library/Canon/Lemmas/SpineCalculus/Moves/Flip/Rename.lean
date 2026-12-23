/-
A flip read with other names.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.TwoThree

/-!
# Flips with renamed vertices

A permutation `σ` of the five names that takes `P'` to `P` reads a site at `P` as a site at `P'`:
the name `v` stands for `σ v`. The two flips have the same maps of their tetrahedra, so the
identity carries one to the other.

## Main definitions

* `SpineCalculus.LinkedTriangulation.FlipSite.renamed`: the site read with other names.

## Main results

* `SpineCalculus.LinkedTriangulation.FlipSite.carryingRenamed`: the flips agree up to numbering.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic

namespace SpineCalculus.Flip

/-- The name of a vertex when the names are read through a permutation. -/
theorem name_stdOrder (m : Fin 5) (σ : Perm (Fin 5)) (π : Perm (Fin 4)) (a : Fin 4) :
    name m (stdOrder m σ π) a = σ.symm (name (σ m) π a) :=
  succAbove_stdOrder m σ π a

/-- The vertex with a name read through a permutation. -/
theorem place_stdOrder {m n : Fin 5} (σ : Perm (Fin 5)) (π : Perm (Fin 4)) (h : n ≠ m) :
    place m (stdOrder m σ π) n = place (σ m) π (σ n) := by
  refine name_injective m (stdOrder m σ π) ?_
  rw [name_place _ h, name_stdOrder, name_place _ (σ.injective.ne h), Equiv.symm_apply_apply]

/-- The maps of vertices do not see the reading of the names. -/
theorem corr_stdOrder (m n : Fin 5) (σ : Perm (Fin 5)) (π ρ : Perm (Fin 4)) :
    corr m n (stdOrder m σ π) (stdOrder n σ ρ) = corr (σ m) (σ n) π ρ := by
  refine Equiv.ext fun a => name_injective n (stdOrder n σ ρ) ?_
  rw [name_corr, name_stdOrder, name_stdOrder, name_corr]
  generalize name (σ m) π a = z
  obtain ⟨z, rfl⟩ := σ.surjective z
  rw [σ.injective.swap_apply, σ.symm_apply_apply, σ.symm_apply_apply]

/-- The weights of a point read with other names. -/
theorem weight_stdOrder (m : Fin 5) (σ : Perm (Fin 5)) (π : Perm (Fin 4))
    (x : stdSimplex ℝ (Fin 4)) : weight m (stdOrder m σ π) x = weight (σ m) π x ∘ σ := by
  funext v
  obtain rfl | hv := eq_or_ne v m
  · rw [Function.comp_apply, weight_self, weight_self]
  · obtain ⟨a, rfl⟩ : ∃ a, name m (stdOrder m σ π) a = v := ⟨_, name_place _ hv⟩
    rw [weight_name, Function.comp_apply, name_stdOrder, Equiv.apply_symm_apply, weight_name]

/-- The change of weights commutes with reading other names. -/
theorem shift_comp {P P' : Finset (Fin 5)} (σ : Perm (Fin 5)) (hσ : ∀ v, σ v ∈ P ↔ v ∈ P')
    (hP : Pᶜ.Nonempty) (hP' : P'ᶜ.Nonempty) (u : Fin 5 → ℝ) :
    shift hP' (u ∘ σ) = shift hP u ∘ σ := by
  have hc : P'ᶜ.map σ.toEmbedding = Pᶜ := by
    ext v
    obtain ⟨v, rfl⟩ := σ.surjective v
    simp [hσ]
  have hp : P'.map σ.toEmbedding = P := by
    ext v
    obtain ⟨v, rfl⟩ := σ.surjective v
    simp [hσ]
  have hl : least hP' (u ∘ σ) = least hP u := by
    refine le_antisymm (Finset.le_inf' _ _ fun v hv => ?_) (Finset.le_inf' _ _ fun v hv => ?_)
    · refine (Finset.inf'_le _ (b := σ.symm v) ?_).trans_eq (congrArg u (σ.apply_symm_apply v))
      rw [mem_compl] at hv ⊢
      rwa [← hσ, σ.apply_symm_apply]
    · refine Finset.inf'_le _ ?_
      rw [mem_compl] at hv ⊢
      rwa [hσ]
  funext v
  simp only [Function.comp_apply, shift, hσ, hl]
  rw [← card_map σ.toEmbedding (s := P'), hp, ← card_map σ.toEmbedding (s := P'ᶜ), hc]

end SpineCalculus.Flip

namespace SpineCalculus.LinkedTriangulation.FlipSite

open Flip

variable {M : Type*} [TopologicalSpace M] {X : LinkedTriangulation M} {P P' : Finset (Fin 5)}
  (s : X.FlipSite P) (σ : Perm (Fin 5)) (hσ : ∀ v, σ v ∈ P ↔ v ∈ P')

/-- The old name that a name of the renamed site stands for. -/
def oldPole (m : ↥P') : ↥P :=
  ⟨σ m, (hσ m).2 m.2⟩

/-- The new name that a name of the renamed site stands for. -/
def newPole (m : ↥P'ᶜ) : ↥Pᶜ :=
  ⟨σ m, mem_compl.2 fun h => mem_compl.1 m.2 ((hσ m).1 h)⟩

/-- A site read with other names. -/
@[reducible]
def renamed : X.FlipSite P' where
  tet m := s.tet (oldPole σ hσ m)
  tet_injective _ _ h := Subtype.ext (σ.injective (congrArg Subtype.val (s.tet_injective h)))
  order m := stdOrder m σ (s.order (oldPole σ hσ m))
  glue m n h := by
    have hne : oldPole σ hσ m ≠ oldPole σ hσ n := fun e =>
      h (Subtype.ext (σ.injective (congrArg Subtype.val e)))
    obtain ⟨h1, h2⟩ := s.glue _ _ hne
    rw [place_stdOrder σ _ (Subtype.coe_injective.ne h.symm),
      place_stdOrder σ _ (Subtype.coe_injective.ne h), corr_stdOrder]
    exact ⟨h1, h2⟩
  nonempty := by
    obtain ⟨v, hv⟩ := s.nonempty
    exact ⟨σ.symm v, (hσ _).1 (by rwa [σ.apply_symm_apply])⟩
  nonempty_compl := by
    obtain ⟨v, hv⟩ := s.nonempty_compl
    refine ⟨σ.symm v, mem_compl.2 fun h => mem_compl.1 hv ?_⟩
    rw [← σ.apply_symm_apply v]
    exact (hσ _).2 h
  apex_ne hc m n h := by
    rw [place_stdOrder σ _ (Subtype.coe_injective.ne h.symm),
      place_stdOrder σ _ (Subtype.coe_injective.ne h)]
    refine s.apex_ne ?_ (oldPole σ hσ m) (oldPole σ hσ n) fun e =>
      h (Subtype.ext (σ.injective (congrArg Subtype.val e)))
    have hp : P'.map σ.toEmbedding = P := by
      ext v
      obtain ⟨v, rfl⟩ := σ.surjective v
      simp [hσ]
    rw [← hp, card_map, hc]
  notMem := by
    rintro e he ⟨m, v, w, hvm, hwm, hvw, hsub, rfl⟩
    rw [place_stdOrder σ _ hvm, place_stdOrder σ _ hwm] at he
    refine s.notMem _ he ⟨oldPole σ hσ m, σ v, σ w, σ.injective.ne hvm, σ.injective.ne hwm,
      σ.injective.ne hvw, fun z hz => ?_, rfl⟩
    have := @hsub (σ.symm z) (mem_compl.2 fun h => mem_compl.1 hz (by
      rw [← σ.apply_symm_apply z]
      exact (hσ _).2 h))
    simpa [σ.symm_apply_eq] using this

/-- The tetrahedra of the renamed site are those of the site. -/
theorem range_renamed_tet : Set.range (s.renamed σ hσ).tet = Set.range s.tet := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun m => ⟨oldPole σ hσ m, rfl⟩) ?_
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  refine ⟨⟨σ.symm p, (hσ _).1 (by rwa [σ.apply_symm_apply])⟩, congrArg s.tet (Subtype.ext ?_)⟩
  exact σ.apply_symm_apply p

/-- The tetrahedra after the flips of the two readings. -/
def renamedTetEquiv : (s.renamed σ hσ).toPatch.NewTet ≃ s.toPatch.NewTet :=
  Equiv.sumCongr
    (Equiv.subtypeEquivRight fun t => (Set.ext_iff.1 (s.range_renamed_tet σ hσ) t).not)
    (σ.subtypeEquiv fun v => by simp [hσ])

variable [T2Space M] (ord : ↥Pᶜ → Perm (Fin 4))

/-- The orders of the new tetrahedra read with other names. -/
def renamedOrder (m : ↥P'ᶜ) : Perm (Fin 4) :=
  stdOrder m σ (ord (newPole σ hσ m))

/-- The flip at a site read with other names is the flip at the site, up to numbering. -/
def carryingRenamed :
    Carrying (Homeomorph.refl M) ((s.renamed σ hσ).flip (renamedOrder σ hσ ord)) (s.flip ord) :=
  Carrying.ofImageCarrier (s.renamedTetEquiv σ hσ) (fun _ => 1)
    (fun y x => by
      rw [renamePoint_one]
      rcases y with t | q
      · rfl
      show (s.renamed σ hσ).toPatch.flipMap (renamedOrder σ hσ ord) X.quasiRegular.1 _ (.inr q) x =
        s.toPatch.flipMap ord X.quasiRegular.1 s.nonempty (.inr (newPole σ hσ q)) x
      let u : FlipPoint P' :=
        Patch.backWeights (renamedOrder σ hσ ord) (s.renamed σ hσ).nonempty q x
      let w : FlipPoint P := Patch.backWeights ord s.nonempty (newPole σ hσ q) x
      have hu : u.1 = w.1 ∘ σ := by
        refine Eq.trans (congrArg (shift (P := P'ᶜ) _) (weight_stdOrder q σ _ x)) ?_
        exact shift_comp σ (fun v => by simp [hσ]) _ _ _
      obtain ⟨m, hm, hm0⟩ := u.2.2
      refine (landing_eq ((s.renamed σ hσ).toPatch.agree_point X.quasiRegular.1) u ⟨m, hm⟩
        hm0).trans ?_
      have hw0 : w.1 (oldPole σ hσ ⟨m, hm⟩) = 0 := (congrFun hu m).symm.trans hm0
      refine Eq.trans ?_ (landing_eq (s.toPatch.agree_point X.quasiRegular.1) w
        (oldPole σ hσ ⟨m, hm⟩) hw0).symm
      refine congrArg (point X.tri X.quasiRegular.1 _) (Subtype.ext (funext fun a => ?_))
      show u.1 (name m (stdOrder m σ _) a) = w.1 (name (σ m) _ a)
      rw [hu, Function.comp_apply, name_stdOrder, Equiv.apply_symm_apply])
    (by simp only [FlipSite.carrier_flip, Homeomorph.refl_apply, Set.image_id', id_eq])

end SpineCalculus.LinkedTriangulation.FlipSite

end
