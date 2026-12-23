/-
The Torelli group of the word as a normal closure.
-/
import Canon.Lemmas.StableMappingClass.Johnson.TauValues
import Canon.Lemmas.StableMappingClass.Torelli.Lantern
import Canon.Lemmas.StableMappingClass.Torelli.PushTranslations

/-!
# Normal generation of the Torelli group

By induction on the genus through `GenusStep`: a normal subgroup of the stabiliser of the word
that contains the bounding pair maps of neighbouring handles and the twists about single handles
contains the Torelli group, and every isometry of the lattice is induced.  For three or more
handles the bounding pair map of genus one therefore normally generates the Torelli group.

## Main results

* `StableMappingClass.Torelli.ker_wordAction_le`
* `StableMappingClass.Torelli.exists_wordAction_eq`, `exists_wordAction_topA_eq`
* `StableMappingClass.Torelli.closure_conjugates_bpMap_eq`
-/

noncomputable section

namespace StableMappingClass.Torelli

open Surface.Johnson (wordStabilizer Homology form)
open StableMappingClass.Handles (ext firstHandles)
open StableMappingClass.Johnson (homAction wordTorelli)
open StableMappingClass.Unimodular (isometries IsPrimitive topA topB lower inclVec)

variable {g n : ℕ}

/-- The seeds act trivially on exponents. -/
theorem torelliSeeds_subset_ker : torelliSeeds g ⊆ (wordAction g).ker := by
  rintro _ (⟨i, h, rfl⟩ | ⟨i, h, rfl⟩)
  · exact (Johnson.bpMap_mem_wordTorelli i (i + 1) h).2
  · exact (Johnson.sepTwist_mem_wordTorelli i (i + 1) h).2

/-- The seeds of the first handles are seeds. -/
theorem wordExt_mem_torelliSeeds {x : wordStabilizer n} (hx : x ∈ torelliSeeds n) :
    wordExt n x ∈ torelliSeeds (n + 1) := by
  rcases hx with ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
  · exact Or.inl ⟨i, h.trans n.lt_succ_self, Subtype.ext (ext_firstHandles_bpMap _ h)⟩
  · exact Or.inr ⟨i, h.trans n.lt_succ_self, Subtype.ext (ext_firstHandles_sepTwist _ h)⟩

/-- Modulo the seeds the square of the half turn inverts the push. -/
theorem conj_halfTurn_sq_push_mem {M : Subgroup (wordStabilizer (n + 1))} [M.Normal]
    (hM : torelliSeeds (n + 1) ⊆ M) {m : ℕ} (hm : m + 1 = n) :
    halfTurn (n + 1) n ^ 2 * push (n + 1) m * (halfTurn (n + 1) n ^ 2)⁻¹ ∈ levelGroup M := by
  subst hm
  have hs : m + 1 < m + 1 + 1 := Nat.lt_succ_self _
  have hconj : ∀ y x, y * x * y⁻¹ ∈ M ↔ x ∈ M := fun y x => by
    rw [Subgroup.Normal.mem_comm_iff ‹_›, inv_mul_cancel_left]
  have hd : pushDefect (m + 1 + 1) m ∈ M := pushDefect_mem hM hs
  have hX : halfTurn (m + 1 + 1) (m + 1) ^ 2 * push (m + 1 + 1) m *
      (halfTurn (m + 1 + 1) (m + 1) ^ 2)⁻¹ * push (m + 1 + 1) m ∈ M := by
    rw [← hconj (levelD (m + 1 + 1) m), conj_halfTurn_sq_push hs,
      hconj]
    exact M.inv_mem hd
  simpa [mul_assoc] using mul_mem (le_levelGroup hX)
    (inv_mem (push_mem_levelGroup (M := M) (m := m) rfl))

/-- The twist of the only handle moves the second class by multiples of the first. -/
theorem wordAction_levelA_zpow (z : ℤ) :
    wordAction (n + 1) (levelA (n + 1) n ^ z) (topA n) = topA n ∧
      wordAction (n + 1) (levelA (n + 1) n ^ z) (topB n) = topB n - z • topA n := by
  obtain ⟨ha, hb⟩ := homAction_levelA_top (n := n)
  rw [← wordAction_apply] at ha hb
  induction z using Int.induction_on with
  | zero => simp
  | succ z ih =>
    rw [zpow_add_one, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha, hb, map_sub,
      ih.1, ih.2]
    exact ⟨rfl, by module⟩
  | pred z ih =>
    have ha' : (wordAction (n + 1) (levelA (n + 1) n))⁻¹ (topA n) = topA n :=
      (LinearEquiv.symm_apply_eq _).2 ha.symm
    have hb' : (wordAction (n + 1) (levelA (n + 1) n))⁻¹ (topB n) = topB n + topA n :=
      (LinearEquiv.symm_apply_eq _).2 (by rw [map_add, ha, hb, sub_add_cancel])
    rw [zpow_sub_one, map_mul, map_inv, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha', hb',
      map_add, ih.1, ih.2]
    exact ⟨rfl, by module⟩

/-- The level group over the translations in genus one. -/
theorem levelGroup_one_fix_and_realise {M : Subgroup (wordStabilizer 1)} [M.Normal]
    (hker : M ≤ (wordAction 1).ker) :
    (∀ l ∈ levelGroup M, wordAction 1 l (topB 0) = topB 0 → l ∈ (wordExt 0).range ⊔ M) ∧
      ∀ (k : ℤ) (r : Homology 0), ∃ l ∈ levelGroup M,
        wordAction 1 l (topB 0) = topB 0 + k • topA 0 + inclVec (lower 0) r := by
  refine ⟨fun l hl hfix => ?_, fun k r => ⟨levelA 1 0 ^ (-k),
    Subgroup.zpow_mem _ levelA_mem_levelGroup _, ?_⟩⟩
  · have hle : levelGroup M ≤ Subgroup.zpowers (levelA 1 0) ⊔ M := by
      refine sup_le (sup_le ?_ ((Subgroup.closure_le _).2 ?_)) le_sup_right
      · rintro _ ⟨γ, rfl⟩
        rw [Subsingleton.elim γ 1, map_one]
        exact one_mem _
      · rintro _ (rfl | ⟨k, hk, -⟩)
        · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
        · omega
    obtain ⟨_, hp, x, hx, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hle hl)
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 hp
    have hz : z • topA 0 = 0 := by
      rwa [map_mul, LinearEquiv.mul_apply, MonoidHom.mem_ker.1 (hker hx),
        LinearEquiv.coe_one, id_eq, (wordAction_levelA_zpow z).2, sub_eq_self] at hfix
    obtain rfl : z = 0 := by simpa using DFunLike.congr_fun hz (Sum.inl (Fin.last 0))
    simpa using Subgroup.mem_sup_right hx
  · rw [(wordAction_levelA_zpow _).2, Subsingleton.elim r 0, map_zero]
    module

/-- **Normal generation.** A normal subgroup containing the seeds contains the kernel of the
action, every isometry is induced, the action is transitive on primitive classes, and the
stabiliser of `topA` is the level group of the kernel. -/
theorem normalGeneration (g : ℕ) :
    (∀ M : Subgroup (wordStabilizer g), M.Normal → torelliSeeds g ⊆ M →
      (wordAction g).ker ≤ M) ∧
    (∀ A ∈ isometries (form (g := g)), ∃ φ, wordAction g φ = A) ∧
    ∀ m, g = m + 1 →
      (∀ x : Homology (m + 1), IsPrimitive form x →
        ∃ φ : wordStabilizer (m + 1), wordAction (m + 1) φ (topA m) = x) ∧
      ∀ φ : wordStabilizer (m + 1), wordAction (m + 1) φ (topA m) = topA m →
        φ ∈ levelGroup (wordAction (m + 1)).ker := by
  induction g with
  | zero =>
    refine ⟨fun M _ _ φ _ => ?_, fun A _ => ⟨1, ?_⟩, fun m h => by omega⟩
    · rw [show φ = 1 from Subsingleton.elim _ _]
      exact one_mem M
    · exact LinearEquiv.ext fun x => Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨hker, hsurj, hprev⟩ := ih
    have data : ∀ M : Subgroup (wordStabilizer (n + 1)), M.Normal → torelliSeeds (n + 1) ⊆ M →
        M ≤ (wordAction (n + 1)).ker →
        (∀ γ : wordStabilizer n, wordAction n γ = 1 → wordExt n γ ∈ M) ∧
        (∀ l ∈ levelGroup M, wordAction (n + 1) l (topB n) = topB n →
          l ∈ (wordExt n).range ⊔ M) ∧
        (∀ (k : ℤ) (r : Homology n), ∃ l ∈ levelGroup M,
          wordAction (n + 1) l (topB n) = topB n + k • topA n + inclVec (lower n) r) ∧
        Unimodular.CoverData (wordAction (n + 1)) (topA n) (-topB n) (halfTurn (n + 1) n)⁻¹
          (levelGroup M) := by
      intro M hM hseed hle
      have hbelow : ∀ γ : wordStabilizer n, wordAction n γ = 1 → wordExt n γ ∈ M := fun γ hγ =>
        hker (M.comap (wordExt n)) (hM.comap _) (fun x hx => hseed (wordExt_mem_torelliSeeds hx))
          hγ
      obtain ⟨hF, hR⟩ : (∀ l ∈ levelGroup M, wordAction (n + 1) l (topB n) = topB n →
          l ∈ (wordExt n).range ⊔ M) ∧ ∀ (k : ℤ) (r : Homology n), ∃ l ∈ levelGroup M,
          wordAction (n + 1) l (topB n) = topB n + k • topA n + inclVec (lower n) r := by
        cases n with
        | zero => exact levelGroup_one_fix_and_realise hle
        | succ m => exact levelGroup_fix_and_realise ⟨hseed, hbelow, hsurj, (hprev m rfl).2⟩ hle
      exact ⟨hbelow, hF, hR, coverData_levelGroup hle (closure_levelTwists _)
        (hseed (Or.inr ⟨n, n.lt_succ_self, rfl⟩)) hF hR
        (fun m hm => conj_halfTurn_sq_push_mem hseed hm)
        fun m h x hx => (hprev m h).1 x hx⟩
    obtain ⟨-, -, hR, D⟩ := data (wordAction (n + 1)).ker inferInstance torelliSeeds_subset_ker
      le_rfl
    refine ⟨fun M hM hseed φ hφ => ?_, fun A hA => exists_homAction_eq D hR hsurj hA, ?_⟩
    · obtain ⟨hbelow, hF, -, D'⟩ := data (M ⊓ (wordAction (n + 1)).ker) inferInstance
        (fun x hx => ⟨hseed hx, torelliSeeds_subset_ker hx⟩) inf_le_right
      exact (mem_of_homAction_eq_one D' inf_le_right hF (fun γ hγ => hbelow γ hγ.2) hφ).1
    · intro m h
      obtain rfl : n = m := by omega
      exact ⟨fun x hx => D.exists_apply_eq hx, fun φ hφ => D.mem_of_apply_eq hφ⟩

/-- A normal subgroup containing the seeds contains the elements trivial on exponents. -/
theorem ker_wordAction_le {M : Subgroup (wordStabilizer g)} (hM : M.Normal)
    (hseed : torelliSeeds g ⊆ M) : (wordAction g).ker ≤ M :=
  (normalGeneration g).1 M hM hseed

/-- Every isometry of the lattice is induced. -/
theorem exists_wordAction_eq {A : Homology g ≃ₗ[ℤ] Homology g}
    (hA : A ∈ isometries (form (g := g))) : ∃ φ, wordAction g φ = A :=
  (normalGeneration g).2.1 A hA

/-- The stabiliser of the word is transitive on primitive classes. -/
theorem exists_wordAction_topA_eq {x : Homology (n + 1)} (hx : IsPrimitive form x) :
    ∃ φ : wordStabilizer (n + 1), wordAction (n + 1) φ (topA n) = x :=
  ((normalGeneration (n + 1)).2.2 n rfl).1 x hx

/-- **For three or more handles the bounding pair map of genus one normally generates.** -/
theorem closure_conjugates_bpMap_eq (hg : 3 ≤ g) :
    Subgroup.closure ((fun σ => σ * (bpMap 0 1 (by omega : 1 < g) : MulAut (HandleFree g)) * σ⁻¹) ''
      wordStabilizer g) = wordTorelli g := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) fun α hα => ?_
  · rintro _ ⟨σ, hσ, rfl⟩
    exact Johnson.conj_mem_wordTorelli hσ (Johnson.bpMap_mem_wordTorelli 0 1 _)
  · rw [← map_normalClosure_singleton]
    refine ⟨⟨α, hα.1⟩, ker_wordAction_le inferInstance ?_ hα.2, rfl⟩
    rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact bpMap_mem_normal _ (Subgroup.subset_normalClosure (Set.mem_singleton _)) hi
    · exact sepTwist_mem_normal _ (Subgroup.subset_normalClosure (Set.mem_singleton _)) hg hi

end StableMappingClass.Torelli
