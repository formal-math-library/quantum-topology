/-
The twists about the curves that cut off chosen handles, as automorphisms of a free group.
-/
import Canon.Lemmas.StableMappingClass.Johnson.WordTorelli
import Canon.Lemmas.StableMappingClass.Torelli.FiniteFamily
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.StandardStabiliser

/-!
# Twists about curves that cut off handles

For an increasing choice `T` of handles the automorphism `twist T` is the extension of the
conjugation by the surface word of the chosen handles: the Dehn twist about the separating curve
that cuts these handles off.

## Main definitions and results

* `StableMappingClass.Handles.twist T`
* `StableMappingClass.Handles.twist_mem_wordTorelli`
* `StableMappingClass.Handles.twist_conj_ext`: it commutes with what is supported on `T`.
* `StableMappingClass.Handles.twist_apply`: on a chosen handle it is a conjugation.
-/

open scoped commutatorElement
open Surface Surface.Johnson
open StableMappingClass.Johnson

noncomputable section

namespace StableMappingClass.Handles

variable {k l g : ℕ}

/-- The exponents of what is passed over vanish. -/
@[simp] theorem expo_skip (T : Fin k ↪o Fin g) (m : ℕ) : expo (skip T m) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [skip, expo_mul, ih]
    split_ifs <;> simp [commutatorElement_def]

/-- Extension maps the word Torelli group into the word Torelli group. -/
theorem ext_mem_wordTorelli (T : Fin k ↪o Fin g) {α : MulAut (FreeGroup (Fin k ⊕ Fin k))}
    (hα : α ∈ wordTorelli k) : ext T α ∈ wordTorelli g := by
  refine ⟨ext_mem_wordStabilizer T hα.1, MonoidHom.mem_ker.2 ?_⟩
  refine LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun x n => ?_)
  revert n
  refine forall_gen T (fun y n => ?_) (fun x hx n => Unimodular.homAction_ext_single T α hx n) x
  have h := Unimodular.homAction_ext_inclVec T α (Finsupp.single y n)
  rw [MonoidHom.mem_ker.1 hα.2, LinearEquiv.one_eq_refl, LinearEquiv.refl_apply,
    Unimodular.inclVec_single] at h
  exact h

/-- The conjugation by the surface word lies in the word Torelli group. -/
theorem conj_surfaceRelator_mem (g : ℕ) :
    MulAut.conj (surfaceRelator g) ∈ wordTorelli g :=
  mem_wordTorelli_iff.2 ⟨by simp, fun f => by simp⟩

/-- The twist about the curve that cuts off the chosen handles. -/
def twist (T : Fin k ↪o Fin g) : MulAut (FreeGroup (Fin g ⊕ Fin g)) :=
  ext T (MulAut.conj (surfaceRelator k))

/-- The twist lies in the word Torelli group. -/
theorem twist_mem_wordTorelli (T : Fin k ↪o Fin g) : twist T ∈ wordTorelli g :=
  ext_mem_wordTorelli T (conj_surfaceRelator_mem k)

/-- The twist of a choice inside a choice is the extension of the twist. -/
theorem ext_twist (T : Fin k ↪o Fin g) (U : Fin l ↪o Fin k) :
    ext T (twist U) = twist (U.trans T) :=
  ext_ext T U _

/-- The twist commutes with the extensions along the same choice. -/
theorem twist_conj_ext (T : Fin k ↪o Fin g) {α : MulAut (FreeGroup (Fin k ⊕ Fin k))}
    (hα : α ∈ wordStabilizer k) : ext T α * twist T * (ext T α)⁻¹ = twist T := by
  rw [twist, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def] at hα
  refine MulEquiv.ext fun a => ?_
  simp [hα]

/-- The word of the chosen handles inside the large free group. -/
theorem incl_surfaceRelator (T : Fin k ↪o Fin g) :
    incl T (surfaceRelator k) = surfaceRelator g * (skip T g)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← prefixWord_self, ← prefixWord_self,
    prefixWord_eq T g le_rfl, countBelow_self]

/-- On the generators of a chosen handle the twist is a conjugation. -/
theorem twist_apply (T : Fin k ↪o Fin g) {x : Fin g ⊕ Fin g} {i : Fin k}
    (hx : Sum.elim id id x = T i) :
    twist T (FreeGroup.of x) =
      MulAut.conj ((skip T (T i))⁻¹ * surfaceRelator g * (skip T g)⁻¹ * skip T (T i))
        (FreeGroup.of x) := by
  obtain ⟨y, rfl, rfl⟩ : ∃ y, Sum.map T T y = x ∧ Sum.elim id id y = i := by
    rcases x with j | j
    · exact ⟨.inl i, by simp at hx; simp [hx], rfl⟩
    · exact ⟨.inr i, by simp at hx; simp [hx], rfl⟩
  rw [twist, ext_apply, extHom_of_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
    map_mul, map_inv, incl_surfaceRelator, incl_of, inclGen, MulAut.conj_apply]
  group

/-- If all handles below `m` are chosen nothing is passed over below `m`. -/
theorem skip_eq_one (T : Fin k ↪o Fin g) {m : ℕ}
    (h : ∀ i : Fin g, (i : ℕ) < m → i ∈ Set.range T) : skip T m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [skip, ih (fun i hi => h i (hi.trans (Nat.lt_succ_self m))), one_mul]
    by_cases hm : m < g
    · rw [dif_pos hm, if_pos (h ⟨m, hm⟩ (Nat.lt_succ_self m))]
    · rw [dif_neg hm]

/-- If no handle below `m` is chosen all handles below `m` are passed over. -/
theorem skip_eq_prefixWord (T : Fin k ↪o Fin g) {m : ℕ}
    (h : ∀ i : Fin g, (i : ℕ) < m → i ∉ Set.range T) : skip T m = prefixWord g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [skip, prefixWord, ih (fun i hi => h i (hi.trans (Nat.lt_succ_self m)))]
    by_cases hm : m < g
    · rw [dif_pos hm, dif_pos hm, if_neg (h ⟨m, hm⟩ (Nat.lt_succ_self m))]
    · rw [dif_neg hm, dif_neg hm]

end StableMappingClass.Handles
