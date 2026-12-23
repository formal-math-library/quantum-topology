import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.TangleGeneral.SmoothFaces
import Mathlib.Algebra.Module.BigOperators

/-!
# Extending families from the boundary hyperplanes of an extended simplex

A class of families of elements of modules over extended simplices that is closed under sums,
differences, multiplication by coordinates and pullback extends each family given on the boundary
hyperplanes: the correction by pullback along a vertex map fixes one hyperplane without moving the
others, and the coordinates combine the extensions that avoid one hyperplane each.

## Main results

* `StableMappingClass.Classifying.IsExtensionClass.exists_eq_on_boundary`
-/

open HigherBord HigherBord.ExtSimplex

noncomputable section

namespace StableMappingClass.Classifying

variable {P : Type*} {V : P → Type*} [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]

/-- A class of families over extended simplices that is closed under the operations that build
extensions. -/
structure IsExtensionClass (good : ∀ l, (∀ p, ExtSimplex l → V p) → Prop) : Prop where
  /-- The zero family is in the class. -/
  zero : ∀ l, good l fun _ _ => 0
  /-- Sums are in the class. -/
  add : ∀ {l g h}, good l g → good l h → good l fun p s => g p s + h p s
  /-- Differences are in the class. -/
  sub : ∀ {l g h}, good l g → good l h → good l fun p s => g p s - h p s
  /-- Multiples by coordinates are in the class. -/
  coord_smul : ∀ {l g} (i : Fin (l + 1)), good l g → good l fun p s => s.1 i • g p s
  /-- Pullbacks are in the class. -/
  comp_map : ∀ {m l g} (f : Fin (m + 1) → Fin (l + 1)),
    good l g → good m fun p s => g p (map f s)

namespace IsExtensionClass

variable {good : ∀ l, (∀ p, ExtSimplex l → V p) → Prop} {l : ℕ}

/-- A finite sum is in the class. -/
theorem sum (h : IsExtensionClass good) {ι : Type*} (t : Finset ι)
    {g : ι → ∀ p, ExtSimplex l → V p} (hg : ∀ v ∈ t, good l (g v)) :
    good l fun p s => ∑ v ∈ t, g v p s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h.zero l
  | insert v t hv ih =>
    simp only [Finset.sum_insert hv]
    exact h.add (hg v (Finset.mem_insert_self v t))
      (ih fun w hw => hg w (Finset.mem_insert_of_mem hw))

/-- A family in the class on some hyperplanes extends from them when none is opposite to a given
vertex. -/
theorem exists_eq_on_faces_of_notMem (hc : IsExtensionClass good) {F : Finset (Fin (l + 1))}
    {g : ∀ p, ExtSimplex l → V p} (v : Fin (l + 1)) (hv : v ∉ F)
    (hF : ∀ i ∈ F, ∃ h, good l h ∧ ∀ p (s : ExtSimplex l), s.1 i = 0 → h p s = g p s) :
    ∃ G, good l G ∧ ∀ i ∈ F, ∀ p s, s.1 i = 0 → G p s = g p s := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨_, hc.zero l, by simp⟩
  | insert i F hi ih =>
    obtain ⟨G, hG, hG'⟩ := ih (fun h => hv (Finset.mem_insert_of_mem h))
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    obtain ⟨h, hh, hh'⟩ := hF i (Finset.mem_insert_self i F)
    have hvi : v ≠ i := fun e => hv (e ▸ Finset.mem_insert_self i F)
    let f : Fin (l + 1) → Fin (l + 1) := Function.update id i v
    have hfi : ∀ k, f k ≠ i := fun k => by
      rcases eq_or_ne k i with rfl | hk
      · simp [f, hvi]
      · simp [f, hk]
    refine ⟨fun p s => G p s + (h p (map f s) - G p (map f s)), hc.add hG (hc.sub (hc.comp_map f hh)
      (hc.comp_map f hG)), fun j hj p s hs => ?_⟩
    show G p s + (h p (map f s) - G p (map f s)) = g p s
    rcases Finset.mem_insert.1 hj with rfl | hj
    · have e : map f s = s := HigherBord.ExtSimplex.ext (pushforward_eq_self fun k hk => by
        have : k ≠ j := fun e => hk (e ▸ hs)
        simp [f, this])
      rw [e, hh' p s hs]
      abel
    · have hjv : j ≠ v := fun e => hv (e ▸ Finset.mem_insert_of_mem hj)
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      have h0 : (map f s).1 j = 0 := by
        rw [map_val, pushforward_apply]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := (Finset.mem_filter.1 hk).2
        rcases eq_or_ne k i with rfl | hki
        · exact absurd (by simpa [f] using hk') (Ne.symm hjv)
        · rw [show k = j by simpa [f, hki] using hk']; exact hs
      rw [hh' p _ (pushforward_apply_of_forall_ne s.1 hfi), hG' j hj p _ h0, hG' j hj p s hs]
      abel

/-- **A family in the class on each boundary hyperplane extends from the boundary.** -/
theorem exists_eq_on_boundary (hc : IsExtensionClass good) (g : ∀ p, ExtSimplex (l + 1) → V p)
    (hg : ∀ j : Fin (l + 2), good l fun p s => g p (map j.succAbove s)) :
    ∃ G, good (l + 1) G ∧ ∀ j p s, s.1 j = 0 → G p s = g p s := by
  classical
  choose G hG hG' using fun v : Fin (l + 2) => hc.exists_eq_on_faces_of_notMem (g := g) v
    (Finset.notMem_erase v Finset.univ) fun i _ =>
    ⟨fun p s => g p (map i.succAbove (faceProj i s)),
      hc.comp_map (Function.invFun i.succAbove) (hg i),
      fun p s hs => congrArg (g p) (map_faceProj i s hs)⟩
  refine ⟨fun p s => ∑ v, s.1 v • G v p s, hc.sum _ fun v _ => hc.coord_smul v (hG v),
    fun i p s hs => ?_⟩
  have e : ∀ v, s.1 v • G v p s = s.1 v • g p s := fun v => by
    rcases eq_or_ne i v with rfl | h
    · simp [hs]
    · rw [hG' v i (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩) p s hs]
  simp only [e, ← Finset.sum_smul, s.2, one_smul]

end IsExtensionClass

end StableMappingClass.Classifying
