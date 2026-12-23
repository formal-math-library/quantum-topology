/-
Tetrahedra with common faces as oriented gluings.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Stage
import Canon.Published3.Manifold3.OrientedGluing

/-!
# Tetrahedra with common faces as oriented gluings

The proofs on normal surfaces give tetrahedra by their vertices in order and glue the faces that two
tetrahedra have in common.  Their conditions on the vertices say that this is an oriented gluing.

## Main definitions

* `Published3.Links.StageData.IsGluingAlong`: the gluing of the common faces.

## Main results

* `Published3.Links.StageData.isStageData_iff`
-/

open Equiv NormalSurfaces.Knottedness Stage

namespace Published3.Links.StageData

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V}

/-- The gluing `G` is that of the common faces of different tetrahedra, with their common vertices
on each other. -/
def IsGluingAlong (v : Fin n → Fin 4 → V) (G : PartialGluing n) : Prop :=
  ∀ p q σ, G.pairing p = some (q, σ) ↔
    Matched v p q ∧ σ p.2 = q.2 ∧ ∀ x, x ≠ p.2 → v q.1 (σ x) = v p.1 x

/-- Tetrahedra with a common face have a relabelling that fits their common vertices. -/
theorem exists_perm (hv : ∀ i, Function.Injective (v i)) {p q : Fin n × Fin 4}
    (h : Matched v p q) :
    ∃ σ : Perm (Fin 4), σ p.2 = q.2 ∧ ∀ x, x ≠ p.2 → v q.1 (σ x) = v p.1 x := by
  have h1 : ∀ x : Fin 4, ∃ y, (x = p.2 → y = q.2) ∧ (x ≠ p.2 → y ≠ q.2 ∧ v q.1 y = v p.1 x) := by
    intro x
    by_cases hx : x = p.2
    · exact ⟨q.2, fun _ => rfl, fun h => (h hx).elim⟩
    · have hm : v p.1 x ∈ faceSet v q :=
        h.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩)
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hm
      exact ⟨y, fun h => (hx h).elim, fun _ => ⟨(Finset.mem_erase.1 hy).1, hyx⟩⟩
  choose f hf hf' using h1
  have hinj : Function.Injective f := fun x y hxy => by
    by_cases hx : x = p.2 <;> by_cases hy : y = p.2
    · rw [hx, hy]
    · exact ((hf' y hy).1 (hxy ▸ hf x hx)).elim
    · exact ((hf' x hx).1 (hxy.trans (hf y hy))).elim
    · exact hv p.1 ((hf' x hx).2.symm.trans ((congrArg (v q.1) hxy).trans (hf' y hy).2))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf _ rfl,
    fun x hx => (hf' x hx).2⟩

omit [DecidableEq V] in
/-- Such a relabelling is unique. -/
theorem perm_unique (hv : ∀ i, Function.Injective (v i)) {p q : Fin n × Fin 4} {σ τ : Perm (Fin 4)}
    (hσ : σ p.2 = q.2 ∧ ∀ x, x ≠ p.2 → v q.1 (σ x) = v p.1 x)
    (hτ : τ p.2 = q.2 ∧ ∀ x, x ≠ p.2 → v q.1 (τ x) = v p.1 x) : σ = τ := by
  refine Equiv.ext fun x => ?_
  by_cases hx : x = p.2
  · rw [hx, hσ.1, hτ.1]
  · exact hv q.1 ((hσ.2 x hx).trans (hτ.2 x hx).symm)

/-- The common faces of stage data have a gluing. -/
theorem exists_isGluingAlong (h : IsStageData v) : ∃ G : PartialGluing n, IsGluingAlong v G := by
  classical
  let P : Fin n × Fin 4 → (Fin n × Fin 4) × Perm (Fin 4) → Prop := fun p r =>
    Matched v p r.1 ∧ r.2 p.2 = r.1.2 ∧ ∀ x, x ≠ p.2 → v r.1.1 (r.2 x) = v p.1 x
  let f : Fin n × Fin 4 → Option ((Fin n × Fin 4) × Perm (Fin 4)) := fun p =>
    if e : ∃ r, P p r then some e.choose else none
  have hf : ∀ p q σ, f p = some (q, σ) ↔ P p (q, σ) := fun p q σ => by
    by_cases e : ∃ r, P p r
    · rw [show f p = some e.choose from dif_pos e, Option.some_inj]
      refine ⟨fun h' => h' ▸ e.choose_spec, fun h' => ?_⟩
      have hq := h.matched_unique p _ _ e.choose_spec.1 h'.1
      exact Prod.ext hq (perm_unique h.injective (hq ▸ e.choose_spec.2) h'.2)
    · rw [show f p = none from dif_neg e]
      exact iff_of_false (fun h' => nomatch h') fun h' => e ⟨_, h'⟩
  refine ⟨⟨f, fun p q σ e => ?_, fun p q σ e h' => ?_, fun p q σ e => ?_⟩, hf⟩
  · obtain ⟨h1, h2, h3⟩ := (hf p q σ).1 e
    refine (hf q p σ⁻¹).2 ⟨h1.symm, Perm.inv_eq_iff_eq.2 h2.symm, fun x hx => ?_⟩
    have := h3 (σ⁻¹ x) fun h' => hx ((Perm.inv_eq_iff_eq.1 h').trans h2)
    rw [← this]
    exact congrArg (v q.1) (σ.apply_symm_apply x)
  · exact ((hf p q σ).1 e).1.1 (congrArg Prod.fst h')
  · exact ((hf p q σ).1 e).2.1

/-- **Stage data are oriented gluings** of tetrahedra with four vertices along common faces. -/
theorem isStageData_iff : IsStageData v ↔ (∀ i, Function.Injective (v i)) ∧
    ∃ G : PartialGluing n, IsGluingAlong v G ∧ IsOrientedGluing G := by
  refine ⟨fun h => ?_, fun ⟨hv, G, hG, ho⟩ =>
    ⟨hv, fun p q q' hq hq' => ?_, fun p q h σ h1 h2 => ?_⟩⟩
  · obtain ⟨G, hG⟩ := exists_isGluingAlong h
    exact ⟨h.injective, G, hG, fun p q σ e =>
      h.coherent p q ((hG p q σ).1 e).1 σ ((hG p q σ).1 e).2.1 ((hG p q σ).1 e).2.2⟩
  · obtain ⟨σ, hσ⟩ := exists_perm hv hq
    obtain ⟨τ, hτ⟩ := exists_perm hv hq'
    have := ((hG p q σ).2 ⟨hq, hσ⟩).symm.trans ((hG p q' τ).2 ⟨hq', hτ⟩)
    exact congrArg Prod.fst (Option.some.inj this)
  · exact ho p q σ ((hG p q σ).2 ⟨h, h1, h2⟩)

end Published3.Links.StageData
