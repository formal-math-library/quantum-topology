import Canon.Lemmas.StableMappingClass.Stability.ListComplex
import Canon.Published3.HomologicalStability.OrderedComplex

/-!
# Complexes of lists are complexes of ordered simplices

The simplices with `k` entries are recorded as lists of length `k` or as functions on `Fin k`.

## Main results

* `Published3.Links.ListComplexes.orderedEquiv`: the complexes `GroupStability.ListComplex` are the
  complexes `Published3.OrderedComplex`.
* `Published3.Links.ListComplexes.faceEquiv`: corresponding complexes have the same simplices, and
  `faceEquiv_face`, `faceEquiv_smul`: the same faces and the same action of the group.
-/

namespace Published3.Links.ListComplexes

open StableMappingClass.GroupStability

/-- Leaving out an entry of a tuple, written as a list. -/
theorem ofFn_removeNth {V : Type*} {k : ℕ} (i : Fin (k + 1)) (σ : Fin (k + 1) → V) :
    List.ofFn (i.removeNth σ) = (List.ofFn σ).eraseIdx i := by
  refine List.ext_getElem (by simp [List.length_eraseIdx, i.2]) fun j h₁ h₂ => ?_
  simp only [List.getElem_ofFn, List.getElem_eraseIdx, Fin.removeNth]
  split_ifs with h
  · exact congrArg σ (Fin.succAbove_of_castSucc_lt _ _ h)
  · exact congrArg σ (Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h))

variable {G V : Type} [Group G] [MulAction G V]

/-- A group element acting on the entries of a tuple, written as a list. -/
theorem ofFn_smul {k : ℕ} (g : G) (σ : Fin k → V) :
    List.ofFn (g • σ) = (List.ofFn σ).map (g • ·) := by
  rw [List.map_ofFn]
  rfl

/-- **Complexes of lists are complexes of ordered simplices.** -/
def orderedEquiv : ListComplex G V ≃ OrderedComplex G V where
  toFun C :=
    { simplices := fun k => {σ | List.ofFn σ ∈ C.faces k}
      removeNth_mem := fun hσ i => by
        rw [Set.mem_ofPred, ofFn_removeNth]
        exact C.eraseIdx_mem i hσ
      smul_mem := fun hσ g => by
        rw [Set.mem_ofPred, ofFn_smul]
        exact C.map_smul_mem g hσ }
  invFun X :=
    { faces := fun k => List.ofFn '' X.simplices k
      length_eq := by
        rintro k _ ⟨σ, -, rfl⟩
        exact List.length_ofFn
      eraseIdx_mem := by
        rintro k _ i ⟨σ, hσ, rfl⟩
        exact ⟨_, X.removeNth_mem hσ i, ofFn_removeNth i σ⟩
      map_smul_mem := by
        rintro g k _ ⟨σ, hσ, rfl⟩
        exact ⟨_, X.smul_mem hσ g, ofFn_smul g σ⟩ }
  left_inv C := by
    obtain ⟨F, hl, he, hs⟩ := C
    refine (ListComplex.mk.injEq ..).mpr (funext fun k => Set.ext fun l => ⟨?_, fun h => ?_⟩)
    · rintro ⟨σ, hσ, rfl⟩
      exact hσ
    · obtain rfl := hl h
      exact ⟨l.get, by rwa [Set.mem_ofPred, List.ofFn_get], List.ofFn_get l⟩
  right_inv X := by
    obtain ⟨S, hr, hs⟩ := X
    refine (OrderedComplex.mk.injEq ..).mpr (funext fun k => Set.ext fun σ => ?_)
    exact List.ofFn_injective.mem_set_image

variable (C : ListComplex G V)

/-- The simplices of corresponding complexes. -/
noncomputable def faceEquiv (k : ℕ) : (orderedEquiv C).simplices k ≃ C.Face k :=
  Equiv.ofBijective (fun σ => ⟨List.ofFn σ.1, σ.2⟩)
    ⟨fun σ τ h => Subtype.ext (List.ofFn_injective (congrArg Subtype.val h)), fun ⟨l, hl⟩ => by
      obtain rfl := C.length_eq hl
      have h : List.ofFn l.get ∈ C.faces l.length := by rwa [List.ofFn_get]
      exact ⟨⟨l.get, h⟩, Subtype.ext (List.ofFn_get l)⟩⟩

/-- Corresponding simplices have corresponding faces. -/
theorem faceEquiv_face {k : ℕ} (i : Fin (k + 1)) (σ : (orderedEquiv C).simplices (k + 1)) :
    faceEquiv C k ((orderedEquiv C).face i σ) = C.face i (faceEquiv C (k + 1) σ) :=
  Subtype.ext (ofFn_removeNth i σ.1)

/-- The group acts in the same way on corresponding simplices. -/
theorem faceEquiv_smul {k : ℕ} (g : G) (σ : (orderedEquiv C).simplices k) :
    faceEquiv C k ⟨g • σ.1, (orderedEquiv C).smul_mem σ.2 g⟩ = g • faceEquiv C k σ :=
  Subtype.ext (ofFn_smul g σ.1)

end Published3.Links.ListComplexes
