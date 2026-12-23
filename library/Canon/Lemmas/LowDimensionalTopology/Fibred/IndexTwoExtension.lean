/-
Extending homomorphisms and isomorphisms from a subgroup of index two.
-/
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-!
# Extensions from a subgroup of index two

Let `E` have index two in `G` and let `g` lie outside `E`.  A homomorphism `f` of `E` extends to
`G` with the value `c` at `g` exactly when `c` acts on the image as `g` does on `E` and has the
square `f (g * g)`.  An isomorphism of `E` with a subgroup `E'` of index two extends to an
isomorphism when `c` lies outside `E'`.

## Main results

* `LowDimensionalTopology.Fibred.exists_hom_of_index_two`.
* `LowDimensionalTopology.Fibred.exists_mulEquiv_of_index_two`.
* `LowDimensionalTopology.Fibred.hom_ext_of_index_two`.
-/

namespace LowDimensionalTopology.Fibred

variable {G H : Type*} [Group G] [Group H] {E : Subgroup G} {g : G}

/-- An element of a subgroup of index two, or its quotient by `g`, lies in the subgroup. -/
theorem mul_inv_mem_of_index_two (hE : E.index = 2) (hg : g ∉ E) {x : G} (hx : x ∉ E) :
    x * g⁻¹ ∈ E := by
  rw [Subgroup.mul_mem_iff_of_index_two hE, inv_mem_iff]
  exact iff_of_false hx hg

/-- A subgroup of index two is kept by conjugation. -/
theorem conj_mem_of_index_two (hE : E.index = 2) {x : G} (hx : x ∈ E) (y : G) :
    y * x * y⁻¹ ∈ E := by
  simp only [Subgroup.mul_mem_iff_of_index_two hE, inv_mem_iff, hx, iff_true, iff_self]

/-- Homomorphisms agree when they agree on a subgroup of index two and at one other element. -/
theorem hom_ext_of_index_two (hE : E.index = 2) (hg : g ∉ E) {F F' : G →* H}
    (hon : ∀ x ∈ E, F x = F' x) (hat : F g = F' g) : F = F' := by
  refine MonoidHom.ext fun x => ?_
  by_cases hx : x ∈ E
  · exact hon x hx
  · rw [show x = x * g⁻¹ * g by group, map_mul, map_mul F', hat,
      hon _ (mul_inv_mem_of_index_two hE hg hx)]

/-- **Extension from a subgroup of index two.**  A homomorphism of `E` extends to `G` with the
value `c` at `g` when `c` acts as `g` does and has the square of `g`. -/
theorem exists_hom_of_index_two (hE : E.index = 2) (hg : g ∉ E) (f : E →* H) {c : H}
    (hconj : ∀ x y : E, g * x * g⁻¹ = y → c * f x * c⁻¹ = f y)
    (hsq : ∀ x : E, g * g = x → c * c = f x) :
    ∃ F : G →* H, (∀ x : E, F x = f x) ∧ F g = c := by
  classical
  have hmem : ∀ x, x ∉ E → x * g⁻¹ ∈ E := fun _ => mul_inv_mem_of_index_two hE hg
  let F : G → H := fun x => if hx : x ∈ E then f ⟨x, hx⟩ else f ⟨x * g⁻¹, hmem x hx⟩ * c
  have hin : ∀ (x : G) (hx : x ∈ E), F x = f ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hout : ∀ (x : G) (hx : x ∉ E), F x = f ⟨x * g⁻¹, hmem x hx⟩ * c := fun x hx => dif_neg hx
  have hcj : ∀ (y : G) (hy : y ∈ E) (hy' : g * y * g⁻¹ ∈ E),
      c * f ⟨y, hy⟩ = f ⟨g * y * g⁻¹, hy'⟩ * c := fun y hy hy' => by
    rw [← hconj ⟨y, hy⟩ ⟨_, hy'⟩ rfl, inv_mul_cancel_right]
  have hmul : ∀ x y, F (x * y) = F x * F y := by
    intro x y
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E
    · rw [hin _ (mul_mem hx hy), hin x hx, hin y hy, ← map_mul]
      rfl
    · have hxy : x * y ∉ E := fun h => hy ((Subgroup.mul_mem_cancel_left E hx).1 h)
      rw [hout _ hxy, hin x hx, hout y hy, ← mul_assoc, ← map_mul]
      congr 2
      exact Subtype.ext (mul_assoc _ _ _)
    · have hxy : x * y ∉ E := fun h => hx ((Subgroup.mul_mem_cancel_right E hy).1 h)
      have hcy : g * y * g⁻¹ ∈ E :=
        conj_mem_of_index_two hE hy g
      rw [hout _ hxy, hout x hx, hin y hy, mul_assoc (f _) c (f _), hcj y hy hcy,
          ← mul_assoc, ← map_mul]
      congr 2
      exact Subtype.ext (show x * y * g⁻¹ = x * g⁻¹ * (g * y * g⁻¹) by group)
    · have hxy : x * y ∈ E := (Subgroup.mul_mem_iff_of_index_two hE).2 (iff_of_false hx hy)
      have hcy : g * (y * g⁻¹) * g⁻¹ ∈ E :=
        conj_mem_of_index_two hE (hmem y hy) g
      have hgg : g * g ∈ E := Subgroup.mul_self_mem_of_index_two hE g
      rw [hin _ hxy, hout x hx, hout y hy, mul_assoc (f _) c (f _ * c), ← mul_assoc c (f _) c,
          hcj _ (hmem y hy) hcy,
        mul_assoc (f _) c c, hsq ⟨_, hgg⟩ rfl, ← map_mul, ← map_mul]
      congr 1
      exact Subtype.ext
        (show x * y = x * g⁻¹ * (g * (y * g⁻¹) * g⁻¹ * (g * g)) by group)
  refine ⟨MonoidHom.mk' F hmul, fun x => hin x x.2, ?_⟩
  show F g = c
  rw [hout g hg, show (⟨g * g⁻¹, hmem g hg⟩ : E) = 1 from Subtype.ext (mul_inv_cancel g),
    map_one, one_mul]

/-- An isomorphism of subgroups of index two extends to the groups when `c`, outside the second
subgroup, acts as `g` does and has the square of `g`. -/
theorem exists_mulEquiv_of_index_two {E' : Subgroup H} (hE : E.index = 2) (hg : g ∉ E)
    (hE' : E'.index = 2) {c : H} (hc : c ∉ E') (f : E ≃* E')
    (hconj : ∀ x y : E, g * x * g⁻¹ = y → c * f x * c⁻¹ = f y)
    (hsq : ∀ x : E, g * g = x → c * c = f x) :
    ∃ F : G ≃* H, (∀ x : E, F x = f x) ∧ F g = c := by
  obtain ⟨F, hF, hFg⟩ := exists_hom_of_index_two hE hg (E'.subtype.comp f.toMonoidHom) hconj hsq
  obtain ⟨B, hB, hBc⟩ := exists_hom_of_index_two hE' hc (E.subtype.comp f.symm.toMonoidHom) (c := g)
    (fun x y h => by
      have he : g * (f.symm x : G) * g⁻¹ ∈ E := conj_mem_of_index_two hE (f.symm x).2 g
      have h' := hconj (f.symm x) ⟨_, he⟩ rfl
      rw [f.apply_symm_apply, h] at h'
      have : f.symm y = ⟨_, he⟩ := by
        rw [show y = f ⟨_, he⟩ from Subtype.ext h', f.symm_apply_apply]
      simp [this])
    (fun x h => by
      have hgg : g * g ∈ E := Subgroup.mul_self_mem_of_index_two hE g
      have h' := hsq ⟨_, hgg⟩ rfl
      rw [h] at h'
      simp [show x = f ⟨_, hgg⟩ from Subtype.ext h'])
  refine ⟨MulEquiv.mk' ⟨F, B, fun x => ?_, fun x => ?_⟩ F.map_mul, hF, hFg⟩
  · refine DFunLike.congr_fun (hom_ext_of_index_two hE hg (F := B.comp F)
      (F' := MonoidHom.id G) (fun y hy => ?_) ?_) x
    · simp [hF ⟨y, hy⟩, hB]
    · simp [hFg, hBc]
  · refine DFunLike.congr_fun (hom_ext_of_index_two hE' hc (F := F.comp B)
      (F' := MonoidHom.id H) (fun y hy => ?_) ?_) x
    · simp [hB ⟨y, hy⟩, hF]
    · simp [hBc, hFg]

end LowDimensionalTopology.Fibred
