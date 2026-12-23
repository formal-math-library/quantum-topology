/-
Labellings of the edges of a cube complex in a group.
-/
import Canon.Topology.SpecialCubeComplex
import Canon.Lemmas.Topology.CubeComplex.Subcube
import Mathlib.Data.Finset.NoncommProd

/-!
# Labellings of oriented edges

A labelling gives to each oriented edge an element of a group, the inverse one to the reversed
edge, the same one to opposite sides of squares and commuting ones to consecutive sides. Then
the label from the first corner of a cube to any other is well defined, and so is the offset of
a point of a cube: the label up to the first corner of the face whose open cube it lies in.
-/

noncomputable section

universe u w

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- A labelling of the oriented edges by a group that respects the squares. -/
structure Labelling (G : Type w) [Group G] where
  /-- The label of an oriented edge. -/
  lab : K.End → G
  /-- Reversed edges have inverse labels. -/
  lab_reverse : ∀ a, lab a.reverse = (lab a)⁻¹
  /-- Opposite sides of a square have equal labels. -/
  lab_opposite : ∀ a b, K.IsOpposite a b → lab a = lab b
  /-- Consecutive sides of a square have commuting labels. -/
  lab_commute : ∀ a b, K.Adjacent a b → Commute (lab a) (lab b)

/-- Two directions at a corner of a cube span a square of the complex. -/
theorem exists_square {n : ℕ} (e : K.cell n) (c : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    ∃ (e' : K.cell 2) (c' : Fin 2 → Bool) (k l : Fin 2), k ≠ l ∧
      K.side e c i = K.side e' c' k ∧ K.side e c j = K.side e' c' l ∧
      K.side e (Function.update c j (!c j)) i =
        K.side e' (Function.update c' l (!c' l)) k := by
  let φ : Subcube 2 n := ⟨⟨![i, j], fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all⟩, fun _ => false, c⟩
  obtain ⟨e', ψ, hr, hv, hψ⟩ := K.exists_face_of e φ
  obtain ⟨k, hk⟩ : i ∈ Set.range ψ.free := hr ▸ ⟨0, rfl⟩
  obtain ⟨l, hl⟩ : j ∈ Set.range ψ.free := hr ▸ ⟨1, rfl⟩
  let c' : Fin 2 → Bool := fun a => xor (ψ.flip a) (c (ψ.free a))
  have hc : ψ.applyCorner c' = c := funext fun x => by
    by_cases hx : x ∈ Set.range ψ.free
    · obtain ⟨a, rfl⟩ := hx
      simp [c']
    · rw [ψ.applyCorner_fixed _ hx, hv x (hr ▸ hx)]
  refine ⟨e', c', k, l, fun h => hij (by rw [← hk, ← hl, h]), ?_, ?_, ?_⟩
  · rw [← hψ.side_eq c' k, hc, hk]
  · rw [← hψ.side_eq c' l, hc, hl]
  · rw [← hψ.side_eq _ k, Subcube.applyCorner_update, hc, hk, hl]
    congr 2
    simp [c', hl]

namespace Labelling

variable {K} {G : Type w} [Group G] (Λ : K.Labelling G)

/-- The label of the side of a cube at a corner in a direction. -/
def sideLabel {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) : G :=
  Λ.lab (K.side e c i)

/-- The label of a side seen from its other corner. -/
theorem sideLabel_update_self {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) :
    Λ.sideLabel e (Function.update c i (!c i)) i = (Λ.sideLabel e c i)⁻¹ := by
  rw [sideLabel, side_update, Λ.lab_reverse, sideLabel]

/-- The label of a side does not change along the other directions. -/
theorem sideLabel_update_of_ne {n : ℕ} (e : K.cell n) (c : Fin n → Bool) {i j : Fin n}
    (hij : i ≠ j) (v : Bool) : Λ.sideLabel e (Function.update c j v) i = Λ.sideLabel e c i := by
  by_cases hv : v = c j
  · rw [hv, Function.update_eq_self]
  obtain rfl : v = !c j := by cases v <;> cases h : c j <;> simp_all
  obtain ⟨e', c', k, l, hkl, h1, -, h3⟩ := K.exists_square e c hij
  rw [sideLabel, sideLabel, h1, h3]
  exact (Λ.lab_opposite _ _
    ⟨e', c', k, l, hkl, K.isEdgeAt_side e' c' k, K.isEdgeAt_side e' _ k⟩).symm

/-- The labels of the sides at one corner commute. -/
theorem commute_sideLabel {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i j : Fin n) :
    Commute (Λ.sideLabel e c i) (Λ.sideLabel e c j) := by
  by_cases hij : i = j
  · rw [hij]
  by_cases hs : K.side e c i = K.side e c j
  · rw [sideLabel, sideLabel, hs]
  obtain ⟨e', c', k, l, hkl, h1, h2, -⟩ := K.exists_square e c hij
  refine Λ.lab_commute _ _ ⟨hs, e', c', ?_⟩
  rw [endsAt_eq_range, h1, h2]
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    obtain rfl | rfl : x = k ∨ x = l := by
      fin_cases x <;> fin_cases k <;> fin_cases l <;> simp_all
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩

/-- The label of a side depends on its direction and on its orientation only. -/
theorem sideLabel_eq {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) :
    Λ.sideLabel e c i = if c i then (Λ.sideLabel e (fun _ => false) i)⁻¹
      else Λ.sideLabel e (fun _ => false) i := by
  have key : ∀ s : Finset (Fin n), Λ.sideLabel e (fun j => if j = i ∨ j ∈ s then c j else false) i =
      Λ.sideLabel e (Function.update (fun _ => false) i (c i)) i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      congr 1
      funext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    | @insert a s ha ih =>
      rcases eq_or_ne a i with rfl | hai
      · rw [← ih]
        congr 1
        funext j
        rcases eq_or_ne j a with rfl | hj <;> simp [*]
      · rw [← ih, ← Λ.sideLabel_update_of_ne e (fun j => if j = i ∨ j ∈ s then c j else false)
          (j := a) hai.symm (c a)]
        congr 1
        funext j
        rcases eq_or_ne j a with rfl | hj
        · simp
        · simp [hj]
  have h := key Finset.univ
  simp only [Finset.mem_univ, or_true, if_true] at h
  rw [h]
  cases hc : c i
  · simp
  · simpa using Λ.sideLabel_update_self e (fun _ => false) i

/-- The factor of a direction in the label of a corner. -/
def cornerFactor {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) : G :=
  if c i then Λ.sideLabel e (fun _ => false) i else 1

/-- The factors of a corner commute. -/
theorem commute_cornerFactor {n : ℕ} (e : K.cell n) (c : Fin n → Bool) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (Function.onFun Commute (Λ.cornerFactor e c)) := fun i _ j _ _ => by
  simp only [Function.onFun, cornerFactor]
  split_ifs
  · exact Λ.commute_sideLabel e _ i j
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

/-- The label from the first corner of a cube to the corner `c`. -/
def cornerLabel {n : ℕ} (e : K.cell n) (c : Fin n → Bool) : G :=
  Finset.univ.noncommProd (Λ.cornerFactor e c) (Λ.commute_cornerFactor e c)

/-- The label of the first corner is trivial. -/
@[simp]
theorem cornerLabel_zero {n : ℕ} (e : K.cell n) : Λ.cornerLabel e (fun _ => false) = 1 := by
  rw [cornerLabel, Finset.noncommProd_eq_pow_card _ _ _ 1 (fun i _ => by simp [cornerFactor]),
    one_pow]

/-- Along a side the label is multiplied by that of the side. -/
theorem cornerLabel_update {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) :
    Λ.cornerLabel e (Function.update c i (!c i)) =
      Λ.cornerLabel e c * Λ.sideLabel e c i := by
  have key : ∀ c : Fin n → Bool, c i = false → Λ.cornerLabel e (Function.update c i true) =
      Λ.cornerLabel e c * Λ.sideLabel e (fun _ => false) i := by
    intro c hc
    simp only [cornerLabel]
    rw [← Finset.noncommProd_erase_mul _ (Finset.mem_univ i) (Λ.cornerFactor e c),
      ← Finset.noncommProd_erase_mul _ (Finset.mem_univ i)
        (Λ.cornerFactor e (Function.update c i true))]
    simp only [cornerFactor, Function.update_self, hc, if_true, Bool.false_eq_true, if_false,
      mul_one]
    congr 1
    exact Finset.noncommProd_congr rfl (fun x hx => by
      simp [cornerFactor, Function.update_of_ne (Finset.ne_of_mem_erase hx)]) _
  cases hc : c i
  · rw [Bool.not_false, key c hc, Λ.sideLabel_eq e c i, hc]
    simp
  · have h := key (Function.update c i false) (by simp)
    rw [Function.update_idem] at h
    nth_rw 1 [← hc] at h
    rw [Function.update_eq_self] at h
    rw [Bool.not_true, Λ.sideLabel_eq e c i, hc, if_pos rfl, h, mul_inv_cancel_right]

/-- The label of a corner of a face is the label of its first corner times that inside the
face. -/
theorem cornerLabel_face {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m}
    (h : K.IsFace e φ e') (c : Fin m → Bool) :
    Λ.cornerLabel e (φ.applyCorner c) =
      Λ.cornerLabel e (φ.applyCorner fun _ => false) * Λ.cornerLabel e' c := by
  have key : ∀ s : Finset (Fin m), Λ.cornerLabel e (φ.applyCorner fun i => decide (i ∈ s)) =
      Λ.cornerLabel e (φ.applyCorner fun _ => false) *
        Λ.cornerLabel e' fun i => decide (i ∈ s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hu : (fun i => decide (i ∈ insert a s)) =
          Function.update (fun i => decide (i ∈ s)) a (!decide (a ∈ s)) := funext fun i => by
        rcases eq_or_ne i a with rfl | hi <;> simp [*]
      have hf : xor (φ.flip a) (!decide (a ∈ s)) =
          !(φ.applyCorner (fun i => decide (i ∈ s)) (φ.free a)) := by
        rw [Subcube.applyCorner_free, Bool.xor_not]
      rw [hu, Subcube.applyCorner_update, hf, cornerLabel_update, cornerLabel_update, ih,
        sideLabel, h.side_eq, mul_assoc]
      rfl
  have hc : (fun i => decide (i ∈ Finset.univ.filter fun i => c i = true)) = c :=
    funext fun i => by cases hi : c i <;> simp [hi]
  have := key (Finset.univ.filter fun i => c i = true)
  rwa [hc] at this

/-- The offset of a point of a cube: the label of the first corner of the face in whose interior
the point lies. -/
def offset {n : ℕ} (e : K.cell n) (q : Cube n) : G :=
  Λ.cornerLabel e ((K.exists_rep e q).choose_spec.choose.applyCorner fun _ => false)

/-- The offset computed from any representation of the point in the interior of a face. -/
theorem offset_eq {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m} {w : Cube m}
    {q : Cube n} (hw : IsInterior w) (hq : φ.apply w = q) (h : K.IsFace e φ e') :
    Λ.offset e q = Λ.cornerLabel e (φ.applyCorner fun _ => false) := by
  obtain ⟨e₁, w₁, hw₁, hq₁, h₁⟩ := (K.exists_rep e q).choose_spec.choose_spec
  exact congrArg (Λ.cornerLabel e)
    (K.rep_unique hw₁ hw (hq₁.trans hq.symm) h₁ h).2

/-- An interior point has trivial offset. -/
theorem offset_of_isInterior {n : ℕ} (e : K.cell n) {q : Cube n} (hq : IsInterior q) :
    Λ.offset e q = 1 := by
  rw [Λ.offset_eq hq (Subcube.refl_apply q) (isFace_refl e)]
  simp

/-- The offset of a point of a face. -/
theorem offset_face {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m}
    (h : K.IsFace e φ e') (u : Cube m) :
    Λ.offset e (φ.apply u) =
      Λ.cornerLabel e (φ.applyCorner fun _ => false) * Λ.offset e' u := by
  obtain ⟨k, ψ, e'', w, hw, hu, hψ⟩ := K.exists_rep e' u
  rw [Λ.offset_eq hw hu hψ, Λ.offset_eq hw (by rw [Subcube.comp_apply, hu]) (h.comp hψ),
    Subcube.comp_applyCorner, Λ.cornerLabel_face h]

/-- The offset of a corner. -/
theorem offset_corner {n : ℕ} (e : K.cell n) (c : Fin n → Bool) :
    Λ.offset e (corner c) = Λ.cornerLabel e c := by
  let φ₀ : Subcube 0 n := ⟨⟨Fin.elim0, fun a => a.elim0⟩, Fin.elim0, c⟩
  obtain ⟨e', ψ, -, hv, hψ⟩ := K.exists_face_of e φ₀
  have hnr : ∀ {φ : Subcube 0 n} (j : Fin n), j ∉ Set.range φ.free :=
    fun j ⟨a, _⟩ => a.elim0
  have hc : ψ.applyCorner (fun _ => false) = c := funext fun j => by
    rw [ψ.applyCorner_fixed _ (hnr j), hv j (hnr j)]
  have hq : ψ.apply (corner fun _ => false) = corner c := by rw [Subcube.apply_corner, hc]
  rw [Λ.offset_eq (fun i => i.elim0) hq hψ, hc]

end Labelling

end CubeComplex
