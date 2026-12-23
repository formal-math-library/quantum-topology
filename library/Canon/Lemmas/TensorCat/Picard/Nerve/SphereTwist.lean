/-
The spheres of dimension three of the nerve and the scalars of their tetrahedra.
-/
import Canon.Lemmas.TensorCat.GradedExtension.GlueData
import Canon.Lemmas.TensorCat.Picard.Nerve.Extension
import Canon.Lemmas.TensorCat.Picard.Nerve.SphereExt

/-!
# Spheres of dimension three

* `TensorCat.BimodClass.Simplex.twist`: a normalised multiplicative cocycle on quadruples twists
  the degenerate simplex at a vertex.
* `TensorCat.BimodClass.exists_tetrahedronValue_eq`: every unit is the scalar of a 3-sphere.
* `TensorCat.BimodClass.exists_face_eq_of_tetrahedronValue_eq_one`: a 3-sphere with scalar one
  bounds.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory MonoidalCategory FinBimodCat

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C}

/-- An associativity isomorphism is determined by its isomorphisms. -/
theorem AssocIso.ext_of_hom {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C}
    {cP : Composite M₁ M₂ M₁₂} {cX : Composite M₁₂ M₃ X} {cQ : Composite M₂ M₃ M₂₃}
    {cY : Composite M₁ M₂₃ X} {a b : AssocIso cP cX cQ cY}
    (h : ∀ m n x, (a.iso m n x).hom = (b.iso m n x).hom) : a = b := by
  cases a with | mk ia _ _ _ _ _ => ?_
  cases b with | mk ib _ _ _ _ _ => ?_
  obtain rfl : ia = ib := funext fun m => funext fun n => funext fun x => Iso.ext (h m n x)
  rfl

theorem heq_castAssocIso {E : S.Obj} {L₀ : Composite (S.toBimod E) (S.toBimod E) (S.toBimod E)}
    {M₁ M₂ M₃ MP MQ T : S.Obj}
    {cP : Composite (S.toBimod M₁) (S.toBimod M₂) (S.toBimod MP)}
    {cX : Composite (S.toBimod MP) (S.toBimod M₃) (S.toBimod T)}
    {cQ : Composite (S.toBimod M₂) (S.toBimod M₃) (S.toBimod MQ)}
    {cY : Composite (S.toBimod M₁) (S.toBimod MQ) (S.toBimod T)}
    (e₁ : M₁ = E) (e₂ : M₂ = E) (e₃ : M₃ = E) (e₄ : MP = E) (e₅ : MQ = E) (e₆ : T = E)
    (hP : HEq cP L₀) (hX : HEq cX L₀) (hQ : HEq cQ L₀) (hY : HEq cY L₀)
    (a : AssocIso cP cX cQ cY) :
    HEq (castAssocIso e₁ e₂ e₃ e₄ e₅ e₆ hP hX hQ hY a) a := by
  subst e₁ e₂ e₃ e₄ e₅ e₆
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hX
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hY
  rfl

namespace Simplex

/-- The degenerate simplex at `v` with its tetrahedra multiplied by a cocycle. -/
def twist (v : S.Simplex (Fin 1)) {ι : Type} [Preorder ι] (f : ι → ι → ι → ι → kˣ)
    (hf : ∀ {i j l m n : ι}, i ≤ j → j ≤ l → l ≤ m → m ≤ n →
      f i l m n * f i j l n = f i j l m * f i j m n * f j l m n) : S.Simplex ι where
  edge _ _ _ := v.edge 0 0 le_rfl
  triangle _ _ := v.triangle le_rfl le_rfl
  triangle_isComposite _ _ := v.triangle_isComposite le_rfl le_rfl
  exists_unit _ := v.exists_unit 0
  tetrahedron {i j l m} _ _ _ := (v.tetrahedron le_rfl le_rfl le_rfl).smul (f i j l m)
  pentagon {i j l m n} p q r s a b c d := by
    have h := v.pentagon (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0) a b c d
    simp only [AssocIso.smul_iso_hom, Composite.map_smul_left, Composite.map_smul_right,
      Linear.comp_smul, Linear.smul_comp, smul_smul]
    rw [h]
    congr 1
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
    have := hf p q r s
    congr 1
    calc f i j l n * f i l m n = f i l m n * f i j l n := mul_comm _ _
      _ = _ := this
      _ = _ := by ac_rfl

/-- A twist whose cocycle is trivial along a map of vertices is degenerate there. -/
theorem twist_pullback_eq_const {v : S.Simplex (Fin 1)} {ι κ : Type} [Preorder ι] [Preorder κ]
    {f : ι → ι → ι → ι → kˣ}
    {hf : ∀ {i j l m n : ι}, i ≤ j → j ≤ l → l ≤ m → m ≤ n →
      f i l m n * f i j l n = f i j l m * f i j m n * f j l m n}
    {g : κ →o ι} (h : ∀ i j l m, i ≤ j → j ≤ l → l ≤ m → f (g i) (g j) (g l) (g m) = 1) :
    (twist v f hf).pullback S g = const v κ :=
  ext_of_data (fun _ _ _ => rfl) (fun _ _ => HEq.rfl) fun {i j l m} p q r =>
    heq_of_eq ((congrArg (AssocIso.smul · _) (h i j l m p q r)).trans (AssocIso.smul_one _))

/-- The value of a cochain concentrated on the tuple `0, 1, 2, 3`. -/
def topUnit (r : kˣ) (i j l m : Fin 4) : kˣ :=
  if i < j ∧ j < l ∧ l < m then r else 1

theorem topUnit_cocycle (r : kˣ) {i j l m n : Fin 4} (p : i ≤ j) (q : j ≤ l) (u : l ≤ m)
    (s : m ≤ n) :
    topUnit r i l m n * topUnit r i j l n =
      topUnit r i j l m * topUnit r i j m n * topUnit r j l m n := by
  have h : i = j ∨ j = l ∨ l = m ∨ m = n := by omega
  rcases h with rfl | rfl | rfl | rfl <;> simp [topUnit]

end Simplex

variable [IsAlgClosed k] [Simple (𝟙_ C.carrier)] {v : S.Simplex (Fin 1)}

/-- **Every unit is the scalar of a 3-sphere.** -/
theorem exists_tetrahedronValue_eq (v : S.Simplex (Fin 1)) (r : kˣ) :
    ∃ (x : S.Simplex (Fin 4)) (hx : x.IsSphere v), tetrahedronValue hx = r := by
  refine ⟨Simplex.twist v (Simplex.topUnit r) fun {i j l m n} => Simplex.topUnit_cocycle r,
    fun u => Simplex.twist_pullback_eq_const fun i j l m p q s => ?_, ?_⟩
  · have h : i = j ∨ j = l ∨ l = m := by omega
    rcases h with rfl | rfl | rfl <;> simp [Simplex.topUnit]
  · exact assocScalar_eq _ fun m n x => rfl

/-- An associativity isomorphism with scalar one against `a₀` is `a₀`. -/
theorem eq_of_assocScalar_eq_one {E : S.Obj}
    {L₀ : Composite (S.toBimod E) (S.toBimod E) (S.toBimod E)}
    {hE : (S.toBimod E).IsInvertible} {a₀ a : AssocIso L₀ L₀ L₀ L₀}
    (h : assocScalar hE a₀ a = 1) : a = a₀ :=
  AssocIso.ext_of_hom fun m n x => (assocScalar_spec hE a₀ a m n x).trans (by simp [h])

/-- Three vertices of a tetrahedron lie in a face. -/
theorem exists_lifts_tetrahedron (i j l : Fin 4) :
    ∃ (u : Fin 4) (i' j' l' : Fin 3),
      u.succAbove i' = i ∧ u.succAbove j' = j ∧ u.succAbove l' = l := by
  revert i j l
  decide

/-- A 3-sphere is degenerate when its scalar is one. -/
theorem eq_const_of_tetrahedronValue_eq_one {x : S.Simplex (Fin 4)}
    (hx : x.IsSphere v) (h : tetrahedronValue hx = 1) : x = Simplex.const v _ := by
  refine Simplex.ext_of_data (fun i j p => ?_) (fun {i j l} p q => ?_) fun {i j l m} p q r => ?_
  · obtain ⟨u, i', j', -, rfl, rfl, -⟩ := exists_lifts_tetrahedron i j j
    exact Simplex.edge_congr (hx u) (Fin.succAbove_le_succAbove_iff.1 p)
  · obtain ⟨u, i', j', l', rfl, rfl, rfl⟩ := exists_lifts_tetrahedron i j l
    exact Simplex.heq_triangle (hx u) (Fin.succAbove_le_succAbove_iff.1 p)
      (Fin.succAbove_le_succAbove_iff.1 q)
  · by_cases ht : i < j ∧ j < l ∧ l < m
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 := by omega
      unfold tetrahedronValue at h
      refine HEq.trans ?_ (heq_of_eq (eq_of_assocScalar_eq_one h))
      exact (heq_castAssocIso ..).symm
    · obtain ⟨u, i', j', l', m', rfl, rfl, rfl, rfl⟩ :
          ∃ (u : Fin 4) (i' j' l' m' : Fin 3), u.succAbove i' = i ∧ u.succAbove j' = j ∧
            u.succAbove l' = l ∧ u.succAbove m' = m := by
        obtain ⟨u, a, b, c, ha, hb, hc⟩ : ∃ (u : Fin 4) (a b c : Fin 3),
            u.succAbove a = i ∧ u.succAbove b = (if j = i then l else j) ∧ u.succAbove c = m :=
          exists_lifts_tetrahedron _ _ _
        by_cases hji : j = i
        · rw [if_pos hji] at hb
          exact ⟨u, a, a, b, c, ha, ha.trans hji.symm, hb, hc⟩
        · rw [if_neg hji] at hb
          obtain hl | hl : l = j ∨ l = m := by omega
          · exact ⟨u, a, b, b, c, ha, hb, hb.trans hl.symm, hc⟩
          · exact ⟨u, a, b, c, c, ha, hb, hc.trans hl.symm, hc⟩
      exact Simplex.heq_tetrahedron (hx u) (Fin.succAbove_le_succAbove_iff.1 p)
        (Fin.succAbove_le_succAbove_iff.1 q) (Fin.succAbove_le_succAbove_iff.1 r)

/-- **A 3-sphere with scalar one bounds.** -/
theorem exists_face_eq_of_tetrahedronValue_eq_one {x : S.Simplex (Fin 4)}
    (hx : x.IsSphere v) (h : tetrahedronValue hx = 1) :
    ∃ y : S.Simplex (Fin 5), y.face 4 = x ∧ ∀ i ≠ 4, y.face i = Simplex.const v _ :=
  ⟨Simplex.const v _, (eq_const_of_tetrahedronValue_eq_one hx h).symm, fun _ _ => rfl⟩

end TensorCat.BimodClass

end
