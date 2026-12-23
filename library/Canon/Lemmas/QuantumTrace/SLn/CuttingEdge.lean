/-
Cutting Fock–Goncharov tori along one interior edge.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealRealization.Triangle
import Canon.Lemmas.QuantumTrace.SLn.SmallVertex
import Canon.QuantumTrace.SLn.NTriangulation

/-!
# Cutting along one edge

Giving one of the two sides of an interior edge `c` a label of its own cuts the surface along `c`.
A small vertex off `c` has one copy on the cut surface and one on `c` has two, so the cutting map
sends a generator to a generator or to the Weyl normalised product of two.

## Main results

* `Skein.FockGoncharovTorus.exists_cut_interiorEdge`: the cut surface and its cutting map.
-/

open Surface

noncomputable section

universe u v w

namespace Skein.FockGoncharovTorus

variable {R : Type*} [CommRing R] {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type w}
  [Fintype F] {lam : IdealTriangulation S F E} {n : ℕ}

open Classical in
/-- The generator of a vertex goes to the monomial with exponent `1` at each of its copies. -/
theorem cutting_generator {S₀ : Type*} [TopologicalSpace S₀] {E₀ : Type*}
    {lam₀ : IdealTriangulation S₀ F E₀} {pr : S₀ → S} (ω : Rˣ)
    (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) (u : lam.smallVertices n) :
    cutting ω h n (QuantumTorus.e ω (lam.nForm n) (Pi.single u 1)) =
      QuantumTorus.e ω (lam₀.nForm n) fun z => if projectVertex h z = u then 1 else 0 := by
  simp only [cutting, QuantumTorus.lift_e, Pi.single_apply]

open Classical in
/-- **Cutting along an interior edge.**  For every interior edge `c` there is a surface with a
triangulation by the same faces and edges, `c` doubled, and a map onto the surface, such that
the generator of a vertex off `c` goes to that of its one copy and that of a vertex on `c` to the
Weyl normalised product of those of its two copies. -/
theorem exists_cut_interiorEdge (ω : Rˣ) {c : E} (hc : ¬ lam.IsBoundaryEdge c) (n : ℕ) :
    ∃ (side₀ : F → Fin 3 → Option E)
      (lam₀ : IdealTriangulation (IdealRealization side₀) F (Option E))
      (pr : IdealRealization side₀ → S) (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x),
      (∀ u : lam.smallVertices n, (u : S) ∉ lam.edgeSet c → ∃ z,
        cutting ω h n (QuantumTorus.e ω (lam.nForm n) (Pi.single u 1)) =
          QuantumTorus.e ω (lam₀.nForm n) (Pi.single z 1)) ∧
      ∀ u : lam.smallVertices n, (u : S) ∈ lam.edgeSet c → ∃ z z', z ≠ z' ∧
        cutting ω h n (QuantumTorus.e ω (lam.nForm n) (Pi.single u 1)) =
          ((ω ^ (-lam₀.nForm n (Pi.single z 1) (Pi.single z' 1)) : Rˣ) : R) •
            (QuantumTorus.e ω (lam₀.nForm n) (Pi.single z 1) *
              QuantumTorus.e ω (lam₀.nForm n) (Pi.single z' 1)) := by
  obtain ⟨f₁, k₁, h₁⟩ := lam.side_surjective c
  obtain ⟨⟨f₂, k₂⟩, h₂, hne⟩ :
      ∃ q : F × Fin 3, lam.side q.1 q.2 = c ∧ q ≠ (f₁, k₁) := by
    by_contra hq
    push Not at hq
    exact hc ⟨(f₁, k₁), h₁, hq⟩
  simp only at h₂
  let side₀ : F → Fin 3 → Option E := fun f k =>
    if (f, k) = (f₁, k₁) then none else some (lam.side f k)
  have hside : ∀ f k g l, side₀ f k = side₀ g l → lam.side f k = lam.side g l := by
    intro f k g l h
    simp only [side₀] at h
    split_ifs at h with hf hg
    · rw [Prod.mk.injEq] at hf hg
      rw [hf.1, hf.2, hg.1, hg.2]
    · exact Option.some_injective _ h
  have hsurj : ∀ e, ∃ f k, side₀ f k = e := by
    rintro (_ | e)
    · exact ⟨f₁, k₁, if_pos rfl⟩
    · obtain ⟨f, k, he⟩ := lam.side_surjective e
      by_cases hf : (f, k) = (f₁, k₁)
      · refine ⟨f₂, k₂, (if_neg hne).trans ?_⟩
        rw [Prod.mk.injEq] at hf
        rw [h₂, ← he, hf.1, hf.2, h₁]
      · exact ⟨f, k, (if_neg hf).trans (congrArg some he)⟩
  have hle : SideLeTwo side₀ := fun p q r hpq hqr =>
    lam.side_le_two p q r (hside _ _ _ _ hpq) (hside _ _ _ _ hqr)
  let lam₀ := IdealTriangulation.ofSide side₀ hsurj hle
  let pr : IdealRealization side₀ → S := Quot.lift (fun p => lam.faceMap p.1 p.2) fun p q h => by
    obtain ⟨k, l, hkl, hs, hrest⟩ := h
    exact lam.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, l, hkl, hside _ _ _ _ hs, hrest⟩)
  have hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x := fun f x => rfl
  refine ⟨side₀, lam₀, pr, hpr, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨⟨f, b⟩, hb⟩ := u.2
    replace hb : lam.faceMap f b.point = (u : S) := hb
    refine ⟨lam₀.smallVertex f b, ?_⟩
    rw [cutting_generator]
    refine congrArg _ (funext fun z => ?_)
    rw [Pi.single_apply]
    refine if_congr ⟨fun hz => ?_, fun hz => ?_⟩ rfl rfl
    · obtain ⟨⟨g, d⟩, hd⟩ := z.2
      replace hd : lam₀.faceMap g d.point = (z : IdealRealization side₀) := hd
      have hgf : lam.faceMap g d.point = lam.faceMap f b.point := by
        rw [← hpr g d.point, hd, hb]
        exact congrArg Subtype.val hz
      rcases lam.faceMap_eq_faceMap_iff.1 hgf with ⟨rfl, e⟩ | ⟨k, l, hkl, hs, hd0, hb0, hrest⟩
      · exact Subtype.ext (hd.symm.trans (congrArg (lam₀.faceMap g) e))
      · refine Subtype.ext (hd.symm.trans (lam₀.faceMap_eq_faceMap_iff.2
          (Or.inr ⟨k, l, hkl, ?_, hd0, hb0, hrest⟩)))
        have hl : lam.side f l ≠ c := fun e =>
          hu (hb ▸ ⟨f, l, b.point, e, hb0, rfl⟩)
        change side₀ g k = side₀ f l
        simp only [side₀]
        rw [if_neg, if_neg, hs] <;> intro e <;> rw [Prod.mk.injEq] at e
        · exact hl (by rw [e.1, e.2, h₁])
        · exact hl (by rw [← hs, e.1, e.2, h₁])
    · subst hz
      exact Subtype.ext ((hpr f b.point).trans hb)
  · obtain ⟨⟨f, b⟩, hb⟩ := u.2
    replace hb : lam.faceMap f b.point = (u : S) := hb
    obtain ⟨f', k, x, hk, hx, hxu⟩ := hu
    -- a point of a side and the point glued to it
    obtain ⟨k', hk', hb0⟩ : ∃ k', lam.side f k' = c ∧ (b.point : Fin 3 → ℝ) (k' + 2) = 0 := by
      rcases lam.faceMap_eq_faceMap_iff.1 (hxu.trans hb.symm) with
        ⟨rfl, rfl⟩ | ⟨i, l, -, hs, hx0, hb0, -⟩
      · exact ⟨k, hk, hx⟩
      · obtain rfl : i = k := side_unique x.2 hx0 hx
        exact ⟨l, hs ▸ hk, hb0⟩
    -- the other side on `c`
    obtain ⟨⟨g, l⟩, hgl, hne'⟩ : ∃ q : F × Fin 3, lam.side q.1 q.2 = c ∧ q ≠ (f, k') := by
      by_contra hq
      push Not at hq
      exact hc ⟨(f, k'), hk', hq⟩
    simp only at hgl
    have hbn : (b.1 (k' + 2) : ℕ) = 0 := by
      have hn : (n : ℝ) ≠ 0 := by
        have := (b.1 0).isLt
        exact_mod_cast (by omega : n ≠ 0)
      simpa [SmallVertex.point, hn] using hb0
    let d : SmallVertex n := ⟨fun i => if i = l then b.1 (k' + 1) else
      if i = l + 1 then b.1 k' else b.1 (k' + 2), by
        have hb2 := b.2
        fin_cases l <;> fin_cases k' <;> simp at hbn ⊢ <;> omega⟩
    have hglue : SideGlued lam.side ⟨f, b.point⟩ ⟨g, d.point⟩ := by
      refine ⟨k', l, Ne.symm hne', hk'.trans hgl.symm, hb0, ?_, ?_, ?_⟩
      · simp [SmallVertex.point, d, hbn]
      · simp [SmallVertex.point, d]
      · simp [SmallVertex.point, d]
    have hzz : lam₀.smallVertex f b ≠ lam₀.smallVertex g d := by
      intro e
      rcases lam₀.faceMap_eq_faceMap_iff.1 (congrArg Subtype.val e) with
        ⟨rfl, e'⟩ | ⟨i, j, hij, hs, hi, hj, -⟩
      · have hd : (d.point : Fin 3 → ℝ) (l + 2) = 0 := by simp [SmallVertex.point, d, hbn]
        exact hne' (by rw [side_unique b.point.2 hb0 (by rw [e']; exact hd)])
      · obtain rfl : i = k' := side_unique b.point.2 hi hb0
        obtain rfl : j = l := side_unique d.point.2 hj (by simp [SmallVertex.point, d, hbn])
        change side₀ f i = side₀ g j at hs
        simp only [side₀] at hs
        rcases lam.side_le_two (f, i) (g, j) (f₁, k₁) (hk'.trans hgl.symm) (hgl.trans h₁.symm)
          with e | e | e
        · exact hij e
        · rw [if_neg (fun e' => hij (e'.trans e.symm)), if_pos e] at hs
          exact Option.some_ne_none _ hs
        · rw [if_pos e, if_neg (fun e' => hij (e.trans e'.symm))] at hs
          exact Option.some_ne_none _ hs.symm
    refine ⟨lam₀.smallVertex f b, lam₀.smallVertex g d, hzz, ?_⟩
    rw [cutting_generator, QuantumTorus.e_mul_e, smul_smul, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_smul]
    refine congrArg _ (funext fun z => ?_)
    simp only [Pi.add_apply, Pi.single_apply]
    have hf : projectVertex hpr (lam₀.smallVertex f b) = u := Subtype.ext ((hpr _ _).trans hb)
    have hg : projectVertex hpr (lam₀.smallVertex g d) = u := Subtype.ext
      ((hpr _ _).trans ((lam.faceMap_eq_faceMap_iff.2 (Or.inr hglue)).symm.trans hb))
    by_cases hz : projectVertex hpr z = u
    · rw [if_pos hz]
      obtain ⟨⟨i, y⟩, hy⟩ := z.2
      replace hy : lam₀.faceMap i y.point = (z : IdealRealization side₀) := hy
      have hz' : lam.faceMap f b.point = lam.faceMap i y.point := by
        rw [hb, ← hpr i y.point, hy]
        exact (congrArg Subtype.val hz).symm
      have hor : z = lam₀.smallVertex f b ∨ z = lam₀.smallVertex g d := by
        rcases lam.faceMap_eq_faceMap_iff.1 hz' with
          ⟨rfl, e⟩ | ⟨a, j, haj, hs, ha0, hj0, h1, h2⟩
        · exact Or.inl (Subtype.ext (hy.symm.trans (congrArg (lam₀.faceMap f) e.symm)))
        · obtain rfl : a = k' := side_unique b.point.2 ha0 hb0
          obtain ⟨hd0, hd1, hd2⟩ : (d.point : Fin 3 → ℝ) (l + 2) = 0 ∧
                (d.point : Fin 3 → ℝ) l = (b.point : Fin 3 → ℝ) (a + 1) ∧
                (d.point : Fin 3 → ℝ) (l + 1) = (b.point : Fin 3 → ℝ) a := by
            simp [SmallVertex.point, d, hbn]
          rcases lam.side_le_two (f, a) (g, l) (i, j) (hk'.trans hgl.symm)
            (hgl.trans (hk'.symm.trans hs)) with e | e | e
          · exact absurd e.symm hne'
          · rw [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            refine Or.inr (Subtype.ext (hy.symm.trans (congrArg (lam₀.faceMap g) ?_)))
            refine Subtype.ext (funext fun m => ?_)
            obtain rfl | rfl | rfl : m = l ∨ m = l + 1 ∨ m = l + 2 :=
              (by decide : ∀ i j : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2) m l
            exacts [h1.trans hd1.symm, h2.trans hd2.symm, hj0.trans hd0.symm]
          · exact absurd e haj
      rcases hor with rfl | rfl
      · rw [if_pos rfl, if_neg hzz, add_zero]
      · rw [if_pos rfl, if_neg (Ne.symm hzz), zero_add]
    · rw [if_neg hz, if_neg (by rintro rfl; exact hz hf), if_neg (by rintro rfl; exact hz hg),
        add_zero]

end Skein.FockGoncharovTorus
