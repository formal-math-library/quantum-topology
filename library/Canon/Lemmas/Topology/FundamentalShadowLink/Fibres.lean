/-
The points of the blocks over one point of a fundamental shadow link's manifold.
-/
import Canon.Hyperbolic.LinkConeVolume
import Canon.Lemmas.Topology.FundamentalShadowLink.Strands

/-!
# The fibres of the blocks

Two points of the blocks are identified exactly when they are equal up to the layer on a face, or
become so after one gluing along a truncation triangle.  So the link and each of its components are
read off the barycentric coordinates.

## Main results

* `FundamentalShadowLink.mk_eq_mk_iff`: the fibres.
* `FundamentalShadowLink.mk_mem_link_iff`, `mk_mem_cusps_iff`, `component_of_eq_zero`.
-/

noncomputable section

open Set

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The point with the coordinates permuted. -/
def permBlock (σ : Equiv.Perm (Fin 4)) (q : Block) : Block :=
  ⟨fun j => q.1 (σ.symm j), fun _ => q.2.1 _, (Equiv.sum_comp σ.symm q.1).trans q.2.2⟩

/-- The layer on the other side of an edge of the graph. -/
def flipLayer (e : Fin g × Fin 4) (b : Bool) : Bool :=
  if Equiv.Perm.sign (D.gluing e) = 1 then !b else b

/-- The point glued to a point of the triangle at the corner `i`. -/
def acrossTriangle (x : Fin g × Block × Bool) (i : Fin 4) : Fin g × Block × Bool :=
  ((D.partner (x.1, i)).1, permBlock (D.gluing (x.1, i)) x.2.1, D.flipLayer (x.1, i) x.2.2)

/-- Equal up to the layer on a face. -/
def SameBlockPoint (x y : Fin g × Block × Bool) : Prop :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ (x.2.2 = y.2.2 ∨ ∃ i, x.2.1.1 i = 0)

/-- Equal up to the layer on a face and one gluing. -/
def SameFibre (x y : Fin g × Block × Bool) : Prop :=
  SameBlockPoint x y ∨ ∃ i, x.2.1.1 i = 2 / 3 ∧ SameBlockPoint (D.acrossTriangle x i) y

variable {D} {x y z : Fin g × Block × Bool}

/-- Only one coordinate can be `2 / 3`. -/
theorem eq_of_eq_two_thirds (q : Block) {i j : Fin 4} (hi : q.1 i = 2 / 3) (hj : q.1 j = 2 / 3) :
    i = j := by
  by_contra h
  have := Finset.add_le_sum (fun k _ => (q.2.1 k).1) (Finset.mem_univ i) (Finset.mem_univ j) h
  rw [q.2.2, hi, hj] at this
  norm_num at this

/-- Equality up to the layer is symmetric. -/
theorem SameBlockPoint.symm (h : SameBlockPoint x y) : SameBlockPoint y x :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.imp Eq.symm fun ⟨i, hi⟩ => ⟨i, h.2.1 ▸ hi⟩⟩

/-- Equality up to the layer is transitive. -/
theorem SameBlockPoint.trans (h : SameBlockPoint x y) (h' : SameBlockPoint y z) :
    SameBlockPoint x z := by
  refine ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, ?_⟩
  rcases h.2.2 with e | e
  · exact h'.2.2.imp e.trans fun ⟨i, hi⟩ => ⟨i, h.2.1.symm ▸ hi⟩
  · exact Or.inr e

variable (D)

/-- Gluing respects equality up to the layer. -/
theorem sameBlockPoint_acrossTriangle (h : SameBlockPoint x y) (i : Fin 4) :
    SameBlockPoint (D.acrossTriangle x i) (D.acrossTriangle y i) := by
  obtain ⟨v, q, b⟩ := x
  obtain ⟨w, r, c⟩ := y
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h2
  refine ⟨rfl, rfl, h3.imp (fun e => by rw [e]) fun ⟨j, hj⟩ => ⟨D.gluing (v, i) j, ?_⟩⟩
  simpa [acrossTriangle, permBlock] using hj

/-- Gluing twice returns. -/
theorem acrossTriangle_acrossTriangle (x : Fin g × Block × Bool) (i : Fin 4) :
    D.acrossTriangle (D.acrossTriangle x i) (D.gluing (x.1, i) i) = x := by
  have h1 : D.gluing (x.1, i) i = (D.partner (x.1, i)).2 := D.gluing_apply (x.1, i)
  have h2 : D.partner ((D.partner (x.1, i)).1, (D.partner (x.1, i)).2) = (x.1, i) :=
    D.partner_partner _
  have h3 : D.gluing ((D.partner (x.1, i)).1, (D.partner (x.1, i)).2) = (D.gluing (x.1, i))⁻¹ :=
    D.gluing_partner _
  obtain ⟨v, q, b⟩ := x
  simp only [acrossTriangle] at *
  rw [h1]
  have h4 : (D.partner ((D.partner (v, i)).1, (D.partner (v, i)).2)).1 = v := by rw [h2]
  refine Prod.ext h4 (Prod.ext (Subtype.ext (funext fun j => ?_)) ?_)
  · show q.1 ((D.gluing (v, i)).symm ((D.gluing ((D.partner (v, i)).1, _)).symm j)) = q.1 j
    rw [h3, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_apply_apply]
  · show D.flipLayer _ (D.flipLayer _ b) = b
    simp only [flipLayer, h3, Equiv.Perm.sign_inv]
    split_ifs <;> simp

/-- A glued point lies on a triangle again. -/
theorem acrossTriangle_apply_gluing {i : Fin 4} (hi : x.2.1.1 i = 2 / 3) :
    (D.acrossTriangle x i).2.1.1 (D.gluing (x.1, i) i) = 2 / 3 := by
  simpa [acrossTriangle, permBlock] using hi

/-- The fibre relation is an equivalence. -/
theorem equivalence_sameFibre : Equivalence D.SameFibre := by
  have hsymm : ∀ {x y}, D.SameFibre x y → D.SameFibre y x := by
    rintro x y (h | ⟨i, hi, h⟩)
    · exact Or.inl h.symm
    · refine Or.inr ⟨D.gluing (x.1, i) i, ?_, ?_⟩
      · rw [← h.2.1]; exact D.acrossTriangle_apply_gluing hi
      · have := D.sameBlockPoint_acrossTriangle h.symm (D.gluing (x.1, i) i)
        rwa [D.acrossTriangle_acrossTriangle] at this
  refine ⟨fun x => Or.inl ⟨rfl, rfl, Or.inl rfl⟩, hsymm, fun {x y z} h h' => ?_⟩
  rcases h with h | ⟨i, hi, h⟩
  · rcases h' with h' | ⟨j, hj, h'⟩
    · exact Or.inl (h.trans h')
    · exact Or.inr ⟨j, h.2.1 ▸ hj, (D.sameBlockPoint_acrossTriangle h j).trans h'⟩
  · rcases h' with h' | ⟨j, hj, h'⟩
    · exact Or.inr ⟨i, hi, h.trans h'⟩
    · have hj' : j = D.gluing (x.1, i) i :=
        eq_of_eq_two_thirds _ (h.2.1 ▸ hj) (D.acrossTriangle_apply_gluing hi)
      subst hj'
      have h2 := D.sameBlockPoint_acrossTriangle h (D.gluing (x.1, i) i)
      rw [D.acrossTriangle_acrossTriangle] at h2
      exact Or.inl (h2.trans h')

/-- **The fibres**: two points are identified exactly when one gluing and a change of layer on a
face carry one to the other. -/
theorem mk_eq_mk_iff : Quot.mk D.Glued x = Quot.mk D.Glued y ↔ D.SameFibre x y := by
  constructor
  · intro h
    refine (D.equivalence_sameFibre.eqvGen_iff).1 (Relation.EqvGen.mono ?_ _ _ (Quot.eqvGen_exact h))
    rintro ⟨v, q, b⟩ ⟨w, r, c⟩ (⟨h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩)
    · exact Or.inl ⟨h1, h2, Or.inr h3⟩
    · refine Or.inr ⟨i, hi, h1.symm, Subtype.ext (funext fun j => ?_), Or.inl h3.symm⟩
      have := h2 ((D.gluing (v, i)).symm j)
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
  · have hblock : ∀ {x y}, SameBlockPoint x y → Quot.mk D.Glued x = Quot.mk D.Glued y := by
      rintro ⟨v, q, b⟩ ⟨w, r, c⟩ ⟨h1, h2, h3⟩
      rcases h3 with h3 | h3
      · simp only at h1 h2 h3
        subst h1 h2 h3
        rfl
      · exact Quot.sound (Or.inl ⟨h1, h2, h3⟩)
    rintro (h | ⟨i, hi, h⟩)
    · exact hblock h
    · refine Eq.trans (Quot.sound (r := D.Glued) (b := D.acrossTriangle x i) ?_) (hblock h)
      exact Or.inr ⟨i, hi, rfl, fun j => by simp [acrossTriangle, permBlock], rfl⟩

/-- **The link** consists of the points with two vanishing coordinates. -/
theorem mk_mem_link_iff (x : Fin g × Block × Bool) : Quot.mk D.Glued x ∈ D.link ↔
    ∃ i j, i ≠ j ∧ x.2.1.1 i = 0 ∧ x.2.1.1 j = 0 := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, ⟨i, j, hij, hi, hj⟩, hy⟩
  rcases D.mk_eq_mk_iff.1 hy with h | ⟨k, -, h⟩
  · exact ⟨i, j, hij, h.2.1 ▸ hi, h.2.1 ▸ hj⟩
  · refine ⟨D.gluing (y.1, k) i, D.gluing (y.1, k) j, (D.gluing (y.1, k)).injective.ne hij, ?_, ?_⟩
    · rw [← h.2.1]; simpa [acrossTriangle, permBlock] using hi
    · rw [← h.2.1]; simpa [acrossTriangle, permBlock] using hj

/-- **The components**: an edge point lies in the component of its strand. -/
theorem component_of_eq_zero (v : Fin g) (q : Block) (b : Bool) {i j : Fin 4} (hij : i ≠ j)
    (hq : ∀ k, k ≠ i → k ≠ j → q.1 k = 0) (hmem : Quot.mk D.Glued (v, q, b) ∈ D.link) :
    ConnectedComponents.mk (⟨_, hmem⟩ : D.link) = D.strand v (strandBetween i j) := by
  have hsum : q.1 i + q.1 j = 1 := by
    rw [← Finset.sum_pair hij, Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_, q.2.2]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hq k hk.1 hk.2
  set s : Set.Icc (1 / 3 : ℝ) (2 / 3) :=
    ⟨q.1 i, by linarith [(q.2.1 j).2], (q.2.1 i).2⟩
  have hqs : q = segmentPoint hij s := Subtype.ext (funext fun k => by
    simp only [segmentPoint, s]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]; linarith
    · exact hq k h1 h2)
  rw [← D.component_segmentPoint v hij s]
  congr 1
  exact Subtype.ext ((congrArg (fun r => Quot.mk D.Glued (v, r, b)) hqs).trans
    (D.mk_segmentPoint_layer v hij s b false))

/-- **The cusps** are the edges of the components of parameter zero. -/
theorem mk_mem_cusps_iff (a : ConnectedComponents D.link → ℝ) (v : Fin g) (q : Block) (b : Bool) :
    Quot.mk D.Glued (v, q, b) ∈ Hyperbolic.deformedLinkVolume.cusps D.link a ↔
      ∃ i j, i ≠ j ∧ (∀ k, k ≠ i → k ≠ j → q.1 k = 0) ∧ a (D.strand v (strandBetween i j)) = 0 := by
  constructor
  · rintro ⟨hmem, h0⟩
    obtain ⟨k, l, hkl, hk, hl⟩ := (D.mk_mem_link_iff _).1 hmem
    obtain ⟨i, j, hij, hother⟩ :
        ∃ i j, i ≠ j ∧ ∀ m, m ≠ i → m ≠ j → m = k ∨ m = l := by
      clear hk hl
      revert k l
      decide
    have hq : ∀ m, m ≠ i → m ≠ j → q.1 m = 0 := fun m h1 h2 => by
      rcases hother m h1 h2 with rfl | rfl <;> assumption
    exact ⟨i, j, hij, hq, D.component_of_eq_zero v q b hij hq hmem ▸ h0⟩
  · rintro ⟨i, j, hij, hq, h0⟩
    obtain ⟨k, l, hkl, h1, h2, h3, h4⟩ :
        ∃ k l, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
      clear hq h0
      revert i j
      decide
    have hmem : Quot.mk D.Glued (v, q, b) ∈ D.link :=
      (D.mk_mem_link_iff _).2 ⟨k, l, hkl, hq k h1 h2, hq l h3 h4⟩
    exact ⟨hmem, (D.component_of_eq_zero v q b hij hq hmem).symm ▸ h0⟩

end FundamentalShadowLink
