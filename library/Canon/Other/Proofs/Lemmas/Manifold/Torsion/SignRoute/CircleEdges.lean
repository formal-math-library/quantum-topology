import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CorePolygon
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonSigns
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.CellsInSimplex
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.FullSubcomplexRetraction
import Canon.Other.Proofs.Lemmas.Topology.CircleArcLengths

/-!
# The edges of a circle in a triangulation

An embedded circle that is the set of a full subcomplex runs through the edges of the subcomplex
cyclically, each from a tail to a head, and the parameters spent on them add up to one turn.

## Main results

* `Canon.SmoothTriangulation.exists_circle_edges`
-/

noncomputable section

open Set Topology
open scoped Manifold Real unitInterval

namespace Canon.SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {T : SmoothTriangulation 3 M} {cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces}}

omit [T2Space M] [RelCWComplex.Finite (univ : Set M)] in
/-- The centre of a cell lies in a full subcomplex exactly when its simplex does. -/
theorem cellCenter_mem_simplex_iff (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
      RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1)
    (S : Finset (Fin T.numVertices)) (a : Σ n, Cell M n) :
    cellCenter a.1 a.2 ∈ T.simplex S ↔ (cell a).1 ⊆ S := by
  obtain ⟨z, hz, hzc⟩ := (hcell a).2.subset (cellCenter_mem_openCell a)
  refine ⟨fun ⟨y, hy, hyc⟩ v hv => ?_, fun h => ⟨z, closedSimplex_mono h hz.1, hzc⟩⟩
  obtain rfl := T.homeo.injective (hyc.trans hzc.symm)
  by_contra hvS
  exact (hz.2 v hv).ne' (hy.2 v hvS)

variable [Fintype (Σ n, Cell M n)] {Q : Finset (Fin T.numVertices)} {δ : C(Circle, M)}

open Classical in
/-- **The edges of a circle in a triangulation.** -/
theorem exists_circle_edges (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
      RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1)
    (hδ : Function.Injective δ) (hQ : range δ = T.simplex Q) :
    (∀ s : Σ n, Cell M n, (cell s).1 ⊆ Q → s.1 ≤ 1) ∧
    ∃ (tail : {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 1} ≃
        {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 0})
      (next : Equiv.Perm {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 1})
      (_ : {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 1})
      (η : {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 1} → ℤˣ)
      (a b : {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 1} → ℝ),
      (∀ x y, next.SameCycle x y) ∧
      (∀ v e, simplexIncidence (cell v.1.1).1 (cell e.1.1).1 =
        (if tail (next e) = v then (η e : ℤ) else 0) - if tail e = v then (η e : ℤ) else 0) ∧
      (∀ e, (η e : ℤ) = simplexIncidence (cell (tail (next e)).1.1).1 (cell e.1.1).1) ∧
      ∑ e, (b e - a e) = 1 ∧
      ∀ e, a e < b e ∧
        δ (Circle.exp (2 * π * a e)) = cellCenter (tail e).1.1.1 (tail e).1.1.2 ∧
        δ (Circle.exp (2 * π * b e)) =
          cellCenter (tail (next e)).1.1.1 (tail (next e)).1.1.2 ∧
        (∀ t ∈ Icc (a e) (b e), δ (Circle.exp (2 * π * t)) ∈ T.simplex (cell e.1.1).1) ∧
        (cell (tail e).1.1).1 ⊆ (cell e.1.1).1 ∧
        (cell (tail (next e)).1.1).1 ⊆ (cell e.1.1).1 := by
  set f : ℝ → M := fun t => δ (Circle.exp (2 * π * t)) with hfdef
  have hf : Continuous f := by fun_prop
  have hsub : ∀ c : Σ n, Cell M n, (RelCWComplex.openCell c.1 c.2 ∩ range δ).Nonempty →
      RelCWComplex.openCell c.1 c.2 ⊆ range δ := fun c h => by
    rw [hQ] at h ⊢
    exact T.openCell_subset_simplex ⟨cell, hcell⟩ Q h
  have hon : ∀ c : Σ n, Cell M n, RelCWComplex.openCell c.1 c.2 ⊆ range δ ↔ (cell c).1 ⊆ Q :=
    fun c => by
    rw [hQ, ← cellCenter_mem_simplex_iff hcell Q c]
    exact ⟨fun h => h (cellCenter_mem_openCell c), fun h =>
      T.openCell_subset_simplex ⟨cell, hcell⟩ Q ⟨_, cellCenter_mem_openCell c, h⟩⟩
  obtain ⟨k, hk, v, e, -, -, -, hvinj, heinj, hcells, harc, -⟩ := exists_polygon δ hδ hsub
  have hcl : ∀ S, IsClosed (T.simplex S) := fun S => by
    show IsClosed (T.homeo '' _)
    exact T.homeo.isClosedMap _ ((isClosed_closedSimplex S).preimage continuous_subtype_val)
  choose a b hab hb1 hopen ha hb using harc
  have hseg : ∀ j, ∀ t ∈ Icc (a j) (b j), f t ∈ T.simplex (cell ⟨1, e j⟩).1 := fun j t ht => by
    have h : f '' closure (Ioo (a j) (b j)) ⊆ T.simplex (cell ⟨1, e j⟩).1 := by
      refine (image_closure_subset_closure_image hf).trans (closure_minimal ?_ (hcl _))
      rw [← hopen j, (hcell ⟨1, e j⟩).2]
      exact image_mono fun _ hw => hw.1
    rw [closure_Ioo (hab j).ne] at h
    exact h ⟨t, ht, rfl⟩
  have htl : ∀ j, (cell ⟨0, v j⟩).1 ⊆ (cell ⟨1, e j⟩).1 := fun j =>
    (cellCenter_mem_simplex_iff hcell _ ⟨0, v j⟩).1
      ((ha j).subst (hseg j _ (left_mem_Icc.2 (hab j).le)))
  have hhd : ∀ j, (cell ⟨0, v (finRotate k j)⟩).1 ⊆ (cell ⟨1, e j⟩).1 := fun j =>
    (cellCenter_mem_simplex_iff hcell _ ⟨0, v (finRotate k j)⟩).1
      ((hb j).subst (hseg j _ (right_mem_Icc.2 (hab j).le)))
  have hvQ : ∀ j, (cell ⟨0, v j⟩).1 ⊆ Q := fun j => (hon _).1 ((hcells _).2 (Or.inl ⟨j, rfl⟩))
  have heQ : ∀ j, (cell ⟨1, e j⟩).1 ⊆ Q := fun j => (hon _).1 ((hcells _).2 (Or.inr ⟨j, rfl⟩))
  have hone : ∀ w : Cell M 0, ∃ p, (cell ⟨0, w⟩).1 = {p} := fun w =>
    Finset.card_eq_one.1 (hcell ⟨0, w⟩).1
  have hinj0 : ∀ {w w' : Cell M 0}, (cell ⟨0, w⟩).1 = (cell ⟨0, w'⟩).1 → w = w' := fun h =>
    eq_of_heq (Sigma.mk.inj_iff.1 (cell.injective (Subtype.ext h))).2
  -- there are two edges or more, as an edge has two ends on the circle
  have hk2 : 2 ≤ k := by
    obtain ⟨p, q, hpq, hpqe⟩ := Finset.card_eq_two.1 (hcell ⟨1, e ⟨0, hk⟩⟩).1
    have hface : ∀ x ∈ (cell ⟨1, e ⟨0, hk⟩⟩).1, ∃ j, (cell ⟨0, v j⟩).1 = {x} := fun x hx => by
      have hf' : {x} ∈ T.complex.faces :=
        (T.complex.isRelLowerSet_faces (cell ⟨1, e ⟨0, hk⟩⟩).2).2
          (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x)
      obtain ⟨⟨m, w⟩, hw⟩ := cell.surjective ⟨_, hf'⟩
      have hw' : (cell ⟨m, w⟩).1 = {x} := congrArg Subtype.val hw
      rcases (hcells ⟨m, w⟩).1 ((hon _).2 (hw' ▸ Finset.singleton_subset_iff.2
          (heQ ⟨0, hk⟩ hx))) with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨j, hj ▸ hw'⟩
      · have := (hcell ⟨1, e j⟩).1
        rw [hj] at hw'
        rw [hw'] at this
        simp at this
    by_contra hk2
    obtain ⟨i, hi⟩ := hface p (by simp [hpqe])
    obtain ⟨j, hj⟩ := hface q (by simp [hpqe])
    obtain rfl : i = j := Fin.ext (by omega)
    exact hpq (Finset.singleton_inj.1 (hi.symm.trans hj))
  have hrot : ∀ j, finRotate k j ≠ j := fun j => by
    rw [← Equiv.Perm.mem_support, support_finRotate_of_le hk2]
    exact Finset.mem_univ j
  have hne : ∀ j, cellCenter 0 (v j) ≠ cellCenter 0 (v (finRotate k j)) := fun j h => by
    obtain ⟨q, hq⟩ := hone (v (finRotate k j))
    obtain ⟨p, hp⟩ := hone (v j)
    have h1 := (cellCenter_mem_simplex_iff hcell (cell ⟨0, v j⟩).1 ⟨0, v j⟩).2 subset_rfl
    rw [show cellCenter (⟨0, v j⟩ : Σ n, Cell M n).1 _ = _ from h] at h1
    have h2 := (cellCenter_mem_simplex_iff hcell _ ⟨0, v (finRotate k j)⟩).1 h1
    rw [hp, hq, Finset.singleton_subset_iff, Finset.mem_singleton] at h2
    exact hrot j (hvinj (hinj0 (by rw [hp, hq, h2])))
  refine ⟨fun s hs => ?_, ?_⟩
  · rcases (hcells s).1 ((hon s).2 hs) with ⟨j, rfl⟩ | ⟨j, rfl⟩
    exacts [Nat.zero_le 1, le_rfl]
  -- the cells of the circle by their places
  let E : Fin k ≃ {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 1} :=
    Equiv.ofBijective (fun j => ⟨⟨⟨1, e j⟩, heQ j⟩, rfl⟩) ⟨fun i j h => heinj
      (eq_of_heq (Sigma.mk.inj_iff.1 (congrArg (fun x => x.1.1) h)).2), fun s => by
      rcases (hcells s.1.1).1 ((hon _).2 s.1.2) with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact absurd (congrArg Sigma.fst hj ▸ s.2) (by simp)
      · exact ⟨j, Subtype.ext (Subtype.ext hj.symm)⟩⟩
  let V : Fin k ≃ {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 0} :=
    Equiv.ofBijective (fun j => ⟨⟨⟨0, v j⟩, hvQ j⟩, rfl⟩) ⟨fun i j h => hvinj
      (eq_of_heq (Sigma.mk.inj_iff.1 (congrArg (fun x => x.1.1) h)).2), fun s => by
      rcases (hcells s.1.1).1 ((hon _).2 s.1.2) with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨j, Subtype.ext (Subtype.ext hj.symm)⟩
      · exact absurd (congrArg Sigma.fst hj ▸ s.2) (by simp)⟩
  let d : Fin k → Fin k → ℤ := fun i j => simplexIncidence (cell ⟨0, v i⟩).1 (cell ⟨1, e j⟩).1
  have hd : ∀ j, d j j + d (finRotate k j) j = 0 ∧
      d (finRotate k j) j * d (finRotate k j) j = 1 ∧
      ∀ i, i ≠ j → i ≠ finRotate k j → d i j = 0 := fun j => by
    obtain ⟨p, hp⟩ := hone (v j)
    obtain ⟨q, hq⟩ := hone (v (finRotate k j))
    have hpq : p ≠ q := fun h => hrot j (hvinj (hinj0 (by rw [hp, hq, h])))
    have heq : (cell ⟨1, e j⟩).1 = {p, q} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · exact Finset.insert_subset (htl j (hp ▸ Finset.mem_singleton_self p))
          (Finset.singleton_subset_iff.2 (hhd j (hq ▸ Finset.mem_singleton_self q)))
      · rw [(hcell _).1, Finset.card_pair hpq]
    refine ⟨?_, ?_, fun i hij hir => of_not_not fun h => ?_⟩
    · simpa only [d, hp, hq, heq] using simplexIncidence_singleton_add hpq
    · simpa only [d, hq, heq] using simplexIncidence_insert_mul_self (r := {q}) (p := p)
        (by simpa using hpq)
    · obtain ⟨x, hx⟩ := hone (v i)
      obtain ⟨w, hw, hwx⟩ := exists_erase_of_simplexIncidence_ne_zero h
      have hx' : x ∈ ((cell ⟨1, e j⟩).1).erase w := by
        rw [hwx, hx]
        exact Finset.mem_singleton_self x
      have : x ∈ ({p, q} : Finset _) := heq ▸ Finset.erase_subset _ _ hx'
      rcases Finset.mem_insert.1 this with rfl | hxq
      · exact hij (hvinj (hinj0 (hx.trans hp.symm)))
      · exact hir (hvinj (hinj0 (hx.trans (Finset.mem_singleton.1 hxq ▸ hq.symm))))
  let η : Fin k → ℤˣ := fun j => ⟨_, _, (hd j).2.1, (hd j).2.1⟩
  refine ⟨E.symm.trans V, E.permCongr (finRotate k), E ⟨0, hk⟩, η ∘ E.symm, a ∘ E.symm, b ∘ E.symm,
    fun x y => ?_, fun x y => ?_, fun y => ?_, ?_, fun y => ?_⟩
  · obtain ⟨i, rfl⟩ := E.surjective x
    obtain ⟨j, rfl⟩ := E.surjective y
    obtain ⟨m, hm⟩ := (isCycle_finRotate_of_le hk2).sameCycle (hrot i) (hrot j)
    refine ⟨m, ?_⟩
    rw [show E.permCongr (finRotate k) = E.permCongrHom (finRotate k) from rfl, ← map_zpow]
    simpa [Equiv.permCongrHom, Equiv.permCongr_apply] using hm
  · obtain ⟨i, rfl⟩ := V.surjective x
    obtain ⟨j, rfl⟩ := E.surjective y
    simp only [Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      EmbeddingLike.apply_eq_iff_eq, Function.comp_apply]
    show d i j = (if finRotate k j = i then d (finRotate k j) j else 0) -
      if j = i then d (finRotate k j) j else 0
    by_cases h₁ : finRotate k j = i
    · subst h₁
      rw [if_pos rfl, if_neg (hrot j).symm, sub_zero]
    by_cases h₂ : j = i
    · subst h₂
      rw [if_neg h₁, if_pos rfl]
      linarith [(hd j).1]
    · rw [if_neg h₁, if_neg h₂, sub_zero]
      exact (hd j).2.2 i (Ne.symm h₂) (Ne.symm h₁)
  · obtain ⟨j, rfl⟩ := E.surjective y
    show d (finRotate k (E.symm (E j))) (E.symm (E j)) = _
    simp only [Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  · -- the parameters of the edges make up one turn
    refine (E.symm.sum_comp fun j => b j - a j).trans ?_
    let G : UnitAddCircle → M := fun x => δ (AddCircle.toCircle x)
    have hG : Function.Injective G := hδ.comp (AddCircle.injective_toCircle one_ne_zero)
    have hGf : ∀ t : ℝ, G t = f t := fun t => by simp [G, f, AddCircle.toCircle_apply_mk]
    let Z : Set UnitAddCircle := G ⁻¹' range fun j => cellCenter 0 (v j)
    have hmid : ∀ j, ∀ t ∈ Icc (a j) (b j), ((t : ℝ) : UnitAddCircle) ∈ Z ∨
        f t ∈ RelCWComplex.openCell (C := (univ : Set M)) 1 (e j) := fun j t ht => by
      rcases ht.1.eq_or_lt with rfl | h1
      · exact Or.inl ⟨j, ((hGf _).trans (ha j)).symm⟩
      rcases ht.2.eq_or_lt with rfl | h2
      · exact Or.inl ⟨finRotate k j, ((hGf _).trans (hb j)).symm⟩
      · exact Or.inr (hopen j ▸ ⟨t, ⟨h1, h2⟩, rfl⟩)
    let ℓ : Fin k → C(I, ℝ) := fun j => ⟨fun t => a j + t * (b j - a j), by fun_prop⟩
    have hℓ : ∀ j t, ℓ j t ∈ Icc (a j) (b j) := fun j t => by
      constructor <;> simp only [ℓ, ContinuousMap.coe_mk] <;>
        nlinarith [t.2.1, t.2.2, hab j]
    have hsum := sum_abs_lift_sub_eq_one ℓ (fun j s t h => ?_) finite_empty (fun x _ => ?_)
      (fun i j hij => ?_)
    · simpa [ℓ, abs_of_pos (sub_pos.2 (hab _))] using hsum
    · obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
        (show ((ℓ j s - ℓ j t : ℝ) : UnitAddCircle) = 0 by
          rw [AddCircle.coe_sub]; exact sub_eq_zero.2 h)
      simp only [zsmul_eq_mul, mul_one] at hm
      have hlen : b j - a j < 1 := by
        refine (sub_le_iff_le_add'.2 (hb1 j)).lt_of_ne fun e1 => hne j ?_
        rw [← ha j, ← hb j, show b j = a j + 1 by linarith, mul_add, mul_one,
          Circle.exp_add, Circle.exp_two_pi, mul_one]
      have hm0 : m = 0 := by
        have h1 := hℓ j s
        have h2 := hℓ j t
        have h3 : |(m : ℝ)| < 1 := by
          rw [hm, abs_lt]
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
      subst hm0
      refine Subtype.ext (mul_right_cancel₀ (sub_pos.2 (hab j)).ne' ?_)
      simpa [ℓ, sub_eq_zero] using hm.symm
    · obtain ⟨n, c, hc⟩ : ∃ n c, G x ∈ RelCWComplex.openCell (C := (univ : Set M)) n c := by
        simpa [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set M))] using mem_univ (G x)
      rcases (hcells ⟨n, c⟩).1 (hsub ⟨n, c⟩ ⟨_, hc, _, rfl⟩) with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [Sigma.mk.inj_iff] at hj
        obtain ⟨rfl, hj⟩ := hj
        rw [eq_of_heq hj, openCell_zero_eq, mem_singleton_iff, ← ha j] at hc
        exact ⟨j, 0, hG ((by simp [hGf, ℓ, f] : G (ℓ j 0 : ℝ) = f (a j)).trans hc.symm)⟩
      · rw [Sigma.mk.inj_iff] at hj
        obtain ⟨rfl, hj⟩ := hj
        rw [eq_of_heq hj, hopen j] at hc
        obtain ⟨t, ht, hxt⟩ := hc
        refine ⟨j, ⟨(t - a j) / (b j - a j), div_nonneg (by linarith [ht.1])
          (by linarith [hab j]), (div_le_one (by linarith [hab j])).2 (by linarith [ht.2])⟩,
          hG ?_⟩
        rw [hGf]
        refine Eq.trans ?_ hxt
        simp [ℓ, f, div_mul_cancel₀ _ (sub_pos.2 (hab j)).ne']
    · refine ((finite_range fun j => cellCenter 0 (v j)).preimage hG.injOn).subset ?_
      rintro _ ⟨⟨s, rfl⟩, t, hts⟩
      rcases hmid i _ (hℓ i s) with h | h
      · exact h
      rcases hmid j _ (hℓ j t) with h' | h'
      · exact hts ▸ h'
      · rw [← hGf] at h h'
        rw [show ((ℓ j t : ℝ) : UnitAddCircle) = (ℓ i s : ℝ) from hts] at h'
        exact absurd (eq_of_heq (Sigma.mk.inj_iff.1 (RelCWComplex.eq_of_not_disjoint_openCell
          (Set.not_disjoint_iff.2 ⟨_, h, h'⟩))).2) fun e' => hij (heinj e')
  · obtain ⟨j, rfl⟩ := E.surjective y
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.permCongr_apply]
    rw [E.symm_apply_apply, E.symm_apply_apply]
    exact ⟨hab j, ha j, hb j, hseg j, htl j, hhd j⟩

end Canon.SmoothTriangulation

end
