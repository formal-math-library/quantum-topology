import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphMoves
import Canon.Lemmas.SatakeTheory.PointWindow.LoopWindows

/-!
# Equality of the graphs of two loops

The graph of a loop between the windows of levels `a` and `b` determines the loop up to an arc on
the right that is congruent to the unit modulo the power `2 a` of the coordinate.

## Main results

* `SatakeTheory.OneLabel.IsLocalPoint.submodule_unique`: a point has one submodule.
* `SatakeTheory.OneLabel.coeff_eq_zero_of_graphKernel_le`: matrices with the same graph.
* `SatakeTheory.OneLabel.graphPointOver_eq_iff`: equality of the graphs of two loops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSatake Grassmannian HopfAlgebra
  Opposite
open scoped LaurentSeries Matrix PowerSeries

namespace SatakeTheory.OneLabel

/-- A point of the Grassmannians is that of one submodule. -/
theorem IsLocalPoint.submodule_unique {k : Type u} [CommRing k] {ι : Type u} [Fintype ι]
    {A : Type u} [CommRing A] [Algebra k A] {N N' : Submodule A (ι → A)}
    {z : Spec (.of A) ⟶ (latticeFactor k ι).left} (h : IsLocalPoint N z) (h' : IsLocalPoint N' z) :
    N = N' :=
  eq_of_forall_exists fun p => by
    obtain ⟨g, hg, hz⟩ := h p
    obtain ⟨g', hg', hz'⟩ := h' p
    obtain ⟨f, hf, ⟨α⟩, ⟨β⟩⟩ := exists_away_mul p hg hg'
    exact ⟨f, hf, (isPointOf_comp_algHom α hz).submodule_unique (isPointOf_comp_algHom β hz')⟩

section Series

variable {R : Type u} [CommRing R] {n a b N : ℕ} {G G' E : Matrix (Fin n) (Fin n) R⸨X⸩}

/-- If the equations of the graph of `G` hold on that of `G'`, then `G⁻¹ G'` moves the vectors of
order at least `-a` by vectors of order at least `a`. -/
theorem mulVec_sub_mem_of_graphKernel_le (hG : HasPoles N G) (hE : HasPoles N E)
    (hG' : HasPoles N G') (hEG : E * G = 1) (hab : a + N ≤ b)
    (h : graphKernel a b G ≤ graphKernel a b G') {P : Fin n → R⸨X⸩} (hP : P ∈ orderGE R n (-a)) :
    (E * G') *ᵥ P - P ∈ orderGE R n a := by
  let L : ℕ := a + b + N
  let m : ℤ := -(b + N)
  have hone {P : Fin n → R⸨X⸩} (hP : P ∈ orderGE R n (-a)) (q) : band L m P q =
      band (2 * a) (-a) P ⬝ᵥ fun p => band L m (bandVec R (-a) p) q := by
    have h := band_mulVec (N := 0) (L := 2 * a) (L' := L) (m := -a) (m' := m)
      (G := (1 : Matrix (Fin n) (Fin n) R⸨X⸩)) (fun c d i hi => by
        rw [Matrix.one_apply]
        split
        · exact HahnSeries.coeff_single_of_ne (by omega)
        · rfl) (by simp only [L, m]; push_cast; omega) hP
    simp only [Matrix.one_mulVec] at h
    exact congrFun h q
  have hinv {Q : Fin n → R⸨X⸩} (hQ : Q ∈ orderGE R n (-b)) (q) : band L m (E *ᵥ Q) q =
      band (2 * b) (-b) Q ⬝ᵥ fun p => band L m (E *ᵥ bandVec R (-b) p) q :=
    congrFun (band_mulVec (L := 2 * b) (L' := L) (m := -b) (m' := m) hE
      (by simp only [L, m]; push_cast; omega) hQ) q
  have hord {G : Matrix (Fin n) (Fin n) R⸨X⸩} (hG : HasPoles N G) {P : Fin n → R⸨X⸩}
      (hP : P ∈ orderGE R n (-a)) : G *ᵥ P ∈ orderGE R n (-b) :=
    orderGE_anti (by omega) ((isFiltered_mulVec hG).map_mem hP)
  have key : band L m ((E * G') *ᵥ P - P) = 0 := by
    funext q
    have hv : Sum.elim (fun p => -band L m (bandVec R (-a) p) q)
        (fun p => band L m (E *ᵥ bandVec R (-b) p) q) ∈ graphKernel a b G := by
      refine (mem_graphKernel_iff hG hab).2 fun P hP => ?_
      change band (2 * a) (-a) P ⬝ᵥ (-fun p => band L m (bandVec R (-a) p) q) +
        band (2 * b) (-b) (G *ᵥ P) ⬝ᵥ (fun p => band L m (E *ᵥ bandVec R (-b) p) q) = 0
      rw [dotProduct_neg, ← hone hP, ← hinv (hord hG hP), Matrix.mulVec_mulVec, hEG,
        Matrix.one_mulVec, neg_add_cancel]
    have e : band (2 * a) (-a) P ⬝ᵥ (-fun p => band L m (bandVec R (-a) p) q) +
        band (2 * b) (-b) (G' *ᵥ P) ⬝ᵥ (fun p => band L m (E *ᵥ bandVec R (-b) p) q) = 0 :=
      (mem_graphKernel_iff hG' hab).1 (h hv) P hP
    rw [dotProduct_neg, ← hone hP, ← hinv (hord hG' hP), Matrix.mulVec_mulVec,
      neg_add_eq_zero] at e
    rw [map_sub, Pi.sub_apply, e, sub_self, Pi.zero_apply]
  have hm : (E * G') *ᵥ P - P ∈ orderGE R n m := by
    rw [← Matrix.mulVec_mulVec]
    exact sub_mem (orderGE_anti (by simp only [m]; omega)
      ((isFiltered_mulVec hE).map_mem (hord hG' hP))) (orderGE_anti (by simp only [m]; omega) hP)
  have := sub_sum_mem (L := L) hm
  simp only [key, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at this
  exact orderGE_anti (by simp only [L, m]; push_cast; omega) this

/-- **Matrices with the same graph agree up to a matrix congruent to the identity.** -/
theorem coeff_eq_zero_of_graphKernel_le (hG : HasPoles N G) (hE : HasPoles N E)
    (hG' : HasPoles N G') (hEG : E * G = 1) (hab : a + N ≤ b)
    (h : graphKernel a b G ≤ graphKernel a b G') (c d : Fin n) {i : ℤ} (hi : i < 2 * a) :
    ((E * G' - 1) c d).coeff i = 0 := by
  let P : Fin n → R⸨X⸩ := Pi.single d (HahnSeries.single (-a : ℤ) 1)
  have hP : P ∈ orderGE R n (-a) := fun c i hi => by
    change ((Pi.single d (HahnSeries.single (-a : ℤ) 1) : Fin n → R⸨X⸩) c).coeff i = 0
    rw [Pi.single_apply]
    split
    · exact HahnSeries.coeff_single_of_ne hi.ne
    · rfl
  have h := mulVec_sub_mem_of_graphKernel_le hG hE hG' hEG hab h hP c (i + -a) (by omega)
  have e : (E * G') *ᵥ P - P = (E * G' - 1) *ᵥ P := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [e, show P = Pi.single d (HahnSeries.single (-a : ℤ) 1) from rfl, Matrix.mulVec_single] at h
  change ((E * G' - 1) c d * HahnSeries.single (-a : ℤ) 1).coeff (i + -a) = 0 at h
  rwa [HahnSeries.coeff_mul_single_add, mul_one] at h

end Series

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}

/-- The matrices of a point determine it. -/
theorem points_ext_of_matrix {A : Type u} [CommRing A] [Algebra k A] {x y : Points k H A}
    (h : ∀ j, ρ.matrix x j = ρ.matrix y j) : x = y := by
  have hinv (j) : ρ.matrix x⁻¹ j = ρ.matrix y⁻¹ j := by
    rw [← mul_one (ρ.matrix x⁻¹ j), ← matrix_mul_inv ρ y j, ← h, ← mul_assoc, matrix_inv_mul,
      one_mul]
  have happ (x : Points k H A) (j a b) :
      ρ.matrix x⁻¹ j a b = x.val.ofConv (antipode k (ρ.coeff j a b)) := by
    have e : x = pointsMap k H x.val.ofConv (universalPoint k H) :=
      Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
    conv_lhs => rw [e, ← map_inv]
    rfl
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext_of_adjoin_eq_top ρ.generates ?_))
  intro f hf
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  obtain ⟨j, a, b, rfl | rfl⟩ := hf
  · exact congrFun₂ (h j) a b
  · exact (happ x j a b).symm.trans ((congrFun₂ (hinv j) a b).trans (happ y j a b))

variable {a b N : ℕ} {R : CommAlgCat.{u} k} {g g' : LoopGroup k H R}

/-- Loops with the same graph have the same equations. -/
theorem graphKernel_eq_of_graphPointOver_eq (hg : HasLevel ρ N g) (hg' : HasLevel ρ N g')
    (hab : a + N ≤ b) (h : graphPointOver hg hab = graphPointOver hg' hab) (j : Fin ρ.count) :
    graphKernel a b (ρ.matrix g j) = graphKernel a b (ρ.matrix g' j) := by
  have h1 := isLocalPoint_graphPointOver hg hab j
  rw [h] at h1
  exact h1.submodule_unique (isLocalPoint_graphPointOver hg' hab j)

/-- **Graphs agree when the loops differ by a congruence arc on the right.** -/
theorem graphPointOver_eq_iff (hg : HasLevel ρ N g) (hg' : HasLevel ρ N g') (hab : a + N ≤ b) :
    graphPointOver hg hab = graphPointOver hg' hab ↔ ∃ c : ArcGroup k H R,
      pointsMap k H (TruncatedDisc.ofSeries.restrictScalars k : _ →ₐ[k] TruncatedDisc R (2 * a)) c =
        1 ∧ g * ArcGroup.toLoopGroup k H R c = g' := by
  constructor
  · intro h
    have hcoeff (j) := coeff_eq_zero_of_graphKernel_le (hg.1 j) (hg.2 j) (hg'.1 j)
      (matrix_inv_mul ρ g j) hab (graphKernel_eq_of_graphPointOver_eq hg hg' hab h j).le
    have hcoeff' (j) := coeff_eq_zero_of_graphKernel_le (hg'.1 j) (hg'.2 j) (hg.1 j)
      (matrix_inv_mul ρ g' j) hab (graphKernel_eq_of_graphPointOver_eq hg hg' hab h j).ge
    have hpole {M : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (R : Type u)⸨X⸩}
        (h : ∀ j c d, ∀ {i : ℤ}, i < 2 * a → ((M j - 1) c d).coeff i = 0) (j c d) (i : ℤ)
        (hi : i < -((0 : ℕ) : ℤ)) : (M j c d).coeff i = 0 := by
      have h1 := (hasLevel_one (ρ := ρ) (R := R) 0).1 j c d i hi
      have := h j c d (i := i) (by omega)
      rwa [Matrix.sub_apply, HahnSeries.coeff_sub, ← matrix_one ρ j, h1, sub_zero] at this
    have h0 : HasLevel ρ 0 (g⁻¹ * g') := by
      refine ⟨fun j => matrix_mul ρ g⁻¹ g' j ▸ hpole hcoeff j, fun j => ?_⟩
      rw [mul_inv_rev, inv_inv, matrix_mul]
      exact hpole hcoeff' j
    obtain ⟨c, hc⟩ := h0.exists_toLoopGroup_eq
    refine ⟨c, points_ext_of_matrix (ρ := ρ) fun j => Matrix.ext fun p q => ?_,
      by rw [hc, mul_inv_cancel_left]⟩
    refine TruncatedDisc.ext_coeff fun i hi => ?_
    have e (c : ArcGroup k H R) : TruncatedDisc.coeff i (ρ.matrix (pointsMap k H
        (TruncatedDisc.ofSeries.restrictScalars k : _ →ₐ[k] TruncatedDisc R (2 * a)) c) j p q) =
          (ρ.matrix (ArcGroup.toLoopGroup k H R c) j p q).coeff i :=
      (TruncatedDisc.coeff_ofSeries hi _).trans (LaurentSeries.coeff_coe_powerSeries _ i).symm
    have h := hcoeff j p q (i := i) (by omega)
    rw [← matrix_mul, ← hc, Matrix.sub_apply, HahnSeries.coeff_sub, sub_eq_zero] at h
    have h1 := e 1
    rw [map_one, map_one, matrix_one (R := LaurentSeries R)] at h1
    exact (e c).trans (h.trans h1.symm)
  · rintro ⟨c, hc, rfl⟩
    have hjet (n) (c : ArcGroup k H R) (h : pointsMap k H
        (TruncatedDisc.ofSeries.restrictScalars k : _ →ₐ[k] TruncatedDisc R n) c = 1) :
        (DiscChange.id R).jet n c = 1 :=
      DiscJet.ext (show ((DiscChange.id R).jet n (1 : ArcGroup k H R)).factor = _ from
        congrArg DiscJet.factor DiscChange.jet_id) h
    have key := moveGraph_graphPointOver (DiscChange.id R) 1 c⁻¹ hg hab
    rw [DiscChange.jet_id, hjet _ _ ((map_inv _ _).trans (inv_eq_one.2 hc)), moveGraph_one] at key
    refine Eq.trans ?_ (key.trans ?_)
    · exact ((congrArg (· ≫ _) ((algSpec (.of k)).map_id _)).trans (Category.id_comp _)).symm
    · congr 1
      rw [DiscChange.loops_id, map_one, one_mul, inv_inv]

end SatakeTheory.OneLabel

end
