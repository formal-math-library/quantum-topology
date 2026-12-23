import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.GridPieces
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# A line times the torus of the side coordinates

Space modulo the translations by `{0} × 10ℤ²` is a line times a torus. The walls about the centres
of the grid are periodic under these translations, as are the holes about the centres of odd
index.

## Main definitions

* `Canon.Smoothing.SideTorus`, `Canon.Smoothing.sideQuot`: the quotient;
* `Canon.Smoothing.holeFree`, `Canon.Smoothing.holeFreeTorus`: space and the quotient without the
  holes of odd index.
-/

noncomputable section

open Set Filter Metric Topology TopologicalSpace

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A line times the torus of period ten. -/
abbrev SideTorus := ℝ × AddCircle (10 : ℝ) × AddCircle (10 : ℝ)

/-- The projection of space onto the line times the torus. -/
def sideQuot (x : E3) : SideTorus :=
  (x 0, ((x 1 : ℝ) : AddCircle (10 : ℝ)), ((x 2 : ℝ) : AddCircle (10 : ℝ)))

/-- The translations of the projection. -/
def sideVec (m : Fin 2 → ℤ) : E3 :=
  Cone.join (0, WithLp.toLp 2 fun i => 10 * (m i : ℝ))

/-- Space as a product of three lines. -/
def sideCoord : E3 ≃ₜ ℝ × ℝ × ℝ where
  toFun x := (x 0, x 1, x 2)
  invFun q := !₂[q.1, q.2.1, q.2.2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem continuous_sideQuot : Continuous sideQuot :=
  (PiLp.continuous_apply 2 _ 0).prodMk
    (((AddCircle.continuous_mk' (10 : ℝ)).comp (PiLp.continuous_apply 2 _ 1)).prodMk
      ((AddCircle.continuous_mk' (10 : ℝ)).comp (PiLp.continuous_apply 2 _ 2)))

theorem sideVec_apply_zero (m : Fin 2 → ℤ) : sideVec m 0 = 0 := by
  simp [sideVec, Cone.join_apply]

theorem planeProj_sideVec (m : Fin 2 → ℤ) :
    Cone.planeProj (sideVec m) = WithLp.toLp 2 fun i => 10 * (m i : ℝ) := by
  rw [sideVec, Cone.planeProj_join]

/-- The centres are moved to centres by the translations. -/
theorem gridCentre_add_two_mul (k m : Fin 2 → ℤ) :
    gridCentre (k + 2 * m) = gridCentre k + Cone.planeProj (sideVec m) := by
  ext i
  rw [PiLp.add_apply, planeProj_sideVec, gridCentre_apply, gridCentre_apply, Pi.add_apply,
    Pi.mul_apply, Pi.ofNat_apply]
  push_cast
  ring

private theorem addCircle_ten_coe_eq_iff {a b : ℝ} :
    ((a : ℝ) : AddCircle (10 : ℝ)) = (b : AddCircle (10 : ℝ)) ↔
      ∃ n : ℤ, n * 10 = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

theorem sideQuot_eq_iff {x y : E3} :
    sideQuot x = sideQuot y ↔ ∃ m : Fin 2 → ℤ, y = x + sideVec m := by
  constructor
  · intro h
    simp only [sideQuot, Prod.mk.injEq, addCircle_ten_coe_eq_iff] at h
    obtain ⟨h0, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h
    refine ⟨![-a, -b], ?_⟩
    ext i
    fin_cases i <;>
      simp [sideVec, Cone.join_apply, h0] <;> linarith
  · rintro ⟨m, rfl⟩
    simp only [sideQuot, Prod.mk.injEq, addCircle_ten_coe_eq_iff]
    refine ⟨by simp [sideVec, Cone.join_apply], ⟨-m 0, ?_⟩, ⟨-m 1, ?_⟩⟩ <;>
      simp [sideVec, Cone.join_apply] <;> ring

theorem sideQuot_add_sideVec (x : E3) (m : Fin 2 → ℤ) : sideQuot (x + sideVec m) = sideQuot x :=
  (sideQuot_eq_iff.2 ⟨m, rfl⟩).symm

theorem surjective_sideQuot : Function.Surjective sideQuot := by
  rintro ⟨t, a, b⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact ⟨!₂[t, a, b], by simp [sideQuot]⟩

theorem isLocalHomeomorph_sideQuot : IsLocalHomeomorph sideQuot := by
  intro x
  obtain ⟨e₁, h₁, he₁⟩ := AddCircle.isLocalHomeomorph_coe (10 : ℝ) (x 1)
  obtain ⟨e₂, h₂, he₂⟩ := AddCircle.isLocalHomeomorph_coe (10 : ℝ) (x 2)
  refine ⟨sideCoord.toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.refl ℝ).prod (e₁.prod e₂)),
    ⟨mem_univ _, mem_univ _, h₁, h₂⟩, funext fun y => ?_⟩
  exact Prod.ext rfl (Prod.ext (congrFun he₁ (y 1)) (congrFun he₂ (y 2)))

theorem isOpenMap_sideQuot : IsOpenMap sideQuot :=
  isLocalHomeomorph_sideQuot.isOpenMap

/-- Points whose side coordinates differ by less than ten are separated by the projection. -/
theorem injOn_sideQuot {s : Set E3}
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∀ i, |Cone.planeProj y i - Cone.planeProj x i| < 10) :
    InjOn sideQuot s := by
  intro x hx y hy h
  obtain ⟨m, hm⟩ := sideQuot_eq_iff.1 h
  have hm0 : m = 0 := funext fun i => by
    have hi := hs x hx y hy i
    rw [hm, map_add, planeProj_sideVec, PiLp.add_apply, add_sub_cancel_left, abs_mul] at hi
    have : ((|m i| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      norm_num at hi
      linarith
    have := abs_lt.1 (Int.cast_lt.1 this)
    simp only [Pi.zero_apply]
    omega
  rw [hm, hm0]
  ext i
  fin_cases i <;> simp [sideVec, Cone.join_apply]

/-- A map of a simply connected locally path connected space into the line times the torus lifts
through any given point. -/
theorem exists_lift_sideQuot {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {f : A → SideTorus} (hf : Continuous f) {a₀ : A} {x₀ : E3}
    (h₀ : sideQuot x₀ = f a₀) :
    ∃ g : A → E3, Continuous g ∧ g a₀ = x₀ ∧ ∀ a, sideQuot (g a) = f a := by
  simp only [sideQuot, Prod.ext_iff] at h₀
  obtain ⟨g₁, ⟨hg₁, hg₁'⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (10 : ℝ)).existsUnique_continuousMap_lifts
      ⟨fun a => (f a).2.1, hf.snd.fst⟩ a₀ (x₀ 1) h₀.2.1
  obtain ⟨g₂, ⟨hg₂, hg₂'⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (10 : ℝ)).existsUnique_continuousMap_lifts
      ⟨fun a => (f a).2.2, hf.snd.snd⟩ a₀ (x₀ 2) h₀.2.2
  refine ⟨fun a => sideCoord.symm ((f a).1, g₁ a, g₂ a), sideCoord.symm.continuous.comp
    (hf.fst.prodMk (g₁.continuous.prodMk g₂.continuous)), ?_, fun a => ?_⟩
  · change sideCoord.symm ((f a₀).1, g₁ a₀, g₂ a₀) = x₀
    rw [hg₁, hg₂, ← h₀.1]
    exact sideCoord.symm_apply_apply x₀
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (!₂[(f a).1, g₁ a, g₂ a] : E3) 0 = (f a).1
      simp
    · change (((!₂[(f a).1, g₁ a, g₂ a] : E3) 1 : ℝ) : AddCircle (10 : ℝ)) = (f a).2.1
      simpa using congrFun hg₁' a
    · change (((!₂[(f a).1, g₁ a, g₂ a] : E3) 2 : ℝ) : AddCircle (10 : ℝ)) = (f a).2.2
      simpa using congrFun hg₂' a

/-- Space without the holes about the centres of odd index. -/
def holeFree : Set E3 :=
  {x | ∀ k : Fin 2 → ℤ, Odd (k 0 + k 1) → 1 < ‖Cone.planeProj x - gridCentre k‖}

theorem isOpen_holeFree : IsOpen holeFree := by
  have hlf : LocallyFinite fun k : {k : Fin 2 → ℤ // Odd (k 0 + k 1)} =>
      closedBall (gridCentre k) 1 := by
    refine LocallyFinite.subset (LocallyFinite.comp_injective locallyFinite_gridFace
      (g := fun k : {k : Fin 2 → ℤ // Odd (k 0 + k 1)} => Sum.inl (k : Fin 2 → ℤ))
      fun a b h => Subtype.ext (Sum.inl_injective h)) fun k => ?_
    exact closedBall_subset_closedBall (by norm_num)
  have h := (hlf.isClosed_iUnion fun _ => isClosed_closedBall).isOpen_compl.preimage
    Cone.planeProj.continuous
  convert h using 1
  ext x
  simp [holeFree, dist_eq_norm]

theorem add_sideVec_mem_holeFree_iff {x : E3} {m : Fin 2 → ℤ} :
    x + sideVec m ∈ holeFree ↔ x ∈ holeFree := by
  have key : ∀ (x : E3) (m : Fin 2 → ℤ), x ∈ holeFree → x + sideVec m ∈ holeFree :=
    fun x m hx k hk => by
      have hodd : Odd ((k + 2 * -m) 0 + (k + 2 * -m) 1) := by
        rw [Int.odd_iff] at hk ⊢
        simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.ofNat_apply]
        omega
      have h := hx _ hodd
      have hc : gridCentre (k + 2 * -m) = gridCentre k - Cone.planeProj (sideVec m) := by
        rw [gridCentre_add_two_mul, planeProj_sideVec, planeProj_sideVec, sub_eq_add_neg]
        congr 1
        ext i
        simp
      rw [hc] at h
      convert h using 2
      rw [map_add]
      abel
  refine ⟨fun h => ?_, key x m⟩
  have h' := key _ (-m) h
  have : x + sideVec m + sideVec (-m) = x := by
    ext i; fin_cases i <;> simp [sideVec, Cone.join_apply]
  rwa [this] at h'

/-- The line times the torus without the holes of odd index. -/
def holeFreeTorus : Opens SideTorus :=
  ⟨sideQuot '' holeFree, isOpenMap_sideQuot _ isOpen_holeFree⟩

theorem sideQuot_mem_holeFreeTorus {x : E3} : sideQuot x ∈ holeFreeTorus ↔ x ∈ holeFree := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨m, rfl⟩ := sideQuot_eq_iff.1 h
    exact add_sideVec_mem_holeFree_iff.2 hy
  · exact fun h => ⟨x, h, rfl⟩

end Canon.Smoothing

end
