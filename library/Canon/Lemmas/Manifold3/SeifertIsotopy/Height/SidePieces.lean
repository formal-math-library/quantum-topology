/-
The sides of the middle level, cut along their discs, are solid tori up to homotopy.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideChart
import Mathlib.Topology.Homotopy.Equiv

/-!
# The pieces of the sides

Cut along the imaginary axis, the side above the middle level falls into two pieces, one about
each upper core, and cut along the real segment the side below is one piece about the lower core.
Each piece contains a round solid torus about its core and is pulled into it by scaling `1 - s²`,
so its core is a homotopy equivalence from the circle.

## Main definitions

* `Manifold3.SeifertBlocks.pieceSet`, `Manifold3.SeifertBlocks.upperHalf`,
  `Manifold3.SeifertBlocks.lowerOff`: the pieces.

## Main results

* `Manifold3.SeifertBlocks.exists_homotopyEquiv_upperPiece`
* `Manifold3.SeifertBlocks.exists_homotopyEquiv_lowerPiece`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Complex
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3

/-- A set that a motion pulls into a solid torus in it, fixing the core, is homotopy equivalent
to the circle by the core. -/
theorem exists_homotopyEquiv_of_pull {X : Type*} [TopologicalSpace X] {e : ℂ × Circle → X}
    (he : IsEmbedding e) {P : Set X} {r : ℝ} (hr : 0 < r)
    (heP : MapsTo e {q | ‖q.1‖ < r} P) {H : unitInterval × X → X} (hH : ContinuousOn H (univ ×ˢ P))
    (hHP : ∀ t, ∀ x ∈ P, H (t, x) ∈ P) (h0 : ∀ x ∈ P, H (0, x) = x)
    (h1 : ∀ x ∈ P, H (1, x) ∈ e '' {q | ‖q.1‖ < r})
    (hfix : ∀ c, H (1, e (0, c)) = e (0, c)) :
    ∃ E : ContinuousMap.HomotopyEquiv Circle P, ∀ c, (E c : X) = e (0, c) := by
  have h0r : ∀ c : Circle, ((0, c) : ℂ × Circle) ∈ {q : ℂ × Circle | ‖q.1‖ < r} := fun c => by
    simpa using hr
  let core : C(Circle, P) := ⟨fun c => ⟨e (0, c), heP (h0r c)⟩,
    (he.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hmem : ∀ x : P, H (1, x) ∈ range e := fun x => by
    obtain ⟨q, -, hq⟩ := h1 x x.2
    exact ⟨q, hq⟩
  let G : P → ℂ × Circle := fun x => he.toHomeomorph.symm ⟨H (1, x), hmem x⟩
  have hGe : ∀ x : P, e (G x) = H (1, x) := fun x =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply _)
  have hG : Continuous G := he.toHomeomorph.symm.continuous.comp
    ((hH.comp_continuous (f := fun x : P => ((1 : unitInterval), (x : X))) (by fun_prop)
      fun x => ⟨mem_univ _, x.2⟩).subtype_mk _)
  have hGr : ∀ x, ‖(G x).1‖ < r := fun x => by
    obtain ⟨q, hq, hqe⟩ := h1 x x.2
    rw [show G x = q from he.injective ((hGe x).trans hqe.symm)]
    exact hq
  let q : C(P, Circle) := ⟨fun x => (G x).2, continuous_snd.comp hG⟩
  have hqc : q.comp core = ContinuousMap.id Circle := ContinuousMap.ext fun c => by
    show (G (core c)).2 = c
    rw [show G (core c) = (0, c) from he.injective ((hGe _).trans (hfix c))]
  let g : C(P, P) := ⟨fun x => ⟨H (1, x), hHP 1 x x.2⟩, ((hH.comp_continuous
    (f := fun x : P => ((1 : unitInterval), (x : X))) (by fun_prop)
      fun x => ⟨mem_univ _, x.2⟩)).subtype_mk _⟩
  let K₁ : ContinuousMap.Homotopy (ContinuousMap.id P) g :=
    { toFun := fun y => ⟨H (y.1, (y.2 : X)), hHP _ _ y.2.2⟩
      continuous_toFun := (hH.comp_continuous
        (f := fun y : unitInterval × P => (y.1, (y.2 : X))) (by fun_prop)
        fun y => ⟨mem_univ _, y.2.2⟩).subtype_mk _
      map_zero_left := fun x => Subtype.ext (h0 x x.2)
      map_one_left := fun x => rfl }
  have hin : ∀ y : unitInterval × P, ‖(((1 - (y.1 : ℝ) : ℝ) : ℂ) * (G y.2).1)‖ < r := fun y => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith [y.1.2.2])]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by linarith [y.1.2.1])) (hGr _)
  let K₂ : ContinuousMap.Homotopy g (core.comp q) :=
    { toFun := fun y => ⟨e (((1 - (y.1 : ℝ) : ℝ) : ℂ) * (G y.2).1, (G y.2).2), heP (hin y)⟩
      continuous_toFun := (he.continuous.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (show _ = H (1, (x : X)) by simpa using hGe x)
      map_one_left := fun x => Subtype.ext (by simp [core, q]) }
  exact ⟨⟨core, q, by rw [hqc], ⟨(K₁.trans K₂).symm⟩⟩, fun c => rfl⟩

namespace SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

/-- The points with coordinates in `A`, and the core of the `i`th solid torus. -/
def pieceSet (i : Fin 3) (A : Set (Circle × ℂ)) : Set M :=
  (range fun c => B.openTorus i (0, c)) ∪ B.sidePoint '' A

/-- The part above the middle level with `σ re s` positive. -/
def upperHalf (ε σ : ℝ) : Set (Circle × ℂ) :=
  {p | p ∈ upperRegion (Sweep.profile ε) ∧ p.2 ∈ coordDomain ∧ 0 < σ * p.2.re}

/-- The part below the middle level off the real segment. -/
def lowerOff (ε : ℝ) : Set (Circle × ℂ) :=
  {p | p ∈ lowerRegion (Sweep.profile ε) ∧ p.2 ∈ coordDomain ∧ (p.2.im ≠ 0 ∨ 1 < |p.2.re|)}

/-- Being near the `i`th end, in the squared radius of the solid torus. -/
def nearEnd (i : Fin 3) (E : ℝ) (z : ℂ) : Prop :=
  if i = 0 then 16 * (1 + E) / (1 + 7 * E) < endDistSq i z
  else endDistSq i z < E / (8 * (1 + E))

theorem nearEnd_of_openTorus {i : Fin 3} {w : ℂ} {E : ℝ} (hE : ‖w‖ ^ 2 < E) {z : ℂ}
    (hz : endDistSq i z = ![16 * (1 + ‖w‖ ^ 2) / (1 + 7 * ‖w‖ ^ 2),
      ‖w‖ ^ 2 / (8 * (1 + ‖w‖ ^ 2)), ‖w‖ ^ 2 / (8 * (1 + ‖w‖ ^ 2))] i) : nearEnd i E z := by
  have hw : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  rw [nearEnd, hz]
  fin_cases i
  · simp only [Fin.zero_eta, if_true, Matrix.cons_val_zero]
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith
  all_goals
    simp
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith

theorem isOpen_pieceSet {i : Fin 3} {A : Set (Circle × ℂ)} (hA : IsOpen A)
    (hAd : A ⊆ univ ×ˢ coordDomain) {E : ℝ} (hE : 0 < E)
    (htube : ∀ p : Circle × ℂ, p.2 ∈ coordDomain → nearEnd i E (Sweep.saddlePoint p.2) → p ∈ A) :
    IsOpen (B.pieceSet i A) ∧ B.openTorus i '' {q | ‖q.1‖ ^ 2 < E} ⊆ B.pieceSet i A := by
  have hsub : B.openTorus i '' {q | ‖q.1‖ ^ 2 < E} ⊆ B.pieceSet i A := by
    rintro _ ⟨⟨w, d⟩, hw, rfl⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · exact Or.inl ⟨d, rfl⟩
    · obtain ⟨p, hp, he, hd⟩ := B.exists_sidePoint_eq_openTorus i hw0 d
      exact Or.inr ⟨p, htube p hp (nearEnd_of_openTorus hw hd), he⟩
  refine ⟨?_, hsub⟩
  have heq : B.pieceSet i A = B.openTorus i '' {q | ‖q.1‖ ^ 2 < E} ∪ B.sidePoint '' A := by
    refine Subset.antisymm (union_subset ?_ subset_union_right)
      (union_subset hsub subset_union_right)
    rintro _ ⟨c, rfl⟩
    exact Or.inl ⟨(0, c), by simpa using hE, rfl⟩
  rw [heq]
  exact ((B.isOpenEmbedding_openTorus i).isOpenMap _
    (isOpen_lt ((continuous_norm.comp continuous_fst).pow 2) continuous_const)).union
    (B.isOpen_image_sidePoint hA hAd)

/-- **A piece is pulled into its solid torus** by a motion of the coordinate about the saddle. -/
theorem exists_homotopyEquiv_pieceSet {i : Fin 3} {A : Set (Circle × ℂ)} (hA : IsOpen A)
    (hAd : A ⊆ univ ×ˢ coordDomain) {S : ℝ → Circle × ℂ → ℂ}
    (hS : ContinuousOn (fun y : ℝ × (Circle × ℂ) => S y.1 y.2) (Icc 0 1 ×ˢ A))
    (hS0 : ∀ p ∈ A, S 0 p = p.2) (hSA : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ A, (p.1, S t p) ∈ A)
    (hS1 : ∀ p ∈ A, nearEnd i (1 / 8) (Sweep.saddlePoint (S 1 p)))
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ A,
      nearEnd i (1 / 1000) (Sweep.saddlePoint p.2) → S t p = p.2)
    (htube : ∀ p : Circle × ℂ, p.2 ∈ coordDomain →
      nearEnd i (1 / 8) (Sweep.saddlePoint p.2) → p ∈ A) :
    ∃ E : ContinuousMap.HomotopyEquiv Circle (B.pieceSet i A),
      ∀ c, (E c : M) = B.openTorus i (0, c) := by
  classical
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  set ψ : M → Circle × ℂ := invFunOn B.sidePoint A
  have hinj : InjOn B.sidePoint A := B.injOn_sidePoint.mono hAd
  have hψ : ∀ p ∈ A, ψ (B.sidePoint p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
  have hψc : ContinuousOn ψ (B.sidePoint '' A) := by
    rintro _ ⟨p, hp, rfl⟩
    refine ContinuousAt.continuousWithinAt (fun N hN => ?_)
    rw [hψ p hp] at hN
    obtain ⟨O, hON, hO, hpO⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hA.mem_nhds hp))
    refine mem_map.2 (mem_of_superset ((B.isOpen_image_sidePoint hO
      ((hON.trans inter_subset_right).trans hAd)).mem_nhds ⟨p, hpO, rfl⟩) ?_)
    rintro _ ⟨p', hp', rfl⟩
    show ψ (B.sidePoint p') ∈ N
    rw [hψ p' (hON hp').2]
    exact (hON hp').1
  let H : unitInterval × M → M := fun y =>
    if y.2 ∈ B.sidePoint '' A then B.sidePoint ((ψ y.2).1, S y.1 (ψ y.2)) else y.2
  have hHside : ∀ t p, p ∈ A → H (t, B.sidePoint p) = B.sidePoint (p.1, S t p) := fun t p hp => by
    simp only [H, if_pos (mem_image_of_mem _ hp), hψ p hp]
  have hHcore : ∀ t c, H (t, B.openTorus i (0, c)) = B.openTorus i (0, c) := fun t c => by
    simp only [H]
    rw [if_neg]
    rintro ⟨p, hp, he⟩
    exact B.sidePoint_ne_core (hAd hp).2 i _ he
  have hH : ContinuousOn H (univ ×ˢ B.pieceSet i A) := by
    rintro ⟨t, x⟩ ⟨-, hx⟩
    rcases hx with ⟨c, rfl⟩ | hx
    · refine ((continuous_snd.continuousAt (x := (t, B.openTorus i (0, c)))).congr ?_
        |>.continuousWithinAt)
      have hN : B.openTorus i '' {q | ‖q.1‖ ^ 2 < 1 / 1000} ∈ 𝓝 (B.openTorus i (0, c)) :=
        ((B.isOpenEmbedding_openTorus i).isOpenMap _
          (isOpen_lt ((continuous_norm.comp continuous_fst).pow 2) continuous_const)).mem_nhds
          ⟨(0, c), by norm_num, rfl⟩
      filter_upwards [(continuous_snd.tendsto (t, B.openTorus i (0, c))).eventually hN]
        with ⟨t', y⟩ hy
      obtain ⟨⟨w, d⟩, hw, rfl⟩ := hy
      show B.openTorus i (w, d) = H (t', B.openTorus i (w, d))
      rcases eq_or_ne w 0 with rfl | hw0
      · exact (hHcore t' d).symm
      obtain ⟨p, hp, he, hd⟩ := B.exists_sidePoint_eq_openTorus i hw0 d
      by_cases hpA : p ∈ A
      · rw [← he, hHside t' p hpA, hfix t' t'.2 p hpA (nearEnd_of_openTorus hw hd)]
      · simp only [H]
        rw [if_neg]
        rintro ⟨p', hp', he'⟩
        exact hpA (B.injOn_sidePoint (hAd hp') ⟨mem_univ _, hp⟩ (he'.trans he.symm) ▸ hp')
    · refine ContinuousAt.continuousWithinAt ?_
      have ho := B.isOpen_image_sidePoint hA hAd
      have hev : (fun y : unitInterval × M => B.sidePoint ((ψ y.2).1, S y.1 (ψ y.2)))
          =ᶠ[𝓝 (t, x)] H := by
        filter_upwards [(continuous_snd.tendsto (t, x)).eventually (ho.mem_nhds hx)] with y hy
        exact (if_pos hy).symm
      refine ContinuousAt.congr ?_ hev
      have h1 : ContinuousOn (fun y : unitInterval × M => ((y.1 : ℝ), ψ y.2))
          (univ ×ˢ (B.sidePoint '' A)) :=
        (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
          (hψc.comp continuous_snd.continuousOn fun y hy => hy.2)
      have hmem : MapsTo (fun y : unitInterval × M => ((y.1 : ℝ), ψ y.2))
          (univ ×ˢ (B.sidePoint '' A)) (Icc 0 1 ×ˢ A) := by
        rintro ⟨t, _⟩ ⟨-, p, hp, rfl⟩
        exact ⟨t.2, show ψ (B.sidePoint p) ∈ A by rw [hψ p hp]; exact hp⟩
      have h2 : ContinuousOn (fun y : unitInterval × M => ((ψ y.2).1, S y.1 (ψ y.2)))
          (univ ×ˢ (B.sidePoint '' A)) :=
        (continuous_fst.comp_continuousOn (hψc.comp continuous_snd.continuousOn
          fun y hy => hy.2)).prodMk (hS.comp h1 hmem)
      refine (B.continuousOn_sidePoint.comp h2 ?_).continuousAt
        ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ _, hx⟩)
      rintro ⟨t, _⟩ ⟨-, p, hp, rfl⟩
      refine ⟨mem_univ _, ?_⟩
      show S t (ψ (B.sidePoint p)) ∈ coordDomain
      rw [hψ p hp]
      exact (hAd (hSA _ t.2 p hp)).2
  have hr : 0 < √(1 / 8 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hball : ∀ q : ℂ × Circle, ‖q.1‖ < √(1 / 8 : ℝ) ↔ ‖q.1‖ ^ 2 < 1 / 8 := fun q => by
    rw [Real.lt_sqrt (norm_nonneg _)]
  refine exists_homotopyEquiv_of_pull (B.isOpenEmbedding_openTorus i).isEmbedding hr
    (fun q hq => (B.isOpen_pieceSet hA hAd (by norm_num) htube).2 ⟨q, (hball q).1 hq, rfl⟩)
    hH (fun t x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (hHcore 1)
  · rcases hx with ⟨c, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [hHcore]
      exact Or.inl ⟨c, rfl⟩
    · rw [hHside t p hp]
      exact Or.inr ⟨_, hSA t t.2 p hp, rfl⟩
  · rcases hx with ⟨c, rfl⟩ | ⟨p, hp, rfl⟩
    · exact hHcore 0 c
    · rw [hHside 0 p hp, show ((0 : unitInterval) : ℝ) = 0 from rfl, hS0 p hp]
  · rcases hx with ⟨c, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [hHcore]
      exact ⟨(0, c), by simp, rfl⟩
    · rw [hHside 1 p hp, show ((1 : unitInterval) : ℝ) = 1 from rfl]
      have hmemA := hSA 1 ⟨zero_le_one, le_rfl⟩ p hp
      obtain ⟨w, d, hw, he⟩ := B.exists_openTorus_eq_sidePoint i (p := (p.1, S 1 p)) (hAd hmemA).2
        (E := 1 / 8) (by norm_num) (hS1 p hp)
      exact ⟨(w, d), (hball (w, d)).2 hw, he⟩

theorem isOpen_regions (ε σ : ℝ) :
    IsOpen (upperHalf ε σ) ∧ IsOpen (lowerOff ε) := by
  have hg : Continuous (Sweep.profile ε) := by
    unfold Sweep.profile
    exact continuous_const.mul ((Real.smoothTransition.continuous).comp (by fun_prop))
  have h1 : Continuous fun p : Circle × ℂ => ‖1 - p.2 ^ 2‖ := by fun_prop
  have h2 : Continuous fun p : Circle × ℂ =>
      Real.exp (Sweep.profile ε (p.2 ^ 2) * (p.1 : ℂ).re) :=
    Real.continuous_exp.comp ((hg.comp (continuous_snd.pow 2)).mul
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)))
  exact ⟨(isOpen_lt h1 h2).inter ((isOpen_coordDomain.preimage continuous_snd).inter
      (isOpen_lt continuous_const
        (continuous_const.mul (Complex.continuous_re.comp continuous_snd)))),
    (isOpen_lt h2 h1).inter ((isOpen_coordDomain.preimage continuous_snd).inter
      ((isOpen_ne_fun (Complex.continuous_im.comp continuous_snd) continuous_const).union
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd).abs)))⟩

/-- **The pieces above.** -/
theorem exists_homotopyEquiv_upperPiece (hε : 0 < ε) (hε' : ε ≤ 1 / 1000)
    (hg : IsSaddleProfile (Sweep.profile ε)) {i : Fin 3} {σ : ℝ}
    (hiσ : i = 1 ∧ σ = -1 ∨ i = 2 ∧ σ = 1) :
    IsOpen (B.pieceSet i (upperHalf ε σ)) ∧
    ∃ E : ContinuousMap.HomotopyEquiv Circle (B.pieceSet i (upperHalf ε σ)),
      ∀ c, (E c : M) = B.openTorus i (0, c) := by
  have hA := (isOpen_regions ε σ).1
  have hAd : upperHalf ε σ ⊆ univ ×ˢ coordDomain := fun p hp => ⟨mem_univ _, hp.2.1⟩
  have hi0 : i ≠ 0 := by rcases hiσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hend : ∀ s : ℂ, endDistSq i (Sweep.saddlePoint s) = 9 / 64 * ‖s - (σ : ℂ)‖ ^ 2 := fun s => by
    rcases hiσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [endDistSq, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, ofReal_neg,
        ofReal_one, sub_neg_eq_add, Sweep.saddlePoint, Sweep.saddle]
      rw [show ((3 / 8 : ℝ) : ℂ) + ((3 / 8 : ℝ) : ℂ) * s = ((3 / 8 : ℝ) : ℂ) * (s + 1) by ring,
        norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      ring
    · simp only [endDistSq, Matrix.cons_val, Sweep.saddlePoint, Sweep.saddle, Sweep.hole,
        ofReal_one]
      rw [show ((3 / 8 : ℝ) : ℂ) + ((3 / 8 : ℝ) : ℂ) * s - ((3 / 4 : ℝ) : ℂ) =
          ((3 / 8 : ℝ) : ℂ) * (s - 1) by push_cast; ring,
        norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      ring
  have hσ2 : σ * σ = 1 := by rcases hiσ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hfac : ∀ s : ℂ, ‖1 - s ^ 2‖ = ‖s - (σ : ℂ)‖ * ‖s + (σ : ℂ)‖ := fun s => by
    rw [← norm_mul, ← norm_neg, show -(1 - s ^ 2) = (s - (σ : ℂ)) * (s + (σ : ℂ)) by
      linear_combination (norm := (push_cast; ring)) (congrArg ((↑) : ℝ → ℂ) hσ2)]
  have hnear : ∀ {E : ℝ} (s : ℂ), nearEnd i E (Sweep.saddlePoint s) ↔
      9 / 64 * ‖s - (σ : ℂ)‖ ^ 2 < E / (8 * (1 + E)) := fun s => by
    rw [nearEnd, if_neg hi0, hend]
  -- the tube lies in the piece
  have htube : ∀ p : Circle × ℂ, p.2 ∈ coordDomain →
      nearEnd i (1 / 8) (Sweep.saddlePoint p.2) → p ∈ upperHalf ε σ := by
    intro p hp hn
    rw [hnear] at hn
    norm_num at hn
    have h1 : ‖p.2 - (σ : ℂ)‖ < 1 / 3 := by nlinarith [norm_nonneg (p.2 - (σ : ℂ))]
    refine ⟨?_, hp, ?_⟩
    · refine (B.height_sidePoint_iff hε hε' hp).1.1 ?_
      refine lt_of_lt_of_eq ((Sweep.height_off_middle (ε := ε)
        (φ := arg (p.1 : ℂ)) hp).1 ?_) (B.height_pants ε _ hp).symm
      have he : endDistSq i (Sweep.saddlePoint p.2) < 1 / 72 := (hend p.2).trans_lt hn
      rcases hiσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        simp [endDistSq] at he
        nlinarith [norm_nonneg (Sweep.saddlePoint p.2)]
      · right
        simp [endDistSq] at he
        nlinarith [norm_nonneg (Sweep.saddlePoint p.2 - Sweep.hole)]
    · have h2 := Complex.abs_re_le_norm (p.2 - (σ : ℂ))
      rw [sub_re, ofReal_re] at h2
      obtain ⟨h3, h4⟩ := abs_le.1 h2
      rcases hiσ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> nlinarith
  let k : ℝ → Circle × ℂ → ℝ := fun t p => min 1 ((1 - t) + t * ((1 / 4) / ‖1 - p.2 ^ 2‖))
  have hv : ∀ p ∈ upperHalf ε σ, 0 < ‖1 - p.2 ^ 2‖ := fun p hp =>
    norm_pos_iff.2 (mem_coordDomain_iff.1 hp.2.1).1
  have hk : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ upperHalf ε σ, k t p ∈ Ioc (0 : ℝ) 1 := fun t ht p hp => by
    refine ⟨lt_min one_pos ?_, min_le_left _ _⟩
    have := div_pos (show (0 : ℝ) < 1 / 4 by norm_num) (hv p hp)
    rcases ht.2.eq_or_lt with rfl | h1
    · linarith
    · nlinarith [mul_nonneg ht.1 this.le]
  refine ⟨(B.isOpen_pieceSet hA hAd (by norm_num) htube).1,
    B.exists_homotopyEquiv_pieceSet hA hAd (S := fun t p => scaleRoot (k t p) p.2) ?_ ?_ ?_ ?_ ?_
      htube⟩
  · rintro ⟨t, p⟩ ⟨ht, hp⟩
    have hs : p.2 ≠ 0 := fun e => by simpa [e] using hp.2.2
    have hw : (k t p : ℂ) + (1 - k t p) / p.2 ^ 2 ∈ slitPlane :=
      add_div_sq_mem_slitPlane (hk t ht p hp).1.le hs
        (Or.inl ⟨(hk t ht p hp).2, fun e => by simpa [e] using hp.2.2⟩)
    have hkc : ContinuousWithinAt (fun y : ℝ × (Circle × ℂ) => (k y.1 y.2, y.2.2))
        (Icc 0 1 ×ˢ upperHalf ε σ) (t, p) := by
      refine ContinuousAt.continuousWithinAt ?_
      have := (hv p hp).ne'
      fun_prop (disch := assumption)
    exact ContinuousAt.comp_continuousWithinAt (g := fun q : ℝ × ℂ => scaleRoot q.1 q.2)
      (f := fun y : ℝ × (Circle × ℂ) => (k y.1 y.2, y.2.2)) (x := (t, p))
      (continuousAt_scaleRoot hs hw) hkc
  · intro p hp
    show scaleRoot (k 0 p) p.2 = p.2
    simp [k, scaleRoot_one]
  · intro t ht p hp
    have hs : p.2 ≠ 0 := fun e => by simpa [e] using hp.2.2
    have hk' : k t p ∈ Icc (0 : ℝ) 1 := ⟨(hk t ht p hp).1.le, (hk t ht p hp).2⟩
    have hu : (p.1, scaleRoot (k t p) p.2) ∈ upperRegion (Sweep.profile ε) :=
      hg.mem_upperRegion_of_scale hp.1 hk' (scaleRoot_sq _ hs)
    refine ⟨hu, mem_coordDomain_iff.2 ⟨?_, ?_⟩, sign_scaleRoot hk' hp.2.2⟩
    · rw [scaleRoot_sq _ hs]
      exact mul_ne_zero (ofReal_ne_zero.2 (hk t ht p hp).1.ne') (norm_pos_iff.1 (hv p hp))
    · set s' := scaleRoot (k t p) p.2
      have h1 : ‖1 - s' ^ 2‖ < 2 := by
        refine lt_trans hu ((Real.exp_le_exp.2 (le_of_abs_le (hg.abs_mul_re_le _ _))).trans_lt ?_)
        exact (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).trans
          (by norm_num)
      have h2 : ‖s'‖ ^ 2 ≤ 3 := by
        rw [← norm_pow]
        have := norm_sub_le (1 : ℂ) (1 - s' ^ 2)
        rw [sub_sub_cancel, norm_one] at this
        linarith
      have := norm_saddlePoint_le s'
      nlinarith [norm_nonneg s']
  · intro p hp
    have hs : p.2 ≠ 0 := fun e => by simpa [e] using hp.2.2
    set s' := scaleRoot (k 1 p) p.2
    have h1 : ‖1 - s' ^ 2‖ ≤ 1 / 4 := by
      rw [scaleRoot_sq _ hs, norm_mul, norm_real, Real.norm_of_nonneg
        (hk 1 ⟨zero_le_one, le_rfl⟩ p hp).1.le]
      calc k 1 p * ‖1 - p.2 ^ 2‖ ≤ 1 / 4 / ‖1 - p.2 ^ 2‖ * ‖1 - p.2 ^ 2‖ :=
            mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (by linarith)) (norm_nonneg _)
        _ = 1 / 4 := div_mul_cancel₀ _ (hv p hp).ne'
    have hsig : 0 < σ * s'.re :=
      sign_scaleRoot ⟨(hk 1 ⟨zero_le_one, le_rfl⟩ p hp).1.le, (hk 1 ⟨zero_le_one, le_rfl⟩ p hp).2⟩
        hp.2.2
    have h2 : 1 < ‖s' + (σ : ℂ)‖ := by
      refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
      rw [add_re, ofReal_re]
      rcases hiσ with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [hfac] at h1
    rw [hnear]
    norm_num
    nlinarith [norm_nonneg (s' - (σ : ℂ)), mul_le_mul_of_nonneg_left h2.le (norm_nonneg
      (s' - (σ : ℂ)))]
  · intro t ht p hp hn
    rw [hnear] at hn
    norm_num at hn
    have h1 : ‖p.2 - (σ : ℂ)‖ < 1 / 30 := by nlinarith [norm_nonneg (p.2 - (σ : ℂ))]
    have h2 : ‖p.2 + (σ : ℂ)‖ ≤ 3 := by
      have := norm_add_le (p.2 - (σ : ℂ)) (2 * (σ : ℂ))
      rw [show p.2 - (σ : ℂ) + 2 * (σ : ℂ) = p.2 + (σ : ℂ) by ring, norm_mul, norm_real,
        RCLike.norm_ofNat, Real.norm_eq_abs,
        show |σ| = 1 by rcases hiσ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num] at this
      linarith
    have h3 : ‖1 - p.2 ^ 2‖ ≤ 1 / 4 := by
      rw [hfac]
      nlinarith [norm_nonneg (p.2 - (σ : ℂ)), norm_nonneg (p.2 + (σ : ℂ))]
    have : k t p = 1 := by
      refine min_eq_left ?_
      have := (one_le_div (hv p hp)).2 h3
      nlinarith [ht.1]
    show scaleRoot (k t p) p.2 = p.2
    rw [this, scaleRoot_one]

/-- **The piece below.** -/
theorem exists_homotopyEquiv_lowerPiece (hε : 0 < ε) (hε' : ε ≤ 1 / 1000)
    (hg : IsSaddleProfile (Sweep.profile ε)) :
    IsOpen (B.pieceSet 0 (lowerOff ε)) ∧
    ∃ E : ContinuousMap.HomotopyEquiv Circle (B.pieceSet 0 (lowerOff ε)),
      ∀ c, (E c : M) = B.openTorus 0 (0, c) := by
  have hA := (isOpen_regions ε 1).2
  have hAd : lowerOff ε ⊆ univ ×ˢ coordDomain := fun p hp => ⟨mem_univ _, hp.2.1⟩
  have hend : ∀ z, endDistSq 0 z = ‖z‖ ^ 2 := fun z => by simp [endDistSq]
  have hnear : ∀ {E : ℝ} (z : ℂ), nearEnd 0 E z ↔ 16 * (1 + E) / (1 + 7 * E) < ‖z‖ ^ 2 :=
    fun z => by rw [nearEnd, if_pos rfl, hend]
  have htube : ∀ p : Circle × ℂ, p.2 ∈ coordDomain →
      nearEnd 0 (1 / 8) (Sweep.saddlePoint p.2) → p ∈ lowerOff ε := by
    intro p hp hn
    rw [hnear] at hn
    norm_num at hn
    have h3 : 3 ≤ ‖Sweep.saddlePoint p.2‖ := by nlinarith [norm_nonneg (Sweep.saddlePoint p.2)]
    refine ⟨(B.height_sidePoint_iff hε hε' hp).2.1 (lt_of_eq_of_lt (B.height_pants ε _ hp)
      ((Sweep.height_off_middle (ε := ε) (φ := arg (p.1 : ℂ)) hp).2 h3)), hp, ?_⟩
    by_cases him : p.2.im = 0
    · right
      have hs : ‖p.2‖ = |p.2.re| := (Complex.abs_re_eq_norm.2 him).symm
      have := norm_saddlePoint_le p.2
      linarith
    · exact Or.inl him
  let k : ℝ → Circle × ℂ → ℝ := fun t p => max 1 ((1 - t) + t * (88 / ‖1 - p.2 ^ 2‖))
  have hv : ∀ p ∈ lowerOff ε, 0 < ‖1 - p.2 ^ 2‖ := fun p hp =>
    norm_pos_iff.2 (mem_coordDomain_iff.1 hp.2.1).1
  have hs0 : ∀ p ∈ lowerOff ε, p.2 ≠ 0 := fun p hp e => by
    rcases hp.2.2 with h | h <;> simp [e] at h
    norm_num at h
  have hoff : ∀ t, ∀ p ∈ lowerOff ε,
      (k t p : ℂ) + (1 - k t p) / p.2 ^ 2 ∈ slitPlane := fun t p hp =>
    add_div_sq_mem_slitPlane (zero_le_one.trans (le_max_left _ _)) (hs0 p hp)
      (Or.inr ⟨le_max_left _ _, hp.2.2⟩)
  refine ⟨(B.isOpen_pieceSet hA hAd (by norm_num) htube).1,
    B.exists_homotopyEquiv_pieceSet hA hAd (S := fun t p => scaleRoot (k t p) p.2) ?_ ?_ ?_ ?_ ?_
      htube⟩
  · rintro ⟨t, p⟩ ⟨ht, hp⟩
    refine ContinuousAt.comp_continuousWithinAt (g := fun q : ℝ × ℂ => scaleRoot q.1 q.2)
      (continuousAt_scaleRoot (hs0 p hp) (hoff t p hp))
      (f := fun y : ℝ × (Circle × ℂ) => (k y.1 y.2, y.2.2)) ?_
    refine ContinuousAt.continuousWithinAt ?_
    have := (hv p hp).ne'
    fun_prop (disch := assumption)
  · intro p hp
    show scaleRoot (k 0 p) p.2 = p.2
    simp [k, scaleRoot_one]
  · intro t ht p hp
    set s' := scaleRoot (k t p) p.2 with hs'
    have hk1 : 1 ≤ k t p := le_max_left _ _
    have hsq := scaleRoot_sq (k t p) (hs0 p hp)
    rw [← hs'] at hsq
    refine ⟨hg.mem_lowerRegion_of_scale hp.1 hk1 hsq, mem_coordDomain_iff.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hsq]
      exact mul_ne_zero (ofReal_ne_zero.2 (by linarith)) (norm_pos_iff.1 (hv p hp))
    · rcases le_or_gt 88 ‖1 - p.2 ^ 2‖ with h88 | h88
      · have : k t p = 1 := max_eq_left (by
          have := (div_le_one (hv p hp)).2 h88
          nlinarith [ht.1])
        rw [hs', this, scaleRoot_one]
        exact (mem_coordDomain_iff.1 hp.2.1).2
      · have h1 : ‖1 - s' ^ 2‖ ≤ 88 := by
          rw [hsq, norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
          have hd := div_mul_cancel₀ (88 : ℝ) (hv p hp).ne'
          rw [max_mul_of_nonneg _ _ (hv p hp).le, one_mul]
          refine max_le h88.le ?_
          rw [add_mul, mul_assoc, hd]
          nlinarith [ht.1, ht.2]
        have h2 : ‖s'‖ ^ 2 ≤ 89 := by
          rw [← norm_pow]
          have := norm_sub_le (1 : ℂ) (1 - s' ^ 2)
          rw [sub_sub_cancel, norm_one] at this
          linarith
        have := norm_saddlePoint_le s'
        nlinarith [norm_nonneg s']
    · by_contra hc
      simp only [not_or, not_not, not_lt] at hc
      obtain ⟨him, hre⟩ := hc
      have hkp : (0 : ℝ) < k t p := by linarith
      have h1 := congrArg Complex.re hsq
      have h2 := congrArg Complex.im hsq
      simp [sq, him] at h1 h2
      have hreim : p.2.re * p.2.im = 0 := by linarith [h2.resolve_left hkp.ne']
      have hle : s'.re * s'.re ≤ 1 := by nlinarith [abs_mul_abs_self s'.re, abs_nonneg s'.re]
      have hu : 0 ≤ 1 - (p.2.re * p.2.re - p.2.im * p.2.im) ∧
          1 - (p.2.re * p.2.re - p.2.im * p.2.im) ≤ 1 := by
        constructor <;> nlinarith [mul_self_nonneg s'.re]
      have him0 : p.2.im = 0 := by
        rcases mul_eq_zero.1 hreim with h | h
        · rw [h] at hu; nlinarith [mul_self_nonneg p.2.im]
        · exact h
      rcases hp.2.2 with h | h
      · exact h him0
      · rw [him0] at hu; nlinarith [abs_mul_abs_self p.2.re]
  · intro p hp
    set s' := scaleRoot (k 1 p) p.2
    have h1 : 88 ≤ ‖1 - s' ^ 2‖ := by
      rw [scaleRoot_sq _ (hs0 p hp), norm_mul, norm_real,
        Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
      calc (88 : ℝ) = 88 / ‖1 - p.2 ^ 2‖ * ‖1 - p.2 ^ 2‖ :=
            (div_mul_cancel₀ _ (hv p hp).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _))
            (norm_nonneg _)
    have h2 : 87 ≤ ‖s'‖ ^ 2 := by
      have := norm_sub_le (1 : ℂ) (s' ^ 2)
      rw [norm_one, norm_pow] at this
      linarith
    have h3 : 3 / 8 * ‖s'‖ - 3 / 8 ≤ ‖Sweep.saddlePoint s'‖ := by
      have := norm_sub_norm_le (((3 / 8 : ℝ) : ℂ) * s') (-Sweep.saddle)
      rw [sub_neg_eq_add, norm_neg, norm_mul, norm_real, Sweep.saddle, norm_real,
        Real.norm_of_nonneg (by norm_num), add_comm] at this
      exact this
    rw [hnear]
    norm_num
    have h4 : 9 ≤ ‖s'‖ := by nlinarith [norm_nonneg s']
    nlinarith
  · intro t ht p hp hn
    rw [hnear] at hn
    norm_num at hn
    have h3 : 398 / 100 ≤ ‖Sweep.saddlePoint p.2‖ := by
      nlinarith [norm_nonneg (Sweep.saddlePoint p.2)]
    have h4 := norm_sub_norm_le (Sweep.saddlePoint p.2) Sweep.hole
    rw [Sweep.norm_hole] at h4
    have h5 := Sweep.norm_mul_saddlePoint p.2
    have : k t p = 1 := by
      refine max_eq_left ?_
      have h88 : 88 ≤ ‖1 - p.2 ^ 2‖ := by
        nlinarith [mul_le_mul h3 (show 323 / 100 ≤ ‖Sweep.saddlePoint p.2 - Sweep.hole‖ by linarith)
          (by norm_num) (norm_nonneg _)]
      have := (div_le_one (hv p hp)).2 h88
      nlinarith [ht.1]
    show scaleRoot (k t p) p.2 = p.2
    rw [this, scaleRoot_one]

end SeifertBlocks

end Manifold3
