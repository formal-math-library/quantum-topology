import Canon.Other.Proofs.Lemmas.Manifold.CupCube.TubeChain
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The cube of a class that lifts off a family of circles

Let `a` be a one-cocycle modulo two of an oriented 3-manifold that is, off the cores of disjoint
tubes, the reduction of an integral homomorphism `χ` of the fundamental group. Off the cores the
square `a ⌣ a` is then a coboundary, and the triple product is, modulo two, the sum over the tubes
of half the value of `χ` on the meridian times its value on the parallel of the core.

## Main results

* `Canon.IsCoverTubeFamily.evalChain_cube_eq_sum`
-/

noncomputable section

open Set Module
open scoped Topology Manifold

namespace Canon

open LinkHomology TubeChain GroupCocycle

variable {M : Type} [TopologicalSpace M]

/-- The Alexander–Whitney square of a one-cocycle is a cocycle. -/
theorem modTwoCoboundary_cupSquare {a : SingularSimplex M 1 → ZMod 2}
    (ha : modTwoCoboundary M 1 a = 0) :
    modTwoCoboundary M 2 (cupProductModTwo 0 a a 2) = 0 := funext fun τ => by
  have h1 := apply_edge_add ha (τ.face 3)
  have h2 := apply_edge_add ha (τ.face 0)
  simp only [modTwoCoboundary_apply, cupProductModTwo_one_one, SingularSimplex.edge_face,
    Nat.reduceAdd, Fin.sum_univ_four, Pi.zero_apply] at h1 h2 ⊢
  simp (config := { decide := true }) [Fin.succAbove] at h1 h2 ⊢
  generalize a (τ.edge 0 1) = u, a (τ.edge 1 2) = v, a (τ.edge 2 3) = w, a (τ.edge 0 2) = x,
    a (τ.edge 1 3) = y at h1 h2 ⊢
  revert u v w x y; decide

/-- The product of a coboundary and a cocycle is the coboundary of a product. -/
theorem frontBack_coboundary (G : SingularSimplex M 1 → ZMod 2) {a : SingularSimplex M 1 → ZMod 2}
    (ha : modTwoCoboundary M 1 a = 0) :
    frontBack (modTwoCoboundary M 1 G) a =
      modTwoCoboundary M 2 fun σ => G (σ.edge 0 1) * a (σ.edge 1 2) := funext fun τ => by
  have h2 := apply_edge_add ha (τ.face 0)
  have e : ∀ i j : Fin 3, (τ.triangle 0 1 2).edge i j = τ.edge (![0, 1, 2] i) (![0, 1, 2] j) :=
    fun i j => ContinuousMap.ext fun p => congrArg τ
      ((stdSimplex.map_comp_apply (S := ℝ) ![i, j] ![(0 : Fin 4), 1, 2] p).trans
        (congrArg (fun f => stdSimplex.map f p) (funext fun x => by fin_cases x <;> rfl)))
  simp only [frontBack, modTwoCoboundary_apply, Nat.reduceAdd, Fin.sum_univ_four,
    Fin.sum_univ_three,
    SingularSimplex.face_zero_eq_edge, SingularSimplex.face_one_eq_edge,
    SingularSimplex.face_two_eq_edge, e, SingularSimplex.edge_face] at h2 ⊢
  simp (config := { decide := true }) [Fin.succAbove] at h2 ⊢
  generalize G (τ.edge 0 1) = u, G (τ.edge 0 2) = v, G (τ.edge 1 2) = w, a (τ.edge 1 2) = x,
    a (τ.edge 2 3) = y, a (τ.edge 1 3) = z at h2 ⊢
  revert u v w x y z; decide

variable {ι : Type*} {g : ι → C(ℝ × ℂ, M)}

/-- A tube off the cores, in logarithmic coordinates across. -/
def IsCoverTubeFamily.logTube (hg : IsCoverTubeFamily g) (i : ι) : C(ℝ × ℂ, ↥(coverTubeCores g)ᶜ) :=
  ⟨fun p => ⟨g i (p.1, Complex.exp p.2), hg.notMem_coverTubeCores (Complex.exp_ne_zero _)⟩,
    ((g i).continuous.comp (by fun_prop)).subtype_mk _⟩

/-- The logarithmic tube is periodic in both directions. -/
theorem IsCoverTubeFamily.logTube_add (hg : IsCoverTubeFamily g) (i : ι) (p : ℝ × ℂ) :
    hg.logTube i (p + (1, 0)) = hg.logTube i p ∧
      hg.logTube i (p + (0, 2 * Real.pi * Complex.I)) = hg.logTube i p := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · show g i (p.1 + 1, Complex.exp (p.2 + 0)) = g i (p.1, Complex.exp p.2)
    rw [add_zero, hg.periodic]
  · show g i (p.1 + 0, Complex.exp (p.2 + 2 * Real.pi * Complex.I)) = g i (p.1, Complex.exp p.2)
    rw [add_zero, Complex.exp_periodic p.2]

/-- A segment from `1` to a number off the real line misses the closed negative axis. -/
theorem add_smul_mem_slitPlane {r : ℂ} (hr : r.im ≠ 0) (t : stdSimplex ℝ (Fin 2)) :
    (t 0 : ℂ) + (t 1 : ℂ) * r ∈ Complex.slitPlane := by
  rcases eq_or_ne (t 1) 0 with h | h
  · left
    have h0 : t 0 = 1 := by
      have := stdSimplex.sum_eq_one t
      rw [Fin.sum_univ_two, h, add_zero] at this
      exact this
    simp [h, h0]
  · right
    simp [h, hr]

/-- The three logarithms round the corners make one turn. -/
theorem log_corners :
    Complex.log (-1 + Complex.I) + Complex.log ((-1 + Complex.I) / 2) =
      Complex.log (-Complex.I) + 2 * Real.pi * Complex.I := by
  have h1 : (-1 + Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have h2 : (-1 + Complex.I) / 2 ≠ 0 := div_ne_zero h1 two_ne_zero
  have hexp : Complex.exp (Complex.log (-1 + Complex.I) + Complex.log ((-1 + Complex.I) / 2) -
      Complex.log (-Complex.I)) = 1 := by
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log h1, Complex.exp_log h2,
      Complex.exp_log (neg_ne_zero.2 Complex.I_ne_zero)]
    rw [div_eq_one_iff_eq (neg_ne_zero.2 Complex.I_ne_zero)]
    apply Complex.ext <;> simp <;> norm_num
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
  have him := congrArg Complex.im hn
  simp only [Complex.sub_im, Complex.add_im, Complex.log_im, Complex.arg_neg_I] at him
  simp at him
  have p1 : 0 < Complex.arg (-1 + Complex.I) :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by simp))
      fun h => absurd (Complex.arg_eq_zero_iff.1 h.symm).2 (by simp)
  have p2 : 0 < Complex.arg ((-1 + Complex.I) / 2) :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by simp))
      fun h => absurd (Complex.arg_eq_zero_iff.1 h.symm).2 (by simp)
  have q1 := Complex.arg_le_pi (-1 + Complex.I)
  have q2 := Complex.arg_le_pi ((-1 + Complex.I) / 2)
  have hπ := Real.pi_pos
  have l1 : (0 : ℝ) < n := by nlinarith
  have l2 : (n : ℝ) < 2 := by nlinarith
  have : n = 1 := by
    have : 0 < n := by exact_mod_cast l1
    have : n < 2 := by exact_mod_cast l2
    omega
  subst this
  push_cast at hn
  linear_combination hn

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : ManifoldOrientation (𝓡 3) M} {c : singularChains M 3}

/-- Modulo two and away from the cores a fundamental cycle is the sum of the chains round the
tubes. -/
theorem IsCoverTubeFamily.isNullAwayMod_two_sub_sum [Fintype ι] (hg : IsCoverTubeFamily g)
    (hc : IsFundamentalCycle o c) :
    IsNullAwayMod 2 (coverTubeCores g) (c - ∑ i, tubeChain (g i)) := by
  classical
  have hcomp : IsCompact (coverTubeCores g) := isCompact_iUnion fun i => by
    have hper : Function.Periodic (fun t : ℝ => g i (t, 0)) 1 := fun t => hg.periodic i t 0
    have hcore : Continuous fun t : ℝ => g i (t, 0) := by fun_prop
    rw [← hper.image_Icc one_pos 0, zero_add]
    exact isCompact_Icc.image hcore
  have hcyc : ∀ A, IsCycleAway A c := fun A => by
    rw [IsCycleAway, show (singularChainComplex M).d 3 (3 - 1) c = 0 from hc.isSingularCycle]
    exact zero_mem _
  have hz : IsCycleAway (coverTubeCores g) (c - ∑ i, tubeChain (g i)) := by
    rw [isCycleAway_succ, map_sub, map_sum]
    exact sub_mem (isCycleAway_succ.1 (hcyc _))
      (sum_mem fun i _ => isCycleAway_succ.1 (hg.isCycleAway_tubeChain i))
  refine hc.isNullAwayMod_two_of_forall hcomp hz fun x hx => ?_
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
  -- at every point of its core the chain of a tube is the fundamental cycle modulo two
  have hcore : ∀ s : ℝ, IsNullAwayMod 2 {g j (s, 0)} (c - tubeChain (g j)) := by
    have hmem : ∀ s : ℝ, g j (s, 0) ∈ coverTubeCores g := fun s => mem_iUnion.2 ⟨j, s, rfl⟩
    have hdi : ∀ s : ℝ, IsNullAwayMod 2 {g j (s, 0)} (tubeChain (g j)) ∨
        IsNullAwayMod 2 {g j (s, 0)} (c - tubeChain (g j)) := fun s =>
      (hc.isNullAwayMod_two_or
        ((hg.isCycleAway_tubeChain j).mono (singleton_subset_iff.2 (hmem s)))).imp id
        fun ⟨w, hw⟩ => ⟨-w, by
          rw [zsmul_neg, ← sub_eq_add_neg, show c - tubeChain (g j) - (2 : ℤ) • w =
            -(tubeChain (g j) - c + (2 : ℤ) • w) by abel]
          exact hw.neg⟩
    have hopen : ∀ z : singularChains M 3,
        IsOpen {s : ℝ | IsNullAwayMod 2 {g j (s, 0)} z} := fun z =>
      isOpen_iff_mem_nhds.2 fun s ⟨w, hw⟩ => by
        have hcont : ContinuousAt (fun u : ℝ => g j (u, 0)) s := by fun_prop
        exact Filter.mem_of_superset (hcont.preimage_mem_nhds hw.eventually_singleton)
          fun u hu => ⟨w, hu⟩
    have hdisj : ∀ s : ℝ, IsNullAwayMod 2 {g j (s, 0)} (tubeChain (g j)) →
        ¬IsNullAwayMod 2 {g j (s, 0)} (c - tubeChain (g j)) := fun s ⟨u, hu⟩ ⟨v, hv⟩ =>
      hc.not_isNullAwayMod_two _ ⟨u + v, by
        convert hu.add hv using 1
        rw [zsmul_add]; abel⟩
    let S := {s : ℝ | IsNullAwayMod 2 {g j (s, 0)} (c - tubeChain (g j))}
    have hS : IsClopen S := by
      refine ⟨isOpen_compl_iff.1 ?_, hopen _⟩
      convert hopen (tubeChain (g j)) using 1
      ext s
      exact ⟨fun h => (hdi s).resolve_right h, fun h => hdisj s h⟩
    intro s
    exact eq_univ_iff_forall.1 (hS.eq_univ ⟨1 / 12,
      (hdi _).resolve_left (hg.not_isNullAwayMod_two_tubeChain j)⟩) s
  obtain ⟨w, hw⟩ := hcore t
  refine ⟨w, ?_⟩
  have hothers : ∀ i ≠ j, tubeChain (g i) ∈ chainsWithin {g j (t, 0)}ᶜ 3 := fun i hi => by
    have : ∀ s k, (prismPiece (g i) s k).toChain ∈ chainsWithin {g j (t, 0)}ᶜ 3 := fun s k =>
      toChain_mem_chainsOf (by
        rintro _ ⟨u, rfl⟩ e
        exact hi (hg.eq_imp _ _ _ _ e).1)
    exact add_mem (add_mem (sub_mem (this _ _) (this _ _)) (this _ _))
      (add_mem (sub_mem (this _ _) (this _ _)) (this _ _))
  have hrest : (∑ i, tubeChain (g i)) - tubeChain (g j) ∈ chainsWithin {g j (t, 0)}ᶜ 3 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
    exact sum_mem fun i hi => hothers i (Finset.ne_of_mem_erase hi)
  convert hw.sub (isNullAway_of_mem hrest) using 1
  abel

variable [Fintype ι] [PathConnectedSpace ↥(coverTubeCores g)ᶜ]

/-- For a cocycle that lifts, off the cores of a family of tubes, to an integral homomorphism `χ`,
the cube is the sum over the tubes of half the meridian value times the parallel value. -/
theorem IsCoverTubeFamily.evalChain_cube_eq_sum (hg : IsCoverTubeFamily g)
    (hc : IsFundamentalCycle o c)
    {a : SingularSimplex M 1 → ZMod 2} (ha : modTwoCoboundary M 1 a = 0)
    (x₀ : ↥(coverTubeCores g)ᶜ)
    (χ : FundamentalGroup ↥(coverTubeCores g)ᶜ x₀ →* Multiplicative ℤ)
    (hχ : ∀ l : Path x₀ x₀, a (Hurewicz.pathSimplex (l.map continuous_subtype_val)) =
      (((χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd : ℤ) : ZMod 2)) :
    evalChain (cupProductModTwo 0 (cupProductModTwo 0 a a 2) a 3) c =
      ∑ i, (((χ (loopAlong x₀ (hg.logTube i) 0 (0, 2 * Real.pi * Complex.I))).toAdd / 2 : ℤ) :
          ZMod 2) *
        (((χ (loopAlong x₀ (hg.logTube i) 0 (1, 0))).toAdd : ℤ) : ZMod 2) := by
  classical
  let incl : C(↥(coverTubeCores g)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let aE : SingularSimplex ↥(coverTubeCores g)ᶜ 1 → ZMod 2 := fun τ => a (incl.comp τ)
  have haE : modTwoCoboundary ↥(coverTubeCores g)ᶜ 1 aE = 0 := funext fun σ => by
    have h := congrFun ha (incl.comp σ)
    rw [modTwoCoboundary_apply] at h ⊢
    exact h
  obtain ⟨A, hA, hAform⟩ := exists_loopHom x₀ haE
  have hAχ : ∀ γ, (A γ).toAdd = (((χ γ).toAdd : ℤ) : ZMod 2) := fun γ => by
    induction γ using Quotient.inductionOn with | _ l
    exact (hA l).trans ((congrArg a (ContinuousMap.ext fun _ => rfl)).trans (hχ l))
  -- the values of the integral lift on simplices off the cores
  let hh : ↥(coverTubeCores g)ᶜ → ZMod 2 := fun x => aE (Hurewicz.pathSimplex (basePath x₀ x))
  let W : SingularSimplex ↥(coverTubeCores g)ᶜ 1 → ℤ := fun τ =>
    (χ (loopAlong x₀ τ (simplexVertex 0) (simplexVertex 1))).toAdd +
      ((hh (τ (simplexVertex 1))).val : ℤ) - ((hh (τ (simplexVertex 0))).val : ℤ)
  have hW : ∀ τ, ((W τ : ℤ) : ZMod 2) = aE τ := fun τ => by
    rw [hAform τ, hAχ]
    simp only [W, Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, hh]
    rw [CharTwo.sub_eq_add]
    ring
  let G : SingularSimplex M 1 → ZMod 2 := fun σ =>
    if h : range σ ⊆ (coverTubeCores g)ᶜ then
      (((((a σ).val : ℤ) - W ⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩) / 2 : ℤ) :
        ZMod 2)
    else 0
  let h : SingularSimplex M 2 → ZMod 2 := cupProductModTwo 0 a a 2 + modTwoCoboundary M 1 G
  have hh' : modTwoCoboundary M 2 h = 0 := by
    rw [map_add, modTwoCoboundary_cupSquare ha, zero_add]
    refine funext fun τ => ?_
    rw [← evalChain_toChain (modTwoCoboundary M 2 (modTwoCoboundary M 1 G)) τ,
      evalChain_modTwoCoboundary, evalChain_modTwoCoboundary, singularBoundary_boundary, map_zero]
    rfl
  -- the square near the cores, from the edges
  have hval : ∀ (σ : SingularSimplex M 2) (τ₀ τ₁ τ₂ : SingularSimplex ↥(coverTubeCores g)ᶜ 1),
      incl.comp τ₂ = σ.edge 0 1 → incl.comp τ₀ = σ.edge 1 2 → incl.comp τ₁ = σ.edge 0 2 →
      h σ = (((W τ₂ + W τ₀ - W τ₁) / 2 : ℤ) : ZMod 2) := by
    intro σ τ₀ τ₁ τ₂ e2 e0 e1
    have hG : ∀ (τ : SingularSimplex ↥(coverTubeCores g)ᶜ 1) (ρ : SingularSimplex M 1),
        incl.comp τ = ρ → ∃ q : ℤ, G ρ = (q : ZMod 2) ∧ ((a ρ).val : ℤ) = W τ + 2 * q := by
      rintro τ ρ rfl
      have hr : range (incl.comp τ) ⊆ (coverTubeCores g)ᶜ := by rintro _ ⟨t, rfl⟩; exact (τ t).2
      obtain ⟨q, hq⟩ : (2 : ℤ) ∣ ((a (incl.comp τ)).val : ℤ) - W τ :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by
          rw [Int.cast_sub, hW, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self])
      refine ⟨q, ?_, by omega⟩
      simp only [G, dif_pos hr]
      exact congrArg _ (show (_ - W τ) / 2 = q by omega)
    obtain ⟨q2, g2, a2⟩ := hG τ₂ _ e2
    obtain ⟨q0, g0, a0⟩ := hG τ₀ _ e0
    obtain ⟨q1, g1, a1⟩ := hG τ₁ _ e1
    have hsum := apply_edge_add ha σ
    simp only [h, Pi.add_apply, cupProductModTwo_one_one, modTwoCoboundary_apply,
      Nat.reduceAdd, Fin.sum_univ_three, σ.face_zero_eq_edge, σ.face_one_eq_edge,
      σ.face_two_eq_edge, g0, g1, g2]
    rw [hsum] at a1
    have hint : (((a (σ.edge 0 1)).val : ℤ) + ((a (σ.edge 1 2)).val : ℤ)) -
        ((a (σ.edge 0 1) + a (σ.edge 1 2)).val : ℤ) =
          2 * ((a (σ.edge 0 1) * a (σ.edge 1 2)).val : ℤ) := by
      generalize a (σ.edge 0 1) = u, a (σ.edge 1 2) = v
      revert u v; decide
    rw [show (W τ₂ + W τ₀ - W τ₁) / 2 =
      ((a (σ.edge 0 1) * a (σ.edge 1 2)).val : ℤ) - q2 - q0 + q1 by omega]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val,
      CharTwo.sub_eq_add]
    ring
  have hoff : ∀ σ : SingularSimplex M 2, range σ ⊆ (coverTubeCores g)ᶜ → h σ = 0 := by
    intro σ hσ
    let τ : SingularSimplex ↥(coverTubeCores g)ᶜ 2 :=
      ⟨fun t => ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
    rw [hval σ (τ.edge 1 2) (τ.edge 0 2) (τ.edge 0 1) rfl rfl rfl]
    have hv : ∀ (i j : Fin 3) (k : Fin 2),
        (⟨stdSimplex.map ![i, j], stdSimplex.continuous_map _⟩ :
          C(stdSimplex ℝ (Fin 2), stdSimplex ℝ (Fin 3))) (simplexVertex k) =
          simplexVertex (![i, j] k) := fun i j k => stdSimplex.map_vertex _ _
    simp only [W, SingularSimplex.edge, loopAlong_comp, ContinuousMap.comp_apply, hv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← loopAlong_mul x₀ τ (simplexVertex 0) (simplexVertex 1) (simplexVertex 2), map_mul,
      toAdd_mul]
    ring_nf
    norm_num
  have hfb : cupProductModTwo 0 (cupProductModTwo 0 a a 2) a 3 =
      frontBack h a + modTwoCoboundary M 2 fun σ => G (σ.edge 0 1) * a (σ.edge 1 2) := by
    rw [cupProductModTwo_eq_frontBack, ← frontBack_coboundary G ha]
    funext σ
    simp only [h, frontBack, Pi.add_apply]
    generalize cupProductModTwo 0 a a 2 (σ.triangle 0 1 2) = u,
      modTwoCoboundary M 1 G (σ.triangle 0 1 2) = v, a (σ.edge 2 3) = w
    revert u v w; decide
  have hev : evalChain (cupProductModTwo 0 (cupProductModTwo 0 a a 2) a 3) c =
      evalChain (frontBack h a) c := by
    rw [hfb, show evalChain (frontBack h a +
        modTwoCoboundary M 2 fun σ => G (σ.edge 0 1) * a (σ.edge 1 2)) c =
      evalChain (frontBack h a) c +
        evalChain (modTwoCoboundary M 2 fun σ => G (σ.edge 0 1) * a (σ.edge 1 2)) c from
      DFunLike.congr_fun (singularChains_addHom_ext (g := evalChain (frontBack h a) +
        evalChain (modTwoCoboundary M 2 fun σ => G (σ.edge 0 1) * a (σ.edge 1 2)))
          fun σ => by simp) c,
      evalChain_modTwoCoboundary, show singularBoundary M 2 c = 0 from hc.isSingularCycle,
      map_zero, add_zero]
  have hsplit := evalChain_eq_zero_of_isNullAwayMod (evalChain_frontBack_boundary hh' ha)
    (fun σ hσ => mul_eq_zero_of_left (hoff (σ.triangle 0 1 2) (by
      rintro _ ⟨t, rfl⟩; exact hσ ⟨_, rfl⟩)) _)
    (hg.isNullAwayMod_two_sub_sum hc)
  rw [hev, ← sub_add_cancel c (∑ i, tubeChain (g i)), map_add, hsplit, zero_add, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- the additive function of two points of the logarithmic tube
  let F : ℝ × ℂ → ℝ × ℂ → ℤ := fun u v => (χ (loopAlong x₀ (hg.logTube i) u v)).toAdd
  have Fadd : ∀ u v w, F u v + F v w = F u w := fun u v w => by
    show _ = (χ (loopAlong x₀ (hg.logTube i) u w)).toAdd
    rw [← loopAlong_mul x₀ (hg.logTube i) u v w, map_mul, toAdd_mul, add_comm]
  have Fper : ∀ p : ℝ × ℂ, (∀ q, hg.logTube i (q + p) = hg.logTube i q) →
      ∀ u, F u (u + p) = F 0 p := fun p hp u => by
    have ht : F (0 + p) (u + p) = F 0 u := by
      show (χ _).toAdd = (χ _).toAdd
      let T : C(ℝ × ℂ, ℝ × ℂ) := ⟨fun q => q + p, by fun_prop⟩
      rw [show loopAlong x₀ (hg.logTube i) (0 + p) (u + p) =
          loopAlong x₀ ((hg.logTube i).comp T) 0 u from (loopAlong_comp x₀ _ T 0 u).symm,
        show (hg.logTube i).comp T = hg.logTube i from ContinuousMap.ext hp]
    rw [zero_add] at ht
    linarith [Fadd 0 u (u + p), Fadd 0 p (u + p)]
  have hone : ∀ q, hg.logTube i (q + (1, 0)) = hg.logTube i q := fun q => (hg.logTube_add i q).1
  have hturn : ∀ q, hg.logTube i (q + (0, 2 * Real.pi * Complex.I)) = hg.logTube i q :=
    fun q => (hg.logTube_add i q).2
  -- the value of the square on a triangle round the core
  have hdisc : ∀ s : ℝ, h (disc (g i) s) =
      ((F 0 (0, 2 * Real.pi * Complex.I) / 2 : ℤ) : ZMod 2) := by
    intro s
    let L : ℂ → ∀ r : ℂ, r.im ≠ 0 → C(stdSimplex ℝ (Fin 2), ℝ × ℂ) := fun l r hr =>
      ⟨fun t => (s, l + Complex.log ((t 0 : ℂ) + (t 1 : ℂ) * r)),
        Continuous.prodMk continuous_const (continuous_const.add (Continuous.clog (by
          have : ∀ k, Continuous fun t : stdSimplex ℝ (Fin 2) => t k := fun k =>
            (continuous_apply k).comp continuous_subtype_val
          exact (Complex.continuous_ofReal.comp (this 0)).add
            ((Complex.continuous_ofReal.comp (this 1)).mul continuous_const)) fun t =>
              add_smul_mem_slitPlane hr t))⟩
    set l₀ := Complex.log Complex.I
    set l₁ := Complex.log (-1 + Complex.I)
    set l₂ := Complex.log ((-1 + Complex.I) / 2)
    have hI : Complex.exp l₀ = Complex.I := Complex.exp_log Complex.I_ne_zero
    have hI₁ : Complex.exp (l₀ + l₁) = -1 - Complex.I := by
      rw [Complex.exp_add, hI, Complex.exp_log fun h => by simpa using congrArg Complex.im h]
      apply Complex.ext <;> simp
    have hL : ∀ (l r : ℂ) (hr : r.im ≠ 0) (j k : Fin 3), Complex.exp l = corner j →
        corner j * r = corner k →
        incl.comp ((hg.logTube i).comp (L l r hr)) = (disc (g i) s).edge j k := by
      intro l r hr j k hl hjk
      refine ContinuousMap.ext fun t => ?_
      show g i (s, Complex.exp (l + Complex.log _)) = g i (straightSimplex _ _)
      rw [Complex.exp_add, Complex.exp_log
        (Complex.slitPlane_ne_zero (add_smul_mem_slitPlane hr t)), hl]
      refine congrArg (g i) ?_
      have e : straightSimplex (fun q : Fin 3 => (s, corner q))
          (stdSimplex.map ![j, k] t) =
          straightSimplex ((fun q : Fin 3 => (s, corner q)) ∘ ![j, k]) t :=
        (straightSimplex_comp _ _ t).symm
      rw [show (⟨stdSimplex.map ![j, k], stdSimplex.continuous_map _⟩ :
        C(stdSimplex ℝ (Fin 2), stdSimplex ℝ (Fin 3))) t = stdSimplex.map ![j, k] t from rfl, e,
        straightSimplex_apply]
      have hsum : t 0 + t 1 = 1 := by
        rw [← Fin.sum_univ_two (f := fun q => t q)]; exact stdSimplex.sum_eq_one t
      refine Prod.ext ?_ ?_
      · simp [Fin.sum_univ_two, ← add_mul, hsum]
      · simp [Fin.sum_univ_two, ← hjk]
        ring
    have h01 := hL l₀ (-1 + Complex.I) (by simp) 0 1 hI (by
      apply Complex.ext <;> simp [corner])
    have h12 := hL (l₀ + l₁) ((-1 + Complex.I) / 2) (by simp) 1 2 hI₁ (by
      apply Complex.ext <;> simp [corner] <;> norm_num)
    have h02 := hL l₀ (-Complex.I) (by simp) 0 2 hI (by
      apply Complex.ext <;> simp [corner])
    rw [hval _ _ _ _ h01 h12 h02]
    have hW' : ∀ l r (hr : r.im ≠ 0), W ((hg.logTube i).comp (L l r hr)) =
        F (s, l) (s, l + Complex.log r) + ((hh (hg.logTube i (s, l + Complex.log r))).val : ℤ) -
          ((hh (hg.logTube i (s, l))).val : ℤ) := by
      intro l r hr
      have v0 : L l r hr (simplexVertex 0) = (s, l) := by
        simp [L, simplexVertex, stdSimplex.vertex]
      have v1 : L l r hr (simplexVertex 1) = (s, l + Complex.log r) := by
        simp [L, simplexVertex, stdSimplex.vertex]
      simp only [W, loopAlong_comp, ContinuousMap.comp_apply, v0, v1]
      rfl
    rw [hW', hW', hW']
    have hlast : l₀ + l₁ + l₂ = (l₀ + Complex.log (-Complex.I)) + 2 * Real.pi * Complex.I := by
      linear_combination log_corners
    have hp : ((s, l₀ + l₁ + l₂) : ℝ × ℂ) =
        (s, l₀ + Complex.log (-Complex.I)) + (0, 2 * Real.pi * Complex.I) :=
      Prod.ext (add_zero s).symm hlast
    rw [hp, hturn, ← Fper _ hturn (s, l₀ + Complex.log (-Complex.I))]
    refine congrArg (fun q : ℤ => ((q / 2 : ℤ) : ZMod 2)) ?_
    linarith [Fadd (s, l₀) (s, l₀ + l₁) ((s, l₀ + Complex.log (-Complex.I)) +
        (0, 2 * Real.pi * Complex.I)),
      Fadd (s, l₀) (s, l₀ + Complex.log (-Complex.I))
        ((s, l₀ + Complex.log (-Complex.I)) + (0, 2 * Real.pi * Complex.I))]
    all_goals simp
  -- the value of the cocycle on half a turn of the parallel
  have hedge : ∀ s : ℝ, a ((prismPiece (g i) s 2).edge 2 3) =
      ((F (s, 0) (s + 1 / 2, 0) : ℤ) : ZMod 2) +
        (hh (hg.logTube i (s, 0)) + hh (hg.logTube i (s + 1 / 2, 0))) := by
    intro s
    let S : C(stdSimplex ℝ (Fin 2), ℝ × ℂ) := ⟨fun t => (s + t 1 * (1 / 2), 0),
      Continuous.prodMk (continuous_const.add
        (((continuous_apply 1).comp continuous_subtype_val).mul continuous_const)) continuous_const⟩
    have e : incl.comp ((hg.logTube i).comp S) = (prismPiece (g i) s 2).edge 2 3 := by
      refine ContinuousMap.ext fun t => ?_
      show g i (s + t 1 * (1 / 2), Complex.exp 0) = g i (straightSimplex _ (stdSimplex.map _ t))
      rw [← straightSimplex_comp, straightSimplex_apply, Complex.exp_zero]
      have hsum : t 0 + t 1 = 1 := by
        rw [← Fin.sum_univ_two (f := fun q => t q)]; exact stdSimplex.sum_eq_one t
      refine congrArg (g i) (Prod.ext ?_ ?_)
      · simp [Fin.sum_univ_two, vertices]
        linear_combination (-s) * hsum
      · simp [Fin.sum_univ_two, vertices, corner, ← Complex.ofReal_add, hsum]
    rw [← e]
    show aE ((hg.logTube i).comp S) = _
    rw [hAform, hAχ, loopAlong_comp]
    have v0 : S (simplexVertex 0) = (s, 0) := by simp [S, simplexVertex, stdSimplex.vertex]
    have v1 : S (simplexVertex 1) = (s + 1 / 2, 0) := by
      simp [S, simplexVertex, stdSimplex.vertex]
    show _ + (hh (hg.logTube i (S (simplexVertex 0))) +
      hh (hg.logTube i (S (simplexVertex 1)))) = _
    rw [v0, v1]
  have hfront : ∀ (s : ℝ) (k : Fin 3), k ≠ 2 →
      h ((prismPiece (g i) s k).triangle 0 1 2) = 0 := fun s k hk => hoff _ (by
    rintro _ ⟨t, rfl⟩
    show g i (straightSimplex (vertices s k) (stdSimplex.map _ t)) ∉ coverTubeCores g
    rw [← straightSimplex_comp]
    refine hg.notMem_coverTubeCores (straightSimplex_snd_ne_zero 0 1 (fun q => ?_) t)
    fin_cases k <;> fin_cases q <;> simp [vertices] at hk ⊢)
  have hbottom : ∀ s : ℝ, (prismPiece (g i) s 2).triangle 0 1 2 = disc (g i) s := fun s =>
    ContinuousMap.ext fun t => congrArg (g i) ((straightSimplex_comp _ _ t).symm.trans
      (DFunLike.congr_fun (congrArg straightSimplex (funext fun q => by fin_cases q <;> rfl)) t))
  simp only [tubeChain, prism, map_add, map_sub, evalChain_toChain, frontBack,
    hfront _ 0 (by decide), hfront _ 1 (by decide), zero_mul, sub_zero, zero_add, hbottom, hdisc,
    hedge]
  rw [← mul_add]
  refine congrArg _ ?_
  rw [show ((1 : ℝ) / 2 + 1 / 2, (0 : ℂ)) = (0, 0) + (1, 0) by norm_num, hone]
  show _ = ((F 0 (1, 0) : ℤ) : ZMod 2)
  rw [← Fper _ hone (0, 0), ← Fadd (0, 0) (1 / 2, 0) ((0, 0) + (1, 0)), Int.cast_add]
  generalize ((F (0, 0) (1 / 2, 0) : ℤ) : ZMod 2) = u, hh (hg.logTube i (1 / 2, 0)) = v,
    hh (hg.logTube i (0, 0)) = w, ((F (1 / 2, 0) ((0, 0) + (1, 0)) : ℤ) : ZMod 2) = z
  revert u v w z; decide

end Canon

end
