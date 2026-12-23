import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.HandleLinking
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TorusCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TurnDisc
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ClosedCochainLoops
import Mathlib.Analysis.Convex.PathConnected

/-!
# Closed one-cochains of regions in pairs of complex numbers

A closed real one-cochain that is zero on the loops at a point of a path connected space is the
coboundary of a function of points. Hence, on the pairs `(a, z)` with `a` in a convex set and `z`
outside a disc, it is up to such a coboundary a multiple of the turns of `z`; with `a` in an open
annulus it is a combination of the turns of `a` and of `z`.

## Main results

* `Canon.IsClosedOn.exists_eq_vertex_sub`
* `Canon.exists_eq_turns_snd_of_isClosedOn`, `Canon.exists_eq_turns_fst_of_isClosedOn`
* `Canon.exists_eq_turns_annulus_of_isClosedOn`
-/

noncomputable section

open Set Function
open scoped Real

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

namespace IsClosedOn

/-- A cochain closed on a set pulls back to a closed cochain along a map into the set. -/
theorem comp_of_range_subset {u : SingularSimplex X (n + 1) → ℝ} {O : Set X} (hu : IsClosedOn u O)
    (g : C(Y, X)) (hg : range g ⊆ O) : IsClosedOn (fun e => u (g.comp e)) univ := fun c hc => by
  have hc' : pushChain g (n + 2) c ∈ chainsWithin O (n + 2) := by
    refine map_mem_of_mem_chainsOf _ (fun σ _ => ?_) hc
    rw [pushChain_toChain]
    exact toChain_mem_chainsOf ((range_comp_subset_range σ g).trans hg)
  have h := hu _ hc'
  rw [← pushChain_singularBoundary] at h
  exact (DFunLike.congr_fun (singularChains_addHom_ext (f := evalChain fun e => u (g.comp e))
    (g := (evalChain u).comp (pushChain g (n + 1))) fun σ => by simp) _).trans h

/-- A closed cochain changes its sign on a reversed path. -/
theorem apply_symm {u : SingularSimplex X 1 → ℝ} (hu : IsClosedOn u univ) {a b : X}
    (p : Path a b) :
    u (Hurewicz.pathSimplex p.symm) = -u (Hurewicz.pathSimplex p) := by
  have h := hu.apply_trans p p.symm
  rw [← hu.apply_homotopic ⟨Path.Homotopy.reflTransSymm p⟩, hu.apply_refl] at h
  linarith

/-- A closed cochain that is zero on the loops at a point is the coboundary of a function. -/
theorem exists_eq_vertex_sub [PathConnectedSpace X] {u : SingularSimplex X 1 → ℝ}
    (hu : IsClosedOn u univ) (x : X)
    (h : ∀ p : Path x x, u (Hurewicz.pathSimplex p) = 0) :
    ∃ k : X → ℝ, ∀ e, u e = k (e (simplexVertex 1)) - k (e (simplexVertex 0)) := by
  refine ⟨fun y => u (Hurewicz.pathSimplex (PathConnectedSpace.somePath x y)), fun e => ?_⟩
  let p : Path (e (simplexVertex 0)) (e (simplexVertex 1)) :=
    { toFun := fun t => e (stdSimplexHomeomorphUnitInterval.symm t)
      continuous_toFun := e.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
      source' := congrArg e (Subtype.ext (funext fun i => by
        fin_cases i <;> simp [simplexVertex]))
      target' := congrArg e (Subtype.ext (funext fun i => by
        fin_cases i <;> simp [simplexVertex])) }
  have hp : Hurewicz.pathSimplex p = e := ContinuousMap.ext fun s => congrArg e
    (stdSimplexHomeomorphUnitInterval.injective (by simp [Subtype.ext_iff]))
  have h0 := h (((PathConnectedSpace.somePath x (e (simplexVertex 0))).trans p).trans
    (PathConnectedSpace.somePath x (e (simplexVertex 1))).symm)
  rw [hu.apply_trans, hu.apply_trans, hu.apply_symm, hp] at h0
  linarith

end IsClosedOn

/-- The pairs of nonzero numbers are path connected. -/
theorem isPathConnected_nonzeroPairs : IsPathConnected nonzeroPairs := by
  have h : range (fun x : ℂ × ℂ => (Complex.exp x.1, Complex.exp x.2)) = nonzeroPairs := by
    ext p
    refine ⟨?_, fun hp => ⟨(Complex.log p.1, Complex.log p.2), Prod.ext
      (Complex.exp_log hp.1) (Complex.exp_log hp.2)⟩⟩
    rintro ⟨x, rfl⟩
    exact ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _⟩
  exact h ▸ isPathConnected_range (by fun_prop)

/-- On a set with maps to and from the pairs of nonzero numbers whose composite fixes a point and
is homotopic to the identity on the loops there, a closed cochain is a combination of the turns. -/
private theorem exists_eq_turns_of_retraction {O : Set (ℂ × ℂ)}
    {u : SingularSimplex (ℂ × ℂ) 1 → ℝ} (hu : IsClosedOn u O) (f : C(nonzeroPairs, ↥O))
    (g : C(↥O, nonzeroPairs)) {x : ↥O} (hx : f (g x) = x)
    (hj : ∀ y : ↥O, Joined (f (g y)) y)
    (hloop : ∀ p : Path x x, ((p.map (f.comp g).continuous).cast hx.symm hx.symm).Homotopic p) :
    ∃ (A B : ℝ) (k : ℂ × ℂ → ℝ), ∀ e : SingularSimplex ↥O 1,
      u (((ContinuousMap.id _).restrict O).comp e) =
        A * planeTurns ⟨fun p : nonzeroPairs => p.1.1, by fun_prop⟩ (g.comp e) +
        B * planeTurns ⟨fun p : nonzeroPairs => p.1.2, by fun_prop⟩ (g.comp e) +
          (k (e (simplexVertex 1)) - k (e (simplexVertex 0))) := by
  classical
  set J : C(↥O, ℂ × ℂ) := (ContinuousMap.id _).restrict O
  have hv : IsClosedOn (fun e => u (J.comp e)) univ :=
    hu.comp_of_range_subset J (by rintro _ ⟨y, rfl⟩; exact y.2)
  obtain ⟨A, B, k, hk⟩ := exists_eq_turns_of_isClosedOn
    (hu.comp_of_range_subset (J.comp f) (by rintro _ ⟨y, rfl⟩; exact (f y).2))
  have : PathConnectedSpace ↥O := by
    have : PathConnectedSpace nonzeroPairs :=
      isPathConnected_iff_pathConnectedSpace.1 isPathConnected_nonzeroPairs
    refine ⟨⟨x⟩, fun y z => (hj y).symm.trans (Joined.trans ?_ (hj z))⟩
    exact ⟨(PathConnectedSpace.somePath (g y) (g z)).map f.continuous⟩
  let w : SingularSimplex ↥O 1 → ℝ := fun e =>
    u (J.comp e) - u ((J.comp (f.comp g)).comp e)
  have hw : IsClosedOn w univ := by
    have h' : IsClosedOn (fun e => u ((J.comp (f.comp g)).comp e)) univ :=
      hu.comp_of_range_subset _ (by rintro _ ⟨y, rfl⟩; exact (f (g y)).2)
    intro c hc
    have e1 := hv c hc
    have e2 := h' c hc
    have : evalChain w = evalChain (fun e => u (J.comp e)) -
        evalChain fun e => u ((J.comp (f.comp g)).comp e) :=
      singularChains_addHom_ext fun σ => by simp [w]
    rw [this, AddMonoidHom.sub_apply, e1, e2, sub_zero]
  obtain ⟨k', hk'⟩ := hw.exists_eq_vertex_sub x fun p => by
    have h := hv.apply_homotopic (hloop p)
    refine sub_eq_zero.2 (h.symm.trans (congrArg u ?_))
    rfl
  refine ⟨A, B, fun y => if h : y ∈ O then k' ⟨y, h⟩ + k (g ⟨y, h⟩) else 0, fun e => ?_⟩
  have h1 : u (J.comp e) = u ((J.comp f).comp (g.comp e)) + w e := by
    simp only [w, ContinuousMap.comp_assoc]; ring
  rw [h1, hk', hk]
  simp only [ContinuousMap.comp_apply, dif_pos (Subtype.coe_prop _), Subtype.coe_eta]
  ring

/-- An edge in a set, as an edge of the set. -/
private theorem exists_restrict_comp {O : Set X} {e : SingularSimplex X 1} (he : range e ⊆ O) :
    ∃ e' : SingularSimplex ↥O 1, ((ContinuousMap.id X).restrict O).comp e' = e :=
  ⟨⟨fun t => ⟨e t, he ⟨t, rfl⟩⟩, e.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ => rfl⟩

/-- Where the first entry is in a convex set and the second outside a disc, a closed cochain turns
with the second entry. -/
theorem exists_eq_turns_snd_of_isClosedOn {K : Set ℂ} (hK : Convex ℝ K) (h0 : (0 : ℂ) ∈ K) {R : ℝ}
    (hR : 0 ≤ R) {u : SingularSimplex (ℂ × ℂ) 1 → ℝ}
    (hu : IsClosedOn u {p | p.1 ∈ K ∧ R < ‖p.2‖}) :
    ∃ (B : ℝ) (k : ℂ × ℂ → ℝ), ∀ e : SingularSimplex (ℂ × ℂ) 1,
      range e ⊆ {p | p.1 ∈ K ∧ R < ‖p.2‖} →
      u e = B * planeTurns ContinuousMap.snd e +
        (k (e (simplexVertex 1)) - k (e (simplexVertex 0))) := by
  set O := {p : ℂ × ℂ | p.1 ∈ K ∧ R < ‖p.2‖}
  have hn : ∀ w : ℂ, w ≠ 0 → ‖((‖w‖ + R) / ‖w‖) • w‖ = ‖w‖ + R := fun w hw => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]
  let f : C(nonzeroPairs, ↥O) :=
    ⟨fun p => ⟨(0, ((‖p.1.2‖ + R) / ‖p.1.2‖) • p.1.2), h0, by
      simp only [hn _ p.2.2]; exact lt_add_of_pos_left _ (norm_pos_iff.2 p.2.2)⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk continuous_const ?_) _
      exact Continuous.smul (((continuous_snd.comp continuous_subtype_val).norm.add
        continuous_const).div₀ (continuous_snd.comp continuous_subtype_val).norm
          fun p => norm_ne_zero_iff.2 p.2.2) (continuous_snd.comp continuous_subtype_val)⟩
  let g : C(↥O, nonzeroPairs) :=
    ⟨fun p => ⟨(1, ((‖p.1.2‖ - R) / ‖p.1.2‖) • p.1.2), one_ne_zero,
      smul_ne_zero (div_pos (by linarith [p.2.2]) (hR.trans_lt p.2.2)).ne'
        (norm_pos_iff.1 (hR.trans_lt p.2.2))⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk continuous_const ?_) _
      exact Continuous.smul (((continuous_snd.comp continuous_subtype_val).norm.sub
        continuous_const).div₀ (continuous_snd.comp continuous_subtype_val).norm
          fun p => (hR.trans_lt p.2.2).ne') (continuous_snd.comp continuous_subtype_val)⟩
  have hfg : ∀ y : ↥O, (f (g y)).1 = (0, y.1.2) := fun y => by
    have hy : 0 < ‖y.1.2‖ := hR.trans_lt y.2.2
    have hy' : 0 < ‖y.1.2‖ - R := sub_pos.2 y.2.2
    show ((0 : ℂ), _) = _
    refine Prod.ext rfl ?_
    show ((‖((‖y.1.2‖ - R) / ‖y.1.2‖) • y.1.2‖ + R) / ‖((‖y.1.2‖ - R) / ‖y.1.2‖) • y.1.2‖) •
      (((‖y.1.2‖ - R) / ‖y.1.2‖) • y.1.2) = y.1.2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy.ne', sub_add_cancel,
      smul_smul]
    field_simp
    rw [one_smul]
  have hseg : ∀ (y : ↥O) (s : unitInterval),
      ((1 - (s : ℝ)) • (0 : ℂ) + (s : ℝ) • y.1.1, y.1.2) ∈ O :=
    fun y s => ⟨hK h0 y.2.1 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _), y.2.2⟩
  let x : ↥O := ⟨(0, ((R + 1 : ℝ) : ℂ)), h0, by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
  have hx : f (g x) = x := Subtype.ext (hfg x)
  obtain ⟨A, B, k, hk⟩ := exists_eq_turns_of_retraction hu f g hx
    (fun y => ⟨{ toFun := fun s => ⟨_, hseg y s⟩
                 source' := Subtype.ext (by simp [hfg])
                 target' := Subtype.ext (by simp) }⟩)
    (fun p => ⟨{ toFun := fun q => ⟨_, hseg (p q.2) q.1⟩
                 map_zero_left := fun t => Subtype.ext (by simp [hfg])
                 map_one_left := fun t => Subtype.ext (by simp)
                 prop' := fun s t ht => by
                   rcases ht with rfl | rfl <;> exact Subtype.ext (by simp [x]) }⟩)
  refine ⟨B, k, fun e he => ?_⟩
  obtain ⟨e', rfl⟩ := exists_restrict_comp he
  have h1 : planeTurns (⟨fun p : nonzeroPairs => p.1.1, by fun_prop⟩ : C(nonzeroPairs, ℂ))
      (g.comp e') = 0 := planeTurns_eq_zero_of_const one_ne_zero fun _ => rfl
  rw [hk e', h1, mul_zero, zero_add]
  congr 2
  exact planeTurns_congr (a := ContinuousMap.snd) (e := ((ContinuousMap.id _).restrict O).comp e')
    (fun t => norm_pos_iff.1 (hR.trans_lt (e' t).2.2)) fun t =>
      ⟨_, div_pos (sub_pos.2 (e' t).2.2) (hR.trans_lt (e' t).2.2), rfl⟩

/-- Where the first entry is outside a disc, a closed cochain turns with it. -/
theorem exists_eq_turns_fst_of_isClosedOn {R : ℝ} (hR : 0 ≤ R)
    {u : SingularSimplex (ℂ × ℂ) 1 → ℝ} (hu : IsClosedOn u {p | R < ‖p.1‖}) :
    ∃ (A : ℝ) (k : ℂ × ℂ → ℝ), ∀ e : SingularSimplex (ℂ × ℂ) 1, range e ⊆ {p | R < ‖p.1‖} →
      u e = A * planeTurns ContinuousMap.fst e +
        (k (e (simplexVertex 1)) - k (e (simplexVertex 0))) := by
  let sw : C(ℂ × ℂ, ℂ × ℂ) := ⟨Prod.swap, continuous_swap⟩
  have hu' : IsClosedOn (fun e => u (sw.comp e)) {p | p.1 ∈ (univ : Set ℂ) ∧ R < ‖p.2‖} := by
    intro c hc
    have hc' : pushChain sw (1 + 1) c ∈ chainsWithin {p : ℂ × ℂ | R < ‖p.1‖} (1 + 1) := by
      refine map_mem_of_mem_chainsOf _ (fun σ hσ => ?_) hc
      rw [pushChain_toChain]
      refine toChain_mem_chainsOf ?_
      rintro _ ⟨t, rfl⟩
      exact (hσ ⟨t, rfl⟩).2
    have h := hu _ hc'
    rw [← pushChain_singularBoundary] at h
    exact (DFunLike.congr_fun (singularChains_addHom_ext (f := evalChain fun e => u (sw.comp e))
      (g := (evalChain u).comp (pushChain sw 1)) fun σ => by simp) _).trans h
  obtain ⟨B, k, hk⟩ := exists_eq_turns_snd_of_isClosedOn convex_univ (mem_univ _) hR hu'
  refine ⟨B, k ∘ sw, fun e he => ?_⟩
  have h := hk (sw.comp e) (by rintro _ ⟨t, rfl⟩; exact ⟨trivial, he ⟨t, rfl⟩⟩)
  rw [show sw.comp (sw.comp e) = e from ContinuousMap.ext fun t => Prod.swap_swap (e t)] at h
  rw [h, planeTurns_congr (a := ContinuousMap.fst) (b := ContinuousMap.snd) (e := e)
    (e' := sw.comp e) (fun t => norm_pos_iff.1 (hR.trans_lt (he ⟨t, rfl⟩)))
    fun t => ⟨1, one_pos, (one_smul ℝ _).symm⟩]
  rfl

/-- Where the first entry is in an open annulus and the second outside a disc, a closed cochain
turns with both entries. -/
theorem exists_eq_turns_annulus_of_isClosedOn {r R : ℝ} (hr : 1 < r) (hR : 0 ≤ R)
    {u : SingularSimplex (ℂ × ℂ) 1 → ℝ}
    (hu : IsClosedOn u {p | (1 < ‖p.1‖ ∧ ‖p.1‖ < r) ∧ R < ‖p.2‖}) :
    ∃ (A B : ℝ) (k : ℂ × ℂ → ℝ), ∀ e : SingularSimplex (ℂ × ℂ) 1,
      range e ⊆ {p | (1 < ‖p.1‖ ∧ ‖p.1‖ < r) ∧ R < ‖p.2‖} →
      u e = A * planeTurns ContinuousMap.fst e + B * planeTurns ContinuousMap.snd e +
        (k (e (simplexVertex 1)) - k (e (simplexVertex 0))) := by
  set O := {p : ℂ × ℂ | (1 < ‖p.1‖ ∧ ‖p.1‖ < r) ∧ R < ‖p.2‖}
  have hfst : Continuous fun p : nonzeroPairs => p.1.1 := by fun_prop
  have hsnd : Continuous fun p : nonzeroPairs => p.1.2 := by fun_prop
  have hfst' : Continuous fun p : ↥O => p.1.1 := by fun_prop
  have hsnd' : Continuous fun p : ↥O => p.1.2 := by fun_prop
  let f : C(nonzeroPairs, ↥O) :=
    ⟨fun p => ⟨(((1 + r * ‖p.1.1‖) / (1 + ‖p.1.1‖) / ‖p.1.1‖) • p.1.1,
        ((‖p.1.2‖ + R) / ‖p.1.2‖) • p.1.2), by
      have ha := norm_pos_iff.2 p.2.1
      have hb := norm_pos_iff.2 p.2.2
      have h1 : ‖((1 + r * ‖p.1.1‖) / (1 + ‖p.1.1‖) / ‖p.1.1‖) • p.1.1‖ =
          (1 + r * ‖p.1.1‖) / (1 + ‖p.1.1‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ ha.ne']
      have h2 : ‖((‖p.1.2‖ + R) / ‖p.1.2‖) • p.1.2‖ = ‖p.1.2‖ + R := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hb.ne']
      simp only [O, mem_ofPred_eq, h1, h2, lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖p.1.1‖),
        div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + ‖p.1.1‖)]
      exact ⟨⟨by nlinarith, by nlinarith⟩, by linarith⟩⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact ((((continuous_const.add (continuous_const.mul hfst.norm)).div₀
          (continuous_const.add hfst.norm)
            fun p => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne')).div₀ hfst.norm
            fun p => norm_ne_zero_iff.2 p.2.1).smul hfst
      · exact ((hsnd.norm.add continuous_const).div₀ hsnd.norm
          fun p => norm_ne_zero_iff.2 p.2.2).smul hsnd⟩
  let g : C(↥O, nonzeroPairs) :=
    ⟨fun p => ⟨(((‖p.1.1‖ - 1) / (r - ‖p.1.1‖) / ‖p.1.1‖) • p.1.1,
        ((‖p.1.2‖ - R) / ‖p.1.2‖) • p.1.2),
      smul_ne_zero (div_pos (div_pos (sub_pos.2 p.2.1.1) (sub_pos.2 p.2.1.2))
        (one_pos.trans p.2.1.1)).ne' (norm_pos_iff.1 (one_pos.trans p.2.1.1)),
      smul_ne_zero (div_pos (sub_pos.2 p.2.2) (hR.trans_lt p.2.2)).ne'
        (norm_pos_iff.1 (hR.trans_lt p.2.2))⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact (((hfst'.norm.sub continuous_const).div₀ (continuous_const.sub hfst'.norm)
          fun p => (sub_pos.2 p.2.1.2).ne').div₀ hfst'.norm
            fun p => (one_pos.trans p.2.1.1).ne').smul hfst'
      · exact ((hsnd'.norm.sub continuous_const).div₀ hsnd'.norm
          fun p => (hR.trans_lt p.2.2).ne').smul hsnd'⟩
  have hfg : ∀ y : ↥O, f (g y) = y := fun y => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := y.2
    have ha : 0 < ‖y.1.1‖ := one_pos.trans h1
    have hb : 0 < ‖y.1.2‖ := hR.trans_lt h3
    have hu₁ : 0 < ‖y.1.1‖ - 1 := sub_pos.2 h1
    have hv : 0 < r - ‖y.1.1‖ := sub_pos.2 h2
    have hw : 0 < ‖y.1.2‖ - R := sub_pos.2 h3
    have e1 : ‖(g y).1.1‖ = (‖y.1.1‖ - 1) / (r - ‖y.1.1‖) := by
      show ‖((‖y.1.1‖ - 1) / (r - ‖y.1.1‖) / ‖y.1.1‖) • y.1.1‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ ha.ne']
    have e2 : ‖(g y).1.2‖ = ‖y.1.2‖ - R := by
      show ‖((‖y.1.2‖ - R) / ‖y.1.2‖) • y.1.2‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hb.ne']
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show ((1 + r * ‖(g y).1.1‖) / (1 + ‖(g y).1.1‖) / ‖(g y).1.1‖) • (g y).1.1 = y.1.1
      rw [e1]
      show _ • (((‖y.1.1‖ - 1) / (r - ‖y.1.1‖) / ‖y.1.1‖) • y.1.1) = y.1.1
      have hr1 : 0 < r - 1 := by linarith
      rw [smul_smul]
      convert one_smul ℝ y.1.1 using 2
      field_simp
      ring
    · show ((‖(g y).1.2‖ + R) / ‖(g y).1.2‖) • (g y).1.2 = y.1.2
      rw [e2]
      show _ • (((‖y.1.2‖ - R) / ‖y.1.2‖) • y.1.2) = y.1.2
      rw [smul_smul]
      convert one_smul ℝ y.1.2 using 2
      field_simp
      ring
  let x : ↥O := f ⟨(1, 1), one_ne_zero, one_ne_zero⟩
  obtain ⟨A, B, k, hk⟩ := exists_eq_turns_of_retraction hu f g (hfg x)
    (fun y => (hfg y).symm ▸ Joined.refl y)
    (fun p => by
      convert Path.Homotopic.refl p
      exact Path.ext (funext fun t => hfg (p t)))
  refine ⟨A, B, k, fun e he => ?_⟩
  obtain ⟨e', rfl⟩ := exists_restrict_comp he
  rw [hk e']
  congr 2 <;> congr 1
  · exact planeTurns_congr (a := ContinuousMap.fst) (e := ((ContinuousMap.id _).restrict O).comp e')
      (fun t => norm_pos_iff.1 (one_pos.trans (e' t).2.1.1)) fun t =>
      ⟨_, div_pos (div_pos (sub_pos.2 (e' t).2.1.1) (sub_pos.2 (e' t).2.1.2))
        (one_pos.trans (e' t).2.1.1), rfl⟩
  · exact planeTurns_congr (a := ContinuousMap.snd) (e := ((ContinuousMap.id _).restrict O).comp e')
      (fun t => norm_pos_iff.1 (hR.trans_lt (e' t).2.2)) fun t =>
      ⟨_, div_pos (sub_pos.2 (e' t).2.2) (hR.trans_lt (e' t).2.2), rfl⟩

end Canon

end
