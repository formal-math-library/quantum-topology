/-
Orthogonal lines spanning the bundle of the line layer.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.ArrowLines
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.LayerVectors
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.ConsLine
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.LineFieldOps

/-!
# The orthogonal lines of the line layer

The vectors of the line layer lie in the span of pairwise orthogonal lines, one for the zero root
and one for every entry: the dual of the orthogonal line of the level of the source times the
minors of the level `0` of the target with the orthogonal line of the level of the target added,
times the minors of the other targets.  The curvature of a line is the class of its root plus the
classes of the levels `0` of all targets.

* `HodgeRiemann.Configuration.IsValidWith.layerLine`: the lines.
* `HodgeRiemann.Configuration.IsValidWith.curvature_layerLine`: their curvatures.
* `HodgeRiemann.Configuration.IsValidWith.inner_layerLine_eq_zero`: they are orthogonal.
* `HodgeRiemann.Configuration.IsValidWith.layerVec_mem_span_layerLine`: the span.
-/

open Finset
open scoped ContDiff InnerProductSpace ComplexConjugate

noncomputable section

namespace HodgeRiemann

/-- Inclusions with disjoint ranges have orthogonal images. -/
theorem inner_coordinateInclusion_eq_zero {n n' m : Type} [Fintype n] [Fintype n'] [Fintype m]
    {j : n → m} {j' : n' → m} (hj : Function.Injective j) (hj' : Function.Injective j')
    (hd : ∀ a b, j a ≠ j' b) (v : EuclideanSpace ℂ n) (w : EuclideanSpace ℂ n') :
    ⟪coordinateInclusion j hj v, coordinateInclusion j' hj' w⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  change ⟪Function.extend j v.ofLp 0 x, Function.extend j' w.ofLp 0 x⟫_ℂ = 0
  by_cases hx : ∃ a, j a = x
  · obtain ⟨a, rfl⟩ := hx
    rw [Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => hd a b hb.symm, Pi.zero_apply, inner_zero_right]
  · rw [Function.extend_apply' _ _ _ hx, Pi.zero_apply, inner_zero_left]

theorem inner_toLp_eq_hermitianPair {m : Type} [Fintype m] (v w : EuclideanSpace ℂ m) :
    ⟪v, w⟫_ℂ = hermitianPair v.ofLp w.ofLp := by
  simp [PiLp.inner_apply, hermitianPair, mul_comm]

namespace Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}

/-- The class of the sub bundle of an optional node is the class of its generator. -/
theorem IsValid.curvature_optBundle (h : c.IsValid) (hn : c.IsNested) (v : V)
    (o : Option (Fin c.numNodes)) :
    (h.optBundle hn v o).curvature = o.elim 0 fun r => (h.nodeLine hn r).curvature := by
  cases o with
  | none => exact h.curvature_blockBundle hn v
  | some s => rfl

/-- The minors of a sub bundle as a family of lines. -/
def EchelonBundle.lineFamily {h : c.IsValid} {hn : c.IsNested} (B : EchelonBundle h hn) :
    (h.nodeAtlas hn).LineFamily (Fin B.rank → X) where
  vec := B.minors
  contDiff_vec := B.contDiff_minors
  ne_zero := B.minors_ne_zero
  compatible σ τ u hu := by
    obtain ⟨e, he⟩ := B.exists_minors_trans ((h.nodeAtlas hn).mapsTo σ τ hu)
    rw [(h.nodeAtlas hn).inverse σ τ u hu] at he
    exact ⟨e, he⟩

namespace IsValidWith

variable {k : ℕ} {arr : Fin k → c.Arrow} [Nonempty c.PickIndex] (h : c.IsValidWith arr)
  (hn : c.IsNested) (ha : ∀ a, (arr a).IsNested)

/-- The line of a level of the source of an arrow. -/
def srcLine (a : Fin k) (r : Fin (arr a).srcLen) :
    (h.valid.nodeAtlas hn).LineField (EuclideanSpace ℂ X) :=
  (h.valid.levelStep hn ((ha a).isLevelChain_src (h.arrow a)) r).line

/-- The line of a level of the target of an arrow. -/
def tgtLine (a : Fin k) (s : Fin (arr a).tgtLen) :
    (h.valid.nodeAtlas hn).LineField (EuclideanSpace ℂ X) :=
  (h.valid.levelStep hn ((ha a).isLevelChain_tgt (h.arrow a)) s).line

/-- The line of the minors of the level `0` of a target. -/
def baseLine (a : Fin k) :
    (h.valid.nodeAtlas hn).LineFamily (Fin (h.baseBundle hn a).rank → X) :=
  (h.baseBundle hn a).lineFamily

omit [Nonempty c.PickIndex] in
theorem vec_baseLine (a : Fin k) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    (h.baseLine hn a).vec σ u = (h.baseBundle hn a).minors σ u :=
  rfl

omit [Nonempty c.PickIndex] in
theorem curvature_baseLine (a : Fin k) :
    (h.baseLine hn a).curvature =
      ((arr a).tgt 0).elim 0 fun r => (h.valid.nodeLine hn r).curvature :=
  h.valid.curvature_optBundle hn (arr a).tgtBlock ((arr a).tgt 0)

theorem hermitianPair_base_tgtLine (a : Fin k) (s : Fin (arr a).tgtLen) (σ : c.PickIndex)
    (u : Fin c.nodeDim → ℂ) (i : Fin (h.baseBundle hn a).rank) :
    hermitianPair ((h.baseBundle hn a).vectors σ u i) ((h.tgtLine hn ha a s).vec σ u).ofLp = 0 :=
  h.valid.hermitianPair_levelLine hn _ (i := 0) (Fin.zero_le _) σ u
    ((EchelonBundle.span_vectors _ σ u).le (Submodule.subset_span ⟨i, rfl⟩))

theorem isOrthogonalLine_tgtLine (a : Fin k) (s : Fin (arr a).tgtLen) :
    (h.baseLine hn a).IsOrthogonalLine (h.tgtLine hn ha a s) := fun σ u =>
  ⟨_, h.vec_baseLine hn a σ u, h.hermitianPair_base_tgtLine hn ha a s σ u⟩

/-- The position of the maps of an arrow among the coordinates of the layer. -/
def arrowPos (a : Fin k)
    (q : (h.OtherCoord hn a × X) × (Fin ((h.baseBundle hn a).rank + 1) → X)) :
    h.LayerCoord hn :=
  Sum.inr ⟨a, q.1.1, q.1.2, q.2⟩

omit [Nonempty c.PickIndex] in
theorem injective_arrowPos (a : Fin k) : Function.Injective (h.arrowPos hn a) := by
  rintro ⟨⟨f, x⟩, g⟩ ⟨⟨f', x'⟩, g'⟩ he
  simp only [arrowPos, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rfl

/-- The line of the layer at the zero root and at the entries. -/
def layerLine : Option (c.Entry arr) →
    (h.valid.nodeAtlas hn).LineField (EuclideanSpace ℂ (h.LayerCoord hn))
  | none => (ChartAtlas.LineField.piTensor fun b => (h.baseLine hn b).toLineField).map
      (coordinateInclusion Sum.inl Sum.inl_injective)
  | some e => (((ChartAtlas.LineField.piTensor fun b : {b // b ≠ e.1} =>
        (h.baseLine hn b.1).toLineField).tensor (h.srcLine hn ha e.1 e.2.1.1).dual).tensor
      (ChartAtlas.LineFamily.consLine (h.isOrthogonalLine_tgtLine hn ha e.1 e.2.1.2))).map
      (coordinateInclusion (h.arrowPos hn e.1) (h.injective_arrowPos hn e.1))

/-- **The curvatures of the lines of the layer.** -/
theorem curvature_layerLine (o : Option (c.Entry arr)) :
    (h.layerLine hn ha o).curvature =
      (∑ b, (((arr b).tgt 0).elim 0 fun r => (h.valid.nodeLine hn r).curvature)) +
        o.elim 0 fun e =>
          ((((arr e.1).src e.2.1.1.castSucc).elim 0 fun r => (h.valid.nodeLine hn r).curvature) -
            (((arr e.1).src e.2.1.1.succ).elim 0 fun r => (h.valid.nodeLine hn r).curvature)) -
          ((((arr e.1).tgt e.2.1.2.castSucc).elim 0 fun r => (h.valid.nodeLine hn r).curvature) -
            (((arr e.1).tgt e.2.1.2.succ).elim 0 fun r => (h.valid.nodeLine hn r).curvature)) := by
  cases o with
  | none =>
    simp only [layerLine, ChartAtlas.LineField.curvature_map,
      ChartAtlas.LineField.curvature_piTensor, ChartAtlas.LineFamily.curvature_toLineField,
      Option.elim_none, add_zero]
    exact Finset.sum_congr rfl fun b _ => h.curvature_baseLine hn b
  | some e =>
    obtain ⟨a, ⟨r, s⟩, hrs⟩ := e
    simp only [layerLine, ChartAtlas.LineField.curvature_map,
      ChartAtlas.LineField.curvature_tensor, ChartAtlas.LineField.curvature_piTensor,
      ChartAtlas.LineField.curvature_dual, ChartAtlas.LineFamily.curvature_consLine,
      ChartAtlas.LineFamily.curvature_toLineField, Option.elim_some, srcLine, tgtLine,
      EchelonBundle.Step.curvature_line, IsValid.levelStep, h.valid.curvature_optBundle]
    have hsum := (Fintype.sum_eq_add_sum_compl (f := fun b => (h.baseLine hn b).curvature) a)
    rw [show ∑ b : {b // b ≠ a}, (h.baseLine hn b.1).curvature =
      ∑ b ∈ ({a}ᶜ : Finset (Fin k)), (h.baseLine hn b).curvature from
        (Finset.sum_subtype _ (by simp) fun b => (h.baseLine hn b).curvature).symm]
    have hb : ∑ b, (((arr b).tgt 0).elim 0 fun r => (h.valid.nodeLine hn r).curvature) =
        ∑ b, (h.baseLine hn b).curvature :=
      Finset.sum_congr rfl fun b _ => (h.curvature_baseLine hn b).symm
    rw [hb, hsum]
    abel

/-- **The lines of the layer are orthogonal.** -/
theorem inner_layerLine_eq_zero {o o' : Option (c.Entry arr)} (ho : o ≠ o') (σ : c.PickIndex)
    (u : Fin c.nodeDim → ℂ) :
    ⟪(h.layerLine hn ha o).vec σ u, (h.layerLine hn ha o').vec σ u⟫_ℂ = 0 := by
  rcases o with _ | e <;> rcases o' with _ | e'
  · exact absurd rfl ho
  · exact inner_coordinateInclusion_eq_zero _ _ (fun _ _ => Sum.inl_ne_inr) _ _
  · exact inner_coordinateInclusion_eq_zero _ _ (fun _ _ => Sum.inr_ne_inl) _ _
  obtain ⟨a, ⟨r, s⟩, hrs⟩ := e
  obtain ⟨b, ⟨r', s'⟩, hrs'⟩ := e'
  by_cases hab : a = b
  · subst hab
    simp only [layerLine, ChartAtlas.LineField.map_vec, LinearIsometry.inner_map_map,
      ChartAtlas.LineField.inner_tensor]
    by_cases hr : r = r'
    · subst hr
      refine mul_eq_zero_of_right _ ?_
      have hs : s ≠ s' := fun he => ho (by subst he; rfl)
      rw [inner_toLp_eq_hermitianPair]
      change hermitianPair
        (minorWedge ((h.baseLine hn a).vec σ u) ((h.tgtLine hn ha a s).vec σ u).ofLp)
        (minorWedge ((h.baseLine hn a).vec σ u) ((h.tgtLine hn ha a s').vec σ u).ofLp) = 0
      rw [h.vec_baseLine hn, EchelonBundle.minors,
        hermitianPair_minorWedge _ (h.hermitianPair_base_tgtLine hn ha a s' σ u),
        ← inner_toLp_eq_hermitianPair]
      exact mul_eq_zero_of_right _ (h.valid.inner_levelLine_eq_zero hn _ hs σ u)
    · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
      rw [ChartAtlas.LineField.inner_dual]
      exact mul_eq_zero_of_right _ (h.valid.inner_levelLine_eq_zero hn _ (Ne.symm hr) σ u)
  · refine inner_coordinateInclusion_eq_zero _ _ (fun p q he => ?_) _ _
    simp only [arrowPos, Sum.inr.injEq, Sigma.mk.injEq] at he
    exact hab he.1

/-- The maps of rank one of an arrow in the bundle of the layer, bilinear in the functional and
the minors. -/
def arrowTensor (a : Fin k) (O : h.OtherCoord hn a → ℂ) : (X → ℂ) →ₗ[ℂ]
    ((Fin ((h.baseBundle hn a).rank + 1) → X) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (h.LayerCoord hn) :=
  LinearMap.mk₂ ℂ
    (fun f C => WithLp.toLp 2 (h.arrowIncl hn a fun p => O p.1 * f p.2.1 * C p.2.2))
    (fun f f' C => by
      rw [← WithLp.toLp_add, ← map_add]
      congr 2; funext p; simp only [Pi.add_apply]; ring)
    (fun t f C => by
      rw [← WithLp.toLp_smul, ← map_smul]
      congr 2; funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun f C C' => by
      rw [← WithLp.toLp_add, ← map_add]
      congr 2; funext p; simp only [Pi.add_apply]; ring)
    (fun t f C => by
      rw [← WithLp.toLp_smul, ← map_smul]
      congr 2; funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring)

omit [Nonempty c.PickIndex] in
theorem coordinateInclusion_arrowPos (a : Fin k)
    (w : EuclideanSpace ℂ
      ((h.OtherCoord hn a × X) × (Fin ((h.baseBundle hn a).rank + 1) → X))) :
    coordinateInclusion (h.arrowPos hn a) (h.injective_arrowPos hn a) w =
      WithLp.toLp 2 (h.arrowIncl hn a fun p => w ((p.1, p.2.1), p.2.2)) := by
  ext i
  change Function.extend (h.arrowPos hn a) w.ofLp 0 i = h.arrowIncl hn a _ i
  rcases i with f | ⟨b, p⟩
  · have hno : ¬∃ q, h.arrowPos hn a q = (Sum.inl f : h.LayerCoord hn) := fun ⟨q, hq⟩ =>
      Sum.inr_ne_inl hq
    rw [Function.extend_apply' _ _ _ hno, arrowIncl_inl]
    rfl
  · by_cases hb : b = a
    · subst hb
      rw [show (Sum.inr ⟨b, p⟩ : h.LayerCoord hn) = h.arrowPos hn b ((p.1, p.2.1), p.2.2) from rfl,
        (h.injective_arrowPos hn b).extend_apply]
      exact (h.arrowIncl_self hn b (fun p => w ((p.1, p.2.1), p.2.2)) p).symm
    · have hno : ¬∃ q, h.arrowPos hn a q = (Sum.inr ⟨b, p⟩ : h.LayerCoord hn) := fun ⟨q, hq⟩ => by
        simp only [arrowPos, Sum.inr.injEq, Sigma.mk.injEq] at hq
        exact hb hq.1.symm
      rw [Function.extend_apply' _ _ _ hno, h.arrowIncl_of_ne hn hb]
      rfl

/-- **The vectors of the layer lie in the span of the lines.** -/
theorem layerVec_mem_span_layerLine (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ)
    (o : Option (c.Entry arr)) :
    WithLp.toLp 2 (h.layerVec hn ha σ u o) ∈
      Submodule.span ℂ (Set.range fun o => (h.layerLine hn ha o).vec σ u) := by
  cases o with
  | none =>
    refine Submodule.subset_span ⟨none, ?_⟩
    ext i
    change Function.extend (Sum.inl : h.TwistCoord hn → h.LayerCoord hn) _
      (0 : h.LayerCoord hn → ℂ) i = _
    rcases i with f | p
    · rw [Sum.inl_injective.extend_apply]
      simp [layerVec, ChartAtlas.LineField.piTensor, ChartAtlas.LineFamily.toLineField,
        h.vec_baseLine hn]
    · rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => Sum.inl_ne_inr hq]
      simp [layerVec]
  | some e =>
    obtain ⟨a, ⟨r, s⟩, hrs⟩ := e
    let hs := (ha a).isLevelChain_src (h.arrow a)
    let ht := (ha a).isLevelChain_tgt (h.arrow a)
    set Cs := h.valid.srcChain hn (h.arrow a) (ha a) σ u
    set Ct := h.valid.tgtChain hn (h.arrow a) (ha a) σ u
    have hψ : (fun x => Cs.stepForm r (Pi.single x 1)) ∈ Submodule.span ℂ
        ((fun i => ((h.srcLine hn ha a i).dual.vec σ u).ofLp) '' {i | r ≤ i}) := by
      have h1 := h.valid.conj_apply_single_mem_span hn hs (h.arrow a).src_last r.castSucc σ u
        (ψ := Cs.stepForm r)
        (fun y hy => Cs.stepForm_eq_zero_of_mem le_rfl
          hy)
        fun y hy => Cs.stepForm_eq_zero_of_vanish fun x hx => hy x (by
          simp only [IsValid.coords_optBundle, (h.arrow a).src_last] at hx
          exact hx)
      obtain ⟨t, htS, hc⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h1
      have hx : (fun x => Cs.stepForm r (Pi.single x 1)) = ∑ i ∈ t.support,
          (conj (t i) * (‖(h.srcLine hn ha a i).vec σ u‖ ^ 2 : ℝ)) •
            ((h.srcLine hn ha a i).dual.vec σ u).ofLp := by
        funext x
        have hx := congrArg conj (congrFun hc x)
        rw [Complex.conj_conj, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
          map_sum] at hx
        rw [← hx, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : (‖(h.srcLine hn ha a i).vec σ u‖ : ℂ) ≠ 0 := by
          simpa using (h.srcLine hn ha a i).ne_zero σ u
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, ChartAtlas.LineField.dual,
          Complex.ofReal_inv, Complex.ofReal_pow]
        rw [show ((h.srcLine hn ha a i).vec σ u) x =
          (h.valid.levelStep hn hs i).lineVec σ u x from rfl]
        field_simp
      rw [hx]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨i, Fin.castSucc_le_castSucc_iff.1 (htS hi), rfl⟩)
    have hC : minorWedge ((h.baseBundle hn a).minors σ u) (Ct.stepVec s) ∈ Submodule.span ℂ
        ((fun j => ((ChartAtlas.LineFamily.consLine
          (h.isOrthogonalLine_tgtLine hn ha a j)).vec σ u).ofLp) '' {j | j ≤ s}) := by
      obtain ⟨y, hy, l, hl, hsum⟩ := Submodule.mem_sup.1 (h.valid.level_le_sup_line hn ht σ u 0
        s.succ (Fin.zero_le _) (Ct.stepVec_mem s))
      have hy0 : minorWedge ((h.baseBundle hn a).minors σ u) y = 0 := by
        exact minorWedge_eq_zero _ ((EchelonBundle.span_vectors _ σ u).ge hy)
      rw [← hsum, map_add, hy0, zero_add]
      have hl' := Submodule.mem_map_of_mem (f := minorWedge ((h.baseBundle hn a).minors σ u)) hl
      rw [Submodule.map_span, Set.image_image] at hl'
      refine Submodule.span_mono ?_ hl'
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j, Fin.castSucc_lt_succ_iff.1 hj.2, by
        simp [ChartAtlas.LineFamily.consLine, h.vec_baseLine hn, tgtLine,
          EchelonBundle.Step.line]⟩
    have hmem := Submodule.apply_mem_map₂ (h.arrowTensor hn a (h.otherMinors hn σ u a)) hψ hC
    rw [Submodule.map₂_span_span] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    have hij : (j : ℕ) < (arr a).stair i.succ := by
      have h1 : ((arr a).stair r.succ : ℕ) ≤ (arr a).stair i.succ :=
        (h.arrow a).stair_mono (Fin.succ_le_succ_iff.2 hi)
      have h2 : (j : ℕ) ≤ s := hj
      dsimp only at hrs
      omega
    refine ⟨some ⟨a, (i, j), hij⟩, ?_⟩
    simp only [layerLine, ChartAtlas.LineField.map_vec]
    rw [h.coordinateInclusion_arrowPos hn]
    rfl

end IsValidWith

end Configuration

end HodgeRiemann
