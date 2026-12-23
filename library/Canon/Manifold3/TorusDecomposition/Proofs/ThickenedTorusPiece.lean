/-
The product of the torus with the interval as a piece.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus
import Canon.Other.Proofs.Lemmas.Manifold.FlatSide
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Examples
import Mathlib.Analysis.Convex.Contractible

/-!
# The product of the torus with the interval as a piece

The product of the torus with the interval is a toral piece: it is the closure of a flat side of
the product with the line, no ball of which holds a level torus.  Its group is abelian, so each
inner torus in it is parallel to each of the two ends.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_isParallelBy_end`.
-/

open Set Function Topology
open scoped unitInterval

namespace NormalSurfaces.TorusUniqueness

/-- The open slab between two levels of the torus times the line is a flat side. -/
theorem isFlatSide_slab :
    Canon.IsFlatSide {p : (Circle × Circle) × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} := by
  refine ⟨isOpen_Ioo.preimage continuous_snd, fun x hx => ?_⟩
  obtain ⟨v, rfl⟩ := Canon.surjective_torusLineProj x
  obtain ⟨e, hev, hee⟩ := Canon.isLocalHomeomorph_torusLineProj v
  have hlev : ∀ y ∈ e.target, (e.symm y) 2 = y.2 := fun y hy => by
    have := congrArg Prod.snd (e.right_inv hy)
    rw [← hee] at this
    exact this
  obtain ⟨a, s, hs, hside, hval⟩ : ∃ a s : ℝ, s * s = 1 ∧
      (∀ t, |t - a| < 1 → (t ∈ Ioo (0 : ℝ) 1 ↔ 0 < s * (t - a))) ∧
        (Canon.torusLineProj v).2 = a := by
    have h0 : (Canon.torusLineProj v).2 = 0 ∨ (Canon.torusLineProj v).2 = 1 := by
      rw [IsOpen.frontier_eq (show IsOpen {p : (Circle × Circle) × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} from
        isOpen_Ioo.preimage continuous_snd)] at hx
      have h := closure_minimal (show {p : (Circle × Circle) × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} ⊆
          Prod.snd ⁻¹' Icc (0 : ℝ) 1 from fun p hp => Ioo_subset_Icc_self hp)
        (isClosed_Icc.preimage continuous_snd) hx.1
      by_contra hne
      exact hx.2 ⟨h.1.lt_of_ne fun e => hne (.inl e.symm), h.2.lt_of_ne fun e => hne (.inr e)⟩
    rcases h0 with h | h
    · refine ⟨0, 1, by norm_num, fun t ht => ⟨fun ht' => by simpa using ht'.1,
        fun ht' => ⟨by simpa using ht', ?_⟩⟩, h⟩
      rw [abs_lt] at ht
      linarith [ht.2]
    · refine ⟨1, -1, by norm_num, fun t ht => ⟨fun ht' => by linarith [ht'.2],
        fun ht' => ⟨?_, by linarith⟩⟩, h⟩
      rw [abs_lt] at ht
      linarith [ht.1]
  let L : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun w => WithLp.toLp 2 ![s * (w 2 - a), w 0, w 1]
      invFun := fun w => WithLp.toLp 2 ![w 1, w 2, a + s * w 0]
      left_inv := fun w => by
        ext i
        fin_cases i <;> simp [← mul_assoc, hs]
      right_inv := fun w => by
        ext i
        fin_cases i <;> simp [← mul_assoc, hs]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hW : IsOpen {y : (Circle × Circle) × ℝ | |y.2 - a| < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  refine ⟨(e.symm.trans L.toOpenPartialHomeomorph).restrOpen _ hW, ?_, fun y hy => ?_⟩
  · have hvt : Canon.torusLineProj v ∈ e.target := by
      rw [show Canon.torusLineProj v = e v from congrFun hee v]
      exact e.map_source hev
    simp [hvt, hval]
  · simp only [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source,
      mem_inter_iff, OpenPartialHomeomorph.symm_source] at hy
    refine (hside _ hy.2).trans ?_
    simp [L, hlev y hy.1.1]

/-- A ball holds no level torus of the torus times the line. -/
theorem not_level_subset_range {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    (Circle × Circle) × ℝ} (hf : IsEmbedding f) (a : ℝ) :
    ¬ ∀ k : Circle × Circle, (k, a) ∈ range f := by
  intro hall
  let g : Circle → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z =>
    hf.toHomeomorph.symm ⟨((z, 1), a), hall _⟩
  have hg : Continuous g := hf.toHomeomorph.symm.continuous.comp (by fun_prop)
  have hfg : ∀ z, f (g z) = ((z, 1), a) := fun z =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨((z, 1), a), hall _⟩)
  let r : EuclideanSpace ℝ (Fin 3) → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun v => ⟨((max 1 ‖v‖)⁻¹ : ℝ) • v, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        inv_mul_le_one₀ (by positivity)]
      exact le_max_right _ _⟩
  have hr : Continuous r := Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀ fun v => (by positivity)).smul continuous_id) _
  have hrv : ∀ v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, r v = v := fun v => by
    apply Subtype.ext
    simp [r, max_eq_left (mem_closedBall_zero_iff.1 v.2)]
  let F : C(EuclideanSpace ℝ (Fin 3), Circle) :=
    ⟨fun v => (f (r v)).1.1, by have := hf.continuous; fun_prop⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective (F 0)
  obtain ⟨H, -, hH⟩ := (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 t ht).exists
  let h : Circle → ℝ := fun z => H (g z : EuclideanSpace ℝ (Fin 3))
  have hh : ∀ z, Circle.exp (h z) = z := fun z => by
    have := congrFun hH (g z : EuclideanSpace ℝ (Fin 3))
    simp only [comp_apply] at this
    rw [this]
    simp [F, hrv, hfg]
  have hd : Continuous fun z => h z - h (-z) := by fun_prop
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  obtain ⟨z, hz⟩ : ∃ z, h z - h (-z) = 0 := by
    rcases le_total (h 1 - h (-1)) 0 with hle | hle
    · exact intermediate_value_univ (1 : Circle) (-1) hd
        ⟨hle, by simp only [neg_neg]; linarith⟩
    · exact intermediate_value_univ (-1 : Circle) 1 hd
        ⟨by simp only [neg_neg]; linarith, hle⟩
  have he : z = -z := (hh z).symm.trans ((congrArg Circle.exp (sub_eq_zero.1 hz)).trans (hh _))
  have := congrArg (fun w : Circle => (w : ℂ)) he
  simp only [Circle.coe_neg, eq_neg_iff_add_eq_zero, add_self_eq_zero] at this
  exact Circle.coe_ne_zero z this

/-- A connected part of the two ends lies at one level. -/
theorem snd_eq_of_isPreconnected {C : Set ((Circle × Circle) × I)} (hC : IsPreconnected C)
    (hsub : C ⊆ {p | p.2 = 0 ∨ p.2 = 1}) {p q : (Circle × Circle) × I} (hp : p ∈ C) (hq : q ∈ C) :
    p.2 = q.2 := by
  have hcases := hC.subset_or_subset
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) (continuous_const (y := (1 / 2 : ℝ))))
    (isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) (continuous_subtype_val.comp continuous_snd))
    (disjoint_left.2 fun y h h' => lt_irrefl (_ : ℝ) (h.trans h')) fun y hy => by
      rcases hsub hy with h | h
      · exact .inl (by simp [h])
      · exact .inr (by simp [h]; norm_num)
  rcases hsub hp with hp' | hp' <;> rcases hsub hq with hq' | hq' <;> rw [hp', hq'] <;>
    rcases hcases with h | h <;> have h1 := h hp <;> have h2 := h hq <;>
      simp only [mem_ofPred_eq, comp_apply, hp', hq', Icc.coe_zero, Icc.coe_one] at h1 h2 <;>
      linarith

/-- The product of the torus with the interval has its two ends as boundary, is irreducible and
orientable. -/
theorem manifold_thickenedTorus :
    Canon.manifoldBoundary 3 ((Circle × Circle) × I) = {p | p.2 = 0 ∨ p.2 = 1} ∧
      Canon.IsIrreducible ((Circle × Circle) × I) ∧
        Canon.IsOrientableManifold 3 ((Circle × Circle) × I) := by
  set U : Set ((Circle × Circle) × ℝ) := {p | p.2 ∈ Ioo (0 : ℝ) 1}
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((Circle × Circle) × ℝ) :=
    Canon.isLocalHomeomorph_torusLineProj.chartedSpace Canon.surjective_torusLineProj
  have hU := isFlatSide_slab
  have hne : U.Nonempty := ⟨((1, 1), 1 / 2), by norm_num [U]⟩
  have hcl : closure U = univ ×ˢ Icc (0 : ℝ) 1 := by
    rw [show U = univ ×ˢ Ioo (0 : ℝ) 1 by ext; simp [U], closure_prod_eq, closure_univ,
      closure_Ioo zero_ne_one]
  let ε : ↥(closure U) ≃ₜ (Circle × Circle) × I :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, (hcl.le p.2).2⟩)
      invFun := fun q => ⟨(q.1, q.2), hcl.ge ⟨trivial, q.2.2⟩⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hirr : Canon.IsIrreducible ↥(closure U) := by
    refine hU.isIrreducible isOpen_univ
      (Canon.isIrreducible_torusLine.of_homeomorph (Homeomorph.Set.univ _).symm) (subset_univ _)
      fun y hy f hf _ hsub => not_level_subset_range hf y.2 fun k => hsub ?_
    have hfr : frontier U = univ ×ˢ {0, 1} := by
      rw [hU.1.frontier_eq, hcl]
      ext ⟨k, t⟩
      simp
      grind
    refine IsPreconnected.subset_connectedComponentIn (s := univ ×ˢ {y.2}) ?_ ⟨trivial, rfl⟩ ?_
      ⟨trivial, rfl⟩
    · have : ConnectedSpace Circle :=
        Circle.exp_surjective.connectedSpace Circle.exp.continuous
      exact isPreconnected_univ.prod isPreconnected_singleton
    · rw [hfr] at hy ⊢
      exact prod_mono_right (singleton_subset_iff.2 hy.2)
  have hirr' := hirr.of_homeomorph ε
  refine ⟨?_, hirr', (hU.isOrientableManifold hne
    Canon.isOrientableManifold_torusLine).of_homeomorph ε⟩
  rw [← TopManifold.boundary_eq_other_of_other hirr'.1,
    TopManifold.boundary_torus_prod_unitInterval]

/-- **The product of the torus with the interval is a toral piece.** -/
theorem isToralPiece_thickenedTorus : IsToralPiece ((Circle × Circle) × I) := by
  obtain ⟨hbd, hirr, hor⟩ := manifold_thickenedTorus
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  refine ⟨inferInstance, inferInstance, hor, hirr, hbd ▸ ⟨((1, 1), 0), .inl rfl⟩, ?_, ?_⟩
  · rintro ⟨k, a⟩ hx
    rw [hbd] at hx ⊢
    have he : connectedComponentIn {p : (Circle × Circle) × I | p.2 = 0 ∨ p.2 = 1} (k, a) =
        range fun k' : Circle × Circle => (k', a) := by
      refine Subset.antisymm (fun q hq => ⟨q.1, ?_⟩) ?_
      · exact Prod.ext rfl (snd_eq_of_isPreconnected isPreconnected_connectedComponentIn
          (connectedComponentIn_subset _ _) (p := (k, a)) (mem_connectedComponentIn hx) hq)
      · exact (isPreconnected_range (by fun_prop)).subset_connectedComponentIn ⟨k, rfl⟩
          (range_subset_iff.2 fun k' => hx)
    exact ⟨((Homeomorph.setCongr he).trans (isEmbedding_prodMkLeft a).toHomeomorph.symm)⟩
  · intro x p q h
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk δ =>
    have hmem : ∀ y : (Circle × Circle) × I,
        (y.1, (x : (Circle × Circle) × I).2) ∈ Canon.manifoldBoundary 3 _ := fun y => by
      have hx : _ := hbd.le x.2
      exact hbd.ge hx
    have hlev : ∀ (η : Path x x) (t : I), ((η t : (Circle × Circle) × I)).2 =
        (x : (Circle × Circle) × I).2 := fun η t => by
      refine snd_eq_of_isPreconnected (C := Subtype.val '' range η)
        ((isPreconnected_range η.continuous).image _ continuous_subtype_val.continuousOn) ?_
        ⟨_, mem_range_self t, rfl⟩ ⟨_, ⟨0, η.source⟩, rfl⟩
      rintro _ ⟨y, -, rfl⟩
      exact hbd.le y.2
    obtain ⟨H⟩ : (γ.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val) :=
      Path.Homotopic.Quotient.eq.1 h
    refine Path.Homotopic.Quotient.eq.2 ⟨{
      toFun := fun z => ⟨((H z).1, (x : (Circle × Circle) × I).2), hmem _⟩
      continuous_toFun := Continuous.subtype_mk ((continuous_fst.comp (map_continuous H)).prodMk
        continuous_const) _
      map_zero_left := fun t => Subtype.ext (Prod.ext
        (congrArg Prod.fst (H.apply_zero t) :) (hlev γ t).symm)
      map_one_left := fun t => Subtype.ext (Prod.ext
        (congrArg Prod.fst (H.apply_one t) :) (hlev δ t).symm)
      prop' := fun s t ht => Subtype.ext (Prod.ext
        (congrArg Prod.fst (H.prop' s t ht) :) (hlev γ t).symm) }⟩

/-- The group of the product of the torus with the interval is abelian. -/
theorem commute_thickenedTorus {z : (Circle × Circle) × I}
    (g h : FundamentalGroup ((Circle × Circle) × I) z) : Commute g h := by
  let π₁ : C((Circle × Circle) × I, Circle × Circle) := ⟨Prod.fst, continuous_fst⟩
  have hinj : Injective (FundamentalGroup.map π₁ z) := by
    intro p q hpq
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk δ =>
    obtain ⟨G⟩ : (γ.map continuous_fst).Homotopic (δ.map continuous_fst) :=
      Path.Homotopic.Quotient.eq.1 hpq
    have := (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
    obtain ⟨K⟩ : (γ.map continuous_snd).Homotopic (δ.map continuous_snd) :=
      SimplyConnectedSpace.paths_homotopic _ _
    exact Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopic.prodHomotopy G K⟩
  obtain ⟨e⟩ := nonempty_mulEquiv_torus (π₁ z)
  refine hinj (e.injective ?_)
  simp only [map_mul]
  exact mul_comm _ _

/-- **An inner torus of the product of the torus with the interval is parallel to each end.** -/
theorem exists_isParallelBy_end {F : Set ((Circle × Circle) × I)} (hF : IsInnerTorus F)
    {a : I} (ha : a = 0 ∨ a = 1) :
    ∃ W, IsParallelBy F (range fun k : Circle × Circle => (k, a)) W := by
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  obtain ⟨hbd, hirr, -⟩ := manifold_thickenedTorus
  obtain ⟨⟨c, -, -, hcF⟩, -⟩ := id hF
  have := hirr.1.locallyPathConnectedSpace
  have : PathConnectedSpace ((Circle × Circle) × I) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let b : Canon.manifoldBoundary 3 ((Circle × Circle) × I) :=
    ⟨((1, 1), a), hbd.ge ha⟩
  obtain ⟨W, hW⟩ := exists_isParallelBy_of_commute isToralPiece_thickenedTorus hF
    ⟨c ((1, 1), 0), hcF.subset ⟨(1, 1), rfl⟩⟩ b (PathConnectedSpace.somePath _ _)
    fun g _ h _ => commute_thickenedTorus _ _
  refine ⟨W, ?_⟩
  convert hW using 1
  refine Subset.antisymm ((isPreconnected_range (by fun_prop)).subset_connectedComponentIn
    ⟨(1, 1), rfl⟩ (range_subset_iff.2 fun k => hbd.ge ha)) fun q hq => ⟨q.1, Prod.ext rfl ?_⟩
  exact snd_eq_of_isPreconnected isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans hbd.le) (p := ((1, 1), a))
    (mem_connectedComponentIn b.2) hq

end NormalSurfaces.TorusUniqueness
