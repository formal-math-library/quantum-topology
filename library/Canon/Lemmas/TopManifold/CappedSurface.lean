/-
Framed surfaces made of a surface in one piece of a space and a disc in the other.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeClosingDisc
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.TwoPieceChart
import Canon.TopManifold.FramedSurface
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Capped framed surfaces

A space `W` is covered by closed copies of a simply connected space `A` and of a space `B`.  A
surface with one boundary circle, with a trivialised tube in `A`, and a disc with a trivialised
tube in `B`, that agree along the circle and meet the other piece only there, make a closed
surface with a trivialised tube in `W`.  The collapse of a collar of the circle in the disc shows
that all loops on it die in `W`, so it is a framed surface of every depth.

## Main results

* `TopManifold.exists_continuousMap_glue`: maps of two compact pieces glue.
* `TopManifold.map_fundamentalGroup_eq_one_of_cover`: a map that kills the loops of two open sets
  with path-connected intersection kills all loops.
* `TopManifold.isFramedDerivedSurface_capped`: the capped surface.
-/

open Set Metric Function Topology unitInterval

noncomputable section

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

namespace TopManifold

/-- Continuous maps on two compact pieces that cover a Hausdorff space glue to a continuous map if
they agree where the pieces meet. -/
theorem exists_continuousMap_glue {X Y P W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace W] [CompactSpace X] [CompactSpace Y] [T2Space P]
    (e : C(X, P)) (D : C(Y, P)) (hcov : range e ∪ range D = univ) (he : Injective e)
    (hD : Injective D) (a : C(X, W)) (b : C(Y, W)) (hab : ∀ x y, e x = D y → a x = b y) :
    ∃ G : C(P, W), (∀ x, G (e x) = a x) ∧ ∀ y, G (D y) = b y := by
  let q : C(X ⊕ Y, P) := ⟨Sum.elim e D, e.continuous.sumElim D.continuous⟩
  have hq : IsQuotientMap q := by
    refine q.continuous.isClosedMap.isQuotientMap q.continuous fun p => ?_
    rcases hcov.symm.subset (mem_univ p) with ⟨x, rfl⟩ | ⟨y, rfl⟩
    exacts [⟨Sum.inl x, rfl⟩, ⟨Sum.inr y, rfl⟩]
  let f : C(X ⊕ Y, W) := ⟨Sum.elim a b, a.continuous.sumElim b.continuous⟩
  have hf : FactorsThrough f q := by
    rintro (x | y) (x' | y') h
    exacts [congrArg a (he h), hab _ _ h, (hab _ _ (Eq.symm h)).symm, congrArg b (hD h)]
  exact ⟨hq.lift f hf, fun x => ContinuousMap.congr_fun (hq.lift_comp f hf) (Sum.inl x),
    fun y => ContinuousMap.congr_fun (hq.lift_comp f hf) (Sum.inr y)⟩

/-- A map into a simply connected embedded piece kills every loop. -/
theorem map_fundamentalGroup_eq_one_of_mem_range {X Y A : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace A] [SimplyConnectedSpace A] (f : C(X, Y)) {ι : A → Y}
    (hι : IsEmbedding ι) (h : ∀ x, f x ∈ range ι) (x : X) (c : FundamentalGroup X x) :
    FundamentalGroup.map f x c = 1 := by
  induction c using Quotient.inductionOn with | _ γ =>
  let g : C(X, A) := ⟨fun x => hι.toHomeomorph.symm ⟨f x, h x⟩,
    hι.toHomeomorph.symm.continuous.comp (f.continuous.subtype_mk h)⟩
  have hg : ∀ y, ι (g y) = f y := fun y =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨f y, h y⟩)
  refine Path.Homotopic.Quotient.eq.2 ?_
  exact Path.Homotopic.of_forall_eq (p' := (γ.map g.continuous).map hι.continuous)
    (q' := (Path.refl (g x)).map hι.continuous) (fun t => (hg _).symm) (fun _ => (hg x).symm)
    ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨ι, hι.continuous⟩)

/-- A map homotopic to one that kills every loop kills every loop. -/
theorem map_fundamentalGroup_eq_one_of_homotopy {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (H : f.Homotopy g)
    (hg : ∀ x c, FundamentalGroup.map g x c = 1) (x : X) (c : FundamentalGroup X x) :
    FundamentalGroup.map f x c = 1 := by
  induction c using Quotient.inductionOn with | _ γ =>
  have h1 : Path.Homotopic.Quotient.mk (γ.map (map_continuous g)) =
      Path.Homotopic.Quotient.mk (Path.refl (g x)) :=
    hg x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  have h2 := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H γ)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h1,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at h2
  have h3 := congrArg (fun Q => Q.trans (Path.Homotopic.Quotient.mk (H.evalAt x)).symm) h2
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h3
  exact h3

/-- A map that kills the loops of two open sets covering a space, path-connected with
path-connected intersection, kills all loops. -/
theorem map_fundamentalGroup_eq_one_of_cover {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hUc : IsPathConnected U) (hVc : IsPathConnected V)
    (hUVc : IsPathConnected (U ∩ V))
    (hfU : ∀ x c, FundamentalGroup.map (f.comp ⟨((↑) : U → X), continuous_subtype_val⟩) x c = 1)
    (hfV : ∀ x c, FundamentalGroup.map (f.comp ⟨((↑) : V → X), continuous_subtype_val⟩) x c = 1)
    (x : X) (c : FundamentalGroup X x) : FundamentalGroup.map f x c = 1 := by
  obtain ⟨x₀, hx₀U, hx₀V⟩ := hUVc.nonempty
  have hpc : PathConnectedSpace X := by
    rw [pathConnectedSpace_iff_univ, ← hUV]
    exact hUc.union hVc ⟨x₀, hx₀U, hx₀V⟩
  have h0 : FundamentalGroup.map f x₀ = 1 := by
    refine (FundamentalGroup.existsUnique_monoidHom_of_isOpen_union hU hV hUV hUc hVc hUVc hx₀U
      hx₀V 1 1 fun _ => rfl).unique ⟨MonoidHom.ext fun c => ?_, MonoidHom.ext fun c => ?_⟩
      ⟨MonoidHom.one_comp _, MonoidHom.one_comp _⟩
    · exact (FundamentalGroup.map_comp_apply f _ _ c).symm.trans (hfU _ c)
    · exact (FundamentalGroup.map_comp_apply f _ _ c).symm.trans (hfV _ c)
  let p := PathConnectedSpace.somePath x₀ x
  obtain ⟨c₀, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).surjective c
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, h0, MonoidHom.one_apply, map_one]

/-- The collapse of the outer collar of the disc at the time `t`. -/
def collarCollapse (p : I × closedBall (0 : E₂) 1) : closedBall (0 : E₂) 1 :=
  ⟨((1 + (p.1 : ℝ)) / max 1 ((1 + (p.1 : ℝ)) * ‖(p.2 : E₂)‖)) • (p.2 : E₂), by
    have ht : (0 : ℝ) ≤ 1 + p.1 := by linarith [p.1.2.1]
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht
      (zero_le_one.trans (le_max_left _ _))), div_mul_eq_mul_div, div_le_one
      (zero_lt_one.trans_le (le_max_left _ _))]
    exact le_max_right _ _⟩

/-- The collapse is continuous. -/
theorem continuous_collarCollapse : Continuous collarCollapse := by
  have h₁ : Continuous fun p : I × closedBall (0 : E₂) 1 => 1 + (p.1 : ℝ) := by fun_prop
  have h₂ : Continuous fun p : I × closedBall (0 : E₂) 1 => (p.2 : E₂) := by fun_prop
  exact Continuous.subtype_mk ((h₁.div (continuous_const.max (h₁.mul h₂.norm))
    fun p => (zero_lt_one.trans_le (le_max_left _ _)).ne').smul h₂) _

/-- The collapse starts at the identity. -/
theorem collarCollapse_zero (u : closedBall (0 : E₂) 1) : collarCollapse (0, u) = u := by
  refine Subtype.ext ?_
  show ((1 + ((0 : I) : ℝ)) / max 1 ((1 + ((0 : I) : ℝ)) * ‖(u : E₂)‖)) • (u : E₂) = u
  rw [Set.Icc.coe_zero, add_zero, one_mul, max_eq_left (mem_closedBall_zero_iff.1 u.2), div_one,
    one_smul]

/-- The collapse fixes the unit circle. -/
theorem collarCollapse_of_norm_eq_one (t : I) {u : closedBall (0 : E₂) 1} (hu : ‖(u : E₂)‖ = 1) :
    collarCollapse (t, u) = u := by
  refine Subtype.ext ?_
  show ((1 + (t : ℝ)) / max 1 ((1 + (t : ℝ)) * ‖(u : E₂)‖)) • (u : E₂) = u
  rw [hu, mul_one, max_eq_right (by linarith [t.2.1]),
    div_self (by linarith [t.2.1] : (1 : ℝ) + t ≠ 0), one_smul]

/-- The norm of a collapsed point. -/
theorem norm_collarCollapse (t : I) (u : closedBall (0 : E₂) 1) :
    ‖(collarCollapse (t, u) : E₂)‖ = min 1 ((1 + (t : ℝ)) * ‖(u : E₂)‖) := by
  have ht : (0 : ℝ) ≤ 1 + t := by linarith [t.2.1]
  show ‖((1 + (t : ℝ)) / max 1 ((1 + (t : ℝ)) * ‖(u : E₂)‖)) • (u : E₂)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht
    (zero_le_one.trans (le_max_left _ _))), div_mul_eq_mul_div]
  rcases le_total ((1 + (t : ℝ)) * ‖(u : E₂)‖) 1 with h | h
  · rw [max_eq_left h, div_one, min_eq_right h]
  · rw [max_eq_right h, min_eq_left h, div_self (zero_lt_one.trans_le h).ne']

/-- A point of the unit circle of the plane is the point of an element of the circle. -/
theorem exists_circlePlane_eq {u : E₂} (hu : ‖u‖ = 1) : ∃ z, Surface.circlePlane z = u := by
  refine ⟨⟨⟨u 0, u 1⟩, mem_sphere_zero_iff_norm.2 ?_⟩, PiLp.ext fun i => by fin_cases i <;> rfl⟩
  rw [← hu, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, Complex.norm_def, Complex.normSq_apply, sq, sq]

/-- The unit circle of the plane in the closed disc. -/
def circleDisc (z : Circle) : closedBall (0 : E₂) 1 :=
  ⟨Surface.circlePlane z, mem_closedBall_zero_iff.2 (Surface.norm_circlePlane z).le⟩

/-- A map of the standard surface, given on a piece and on the closing disc, that sends the piece
and a collar of the circle into simply connected pieces kills every loop. -/
theorem map_fundamentalGroup_eq_one_of_capped {W A S : Type*} [TopologicalSpace W]
    [TopologicalSpace A] [SimplyConnectedSpace A] [TopologicalSpace S] [CompactSpace S]
    [PathConnectedSpace S] {h : ℕ} (G : C(Surface.standard h, W)) {e : C(S, Surface.standard h)}
    (he : Injective e) {d : E₂ → Surface.standard h} (hd : IsOpenEmbedding d)
    (hde : range e = (d '' ball 0 1)ᶜ) {ιA : A → W} (hA : IsEmbedding ιA)
    (hGe : ∀ q, G (e q) ∈ range ιA) {b : closedBall (0 : E₂) 1 → W} (hb : IsEmbedding b)
    (hGd : ∀ u : closedBall (0 : E₂) 1, G (d u) = b u) (x : Surface.standard h)
    (c : FundamentalGroup (Surface.standard h) x) : FundamentalGroup.map G x c = 1 := by
  let D : C(closedBall (0 : E₂) 1, Surface.standard h) :=
    ⟨fun u => d u, hd.continuous.comp continuous_subtype_val⟩
  have hDi : Injective D := fun u v huv => Subtype.ext (hd.injective huv)
  have hcov : ∀ p, p ∈ range e ∨ p ∈ range D := fun p => by
    by_cases hp : p ∈ d '' ball 0 1
    · obtain ⟨u, hu, rfl⟩ := hp
      exact Or.inr ⟨⟨u, ball_subset_closedBall hu⟩, rfl⟩
    · exact Or.inl (hde.ge hp)
  have hnorm : ∀ q u, e q = D u → ‖(u : E₂)‖ = 1 := fun q u hqu => by
    refine le_antisymm (mem_closedBall_zero_iff.1 u.2) (not_lt.1 fun hlt => ?_)
    exact hde.le ⟨q, hqu⟩ ⟨u, mem_ball_zero_iff.2 hlt, rfl⟩
  -- the collapse of the collar, carried to the surface
  obtain ⟨R, hRe, hRD⟩ := exists_continuousMap_glue
    ((ContinuousMap.id I).prodMap e) ((ContinuousMap.id I).prodMap D)
    (eq_univ_of_forall fun ⟨t, p⟩ => (hcov p).imp (fun ⟨q, hq⟩ => ⟨(t, q), by simp [hq]⟩)
      fun ⟨u, hu⟩ => ⟨(t, u), by simp [hu]⟩)
    (fun p q hpq => Prod.ext (congrArg Prod.fst hpq :) (he (congrArg Prod.snd hpq :)))
    (fun p q hpq => Prod.ext (congrArg Prod.fst hpq :) (hDi (congrArg Prod.snd hpq :)))
    (e.comp ContinuousMap.snd) (D.comp ⟨collarCollapse, continuous_collarCollapse⟩)
    (fun ⟨t, q⟩ ⟨s, u⟩ hqu => by
      obtain ⟨rfl, hqu⟩ := Prod.ext_iff.1 hqu
      exact hqu.trans (congrArg D (collarCollapse_of_norm_eq_one t (hnorm q u hqu)).symm))
  have hRe' : ∀ t q, R (t, e q) = e q := fun t q => hRe (t, q)
  have hRD' : ∀ t u, R (t, D u) = D (collarCollapse (t, u)) := fun t u => hRD (t, u)
  have hR0 : ∀ p, R (0, p) = p := fun p => by
    rcases hcov p with ⟨q, rfl⟩ | ⟨u, rfl⟩
    · exact hRe' 0 q
    · rw [hRD', collarCollapse_zero]
  let G' : C(Surface.standard h, W) :=
    ⟨fun p => G (R (1, p)), G.continuous.comp (R.continuous.comp (by fun_prop))⟩
  let H : G.Homotopy G' :=
    { toContinuousMap := G.comp R
      map_zero_left := fun p => congrArg G (hR0 p)
      map_one_left := fun p => rfl }
  refine map_fundamentalGroup_eq_one_of_homotopy H (fun x c => ?_) x c
  -- the two open sets
  set U : Set (Surface.standard h) := (d '' closedBall 0 (1 / 2))ᶜ with hU
  set V : Set (Surface.standard h) := d '' ball 0 1 with hV
  have hUe : ∀ q, e q ∈ U := fun q hq =>
    hde.le (mem_range_self q) (image_mono (closedBall_subset_ball (by norm_num)) hq)
  have hUD : ∀ u, D u ∈ U ↔ 1 / 2 < ‖(u : E₂)‖ := fun u => by
    show ¬ d u ∈ d '' _ ↔ _
    rw [hd.injective.mem_set_image, mem_closedBall_zero_iff, not_le]
  have hUV : U ∩ V = d '' {v : E₂ | 1 / 2 < ‖v‖ ∧ ‖v‖ < 1} := by
    ext p
    constructor
    · rintro ⟨hp, v, hv, rfl⟩
      refine ⟨v, ⟨not_le.1 fun hle => hp ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩,
        mem_ball_zero_iff.1 hv⟩, rfl⟩
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      refine ⟨fun ⟨w, hw, hwv⟩ => ?_, v, mem_ball_zero_iff.2 h2, rfl⟩
      rw [hd.injective hwv, mem_closedBall_zero_iff] at hw
      linarith
  have hUVc : IsPathConnected (U ∩ V) := by
    rw [hUV]
    refine IsPathConnected.image ?_ hd.continuous
    have hrank : 1 < Module.rank ℝ E₂ := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have h1 : IsPathConnected ((Ioo (1 / 2 : ℝ) 1) ×ˢ sphere (0 : E₂) 1) :=
      ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by norm_num))).prod
        (isPathConnected_sphere hrank 0 zero_le_one)
    convert h1.image (f := fun p : ℝ × E₂ => p.1 • p.2) (by fun_prop) using 1
    ext v
    constructor
    · rintro ⟨hv1, hv2⟩
      have hv0 : ‖v‖ ≠ 0 := by linarith
      refine ⟨(‖v‖, ‖v‖⁻¹ • v), ⟨⟨hv1, hv2⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0]
      · show ‖v‖ • ‖v‖⁻¹ • v = v
        rw [smul_smul, mul_inv_cancel₀ hv0, one_smul]
    · rintro ⟨⟨r, w⟩, ⟨⟨hr1, hr2⟩, hw⟩, rfl⟩
      show 1 / 2 < ‖r • w‖ ∧ ‖r • w‖ < 1
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hw, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      exact ⟨hr1, hr2⟩
  have hR1 : ∀ u : closedBall (0 : E₂) 1, 1 / 2 < ‖(u : E₂)‖ → R (1, D u) ∈ range e :=
      fun u hu => by
    rw [hde, hRD']
    rintro ⟨v, hv, hvu⟩
    rw [hd.injective hvu, mem_ball_zero_iff, norm_collarCollapse, Set.Icc.coe_one,
      min_eq_left (by linarith)] at hv
    exact hv.false
  have hUc : IsPathConnected U := by
    obtain ⟨q₀⟩ : Nonempty S := inferInstance
    refine ⟨e q₀, hUe q₀, fun {p} hp => ?_⟩
    have hq : ∀ q, JoinedIn U (e q₀) (e q) := fun q =>
      ⟨(PathConnectedSpace.somePath q₀ q).map e.continuous, fun t => hUe _⟩
    rcases hcov p with ⟨q, rfl⟩ | ⟨u, rfl⟩
    · exact hq q
    · have hu := (hUD u).1 hp
      obtain ⟨q, hq1⟩ := hR1 u hu
      refine (hq q).trans (JoinedIn.symm ?_)
      refine ⟨⟨⟨fun t => R (t, D u), by fun_prop⟩, hR0 _, hq1.symm⟩, fun t => ?_⟩
      show R (t, D u) ∈ U
      rw [hRD', hUD, norm_collarCollapse, lt_min_iff]
      exact ⟨by norm_num, hu.trans_le (le_mul_of_one_le_left (norm_nonneg _)
        (by linarith [t.2.1]))⟩
  refine map_fundamentalGroup_eq_one_of_cover G'
    ((isCompact_closedBall _ _).image hd.continuous).isClosed.isOpen_compl
    (hd.isOpenMap _ isOpen_ball) ?_ hUc
    (((convex_ball 0 1).isPathConnected ⟨0, by simp⟩).image hd.continuous) hUVc
    (fun y => ?_) (fun y => ?_) x c
  · refine eq_univ_of_forall fun p => ?_
    by_cases hp : p ∈ U
    · exact Or.inl hp
    · obtain ⟨v, hv, rfl⟩ := not_not.1 hp
      exact Or.inr ⟨v, closedBall_subset_ball (by norm_num) hv, rfl⟩
  · refine map_fundamentalGroup_eq_one_of_mem_range _ hA (fun p => ?_) y
    show G (R (1, p.1)) ∈ range ιA
    rcases hcov p.1 with ⟨q, hq⟩ | ⟨u, hu⟩
    · rw [← hq, hRe']
      exact hGe q
    · have hu' := (hUD u).1 (hu ▸ p.2)
      obtain ⟨q, hq⟩ : R (1, p.1) ∈ range e := hu ▸ hR1 u hu'
      rw [← hq]
      exact hGe q
  · have : ContractibleSpace (closedBall (0 : E₂) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
    refine map_fundamentalGroup_eq_one_of_mem_range _ hb (fun p => ?_) y
    obtain ⟨v, hv, hvp⟩ := p.2
    refine ⟨collarCollapse (1, ⟨v, ball_subset_closedBall hv⟩), ?_⟩
    show b _ = G (R (1, p.1))
    rw [← hGd, ← hvp]
    exact congrArg G (hRD' 1 ⟨v, ball_subset_closedBall hv⟩).symm

/-- **A capped surface is a framed surface of every depth.** -/
theorem isFramedDerivedSurface_capped {W A B S : Type*} [TopologicalSpace W] [T2Space W]
    [TopologicalSpace A] [SimplyConnectedSpace A] [TopologicalSpace B] [TopologicalSpace S]
    {ιA : A → W} {ιB : B → W} (hA : IsClosedEmbedding ιA) (hB : IsClosedEmbedding ιB)
    (hcov : range ιA ∪ range ιB = univ) {h : ℕ} (hS : Surface.IsOfType S h 1 0)
    {c : Circle → S} (hc : Continuous c) (hci : Injective c)
    (hcb : ∀ z, ¬ Surface.IsPlanarAt (c z)) {Γ : S × E₂ → A} (hΓ : IsOpenEmbedding Γ)
    {Δ : closedBall (0 : E₂) 1 × E₂ → B} (hΔ : IsOpenEmbedding Δ)
    (hglue : ∀ z v, ιA (Γ (c z, v)) = ιB (Δ (circleDisc z, v)))
    (mA : ∀ q v, ιA (Γ (q, v)) ∈ range ιB → q ∈ range c)
    (mB : ∀ u v, ιB (Δ (u, v)) ∈ range ιA → ‖(u : E₂)‖ = 1) (n : ℕ) :
    IsFramedDerivedSurface n
      ((range fun q => ιA (Γ (q, 0))) ∪ range fun u => ιB (Δ (u, 0))) := by
  classical
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  have : CompactSpace (Surface.standard h) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard h)
  have : CompactSpace (closedBall (0 : E₂) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set L : Set W := (range fun q => ιA (Γ (q, 0))) ∪ range fun u => ιB (Δ (u, 0)) with hL
  have hac : Continuous fun q => ιA (Γ (q, (0 : E₂))) :=
    hA.continuous.comp (hΓ.continuous.comp (by fun_prop))
  have hbc : Continuous fun u => ιB (Δ (u, (0 : E₂))) :=
    hB.continuous.comp (hΔ.continuous.comp (by fun_prop))
  let a : C(S, L) := ⟨fun q => ⟨ιA (Γ (q, 0)), Or.inl ⟨q, rfl⟩⟩, hac.subtype_mk _⟩
  let b : C(closedBall (0 : E₂) 1, L) :=
    ⟨fun u => ⟨ιB (Δ (u, 0)), Or.inr ⟨u, rfl⟩⟩, hbc.subtype_mk _⟩
  have hai : Injective a := fun q q' e =>
    congrArg Prod.fst (hΓ.injective (hA.injective (congrArg Subtype.val e)))
  have hbi : Injective b := fun u u' e =>
    congrArg Prod.fst (hΔ.injective (hB.injective (congrArg Subtype.val e)))
  have hmeet : ∀ q u, a q = b u → ∃ z, q = c z ∧ u = circleDisc z := fun q u e => by
    obtain ⟨z, hz⟩ := exists_circlePlane_eq (mB u 0 ⟨_, congrArg Subtype.val e⟩)
    have hu : u = circleDisc z := Subtype.ext hz.symm
    refine ⟨z, hai (e.trans ?_), hu⟩
    rw [hu]
    exact Subtype.ext (hglue z 0).symm
  -- the surface is the standard one
  obtain ⟨e, d, -, he, hd, hde, hed, -⟩ := hS.exists_embedding_compl_disc_of_circles
    (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl (Surface.standard h)))
    (c := fun _ => c) (fun _ => hc) (fun _ => hci) (fun _ => hcb)
    (fun i j hij => absurd (Fin.ext (by omega)) hij)
    (γ := fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0)
  let eC : C(S, Surface.standard h) := ⟨e, he.continuous⟩
  let D : C(closedBall (0 : E₂) 1, Surface.standard h) :=
    ⟨fun u => d u, hd.continuous.comp continuous_subtype_val⟩
  have hDc : ∀ z, D (circleDisc z) = e (c z) := fun z => (hed z).symm
  have hnorm : ∀ q u, e q = D u → ∃ z, q = c z ∧ u = circleDisc z := fun q u equ => by
    have h1 : ‖(u : E₂)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 u.2) (not_lt.1 fun hlt =>
        hde.le ⟨q, equ⟩ ⟨u, mem_ball_zero_iff.2 hlt, rfl⟩)
    obtain ⟨z, hz⟩ := exists_circlePlane_eq h1
    have hu : u = circleDisc z := Subtype.ext hz.symm
    refine ⟨z, he.injective ?_, hu⟩
    rw [equ, hu, hDc]
  have hcovP : range eC ∪ range D = univ := eq_univ_of_forall fun p => by
    by_cases hp : p ∈ d '' ball 0 1
    · obtain ⟨u, hu, rfl⟩ := hp
      exact Or.inr ⟨⟨u, ball_subset_closedBall hu⟩, rfl⟩
    · exact Or.inl (hde.ge hp)
  obtain ⟨G, hGe, hGD⟩ := exists_continuousMap_glue eC D hcovP he.injective
    (fun u v e => Subtype.ext (hd.injective e)) a b fun q u equ => by
      obtain ⟨z, rfl, rfl⟩ := hnorm q u equ
      exact Subtype.ext (hglue z 0)
  have hGi : Injective G := fun p p' hpp => by
    rcases hcovP.symm.subset (mem_univ p) with ⟨q, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases hcovP.symm.subset (mem_univ p') with ⟨q', rfl⟩ | ⟨u', rfl⟩ <;>
      simp only [hGe, hGD] at hpp
    · exact congrArg eC (hai hpp)
    · obtain ⟨z, rfl, rfl⟩ := hmeet _ _ hpp
      exact (hDc z).symm
    · obtain ⟨z, rfl, rfl⟩ := hmeet _ _ hpp.symm
      exact hDc z
    · exact congrArg D (hbi hpp)
  have hGs : Surjective G := by
    rintro ⟨x, ⟨q, rfl⟩ | ⟨u, rfl⟩⟩
    exacts [⟨eC q, hGe q⟩, ⟨D u, hGD u⟩]
  let φ : Surface.standard h ≃ₜ L :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hGi, hGs⟩) G.continuous
  refine ⟨⟨h, Surface.isOfType_of_homeomorph_standard φ.symm⟩, ?_, fun x => ?_⟩
  · -- the tube
    have hae : IsClosedEmbedding a := a.continuous.isClosedEmbedding hai
    have hbe : IsClosedEmbedding b := b.continuous.isClosedEmbedding hbi
    let P₁ : Set (L × E₂) := range a ×ˢ univ
    let P₂ : Set (L × E₂) := range b ×ˢ univ
    let f₁ : P₁ ≃ₜ S × E₂ := (Homeomorph.Set.prod _ _).trans
      (hae.isEmbedding.toHomeomorph.symm.prodCongr (Homeomorph.Set.univ E₂))
    let f₂ : P₂ ≃ₜ closedBall (0 : E₂) 1 × E₂ := (Homeomorph.Set.prod _ _).trans
      (hbe.isEmbedding.toHomeomorph.symm.prodCongr (Homeomorph.Set.univ E₂))
    have hf₁ : ∀ p : P₁, a (f₁ p).1 = p.1.1 := fun p =>
      congrArg Subtype.val (hae.isEmbedding.toHomeomorph.apply_symm_apply ⟨p.1.1, p.2.1⟩)
    have hf₂ : ∀ p : P₂, b (f₂ p).1 = p.1.1 := fun p =>
      congrArg Subtype.val (hbe.isEmbedding.toHomeomorph.apply_symm_apply ⟨p.1.1, p.2.1⟩)
    have hmem : ∀ p : L × E₂, p ∉ P₁ → p ∈ P₂ := fun p hp => by
      rcases p.1.2 with ⟨q, hq⟩ | ⟨u, hu⟩
      · exact absurd ⟨⟨q, Subtype.ext hq⟩, mem_univ _⟩ hp
      · exact ⟨⟨u, Subtype.ext hu⟩, mem_univ _⟩
    let ν : L × E₂ → W := fun p =>
      if hp : p ∈ P₁ then ιA (Γ (f₁ ⟨p, hp⟩)) else ιB (Δ (f₂ ⟨p, hmem p hp⟩))
    have e₁ : ∀ p : P₁, ν p = ιA (Γ (f₁ p)) := fun p => dif_pos p.2
    have e₂ : ∀ p : P₂, ν p = ιB (Δ (f₂ p)) := fun p => by
      by_cases hp : p.1 ∈ P₁
      · obtain ⟨z, hq, hu⟩ := hmeet _ _ ((hf₁ ⟨p.1, hp⟩).trans (hf₂ p).symm)
        rw [e₁ ⟨p.1, hp⟩, show f₁ ⟨p.1, hp⟩ = (c z, p.1.2) from Prod.ext hq rfl,
          show f₂ p = (circleDisc z, p.1.2) from Prod.ext hu rfl]
        exact hglue z _
      · exact dif_neg hp
    refine ⟨ν, isOpenEmbedding_of_two_pieces hA hB hcov
      (hae.isClosed_range.prod isClosed_univ) (hbe.isClosed_range.prod isClosed_univ)
      (eq_univ_of_forall fun p => or_iff_not_imp_left.2 (hmem p))
      (hΓ.comp f₁.isOpenEmbedding) (hΔ.comp f₂.isOpenEmbedding) e₁ e₂
      (fun p hp => ?_) (fun p hp => ?_), fun s => ?_⟩
    · by_contra hn
      rw [e₂ ⟨p, hmem p hn⟩] at hp
      obtain ⟨z, hz⟩ := exists_circlePlane_eq (mB _ _ hp)
      refine hn ⟨⟨c z, ?_⟩, mem_univ _⟩
      rw [← hf₂ ⟨p, hmem p hn⟩,
        show (f₂ ⟨p, hmem p hn⟩).1 = circleDisc z from Subtype.ext hz.symm]
      exact Subtype.ext (hglue z 0)
    · by_cases hn : p ∈ P₁
      · rw [e₁ ⟨p, hn⟩] at hp
        obtain ⟨z, hz⟩ := mA _ _ hp
        refine ⟨⟨circleDisc z, ?_⟩, mem_univ _⟩
        rw [← hf₁ ⟨p, hn⟩, show (f₁ ⟨p, hn⟩).1 = c z from hz.symm]
        exact Subtype.ext (hglue z 0).symm
      · exact hmem p hn
    · by_cases hn : (s, (0 : E₂)) ∈ P₁
      · rw [e₁ ⟨_, hn⟩]
        exact congrArg Subtype.val (hf₁ ⟨_, hn⟩)
      · rw [e₂ ⟨_, hmem _ hn⟩]
        exact congrArg Subtype.val (hf₂ ⟨_, hmem _ hn⟩)
  · -- the loops
    let G' : C(Surface.standard h, W) := ⟨fun p => G p, continuous_subtype_val.comp G.continuous⟩
    have hG' := map_fundamentalGroup_eq_one_of_capped G' (e := eC) he.injective hd hde
      hA.isEmbedding (fun q => ⟨Γ (q, 0), (congrArg Subtype.val (hGe q)).symm⟩)
      (b := fun u => (b u : W))
      (hbc.isClosedEmbedding fun u u' e => hbi (Subtype.ext e)).isEmbedding
      (fun u => congrArg Subtype.val (hGD u))
    rintro _ ⟨l, rfl⟩
    have key : ∀ k : C(L, W), k = G'.comp (φ.symm : C(L, Surface.standard h)) →
        FundamentalGroup.map k x l = 1 := by
      rintro k rfl
      rw [FundamentalGroup.map_comp_apply]
      exact hG' _ _
    rw [key _ (ContinuousMap.ext fun y => congrArg Subtype.val (φ.apply_symm_apply y).symm)]
    exact one_mem _

end TopManifold

end
