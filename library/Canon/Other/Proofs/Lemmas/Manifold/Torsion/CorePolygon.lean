import Canon.Other.Proofs.Lemmas.Manifold.Torsion.GluedSpider
import Canon.Other.Proofs.Manifold.LoopHomology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.ExtendFrom

/-!
# Embedded circles made of cells

An embedded circle in a CW space that contains each open cell it meets is a polygon: vertices and
edges follow each other cyclically, and the class of the circle is the sum of its edges.

## Main results

* `Canon.not_injective_circle_of_one_lt_rank`: a line is the widest space that injects in a
  circle.
* `Canon.exists_polygon`: the polygon of an embedded circle made of cells.
* `Canon.EulerSpider.hurewiczHom_prod_endClass`: round a polygon of glued edges the classes at
  the heads multiply to the class of the circle.
-/

noncomputable section

open Metric Set Topology Filter
open scoped Real

namespace Canon

/-- No space of dimension two or more injects continuously in the circle. -/
theorem not_injective_circle_of_one_lt_rank {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (hE : 1 < Module.rank ℝ E)
    {F : E → Circle} (hF : Continuous F) : ¬ Function.Injective F := by
  intro hinj
  have hne : ∀ y, y ≠ 0 → (F y : ℂ) ≠ F 0 := fun y hy h => hy (hinj (Subtype.ext h))
  have hn1 : ∀ y, ‖-((F y : ℂ) / F 0)‖ = 1 := fun y => by simp [Circle.norm_coe]
  let φ : E → ℝ := fun y => Complex.arg (-((F y : ℂ) / F 0))
  have hφi : InjOn φ {0}ᶜ := fun y _ y' _ h => by
    have := Complex.ext_norm_arg ((hn1 y).trans (hn1 y').symm) h
    exact hinj (Subtype.ext ((div_left_inj' (by simp)).1 (neg_injective this)))
  have hφc : ContinuousOn φ {0}ᶜ := fun y hy => by
    refine (ContinuousAt.comp (Complex.continuousAt_arg ?_) (by fun_prop)).continuousWithinAt
    rw [Complex.mem_slitPlane_iff]
    by_contra! h
    set w := -((F y : ℂ) / F 0) with hw
    have hre : w.re = -1 := by
      have h1 := hn1 y
      rw [← hw, ← Complex.re_add_im w, h.2] at h1
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos h.1] at h1
      linarith
    have hw1 : w = -1 := Complex.ext (by simpa using hre) (by simpa using h.2)
    rw [hw, neg_inj, div_eq_one_iff_eq (by simp)] at hw1
    exact hne y hy hw1
  have hconn : ∀ {s : Set E}, s.Countable → IsPreconnected sᶜ := fun hs =>
    (hs.isPathConnected_compl_of_one_lt_rank hE).isConnected.isPreconnected
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  obtain ⟨y₁, h₁⟩ := exists_ne (0 : E)
  have h₂ : (2 : ℝ) • y₁ ≠ 0 := smul_ne_zero two_ne_zero h₁
  have h12 : φ y₁ ≠ φ ((2 : ℝ) • y₁) := fun h => h₁ (by
    have := hφi h₁ h₂ h
    rwa [two_smul, left_eq_add] at this)
  suffices H : ∀ a b, a ≠ (0 : E) → b ≠ 0 → φ a < φ b → False by
    rcases lt_or_gt_of_ne h12 with h | h
    exacts [H _ _ h₁ h₂ h, H _ _ h₂ h₁ h]
  intro a b ha hb hab
  obtain ⟨c, hc, hce⟩ := (hconn (countable_singleton (0 : E))).intermediate_value ha hb hφc
    (show (φ a + φ b) / 2 ∈ Icc (φ a) (φ b) from ⟨by linarith, by linarith⟩)
  have hca : a ∉ ({0, c} : Set E) := by
    rintro (h | h)
    exacts [ha h, (by subst h; linarith : False)]
  have hcb : b ∉ ({0, c} : Set E) := by
    rintro (h | h)
    exacts [hb h, (by subst h; linarith : False)]
  obtain ⟨d, hd, hde⟩ := (hconn ((countable_singleton c).insert 0)).intermediate_value hca hcb
    (hφc.mono fun y hy => fun h => hy (Or.inl h))
    (show φ c ∈ Icc (φ a) (φ b) from ⟨by linarith, by linarith⟩)
  exact hd (Or.inr (hφi (fun h => hd (Or.inl h)) hc hde))

namespace Hurewicz

variable {X : Type} [TopologicalSpace X]

/-- The class of a path depends on the map alone. -/
theorem pathClass_eq_of_apply_eq {a b a' b' : X} {p : Path a b} {q : Path a' b'}
    (h : ∀ t, p t = q t) : pathClass p = pathClass q :=
  congrArg class' (ContinuousMap.ext fun _ => h _)

theorem pathClass_cast {a b a' b' : X} (p : Path a b) (ha : a' = a) (hb : b' = b) :
    pathClass (p.cast ha hb) = pathClass p :=
  pathClass_eq_of_apply_eq fun _ => rfl

end Hurewicz

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)]

theorem openCell_zero_eq (v : Cell X 0) :
    RelCWComplex.openCell (C := (univ : Set X)) 0 v = {cellCenter 0 v} := by
  rw [RelCWComplex.openCell_zero_eq_singleton]
  exact congrArg _ (congrArg (RelCWComplex.map (C := (univ : Set X)) 0 v) (Subsingleton.elim _ _))

theorem cellCenter_notMem_openCell_one (v : Cell X 0) (e : Cell X 1) :
    cellCenter 0 v ∉ RelCWComplex.openCell (C := (univ : Set X)) 1 e := fun h =>
  Set.disjoint_left.1
    (RelCWComplex.disjoint_openCell_of_ne (C := (univ : Set X))
      (fun h => Nat.zero_ne_one (Sigma.mk.inj_iff.1 h).1 : (⟨0, v⟩ : Σ n, Cell X n) ≠ ⟨1, e⟩))
    (cellCenter_mem_openCell ⟨0, v⟩) h

/-- The ends of an edge are vertices. -/
theorem exists_cellMap_cubeEnd_eq (e : Cell X 1) (u : ℤˣ) :
    ∃ v : Cell X 0, cellMap 1 e (cubeEnd u) = cellCenter 0 v := by
  obtain ⟨x, y, h⟩ := CWComplex.exists_cellFrontier_one_eq (C := (univ : Set X)) e
  have hmem : cellMap 1 e (cubeEnd u) ∈ RelCWComplex.cellFrontier (C := (univ : Set X)) 1 e :=
    ⟨cubeEnd u, by rcases Int.units_eq_one_or u with rfl | rfl <;> simp [cubeEnd], rfl⟩
  rw [h, RelCWComplex.closedCell_zero_eq_singleton,
    RelCWComplex.closedCell_zero_eq_singleton] at hmem
  rcases hmem with hx | hy
  · exact ⟨x, hx.trans (congrArg _ (Subsingleton.elim _ _))⟩
  · exact ⟨y, hy.trans (congrArg _ (Subsingleton.elim _ _))⟩

/-- A point of a closed edge is a vertex or lies in the open edge. -/
theorem mem_closedCell_one {e : Cell X 1} {p : X}
    (hp : p ∈ RelCWComplex.closedCell (C := (univ : Set X)) 1 e) :
    p ∈ RelCWComplex.openCell (C := (univ : Set X)) 1 e ∨
      ∃ v : Cell X 0, p = cellCenter 0 v := by
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell,
    RelCWComplex.cellFrontier_one_eq] at hp
  rcases hp with ⟨z, hz, rfl⟩ | hp
  · rcases hz with rfl | rfl
    · obtain ⟨v, hv⟩ := exists_cellMap_cubeEnd_eq e (-1)
      exact Or.inr ⟨v, (congrArg _ (funext fun _ => by simp [cubeEnd])).trans hv⟩
    · obtain ⟨v, hv⟩ := exists_cellMap_cubeEnd_eq e 1
      exact Or.inr ⟨v, (congrArg _ (funext fun _ => by simp [cubeEnd])).trans hv⟩
  · exact Or.inl hp

/-- A path between the ends of an edge in the closed cell is homologous to the two halves. -/
theorem pathClass_map_cellMap (e : Cell X 1) (u : ℤˣ) (q : Path (cubeEnd (-u)) (cubeEnd u)) :
    Hurewicz.pathClass (q.map (cellMap 1 e).continuous) =
      Hurewicz.pathClass (halfEdge e (-u)) - Hurewicz.pathClass (halfEdge e u) := by
  have : ContractibleSpace (closedBall (0 : Fin 1 → ℝ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let half : ∀ w : ℤˣ,
      Path (cubeEnd w) ⟨(0 : Fin 1 → ℝ), mem_closedBall_self zero_le_one⟩ := fun w =>
    { toFun := fun t => ⟨_, smul_cubeEnd_mem w t⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := by simp
      target' := by simp }
  have hhalf : ∀ w, Hurewicz.pathClass ((half w).map (cellMap 1 e).continuous) =
      Hurewicz.pathClass (halfEdge e w) := fun w => Hurewicz.pathClass_eq_of_apply_eq fun _ => rfl
  rw [Hurewicz.pathClass_homotopic ((SimplyConnectedSpace.paths_homotopic q
      ((half (-u)).trans (half u).symm)).map (cellMap 1 e)),
    Path.map_trans, Hurewicz.pathClass_trans, ← Path.map_symm, Hurewicz.pathClass_symm,
    hhalf, hhalf,
    sub_eq_add_neg]

variable [T2Space X] [RelCWComplex.Finite (univ : Set X)]

/-- An injective arc with vertices at its ends and none in its interior runs once along one edge.
-/
theorem exists_edge_of_arc {f : ℝ → X} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hfi : InjOn f (Ioo a b))
    (hmem : ∀ t ∈ Ioo a b, ∃ e : Cell X 1,
      f t ∈ RelCWComplex.openCell (C := (univ : Set X)) 1 e)
    {va vb : Cell X 0} (ha : f a = cellCenter 0 va) (hb : f b = cellCenter 0 vb) :
    ∃ (e : Cell X 1) (u : ℤˣ), RelCWComplex.openCell (C := (univ : Set X)) 1 e = f '' Ioo a b ∧
      cellMap 1 e (cubeEnd (-u)) = cellCenter 0 va ∧ cellMap 1 e (cubeEnd u) = cellCenter 0 vb ∧
      Hurewicz.pathClass ((Path.segment a b).map hf) =
        Hurewicz.pathClass (halfEdge e (-u)) - Hurewicz.pathClass (halfEdge e u) := by
  have hnv : ∀ t ∈ Ioo a b, ∀ v : Cell X 0, f t ≠ cellCenter 0 v := fun t ht v h => by
    obtain ⟨e, he⟩ := hmem t ht
    exact cellCenter_notMem_openCell_one v e (h ▸ he)
  obtain ⟨m, hm⟩ := exists_between hab
  obtain ⟨e, he⟩ := hmem m hm
  have hin : ∀ t ∈ Ioo a b, f t ∈ RelCWComplex.openCell (C := (univ : Set X)) 1 e := by
    by_contra! hout
    obtain ⟨t₁, ht₁, hout⟩ := hout
    have : Finite (Cell X 1) :=
      Finite.of_injective (Sigma.mk (β := fun n => Cell X n) 1) sigma_mk_injective
    let B : Set X := ⋃ e' : {e' : Cell X 1 // e' ≠ e},
      RelCWComplex.closedCell (C := (univ : Set X)) 1 e'.1
    have hB : IsClosed B := isClosed_iUnion_of_finite fun _ => RelCWComplex.isClosed_closedCell
    have hsplit : ∀ t ∈ Ioo a b, f t ∈ RelCWComplex.openCell (C := (univ : Set X)) 1 e ∨
        f t ∈ B := fun t ht => by
      obtain ⟨e', he'⟩ := hmem t ht
      by_cases h : e' = e
      · exact Or.inl (h ▸ he')
      · exact Or.inr (mem_iUnion.2 ⟨⟨e', h⟩, RelCWComplex.openCell_subset_closedCell _ _ he'⟩)
    obtain ⟨t, ht, ht1, ht2⟩ := isPreconnected_closed_iff.1 isPreconnected_Ioo
      (f ⁻¹' RelCWComplex.closedCell (C := (univ : Set X)) 1 e) (f ⁻¹' B)
      (RelCWComplex.isClosed_closedCell.preimage hf) (hB.preimage hf)
      (fun t ht => (hsplit t ht).imp_left (RelCWComplex.openCell_subset_closedCell _ _ ·))
      ⟨m, hm, RelCWComplex.openCell_subset_closedCell _ _ he⟩
      ⟨t₁, ht₁, (hsplit t₁ ht₁).resolve_left hout⟩
    obtain ⟨⟨e', he'⟩, ht3⟩ := mem_iUnion.1 ht2
    rcases mem_closedCell_one ht1 with h1 | ⟨v, hv⟩
    · rcases mem_closedCell_one ht3 with h2 | ⟨v, hv⟩
      · exact he' (eq_of_heq (Sigma.mk.inj_iff.1 (RelCWComplex.eq_of_not_disjoint_openCell
          (Set.not_disjoint_iff.2 ⟨_, h2, h1⟩))).2)
      · exact hnv t ht v hv
    · exact hnv t ht v hv
  let g : ℝ → ℝ := fun t => cellCoord ⟨1, e⟩ (f t) 0
  have hgmem : ∀ t ∈ Ioo a b, g t ∈ Ioo (-1 : ℝ) 1 := fun t ht => by
    have h := cellCoord_mem_ball (a := ⟨1, e⟩) (hin t ht)
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos] at h
    exact abs_lt.1 (h 0)
  have hgval : ∀ t ∈ Ioo a b, ∀ h, cellMap 1 e ⟨fun _ => g t, h⟩ = f t := fun t ht h => by
    have heq : (fun _ => g t) = cellCoord ⟨1, e⟩ (f t) :=
      funext fun i => congrArg _ (Subsingleton.elim 0 i)
    exact (congrArg _ (Subtype.ext heq)).trans
      (cellMap_cellCoord (a := ⟨1, e⟩) (hin t ht) (heq ▸ h))
  have hcoord : ∀ w ∈ Ioo (-1 : ℝ) 1, ((fun _ => w) : Fin 1 → ℝ) ∈ ball (0 : Fin 1 → ℝ) 1 :=
    fun w hw => by
      rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
      exact fun _ => abs_lt.2 hw
  have hgc : ContinuousOn g (Ioo a b) :=
    (continuous_apply 0).comp_continuousOn
      ((RelCWComplex.continuousOn_symm (C := (univ : Set X)) 1 e).comp hf.continuousOn fun t ht =>
        mem_target_of_mem_openCell (a := ⟨1, e⟩) (hin t ht))
  have hgi : InjOn g (Ioo a b) := fun s hs t ht h => by
    refine hfi hs ht ?_
    have hb' := ball_subset_closedBall (hcoord _ (hgmem s hs))
    rw [← hgval s hs hb', ← hgval t ht (ball_subset_closedBall (hcoord _ (hgmem t ht)))]
    exact congrArg _ (Subtype.ext (funext fun _ => h))
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, StrictMonoOn (fun t => ((u : ℤ) : ℝ) * g t) (Ioo a b) := by
    rcases hgc.strictMonoOn_of_injOn_Ioo hab hgi with h | h
    · exact ⟨1, fun s hs t ht hst => by simpa using h hs ht hst⟩
    · exact ⟨-1, fun s hs t ht hst => by simpa using h hs ht hst⟩
  have huu : ((u : ℤ) : ℝ) * (u : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have habs : ∀ w : ℝ, w ∈ Icc (-1 : ℝ) 1 → ((u : ℤ) : ℝ) * w ∈ Icc (-1 : ℝ) 1 := fun w hw => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> constructor <;> simp <;> linarith [hw.1, hw.2]
  have habs' : ∀ w : ℝ, w ∈ Ioo (-1 : ℝ) 1 → ((u : ℤ) : ℝ) * w ∈ Ioo (-1 : ℝ) 1 := fun w hw => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> constructor <;> simp <;> linarith [hw.1, hw.2]
  let h : ℝ → ℝ := fun t => ((u : ℤ) : ℝ) * g t
  have hh : ∀ t ∈ Ioo a b, h t ∈ Ioo (-1 : ℝ) 1 := fun t ht => habs' _ (hgmem t ht)
  have hbelow : BddBelow (h '' Ioo a b) := ⟨-1, by rintro _ ⟨t, ht, rfl⟩; exact (hh t ht).1.le⟩
  have habove : BddAbove (h '' Ioo a b) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hh t ht).2.le⟩
  have hne : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
  have hA := hu.monotoneOn.tendsto_nhdsWithin_Ioo_right hne hbelow
  have hB := hu.monotoneOn.tendsto_nhdsWithin_Ioo_left hne habove
  set G : ℝ → ℝ := extendFrom (Ioo a b) h with hG
  have hhc : ContinuousOn h (Ioo a b) := continuousOn_const.mul hgc
  have hGc : ContinuousOn G (Icc a b) := continuousOn_Icc_extendFrom_Ioo hhc hA hB
  have hGh : ∀ t ∈ Ioo a b, G t = h t := extendFrom_extends hhc
  have hGmem : ∀ t ∈ Icc a b, G t ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    have hsub : G '' closure (Ioo a b) ⊆ Icc (-1 : ℝ) 1 := by
      refine ((closure_Ioo hab.ne).symm ▸ hGc : ContinuousOn G (closure (Ioo a b))).image_closure
        |>.trans (closure_minimal ?_ isClosed_Icc)
      rintro _ ⟨s, hs, rfl⟩
      exact hGh s hs ▸ Ioo_subset_Icc_self (hh s hs)
    rw [closure_Ioo hab.ne] at hsub
    exact hsub ⟨t, ht, rfl⟩
  let k : ℝ → Fin 1 → ℝ := fun t _ => ((u : ℤ) : ℝ) * G t
  have hk : ∀ t ∈ Icc a b, k t ∈ closedBall (0 : Fin 1 → ℝ) 1 := fun t ht => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun _ => abs_le.2 (habs _ (hGmem t ht))
  have hkc : ContinuousOn k (Icc a b) := continuousOn_pi.2 fun _ => continuousOn_const.mul hGc
  have hfk : EqOn f (fun t => RelCWComplex.map (C := (univ : Set X)) 1 e (k t)) (Icc a b) := by
    have hmc : ContinuousOn (fun t => RelCWComplex.map (C := (univ : Set X)) 1 e (k t))
        (Icc a b) :=
      (RelCWComplex.continuousOn (C := (univ : Set X)) 1 e).comp hkc fun t ht => hk t ht
    refine Set.EqOn.of_subset_closure (fun t ht => ?_) hf.continuousOn hmc Ioo_subset_Icc_self
      (closure_Ioo hab.ne).ge
    have hkt : k t = fun _ => g t := funext fun _ => by
      simp only [k, hGh t ht, h, ← mul_assoc, huu, one_mul]
    show f t = RelCWComplex.map (C := (univ : Set X)) 1 e (k t)
    rw [hkt]
    exact (hgval t ht (ball_subset_closedBall (hcoord _ (hgmem t ht)))).symm
  -- the extension reaches the ends of the interval, as the ends of the arc are vertices
  have hend : ∀ t ∈ Icc a b, ∀ v : Cell X 0, f t = cellCenter 0 v → G t = -1 ∨ G t = 1 := by
    intro t ht v hv
    by_contra! hne
    refine cellCenter_notMem_openCell_one v e ?_
    rw [← hv, hfk ht]
    exact ⟨k t, hcoord _ (habs' _ ⟨lt_of_le_of_ne (hGmem t ht).1 hne.1.symm,
      lt_of_le_of_ne (hGmem t ht).2 hne.2⟩), rfl⟩
  have hGa : G a = -1 := by
    refine (hend a (left_mem_Icc.2 hab.le) va ha).resolve_right fun h1 => ?_
    have := csInf_le hbelow (mem_image_of_mem h hm)
    rw [hG, eq_lim_at_left_extendFrom_Ioo hab hA] at h1
    linarith [(hh m hm).2]
  have hGb : G b = 1 := by
    refine (hend b (right_mem_Icc.2 hab.le) vb hb).resolve_left fun h1 => ?_
    have := le_csSup habove (mem_image_of_mem h hm)
    rw [hG, eq_lim_at_right_extendFrom_Ioo hab hB] at h1
    linarith [(hh m hm).1]
  have hka : k a = (cubeEnd (-u) : Fin 1 → ℝ) := funext fun _ => by simp [k, cubeEnd, hGa]
  have hkb : k b = (cubeEnd u : Fin 1 → ℝ) := funext fun _ => by simp [k, cubeEnd, hGb]
  refine ⟨e, u, ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ (image_subset_iff.2 hin)
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos] at hz
    obtain ⟨t, ht, htz⟩ := intermediate_value_Ioo hab.le hGc
      (show ((u : ℤ) : ℝ) * z 0 ∈ Ioo (G a) (G b) by
        rw [hGa, hGb]; exact habs' _ (abs_lt.1 (hz 0)))
    refine ⟨t, ht, (hfk (Ioo_subset_Icc_self ht)).trans (congrArg _ (funext fun i => ?_))⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [k, htz, ← mul_assoc, huu, one_mul]
  · exact ((congrArg (RelCWComplex.map (C := (univ : Set X)) 1 e) hka.symm).trans
      (hfk (left_mem_Icc.2 hab.le)).symm).trans ha
  · exact ((congrArg (RelCWComplex.map (C := (univ : Set X)) 1 e) hkb.symm).trans
      (hfk (right_mem_Icc.2 hab.le)).symm).trans hb
  · have hseg : ∀ t : unitInterval, AffineMap.lineMap a b (t : ℝ) ∈ Icc a b := fun t =>
      segment_eq_Icc hab.le ▸ segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ t.2
    let q : Path (cubeEnd (-u)) (cubeEnd u) :=
      { toFun := fun t => ⟨k (AffineMap.lineMap a b (t : ℝ)), hk _ (hseg t)⟩
        continuous_toFun := Continuous.subtype_mk
          (hkc.comp_continuous (Path.segment a b).continuous hseg) _
        source' := Subtype.ext (by simpa using hka)
        target' := Subtype.ext (by simpa using hkb) }
    rw [← pathClass_map_cellMap e u q]
    exact Hurewicz.pathClass_eq_of_apply_eq fun t => hfk (hseg t)

/-- An embedded circle that contains each open cell it meets is a polygon, along which it runs
from the tail to the head of each edge, and its class is the sum of the edges so directed. -/
theorem exists_polygon (δ : C(Circle, X)) (hδ : Function.Injective δ)
    (hsub : ∀ a : Σ n, Cell X n,
      (RelCWComplex.openCell (C := (univ : Set X)) a.1 a.2 ∩ range δ).Nonempty →
        RelCWComplex.openCell (C := (univ : Set X)) a.1 a.2 ⊆ range δ) :
    ∃ (n : ℕ) (_ : 0 < n) (v : Fin n → Cell X 0) (e : Fin n → Cell X 1) (u : Fin n → ℤˣ)
      (ht : ∀ j, cellMap 1 (e j) (cubeEnd (-u j)) = cellCenter 0 (v j))
      (hh : ∀ j, cellMap 1 (e j) (cubeEnd (u j)) = cellCenter 0 (v (finRotate n j))),
      Function.Injective v ∧ Function.Injective e ∧
      (∀ a : Σ n, Cell X n, RelCWComplex.openCell (C := (univ : Set X)) a.1 a.2 ⊆ range δ ↔
        (∃ j, a = ⟨0, v j⟩) ∨ ∃ j, a = ⟨1, e j⟩) ∧
      (∀ j, ∃ a b : ℝ, a < b ∧ b ≤ a + 1 ∧
        RelCWComplex.openCell (C := (univ : Set X)) 1 (e j) =
          (fun t => δ (Circle.exp (2 * π * t))) '' Ioo a b ∧
        δ (Circle.exp (2 * π * a)) = cellCenter 0 (v j) ∧
        δ (Circle.exp (2 * π * b)) = cellCenter 0 (v (finRotate n j))) ∧
      EulerChain.homologyClassHom (loopHomologyClass δ) = ∑ j, (Hurewicz.quotientClass
          (Path.Homotopic.Quotient.mk ((halfEdge (e j) (-u j)).cast (ht j).symm rfl)) -
        Hurewicz.quotientClass
          (Path.Homotopic.Quotient.mk ((halfEdge (e j) (u j)).cast (hh j).symm rfl))) := by
  classical
  set f : ℝ → X := fun t => δ (Circle.exp (2 * π * t)) with hfdef
  have hf : Continuous f := by fun_prop
  have hfrange : range f = range δ := by
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, rfl⟩) (range_subset_iff.2 fun w => ?_)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    exact ⟨θ / (2 * π), congrArg δ (congrArg Circle.exp (by field_simp))⟩
  have hfeq : ∀ s t, f s = f t ↔ ∃ m : ℤ, s = t + m := fun s t => by
    rw [hfdef, hδ.eq_iff, Circle.exp_eq_exp]
    refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
    have hπ : (0 : ℝ) < 2 * π := by positivity
    nlinarith
  have hfp : ∀ t (m : ℤ), f (t + m) = f t := fun t m => (hfeq _ _).2 ⟨m, rfl⟩
  have hfi : ∀ {s t : ℝ}, |s - t| < 1 → f s = f t → s = t := fun {s t} hst h => by
    obtain ⟨m, rfl⟩ := (hfeq s t).1 h
    rw [add_sub_cancel_left, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hst
    simp [hst]
  -- each point of the circle lies in a vertex or an edge
  have hcell : ∀ p ∈ range δ, (∃ v : Cell X 0, p = cellCenter 0 v) ∨
      ∃ e : Cell X 1, p ∈ RelCWComplex.openCell (C := (univ : Set X)) 1 e := by
    intro p hp
    obtain ⟨m, a, hpa⟩ : ∃ m a, p ∈ RelCWComplex.openCell (C := (univ : Set X)) m a := by
      simpa [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))] using mem_univ p
    rcases m with _ | _ | m
    · rw [openCell_zero_eq] at hpa
      exact Or.inl ⟨a, hpa⟩
    · exact Or.inr ⟨a, hpa⟩
    exfalso
    have hs := hsub ⟨m + 2, a⟩ ⟨p, hpa, hp⟩
    let j : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ := fun y => (Homeomorph.unitBall y).1
    have hj : ∀ y, RelCWComplex.map (C := (univ : Set X)) (m + 2) a (j y) ∈ range δ := fun y =>
      hs ⟨j y, (Homeomorph.unitBall y).2, rfl⟩
    choose F hF using hj
    have hFc : Continuous F := by
      rw [(δ.continuous.isClosedEmbedding hδ).isEmbedding.continuous_iff]
      rw [show (δ : Circle → X) ∘ F = _ from funext hF]
      exact ((RelCWComplex.continuousOn (C := (univ : Set X)) (m + 2) a).mono
        ball_subset_closedBall).comp_continuous (by fun_prop)
        fun y => (Homeomorph.unitBall y).2
    refine not_injective_circle_of_one_lt_rank ?_ hFc fun y y' h => ?_
    · simp only [rank_fun', Fintype.card_fin]
      exact_mod_cast (show 1 < m + 2 by omega)
    · refine Homeomorph.unitBall.injective (Subtype.ext ?_)
      refine (RelCWComplex.map (C := (univ : Set X)) (m + 2) a).injOn ?_ ?_
        ((hF y).symm.trans ((congrArg δ h).trans (hF y')))
      all_goals rw [RelCWComplex.source_eq]; exact (Homeomorph.unitBall _).2
  -- the times at which the circle passes a vertex
  have : Finite (Cell X 0) :=
    Finite.of_injective (Sigma.mk (β := fun n => Cell X n) 0) sigma_mk_injective
  have hSfin : (Ico (0 : ℝ) 1 ∩ f ⁻¹' range (cellCenter (X := X) 0)).Finite := by
    refine Set.Finite.of_finite_image ((finite_range (cellCenter (X := X) 0)).subset
      (image_subset_iff.2 inter_subset_right)) fun s hs t ht h => hfi ?_ h
    rw [abs_lt]
    constructor <;> linarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
  set S := hSfin.toFinset
  have hS : ∀ {t}, t ∈ S ↔ t ∈ Ico (0 : ℝ) 1 ∧ ∃ v, cellCenter 0 v = f t := fun {t} => by
    simp [S]
  have hfract : ∀ t, Int.fract t ∈ Ico (0 : ℝ) 1 ∧ f (Int.fract t) = f t := fun t =>
    ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
      (hfeq _ _).2 ⟨-⌊t⌋, by rw [Int.fract]; push_cast; ring⟩⟩
  have hclosed : IsClosed (range δ) := (isCompact_range δ.continuous).isClosed
  have hne : 0 < S.card := by
    rw [Finset.card_pos]
    obtain ⟨v, hv⟩ : ∃ v : Cell X 0, cellCenter 0 v ∈ range f := by
      rw [hfrange]
      rcases hcell (δ 1) ⟨1, rfl⟩ with ⟨v, hv⟩ | ⟨e, he⟩
      · exact ⟨v, hv ▸ ⟨1, rfl⟩⟩
      · obtain ⟨v, hv⟩ := exists_cellMap_cubeEnd_eq e 1
        refine ⟨v, hv ▸ closure_minimal (hsub ⟨1, e⟩ ⟨_, he, 1, rfl⟩) hclosed ?_⟩
        rw [RelCWComplex.closure_openCell_eq_closedCell]
        exact ⟨_, (cubeEnd 1).2, rfl⟩
    obtain ⟨t, ht⟩ := hv
    exact ⟨Int.fract t, hS.2 ⟨(hfract t).1, v, ((hfract t).2.trans ht).symm⟩⟩
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by omega⟩
  let τ : Fin (n + 1) ↪o ℝ := S.orderEmbOfFin hn
  have hτ : ∀ j, τ j ∈ S := fun j => S.orderEmbOfFin_mem hn j
  let τ' : ℕ → ℝ := fun k => if hk : k < n + 1 then τ ⟨k, hk⟩ else τ 0 + 1
  have hτv : ∀ j : Fin (n + 1), τ' j = τ j := fun j => dif_pos j.isLt
  have hτn : τ' (n + 1) = τ 0 + 1 := by simp [τ']
  have hlast : ∀ j, τ j < τ 0 + 1 := fun j => by
    linarith [(hS.1 (hτ j)).1.2, (hS.1 (hτ 0)).1.1]
  have hlt : ∀ k l, k < l → l ≤ n + 1 → τ' k < τ' l := fun k l hkl hl => by
    rcases hl.lt_or_eq with hl' | rfl
    · rw [show τ' k = τ ⟨k, by omega⟩ from dif_pos _, show τ' l = τ ⟨l, hl'⟩ from dif_pos hl']
      exact τ.strictMono hkl
    · rw [hτn, show τ' k = τ ⟨k, hkl⟩ from dif_pos hkl]
      exact hlast _
  have hle : ∀ k ≤ n + 1, τ 0 ≤ τ' k ∧ τ' k ≤ τ 0 + 1 := fun k hk => by
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | h0
      · exact (hτv 0).ge
      · exact (hτv 0).ge.trans (hlt 0 k h0 hk).le
    · rcases hk.lt_or_eq with hk' | rfl
      · exact ((hlt k (n + 1) hk' le_rfl).le).trans hτn.le
      · exact hτn.le
  choose v hv using fun j => (hS.1 (hτ j)).2
  have hhead : ∀ j : Fin (n + 1), f (τ' (j + 1)) = cellCenter 0 (v (finRotate (n + 1) j)) := by
    intro j
    rcases j.is_le.lt_or_eq with hj | hj
    · rw [show finRotate (n + 1) j = ⟨j + 1, by omega⟩ from finRotate_of_lt hj, hv]
      simp [τ', hj]
    · rw [show j = Fin.last n from Fin.ext hj, finRotate_last, hv, Fin.val_last, hτn]
      simpa using hfp (τ 0) 1
  -- no vertex is passed inside a gap
  have hgap : ∀ (j : Fin (n + 1)), ∀ t ∈ Ioo (τ' j) (τ' (j + 1)), ∃ e : Cell X 1,
      f t ∈ RelCWComplex.openCell (C := (univ : Set X)) 1 e := by
    intro j t ht
    refine (hcell (f t) ⟨_, rfl⟩).resolve_left ?_
    rintro ⟨w, hw⟩
    have ht0 := (hle j j.isLt.le).1
    have ht1 := (hle (j + 1) j.isLt).2
    obtain ⟨i, hi⟩ : ∃ i, τ i = Int.fract t := by
      have : Int.fract t ∈ S := hS.2 ⟨(hfract t).1, w, ((hfract t).2.trans hw).symm⟩
      rwa [← Finset.mem_coe, ← S.range_orderEmbOfFin hn] at this
    have hti : t = τ' i := by
      rw [hτv]
      refine hfi ?_ ((hfract t).2.symm.trans (congrArg f hi.symm))
      have h0 := (hS.1 (hτ i)).1
      have h1 := (hle i i.isLt.le)
      rw [hτv] at h1
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    rcases le_or_gt (i : ℕ) j with hij | hij
    · rcases hij.lt_or_eq with hij | hij
      · linarith [hlt i j hij j.isLt.le, ht.1]
      · rw [hij] at hti; linarith [ht.1]
    · rcases (Nat.succ_le_of_lt hij).lt_or_eq with hij | hij
      · linarith [hlt (j + 1) i hij i.isLt.le, ht.2]
      · rw [← hij] at hti; exact ht.2.ne hti
  have hgi : ∀ j : Fin (n + 1), InjOn f (Ioo (τ' j) (τ' (j + 1))) := fun j s hs t ht h => by
    refine hfi ?_ h
    have h0 := (hle j j.isLt.le).1
    have h1 := (hle (j + 1) j.isLt).2
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  choose e u heim htail hhd hclass using fun j : Fin (n + 1) =>
    exists_edge_of_arc hf (hlt j (j + 1) (Nat.lt_succ_self _) j.isLt) (hgi j) (hgap j)
      (show f (τ' j) = cellCenter 0 (v j) by rw [hτv, hv]) (hhead j)
  refine ⟨n + 1, Nat.succ_pos n, v, e, u, htail, hhd, ?_, ?_, ?_, fun j =>
    ⟨τ' j, τ' (j + 1), hlt j (j + 1) (Nat.lt_succ_self _) j.isLt,
      by linarith [(hle j j.isLt.le).1, (hle (j + 1) j.isLt).2], heim j,
      (congrArg f (hτv j)).trans (hv j).symm, hhead j⟩, ?_⟩
  · intro i j h
    refine τ.injective (hfi ?_ ((hv i).symm.trans ((congrArg _ h).trans (hv j))))
    rw [abs_lt]
    constructor <;> linarith [(hS.1 (hτ i)).1.1, (hS.1 (hτ i)).1.2, (hS.1 (hτ j)).1.1,
      (hS.1 (hτ j)).1.2]
  · intro i j h
    obtain ⟨s, hs⟩ := exists_between (hlt i (i + 1) (Nat.lt_succ_self _) i.isLt)
    obtain ⟨t, ht, hts⟩ := (heim j ▸ h ▸ (heim i).symm ▸ mem_image_of_mem f hs :
      f s ∈ f '' Ioo (τ' j) (τ' (j + 1)))
    have hts' : t = s := by
      refine hfi ?_ hts
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, (hle i i.isLt.le).1,
        (hle (i + 1) i.isLt).2, (hle j j.isLt.le).1, (hle (j + 1) j.isLt).2]
    subst hts'
    by_contra hij
    rcases lt_or_gt_of_ne (Fin.val_ne_iff.2 hij) with hij | hij
    · have h' : τ' (i + 1) ≤ τ' j := (Nat.succ_le_of_lt hij).lt_or_eq.elim
        (fun h => (hlt _ _ h j.isLt.le).le) fun h => (congrArg τ' h).le
      linarith [hs.2, ht.1]
    · have h' : τ' (j + 1) ≤ τ' i := (Nat.succ_le_of_lt hij).lt_or_eq.elim
        (fun h => (hlt _ _ h i.isLt.le).le) fun h => (congrArg τ' h).le
      linarith [ht.2, hs.1]
  · intro a
    constructor
    · intro ha
      obtain ⟨s, hs⟩ := hfrange ▸ ha (cellCenter_mem_openCell a)
      have ht : f (τ 0 + Int.fract (s - τ 0)) = cellCenter a.1 a.2 := by
        rw [← hs]
        exact (hfeq _ _).2 ⟨-⌊s - τ 0⌋, by rw [Int.fract]; push_cast; ring⟩
      set t := τ 0 + Int.fract (s - τ 0) with htdef
      have ht0 : τ' 0 ≤ t := by
        rw [show τ' 0 = τ 0 from hτv 0, htdef]; linarith [Int.fract_nonneg (s - τ 0)]
      have ht1 : t < τ' (n + 1) := by
        rw [hτn, htdef]; linarith [Int.fract_lt_one (s - τ 0)]
      obtain ⟨k, hk, hk1, hk2⟩ : ∃ k < n + 1, τ' k ≤ t ∧ t < τ' (k + 1) := by
        refine ⟨Nat.findGreatest (fun k => τ' k ≤ t) n, Nat.lt_succ_of_le (Nat.findGreatest_le n),
          Nat.findGreatest_spec (P := fun k => τ' k ≤ t) (Nat.zero_le n) ht0, ?_⟩
        rcases (Nat.findGreatest_le (P := fun k => τ' k ≤ t) n).lt_or_eq with h | h
        · exact not_le.1 (Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h)
        · rw [h]; exact ht1
      rcases hk1.lt_or_eq with hk1 | hk1
      · refine Or.inr ⟨⟨k, hk⟩, RelCWComplex.eq_of_not_disjoint_openCell
          (Set.not_disjoint_iff.2 ⟨_, cellCenter_mem_openCell a, ?_⟩)⟩
        exact heim ⟨k, hk⟩ ▸ ⟨t, ⟨hk1, hk2⟩, ht⟩
      · refine Or.inl ⟨⟨k, hk⟩, RelCWComplex.eq_of_not_disjoint_openCell
          (Set.not_disjoint_iff.2 ⟨_, cellCenter_mem_openCell a, ?_⟩)⟩
        show cellCenter a.1 a.2 ∈ RelCWComplex.openCell (C := (univ : Set X)) 0 (v ⟨k, hk⟩)
        rw [openCell_zero_eq, mem_singleton_iff, hv, ← hτv, ← ht, ← hk1]
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · rw [openCell_zero_eq, singleton_subset_iff, hv]
        exact ⟨_, rfl⟩
      · exact (heim j).trans_subset (image_subset_iff.2 fun t _ => ⟨_, rfl⟩)
  · let C : ℝ → ℝ → (singularChainComplex X).opcycles 1 := fun a b =>
      Hurewicz.pathClass ((Path.segment a b).map hf)
    have hC : ∀ a b c, C a b + C b c = C a c := fun a b c => by
      simp only [C]
      rw [← Hurewicz.pathClass_trans, ← Path.map_trans]
      exact Hurewicz.pathClass_homotopic
        ((SimplyConnectedSpace.paths_homotopic _ (Path.segment a c)).map ⟨f, hf⟩)
    have hshift : ∀ a b, C (a + 1) (b + 1) = C a b := fun a b =>
      Hurewicz.pathClass_eq_of_apply_eq fun t => by
        show f (AffineMap.lineMap (a + 1) (b + 1) (t : ℝ)) = f (AffineMap.lineMap a b (t : ℝ))
        rw [← hfp (AffineMap.lineMap a b (t : ℝ)) 1]
        congr 1
        simp only [AffineMap.lineMap_apply_module, smul_eq_mul, Int.cast_one]
        ring
    have hrefl : ∀ a, C a a = 0 := fun a => by simpa using hC a a a
    have htele : ∀ k, ∑ i ∈ Finset.range k, C (τ' i) (τ' (i + 1)) = C (τ' 0) (τ' k) := fun k => by
      induction k with
      | zero => simp [hrefl]
      | succ k ih => rw [Finset.sum_range_succ, ih, hC]
    have hturn : C (τ 0) (τ 0 + 1) = C 0 1 := by
      have h1 := hC 0 (τ 0) (τ 0 + 1)
      have h2 := hshift 0 (τ 0)
      rw [zero_add] at h2
      rw [← hC 0 1 (τ 0 + 1), h2, add_comm (C 0 1)] at h1
      exact add_left_cancel h1
    have hloop : EulerChain.homologyClassHom (loopHomologyClass δ) = C 0 1 := by
      refine (EulerSpider.homologyClassHom_hurewiczHom _).trans ?_
      refine Eq.trans ?_ (Hurewicz.pathClass_eq_of_apply_eq (p := circlePath.map δ.continuous)
        fun t => ?_)
      · exact Hurewicz.toOpcycles_abelianizedClass _ _
      · show δ (Circle.exp _) = f _
        simp [f, AffineMap.lineMap_apply_module]
    rw [hloop, ← hturn, ← hτn, ← show τ' 0 = τ 0 from hτv 0, ← htele, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => (hclass j).trans ?_
    exact (congrArg₂ (· - ·) (Hurewicz.pathClass_cast _ _ _) (Hurewicz.pathClass_cast _ _ _)).symm

namespace EulerSpider

omit [T2Space X] in
/-- Round a polygon of glued edges the classes at the heads multiply to the class of the
circle. -/
theorem hurewiczHom_prod_endClass {x : X} (s : EulerSpider X x) {δ : C(Circle, X)} {n : ℕ}
    {v : Fin n → Cell X 0} {e : Fin n → Cell X 1} {u : Fin n → ℤˣ}
    {ht : ∀ j, cellMap 1 (e j) (cubeEnd (-u j)) = cellCenter 0 (v j)}
    {hh : ∀ j, cellMap 1 (e j) (cubeEnd (u j)) = cellCenter 0 (v (finRotate n j))}
    (hg : ∀ j, s.IsGlued (ht j))
    (hδ : EulerChain.homologyClassHom (loopHomologyClass δ) = ∑ j, (Hurewicz.quotientClass
          (Path.Homotopic.Quotient.mk ((halfEdge (e j) (-u j)).cast (ht j).symm rfl)) -
        Hurewicz.quotientClass
          (Path.Homotopic.Quotient.mk ((halfEdge (e j) (u j)).cast (hh j).symm rfl)))) :
    hurewiczHom x (Additive.ofMul (∏ j, s.endClass (hh j))) = loopHomologyClass δ :=
  EulerChain.homologyClassHom_injective
    ((s.homologyClassHom_prod_endClass u (fun j => v (finRotate n j)) v (finRotate n)
      (fun _ => rfl) hh ht hg).trans hδ.symm)

end EulerSpider

end Canon

end
