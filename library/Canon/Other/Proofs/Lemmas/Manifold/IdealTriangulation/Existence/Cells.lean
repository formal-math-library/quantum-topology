import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.CellGraph
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Cover
import Canon.Other.Proofs.Lemmas.Topology.Plane.CrosscutCells
import Canon.Other.Proofs.Lemmas.Topology.Plane.CrosscutPieces

/-!
# The cells of a cover by discs

The boundary and the rims of a cover by discs in general position cut the surface into finitely
many disc cells: inside each disc the other rims are crosscuts of a half disc or a disc.

## Main definitions

* `Canon.MarkedPointDisc.interiorDisc`: the points of an open disc inside the surface.
* `Canon.MarkedSurface.DiscCover.graph`: the boundary together with the rims.

## Main results

* `Canon.MarkedSurface.DiscCover.exists_cells`: the cells in one disc.
* `Canon.MarkedSurface.DiscCover.exists_cell`, `Canon.MarkedSurface.DiscCover.finite_cells`,
  `Canon.MarkedSurface.DiscCover.marked_cell`.
-/

noncomputable section

open Set Metric Filter Function Complex
open scoped Manifold ContDiff Topology Real

namespace Canon

variable {S : MarkedSurface} {p : S.carrier}

namespace MarkedPointDisc

variable (D : MarkedPointDisc p) {r : ℝ}

/-- The model of the part of an open disc inside the surface. -/
def innerModel (r : ℝ) : Set ℂ := _root_.interior (D.model ∩ closedBall 0 r)

/-- The part of an open disc inside the surface. -/
def interiorDisc (r : ℝ) : Set S.carrier := D.map '' D.innerModel r

lemma mem_innerModel (hr : 0 < r) {w : ℂ} :
    w ∈ D.innerModel r ↔ ‖w‖ < r ∧ (p ∈ S.interior ∨ 0 < w.im) := by
  rw [innerModel, interior_inter, interior_closedBall _ hr.ne', mem_inter_iff, mem_ball_zero_iff,
    and_comm]
  rcases D.cases with ⟨h, hp⟩ | ⟨h, hp⟩
  · simp [h, hp]
  · rw [h, Complex.interior_setOfPred_le_im]
    simp [show ¬ p ∈ S.interior from fun hi =>
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 hi hp]

lemma innerModel_subset (r : ℝ) : D.innerModel r ⊆ D.model ∩ closedBall 0 r := interior_subset

lemma convex_model : Convex ℝ D.model := by
  rcases D.cases with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  exacts [convex_univ, convex_halfSpace_ge imCLM.toLinearMap.isLinear 0]

lemma nonempty_innerModel (hr : 0 < r) : (D.innerModel r).Nonempty :=
  ⟨((r / 2 : ℝ) : ℂ) * I, (D.mem_innerModel hr).2
    ⟨by simp [abs_of_pos hr]; linarith, .inr (by simp [hr])⟩⟩

lemma isJordanDomain_innerModel (hr : 0 < r) : IsJordanDomain (D.innerModel r) := by
  have := isJordanDomain_image_interior (D.convex_model.inter (convex_closedBall 0 r))
    ((isCompact_closedBall 0 r).inter_left D.isClosed_model) (D.nonempty_innerModel hr)
    (Homeomorph.refl ℂ)
  simpa [innerModel] using this

lemma closure_innerModel (hr : 0 < r) :
    closure (D.innerModel r) = D.model ∩ closedBall 0 r := by
  rw [innerModel, (D.convex_model.inter (convex_closedBall 0 r)
    ).closure_interior_eq_closure_of_nonempty_interior (D.nonempty_innerModel hr),
    (D.isClosed_model.inter isClosed_closedBall).closure_eq]

lemma frontier_innerModel (hr : 0 < r) :
    frontier (D.innerModel r) = (D.model ∩ closedBall 0 r) \ D.innerModel r := by
  rw [innerModel, isOpen_interior.frontier_eq]
  exact congrArg (· \ _) (D.closure_innerModel hr)

lemma mem_interiorDisc_iff (hr : r ∈ Ioo 0 D.radius) {x : S.carrier} :
    x ∈ D.interiorDisc r ↔ x ∈ D.openDisc r ∧ x ∈ S.interior := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := (D.mem_innerModel hr.1).1 hw
    exact ⟨mem_image_of_mem _ ⟨(D.innerModel_subset r hw).1, mem_ball_zero_iff.2 h1⟩,
      D.map_interior w (closedBall_subset hr.2.le (D.innerModel_subset r hw)) h2⟩
  · rintro ⟨⟨w, hw, rfl⟩, hx⟩
    refine mem_image_of_mem _ ((D.mem_innerModel hr.1).2 ⟨mem_ball_zero_iff.1 hw.2, ?_⟩)
    rcases D.cases with ⟨-, hp⟩ | ⟨h, hp⟩
    · exact .inl hp
    · refine .inr (lt_of_le_of_ne (by rw [h] at hw; exact hw.1) fun e => ?_)
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx
        (D.map_boundary hp w (ball_subset hr.2.le hw) e.symm)

lemma angleBound_of_interior (h : p ∈ S.interior) : D.angleBound = 2 * π :=
  if_neg ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p |>.1 h)

lemma angleBound_of_boundary (h : p ∈ S.boundary) : D.angleBound = π := if_pos h

lemma circle_mem_of_interior (h : p ∈ S.interior) (hr : 0 ≤ r) (t : ℝ) :
    (r : ℂ) * exp (t * I) ∈ D.model ∩ sphere 0 r :=
  ⟨by simp [D.model_eq_of_mem_interior h], mem_sphere_zero_iff_norm.2 (norm_circle hr t)⟩

lemma periodic_arc (r : ℝ) : Function.Periodic (D.arc r) (2 * π) :=
  fun t => congrArg (fun w => D.map ((r : ℂ) * w)) (MarkedSurface.periodic_exp_mul_I t)

lemma arc_mem_interior (hr : r ∈ Ioc 0 D.radius) {t : ℝ} (ht : t ∈ Ioo 0 D.angleBound) :
    D.arc r t ∈ S.interior := by
  refine D.map_interior _ (sphere_subset hr.2 (D.circle_mem hr.1.le (Ioo_subset_Icc_self ht))) ?_
  rcases D.cases with ⟨-, hp⟩ | ⟨-, hp⟩
  · exact .inl hp
  · rw [D.angleBound_of_boundary hp] at ht
    exact .inr (by rw [im_circle]; exact mul_pos hr.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2))

lemma injOn_arc (hr : r ∈ Ioc 0 D.radius) {A : Set ℝ}
    (hA : ∀ t ∈ A, (r : ℂ) * exp (t * I) ∈ D.model ∩ sphere 0 r)
    (hd : ∀ t ∈ A, ∀ u ∈ A, |t - u| < 2 * π) : InjOn (D.arc r) A := fun t ht u hu e =>
  eq_of_exp_mul_I (mul_left_cancel₀ (ofReal_ne_zero.2 hr.1.ne')
    (D.leftInvOn.injOn (sphere_subset hr.2 (hA t ht)) (sphere_subset hr.2 (hA u hu)) e))
    (hd t ht u hu)

/-- A parameter interval for a rim that is not inside a closed set `K`, injective on `K`. -/
lemma exists_param (hr : r ∈ Ioc 0 D.radius) {K : Set S.carrier} (hK : ¬ D.rim r ⊆ K) :
    ∃ a b : ℝ, a < b ∧ ContinuousOn (D.arc r) (Icc a b) ∧ D.arc r '' Icc a b = D.rim r ∧
      InjOn (D.arc r) (Icc a b ∩ D.arc r ⁻¹' K) ∧ MapsTo (D.arc r) (Ioo a b) S.interior ∧
      ∀ t ∈ ({a, b} : Set ℝ), D.arc r t ∈ S.interior → D.arc r t ∉ K := by
  have hπ := Real.pi_pos
  rcases D.cases with ⟨-, hp⟩ | ⟨-, hp⟩
  · obtain ⟨_, ⟨w, hw, rfl⟩, hwK⟩ := not_subset.1 hK
    obtain ⟨θ, -, e⟩ := D.exists_circle_eq hw
    have hθ : D.arc r θ ∉ K := by rwa [arc, e]
    have hend : ∀ t ∈ ({θ, θ + 2 * π} : Set ℝ), D.arc r t ∉ K := by
      rintro t (rfl | rfl)
      exacts [hθ, by rwa [D.periodic_arc r θ]]
    refine ⟨θ, θ + 2 * π, by linarith, D.continuousOn_map.comp (by fun_prop) fun t _ =>
      sphere_subset hr.2 (D.circle_mem_of_interior hp hr.1.le t), ?_, ?_, ?_,
      fun t ht _ => hend t ht⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, -, rfl⟩
        exact mem_image_of_mem _ (D.circle_mem_of_interior hp hr.1.le t)
      · rintro _ ⟨v, hv, rfl⟩
        obtain ⟨t, -, e⟩ := D.exists_circle_eq hv
        obtain ⟨u, hu, hue⟩ := (D.periodic_arc r).exists_mem_Ico Real.two_pi_pos t θ
        exact ⟨u, Ico_subset_Icc_self hu, hue.symm.trans (congrArg D.map e)⟩
    · refine D.injOn_arc hr (fun t _ => D.circle_mem_of_interior hp hr.1.le t) ?_
      rintro t ⟨ht, htK⟩ u ⟨hu, huK⟩
      have ht' : t ≠ θ + 2 * π := fun e => hend t (.inr e) htK
      have hu' : u ≠ θ + 2 * π := fun e => hend u (.inr e) huK
      rw [abs_lt]
      constructor <;> linarith [ht.1, hu.1, lt_of_le_of_ne ht.2 ht', lt_of_le_of_ne hu.2 hu']
    · exact fun t _ => D.map_interior _
        (sphere_subset hr.2 (D.circle_mem_of_interior hp hr.1.le t)) (.inl hp)
  · have hL := D.angleBound_of_boundary hp
    refine ⟨0, D.angleBound, by linarith, D.continuousOn_arc ⟨hr.1.le, hr.2⟩, D.image_arc hr.1,
      (D.injOn_arc hr (fun t ht => D.circle_mem hr.1.le ht) fun t ht u hu => ?_).mono
        inter_subset_left,
      fun t ht => D.arc_mem_interior hr ht, fun t ht hi => ?_⟩
    · rw [hL] at ht hu
      rw [abs_lt]
      constructor <;> linarith [ht.1, hu.1, ht.2, hu.2]
    · refine absurd (D.map_boundary hp _ (sphere_subset hr.2 (D.circle_mem hr.1.le ?_)) ?_)
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi)
      · rcases ht with rfl | rfl <;> constructor <;> linarith
      · rcases ht with rfl | rfl <;> simp [hL]

end MarkedPointDisc

namespace MarkedSurface.DiscCover

variable (C : S.DiscCover)

/-- The boundary together with all the rims. -/
def graph : Set S.carrier := S.boundary ∪ ⋃ i, (C.disc i).rim (C.r i)

lemma rim_subset_graph (i : Fin C.num) : (C.disc i).rim (C.r i) ⊆ C.graph :=
  (subset_iUnion (fun i => (C.disc i).rim (C.r i)) i).trans subset_union_right

lemma mem_Ioo (i : Fin C.num) : C.r i ∈ Ioo 0 (C.disc i).radius := ⟨C.pos i, C.lt_radius i⟩

/-- The pieces of another rim inside a disc, in the coordinate of the disc. -/
lemma exists_crosscuts {i j : Fin C.num} (hij : i ≠ j) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → ℂ),
      (∀ k, ContinuousOn (γ k) (Icc 0 1) ∧ InjOn (γ k) (Icc 0 1) ∧
        γ k 0 ∈ frontier ((C.disc j).innerModel (C.r j)) ∧
        γ k 1 ∈ frontier ((C.disc j).innerModel (C.r j)) ∧
        MapsTo (γ k) (Ioo 0 1) ((C.disc j).innerModel (C.r j)) ∧
        MapsTo ((C.disc j).map ∘ γ k) (Icc 0 1) ((C.disc i).rim (C.r i))) ∧
      (Pairwise fun k l => Disjoint (γ k '' Ioo 0 1) (γ l '' Ioo 0 1)) ∧
      (C.disc i).rim (C.r i) ∩ (C.disc j).interiorDisc (C.r j) ⊆
        ⋃ k, (C.disc j).map '' (γ k '' Ioo 0 1) := by
  classical
  set E := C.disc j
  set s := C.r j
  have hs := C.mem_Ioo j
  set K := E.map '' (E.model ∩ closedBall 0 s)
  obtain ⟨a, b, hab, hc, him, hinj, hint, hend⟩ :=
    (C.disc i).exists_param ⟨C.pos i, (C.lt_radius i).le⟩ (C.not_rim_subset hij)
  set c := (C.disc i).arc (C.r i)
  set Z₀ := Icc a b ∩ c ⁻¹' E.rim s
  have hZ₀ : Z₀.Finite := by
    refine Finite.of_finite_image ((C.finite_rim_inter hij).subset ?_) (hinj.mono ?_)
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨him ▸ mem_image_of_mem c ht.1, ht.2⟩
    · exact fun t ht => ⟨ht.1, (E.image_closedBall_eq s).superset (.inr ht.2)⟩
  set Z := insert a (insert b Z₀)
  have hZ : Z.Finite := (hZ₀.insert b).insert a
  set P : Set (ℝ × ℝ) := {J | J.1 ∈ Z ∧ J.2 ∈ Z ∧ J.1 < J.2 ∧ Disjoint (Ioo J.1 J.2) Z ∧
    MapsTo c (Ioo J.1 J.2) (E.interiorDisc s)}
  have hPf : P.Finite := (hZ.prod hZ).subset fun J hJ => ⟨hJ.1, hJ.2.1⟩
  obtain ⟨n, f, hf, hfr⟩ : ∃ (n : ℕ) (f : Fin n → ℝ × ℝ), Injective f ∧ range f = P := by
    obtain ⟨n, f, hf⟩ := hPf.fin_param
    exact ⟨n, f, hf.1, hf.2⟩
  have hP : ∀ k, f k ∈ P := fun k => hfr ▸ mem_range_self k
  have hZab : ∀ z ∈ Z, z ∈ Icc a b := by
    rintro z (rfl | rfl | hz)
    exacts [left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le, hz.1]
  have hsubK : ∀ k, MapsTo c (Icc (f k).1 (f k).2) K := fun k t ht => by
    rw [← closure_Ioo (hP k).2.2.1.ne] at ht
    refine closure_minimal (mapsTo_iff_image_subset.1 ((hP k).2.2.2.2.mono_right
      (image_mono ((E.innerModel_subset s).trans subset_rfl))))
      (MarkedPointDisc.isClosed_closedDisc hs.2.le)
      (((hc.mono (Icc_subset_Icc (hZab _ (hP k).1).1 (hZab _ (hP k).2.1).2)) t ?_).mono
        Ioo_subset_Icc_self |>.mem_closure_image ht)
    rwa [closure_Ioo (hP k).2.2.1.ne] at ht
  have hsubab : ∀ k, Icc (f k).1 (f k).2 ⊆ Icc a b := fun k =>
    Icc_subset_Icc (hZab _ (hP k).1).1 (hZab _ (hP k).2.1).2
  set g : Fin n → ℝ → ℝ := fun k u => (f k).1 + u * ((f k).2 - (f k).1)
  have hgI : ∀ k, MapsTo (g k) (Icc 0 1) (Icc (f k).1 (f k).2) := fun k u hu =>
    ⟨by simp only [g]; nlinarith [hu.1, (hP k).2.2.1],
      by simp only [g]; nlinarith [hu.2, (hP k).2.2.1]⟩
  have hgo : ∀ k, MapsTo (g k) (Ioo 0 1) (Ioo (f k).1 (f k).2) := fun k u hu =>
    ⟨by simp only [g]; nlinarith [hu.1, (hP k).2.2.1],
      by simp only [g]; nlinarith [hu.2, (hP k).2.2.1]⟩
  have hco : ∀ {x}, x ∈ K → E.coord x ∈ E.model ∩ closedBall 0 s ∧ E.map (E.coord x) = x := by
    rintro _ ⟨w, hw, rfl⟩
    rw [E.leftInvOn (MarkedPointDisc.closedBall_subset hs.2.le hw)]
    exact ⟨hw, rfl⟩
  have hcoc : ContinuousOn E.coord K := by
    rintro _ ⟨w, hw, rfl⟩
    exact (E.mdifferentiableAt w
      (MarkedPointDisc.closedBall_subset hs.2.le hw)).continuousAt.continuousWithinAt
  have hfront : ∀ k, ∀ z ∈ ({(f k).1, (f k).2} : Set ℝ),
      E.coord (c z) ∈ frontier (E.innerModel s) := by
    intro k z hz
    have hzI : z ∈ Icc (f k).1 (f k).2 := by
      rcases hz with rfl | rfl
      exacts [left_mem_Icc.2 (hP k).2.2.1.le, right_mem_Icc.2 (hP k).2.2.1.le]
    obtain ⟨hm, he⟩ := hco (hsubK k hzI)
    rw [E.frontier_innerModel hs.1]
    refine ⟨hm, fun hin => ?_⟩
    have hcz : c z ∈ E.interiorDisc s := ⟨_, hin, he⟩
    obtain ⟨ho, hzint⟩ := (E.mem_interiorDisc_iff hs).1 hcz
    have hzZ : z ∈ Z := by rcases hz with rfl | rfl; exacts [(hP k).1, (hP k).2.1]
    rcases hzZ with rfl | rfl | hz₀
    · exact hend _ (.inl rfl) hzint (hsubK k hzI)
    · exact hend _ (.inr rfl) hzint (hsubK k hzI)
    · exact (MarkedPointDisc.disjoint_openDisc_rim hs.2.le).notMem_of_mem_left ho hz₀.2
  refine ⟨n, fun k u => E.coord (c (g k u)), fun k => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hcoc.comp ((hc.mono (hsubab k)).comp (by fun_prop) (hgI k))
      ((hsubK k).comp (hgI k))
  · intro u hu v hv e
    have h1 : c (g k u) = c (g k v) := by
      rw [← (hco (hsubK k (hgI k hu))).2, ← (hco (hsubK k (hgI k hv))).2]
      exact congrArg E.map e
    have := hinj ⟨hsubab k (hgI k hu), hsubK k (hgI k hu)⟩
      ⟨hsubab k (hgI k hv), hsubK k (hgI k hv)⟩ h1
    simp only [g] at this
    exact mul_right_cancel₀ (sub_ne_zero.2 (hP k).2.2.1.ne') (by linarith)
  · simpa [g] using hfront k _ (.inl rfl)
  · simpa [g] using hfront k _ (.inr rfl)
  · intro u hu
    obtain ⟨w, hw, e⟩ := (hP k).2.2.2.2 (hgo k hu)
    show E.coord (c (g k u)) ∈ _
    rwa [← e, E.leftInvOn (MarkedPointDisc.closedBall_subset hs.2.le (E.innerModel_subset s hw))]
  · intro u hu
    show E.map (E.coord (c (g k u))) ∈ _
    rw [(hco (hsubK k (hgI k hu))).2, ← him]
    exact mem_image_of_mem c (hsubab k (hgI k hu))
  · intro k l hkl
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    have hu' := Ioo_subset_Icc_self hu
    have hv' := Ioo_subset_Icc_self hv
    have h1 : c (g l v) = c (g k u) := by
      rw [← (hco (hsubK l (hgI l hv'))).2, ← (hco (hsubK k (hgI k hu'))).2]
      exact congrArg E.map e
    have heq := hinj ⟨hsubab l (hgI l hv'), hsubK l (hgI l hv')⟩
      ⟨hsubab k (hgI k hu'), hsubK k (hgI k hu')⟩ h1
    refine hkl (hf (Prod.ext ?_ ?_))
    · by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hP k).2.2.2.1.notMem_of_mem_left
          ⟨h, (heq ▸ hgo l hv).1.trans (hgo k hu).2⟩ (hP l).1
      · exact (hP l).2.2.2.1.notMem_of_mem_left
          ⟨h, (hgo k hu).1.trans (heq ▸ hgo l hv).2⟩ (hP k).1
    · by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hP l).2.2.2.1.notMem_of_mem_left
          ⟨(heq ▸ hgo l hv).1.trans (hgo k hu).2, h⟩ (hP k).2.1
      · exact (hP k).2.2.2.1.notMem_of_mem_left
          ⟨(hgo k hu).1.trans (heq ▸ hgo l hv).2, h⟩ (hP l).2.1
  · rintro x ⟨hx, hxE⟩
    obtain ⟨t, ht, rfl⟩ := him.superset hx
    obtain ⟨ho, htint⟩ := (E.mem_interiorDisc_iff hs).1 hxE
    have htK : c t ∈ K := (E.image_closedBall_eq s).superset (.inl ho)
    have htZ : t ∉ Z := by
      rintro (rfl | rfl | h)
      · exact hend _ (.inl rfl) htint htK
      · exact hend _ (.inr rfl) htint htK
      · exact (MarkedPointDisc.disjoint_openDisc_rim hs.2.le).notMem_of_mem_left ho h.2
    have htab : t ∈ Ioo a b :=
      ⟨ht.1.lt_of_ne fun e => htZ (e ▸ mem_insert a _),
        ht.2.lt_of_ne fun e => htZ (e ▸ mem_insert_of_mem a (mem_insert b _))⟩
    obtain ⟨u, ⟨huZ, hut⟩, humax⟩ := exists_max_image {z ∈ Z | z < t} id
      (hZ.subset (sep_subset _ _)) ⟨a, mem_insert a _, htab.1⟩
    obtain ⟨v, ⟨hvZ, hvt⟩, hvmin⟩ := exists_min_image {z ∈ Z | t < z} id
      (hZ.subset (sep_subset _ _)) ⟨b, mem_insert_of_mem a (mem_insert b _), htab.2⟩
    have hgap : Disjoint (Ioo u v) Z := disjoint_left.2 fun z hz hzZ => by
      rcases lt_trichotomy z t with h | rfl | h
      · exact (humax z ⟨hzZ, h⟩).not_gt hz.1
      · exact htZ hzZ
      · exact (hvmin z ⟨hzZ, h⟩).not_gt hz.2
    have hsub : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo (hZab u huZ).1 (hZab v hvZ).2
    have hcomp : IsOpen Kᶜ := (MarkedPointDisc.isClosed_closedDisc hs.2.le).isOpen_compl
    have hmaps : MapsTo c (Ioo u v) (E.openDisc s) := mapsTo_iff_image_subset.2
      ((isPreconnected_Ioo.image c (hc.mono (hsub.trans Ioo_subset_Icc_self)))
        |>.subset_left_of_subset_union (E.isOpen_image s hs.2.le) hcomp
          (disjoint_compl_right.mono_left 
            (subset_union_left.trans (E.image_closedBall_eq s).superset))
          (by
            rintro _ ⟨z, hz, rfl⟩
            by_contra hn
            simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
            exact hgap.notMem_of_mem_left hz (mem_insert_of_mem a (mem_insert_of_mem b
              ⟨Ioo_subset_Icc_self (hsub hz),
                ((E.image_closedBall_eq s).subset hn.2).resolve_left hn.1⟩)))
          ⟨c t, mem_image_of_mem c ⟨hut, hvt⟩, ho⟩)
    obtain ⟨k, hk⟩ : (u, v) ∈ range f := hfr.symm ▸ ⟨huZ, hvZ, hut.trans hvt, hgap,
      fun z hz => (E.mem_interiorDisc_iff hs).2 ⟨hmaps hz, hint (hsub hz)⟩⟩
    refine mem_iUnion.2 ⟨k, E.coord (c t), ⟨(t - u) / (v - u), ⟨?_, ?_⟩, ?_⟩, (hco htK).2⟩
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
    · have huv : v - u ≠ 0 := sub_ne_zero.2 (hut.trans hvt).ne'
      simp only [g, hk]
      rw [div_mul_cancel₀ _ huv, add_sub_cancel]

/-- The complement of the graph in a disc consists of finitely many cells. -/
lemma exists_cells (j : Fin C.num) :
    ∃ 𝒰 : Set (Set S.carrier), 𝒰.Finite ∧
      ∀ x ∈ (C.disc j).interiorDisc (C.r j), x ∉ C.graph →
        ∃ U ∈ 𝒰, S.IsCell C.graph U ∧ x ∈ U ∧ U ⊆ (C.disc j).openDisc (C.r j) := by
  classical
  set E := C.disc j
  set s := C.r j
  have hs := C.mem_Ioo j
  choose n γ hγ hdis hcov using fun i : {i : Fin C.num // i ≠ j} => C.exists_crosscuts i.2
  set ι := Σ i, Fin (n i)
  set e : ι → ℝ → ℂ := fun k => γ k.1 k.2
  set M := E.innerModel s
  have hMK : M ⊆ E.model ∩ closedBall 0 E.radius :=
    (E.innerModel_subset s).trans (MarkedPointDisc.closedBall_subset hs.2.le)
  have hfin : Pairwise fun k l : ι => (e k '' Ioo 0 1 ∩ e l '' Ioo 0 1).Finite := by
    rintro ⟨i, a⟩ ⟨i', a'⟩ hne
    by_cases h : i = i'
    · subst h
      rw [((hdis i) fun h : a = a' => hne (congrArg (Sigma.mk i) h)).inter_eq]
      exact finite_empty
    · refine ((C.finite_rim_inter fun e => h (Subtype.ext e)).image E.coord).subset ?_
      rintro _ ⟨⟨u, hu, rfl⟩, v, hv, e'⟩
      refine ⟨E.map (e ⟨i, a⟩ u), ⟨(hγ i a).2.2.2.2.2 (Ioo_subset_Icc_self hu), ?_⟩,
        E.leftInvOn (hMK ((hγ i a).2.2.2.2.1 hu))⟩
      rw [← e']
      exact (hγ i' a').2.2.2.2.2 (Ioo_subset_Icc_self hv)
  obtain ⟨hF, hcell⟩ := finite_components_diff_crosscuts (E.isJordanDomain_innerModel hs.1) e
    (fun k => (hγ k.1 k.2).1) (fun k => (hγ k.1 k.2).2.1) (fun k => (hγ k.1 k.2).2.2.1)
    (fun k => (hγ k.1 k.2).2.2.2.1) (fun k => (hγ k.1 k.2).2.2.2.2.1) hfin
  set Ω := M \ ⋃ k, e k '' Ioo 0 1
  have hΩ : IsOpen Ω := by
    have : Ω = M \ ⋃ k, e k '' Icc 0 1 := by
      refine Subset.antisymm (fun w hw => ⟨hw.1, fun h => ?_⟩)
        (sdiff_subset_sdiff_right (iUnion_mono fun k => image_mono Ioo_subset_Icc_self))
      obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 h
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
      · exact ((E.frontier_innerModel hs.1).subset (hγ k.1 k.2).2.2.1).2 hw.1
      · exact ((E.frontier_innerModel hs.1).subset (hγ k.1 k.2).2.2.2.1).2 hw.1
      · exact hw.2 (mem_iUnion.2 ⟨k, u, hu', rfl⟩)
    rw [this]
    exact isOpen_interior.sdiff (isClosed_iUnion_of_finite fun k =>
      (isCompact_Icc.image_of_continuousOn (hγ k.1 k.2).1).isClosed)
  have hoff : ∀ w ∈ M, E.map w ∉ C.graph ↔ w ∈ Ω := fun w hw => by
    obtain ⟨ho, hi⟩ := (E.mem_interiorDisc_iff hs).1 (mem_image_of_mem E.map hw)
    constructor
    · refine fun hg => ⟨hw, fun h => hg ?_⟩
      obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 h
      exact C.rim_subset_graph _ ((hγ k.1 k.2).2.2.2.2.2 (Ioo_subset_Icc_self hu))
    · rintro hwΩ (hb | hr)
      · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi hb
      · obtain ⟨i, hi'⟩ := mem_iUnion.1 hr
        rcases eq_or_ne i j with rfl | hne
        · exact (MarkedPointDisc.disjoint_openDisc_rim hs.2.le).notMem_of_mem_left ho hi'
        · obtain ⟨k, _, ⟨u, hu, rfl⟩, hk⟩ :=
            mem_iUnion.1 (hcov ⟨i, hne⟩ ⟨hi', mem_image_of_mem E.map hw⟩)
          exact hwΩ.2 (mem_iUnion.2 ⟨⟨⟨i, hne⟩, k⟩, u, hu,
            E.leftInvOn.injOn (hMK ((hγ _ k).2.2.2.2.1 hu)) (hMK hw) hk⟩)
  refine ⟨(fun V => E.map '' V) '' (connectedComponentIn Ω '' Ω), hF.image _, ?_⟩
  rintro _ ⟨w, hw, rfl⟩ hg
  have hwΩ := (hoff w hw).1 hg
  obtain ⟨g, hg', hgb, hgs⟩ := hcell w hwΩ
  set V := connectedComponentIn Ω w
  have hV : V ⊆ Ω := connectedComponentIn_subset _ _
  have hVsub : V ⊆ M := hV.trans sdiff_subset
  refine ⟨E.map '' V, mem_image_of_mem _ (mem_image_of_mem _ hwΩ), ?_,
    mem_image_of_mem _ (mem_connectedComponentIn hwΩ), fun x hx =>
      ((E.mem_interiorDisc_iff hs).1 (image_mono hVsub hx)).1⟩
  have hgK : MapsTo g (closedBall 0 1) (E.model ∩ closedBall 0 E.radius) := fun z hz => by
    refine MarkedPointDisc.closedBall_subset hs.2.le ?_
    rw [← ball_union_sphere] at hz
    rcases hz with hz | hz
    · exact E.innerModel_subset s (hVsub (hgb ▸ mem_image_of_mem g hz))
    · rw [← E.closure_innerModel hs.1]
      rcases hgs (mem_image_of_mem g hz) with h | h
      · exact frontier_subset_closure h
      · obtain ⟨k, u, hu, e'⟩ := mem_iUnion.1 h
        rw [← e']
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
        · exact frontier_subset_closure (hγ k.1 k.2).2.2.1
        · exact frontier_subset_closure (hγ k.1 k.2).2.2.2.1
        · exact subset_closure ((hγ k.1 k.2).2.2.2.2.1 hu')
  refine ⟨?_, ?_, E.map ∘ g, E.continuousOn_map.comp hg'.continuousOn hgK,
    E.leftInvOn.injOn.comp hg'.injOn hgK, by rw [image_comp, hgb], ?_⟩
  · have h := E.isOpen_image_inter hΩ.connectedComponentIn (O := V)
    rwa [inter_eq_right.2 fun z hz => ?_] at h
    exact ⟨(E.innerModel_subset s (hVsub hz)).1, mem_ball_zero_iff.2
      (((E.mem_innerModel hs.1).1 (hVsub hz)).1.trans hs.2)⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨((E.mem_interiorDisc_iff hs).1 (mem_image_of_mem _ (hVsub hz))).2,
      (hoff z (hVsub hz)).2 (hV hz)⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases hgs (mem_image_of_mem g hz) with h | h
    · have hz' := (E.frontier_innerModel hs.1).subset h
      show E.map (g z) ∈ C.graph
      by_cases hn : ‖g z‖ = s
      · exact C.rim_subset_graph j ⟨g z, ⟨hz'.1.1, mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩
      · have hlt := (mem_closedBall_zero_iff.1 hz'.1.2).lt_of_ne hn
        have hno := hz'.2
        rw [E.mem_innerModel hs.1] at hno
        simp only [hlt, true_and, not_or, not_lt] at hno
        rcases E.cases with ⟨-, hp⟩ | ⟨hm, hp⟩
        · exact absurd hp hno.1
        · refine .inl (E.map_boundary hp _ (MarkedPointDisc.closedBall_subset hs.2.le hz'.1) ?_)
          have h0 := hz'.1.1
          rw [hm] at h0
          exact le_antisymm hno.2 h0
    · obtain ⟨k, u, hu, e'⟩ := mem_iUnion.1 h
      show E.map (g z) ∈ C.graph
      rw [← e']
      exact C.rim_subset_graph _ ((hγ k.1 k.2).2.2.2.2.2 hu)

lemma exists_disc_of_notMem {x : S.carrier} (hx : x ∉ C.graph) :
    ∃ j, x ∈ (C.disc j).interiorDisc (C.r j) := by
  obtain ⟨j, hj⟩ := C.cover x
  exact ⟨j, ((C.disc j).mem_interiorDisc_iff (C.mem_Ioo j)).2
    ⟨hj, ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => hx (.inl h)⟩⟩

theorem exists_cell {x : S.carrier} (hx : x ∉ C.graph) : ∃ U, S.IsCell C.graph U ∧ x ∈ U := by
  obtain ⟨j, hj⟩ := C.exists_disc_of_notMem hx
  obtain ⟨𝒰, -, h⟩ := C.exists_cells j
  obtain ⟨U, -, hU, hxU, -⟩ := h x hj hx
  exact ⟨U, hU, hxU⟩

/-- Every cell lies in one of the discs. -/
lemma exists_mem_cells {U : Set S.carrier} (hU : S.IsCell C.graph U) :
    ∃ j, U ∈ Classical.choose (C.exists_cells j) ∧ U ⊆ (C.disc j).openDisc (C.r j) := by
  obtain ⟨-, hUsub, G, -, -, rfl, -⟩ := id hU
  have hx : G 0 ∈ G '' ball 0 1 := mem_image_of_mem G (mem_ball_self one_pos)
  obtain ⟨j, hj⟩ := C.exists_disc_of_notMem (hUsub hx).2
  obtain ⟨V, hV, hVc, hxV, hVd⟩ := (Classical.choose_spec (C.exists_cells j)).2 _ hj (hUsub hx).2
  rw [hU.eq_of_inter hVc ⟨_, hx, hxV⟩]
  exact ⟨j, hV, hVd⟩

theorem finite_cells : {U | S.IsCell C.graph U}.Finite :=
  (finite_iUnion fun j => (Classical.choose_spec (C.exists_cells j)).1).subset fun _ hU =>
    mem_iUnion.2 ((C.exists_mem_cells hU).imp fun _ h => h.1)

theorem marked_cell (U : Set S.carrier) (hU : S.IsCell C.graph U) :
    ((S.marked : Set S.carrier) ∩ U).Subsingleton := by
  obtain ⟨j, -, hUd⟩ := C.exists_mem_cells hU
  have h : ∀ x ∈ (S.marked : Set S.carrier) ∩ U, x = C.center j := fun x hx =>
    MarkedPointDisc.eq_center_of_marked (C.lt_radius j).le
      (image_mono (inter_subset_inter_right _ ball_subset_closedBall) (hUd hx.2)) hx.1
  exact fun x hx y hy => (h x hx).trans (h y hy).symm

end MarkedSurface.DiscCover

end Canon
