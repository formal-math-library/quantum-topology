import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.EdgeBand
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SaddleSides
import Canon.Other.Proofs.Lemmas.Topology.SphereZigzag

/-!
# The upper level of an edge

At a split the part above has one side. So along the upper level of the closure of an edge the
other side is the cap above its split, and a cap with one critical point has a connected rim.

## Main results

* `Canon.BridgeSphere.IsEdge.top_subset_closure_cap`;
* `Canon.BridgeSphere.IsPosition.isPreconnected_rim`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric

namespace Canon

/-- Nested connected compact sets meet in a connected set. -/
lemma isPreconnected_iInter_of_antitone {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : ℕ → Set X} (hK : Antitone K) (hc : ∀ n, IsCompact (K n))
    (hp : ∀ n, IsPreconnected (K n)) : IsPreconnected (⋂ n, K n) := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed
    (isClosed_iInter fun n => (hc n).isClosed)]
  intro P Q hP hQ hPQ hd
  have hKc : IsCompact (⋂ n, K n) :=
    (hc 0).of_isClosed_subset (isClosed_iInter fun n => (hc n).isClosed) (iInter_subset _ _)
  obtain ⟨O, O', hO, hO', hsO, hsO', hOO'⟩ := SeparatedNhds.of_isCompact_isCompact
    (hKc.inter_right hP) (hKc.inter_right hQ) (hd.mono inter_subset_right inter_subset_right)
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' (U := O ∪ O') hK.directed_ge hc
    (fun n => (hc n).isClosed) fun z hz => (hO.union hO').mem_nhds
      ((hPQ hz).imp (fun h => hsO ⟨hz, h⟩) fun h => hsO' ⟨hz, h⟩)
  rcases (hp n).subset_or_subset hO hO' hOO' hn with h | h
  · exact Or.inl fun z hz => (hPQ hz).resolve_right fun hzQ =>
      hOO'.notMem_of_mem_left (h (mem_iInter.1 hz n)) (hsO' ⟨hz, hzQ⟩)
  · exact Or.inr fun z hz => (hPQ hz).resolve_left fun hzP =>
      hOO'.notMem_of_mem_right (h (mem_iInter.1 hz n)) (hsO ⟨hz, hzP⟩)

namespace BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {g : E → ℝ} {c : ℝ} {x y z : E}

/-- A point of the sphere above a level in the closure of a component there is in it. -/
lemma mem_component_of_mem_closure
    (hy : y ∈ closure (connectedComponentIn {v : E | ‖v‖ = 1 ∧ c < g v} x))
    (hn : ‖y‖ = 1) (hc : c < g y) :
    y ∈ connectedComponentIn {v : E | ‖v‖ = 1 ∧ c < g v} x := by
  have hx : x ∈ {v : E | ‖v‖ = 1 ∧ c < g v} := connectedComponentIn_nonempty_iff.1
    (Set.nonempty_iff_ne_empty.2 fun h0 => by rw [h0, closure_empty] at hy; exact hy)
  refine (isPreconnected_connectedComponentIn.subset_closure (subset_insert y _)
    (insert_subset hy subset_closure)).subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_connectedComponentIn hx))
      (insert_subset (show y ∈ {v : E | ‖v‖ = 1 ∧ c < g v} from ⟨hn, hc⟩)
        (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-- At a regular point the parts of the sphere on either side of its level nearby are connected,
and both reach the level nearby. -/
lemma exists_level_sides (hg : ContDiff ℝ ∞ g) (hz : ‖z‖ = 1) (hc : z ∉ sphereCritical g)
    {O : Set E} (hO : O ∈ 𝓝 z) :
    ∃ P N : Set E, IsPreconnected P ∧ IsPreconnected N ∧
      P ⊆ O ∩ {v | ‖v‖ = 1 ∧ g z < g v} ∧ N ⊆ O ∩ {v | ‖v‖ = 1 ∧ g v < g z} ∧
      ∀ᶠ v in 𝓝 z, ‖v‖ = 1 → (g z < g v → v ∈ P) ∧ (g v < g z → v ∈ N) ∧
        (g v = g z → v ∈ closure P ∧ v ∈ closure N) := by
  set w : Sphere2 := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  obtain ⟨e, r, h1, h2, h3, h4, h5⟩ := exists_linear_model (x := w) hg hc
  have hw0 : e.symm 0 = w := by rw [← h2, e.left_inv h1]
  have hvc : ContinuousAt (fun p => (e.symm p : E)) 0 :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt_symm (h4 (mem_closedBall_self h3.le)))
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds (0 : ℝ × ℝ) h3)
    (hvc.preimage_mem_nhds (show O ∈ 𝓝 ((e.symm 0 : Sphere2) : E) by rw [hw0]; exact hO)))
  set B := ball (0 : ℝ × ℝ) δ
  have hBc : B ⊆ closedBall (0 : ℝ × ℝ) r := fun p hp => ball_subset_closedBall (hδO hp).1
  have hcont : ContinuousOn (fun p => (e.symm p : E)) B :=
    continuous_subtype_val.comp_continuousOn (e.continuousOn_symm.mono (hBc.trans h4))
  have hval : ∀ p ∈ B, g (e.symm p : E) = g z + p.1 := fun p hp => h5 p (hBc hp)
  have hnorm : ∀ p, ‖(e.symm p : E)‖ = 1 := fun p => mem_sphere_zero_iff_norm.1 (e.symm p).2
  have hlim : ∀ p ∈ B, p.1 = 0 →
      p ∈ closure (B ∩ {q | 0 < q.1}) ∧ p ∈ closure (B ∩ {q | q.1 < 0}) := fun p hp hp0 => by
    refine ⟨isOpen_ball.inter_closure ⟨hp, ?_⟩, isOpen_ball.inter_closure ⟨hp, ?_⟩⟩
    · rw [show {q : ℝ × ℝ | 0 < q.1} = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) by ext; simp,
        closure_prod_eq, closure_Ioi, closure_univ]
      exact ⟨hp0.ge, mem_univ _⟩
    · rw [show {q : ℝ × ℝ | q.1 < 0} = Iio (0 : ℝ) ×ˢ (univ : Set ℝ) by ext; simp,
        closure_prod_eq, closure_Iio, closure_univ]
      exact ⟨hp0.le, mem_univ _⟩
  refine ⟨(fun p => (e.symm p : E)) '' (B ∩ {q | 0 < q.1}),
    (fun p => (e.symm p : E)) '' (B ∩ {q | q.1 < 0}),
    (((convex_ball _ _).inter (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
      ).isPreconnected).image _ (hcont.mono inter_subset_left),
    (((convex_ball _ _).inter (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
      ).isPreconnected).image _ (hcont.mono inter_subset_left), ?_, ?_, ?_⟩
  · rintro _ ⟨p, ⟨hp, hp1⟩, rfl⟩
    refine ⟨(hδO hp).2, hnorm p, ?_⟩
    rw [hval p hp]
    exact lt_add_of_pos_right _ hp1
  · rintro _ ⟨p, ⟨hp, hp1⟩, rfl⟩
    refine ⟨(hδO hp).2, hnorm p, ?_⟩
    rw [hval p hp]
    exact add_lt_of_neg_right _ hp1
  have himg : e.symm '' B ∈ 𝓝 w :=
    (e.isOpen_image_symm_of_subset_target isOpen_ball (hBc.trans h4)).mem_nhds
      ⟨0, mem_ball_self hδ, hw0⟩
  obtain ⟨V, hV, hVB⟩ := (mem_nhds_subtype _ _ _).1 himg
  filter_upwards [hV] with v hv hvn
  obtain ⟨p, hp, hpe⟩ := hVB (show (⟨v, mem_sphere_zero_iff_norm.2 hvn⟩ : Sphere2) ∈ _ from hv)
  have hpv : (e.symm p : E) = v := congrArg Subtype.val hpe
  have hgp : g v = g z + p.1 := hpv ▸ hval p hp
  refine ⟨fun h => ⟨p, ⟨hp, show 0 < p.1 by linarith⟩, hpv⟩,
    fun h => ⟨p, ⟨hp, show p.1 < 0 by linarith⟩, hpv⟩, fun h => ?_⟩
  obtain ⟨h₁, h₂⟩ := hlim p hp (by linarith)
  rw [← hpv]
  exact ⟨(hcont p hp |>.mono inter_subset_left).mem_closure_image h₁,
    (hcont p hp |>.mono inter_subset_left).mem_closure_image h₂⟩

variable {M : Knot} {φ : AmbientIsotopy} {σ τ m : E} {A D : Set E}

/-- Near a point that has higher ones nearby, the higher ones reach it in their components, and
the level is in the closure of those nearby. -/
lemma IsPosition.exists_nhds_above (h : IsPosition M φ) (hx : ‖x‖ = 1)
    (hcl : x ∈ closure {v : E | ‖v‖ = 1 ∧ radialHeight φ x < radialHeight φ v}) :
    ∃ O ∈ 𝓝 x, ∀ y ∈ O, ‖y‖ = 1 →
      (radialHeight φ x < radialHeight φ y → x ∈ closure (connectedComponentIn
        {v : E | ‖v‖ = 1 ∧ radialHeight φ x < radialHeight φ v} y)) ∧
      (radialHeight φ y = radialHeight φ x →
        y ∈ closure (O ∩ {v : E | ‖v‖ = 1 ∧ radialHeight φ x < radialHeight φ v})) := by
  set g := radialHeight φ
  have hh := isSimpleHeight (contDiff_radialHeight φ) h.morse h.injOn
  set w : Sphere2 := ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
  have hsub : {v : E | ‖v‖ = 1 ∧ g x < g v} ⊆ Subtype.val '' {v : Sphere2 | g w < g v} :=
    fun v hv => ⟨⟨v, mem_sphere_zero_iff_norm.2 hv.1⟩, hv.2, rfl⟩
  have hw : w ∈ closure {v : Sphere2 | g w < g v} :=
    closure_subtype.2 (closure_mono hsub hcl)
  obtain ⟨N, hN, hlev, hup⟩ := hh.above.nhds w hw
  obtain ⟨O, hO, hON⟩ := (mem_nhds_subtype _ _ _).1 hN
  refine ⟨interior O, interior_mem_nhds.2 hO, fun y hy hy1 => ?_⟩
  set v : Sphere2 := ⟨y, mem_sphere_zero_iff_norm.2 hy1⟩
  have hvN : v ∈ N := hON (show (v : E) ∈ O from interior_subset hy)
  refine ⟨fun hlt => ?_, fun he => mem_closure_iff.2 fun U hU hyU => ?_⟩
  · have h1 : (w : E) ∈ closure (Subtype.val '' Sphere2.upper (fun u : Sphere2 => g u) (g w) v) :=
      (closure_subtype (x := w)).1 (hup v hvN hlt)
    have h2 : Subtype.val '' connectedComponentIn {u : Sphere2 | g x < g u} v =
        connectedComponentIn {u : E | ‖u‖ = 1 ∧ g x < g u} y :=
      image_component_setOf g (fun r => g x < r) (z := v) hlt
    exact h2 ▸ h1
  · have h1 := mem_closure_iff.1 (hlev v hvN he) _
      ((hU.inter isOpen_interior).preimage continuous_subtype_val) ⟨hyU, hy⟩
    obtain ⟨u, ⟨huU, huO⟩, -, hu⟩ := h1
    exact ⟨u, huU, huO, mem_sphere_zero_iff_norm.1 u.2, hu⟩

/-- The rim of a cap with one critical point is connected. -/
theorem IsPosition.isPreconnected_rim (h : IsPosition M φ)
    (hD : D = connectedComponentIn {x | ‖x‖ = 1 ∧ radialHeight φ τ < radialHeight φ x} m)
    (hm : sphereCritical (radialHeight φ) ∩ D = {m}) :
    IsPreconnected {x ∈ closure D | radialHeight φ x = radialHeight φ τ} := by
  set g := radialHeight φ
  have hh := isSimpleHeight (contDiff_radialHeight φ) h.morse h.injOn
  have hmD : m ∈ D := ((Set.ext_iff.1 hm m).2 rfl).2
  obtain ⟨hm1, hmlt⟩ : m ∈ {x : E | ‖x‖ = 1 ∧ g τ < g x} :=
    connectedComponentIn_subset _ _ (hD ▸ hmD :)
  set μ : Sphere2 := ⟨m, mem_sphere_zero_iff_norm.2 hm1⟩
  set U := Sphere2.upper (fun u : Sphere2 => g u) (g τ) μ
  have hUD : Subtype.val '' U = D := by
    rw [hD]
    exact image_component_setOf g (fun r => g τ < r) (z := μ) hmlt
  have hU : {x : Sphere2 | (x : E) ∈ sphereCritical g} ∩ U = {μ} := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun hu => Subtype.ext ((Set.ext_iff.1 hm u).1 ⟨hu.1, hUD ▸ mem_image_of_mem _ hu.2⟩),
      fun hu => hu ▸ ⟨((Set.ext_iff.1 hm m).2 rfl).1, mem_connectedComponentIn hmlt⟩⟩
  have hUo : IsOpen U := Sphere2.isOpen_upper hh.continuous _ _
  have := Sphere2.isPreconnected_frontier hUo isPreconnected_connectedComponentIn
    (hh.isPreconnected_compl_upper hU)
  convert this.image Subtype.val continuous_subtype_val.continuousOn using 1
  rw [hUo.frontier_eq, ← hUD]
  ext x
  constructor
  · rintro ⟨hx, hxτ⟩
    obtain ⟨v, hv, rfl⟩ : x ∈ Subtype.val '' closure U := by
      rwa [← Metric.isClosed_sphere.isClosedEmbedding_subtypeVal.closure_image_eq]
    refine ⟨v, ⟨hv, fun hvU => ?_⟩, rfl⟩
    exact (connectedComponentIn_subset {u : Sphere2 | g τ < g u} μ hvU).ne' hxτ
  · rintro ⟨v, ⟨hv, hvn⟩, rfl⟩
    refine ⟨closure_subtype.1 hv, le_antisymm (not_lt.1 fun hlt => hvn ?_) ?_⟩
    · exact Sphere2.mem_upper_of_mem_closure hh.continuous hv hlt
    · exact Sphere2.le_of_mem_closure_upper hh.continuous hv

/-- The upper level of the closure of an edge is connected. -/
theorem IsEdge.isPreconnected_top (he : IsEdge (radialHeight φ) σ τ A)
    (hne : ∀ x, ‖x‖ = 1 → φ.toFun 1 x ≠ 0) :
    IsPreconnected {x ∈ closure A | radialHeight φ x = radialHeight φ τ} := by
  set t := ‖φ.toFun 1 τ‖
  have hρ : Continuous fun x => ‖φ.toFun 1 x‖ := (φ.smooth_at 1).continuous.norm
  set K : ℕ → Set E := fun n => closure {x ∈ A | ‖φ.toFun 1 x‖ ∈ Ioi (t - 1 / (n + 1))}
  have hK : Antitone K := by
    intro i j hij
    refine closure_mono fun x hx => ⟨hx.1, ?_⟩
    have h1 : t - 1 / ((j : ℝ) + 1) < ‖φ.toFun 1 x‖ := hx.2
    have h2 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.2 hij) 1)
    show t - 1 / ((i : ℝ) + 1) < ‖φ.toFun 1 x‖
    linarith
  have heq : {x ∈ closure A | radialHeight φ x = radialHeight φ τ} = ⋂ n, K n := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, radialHeight]
    rw [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    refine ⟨fun ⟨hx, hxt⟩ n => ?_, fun hx => ⟨closure_mono (fun v hv => hv.1) (hx 0), ?_⟩⟩
    · have hlt : t - 1 / ((n : ℝ) + 1) < ‖φ.toFun 1 x‖ := by
        rw [hxt]; exact sub_lt_self _ (by positivity)
      refine closure_mono ?_ ((isOpen_lt continuous_const hρ).inter_closure ⟨hlt, hx⟩)
      exact fun v hv => ⟨hv.2, hv.1⟩
    · refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
        (he.of_mem_closure (contDiff_radialHeight φ).continuous
          (closure_mono (fun v hv => hv.1) (hx 0))).2.2) (not_lt.1 fun hlt => ?_)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have : t - 1 / ((n : ℝ) + 1) ≤ ‖φ.toFun 1 x‖ := closure_minimal
        (fun v hv => le_of_lt (show t - 1 / ((n : ℝ) + 1) < _ from hv.2))
        (isClosed_le continuous_const hρ) (hx n)
      linarith
  rw [heq]
  exact isPreconnected_iInter_of_antitone hK
    (fun n => he.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono fun v hv => hv.1))
    fun n => (he.isPreconnected_band hne ordConnected_Ioi).closure

/-- Near a regular point of the upper level that is on the closures of the edge and of the cap,
the sphere is in these closures, and the level in that of the cap. -/
lemma IsEdge.eventually_mem_top (he : IsEdge (radialHeight φ) σ τ A)
    (hD : D = connectedComponentIn {x | ‖x‖ = 1 ∧ radialHeight φ τ < radialHeight φ x} m)
    (hc : z ∉ sphereCritical (radialHeight φ)) (hzA : z ∈ closure A) (hzD : z ∈ closure D)
    (hzτ : radialHeight φ z = radialHeight φ τ) :
    ∀ᶠ v in 𝓝 z, ‖v‖ = 1 →
      v ∈ closure A ∪ closure D ∧ (radialHeight φ v = radialHeight φ τ → v ∈ closure D) := by
  set g := radialHeight φ
  have hg := contDiff_radialHeight φ
  obtain ⟨P, N, hP, hN, hPs, hNs, hev⟩ := exists_level_sides hg
    (he.of_mem_closure hg.continuous hzA).1 hc
    (hg.continuous.continuousAt.eventually_mem (Ioi_mem_nhds (hzτ.symm ▸ he.lt : g σ < g z)))
  obtain ⟨y, -, hy⟩ := he.component
  obtain ⟨v₁, hv₁, hv₁A⟩ := mem_closure_iff_nhds.1 hzA _ hev
  have hNA : N ⊆ A := by
    have hm₁ : v₁ ∈ N := (hv₁ (he.of_mem hv₁A).1).2.1
      (show g v₁ < g z by rw [hzτ]; exact (he.of_mem hv₁A).2.2)
    rw [hy, connectedComponentIn_eq (hy ▸ hv₁A :)]
    exact hN.subset_connectedComponentIn hm₁
      fun v hv => ⟨(hNs hv).2.1, (hNs hv).1, (hNs hv).2.2.trans_le hzτ.le⟩
  obtain ⟨v₂, hv₂, hv₂D⟩ := mem_closure_iff_nhds.1 hzD _ hev
  have hPD : P ⊆ D := by
    have hd : v₂ ∈ {x : E | ‖x‖ = 1 ∧ g τ < g x} :=
      connectedComponentIn_subset _ _ (hD ▸ hv₂D :)
    have hm₂ : v₂ ∈ P := (hv₂ hd.1).1 (show g z < g v₂ by rw [hzτ]; exact hd.2)
    rw [hD, connectedComponentIn_eq (hD ▸ hv₂D :)]
    exact hP.subset_connectedComponentIn hm₂
      fun v hv => ⟨(hPs hv).2.1, hzτ.ge.trans_lt (hPs hv).2.2⟩
  filter_upwards [hev] with v hv hv1
  obtain ⟨hup, hdown, hlev⟩ := hv hv1
  refine ⟨?_, fun hvτ => closure_mono hPD (hlev (hvτ.trans hzτ.symm)).1⟩
  rcases lt_trichotomy (g v) (g z) with hlt | heq | hgt
  · exact Or.inl (subset_closure (hNA (hdown hlt)))
  · exact Or.inl (closure_mono hNA (hlev heq).2)
  · exact Or.inr (subset_closure (hPD (hup hgt)))

/-- Above a split that is no join lies the cap alone, so the whole upper level of the closure of
the edge is on the closure of the cap. -/
theorem IsEdge.top_subset_closure_cap (he : IsEdge (radialHeight φ) σ τ A) (h : IsPosition M φ)
    (hτc : τ ∈ sphereCritical (radialHeight φ)) (hτ : ¬ IsJoin (radialHeight φ) τ)
    (hD : D = connectedComponentIn {x | ‖x‖ = 1 ∧ radialHeight φ τ < radialHeight φ x} m)
    (hτD : τ ∈ closure D) :
    {x ∈ closure A | radialHeight φ x = radialHeight φ τ} ⊆ closure D := by
  set g := radialHeight φ
  set K := {x ∈ closure A | g x = g τ}
  have hgc := (contDiff_radialHeight φ).continuous
  have : PreconnectedSpace K :=
    isPreconnected_iff_preconnectedSpace.1 (he.isPreconnected_top h.ne_zero)
  have hDs : D ⊆ {v : E | ‖v‖ = 1 ∧ g τ < g v} := hD ▸ connectedComponentIn_subset _ _
  have hopen : IsOpen {x : K | (x : E) ∈ closure D} := isOpen_iff_eventually.2 fun ⟨z, hzA, hzτ⟩ hz => by
    have hev : ∀ᶠ v in 𝓝 z, ‖v‖ = 1 → g v = g τ → v ∈ closure D := by
      by_cases hzc : z ∈ sphereCritical g
      swap
      · exact (he.eventually_mem_top hD hzc hzA hz hzτ).mono fun v hv hv1 => (hv hv1).2
      obtain rfl : z = τ := h.injOn hzc hτc hzτ
      obtain ⟨O, hO, hOs⟩ :=
        h.exists_nhds_above (norm_of_mem_sphereCritical hτc) (closure_mono hDs hτD)
      filter_upwards [hO] with v hv hv1 hvτ
      refine closure_mono ?_ ((hOs v hv hv1).2 hvτ)
      rintro u ⟨huO, hu1, hu⟩
      by_contra hn
      exact hτ ⟨hzc, m, u, hD ▸ hn, hD ▸ hτD, (hOs u huO hu1).1 hu⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with v hv
    exact hv (he.of_mem_closure hgc v.2.1).1 v.2.2
  have huniv : {x : K | (x : E) ∈ closure D} = univ :=
    IsClopen.eq_univ ⟨isClosed_closure.preimage continuous_subtype_val, hopen⟩
      ⟨⟨τ, he.mem_upper, rfl⟩, hτD⟩
  exact fun x hx => eq_univ_iff_forall.1 huniv ⟨x, hx⟩

end BridgeSphere

end Canon

end
