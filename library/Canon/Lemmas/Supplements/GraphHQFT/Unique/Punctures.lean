/-
Homotopies of maps off finitely many points of a closed manifold.
-/
import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Lemmas.HQFT.Cover.Gluing
import Canon.Lemmas.HomotopyFinite.ClassifyingSpaceMaps
import Canon.Lemmas.HomotopyFinite.NeighbourhoodExtension
import Canon.Lemmas.Manifold.FiniteComplementJoined
import Canon.Topology.EilenbergMacLane

/-!
# Self-homotopies off finitely many points

Let `A` be a finite set of points of a closed manifold.  The complement of `A` is pushed, by a
homotopy, into a compact set, which lies in a grid complex with a map to the complement.  So what is
known of maps on grid complexes passes to maps off `A`: in an aspherical space a homotopy from such
a map to itself that fixes the base points is homotopic, with fixed ends, to the constant one.

## Main results

* `Supplements.GraphHQFT.exists_homotopic_isCompact`: the complement is pushed into a compact set.
* `Supplements.GraphHQFT.exists_square_refl_off`: self-homotopies that fix the base points are
  trivial.
-/

open Set Topology HomotopyFinite
open scoped unitInterval Manifold

noncomputable section

namespace Supplements.GraphHQFT

section Push

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M} (E : Type*)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [ChartedSpace E M]

/-- Finitely many points of a manifold have disjoint closed balls around them. -/
theorem exists_balls (hA : A.Finite) : ∃ b : A × Metric.closedBall (0 : E) 1 → M,
    IsClosedEmbedding b ∧ (∀ a, b (a, ⟨0, by simp⟩) = a) ∧
      ∀ r ≤ 1, IsOpen (b '' {p | ‖(p.2 : E)‖ < r}) := by
  obtain ⟨U, hU, hd⟩ := hA.t2_separation
  have hr : ∀ a : M, ∃ δ > 0, Metric.closedBall (chartAt E a a) δ ⊆
      (chartAt E a).target ∩ (chartAt E a).symm ⁻¹' U a := fun a =>
    Metric.nhds_basis_closedBall.mem_iff.1 (((chartAt E a).isOpen_inter_preimage_symm
      (hU a).2).mem_nhds ⟨mem_chart_target E a, by
        rw [mem_preimage, (chartAt E a).left_inv (mem_chart_source E a)]; exact (hU a).1⟩)
  choose δ hδ hb using hr
  let s : M → E → E := fun a x => chartAt E a a + δ a • x
  have hs : ∀ a x, ‖x‖ ≤ 1 → s a x ∈ Metric.closedBall (chartAt E a a) (δ a) := fun a x hx => by
    simp only [s, Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hδ a)]
    exact mul_le_of_le_one_right (hδ a).le hx
  have : Finite A := hA
  let b : A × Metric.closedBall (0 : E) 1 → M := fun p => (chartAt E (p.1 : M)).symm (s p.1 p.2)
  have hx : ∀ x : Metric.closedBall (0 : E) 1, ‖(x : E)‖ ≤ 1 := fun x =>
    mem_closedBall_zero_iff.1 x.2
  have hbc : Continuous b := continuous_prod_of_discrete_left.2 fun a =>
    (chartAt E (a : M)).continuousOn_symm.comp_continuous (by simp only [s]; fun_prop)
      fun x => (hb a (hs a x (hx x))).1
  have hbi : Function.Injective b := by
    rintro ⟨a, x⟩ ⟨a', x'⟩ h
    have h₁ := hb a (hs a x (hx x))
    have h₂ := hb a' (hs a' x' (hx x'))
    obtain rfl : a = a' := by
      by_contra hne
      exact disjoint_left.1 (hd a.2 a'.2 fun h => hne (Subtype.ext h)) h₁.2
        ((congrArg (· ∈ U a') h).mpr h₂.2)
    have h := (chartAt E (a : M)).symm.injOn h₁.1 h₂.1 h
    exact Prod.ext rfl (Subtype.ext (smul_right_injective E (hδ a).ne' (add_left_cancel h)))
  refine ⟨b, hbc.isClosedEmbedding hbi, fun a => ?_, fun r hr => ?_⟩
  · simp [b, s]
  · have : b '' {p | ‖(p.2 : E)‖ < r} =
        ⋃ a : A, (chartAt E (a : M)).symm '' Metric.ball (chartAt E (a : M) a) (δ a * r) := by
      ext m
      simp only [mem_image, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨a, x⟩, hx, rfl⟩
        refine ⟨a, s a x, ?_, rfl⟩
        simp only [s, Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hδ a)]
        exact mul_lt_mul_of_pos_left hx (hδ a)
      · rintro ⟨a, y, hy, rfl⟩
        have h : ‖(δ a)⁻¹ • (y - chartAt E (a : M) a)‖ < r := by
          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hδ a), inv_mul_lt_iff₀ (hδ a)]
          rwa [Metric.mem_ball, dist_eq_norm] at hy
        refine ⟨(a, ⟨_, by simpa using h.le.trans hr⟩), h, ?_⟩
        simp [b, s, smul_smul, mul_inv_cancel₀ (hδ a).ne']
    rw [this]
    exact isOpen_iUnion fun a => (chartAt E (a : M)).isOpen_image_symm_of_subset_target
      Metric.isOpen_ball fun y hy => (hb a (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (mul_le_of_le_one_right (hδ a).le hr) hy))).1

include E in
/-- **Off finitely many points** a closed manifold is pushed, by a homotopy, into a compact set. -/
theorem exists_homotopic_isCompact [CompactSpace M] (hA : A.Finite) : ∃ D ⊆ Aᶜ, IsCompact D ∧
    ∃ f : C(↥Aᶜ, ↥Aᶜ), (ContinuousMap.id _).Homotopic f ∧ ∀ m, (f m : M) ∈ D := by
  obtain ⟨b, hb, hbA, ho⟩ := exists_balls E hA
  have hmem : ∀ p, b p ∈ A ↔ (p.2 : E) = 0 := fun p => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact congrArg (fun p => (p.2 : E)) (hb.injective (hbA ⟨_, h⟩)).symm
    · have : p = (p.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext h)
      rw [this, hbA]
      exact p.1.2
  -- the factor by which a vector is stretched
  let c : I → E → ℝ := fun s x => 1 - s + s * max 1 (2 * ‖x‖)⁻¹
  have hc : ∀ s x, 1 ≤ c s x := fun s x => by
    have := mul_le_mul_of_nonneg_left (le_max_left 1 (2 * ‖x‖)⁻¹) s.2.1
    simp only [c]
    linarith
  have hn : ∀ s x, x ≠ 0 → ‖c s x • x‖ = (1 - s) * ‖x‖ + s * max ‖x‖ (1 / 2) := fun s x hx => by
    have h : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hc s x)), add_mul, mul_assoc,
      max_mul_of_nonneg _ _ h.le, one_mul, mul_inv, mul_assoc, inv_mul_cancel₀ h.ne', mul_one,
      one_div]
  have hn₁ : ∀ s (x : E), ‖x‖ ≤ 1 → c s x • x ∈ Metric.closedBall (0 : E) 1 := fun s x hx => by
    rcases eq_or_ne x 0 with rfl | h
    · simp
    rw [mem_closedBall_zero_iff, hn s x h]
    nlinarith [max_le hx (by norm_num : (1 / 2 : ℝ) ≤ 1), s.2.1, s.2.2]
  have hc₁ : ∀ s (x : E), 1 / 2 ≤ ‖x‖ → c s x • x = x := fun s x hx => by
    have : max 1 (2 * ‖x‖)⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ (by linarith))
    simp only [c, this, mul_one, sub_add_cancel, one_smul]
  have hx : ∀ x : Metric.closedBall (0 : E) 1, ‖(x : E)‖ ≤ 1 := fun x =>
    mem_closedBall_zero_iff.1 x.2
  have hP : ∀ p : b ⁻¹' Aᶜ, (p.1.2 : E) ≠ 0 := fun p h => p.2 ((hmem _).2 h)
  let F : C(I × (b ⁻¹' Aᶜ), ↥Aᶜ) :=
    { toFun := fun q => ⟨b (q.2.1.1, ⟨c q.1 q.2.1.2 • q.2.1.2, hn₁ _ _ (hx _)⟩), fun h =>
        smul_ne_zero (zero_lt_one.trans_le (hc _ _)).ne' (hP q.2) ((hmem _).1 h)⟩
      continuous_toFun := by
        have : ∀ q : I × (b ⁻¹' Aᶜ), 2 * ‖(q.2.1.2 : E)‖ ≠ 0 := fun q =>
          mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 (hP q.2))
        refine (hb.continuous.comp ((by fun_prop : Continuous _).prodMk
          (Continuous.subtype_mk ?_ _))).subtype_mk _
        simp only [c]
        fun_prop (disch := exact this _) }
  let Q : Set ↥Aᶜ := {m | (m : M) ∉ b '' {p | ‖(p.2 : E)‖ < 1}}
  have hQ : IsClosed Q := (ho 1 le_rfl).isClosed_compl.preimage continuous_subtype_val
  have cases : ∀ m, (∃ p : b ⁻¹' Aᶜ, ⟨b p, p.2⟩ = m) ∨ m ∈ Q := fun m => by
    by_cases hm : m ∈ Q
    · exact .inr hm
    · obtain ⟨p, -, hp⟩ := not_not.1 hm
      exact .inl ⟨⟨p, (congrArg (· ∈ Aᶜ) hp).mpr m.2⟩, Subtype.ext hp⟩
  obtain ⟨L, hL, hL'⟩ := HQFT.Model.exists_continuousMap_sumElim
    ((IsClosedEmbedding.id (X := I)).prodMap (hb.restrictPreimage Aᶜ))
    ((IsClosedEmbedding.id (X := I)).prodMap hQ.isClosedEmbedding_subtypeVal)
    (eq_univ_of_forall fun ⟨t, m⟩ => by
      obtain ⟨p, rfl⟩ | hm := cases m
      exacts [.inl ⟨(t, p), rfl⟩, .inr ⟨(t, ⟨m, hm⟩), rfl⟩]) F
    ⟨fun q => q.2.1, by fun_prop⟩ (by
      rintro ⟨t, p, hp⟩ ⟨t', m, hm⟩ e
      have e : b p = m := congrArg Subtype.val (Prod.ext_iff.1 e).2
      have h : 1 ≤ ‖(p.2 : E)‖ := not_lt.1 fun h => hm ⟨p, h, e⟩
      have hp' : (p.1, ⟨c t p.2 • p.2, hn₁ _ _ (hx _)⟩) = p :=
        Prod.ext rfl (Subtype.ext (hc₁ t p.2 (by linarith)))
      exact Subtype.ext ((congrArg b hp').trans e))
  refine ⟨(b '' {p | ‖(p.2 : E)‖ < 1 / 2})ᶜ, fun m hm hA => hm ⟨(⟨m, hA⟩, ⟨0, by simp⟩), by simp,
    hbA _⟩, (ho _ (by norm_num)).isClosed_compl.isCompact, L.comp ⟨fun m => (1, m), by fun_prop⟩,
    ⟨⟨L, fun m => ?_, fun m => rfl⟩⟩, fun m => ?_⟩
  · obtain ⟨p, rfl⟩ | hm := cases m
    · refine (hL (0, p)).trans (Subtype.ext (congrArg b (Prod.ext rfl (Subtype.ext ?_))))
      simp [c]
    · exact hL' (0, ⟨m, hm⟩)
  · rintro ⟨q, hq, e⟩
    obtain ⟨p, rfl⟩ | hm := cases m
    · have e : ‖(q.2 : E)‖ = ‖c 1 p.1.2 • (p.1.2 : E)‖ := congrArg (fun p => ‖(p.2 : E)‖)
        (hb.injective (e.trans (congrArg Subtype.val (hL (1, p)))))
      have hq : ‖(q.2 : E)‖ < 1 / 2 := hq
      rw [e, hn _ _ (hP p), Icc.coe_one, sub_self, zero_mul, zero_add, one_mul] at hq
      exact (le_max_right _ _).not_gt hq
    · have hq : ‖(q.2 : E)‖ < 1 := lt_trans hq (by norm_num)
      exact hm ⟨q, hq, e.trans (congrArg Subtype.val (hL' (1, ⟨m, hm⟩)))⟩

end Push

/-- The inclusion of a compact set in an open subset of a closed manifold factors through a grid
complex. -/
theorem exists_gridComplex_between {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {D V : Set M} (hD : IsCompact D)
    (hV : IsOpen V) (hDV : D ⊆ V) : ∃ (N : ℕ) (K : Finset (GridCell (Fin N))) (_ : IsComplex K)
      (e : C(D, support K)) (r : C(support K, V)), ∀ d, (r (e d) : M) = d := by
  obtain ⟨N, K₀, -, e₀, r₀, hr₀⟩ := exists_retract_gridComplex_euclidean M n
  have hi : Function.Injective fun m => (e₀ m : Fin N → ℝ) := fun m m' h =>
    (hr₀ m).symm.trans ((congrArg r₀ (Subtype.ext h)).trans (hr₀ m'))
  have hc : Continuous fun m => (e₀ m : Fin N → ℝ) := by fun_prop
  cases isEmpty_or_nonempty M with
  | inl hM =>
    have : IsEmpty (support (∅ : Finset (GridCell (Fin 0)))) :=
      ⟨fun x => by simpa [support] using x.2⟩
    exact ⟨0, ∅, isComplex_empty, ⟨fun d => isEmptyElim d.1, continuous_of_discreteTopology⟩,
      ⟨isEmptyElim, continuous_of_discreteTopology⟩, fun d => isEmptyElim d.1⟩
  | inr hM =>
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (fun x => (chartAt _ x).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
  have he := (hc.isClosedEmbedding hi).isEmbedding
  have hinv : ContinuousOn (Function.invFun fun m => (e₀ m : Fin N → ℝ))
      ((fun m => (e₀ m : Fin N → ℝ)) '' D) := by
    refine ContinuousOn.mono ?_ (image_subset_range _ D)
    rw [continuousOn_iff_continuous_domRestrict]
    refine he.toHomeomorph.symm.continuous.congr fun y => ?_
    obtain ⟨m, rfl⟩ := he.toHomeomorph.surjective y
    rw [Homeomorph.symm_apply_apply]
    exact (Function.leftInverse_invFun hi m).symm
  obtain ⟨U, g, hU, hDU, -, hg, hgV, hgf⟩ := hasNeighbourhoodExtension_biUnion
    (E := Fin N → ℝ) t (fun x : M => (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (fun x => (chartAt _ x).open_source) (fun x => hasNeighbourhoodExtension_source (chartAt _ x))
    V hV ((subset_univ V).trans ht) univ ((fun m => (e₀ m : Fin N → ℝ)) '' D) _ isOpen_univ
    (hD.image hc).isClosed (hinv.mono inter_subset_left) (by
      rintro _ ⟨⟨m, hm, rfl⟩, -⟩
      exact (Function.leftInverse_invFun hi m).symm ▸ hDV hm)
  rw [inter_univ] at hDU hgf
  obtain ⟨s, K, hs, hK, hDK, hKU⟩ := exists_isComplex_of_isCompact (hD.image hc) hU hDU
  refine ⟨N, K, hK, ⟨fun d => ⟨s • (e₀ d : Fin N → ℝ), hDK _ ⟨d, d.2, rfl⟩⟩, by fun_prop⟩,
    ⟨fun y : support K => ⟨g (s⁻¹ • (y : Fin N → ℝ)), hgV (hKU y y.2)⟩,
      (hg.comp_continuous (f := fun y : support K => s⁻¹ • (y : Fin N → ℝ)) (by fun_prop)
        fun y => hKU y y.2).subtype_mk _⟩, fun d => ?_⟩
  change g (s⁻¹ • s • (e₀ d : Fin N → ℝ)) = d
  rw [inv_smul_smul₀ hs.ne', hgf ⟨d, d.2, rfl⟩]
  exact Function.leftInverse_invFun hi d

section Loops

variable {S X : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [TopologicalSpace X]

/-- Let `f` be homotopic to the identity.  If a homotopy from `h` to itself, composed with `f`, is
homotopic to the constant one with fixed ends, then so is the homotopy itself. -/
theorem exists_square_of_comp {f : C(S, S)} (H : (ContinuousMap.id S).Homotopy f) {h : C(S, X)}
    (K : h.Homotopy h) (T : C(S × I × I, X)) (h₀ : ∀ m t, T (m, 0, t) = K (t, f m))
    (h₁ : ∀ m t, T (m, 1, t) = h (f m))
    (hT : ∀ m s, T (m, s, 0) = h (f m) ∧ T (m, s, 1) = h (f m)) :
    ∃ S : C(S × I × I, X), (∀ m t, S (m, 0, t) = K (t, m)) ∧ (∀ m t, S (m, 1, t) = h m) ∧
      ∀ m s, S (m, s, 0) = h m ∧ S (m, s, 1) = h m := by
  -- the loop in the space of maps
  let κ : Path h h :=
    { toFun := K.curry
      continuous_toFun := K.curry.continuous
      source' := ContinuousMap.ext K.apply_zero
      target' := ContinuousMap.ext K.apply_one }
  let c : C(C(S, X), C(S, X)) := ⟨fun φ => φ.comp f, ContinuousMap.continuous_precomp f⟩
  let F : (ContinuousMap.id C(S, X)).Homotopy c :=
    { toFun := fun p => p.2.comp (H.curry p.1)
      continuous_toFun := continuous_snd.compCM (H.curry.continuous.comp continuous_fst)
      map_zero_left := fun φ => ContinuousMap.ext fun m => congrArg φ (H.apply_zero m)
      map_one_left := fun φ => ContinuousMap.ext fun m => congrArg φ (H.apply_one m) }
  have hc : (κ.map c.continuous).Homotopic (.refl (c h)) := ⟨
    { toFun := (T.comp ⟨fun p : (I × I) × S => (p.2, p.1), by fun_prop⟩).curry
      continuous_toFun := ContinuousMap.continuous _
      map_zero_left := fun t => ContinuousMap.ext fun m => h₀ m t
      map_one_left := fun t => ContinuousMap.ext fun m => h₁ m t
      prop' := by
        rintro s t (rfl | rfl)
        exacts [ContinuousMap.ext fun m => (hT m s).1.trans (congrArg (· (f m)) κ.source).symm,
          ContinuousMap.ext fun m => (hT m s).2.trans (congrArg (· (f m)) κ.target).symm] }⟩
  have hκ : κ.Homotopic (.refl h) := by
    let τ : Path h (c h) := F.evalAt h
    have e : (κ.trans τ).Homotopic (τ.trans (κ.map c.continuous)) :=
      Path.Homotopic.map_trans_evalAt F κ
    have e := (e.trans (.hcomp (.refl τ) hc)).trans (.trans_refl τ)
    have e' : κ.Homotopic (κ.trans (τ.trans τ.symm)) :=
      (Path.Homotopic.trans_refl κ).symm.trans (.hcomp (.refl κ) (.symm (.trans_symm τ)))
    exact (e'.trans (.symm (.trans_assoc _ _ _))).trans
      ((Path.Homotopic.hcomp e (.refl _)).trans (.trans_symm τ))
  obtain ⟨L⟩ := hκ
  let L' : C(I × I, C(S, X)) := L.toContinuousMap
  refine ⟨L'.uncurry.comp ⟨fun p => (p.2, p.1), by fun_prop⟩, fun m t => ?_, fun m t => ?_,
    fun m s => ⟨?_, ?_⟩⟩
  · exact congrArg (· m) (L.apply_zero t)
  · exact congrArg (· m) (L.apply_one t)
  · exact congrArg (· m) (L.source s)
  · exact congrArg (· m) (L.target s)

end Loops

/-- **Self-homotopies off finitely many points.**  Let `A` be a finite set of points, none of them a
base point, of a closed manifold of dimension at least two.  In a space of type `K(G, 1)` a homotopy
from a map off `A` to itself that fixes the base points is homotopic, with fixed ends, to the
constant homotopy. -/
theorem exists_square_refl_off {X G : Type*} [TopologicalSpace X] [Group G]
    (hX : IsEilenbergMacLaneOneB G X) {n : ℕ} (hn : 2 ≤ n) (M : HQFT.PointedClosedManifold n)
    {A : Set M.M} (hA : A.Finite) (hb : Disjoint A M.basepoints) {h : C(↥Aᶜ, X)} (K : h.Homotopy h)
    (hK : ∀ p : ↥Aᶜ, (p : M.M) ∈ M.basepoints → ∀ t, K (t, p) = h p) :
    ∃ S : C(↥Aᶜ × I × I, X), (∀ m t, S (m, 0, t) = K (t, m)) ∧ (∀ m t, S (m, 1, t) = h m) ∧
      ∀ m s, S (m, s, 0) = h m ∧ S (m, s, 1) = h m := by
  have := hX.1
  obtain ⟨x₀⟩ := hX.1.nonempty
  obtain ⟨U, -, hsurj, hinj⟩ := exists_transport_of_mulEquiv x₀ (hX.2 x₀).1.some
  -- the track of a base point is constant, and the others are conjugate to it
  have htr : ∀ m, U.toFun (K.evalAt m) = 1 := fun m => by
    obtain ⟨p, ⟨hp, hpm⟩, -⟩ := M.existsUnique_basepoint m
    have hpA : p ∉ A := fun h => disjoint_left.1 hb h hp
    have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast hn
    obtain ⟨γ⟩ := (Manifold.joinedIn_compl_finite hr hA m.2 hpA hpm).joined_subtype
    have hγ := congrArg (fun τ : PathTransport ↥Aᶜ G => τ.toFun γ)
      (pullTransport_eq_gauge_of_homotopy U K)
    have hpK : U.toFun (K.evalAt ⟨p, hpA⟩) = 1 :=
      (U.toFun_congr _ (Path.refl (h ⟨p, hpA⟩)) fun t => hK _ hp t).trans (U.map_refl _)
    simp only [PathTransport.gauge_toFun, hpK, mul_one] at hγ
    simpa using hγ
  obtain ⟨D, hDA, hD, f, ⟨H⟩, hf⟩ := exists_homotopic_isCompact (EuclideanSpace ℝ (Fin n)) hA
  obtain ⟨N, C, hC, e, r, hr⟩ := exists_gridComplex_between n hD hA.isClosed.isOpen_compl hDA
  obtain ⟨T, hT₀, hT₁, hT⟩ := exists_square_of_evalAt_eq hsurj hinj (fun x => (hX.2 x).2) hC
    (.id _) (.id _) (fun _ => rfl) (K.compContinuousMap r) (.refl _) fun z =>
      ((U.toFun_congr _ (K.evalAt (r z)) fun _ => rfl).trans (htr _)).trans
        ((U.toFun_congr _ (Path.refl (h (r z))) fun _ => rfl).trans (U.map_refl _)).symm
  have := hA.isClosed.isOpen_compl.locallyCompactSpace
  let u : C(↥Aᶜ, support C) := e.comp ⟨fun m => ⟨f m, hf m⟩, by fun_prop⟩
  have hu : ∀ m, r (u m) = f m := fun m => Subtype.ext (hr _)
  refine exists_square_of_comp H K (T.comp ⟨fun p => (u p.1, p.2), by fun_prop⟩) (fun m t => ?_)
    (fun m t => ?_) fun m s => ⟨?_, ?_⟩
  · exact (hT₀ (u m) t).trans (congrArg (fun m => K (t, m)) (hu m))
  · exact (hT₁ (u m) t).trans (congrArg h (hu m))
  · exact (hT (u m) s).1.trans (congrArg h (hu m))
  · exact (hT (u m) s).2.trans (congrArg h (hu m))

end Supplements.GraphHQFT
