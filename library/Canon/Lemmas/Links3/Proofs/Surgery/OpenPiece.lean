/-
Interiors of manifolds with collared boundary.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.UniversalPairing.Union

/-!
# Interiors of manifolds with collared boundary

The interior of a compact manifold `A` with a collar of its boundary `S` is an open manifold with
an open collar `S × ℝ`.  A map of `A` which is one side of a two-sided collar can be traded for
a map of the interior that runs through the whole two-sided collar, and conversely.

## Main definitions

* `Published3.Links.IsOpenPiece`: an open manifold with an open collar is the interior of a
  manifold with a collar.

## Main results

* `Published3.Links.IsOpenPiece.exists_open`: the map of the interior.
* `Published3.Links.IsOpenPiece.exists_closed`: the map of the manifold with boundary.
* `Published3.Links.exists_isOpenPiece`: every manifold with a collar has such an interior.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB Manifold SmoothReparam

noncomputable section

namespace Published3.Links

/-- There is an odd diffeomorphism of the line that is the exponential function from `1` on. -/
theorem exists_odd_diffeomorph_eq_exp : ∃ h : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ,
    (∀ t, h (-t) = -h t) ∧ ∀ t, 1 ≤ t → h t = Real.exp t := by
  let f : ℝ → ℝ := fun t => step (-1) 1 t * Real.exp t
  have hf : ∀ t, HasDerivAt f (deriv (step (-1) 1) t * Real.exp t + step (-1) 1 t * Real.exp t) t :=
    fun t => (hasDerivAt_step (-1) 1 t).mul (Real.hasDerivAt_exp t)
  have hfs : ContDiff ℝ ∞ f := (contDiff_step (-1) 1).mul Real.contDiff_exp
  have h1 : ∀ t, 1 ≤ t → f t - f (-t) = Real.exp t := fun t ht => by
    simp [f, step_of_ge (by norm_num : (-1 : ℝ) < 1) ht,
      step_of_le (by norm_num : (-1 : ℝ) < 1) (neg_le_neg ht)]
  have hodd : ∀ t, f (-t) - f (- -t) = -(f t - f (-t)) := fun t => by
    rw [neg_neg]
    ring
  have hd : ∀ t, 0 < deriv (fun t => f t - f (-t)) t := fun t => by
    have h : HasDerivAt (fun t => f t - f (-t)) _ t :=
      (hf t).sub ((hf (-t)).comp t (hasDerivAt_neg t))
    rw [h.deriv]
    have hn := fun t => deriv_step_nonneg (by norm_num : (-1 : ℝ) < 1) t
    have hs : 0 < step (-1) 1 t ∨ 0 < step (-1) 1 (-t) := by
      rcases le_total 0 t with ht | ht
      · exact .inl (Real.smoothTransition.pos_of_pos (by linarith))
      · exact .inr (Real.smoothTransition.pos_of_pos (by linarith))
    have e := Real.exp_pos t
    have e' := Real.exp_pos (-t)
    have a := mul_nonneg (hn t) e.le
    have b := mul_nonneg (hn (-t)) e'.le
    have c := mul_nonneg (step_nonneg (-1) 1 t) e.le
    have d := mul_nonneg (step_nonneg (-1) 1 (-t)) e'.le
    rcases hs with hs | hs
    · linarith [mul_pos hs e]
    · linarith [mul_pos hs e']
  have htop : Tendsto (fun t => f t - f (-t)) atTop atTop :=
    Real.tendsto_exp_atTop.congr' (by
      filter_upwards [eventually_ge_atTop 1] with t ht using (h1 t ht).symm)
  have hbot : Tendsto (fun t => f t - f (-t)) atBot atBot := by
    refine (tendsto_neg_atTop_atBot.comp (htop.comp tendsto_neg_atBot_atTop)).congr fun t => ?_
    rw [comp_apply, comp_apply, hodd, neg_neg]
  exact ⟨diffeomorph _ (hfs.sub (hfs.comp contDiff_neg)) hd htop hbot, hodd, h1⟩

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) P]
  [IsManifold (𝓡 (m + 1)) ∞ P]

/-- A collar stays in the interior after its start. -/
theorem mem_interior_of_isCollar (ha : A.IsCollar a) {s : ℝ} (hs : 0 < s) (p : S.carrier) :
    a (halfLineMk s, p) ∈ (𝓡∂ (m + 1)).interior A.carrier := by
  rw [← ModelWithCorners.compl_boundary, ← A.isBoundary_boundaryMap.2.2.1]
  rintro ⟨p', hp⟩
  rw [← ha.2.2] at hp
  have h := congrArg (fun q => halfLineCoord q.1) (ha.2.1 hp)
  simp only [halfLineCoord_mk_of_nonneg le_rfl, halfLineCoord_mk_of_nonneg hs.le] at h
  exact hs.ne h

/-- By the map `ι`, the oriented open manifold `P` is the interior of the `S`-manifold `A`, and
`C` is the collar `a` without the boundary: the points at distance `exp (-t)` from the boundary
are at time `t` of the open collar, so that its positive end is at the boundary. -/
structure IsOpenPiece (A : SigmaManifold S) (a : EuclideanHalfSpace 1 × S.carrier → A.carrier)
    (o : Manifold.Orientation (𝓡 (m + 1)) P) (ι : P → A.carrier) (C : S.carrier × ℝ → P) :
    Prop where
  isCollar : A.IsCollar a
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι
  injective : Injective ι
  range_eq : range ι = (𝓡∂ (m + 1)).interior A.carrier
  preserves : o.Preserves A.orientation ι
  collar_eq : ∀ p t, ι (C (p, t)) = a (halfLineMk (Real.exp (-t)), p)

namespace IsOpenPiece

variable {o : Manifold.Orientation (𝓡 (m + 1)) P} {ι : P → A.carrier} {C : S.carrier × ℝ → P}

/-- The boundary is where the collar starts. -/
theorem notMem_boundary (h : IsOpenPiece A a o ι C) (y : P) (p : S.carrier) :
    ι y ≠ A.boundaryMap p := fun e => by
  have h1 : A.boundaryMap p ∈ (𝓡∂ (m + 1)).boundary A.carrier :=
    A.isBoundary_boundaryMap.2.2.1 ▸ mem_range_self p
  rw [← e, ← ModelWithCorners.compl_interior] at h1
  exact h1 (h.range_eq ▸ mem_range_self y)

/-- The points of the interior in the collar are those of the open collar. -/
theorem exists_of_mem_range (h : IsOpenPiece A a o ι C) {y : P} (hy : ι y ∈ range a) :
    ∃ p t, y = C (p, t) := by
  obtain ⟨⟨s, p⟩, hs⟩ := hy
  have h0 : 0 < halfLineCoord s := (halfLineCoord_nonneg s).lt_of_ne fun e => by
    refine h.notMem_boundary y p ?_
    rw [← h.isCollar.2.2, ← hs, e, halfLineMk_coord]
  refine ⟨p, -Real.log (halfLineCoord s), h.injective ?_⟩
  rw [h.collar_eq, neg_neg, Real.exp_log h0, halfLineMk_coord, hs]

/-- The change of coordinates from the open collar to the collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_time (S : ClosedOrientedManifold m) :
    IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      fun q : S.carrier × ℝ => (halfLineMk (Real.exp (-q.2)), q.1) := fun q =>
  IsLocalDiffeomorphAt.comp _ _
    ((Diffeomorph.prodComm (𝓡 m) 𝓘(ℝ) S.carrier ℝ ∞).isLocalDiffeomorph q)
    (isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 m) (N := S.carrier) isRealCoord_halfLine
      (U := univ) (V := Ioi 0) isOpen_univ isOpen_Ioi (φ := fun t => Real.exp (-t))
      (ψ := fun s => -Real.log s) (Real.contDiff_exp.comp contDiff_neg).contDiffOn
      (Real.contDiffOn_log.mono fun s (hs : 0 < s) => hs.ne').neg
      (fun t _ _ => ⟨Real.exp_pos _, (Real.exp_pos _).le⟩) (fun s _ _ => ⟨trivial, trivial⟩)
      (fun t _ _ => by simp) (fun s hs _ => by simp [Real.exp_log hs]) (mem_univ _))

/-- The open collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar (h : IsOpenPiece A a o ι C) :
    IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ)) (𝓡 (m + 1)) ∞ C := fun q => by
  refine isLocalDiffeomorphAt_of_comp_left h.injective (h.isLocalDiffeomorph _) ?_
  rw [show ι ∘ C = a ∘ fun q : S.carrier × ℝ => (halfLineMk (Real.exp (-q.2)), q.1) from
    funext fun q => h.collar_eq q.1 q.2]
  exact IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_time S q) (h.isCollar.1 _)

/-- The open collar is injective. -/
theorem injective_collar (h : IsOpenPiece A a o ι C) : Injective C := fun q q' e => by
  have e' := h.isCollar.2.1 (((h.collar_eq q.1 q.2).symm.trans (congrArg ι e)).trans
    (h.collar_eq q'.1 q'.2))
  have e'' := congrArg halfLineCoord (congrArg Prod.fst e')
  rw [halfLineCoord_mk_of_nonneg (Real.exp_pos _).le,
    halfLineCoord_mk_of_nonneg (Real.exp_pos _).le] at e''
  exact Prod.ext (congrArg Prod.snd e') (neg_injective (Real.exp_injective e''))

/-- Near a point off the open collar only its negative end is found. -/
theorem eventually_le (h : IsOpenPiece A a o ι C) {y : P} (hy : y ∉ range C) (c : ℝ) :
    ∀ᶠ y' in 𝓝 y, ∀ p t, y' = C (p, t) → t ≤ c := by
  have hcl := isClosed_image_halfLineCoord_le h.isCollar.1.contMDiff.continuous (Real.exp (-c))
  have hy' : ι y ∉ a '' {q | halfLineCoord q.1 ≤ Real.exp (-c)} := fun ⟨q, _, hq⟩ => by
    obtain ⟨p, t, rfl⟩ := h.exists_of_mem_range ⟨q, hq⟩
    exact hy ⟨_, rfl⟩
  filter_upwards [h.isLocalDiffeomorph.contMDiff.continuous.continuousAt.preimage_mem_nhds
    (hcl.isOpen_compl.mem_nhds hy')]
  rintro _ hz p t rfl
  by_contra ht
  refine hz ⟨_, ?_, (h.collar_eq p t).symm⟩
  change halfLineCoord (halfLineMk (Real.exp (-t))) ≤ _
  rw [halfLineCoord_mk_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 (neg_le_neg (not_le.1 ht).le)

/-- Near a point at a negative time of the open collar the time stays bounded. -/
theorem eventually_le_collar (h : IsOpenPiece A a o ι C) (p : S.carrier) :
    ∀ᶠ y in 𝓝 (C (p, -2)), ∀ p' t, y = C (p', t) → t ≤ -1 := by
  filter_upwards [(h.isLocalDiffeomorph_collar.isLocalHomeomorph.isOpenMap _
    (isOpen_univ.prod (isOpen_Iio (a := (-1 : ℝ))))).mem_nhds
      ⟨(p, -2), ⟨mem_univ _, by norm_num⟩, rfl⟩]
  rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ p' t e
  rw [h.injective_collar e] at hq
  exact le_of_lt hq

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
  [IsManifold (𝓡 (m + 1)) ∞ X] {oX : Manifold.Orientation (𝓡 (m + 1)) X} {β : ℝ × S.carrier → X}
  {φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ}

/-- A smooth map that preserves orientations is a local diffeomorphism in the interior. -/
theorem isLocalDiffeomorphAt_of_preserves {f : A.carrier → X}
    (hf : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f) (ho : A.orientation.Preserves oX f)
    {x : A.carrier} (hx : x ∈ (𝓡∂ (m + 1)).interior A.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f x := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx (.of_forall fun y => hf y) ?_
  obtain ⟨L, hL, -⟩ := ho x
  rw [show ⇑(mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) f x) = ⇑L from funext fun v => (hL v).symm]
  exact L.bijective

/-- **From the manifold with boundary to its interior**: a map that is one side of a two-sided
collar gives one of the interior that runs through the whole two-sided collar. -/
theorem exists_open (h : IsOpenPiece A a o ι C) (hφ : ∀ t, φ (-t) = -φ t)
    (hφ' : ∀ t, 1 ≤ t → φ t = Real.exp t)
    (hβ : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ β) {f : A.carrier → X}
    (hf : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f) (ho : A.orientation.Preserves oX f)
    (hfa : ∀ q, f (a q) = β (-halfLineCoord q.1, q.2)) :
    ∃ g : P → X, IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ g ∧ o.Preserves oX g ∧
      (∀ p t, g (C (p, t)) = β (φ t, p)) ∧ ∀ y ∉ range C, g y = f (ι y) := by
  have hg : ∀ y, ∃ x, (∀ p t, y = C (p, t) → x = β (φ t, p)) ∧ (y ∉ range C → x = f (ι y)) :=
    fun y => by
      by_cases hy : y ∈ range C
      · obtain ⟨⟨p, t⟩, rfl⟩ := hy
        refine ⟨β (φ t, p), fun p' t' e => ?_, fun hy => absurd ⟨_, rfl⟩ hy⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.injective_collar e)
        rfl
      · exact ⟨f (ι y), fun p t e => absurd ⟨_, e.symm⟩ hy, fun _ => rfl⟩
  choose g hgC hg using hg
  have hloc : ∀ y, (∀ᶠ y' in 𝓝 y, ∀ p t, y' = C (p, t) → t ≤ -1) → f ∘ ι =ᶠ[𝓝 y] g := fun y hy => by
    filter_upwards [hy] with y' hy'
    by_cases hy : y' ∈ range C
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy
      rw [hgC _ p t rfl, comp_apply, h.collar_eq, hfa,
        halfLineCoord_mk_of_nonneg (Real.exp_pos _).le, ← hφ' (-t) (by linarith [hy' p t rfl]), hφ,
        neg_neg]
    · exact (hg y' hy).symm
  have hfι : ∀ y, IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (f ∘ ι) y := fun y =>
    IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorph y)
      (isLocalDiffeomorphAt_of_preserves hf ho (h.range_eq ▸ mem_range_self y))
  have hoι : ∀ y, o.PreservesAt oX (f ∘ ι) y := fun y =>
    (ho _).comp (h.preserves y) (hf.mdifferentiable (by simp) _)
      (h.isLocalDiffeomorph.mdifferentiable (by simp) y)
  have hgl : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ g := fun y => by
    by_cases hy : y ∈ range C
    · obtain ⟨q, rfl⟩ := hy
      refine isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorph_collar q) ?_
      rw [show g ∘ C = β ∘ (Diffeomorph.prodComm (𝓡 m) 𝓘(ℝ) S.carrier ℝ ∞).trans
        (φ.prodCongr (Diffeomorph.refl (𝓡 m) S.carrier ∞)) from
          funext fun q => hgC _ q.1 q.2 rfl]
      exact IsLocalDiffeomorphAt.comp _ _ (Diffeomorph.isLocalDiffeomorph _ q) (hβ _)
    · exact isLocalDiffeomorphAt_congr_of_eventuallyEq (hfι y) (hloc y (h.eventually_le hy _))
  refine ⟨g, hgl, fun y => ?_, fun p t => hgC _ p t rfl, hg⟩
  by_cases hy : y ∈ range C
  · obtain ⟨⟨p, t⟩, rfl⟩ := hy
    exact Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (isPreconnected_range ((h.isLocalDiffeomorph_collar.contMDiff.continuous).comp
        (Continuous.prodMk_right p))) (fun y _ => hgl y) ⟨-2, rfl⟩
        ((hoι _).congr_of_eventuallyEq (hloc _ (h.eventually_le_collar p))) ⟨t, rfl⟩
  · exact (hoι y).congr_of_eventuallyEq (hloc y (h.eventually_le hy _))

/-- **From the interior to the manifold with boundary**: a map of the interior that runs through
a two-sided collar gives one of the manifold with boundary that is one side of the collar. -/
theorem exists_closed (h : IsOpenPiece A a o ι C) (hφ : ∀ t, φ (-t) = -φ t)
    (hφ' : ∀ t, 1 ≤ t → φ t = Real.exp t)
    (hβ : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ β) {g : P → X}
    (hg : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ g) (ho : o.Preserves oX g)
    (hgC : ∀ p t, g (C (p, t)) = β (φ t, p)) :
    ∃ f : A.carrier → X, ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f ∧ A.orientation.Preserves oX f ∧
      (∀ q, f (a q) = β (-halfLineCoord q.1, q.2)) ∧ ∀ y ∉ range C, f (ι y) = g y := by
  have hf : ∀ x, ∃ z, (∀ q, x = a q → z = β (-halfLineCoord q.1, q.2)) ∧
      (x ∉ range a → ∀ y, ι y = x → z = g y) := fun x => by
    by_cases hx : x ∈ range a
    · obtain ⟨q, rfl⟩ := hx
      refine ⟨β (-halfLineCoord q.1, q.2), fun q' e => ?_, fun hx => absurd ⟨_, rfl⟩ hx⟩
      rw [h.isCollar.2.1 e]
    · have hi : x ∈ range ι := by
        rw [h.range_eq, ← ModelWithCorners.compl_boundary, ← A.isBoundary_boundaryMap.2.2.1]
        rintro ⟨p, rfl⟩
        exact hx ⟨_, h.isCollar.2.2 p⟩
      obtain ⟨y, rfl⟩ := hi
      exact ⟨g y, fun q e => absurd ⟨q, e.symm⟩ hx, fun _ y' e => by rw [h.injective e]⟩
  choose f hfa hf using hf
  have hfι : ∀ y ∉ range C, f (ι y) = g y := fun y hy => hf _ (fun hr => by
    obtain ⟨p, t, rfl⟩ := h.exists_of_mem_range hr
    exact hy ⟨_, rfl⟩) y rfl
  have hloc : ∀ y, (∀ᶠ y' in 𝓝 y, ∀ p t, y' = C (p, t) → t ≤ -1) → g =ᶠ[𝓝 y] f ∘ ι := fun y hy => by
    filter_upwards [hy] with y' hy'
    by_cases hy : y' ∈ range C
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy
      rw [hgC, comp_apply, h.collar_eq, hfa _ _ rfl, halfLineCoord_mk_of_nonneg (Real.exp_pos _).le,
        ← hφ' (-t) (by linarith [hy' p t rfl]), hφ, neg_neg]
    · exact (hfι y' hy).symm
  have hneg : ∀ q : ℝ × S.carrier, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)) ∞
      (fun q : ℝ × S.carrier => (-Real.exp (-q.1), q.2)) q := fun q =>
    isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 m) (N := S.carrier) isRealCoord_real
      (U := univ) (V := Iio 0) isOpen_univ isOpen_Iio (φ := fun t => -Real.exp (-t))
      (ψ := fun s => -Real.log (-s)) (Real.contDiff_exp.comp contDiff_neg).neg.contDiffOn
      ((Real.contDiffOn_log.comp contDiff_neg.contDiffOn
        fun s (hs : s < 0) => (neg_pos.2 hs).ne').neg)
      (fun t _ _ => ⟨neg_lt_zero.2 (Real.exp_pos _), trivial⟩) (fun s _ _ => ⟨trivial, trivial⟩)
      (fun t _ _ => by simp)
      (fun s hs _ => by rw [neg_neg, Real.exp_log (neg_pos.2 hs), neg_neg]) (mem_univ _)
  have hfl : ∀ y, IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f (ι y) := fun y => by
    refine isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorph y) ?_
    by_cases hy : y ∈ range C
    · obtain ⟨q, rfl⟩ := hy
      refine isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorph_collar q) ?_
      rw [show (f ∘ ι) ∘ C = (β ∘ fun q : ℝ × S.carrier => (-Real.exp (-q.1), q.2)) ∘
        Diffeomorph.prodComm (𝓡 m) 𝓘(ℝ) S.carrier ℝ ∞ from funext fun q => by
          rw [comp_apply, comp_apply, h.collar_eq, hfa _ _ rfl,
            halfLineCoord_mk_of_nonneg (Real.exp_pos _).le]
          rfl]
      exact IsLocalDiffeomorphAt.comp _ _ (Diffeomorph.isLocalDiffeomorph _ q)
        (IsLocalDiffeomorphAt.comp _ _ (hneg _) (hβ _))
    · exact isLocalDiffeomorphAt_congr_of_eventuallyEq (hg y) (hloc y (h.eventually_le hy _))
  have hcases : ∀ x, (∃ y, ι y = x) ∨ ∃ p, a (halfLineMk 0, p) = x := fun x => by
    by_cases hx : x ∈ (𝓡∂ (m + 1)).interior A.carrier
    · exact .inl (h.range_eq.symm.subset hx)
    · rw [← mem_compl_iff, ModelWithCorners.compl_interior, ← A.isBoundary_boundaryMap.2.2.1] at hx
      exact .inr (hx.imp fun p hp => (h.isCollar.2.2 p).trans hp)
  have hs : ∀ x, ContMDiffAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f x ∧
      Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) f x) := fun x => by
    rcases hcases x with ⟨y, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨(hfl y).contMDiffAt, ((hfl y).mfderivToContinuousLinearEquiv (by simp)).bijective⟩
    · exact contMDiffAt_bijective_mfderiv_of_seam (σ := -1) (by norm_num) (h.isCollar.1 _) (hβ _)
        fun q => by rw [hfa _ _ rfl, neg_one_mul]
  have hoι : ∀ y, (∀ᶠ y' in 𝓝 y, ∀ p t, y' = C (p, t) → t ≤ -1) →
      A.orientation.PreservesAt oX f (ι y) := fun y hy =>
    (h.preserves y).of_comp_right ((ho y).congr_of_eventuallyEq (hloc y hy))
      ((hs _).1.mdifferentiableAt (by simp)) (h.isLocalDiffeomorph.mdifferentiable (by simp) y)
  refine ⟨f, fun x => (hs x).1, fun x => ?_, fun q => hfa _ q rfl, hfι⟩
  by_cases hx : x ∈ range a
  · obtain ⟨⟨s, p⟩, rfl⟩ := hx
    refine Orientation.PreservesAt.of_isPreconnected
      (isPreconnected_range (h.isCollar.1.contMDiff.continuous.comp (Continuous.prodMk_left p)))
      (fun x _ => (hs x).1.of_le (by simp)) (fun x _ => (hs x).2) ⟨_, (h.collar_eq p (-2)).symm⟩
      (hoι _ (h.eventually_le_collar p)) ⟨s, rfl⟩
  · rcases hcases x with ⟨y, rfl⟩ | ⟨p, rfl⟩
    · exact hoι y (h.eventually_le (fun ⟨q, hq⟩ => hx ⟨_, hq ▸ (h.collar_eq q.1 q.2).symm⟩) _)
    · exact absurd ⟨_, rfl⟩ hx

end IsOpenPiece

/-- **Every manifold with a collar has an interior with an open collar.** -/
theorem exists_isOpenPiece (ha : A.IsCollar a) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) P)
      (_ : IsManifold (𝓡 (m + 1)) ∞ P) (o : Manifold.Orientation (𝓡 (m + 1)) P)
      (ι : P → A.carrier) (C : S.carrier × ℝ → P), IsOpenPiece A a o ι C := by
  let U : TopologicalSpace.Opens A.carrier :=
    ⟨(𝓡∂ (m + 1)).interior A.carrier, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩
  have hU := isLocalDiffeomorph_subtype_val (I := 𝓡∂ (m + 1)) (n := ∞) U
  have : BoundarylessManifold (𝓡∂ (m + 1)) U :=
    ⟨fun x => ((hU x).isInteriorPoint_iff (by simp)).2 x.2⟩
  let e := OverVectorSpace.diffeomorph (𝓡∂ (m + 1)) U ∞
  have he : (A.orientation.restrictOpens U).Preserves
      (OverVectorSpace.orientation (A.orientation.restrictOpens U)) e :=
    OverVectorSpace.preserves_equiv _
  refine ⟨OverVectorSpace (𝓡∂ (m + 1)) U, inferInstance, inferInstance, inferInstance,
    OverVectorSpace.orientation (A.orientation.restrictOpens U), Subtype.val ∘ e.symm,
    fun q => e ⟨_, mem_interior_of_isCollar ha (Real.exp_pos (-q.2)) q.1⟩, ha,
    fun y => IsLocalDiffeomorphAt.comp _ _ (e.symm.isLocalDiffeomorph y) (hU _),
    Subtype.val_injective.comp e.symm.injective, ?_, fun y => ?_, fun p t => ?_⟩
  · exact (e.symm.surjective.range_comp _).trans Subtype.range_val
  · exact (A.orientation.restrictOpens_preserves U _).comp (he.diffeomorph_symm y)
      (hU.mdifferentiable (by simp) _) (e.symm.mdifferentiable (by simp) y)
  · rw [comp_apply, e.symm_apply_apply]

end Published3.Links
