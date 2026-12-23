/-
Collars of manifolds near a boundary point, and gluing of germs.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Germs

/-!
# Collars near a boundary point

Near a boundary point a piecewise-linear manifold is the product of its boundary with a half line.
Isomorphisms of germs of two closed sets that agree on the intersection combine to one of the
union.

## Main results

* `PLTopology.exists_collar_germ`: the product structure near a boundary point.
* `PLTopology.IsGermIso.union`: isomorphisms of germs combine.
-/

open Set Filter Topology PLBlob

namespace PLTopology

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {k : ℕ}

/-- The smallest coordinate of a point. -/
def minCoord (w : Fin (k + 1) → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty w

theorem minCoord_le (w : Fin (k + 1) → ℝ) (i : Fin (k + 1)) : minCoord w ≤ w i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem exists_eq_minCoord (w : Fin (k + 1) → ℝ) : ∃ i, w i = minCoord w := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
  exact ⟨i, hi.symm⟩

theorem isPLOn_minCoord (s : Set (Fin (k + 1) → ℝ)) :
    IsPLOn (minCoord : (Fin (k + 1) → ℝ) → ℝ) s :=
  isPLOn_inf' (f := fun i (w : Fin (k + 1) → ℝ) => w i) _
    fun i _ => isPLOn_apply i s

theorem minCoord_eq_zero_iff {w : Fin (k + 1) → ℝ} (hw : w ∈ orthant (k + 1)) :
    minCoord w = 0 ↔ w ∈ boundarySet (k + 1) (orthant (k + 1)) := by
  rw [mem_boundarySet_orthant_iff hw]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_minCoord w
    exact ⟨i, hi.trans h⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := exists_eq_minCoord w
    exact le_antisymm (hi ▸ minCoord_le w i) (hj ▸ hw j)

/-- The orthant is the product of its boundary and a half line. -/
theorem isGermIso_orthant {y : Fin (k + 1) → ℝ} (hy : y ∈ boundarySet (k + 1) (orthant (k + 1))) :
    IsGermIso (fun w : Fin (k + 1) → ℝ => (w - fun _ => minCoord w, minCoord w))
      (fun p => p.1 + fun _ => p.2) (orthant (k + 1)) y
      (boundarySet (k + 1) (orthant (k + 1)) ×ˢ Ici 0) (y, 0) := by
  have h0 : minCoord y = 0 := (minCoord_eq_zero_iff (boundarySet_subset _ hy)).2 hy
  have hle : ∀ w ∈ orthant (k + 1), 0 ≤ minCoord w := fun w hw => by
    obtain ⟨i, hi⟩ := exists_eq_minCoord w
    exact hi ▸ hw i
  have hsub : ∀ (w : Fin (k + 1) → ℝ) (c : ℝ), minCoord (w + fun _ => c) = minCoord w + c := by
    intro w c
    obtain ⟨i, hi⟩ := exists_eq_minCoord w
    obtain ⟨j, hj⟩ := exists_eq_minCoord (w + fun _ => c)
    refine le_antisymm ((minCoord_le _ i).trans_eq (by simp [hi])) ?_
    rw [← hj]
    simpa using minCoord_le w j
  refine .of_affine (boundarySet_subset _ hy) (by ext <;> simp [h0]) ⟨univ, univ_mem, ?_⟩
    ⟨univ, univ_mem, ?_⟩ (.of_forall fun w hw => ⟨⟨?_, hle w hw⟩, by simp⟩)
    (.of_forall fun p hp => ⟨fun i => ?_, ?_⟩)
  · refine .prodMk (isPLOn_pi fun i => ?_) (isPLOn_minCoord _)
    exact (isPLOn_apply i _).sub (isPLOn_minCoord _)
  · exact isPLOn_of_isLinearMap ⟨fun p q => by ext; simp; ring, fun c p => by
      ext; simp; ring⟩ _
  · have h : (w - fun _ => minCoord w) ∈ orthant (k + 1) := fun i =>
      sub_nonneg.2 (minCoord_le w i)
    refine (minCoord_eq_zero_iff h).1 ?_
    have := hsub w (-minCoord w)
    rw [show (w - fun _ => minCoord w) = w + fun _ => -minCoord w by ext; simp [sub_eq_add_neg],
      this]
    ring
  · exact add_nonneg (boundarySet_subset _ hp.1 i) hp.2
  · have h : minCoord p.1 = 0 := (minCoord_eq_zero_iff (boundarySet_subset _ hp.1)).2 hp.1
    have h' : minCoord (p.1 + fun _ => p.2) = p.2 := by rw [hsub, h, zero_add]
    refine Prod.ext ?_ h'
    ext i
    simp [h']

/-- An isomorphism of germs is one at the nearby points. -/
theorem IsGermIso.eventually {f : V → W} {g : W → V} {P : Set V} {x : V} {Q : Set W} {y : W}
    (h : IsGermIso f g P x Q y) : ∀ᶠ z in 𝓝[P] x, IsGermIso f g P z Q (f z) := by
  obtain ⟨U, hU, hf⟩ := h.left_affine
  obtain ⟨U', hU', hg⟩ := h.right_affine
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.2 hU,
    h.tendsto.eventually (eventually_eventually_nhdsWithin.2 hU'),
    eventually_eventually_nhdsWithin.2 h.left_inv,
    h.tendsto.eventually (eventually_eventually_nhdsWithin.2 h.right_inv)] with z h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, rfl, ⟨U, h₂, hf⟩, ⟨U', h₃, hg⟩, h₄, h₅⟩

/-- An isomorphism of germs restricts to the boundaries. -/
theorem IsGermIso.boundary [NeZero k] {f : V → W} {g : W → V} {P : Set V} {x : V} {Q : Set W}
    {y : W} (h : IsGermIso f g P x Q y) (hx : x ∈ boundarySet k P) :
    IsGermIso f g (boundarySet k P) x (boundarySet k Q) y := by
  have := h.inter hx (Q' := boundarySet k Q)
    (h.eventually.mono fun z hz => mem_boundarySet_iff_of_sameGerm ⟨f, g, hz⟩)
  rwa [inter_eq_right.2 (boundarySet_subset P), inter_eq_right.2 (boundarySet_subset Q)] at this

/-- Near a boundary point a manifold is the product of its boundary with a half line, by an
isomorphism that is the identity on the boundary. -/
theorem exists_collar_germ {P : Set V} {x : V} (h : IsLocallyCube (k + 1) P x)
    (hx : x ∈ boundarySet (k + 1) P) : ∃ f g,
      IsGermIso f g P x (boundarySet (k + 1) P ×ˢ Ici (0 : ℝ)) (x, 0) ∧
        ∀ᶠ z in 𝓝[boundarySet (k + 1) P] x, f z = (z, 0) := by
  obtain ⟨y, f, g, hf⟩ := exists_sameGerm_orthant h (boundarySet_subset P hx)
  have hb := hf.boundary hx
  have := hf.trans ((isGermIso_orthant hb.mem_right).trans
    (hb.symm.prodMap (IsGermIso.refl (P := Ici (0 : ℝ)) self_mem_Ici)))
  refine ⟨_, _, this, ?_⟩
  filter_upwards [hb.left_inv] with z hz
  have h' := (minCoord_eq_zero_iff (boundarySet_subset _ hz.1)).2 hz.1
  simp only [Function.comp_apply, Prod.map, h', id]
  rw [show (f z - fun _ => (0 : ℝ)) = f z by ext; simp, hz.2]

omit [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] in
open Classical in
/-- Two maps that agree on the intersection of two closed sets combine near a point. -/
theorem eventually_piecewise_eq {f f' : V → W} {A B : Set V} {x : V}
    (hf : ∀ᶠ z in 𝓝[A ∩ B] x, f z = f' z) : ∀ᶠ z in 𝓝[B] x, A.piecewise f f' z = f' z := by
  rw [eventually_nhdsWithin_iff] at hf ⊢
  filter_upwards [hf] with z hz hzB
  by_cases hzA : z ∈ A
  · rw [piecewise_eq_of_mem _ _ _ hzA, hz ⟨hzA, hzB⟩]
  · rw [piecewise_eq_of_notMem _ _ _ hzA]

open Classical in
/-- Two piecewise-affine maps that agree on the intersection of two closed sets combine near a
point. -/
theorem exists_isPLOn_piecewise {f f' : V → W} {A B : Set V} {x : V} (hA : IsClosed A)
    (hB : IsClosed B) (h : ∃ U ∈ 𝓝[A] x, IsPLOn f U)
    (h' : ∃ U ∈ 𝓝[B] x, IsPLOn f' U) (hf : ∀ᶠ z in 𝓝[A ∩ B] x, f z = f' z) :
    ∃ U ∈ 𝓝[A ∪ B] x, IsPLOn (A.piecewise f f') U := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨U', hU', h'⟩ := h'
  have hev := eventually_nhdsWithin_iff.1 (eventually_piecewise_eq hf)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem (mem_nhdsWithin_iff_eventually.1 hU)
      (mem_nhdsWithin_iff_eventually.1 hU')) hev)
  refine ⟨A ∩ Metric.closedBall x r ∪ B ∩ Metric.closedBall x r, ?_, ?_⟩
  · rw [← union_inter_distrib_right]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x hr))
  refine .union (hA.inter Metric.isClosed_closedBall) (hB.inter Metric.isClosed_closedBall)
    ((h.mono fun z hz => (hball hz.2).1.1 hz.1).congr fun z hz => ?_)
    ((h'.mono fun z hz => (hball hz.2).1.2 hz.1).congr fun z hz => (hball hz.2).2 hz.1)
  exact piecewise_eq_of_mem _ _ _ hz.1

open Classical in
/-- Isomorphisms of germs of two closed sets that agree on the intersections combine. -/
theorem IsGermIso.union {f f' : V → W} {g g' : W → V} {A B : Set V} {x : V} {A' B' : Set W} {y : W}
    (hA : IsClosed A) (hB : IsClosed B) (hA' : IsClosed A') (hB' : IsClosed B')
    (h : IsGermIso f g A x A' y) (h' : IsGermIso f' g' B x B' y)
    (hf : ∀ᶠ z in 𝓝[A ∩ B] x, f z = f' z) (hg : ∀ᶠ w in 𝓝[A' ∩ B'] y, g w = g' w) :
    IsGermIso (A.piecewise f f') (A'.piecewise g g') (A ∪ B) x (A' ∪ B') y := by
  have hF := eventually_nhdsWithin_iff.1 (eventually_piecewise_eq hf)
  have hG := eventually_nhdsWithin_iff.1 (eventually_piecewise_eq hg)
  refine ⟨.inl h.mem, (piecewise_eq_of_mem _ _ _ h.mem).trans h.apply_eq,
    exists_isPLOn_piecewise hA hB h.left_affine h'.left_affine hf,
    exists_isPLOn_piecewise hA' hB' h.right_affine h'.right_affine hg, ?_, ?_⟩
  · rw [nhdsWithin_union, eventually_sup]
    constructor
    · filter_upwards [self_mem_nhdsWithin, h.left_inv] with z hz hz'
      rw [piecewise_eq_of_mem _ _ _ hz, piecewise_eq_of_mem _ _ _ hz'.1]
      exact ⟨.inl hz'.1, hz'.2⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hF, h'.left_inv,
        h'.tendsto.eventually (nhdsWithin_le_nhds hG)] with z hz hzF hz' hzG
      rw [hzF hz, hzG hz'.1]
      exact ⟨.inr hz'.1, hz'.2⟩
  · rw [nhdsWithin_union, eventually_sup]
    constructor
    · filter_upwards [self_mem_nhdsWithin, h.right_inv] with z hz hz'
      rw [piecewise_eq_of_mem _ _ _ hz, piecewise_eq_of_mem _ _ _ hz'.1]
      exact ⟨.inl hz'.1, hz'.2⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hG, h'.right_inv,
        h'.symm.tendsto.eventually (nhdsWithin_le_nhds hF)] with z hz hzG hz' hzF
      rw [hzG hz, hzF hz'.1]
      exact ⟨.inr hz'.1, hz'.2⟩

end PLTopology
