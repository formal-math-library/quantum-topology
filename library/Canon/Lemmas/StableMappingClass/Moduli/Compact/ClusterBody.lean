/-
The limit over the body of one cluster of branch values of a family of covers.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.BodyEnds
import Canon.Lemmas.StableMappingClass.Moduli.Compact.BoundedCover
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Cells
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Coordinates
import Canon.Lemmas.Manifold.GluedManifold

/-!
# The body of a cluster of branch values

A branched family is a family of smooth curves with functions that have poles at finite sets, are
coverings with `d` sheets over the values other than finitely many moving points, and have no
poles at the marks.  Along an ultrafilter the part of such a family over the body of a cluster
of the moving points tends to one compact surface, with maps into the curves.

## Main definitions

* `StableMappingClass.Moduli.offFinset`: the open complement of a finite set.
* `StableMappingClass.Moduli.IsBranchedFamily`: the family.
* `StableMappingClass.Moduli.Cluster.childPoint`, `StableMappingClass.Moduli.Cluster.childCenter`:
  the limit and the center of a child in the coordinate of its parent.
* `StableMappingClass.Moduli.bodyRadius`: the radius inside which ends are cut off.

## Main results

* `StableMappingClass.Moduli.IsBranchedFamily.exists_clusterBody`
-/

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- The open complement of a finite set. -/
def offFinset {X : Type*} [TopologicalSpace X] [T1Space X] (P : Finset X) : Opens X :=
  ⟨(P : Set X)ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩

variable {α : Type*} {g n m : ℕ}

/-- Smooth curves `D a` with functions `f a` that are holomorphic off the finite sets `P a`, have
poles there and are nowhere constant, and that are coverings with `d` sheets over the plane
without the points `z i a`; the marks are no poles. -/
structure IsBranchedFamily (D : α → StableNodalCurve g n) (f : ∀ a, (D a).carrier → ℂ)
    (P : ∀ a, Finset (D a).carrier) (z : Fin m → α → ℂ) (d : ℕ) : Prop where
  /-- The curves are smooth. -/
  nodes_eq : ∀ a, (D a).nodes = 0
  /-- There are poles. -/
  nonempty : ∀ a, (P a).Nonempty
  /-- There are sheets. -/
  pos : 0 < d
  /-- The functions are holomorphic off the poles. -/
  mdifferentiableAt : ∀ a, ∀ x ∉ P a, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f a) x
  /-- They have poles there. -/
  order_neg : ∀ a, ∀ p ∈ P a, RiemannSurface.order (f a) p < 0
  /-- They are not constant near any point. -/
  not_const : ∀ a, ∀ x ∉ P a, ¬∀ᶠ y in 𝓝 x, f a y = f a x
  /-- Off the moving values they are local diffeomorphisms. -/
  regular : ∀ a, ∀ x ∉ P a, f a x ∉ range (fun i => z i a) →
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (f a) x
  /-- Over the other values they are coverings. -/
  covering : ∀ a, IsCoveringMapOn (fun x : offFinset (P a) => f a x) (range fun i => z i a)ᶜ
  /-- There are `d` sheets. -/
  card : ∀ a, ∀ w ∉ range (fun i => z i a),
    ((fun x : offFinset (P a) => f a x) ⁻¹' {w}).encard = d
  /-- The marks are no poles. -/
  mark_notMem : ∀ a i, (D a).mark i ∉ P a

/-- Inside `|uᵏ| ≤ bodyRadius d` the ends are cut off: it is at most a quarter in the parameter
of every end. -/
def bodyRadius (d : ℕ) : ℝ :=
  (1 / 4) ^ d

/-- The cut radius is between zero and one. -/
theorem bodyRadius_mem {d : ℕ} (hd : 0 < d) : bodyRadius d ∈ Ioo (0 : ℝ) 1 :=
  ⟨pow_pos (by norm_num) _, pow_lt_one₀ (by norm_num) (by norm_num) hd.ne'⟩

/-- A point with parameter above a quarter is beyond the cut. -/
theorem bodyRadius_lt_pow {d k : ℕ} (hk : 0 < k) (hkd : k ≤ d) {x : ℝ} (hx : 1 / 4 < x) :
    bodyRadius d < x ^ k :=
  lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkd)
    (pow_lt_pow_left₀ hx (by norm_num) hk.ne')

namespace Cluster

variable (l : Ultrafilter α) (z : Fin m → α → ℂ) (S : Finset (Fin m))

/-- The limit of a child in the coordinate of its parent. -/
def childPoint (T : children l z S) : ℂ :=
  point l z S (mem_children.1 T.2).choose

/-- The center of a child in the coordinate of its parent. -/
def childCenter (D : α) (T : children l z S) : ℂ :=
  coord z S D (center z T.1 D)

variable {l z S}

/-- The limit of a child is the limit of its labels. -/
theorem childPoint_eq (T : children l z S) {i : Fin m} (hi : i ∈ T.1) :
    childPoint l z S T = point l z S i := by
  obtain ⟨-, hc⟩ := (mem_children.1 T.2).choose_spec
  exact (Finset.mem_filter.1 (hc.symm ▸ hi)).2.symm

/-- The center of a child tends to its limit. -/
theorem tendsto_childCenter (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    (hS : IsCluster l z S) (hcard : 1 < S.card) (T : children l z S) :
    Tendsto (fun D => childCenter l z S D T) l (𝓝 (childPoint l z S T)) := by
  obtain ⟨hT, hTS, -⟩ := isCluster_of_mem_children hz hS hcard T.2
  obtain ⟨i, hi⟩ := hT.1
  rw [childPoint_eq T hi]
  exact tendsto_coord_center hz hcard hT hTS hi

/-- The limits of two children are more than four separations apart. -/
theorem lt_norm_childPoint_sub {δ : ℝ}
    (hsep : ∀ (S : Finset (Fin m)) (i j : Fin m),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖)
    {T T' : children l z S} (h : T ≠ T') :
    4 * δ < ‖childPoint l z S T - childPoint l z S T'‖ := by
  refine hsep S _ _ fun he => h (Subtype.ext ?_)
  obtain ⟨hi, hiT⟩ := (mem_children.1 T.2).choose_spec
  obtain ⟨hj, hjT⟩ := (mem_children.1 T'.2).choose_spec
  rw [← hiT, ← hjT]
  exact Finset.filter_congr fun _ _ => by rw [he]

/-- A body is the closed body round the centers of the children, in its coordinate. -/
theorem mem_body_iff {δ : ℝ} {D : α} {w : ℂ} :
    w ∈ body l z δ S D ↔ coord z S D w ∈ coreSet (childCenter l z S D) δ (1 / δ) := by
  simp [body, zone, disc, coreSet, childCenter, Subtype.forall]

/-- The inverse of the coordinate. -/
theorem exists_homeomorph_coord {D : α} (h : 0 < radius z S D) :
    ∃ τ : ℂ ≃ₜ ℂ, ∀ w, τ.symm w = coord z S D w :=
  ⟨affineHomeomorph (center z S D) (R := (radius z S D : ℂ)) (Complex.ofReal_ne_zero.2 h.ne'),
    fun w => by
      change ((radius z S D : ℝ) : ℂ)⁻¹ * (-center z S D + w) = _
      rw [coord, neg_add_eq_sub, div_eq_inv_mul]⟩

end Cluster

variable {D : α → StableNodalCurve g n} {f : ∀ a, (D a).carrier → ℂ}
  {P : ∀ a, Finset (D a).carrier} {z : Fin m → α → ℂ} {d : ℕ}

open Cluster

/-- **The body of a cluster.**  Along the ultrafilter the parts of the family over the body of a
cluster tend to a compact surface with finitely many ends: eventually a map embeds it, off small
discs at the ends, onto the part over a larger body, almost conformally and reading the functions
as the parameters of the ends, and what is left off the ends goes onto the part over the body. -/
theorem IsBranchedFamily.exists_clusterBody (hf : IsBranchedFamily D f P z d)
    (l : Ultrafilter α) (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hsep : ∀ (S : Finset (Fin m)) (i j : Fin m),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖)
    {S : Finset (Fin m)} (hS : IsCluster l z S) (hcard : 1 < S.card) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (φ : X → ℂ) (M : ℕ) (o : Fin M → Option (children l z S))
      (k : Fin M → ℕ) (e : Fin M → OpenPartialHomeomorph X ℂ)
      (h : ∀ a, X → offFinset (P a)),
      (∀ b, 0 < k b ∧ k b ≤ d) ∧
      (∀ b, e b ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ (e b).target = ball 0 1) ∧
      Pairwise (Disjoint on fun b => (e b).source) ∧
      (∀ x, x ∉ range (fun b => (e b).symm 0) → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ x) ∧
      (∀ b, ∀ u ∈ ring 0 1,
        φ ((e b).symm u) = endValue (childPoint l z S) (fun _ => δ) (1 / δ) (o b) (u ^ k b)) ∧
      (∀ c, ∑ b with o b = c, k b = d) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ a in l,
        IsBodyMap (childCenter l z S a) δ (1 / δ) (bodyRadius d) d o k e
          (fun x : offFinset (P a) => coord z S a (f a x)) (h a) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun x => (h a x : (D a).carrier))
          {x | ∀ b, x ∉ (e b).symm '' closedBall 0 (1 / 4)} ∧
        HasDilatationLE (fun x => (h a x : (D a).carrier))
          {x | ∀ b, x ∉ (e b).symm '' closedBall 0 (1 / 4)} ε ∧
        (fun x => (h a x : (D a).carrier)) '' (⋃ b, (e b).source)ᶜ =
          {y | y ∉ P a ∧ f a y ∈ body l z δ S a} := by
  classical
  have ht := bodyRadius_mem hf.pos
  have hR : (0 : ℝ) < 1 / δ := by positivity
  have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hp1 : ∀ T : children l z S, ‖childPoint l z S T‖ ≤ 1 := fun T =>
    norm_point_le hz hcard (mem_children.1 T.2).choose_spec.1
  have hne : ∀ a, Nonempty (offFinset (P a)) := fun a => by
    obtain ⟨w, hw⟩ := (nonempty_compl (s := range fun i => z i a)).2 fun h =>
      (infinite_univ (α := ℂ)) (h ▸ finite_range _)
    exact ⟨((encard_ne_zero (s := (fun x : offFinset (P a) => f a x) ⁻¹' {w})).1
      (by rw [hf.card a w hw]; exact_mod_cast hf.pos.ne')).some⟩
  -- the moving points leave every compact set off the limits
  have hvals : ∀ K ⊆ (range (childPoint l z S))ᶜ, IsCompact K →
      ∀ᶠ a in l, ∀ i, coord z S a (z i a) ∉ K := by
    intro K hK hKc
    refine eventually_all.2 fun i => ?_
    by_cases hi : i ∈ S
    · refine (tendsto_point hz hcard hi).eventually (hKc.isClosed.isOpen_compl.mem_nhds fun h => ?_)
      exact hK h ⟨⟨_, mem_children.2 ⟨i, hi, rfl⟩⟩, childPoint_eq _ (mem_child hi)⟩
    · obtain ⟨C, hC⟩ := hKc.isBounded.exists_norm_le
      filter_upwards [(hS.tendsto_norm_coord_atTop hz hcard hi).eventually_gt_atTop C] with a ha hK'
      linarith [hC _ hK']
  have hF : ∀ K ⊆ (range (childPoint l z S))ᶜ, IsCompact K → ∀ᶠ a in l,
      IsCoveringMapOn (fun x : offFinset (P a) => coord z S a (f a x)) K ∧
      (∀ w ∈ K, ((fun x : offFinset (P a) => coord z S a (f a x)) ⁻¹' {w}).encard = d) ∧
      ∀ x : offFinset (P a), coord z S a (f a x) ∈ K → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω
        (fun y : offFinset (P a) => coord z S a (f a y)) x := by
    intro K hK hKc
    filter_upwards [hvals K hK hKc, eventually_radius_pos hz hcard] with a ha hr
    obtain ⟨τ, hτ⟩ := exists_homeomorph_coord hr
    have hsub : τ '' K ⊆ (range fun i => z i a)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩ ⟨i, hi : z i a = τ w⟩
      refine ha i ?_
      rwa [hi, ← hτ, τ.symm_apply_apply]
    have hcomp : (fun x : offFinset (P a) => coord z S a (f a x)) =
        τ.symm ∘ fun x : offFinset (P a) => f a x := funext fun x => (hτ _).symm
    refine ⟨?_, fun w hw => ?_, fun x hx => ?_⟩
    · have := ((hf.covering a).mono hsub).homeomorph_comp τ.symm
      rw [Homeomorph.symm_symm, τ.injective.preimage_image] at this
      exact hcomp ▸ this
    · rw [← hf.card a (τ w) (hsub (mem_image_of_mem τ hw))]
      congr 1
      ext x
      simp [hcomp, τ.symm_apply_eq]
    · refine IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ (IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ
        (Manifold.isLocalDiffeomorph_subtype_val (offFinset (P a)) x) (hf.regular a x x.2 ?_))
        (isLocalDiffeomorphAt_of_deriv_ne_zero (h := coord z S a)
          (Eventually.of_forall fun v => (contDiffAt_id.sub contDiffAt_const).div_const _) ?_)
      · rintro ⟨i, hi : z i a = f a x⟩
        exact ha i (hi ▸ hx)
      · change deriv (fun v => (v - center z S a) / (radius z S a : ℂ)) _ ≠ 0
        simp [hr.ne']
  obtain ⟨X, tX, cX, rX, hX, φ, M, o, k, e, h, hk, he, hed, hφ, hφe, hsum, hmap⟩ :=
    exists_body l (fun a (x : offFinset (P a)) => coord z S a (f a x)) (childPoint l z S)
      (fun T a => childCenter l z S a T) (fun T => tendsto_childCenter hz hS hcard T) hδ
      (fun T T' h => closedBall_disjoint_closedBall (by
        have := lt_norm_childPoint_sub hsep h
        rw [← dist_eq_norm] at this
        linarith)) hR (fun T => by linarith [hp1 T]) hf.pos hF
  have hkd : ∀ b, k b ≤ d := fun b => hsum (o b) ▸
    Finset.single_le_sum (f := k) (fun c _ => Nat.zero_le _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ b, rfl⟩)
  refine ⟨X, tX, cX, rX, hX, φ, M, o, k, e, h, fun b => ⟨hk b, hkd b⟩, he, hed,
    fun x hx => (hφ x hx).1, hφe, hsum, fun ε hε => ?_⟩
  have hc : ∀ᶠ a in l,
      (∀ T : children l z S, ‖childCenter l z S a T‖ + δ ≤ 1 / δ) ∧
      Pairwise (Disjoint on fun T : children l z S => ball (childCenter l z S a T) δ) ∧
      ∀ i ∈ S, ∀ T : children l z S, i ∈ T.1 →
        ‖coord z S a (z i a) - childCenter l z S a T‖ ≤ δ * bodyRadius d := by
    have h1 : ∀ᶠ a in l, ∀ T : children l z S,
        ‖childCenter l z S a T - childPoint l z S T‖ < δ := eventually_all.2 fun T =>
      (tendsto_iff_norm_sub_tendsto_zero.1
        (tendsto_childCenter hz hS hcard T)).eventually_lt_const hδ
    have h2 : ∀ᶠ a in l, ∀ (i : Fin m) (T : children l z S), i ∈ S → i ∈ T.1 →
        ‖coord z S a (z i a) - childCenter l z S a T‖ ≤ δ * bodyRadius d := by
      refine eventually_all.2 fun i => eventually_all.2 fun T => ?_
      by_cases hi : i ∈ S ∧ i ∈ T.1
      · have h3 := (tendsto_point hz hcard hi.1).sub (tendsto_childCenter hz hS hcard T)
        rw [childPoint_eq T hi.2, sub_self] at h3
        filter_upwards [(tendsto_norm_zero.comp h3).eventually_le_const (mul_pos hδ ht.1)]
          with a ha _ _ using ha
      · exact Eventually.of_forall fun a h h' => absurd ⟨h, h'⟩ hi
    filter_upwards [h1, h2] with a ha ha'
    refine ⟨fun T => ?_, fun T T' h => ball_disjoint_ball ?_, fun i hi T hT => ha' i T hi hT⟩
    · linarith [hp1 T, ha T, norm_le_insert' (childCenter l z S a T) (childPoint l z S T)]
    · rw [dist_eq_norm]
      have h5 := lt_norm_childPoint_sub hsep h
      have h6 := norm_sub_le_norm_sub_add_norm_sub (childPoint l z S T) (childCenter l z S a T)
        (childPoint l z S T')
      have h7 := norm_sub_le_norm_sub_add_norm_sub (childCenter l z S a T)
        (childCenter l z S a T') (childPoint l z S T')
      linarith [ha T, ha T', norm_sub_rev (childPoint l z S T) (childCenter l z S a T)]
  have hout : ∀ᶠ a in l, ∀ i ∉ S, 1 / δ / bodyRadius d ≤ ‖coord z S a (z i a)‖ := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i ∈ S
    · exact Eventually.of_forall fun a h => absurd hi h
    · filter_upwards [(hS.tendsto_norm_coord_atTop hz hcard hi).eventually_ge_atTop
        (1 / δ / bodyRadius d)] with a ha _ using ha
  filter_upwards [hc, hout, eventually_radius_pos hz hcard, hmap _ ht ε hε]
    with a ⟨hin, hdis, hnear⟩ hfar hr ha
  obtain ⟨hC1, hinj, hdil, hopen, himg, hend⟩ := ha _ rfl
  have hcardB : ∀ w ∈ bodySet (childCenter l z S a) δ (1 / δ) (bodyRadius d),
      ((fun x : offFinset (P a) => coord z S a (f a x)) ⁻¹' {w}).encard = d := by
    intro w hw
    obtain ⟨τ, hτ⟩ := exists_homeomorph_coord hr
    have hτw : τ w ∉ range fun i => z i a := by
      rintro ⟨i, hi : z i a = τ w⟩
      have hiw : coord z S a (z i a) = w := by rw [hi, ← hτ, τ.symm_apply_apply]
      by_cases hiS : i ∈ S
      · have h8 := hw.2 ⟨_, mem_children.2 ⟨i, hiS, rfl⟩⟩
        have h9 := hnear i hiS ⟨_, mem_children.2 ⟨i, hiS, rfl⟩⟩ (mem_child hiS)
        rw [hiw] at h9
        linarith
      · have h8 := hfar i hiS
        rw [hiw] at h8
        linarith [hw.1]
    rw [← hf.card a (τ w) hτw]
    congr 1
    ext x
    simp [← hτ, τ.symm_apply_eq]
  have hb : IsBodyMap (childCenter l z S a) δ (1 / δ) (bodyRadius d) d o k e
      (fun x : offFinset (P a) => coord z S a (f a x)) (h a) :=
    ⟨hC1.continuousOn, hinj, hopen, hcardB,
      fun c w hw => endValue_mem_bodySet hδ hR ht hdis hin c hw, hend⟩
  have hsub : {x | ∀ b, x ∉ (e b).symm '' closedBall 0 (1 / 4)} ⊆
      (⋃ b, (e b).symm '' {u | ‖u‖ < 1 ∧ ‖u‖ ^ k b ≤ bodyRadius d})ᶜ := by
    intro x hx
    rw [mem_compl_iff, mem_iUnion, not_exists]
    rintro b ⟨u, ⟨-, hu⟩, rfl⟩
    refine hx b ⟨u, mem_closedBall_zero_iff.2 (not_lt.1 fun hlt => ?_), rfl⟩
    linarith [bodyRadius_lt_pow (hk b) (hkd b) hlt]
  have hUo : IsOpen {x | ∀ b, x ∉ (e b).symm '' closedBall 0 (1 / 4)} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun b => (((isCompact_closedBall _ _).image_of_continuousOn
      ((e b).continuousOn_symm.mono ?_)).isClosed).isOpen_compl
    rw [(he b).2]
    exact closedBall_subset_ball (by norm_num)
  have hval : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : offFinset (P a) → (D a).carrier) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
  have hvalr := contMDiff_real_of_mdifferentiable hval
  refine ⟨hb, hvalr.comp_contMDiffOn (hC1.mono hsub), ?_, ?_⟩
  · intro x hx L hL
    have hxo : x ∈ (⋃ b, (e b).symm '' {u | ‖u‖ < 1 ∧ ‖u‖ ^ k b ≤ bodyRadius d})ᶜ := hsub hx
    have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x :=
      ((hC1.mono hsub).mdifferentiableOn one_ne_zero).mdifferentiableAt (hUo.mem_nhds hx)
    have h1 := HasDilatationLE.comp (k := Subtype.val) (h := h a) (K := {x}) (ε := ε) (δ := 0)
      (hasDilatationLE_of_isOpenEmbedding hval (offFinset (P a)).2.isOpenEmbedding_subtypeVal _
        le_rfl) (fun y hy L' hL' => hdil y (by rw [hy]; exact hxo) L' hL')
      (fun y hy => by rw [hy]; exact hd1)
      (fun y _ => (hvalr.mdifferentiable one_ne_zero) _) (by simp)
    simpa using h1 x rfl L hL
  · have himg' := image_compl_sources hδ hR ht hk (fun b => (he b).2) hed hsum hcardB hinj himg
      hend
    rw [show (fun x => (h a x : (D a).carrier)) = Subtype.val ∘ h a from rfl, image_comp, himg']
    ext y
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
      mem_ofPred_eq, mem_body_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

end StableMappingClass.Moduli
