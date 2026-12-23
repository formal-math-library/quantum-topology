/-
The collars of the two ends of a bordism as one collar of its boundary.
-/
import Canon.AlgebraicTopology.TQFT.Extended.BoundaryCondition
import Canon.Bordism.Unoriented.Basic
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn

/-!
# Bordisms and smooth collars of the boundary

The two collars of a bordism from `M` to `N` are defined on the half line.  Run through in unit
time they are one smooth collar `∂W × [0, 1) → W` of the boundary, a `Manifold.BoundaryCollar`; and
a compact manifold with such a collar and an identification of its boundary with `M ⊔ N` is a
bordism.

## Main results

* `Supplements.exists_boundaryCollar`: the collars of a bordism are a smooth collar of its
  boundary.
* `Supplements.exists_bordism_of_boundaryCollar`: a compact manifold with a smooth collar of its
  boundary, identified with `M ⊔ N`, is a bordism with that collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

namespace Supplements

section HalfLine

variable {m : ℕ} {K : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin m)) K]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- An injective local diffeomorphism of `[0, ∞) × K` whose points at coordinate `0` fill the
boundary is a smooth collar of the boundary when it is run through in unit time. -/
theorem exists_boundaryCollar_of_isLocalDiffeomorph {c : EuclideanHalfSpace 1 × K → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hi : Injective c)
    (hb : (𝓡∂ (m + 1)).boundary X = c '' {p | p.1.1 0 = 0}) :
    ∃ C : BoundaryCollar (𝓡∂ (m + 1)) X, ∀ (x : (𝓡∂ (m + 1)).boundary X) t z,
      (x : X) = c (halfLineMk 0, z) → C.toFun (x, t) = c (halfLineMk (t / (1 - t)), z) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · have he : (𝓡∂ (m + 1)).boundary X = ∅ := by
      rw [hb, eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 × K | p.1.1 0 = 0}, image_empty]
    have hE : IsEmpty ((𝓡∂ (m + 1)).boundary X × Ico (0 : ℝ) 1) :=
      ⟨fun p => (he.subset p.1.2).elim⟩
    exact ⟨{ toFun := fun p => p.1
             apply_zero := fun _ => rfl
             exists_smooth_toFun := ⟨Prod.fst, contMDiff_fst.contMDiffOn, fun _ => rfl⟩
             exists_smooth_inverse := by
               rw [range_eq_empty]
               exact ⟨isOpen_empty, fun x => (x, 0), fun x hx => hx.elim, fun p => hE.elim p⟩ },
      fun _ _ z => hK.elim z⟩
  obtain ⟨Φ, hs, ht, hΦ⟩ := exists_partialDiffeomorph_of_injOn (U := univ) (fun x _ => hc x)
    hi.injOn isOpen_univ
  have hinv : ∀ p, Φ.symm (c p) = p := fun p => by
    have := Φ.left_inv' (x := p) (hs.symm.subset (mem_univ p))
    rw [← hΦ]
    exact this
  rw [image_univ] at ht
  have hsub : (𝓡∂ (m + 1)).boundary X ⊆ Φ.target := by
    rw [ht, hb]
    exact image_subset_range _ _
  have hzero : ∀ x ∈ (𝓡∂ (m + 1)).boundary X, c (halfLineMk 0, (Φ.symm x).2) = x := by
    rw [hb]
    rintro _ ⟨⟨s, z⟩, hp, rfl⟩
    rw [hinv]
    congr 2
    exact halfLine_ext (by rw [halfLineCoord_mk, max_self]; exact Eq.symm hp)
  have hcoord : ∀ t ∈ Ico (0 : ℝ) 1, halfLineCoord (halfLineMk (t / (1 - t))) = t / (1 - t) :=
    fun t ht => halfLineCoord_mk_of_nonneg (div_nonneg ht.1 (by linarith [ht.2]))
  have hfun : ∀ s : EuclideanHalfSpace 1, 0 < 1 + halfLineCoord s := fun s => by
    linarith [halfLineCoord_nonneg s]
  have hrange : range (fun p : (𝓡∂ (m + 1)).boundary X × Ico (0 : ℝ) 1 =>
      c (halfLineMk (p.2 / (1 - p.2)), (Φ.symm p.1).2)) = range c := by
    refine Subset.antisymm (range_subset_iff.2 fun p => mem_range_self _) ?_
    rintro _ ⟨⟨s, z⟩, rfl⟩
    have h1 := hfun s
    refine ⟨(⟨c (halfLineMk 0, z), ?_⟩, ⟨halfLineCoord s / (1 + halfLineCoord s), ?_, ?_⟩), ?_⟩
    · rw [hb]
      exact ⟨_, by simp [halfLineMk], rfl⟩
    · exact div_nonneg (halfLineCoord_nonneg s) h1.le
    · rw [div_lt_one h1]
      linarith
    · have h2 : halfLineCoord s / (1 + halfLineCoord s) /
          (1 - halfLineCoord s / (1 + halfLineCoord s)) = halfLineCoord s := by
        field_simp
        ring
      simp only [hinv, h2, halfLineMk_coord]
  refine ⟨{ toFun := fun p => c (halfLineMk (p.2 / (1 - p.2)), (Φ.symm p.1).2)
            apply_zero := fun x => by simpa using hzero x x.2
            exists_smooth_toFun := ⟨fun p => c (halfLineMk (p.2 / (1 - p.2)), (Φ.symm p.1).2),
              hc.contMDiff.comp_contMDiffOn (.prodMk ?_ ?_), fun _ => rfl⟩
            exists_smooth_inverse := ?_ }, fun x t z hx => ?_⟩
  · refine contMDiffOn_iff_halfLineCoord_comp.2 ?_
    refine ContMDiffOn.congr (f := fun p : X × ℝ => p.2 / (1 - p.2)) ?_
      fun p hp => hcoord p.2 hp.2
    have h : ContDiffOn ℝ ∞ (fun t : ℝ => t / (1 - t)) (Ico 0 1) :=
      contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun t ht => (sub_pos.2 ht.2).ne'
    exact h.contMDiffOn.comp contMDiff_snd.contMDiffOn fun p hp => hp.2
  · exact contMDiff_snd.comp_contMDiffOn
      (Φ.contMDiffOn_invFun.comp contMDiff_fst.contMDiffOn fun p hp => hsub hp.1)
  · rw [hrange, ← ht]
    refine ⟨Φ.open_target, fun w => (c (halfLineMk 0, (Φ.symm w).2),
      halfLineCoord (Φ.symm w).1 / (1 + halfLineCoord (Φ.symm w).1)), ?_, ?_⟩
    · have h1 : ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ (fun w => halfLineCoord (Φ.symm w).1) Φ.target :=
        (contMDiff_halfLineCoord.comp contMDiff_fst).comp_contMDiffOn Φ.contMDiffOn_invFun
      have h2 : ContDiffOn ℝ ∞ (fun t : ℝ => t / (1 + t)) (Ici 0) :=
        contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun t ht =>
          (add_pos_of_pos_of_nonneg one_pos ht).ne'
      exact (hc.contMDiff.comp_contMDiffOn (contMDiffOn_const.prodMk
        (contMDiff_snd.comp_contMDiffOn Φ.contMDiffOn_invFun))).prodMk
        (h2.contMDiffOn.comp h1 fun w _ => halfLineCoord_nonneg _)
    · rintro ⟨x, t⟩
      simp only [hinv, hcoord t t.2, hzero x x.2]
      have h1 : (1 : ℝ) - t ≠ 0 := (sub_pos.2 t.2.2).ne'
      congr 1
      field_simp
      ring
  · simp only [hx, hinv]

variable [CompactSpace K] [T2Space X] [CompactSpace X] [IsManifold (𝓡 m) ∞ K] {j : K → X}

/-- An embedding of a closed manifold onto the boundary of a compact manifold has a smooth left
inverse near the boundary. -/
theorem exists_contMDiffOn_leftInverse_of_embedding [Nonempty K]
    (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) (hji : Injective j)
    (hjb : ∀ z, j z ∈ (𝓡∂ (m + 1)).boundary X)
    (hjd : ∀ z, Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j z)) :
    ∃ (r : X → K) (U : Set X), ContMDiffOn (𝓡∂ (m + 1)) (𝓡 m) ∞ r U ∧ range j ⊆ U ∧
      LeftInverse r j := by
  obtain ⟨c, hc, hci, hc0⟩ := exists_collar_of_embedding hj hji hjb hjd
  obtain ⟨Φ, hs, ht, hΦ⟩ := exists_partialDiffeomorph_of_injOn (U := univ) (fun x _ => hc x)
    hci.injOn isOpen_univ
  refine ⟨fun w => (Φ.symm w).2, Φ.target, contMDiff_snd.comp_contMDiffOn Φ.contMDiffOn_invFun,
    ?_, fun z => ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [ht, ← hc0 z]
    exact mem_image_of_mem _ (mem_univ _)
  · have := Φ.left_inv' (x := (halfLineMk 0, z)) (hs.symm.subset (mem_univ _))
    rw [← hc0 z, ← hΦ]
    exact congrArg Prod.snd this

/-- A smooth collar of the boundary of `X`, read over an identification `j` of a closed manifold
`K` with the boundary and on the half line, is an injective local diffeomorphism of
`[0, ∞) × K`. -/
theorem exists_isLocalDiffeomorph_of_boundaryCollar (C : BoundaryCollar (𝓡∂ (m + 1)) X)
    (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) (hji : Injective j)
    (hjd : ∀ z, Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j z))
    (hb : range j = (𝓡∂ (m + 1)).boundary X) :
    ∃ c : EuclideanHalfSpace 1 × K → X,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Injective c ∧
        (𝓡∂ (m + 1)).boundary X = c '' {p | p.1.1 0 = 0} ∧
        ∀ p (x : (𝓡∂ (m + 1)).boundary X) (t : Ico (0 : ℝ) 1), (x : X) = j p.2 →
          (t : ℝ) = halfLineCoord p.1 / (1 + halfLineCoord p.1) → c p = C.toFun (x, t) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · exact ⟨fun p => hK.elim p.2, fun p => hK.elim p.2, fun p => hK.elim p.2, by
      rw [← hb, range_eq_empty, eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 × K | p.1.1 0 = 0},
        image_empty], fun p => hK.elim p.2⟩
  obtain ⟨f, hf, hfC⟩ := C.exists_smooth_toFun
  obtain ⟨hopen, g, hg, hgC⟩ := C.exists_smooth_inverse
  have hjb : ∀ z, j z ∈ (𝓡∂ (m + 1)).boundary X := fun z => hb.subset (mem_range_self z)
  obtain ⟨r, U, hr, hjU, hrj⟩ := exists_contMDiffOn_leftInverse_of_embedding hj hji hjb hjd
  have hσ : ∀ s : EuclideanHalfSpace 1,
      halfLineCoord s / (1 + halfLineCoord s) ∈ Ico (0 : ℝ) 1 := fun s => by
    have h0 := halfLineCoord_nonneg s
    exact ⟨div_nonneg h0 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  -- the collar over `j` and on the half line, and its inverse
  set c : EuclideanHalfSpace 1 × K → X := fun p =>
    f (j p.2, halfLineCoord p.1 / (1 + halfLineCoord p.1)) with hc
  set k : X → EuclideanHalfSpace 1 × K := fun w =>
    (halfLineMk ((g w).2 / (1 - (g w).2)), r (g w).1) with hk
  have hcC : ∀ (p : EuclideanHalfSpace 1 × K) (x : (𝓡∂ (m + 1)).boundary X) (t : Ico (0 : ℝ) 1),
      (x : X) = j p.2 → (t : ℝ) = halfLineCoord p.1 / (1 + halfLineCoord p.1) →
        c p = C.toFun (x, t) :=
    fun p x t hx ht => by rw [hc, ← hfC, hx, ht]
  have hgr : ∀ w ∈ range C.toFun, g w ∈ (𝓡∂ (m + 1)).boundary X ×ˢ Ico (0 : ℝ) 1 := by
    rintro _ ⟨p, rfl⟩
    rw [hgC]
    exact ⟨p.1.2, p.2.2⟩
  have hcoord : ∀ t ∈ Ico (0 : ℝ) 1, halfLineCoord (halfLineMk (t / (1 - t))) = t / (1 - t) :=
    fun t ht => halfLineCoord_mk_of_nonneg (div_nonneg ht.1 (by linarith [ht.2]))
  have hleft : LeftInverse k c := fun p => by
    have h1 : 1 + halfLineCoord p.1 ≠ 0 := by linarith [halfLineCoord_nonneg p.1]
    have h2 : halfLineCoord p.1 / (1 + halfLineCoord p.1) /
        (1 - halfLineCoord p.1 / (1 + halfLineCoord p.1)) = halfLineCoord p.1 := by
      field_simp
      ring
    rw [hcC p ⟨_, hjb p.2⟩ ⟨_, hσ p.1⟩ rfl rfl]
    simp only [hk, hgC, hrj p.2, h2, halfLineMk_coord]
  let Φ : PartialDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) (EuclideanHalfSpace 1 × K) X ∞ :=
    { toFun := c
      invFun := k
      source := univ
      target := range C.toFun
      map_source' := fun p _ => ⟨_, (hcC p ⟨_, hjb p.2⟩ ⟨_, hσ p.1⟩ rfl rfl).symm⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => hleft p
      right_inv' := by
        rintro _ ⟨⟨⟨x, hx⟩, t⟩, rfl⟩
        obtain ⟨z, rfl⟩ := hb.symm.subset hx
        have h1 : 0 < 1 - (t : ℝ) := sub_pos.2 t.2.2
        refine hcC _ _ _ (by rw [hk]; simp only [hgC, hrj z]) ?_
        simp only [hk, hgC, hcoord t t.2]
        field_simp
        ring
      open_source := isOpen_univ
      open_target := hopen
      contMDiffOn_toFun := by
        have h : ContDiffOn ℝ ∞ (fun t : ℝ => t / (1 + t)) (Ici 0) :=
          contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun t ht =>
            (add_pos_of_pos_of_nonneg one_pos ht).ne'
        exact (hf.comp_contMDiff ((hj.comp contMDiff_snd).prodMk (h.contMDiffOn.comp_contMDiff
          (contMDiff_halfLineCoord.comp contMDiff_fst) fun p => halfLineCoord_nonneg p.1))
          fun p => ⟨hjb p.2, hσ p.1⟩).contMDiffOn
      contMDiffOn_invFun := by
        have h : ContDiffOn ℝ ∞ (fun t : ℝ => t / (1 - t)) (Ico 0 1) :=
          contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun t ht => (sub_pos.2 ht.2).ne'
        exact (contMDiffOn_iff_halfLineCoord_comp.2 ((h.contMDiffOn.comp
          (contMDiff_snd.comp_contMDiffOn hg) fun w hw => (hgr w hw).2).congr
            fun w hw => hcoord _ (hgr w hw).2)).prodMk
          (hr.comp (contMDiff_fst.comp_contMDiffOn hg) fun w hw =>
            hjU (hb.symm.subset (hgr w hw).1)) }
  refine ⟨c, fun p => ⟨Φ, mem_univ p, fun _ _ => rfl⟩, hleft.injective, ?_, hcC⟩
  have hc0 : ∀ z, c (halfLineMk 0, z) = j z := fun z => by
    rw [hcC _ ⟨j z, hjb z⟩ ⟨0, left_mem_Ico.2 zero_lt_one⟩ rfl (by simp), C.apply_zero]
  rw [← hb]
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, by simp [halfLineMk], hc0 z⟩
  · rintro ⟨⟨s, z⟩, hs, rfl⟩
    obtain rfl : s = halfLineMk 0 :=
      halfLine_ext (by rw [halfLineCoord_mk, max_self]; exact hs)
    exact ⟨z, (hc0 z).symm⟩

end HalfLine

section Bordism

open Unoriented Unoriented.BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- The collars of the two ends of a bordism are one smooth collar of its boundary: the point
reached at time `t` is the point of coordinate `t / (1 - t)` on the half line. -/
theorem exists_boundaryCollar (W : BordismB M N) :
    ∃ C : BoundaryCollar (𝓡∂ (m + 1)) W.carrier, ∀ (x : (𝓡∂ (m + 1)).boundary W.carrier) t,
      (∀ a, (x : W.carrier) = W.inCollar (halfLineMk 0, a) →
        C.toFun (x, t) = W.inCollar (halfLineMk (t / (1 - t)), a)) ∧
      ∀ b, (x : W.carrier) = W.outCollar (halfLineMk 0, b) →
        C.toFun (x, t) = W.outCollar (halfLineMk (t / (1 - t)), b) := by
  obtain ⟨C, hC⟩ := exists_boundaryCollar_of_isLocalDiffeomorph W.isLocalDiffeomorph_collar
    W.injective_collar W.boundary_eq_image_collar
  exact ⟨C, fun x t => ⟨fun a => hC x t (Sum.inl a), fun b => hC x t (Sum.inr b)⟩⟩

/-- A compact manifold `X` with a smooth collar `C` of its boundary and an identification `j` of
`M ⊔ N` with the boundary is a bordism from `M` to `N` whose collars are that of `X`: the point of
coordinate `s` on the half line is the point reached at time `s / (1 + s)`. -/
theorem exists_bordism_of_boundaryCollar {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    [IsManifold (𝓡∂ (m + 1)) ∞ X] (C : BoundaryCollar (𝓡∂ (m + 1)) X)
    {j : M.carrier ⊕ N.carrier → X} (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) (hji : Injective j)
    (hjd : ∀ z, Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j z))
    (hb : range j = (𝓡∂ (m + 1)).boundary X) :
    ∃ W : BordismB M N, ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X,
      ∀ (x : (𝓡∂ (m + 1)).boundary X) (t : Ico (0 : ℝ) 1) (s : EuclideanHalfSpace 1),
        (t : ℝ) = halfLineCoord s / (1 + halfLineCoord s) →
          (∀ a, (x : X) = j (Sum.inl a) → ψ (W.inCollar (s, a)) = C.toFun (x, t)) ∧
          ∀ b, (x : X) = j (Sum.inr b) → ψ (W.outCollar (s, b)) = C.toFun (x, t) := by
  obtain ⟨c, hc, hci, hcb, hcC⟩ := exists_isLocalDiffeomorph_of_boundaryCollar C hj hji hjd hb
  have he : elimCollar (fun p => c (p.1, Sum.inl p.2)) (fun p => c (p.1, Sum.inr p.2)) = c := by
    funext p
    rcases p with ⟨s, a | b⟩ <;> rfl
  let W : BordismB M N :=
    { carrier := X
      inCollar := fun p => c (p.1, Sum.inl p.2)
      outCollar := fun p => c (p.1, Sum.inr p.2)
      isLocalDiffeomorph_collar := he.symm ▸ hc
      injective_collar := he.symm ▸ hci
      boundary_eq_image_collar := he.symm ▸ hcb }
  exact ⟨W, Diffeomorph.refl _ X ∞, fun x t s ht =>
    ⟨fun a hx => hcC (s, Sum.inl a) x t hx ht, fun b hx => hcC (s, Sum.inr b) x t hx ht⟩⟩

end Bordism

end Supplements
