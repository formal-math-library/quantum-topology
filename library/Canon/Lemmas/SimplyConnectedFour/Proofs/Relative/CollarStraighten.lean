import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Manifold.ShrunkCollar
import Mathlib.Topology.Homotopy.Basic

/-!
# Straightening a map in a collar

A map between manifolds which is a local diffeomorphism off a closed set, and which agrees with
two collars on the boundary, becomes equal to the collars near the boundary after it is followed
by a diffeomorphism.  The diffeomorphism moves nothing but the collar of the target, so it is
homotopic to the identity.

## Main definitions

* `SimplyConnectedFour.IsDiffeoOff`: a positive diffeomorphism between the complements of two
  sets.

## Main results

* `SimplyConnectedFour.homotopic_id_of_eq_off_collar`: a map which is the identity off a short
  collar is homotopic to the identity.
* `SimplyConnectedFour.IsDiffeoOff.exists_straighten`: the straightening.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {m : ℕ}

/-- A continuous injective map which is the identity outside the part of a collar below a height is
homotopic to the identity. -/
theorem homotopic_id_of_eq_off_collar {N W : Type*} [TopologicalSpace N] [CompactSpace N]
    [TopologicalSpace W] [T2Space W] {c : EuclideanHalfSpace 1 × N → W} (hc : IsOpenEmbedding c)
    {δ : ℝ} (f : C(W, W)) (hinj : Injective f)
    (hf : ∀ w ∉ c '' {q | halfLineCoord q.1 < δ}, f w = w) :
    f.Homotopic (ContinuousMap.id W) := by
  rcases isEmpty_or_nonempty (EuclideanHalfSpace 1 × N) with hN | hN
  · have : f = ContinuousMap.id W :=
      ContinuousMap.ext fun w => hf w fun ⟨q, _⟩ => IsEmpty.false q
    rw [this]
  have hrange : ∀ q, f (c q) ∈ range c := by
    intro q
    by_contra h
    have h' : f (f (c q)) = f (c q) := hf _ fun ⟨p, _, hp⟩ => h ⟨p, hp⟩
    exact h ⟨q, (hinj h').symm⟩
  -- the map in the coordinates of the collar
  let g : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N := fun q => invFun c (f (c q))
  have hg : ∀ q, c (g q) = f (c q) := fun q => invFun_eq (hrange q)
  have hgc : Continuous g := by
    rw [hc.isEmbedding.continuous_iff]
    have e : c ∘ g = f ∘ c := funext hg
    rw [e]
    exact f.continuous.comp hc.continuous
  have hgid : ∀ q : EuclideanHalfSpace 1 × N, δ ≤ halfLineCoord q.1 → g q = q := fun q hq =>
    hc.injective ((hg q).trans (hf _ fun ⟨p, hp, hpq⟩ => not_lt.2 hq (hc.injective hpq ▸ hp)))
  -- slide along the collar
  let s : unitInterval × (EuclideanHalfSpace 1 × N) → EuclideanHalfSpace 1 × N := fun z =>
    (halfLineMk (max (halfLineCoord z.2.1)
      ((1 - (z.1 : ℝ)) * halfLineCoord z.2.1 + z.1 * δ)), z.2.2)
  let G : unitInterval × (EuclideanHalfSpace 1 × N) → EuclideanHalfSpace 1 × N := fun z =>
    (halfLineMk ((1 - (z.1 : ℝ)) * halfLineCoord (g (s z)).1 + z.1 * halfLineCoord z.2.1),
      (g (s z)).2)
  have hsc : Continuous s := by
    have h1 : Continuous fun z : unitInterval × (EuclideanHalfSpace 1 × N) =>
        halfLineCoord z.2.1 := continuous_halfLineCoord.comp (by fun_prop)
    have h2 : Continuous fun z : unitInterval × (EuclideanHalfSpace 1 × N) => (z.1 : ℝ) := by
      fun_prop
    exact (continuous_halfLineMk.comp
      (h1.max (((continuous_const.sub h2).mul h1).add (h2.mul continuous_const)))).prodMk
      (by fun_prop)
  have hGc : Continuous G := by
    have h2 : Continuous fun z : unitInterval × (EuclideanHalfSpace 1 × N) => (z.1 : ℝ) := by
      fun_prop
    exact (continuous_halfLineMk.comp
      (((continuous_const.sub h2).mul (continuous_halfLineCoord.comp
        (continuous_fst.comp (hgc.comp hsc)))).add
        (h2.mul (continuous_halfLineCoord.comp (by fun_prop))))).prodMk
      (continuous_snd.comp (hgc.comp hsc))
  have hfar : ∀ t (q : EuclideanHalfSpace 1 × N), δ ≤ halfLineCoord q.1 → G (t, q) = q := by
    intro t q hq
    have hs : s (t, q) = q := by
      refine Prod.ext ?_ rfl
      show halfLineMk (max _ _) = q.1
      rw [max_eq_left, halfLineMk_coord]
      nlinarith [t.2.1, t.2.2]
    show (halfLineMk _, _) = q
    rw [hs, hgid q hq]
    refine Prod.ext ?_ rfl
    show halfLineMk _ = q.1
    rw [show (1 - (t : ℝ)) * halfLineCoord q.1 + t * halfLineCoord q.1 = halfLineCoord q.1 by ring,
      halfLineMk_coord]
  have hzero : ∀ q, G (0, q) = g q := by
    intro q
    have hs : s (0, q) = q := Prod.ext (by simp [s]) rfl
    exact Prod.ext (by simp [G, hs]) (by simp [G, hs])
  have hone : ∀ q, G (1, q) = q := by
    intro q
    have hs : δ ≤ halfLineCoord (s (1, q)).1 := by
      simp [s, halfLineCoord_mk]
    refine Prod.ext (by simp [G]) ?_
    show (g (s (1, q))).2 = q.2
    rw [hgid _ hs]
  classical
  let F : unitInterval × W → W := fun z =>
    if z.2 ∈ range c then c (G (z.1, invFun c z.2)) else z.2
  have hFc : ∀ t q, F (t, c q) = c (G (t, q)) := fun t q => by
    simp only [F, mem_range_self, if_true, leftInverse_invFun hc.injective q]
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, w⟩
    by_cases hw : w ∈ range c
    · obtain ⟨q, rfl⟩ := hw
      have hemb : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval) c) :=
        IsOpenEmbedding.id.prodMap hc
      refine (hemb.continuousAt_iff (x := (t, q))).1 ?_
      have e : F ∘ Prod.map id c = c ∘ G := funext fun z => hFc z.1 z.2
      rw [e]
      exact (hc.continuous.comp hGc).continuousAt
    · have hcl : IsClosed (c '' {q | halfLineCoord q.1 ≤ δ}) :=
        isClosed_image_halfLineCoord_le hc.continuous δ
      have hw' : w ∉ c '' {q | halfLineCoord q.1 ≤ δ} := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
      refine (continuousAt_snd (p := (t, w))).congr ?_
      filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds hw'] with p hp
      by_cases hp' : p.2 ∈ range c
      · obtain ⟨q, hq⟩ := hp'
        have hq' : δ ≤ halfLineCoord q.1 := le_of_not_ge fun h => hp ⟨q, h, hq⟩
        obtain ⟨t', w'⟩ := p
        subst hq
        show c q = F (t', c q)
        rw [hFc, hfar t' q hq']
      · exact (if_neg hp').symm
  refine ⟨⟨⟨F, hF⟩, fun w => ?_, fun w => ?_⟩⟩
  · show F (0, w) = f w
    by_cases hw : w ∈ range c
    · obtain ⟨q, rfl⟩ := hw
      rw [hFc, hzero, hg]
    · exact (if_neg hw).trans (hf w fun ⟨q, _, h⟩ => hw ⟨q, h⟩).symm
  · show F (1, w) = w
    by_cases hw : w ∈ range c
    · obtain ⟨q, rfl⟩ := hw
      rw [hFc, hone]
    · exact if_neg hw

variable {A B A' B' : BordismB.ClosedOrientedManifold m}

/-- The map `K` carries the complement of `C` by a positive diffeomorphism onto the complement of
`D`. -/
structure IsDiffeoOff (X : BordismB A B) (W : BordismB A' B') (C : Set X.carrier)
    (D : Set W.carrier) (K : X.carrier → W.carrier) : Prop where
  isLocalDiffeomorphAt : ∀ x ∉ C, IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ K x
  preservesAt : ∀ x ∉ C, X.orientation.PreservesAt W.orientation K x
  injOn : InjOn K Cᶜ
  image_eq : K '' Cᶜ = Dᶜ

variable {X : BordismB A B} {W : BordismB A' B'} {C : Set X.carrier} {D : Set W.carrier}
  {K : X.carrier → W.carrier}

/-- The identity is a diffeomorphism off the empty set. -/
theorem isDiffeoOff_id (X : BordismB A B) : IsDiffeoOff X X ∅ ∅ id where
  isLocalDiffeomorphAt x _ := (Diffeomorph.refl (𝓡∂ (m + 1)) X.carrier ∞).isLocalDiffeomorph x
  preservesAt x _ := X.orientation.preservesAt_id x
  injOn := injective_id.injOn
  image_eq := by simp

/-- Following a diffeomorphism off two sets by a positive diffeomorphism. -/
theorem IsDiffeoOff.comp_left (h : IsDiffeoOff X W C D K)
    (Φ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier)
    (hΦ : W.orientation.Preserves W.orientation Φ) :
    IsDiffeoOff X W C (Φ '' D) (Φ ∘ K) where
  isLocalDiffeomorphAt x hx :=
    IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt x hx) (Φ.isLocalDiffeomorph _)
  preservesAt x hx := Manifold.Orientation.PreservesAt.comp (hΦ _) (h.preservesAt x hx)
    (Φ.contMDiff.mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorphAt x hx).contMDiffAt.mdifferentiableAt (by simp))
  injOn := Φ.injective.comp_injOn h.injOn
  image_eq := by rw [image_comp, h.image_eq, image_compl_eq (f := ⇑Φ) Φ.bijective]

/-- **Straightening in a collar.**  If `K` carries the boundary of the collar `c` to that of the
collar `c'`, then followed by a diffeomorphism homotopic to the identity and fixed off the range
of `c'` it carries `c` to `c'` near the boundary. -/
theorem IsDiffeoOff.exists_straighten (h : IsDiffeoOff X W C D K) (hC : IsClosed C)
    {N : BordismB.ClosedOrientedManifold m} {c : EuclideanHalfSpace 1 × N.carrier → X.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hcinj : Injective c)
    {c' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c') (hc'inj : Injective c')
    {oP : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × N.carrier)}
    (ho : oP.Preserves W.orientation c')
    (hoff : ∀ y, c (halfLineMk 0, y) ∉ C)
    (h0 : ∀ y, K (c (halfLineMk 0, y)) = c' (halfLineMk 0, y)) :
    ∃ (Φ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier) (ε : ℝ),
      0 < ε ∧ W.orientation.Preserves W.orientation Φ ∧
      (∀ p, halfLineCoord p.1 < ε → Φ (K (c p)) = c' p) ∧
      (∀ w ∉ range c', Φ w = w) ∧ (∀ y, Φ (c' (halfLineMk 0, y)) = c' (halfLineMk 0, y)) ∧
      (⟨Φ, Φ.continuous⟩ : C(W.carrier, W.carrier)).Homotopic (ContinuousMap.id _) := by
  obtain ⟨δ, hδ, hsub⟩ := exists_forall_halfLineCoord_lt_mem (O := c ⁻¹' Cᶜ)
    (hC.isOpen_compl.preimage hc.contMDiff.continuous) hoff
  have hmem : ∀ p, shrunkCollar c δ p ∉ C := fun p =>
    hsub (halfLineMap (SmoothReparam.shrink δ) p.1, p.2)
      (halfLineCoord_halfLineMap_shrink_lt hδ p.1)
  have hsinj := injective_shrunkCollar hcinj hδ
  have h0' : ∀ y, (K ∘ shrunkCollar c δ) (halfLineMk 0, y) =
      shrunkCollar c' δ (halfLineMk 0, y) := by
    intro y
    have hlt : ((halfLineMk 0, y) : EuclideanHalfSpace 1 × N.carrier).1.1 0 < δ / 4 := by
      show halfLineCoord (halfLineMk 0) < δ / 4
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      linarith
    show K (shrunkCollar c δ (halfLineMk 0, y)) = _
    rw [shrunkCollar_of_lt hδ hlt, shrunkCollar_of_lt hδ hlt, h0]
  obtain ⟨Φ, ε, hε, hΦ, hfix, hor⟩ := exists_diffeomorph_comp_collar_eq
    (c := K ∘ shrunkCollar c δ) (c' := shrunkCollar c' δ)
    (fun p => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_shrunkCollar hc hδ p)
      (h.isLocalDiffeomorphAt _ (hmem p)))
    (fun p q hpq => hsinj (h.injOn (hmem p) (hmem q) hpq))
    (isLocalDiffeomorph_shrunkCollar hc' hδ) (injective_shrunkCollar hc'inj hδ) h0'
  have hfix' : ∀ w ∉ c' '' {q | halfLineCoord q.1 < δ}, Φ w = w := fun w hw =>
    hfix w fun ⟨p, hp⟩ => hw (hp ▸ shrunkCollar_mem_image c' hδ p)
  refine ⟨Φ, min ε (δ / 4), lt_min hε (by linarith), hor _ _ (ho.shrunkCollar hc' hδ),
    fun p hp => ?_, fun w hw => hfix' w fun hc => hw (image_subset_range _ _ hc), fun y => ?_,
    homotopic_id_of_eq_off_collar
      (hc'.isLocalHomeomorph.isOpenEmbedding_of_injective hc'inj) _ Φ.injective hfix'⟩
  · have hp' : p.1.1 0 < δ / 4 := lt_of_lt_of_le hp (min_le_right _ _)
    have h1 := hΦ p (lt_of_lt_of_le hp (min_le_left _ _))
    rwa [comp_apply, shrunkCollar_of_lt hδ hp', shrunkCollar_of_lt hδ hp'] at h1
  · have hlt : ((halfLineMk 0, y) : EuclideanHalfSpace 1 × N.carrier).1.1 0 < δ / 4 := by
      show halfLineCoord (halfLineMk 0) < δ / 4
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      linarith
    have hlt' : halfLineCoord ((halfLineMk 0, y) : EuclideanHalfSpace 1 × N.carrier).1 < ε := by
      show halfLineCoord (halfLineMk 0) < ε
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact hε
    have h1 := hΦ _ hlt'
    rwa [comp_apply, shrunkCollar_of_lt hδ hlt, shrunkCollar_of_lt hδ hlt, h0] at h1

end SimplyConnectedFour
