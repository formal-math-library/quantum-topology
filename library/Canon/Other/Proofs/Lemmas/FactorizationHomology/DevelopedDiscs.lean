import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscConnectivity
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart
import Canon.Other.Proofs.Lemmas.Topology.LocalSheets

/-!
# Discs read in a developing map

A developing map of an oriented surface is a local homeomorphism to the plane preserving the
orientation. Families of small discs are given by their centres and their images in the developed
coordinate; in particular a round disc is determined by its centre and its complex factor.

## Main definitions

* `Canon.IsDevelopingMap`
* `Canon.DiscEmbeddings.IsRoundAt`: all discs are round in the developed coordinate.

## Main results

* `Canon.IsDevelopingMap.exists_discFamily`
* `Canon.DiscEmbeddings.exists_shrink`
-/

open Set Metric Function Filter Topology
open scoped unitInterval

noncomputable section

namespace Canon

universe u

variable {S : Type u} [TopologicalSpace S] {o : SurfaceOrientation S} {r : ℕ} {D : C(S, ℂ)}

namespace DiscEmbeddings

/-- One disc of a family as a map of the plane, constant outside the unit disc. -/
def discMap (e : DiscEmbeddings o r) (i : Fin r) : ℂ → S := discToPlane fun w => e.1 (i, w)

theorem discMap_coe (e : DiscEmbeddings o r) (i : Fin r) (z : PlaneDisc) :
    e.discMap i z = e.1 (i, z) :=
  discToPlane_coe _ z

theorem discMap_zero (e : DiscEmbeddings o r) (i : Fin r) : e.discMap i 0 = e.centres i :=
  e.discMap_coe i planeDiscCentre

theorem continuousOn_discMap (e : DiscEmbeddings o r) (i : Fin r) :
    ContinuousOn (e.discMap i) (ball 0 1) :=
  continuousOn_iff_continuous_domRestrict.2
    ((e.1.continuous.comp (Continuous.prodMk_right i)).congr fun w => (e.discMap_coe i w).symm)

theorem injOn_discMap (e : DiscEmbeddings o r) (i : Fin r) :
    InjOn (e.discMap i) (ball 0 1) := fun v hv w hw h => by
  simp only [discMap, discToPlane, dif_pos hv, dif_pos hw] at h
  exact congrArg (fun p : Fin r × PlaneDisc => (p.2 : ℂ)) (e.2.1.injective h)

/-- The discs of a continuous family are continuous jointly in the parameter and the point. -/
theorem continuousOn_uncurry_discMap {X : Type*} [TopologicalSpace X]
    (f : C(X, DiscEmbeddings o r)) (i : Fin r) :
    ContinuousOn (fun p : X × ℂ => (f p.1).discMap i p.2) (univ ×ˢ ball 0 1) := by
  have : LocallyCompactSpace PlaneDisc := isOpen_ball.locallyCompactSpace
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  let g : ↥((univ : Set X) ×ˢ ball (0 : ℂ) 1) → X × (Fin r × PlaneDisc) := fun p =>
    (p.1.1, (i, ⟨p.1.2, p.2.2⟩))
  have hg : Continuous g := by fun_prop
  refine ((continuous_eval.comp (((continuous_subtype_val.comp f.continuous).comp
    continuous_fst).prodMk continuous_snd)).comp hg).congr fun p => ?_
  exact ((f p.1.1).discMap_coe i ⟨p.1.2, p.2.2⟩).symm

/-- The discs of a continuous family shrunk about their centres by a continuous factor. -/
theorem exists_shrink {X : Type*} [TopologicalSpace X] (f : C(X, DiscEmbeddings o r)) {s : X → ℝ}
    (hs : Continuous s) (hs' : ∀ x, s x ∈ Ioc 0 1) :
    ∃ g : C(X, DiscEmbeddings o r), ∀ x i (z : PlaneDisc),
      (g x).1 (i, z) = (f x).discMap i (s x * z) := by
  let m : X → DiscConfiguration r r := fun x =>
    { target := id
      centre := 0
      scale := fun _ => (s x : ℂ)
      scale_ne_zero := fun _ => Complex.ofReal_ne_zero.2 (hs' x).1.ne'
      inside := fun _ => by
        simp [Complex.norm_real, abs_of_pos (hs' x).1, (hs' x).2]
      separated := fun i j hij h => absurd h hij }
  have hmem : ∀ x (z : PlaneDisc), (s x : ℂ) * z ∈ ball (0 : ℂ) 1 := fun x z => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs' x).1.le]
    exact mul_lt_one_of_nonneg_of_lt_one_right (hs' x).2 (norm_nonneg _) (mem_ball_zero_iff.1 z.2)
  have hval : ∀ x i (z : PlaneDisc),
      ((m x).precomp (f x)).1 (i, z) = (f x).discMap i (s x * z) := fun x i z => by
    rw [DiscConfiguration.precomp_apply, discMap, discToPlane, dif_pos (hmem x z)]
    exact congrArg _ (Prod.ext rfl (Subtype.ext (by simp [DiscConfiguration.toFun, m])))
  refine ⟨⟨fun x => (m x).precomp (f x), continuous_induced_rng.2
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_)⟩, hval⟩
  have hsplit : ∀ i, Continuous fun q : X × PlaneDisc => (f q.1).discMap i (s q.1 * q.2) := fun i =>
    (continuousOn_uncurry_discMap f i).comp_continuous
      (continuous_fst.prodMk (((Complex.continuous_ofReal.comp hs).comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))) fun q => ⟨mem_univ _, hmem q.1 q.2⟩
  have hall : Continuous fun q : Fin r × (X × PlaneDisc) =>
      (f q.2.1).discMap q.1 (s q.2.1 * q.2.2) := continuous_prod_of_discrete_left.2 hsplit
  exact (hall.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).congr
    fun q => (hval q.1 q.2.1 q.2.2).symm

variable (D) in
/-- All discs of the family are round in the developed coordinate, with the given centres and
complex factors. -/
def IsRoundAt (e : DiscEmbeddings o r) (x : Fin r → S) (a : Fin r → ℂ) : Prop :=
  ∀ i, e.centres i = x i ∧ ∀ z : PlaneDisc, D (e.1 (i, z)) = D (x i) + a i * z

/-- Families of discs with the same centres and the same images in the developed coordinate are
equal. -/
theorem eq_of_develop_eq [T2Space S] (hD : IsLocalHomeomorph D) {e e' : DiscEmbeddings o r}
    (hc : ∀ i, e.centres i = e'.centres i)
    (h : ∀ i (z : PlaneDisc), D (e.1 (i, z)) = D (e'.1 (i, z))) : e = e' := by
  refine Subtype.ext (ContinuousMap.ext fun ⟨i, z⟩ => ?_)
  rw [← e.discMap_coe, ← e'.discMap_coe]
  refine eqOn_of_develop_eq hD (convex_ball (0 : ℂ) 1).isPreconnected (e.continuousOn_discMap i)
    (e'.continuousOn_discMap i) (fun w hw => ?_) (mem_ball_self one_pos) ?_ z.2
  · rw [e.discMap_coe i ⟨w, hw⟩, e'.discMap_coe i ⟨w, hw⟩, h]
  · rw [discMap_zero, discMap_zero, hc]

/-- Round discs are determined by their centres and factors. -/
theorem IsRoundAt.eq [T2Space S] (hD : IsLocalHomeomorph D) {e e' : DiscEmbeddings o r}
    {x : Fin r → S} {a : Fin r → ℂ} (h : e.IsRoundAt D x a) (h' : e'.IsRoundAt D x a) : e = e' :=
  eq_of_develop_eq hD (fun i => (h i).1.trans (h' i).1.symm) fun i z => by
    rw [(h i).2, (h' i).2]

/-- The factors of round discs are determined by the discs. -/
theorem IsRoundAt.factor_eq {e : DiscEmbeddings o r} {x x' : Fin r → S} {a a' : Fin r → ℂ}
    (h : e.IsRoundAt D x a) (h' : e.IsRoundAt D x' a') : a = a' := funext fun i => by
  have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
  have := ((h i).2 ⟨_, hz⟩).symm.trans ((h' i).2 ⟨_, hz⟩)
  rw [← (h i).1, ← (h' i).1] at this
  simpa using this

theorem IsRoundAt.develop_discMap {e : DiscEmbeddings o r} {x : Fin r → S} {a : Fin r → ℂ}
    (h : e.IsRoundAt D x a) (i : Fin r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    D (e.discMap i z) = D (x i) + a i * z := by
  rw [e.discMap_coe i ⟨z, hz⟩, (h i).2]

/-- A family shrunk from round discs is round. -/
theorem IsRoundAt.of_shrink {e e' : DiscEmbeddings o r} {x : Fin r → S} {a : Fin r → ℂ}
    (h : e.IsRoundAt D x a) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (he : ∀ i (z : PlaneDisc), e'.1 (i, z) = e.discMap i (s * z)) :
    e'.IsRoundAt D x fun i => s * a i := fun i => by
  refine ⟨?_, fun z => ?_⟩
  · change e'.1 (i, planeDiscCentre) = _
    rw [he, show ((planeDiscCentre : PlaneDisc) : ℂ) = 0 from rfl, mul_zero, discMap_zero, (h i).1]
  · have hz : (s : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      exact mul_lt_one_of_nonneg_of_lt_one_right hs.2 (norm_nonneg _) (mem_ball_zero_iff.1 z.2)
    rw [he, h.develop_discMap i hz]
    ring

end DiscEmbeddings

/-- A local homeomorphism of an oriented surface without boundary to the plane, which preserves
orientation. -/
structure IsDevelopingMap (o : SurfaceOrientation S) (D : C(S, ℂ)) : Prop where
  isLocalHomeomorph : IsLocalHomeomorph D
  manifoldInterior_eq : manifoldInterior 2 S = univ
  preserves : ∀ e ∈ o.charts, ∀ x ∈ e.source, IsPlaneOrientationPreservingAt (D ∘ e.symm) (e x)

namespace IsDevelopingMap

variable (hD : IsDevelopingMap o D)
include hD

private theorem exists_reading {e : OpenPartialHomeomorph S ℂ} (he : e ∈ o.charts) {x : S}
    (hx : x ∈ e.source) :
    ∃ g : OpenPartialHomeomorph ℂ ℂ, e x ∈ g.source ∧ g.source ⊆ e.target ∧
      (∀ z, g z = D (e.symm z)) ∧ IsPlaneOrientationPreservingAt g (e x) := by
  obtain ⟨Φ, hΦ, hDΦ⟩ := hD.isLocalHomeomorph x
  refine ⟨e.symm.trans Φ, ⟨e.map_source hx, by simpa [e.left_inv hx] using hΦ⟩,
    fun z hz => hz.1, fun z => (congrFun hDΦ _).symm, ?_⟩
  exact (hD.preserves e he x hx).congr (.of_forall fun z => congrFun hDΦ _)

/-- A map is positive where, read in the developed coordinate, it preserves orientation. -/
theorem isPositiveAt {f : ℂ → S} {p : ℂ} (hf : ContinuousAt f p)
    (hDf : IsPlaneOrientationPreservingAt (D ∘ f) p) : o.IsPositiveAt f p := by
  refine ⟨hD.manifoldInterior_eq ▸ mem_univ _, hf, fun e he hp => ?_⟩
  obtain ⟨g, hg, hge, hgD, hgp⟩ := hD.exists_reading he hp
  have hgx : g (e (f p)) = D (f p) := by rw [hgD, e.left_inv hp]
  have h₂ := isPlaneOrientationPreservingAt_symm g hg hgp
  rw [hgx] at h₂
  have hmem : D (f p) ∈ g.target := hgx ▸ g.map_source hg
  refine ((SurfaceOrientation.isPositiveAt_plane (g.continuousAt_symm hmem) h₂).comp
    (f := D ∘ f) hDf (D.continuous.continuousAt.comp hf) (g.open_target.mem_nhds hmem)
    g.continuousOn_symm g.symm.injOn).preserves.congr ?_
  filter_upwards [hf.eventually (e.open_source.eventually_mem hp),
    (((e.continuousAt hp).comp hf).eventually_mem (g.open_source.mem_nhds hg))] with z hz hzg
  change g.symm (D (f z)) = e (f z)
  exact (congrArg g.symm (show D (f z) = g (e (f z)) by rw [hgD, e.left_inv hz])).trans
    (g.left_inv hzg)

/-- A positive map read in the developed coordinate preserves orientation. -/
theorem preserves_comp {f : ℂ → S} {p : ℂ} (hf : o.IsPositiveAt f p) :
    IsPlaneOrientationPreservingAt (D ∘ f) p := by
  obtain ⟨e, he, hp⟩ := o.exists_chart _ hf.1
  obtain ⟨g, hg, hge, hgD, hgp⟩ := hD.exists_reading he hp
  refine ((SurfaceOrientation.isPositiveAt_plane (g.continuousAt hg) hgp).comp (f := e ∘ f)
    (hf.2.2 e he hp) ((e.continuousAt hp).comp hf.2.1) (g.open_source.mem_nhds hg)
    g.continuousOn g.injOn).preserves.congr ?_
  filter_upwards [hf.2.1.eventually (e.open_source.eventually_mem hp)] with z hz
  simp [hgD, e.left_inv hz]

/-- Small discs with given images in the developed coordinate form a continuous family of disc
embeddings. -/
theorem exists_discFamily {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    {c : T → Fin r → S} (W : Sheets D c) (τ : C(X, T)) (h : Fin r → X × ℂ → ℂ)
    (hc : ∀ i, ContinuousOn (h i) (univ ×ˢ ball 0 1))
    (hi : ∀ i x, InjOn (fun z => h i (x, z)) (ball 0 1)) (h0 : ∀ i x, h i (x, 0) = 0)
    (hb : ∀ i x, ∀ z ∈ ball (0 : ℂ) 1, h i (x, z) ∈ ball 0 W.radius)
    (hp : ∀ i x, ∀ z ∈ ball (0 : ℂ) 1, IsPlaneOrientationPreservingAt (fun w => h i (x, w)) z) :
    ∃ E : C(X, DiscEmbeddings o r), ∀ x i, (E x).centres i = c (τ x) i ∧
      ∀ z : PlaneDisc, D ((E x).1 (i, z)) = D (c (τ x) i) + h i (x, z) := by
  let F : X × (Fin r × PlaneDisc) → S := fun q => W.sheet q.2.1 (τ q.1, h q.2.1 (q.1, q.2.2))
  have hF : Continuous F := by
    have hi' : ∀ i, Continuous fun q : X × PlaneDisc => W.sheet i (τ q.1, h i (q.1, q.2)) :=
      fun i => (W.continuousOn_sheet i).comp_continuous
        ((τ.continuous.comp continuous_fst).prodMk ((hc i).comp_continuous
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
          fun q => ⟨mem_univ _, q.2.2⟩)) fun q => ⟨mem_univ _, hb i q.1 q.2 q.2.2⟩
    exact (continuous_prod_of_discrete_left.2 hi' :
      Continuous fun q : Fin r × (X × PlaneDisc) =>
        W.sheet q.1 (τ q.2.1, h q.1 (q.2.1, q.2.2))).comp
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  let F' : C(X × (Fin r × PlaneDisc), S) := ⟨F, hF⟩
  have hDF : ∀ x i (z : PlaneDisc), D (F' (x, (i, z))) = D (c (τ x) i) + h i (x, z) :=
    fun x i z => W.develop_sheet i _ _ (hb i x z z.2)
  have hpos : ∀ x, IsPositiveEmbedding o (F'.curry x) := fun x => by
    refine ⟨.of_continuous_injective_isOpenMap (F'.curry x).continuous ?_ ?_, fun i z hz => ?_⟩
    · rintro ⟨i, z⟩ ⟨j, w⟩ e
      obtain ⟨rfl, hzw⟩ := Prod.ext_iff.1 (W.injOn (τ x) (x₁ := (i, h i (x, z)))
        ⟨mem_univ _, hb i x z z.2⟩ (x₂ := (j, h j (x, w))) ⟨mem_univ _, hb j x w w.2⟩ e)
      exact Prod.ext rfl (Subtype.ext (hi i x z.2 w.2 hzw))
    · intro V hV
      have hopen : ∀ i, IsOpenMap fun z : PlaneDisc => F'.curry x (i, z) := fun i => by
        have hcont : Continuous fun z : PlaneDisc => D (c (τ x) i) + h i (x, z) :=
          continuous_const.add (((hc i).comp_continuous
            (continuous_const.prodMk continuous_subtype_val) fun z => ⟨mem_univ _, z.2⟩))
        have hoe : IsOpenEmbedding fun z : PlaneDisc => D (c (τ x) i) + h i (x, z) := by
          refine .of_continuous_injective_isOpenMap hcont
            (fun z w e => Subtype.ext (hi i x z.2 w.2 (add_left_cancel e))) fun W hW => ?_
          rw [show (fun z : PlaneDisc => D (c (τ x) i) + h i (x, z)) '' W =
            (fun z => D (c (τ x) i) + h i (x, z)) '' (Subtype.val '' W) by rw [image_image]]
          exact isOpen_image_of_continuousOn_injOn (isOpen_ball.isOpenMap_subtype_val W hW)
            (continuousOn_const.add (((hc i).comp (Continuous.prodMk_right x).continuousOn
              fun z hz => ⟨mem_univ _, hz⟩).mono (Subtype.coe_image_subset _ _)))
            fun z hz w hw e => hi i x (Subtype.coe_image_subset _ _ hz)
              (Subtype.coe_image_subset _ _ hw) (add_left_cancel e)
        have hDi : D ∘ (fun z : PlaneDisc => F'.curry x (i, z)) =
            fun z : PlaneDisc => D (c (τ x) i) + h i (x, z) := funext fun z => hDF x i z
        exact (IsLocalHomeomorph.of_comp (hDi ▸ hoe.isLocalHomeomorph) hD.isLocalHomeomorph
          ((F'.curry x).continuous.comp (Continuous.prodMk_right i))).isOpenMap
      rw [show F'.curry x '' V = ⋃ i, (fun z : PlaneDisc => F'.curry x (i, z)) ''
          ((fun z => (i, z)) ⁻¹' V) by ext y; simp [Prod.exists]]
      exact isOpen_iUnion fun i => hopen i _ (hV.preimage (Continuous.prodMk_right i))
    · have hc' : ContinuousAt (discToPlane fun w => F'.curry x (i, w)) z :=
        (continuousOn_iff_continuous_domRestrict.2
          (((F'.curry x).continuous.comp (Continuous.prodMk_right i)).congr
            fun w => (discToPlane_coe _ w).symm)).continuousAt (isOpen_ball.mem_nhds hz)
      refine hD.isPositiveAt hc' ?_
      have := ((SurfaceOrientation.isPositiveAt_plane
        (by fun_prop : ContinuousAt (fun w => D (c (τ x) i) + w) _)
        ((isPlaneOrientationPreservingAt_affine one_ne_zero (D (c (τ x) i)) (h i (x, z))).congr
          (.of_forall fun w => by simp [add_comm]))).comp (f := fun w => h i (x, w)) (hp i x z hz)
        (((hc i).comp (Continuous.prodMk_right x).continuousOn
          fun w hw => ⟨mem_univ _, hw⟩).continuousAt (isOpen_ball.mem_nhds hz))
        univ_mem (by fun_prop) (add_right_injective _).injOn).preserves
      refine this.congr ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp only [comp_apply]
      rw [show discToPlane (fun w => F'.curry x (i, w)) w = F'.curry x (i, ⟨w, hw⟩) from
        discToPlane_coe (fun w => F'.curry x (i, w)) ⟨w, hw⟩]
      exact (hDF x i ⟨w, hw⟩).symm
  refine ⟨⟨fun x => ⟨F'.curry x, hpos x⟩, F'.curry.continuous.subtype_mk _⟩,
    fun x i => ⟨?_, hDF x i⟩⟩
  change W.sheet i (τ x, h i (x, 0)) = _
  rw [h0, W.sheet_zero]

end IsDevelopingMap

end Canon

end
