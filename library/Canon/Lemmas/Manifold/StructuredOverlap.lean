import Canon.Lemmas.Manifold.StructuredSquare
import Canon.Lemmas.Manifold.StructuredSubmersionSurjective
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.BallChart

/-!
# Small trivial families inside a family of manifolds

Over the site of ordinary manifolds, a square of open embeddings between submersions over
cartesian spaces is a morphism of `FEmb_d` (`homOfOpenEmbeddings`), and every point of such a
submersion lies in arbitrarily small families `D × U ⟶ U`, both on the total space and on the
base (`exists_small_family`). Hence a morphism with an open embedding of total spaces is, near each
point, preceded by one making the bases an open embedding too
(`exists_refinement_of_isOpenEmbedding_total`), and two morphisms with open embeddings of total
spaces into one object have, at a common point, an object over both (`exists_overlap`).
-/

open CategoryTheory Limits Topology TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite.Overlap

open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

variable {M N W : SmallSmoothManifoldCat} {d : ℕ}

/-- An open embedding that factors through another one does so by an open embedding. -/
theorem isOpenEmbedding_of_factor {g : N ⟶ M} (hg : Manifold.IsSmoothOpenEmbedding g)
    {m : W ⟶ N} (hm : Manifold.IsSmoothOpenEmbedding (m ≫ g)) :
    Manifold.IsSmoothOpenEmbedding m := by
  refine ⟨IsOpenEmbedding.of_comp _ hg.1 hm.1, fun w => ?_⟩
  obtain ⟨A, hw, hA⟩ := hm.2 w
  let B := (hg.2 (m w)).localInverse
  have hAw : A w = g (m w) := (hA hw).symm
  refine ⟨A.trans B, ⟨hw, ?_⟩, fun y ⟨hy, hy'⟩ => ?_⟩
  · change A w ∈ B.source
    rw [hAw]
    exact (hg.2 (m w)).localInverse_mem_source
  · refine hg.1.injective ?_
    change g (m y) = g (B (A y))
    exact (hA hy).trans ((hg.2 (m w)).localInverse_right_inv hy').symm

/-- A manifold diffeomorphic to a Euclidean space has an open embedding into itself with a given
point in its image and the image inside a given neighbourhood of that point. -/
theorem exists_shrink {D : SmallSmoothManifoldCat} {n : ℕ} (hD : D.IsDiffeomorphicEuclidean n)
    {O : Set D} (hO : IsOpen O) {x : D} (hx : x ∈ O) :
    ∃ ι : D ⟶ D, Manifold.IsSmoothOpenEmbedding ι ∧ range ι ⊆ O ∧ x ∈ range ι := by
  obtain ⟨e⟩ := hD
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (hO.preimage e.symm.continuous) (e x) (show e.symm (e x) ∈ O by simpa using hx)
  let φ := Manifold.partialDiffeomorphUnivBall (e x) hr
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := φ
  have hsrc : ∀ z, z ∈ φ.source := fun z => by
    simp [φ, Manifold.partialDiffeomorphUnivBall]
  have hf : _root_.IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f := fun z =>
    φ.isLocalDiffeomorphAt _ _ _ (hsrc z)
  have hfi : Function.Injective f := fun a b h => φ.toPartialEquiv.injOn (hsrc a) (hsrc b) h
  have hfball : ∀ z, f z ∈ Metric.ball (e x) r := fun z => by
    have h := φ.toPartialEquiv.map_source (hsrc z)
    have ht : φ.toPartialEquiv.target = Metric.ball (e x) r :=
      OpenPartialHomeomorph.univBall_target (e x) hr
    rwa [ht] at h
  let ι : D ⟶ D := ⟨e.symm ∘ f ∘ e, e.symm.contMDiff.comp (hf.contMDiff.comp e.contMDiff)⟩
  refine ⟨ι, ⟨e.symm.toHomeomorph.isOpenEmbedding.comp
      ((IsOpenEmbedding.of_continuous_injective_isOpenMap hf.contMDiff.continuous hfi
        hf.isOpenMap).comp e.toHomeomorph.isOpenEmbedding), fun z => ?_⟩, ?_, e.symm 0, ?_⟩
  · exact IsLocalDiffeomorphAt.comp
      (hf := IsLocalDiffeomorphAt.comp (hf := e.isLocalDiffeomorph z) (hg := hf (e z)))
      (hg := e.symm.isLocalDiffeomorph _)
  · rintro _ ⟨z, rfl⟩
    exact hball (hfball (e z))
  · change e.symm (f (e (e.symm 0))) = x
    rw [e.apply_symm_apply]
    have h0 : f 0 = e x := OpenPartialHomeomorph.univBall_apply_zero _ _
    rw [h0, e.symm_apply_apply]

/-- A square of open embeddings is, after factoring through the pullback along the map of bases,
an open embedding: the pullback is the inverse image of the image of the bases. -/
theorem exists_isPullback_lift {A U B : SmallSmoothManifoldCat} {q₀ : A ⟶ U} {p : N ⟶ B}
    (a : A ⟶ N) (b : U ⟶ B) (ha : Manifold.IsSmoothOpenEmbedding a)
    (hb : Manifold.IsSmoothOpenEmbedding b) (w : a ≫ p = q₀ ≫ b) :
    ∃ (P : SmallSmoothManifoldCat) (q : P ⟶ U) (g : P ⟶ N) (h : IsPullback g q p b),
      Manifold.IsSmoothOpenEmbedding (h.lift a q₀ w) := by
  let O : Opens N := ⟨p ⁻¹' range b, hb.1.isOpen_range.preimage p.contMDiff.continuous⟩
  have hin : ∀ z, p (subIncl N O z) ∈ range b := fun z => (subDiffeo N O z).2
  obtain ⟨q, hq⟩ := exists_factor hb (subIncl N O ≫ p) hin
  have hmem : ∀ (s : PullbackCone p b) (t : s.pt), s.fst t ∈ range (subIncl N O) := fun s t =>
    mem_range_subIncl N O ⟨s.snd t, (DFunLike.congr_fun s.condition t).symm⟩
  choose m hm using fun s : PullbackCone p b =>
    exists_factor (subIncl_isOpenEmbedding N O) s.fst (hmem s)
  have hpb : IsPullback (subIncl N O) q p b := by
    refine ⟨⟨hq.symm⟩, ⟨PullbackCone.IsLimit.mk hq.symm m hm ?_ ?_⟩⟩
    · intro s
      refine ContMDiffMap.ext fun t => hb.1.injective ?_
      exact (DFunLike.congr_fun hq _).trans ((congrArg p (DFunLike.congr_fun (hm s) t)).trans
        (DFunLike.congr_fun s.condition t))
    · intro s m' hm' _
      refine ContMDiffMap.ext fun t => (subIncl_isOpenEmbedding N O).1.injective ?_
      exact (DFunLike.congr_fun hm' t).trans (DFunLike.congr_fun (hm s) t).symm
  exact ⟨_, q, subIncl N O, hpb, isOpenEmbedding_of_factor (subIncl_isOpenEmbedding N O)
    ((hpb.lift_fst a q₀ w).symm ▸ ha)⟩

/-- A square of open embeddings of the total spaces and of the bases is a morphism of
`FEmb_d`. -/
def homOfOpenEmbeddings {X Y : manSite.FEmb d} (a : X.obj.obj.left ⟶ Y.obj.obj.left)
    (b : X.obj.obj.right ⟶ Y.obj.obj.right)
    (ha : Manifold.IsSmoothOpenEmbedding (manSite.reduction.map a))
    (hb : Manifold.IsSmoothOpenEmbedding (manSite.reduction.map b))
    (w : a ≫ Y.obj.obj.hom = X.obj.obj.hom ≫ b) : X ⟶ Y :=
  ⟨ObjectProperty.homMk (Arrow.homMk a b w), by
    obtain ⟨P, q, g, h, hl⟩ := exists_isPullback_lift (N := manSite.reduction.obj Y.obj.obj.left)
      (q₀ := manSite.reduction.map X.obj.obj.hom) (p := manSite.reduction.map Y.obj.obj.hom)
      (manSite.reduction.map a) (manSite.reduction.map b) ha hb w
    exact pullbackOpenEmbedding_of_isPullback h ((manSite_isOpenEmbedding_iff _).2 hl)⟩

/-- A submersion is, near each point, a product projection. -/
theorem exists_chart {B : SmallSmoothManifoldCat} {p : N ⟶ B}
    (hp : IsSubmersion (S := manSite) d p) (x : N) :
    ∃ (V D U : SmallSmoothManifoldCat) (a : V ⟶ N) (b : U ⟶ B) (e : V ≅ D ⨯ U) (c : V),
      D.IsDiffeomorphicEuclidean d ∧ (∃ n, U.IsDiffeomorphicEuclidean n) ∧ Manifold.IsSmoothOpenEmbedding a ∧
      Manifold.IsSmoothOpenEmbedding b ∧ a ≫ p = e.hom ≫ prod.snd ≫ b ∧ a c = x := by
  obtain ⟨Z, _, ⟨V, l, a, ⟨ha, D, U, b, e, hD, hU, hb, hfac⟩, rfl⟩, z, rfl⟩ :=
    exists_mem_range_of_mem hp x
  exact ⟨V, D, U, a, b, e, Subtype.val l z, hD, hU, ha.2, hb.2, hfac, rfl⟩

/-- Every point of a submersion lies in the image of a projection `D × U ⟶ U` mapped by open
embeddings into a given neighbourhood of it, the base into a given neighbourhood of the image
point. -/
theorem exists_small_family {B : SmallSmoothManifoldCat} {p : N ⟶ B}
    (hp : IsSubmersion (S := manSite) d p) {O : Set N} (hO : IsOpen O) {x : N} (hx : x ∈ O)
    {O' : Set B} (hO' : IsOpen O') (hx' : p x ∈ O') :
    ∃ (A U : SmallSmoothManifoldCat) (q₀ : A ⟶ U) (a : A ⟶ N) (b : U ⟶ B),
      IsSubmersion (S := manSite) d q₀ ∧ (∃ n, U.IsDiffeomorphicEuclidean n) ∧
      Manifold.IsSmoothOpenEmbedding a ∧ Manifold.IsSmoothOpenEmbedding b ∧
      a ≫ p = q₀ ≫ b ∧ range a ⊆ O ∧ range b ⊆ O' ∧ x ∈ range a := by
  obtain ⟨V, D, U, a, b, e, c₀, hD, hU, ha, hb, hfac, rfl⟩ := exists_chart hp x
  obtain ⟨n, hU⟩ := hU
  let Δ := prodDiffeo D U
  let i := (prodIsProd D U).conePointUniqueUpToIso (prodFanIsLimit D U)
  let E : V ≅ prodObj D U := e ≪≫ i
  let sn : prodObj D U ⟶ U := (prodFan D U).snd
  have hE : a ≫ p = E.hom ≫ sn ≫ b := by
    rw [hfac]
    change e.hom ≫ prod.snd ≫ b = (e.hom ≫ i.hom) ≫ sn ≫ b
    rw [Category.assoc]
    congr 1
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b)
      ((prodIsProd D U).conePointUniqueUpToIso_hom_comp (prodFanIsLimit D U)
        ⟨WalkingPair.right⟩))).symm
  have hVi : Manifold.IsSmoothOpenEmbedding E.inv :=
    (@StructuredManifoldSite.Sanity.isOpenEmbedding_of_isIso manSite (prodObj D U) V E.inv
      (inferInstanceAs (IsIso E.inv))).2
  let c : D × U := Δ (E.hom c₀)
  have hc : a (E.inv (Δ.symm c)) = a c₀ := by
    change a (E.inv (Δ.symm (Δ _))) = _
    rw [Δ.symm_apply_apply]
    exact congrArg a (DFunLike.congr_fun E.hom_inv_id _)
  let F : D × U → N := fun t => a (E.inv (Δ.symm t))
  have hF : Continuous F := ha.1.continuous.comp (hVi.1.continuous.comp Δ.symm.continuous)
  obtain ⟨O₁, O₂, hO₁, hO₂, hc₁, hc₂, hsub⟩ :=
    isOpen_prod_iff.1 (hO.preimage hF) c.1 c.2 (show F c ∈ O by rw [show F c = _ from hc]; exact hx)
  have hb' : b c.2 ∈ O' := (show b c.2 = _ from (DFunLike.congr_fun hE c₀).symm) ▸ hx'
  obtain ⟨ι, hι, hιO, u₁, hu₁⟩ := exists_shrink hD hO₁ hc₁
  obtain ⟨ψ, hψ, hψO, u₂, hu₂⟩ := exists_shrink hU
    (hO₂.inter (hO'.preimage b.contMDiff.continuous)) ⟨hc₂, hb'⟩
  let β : prodObj D U ⟶ prodObj D U := ⟨Δ.symm ∘ Prod.map ι ψ ∘ Δ,
    Δ.symm.contMDiff.comp ((ι.contMDiff.prodMap ψ.contMDiff).comp Δ.contMDiff)⟩
  have hβ : Manifold.IsSmoothOpenEmbedding β :=
    ⟨Δ.symm.toHomeomorph.isOpenEmbedding.comp
      ((hι.1.prodMap hψ.1).comp Δ.toHomeomorph.isOpenEmbedding), fun t =>
        IsLocalDiffeomorphAt.comp
          (hf := IsLocalDiffeomorphAt.comp (hf := Δ.isLocalDiffeomorph t)
            (hg := hι.2.prodMap hψ.2 (Δ t)))
          (hg := Δ.symm.isLocalDiffeomorph _)⟩
  have hsub' : IsSubmersion (S := manSite) d sn := by
    refine generate_mem_topology _ (fun _ _ h => h.1) fun t =>
      ⟨prodObj D U, 𝟙 (prodObj D U : manSite.C), ⟨(manSite_isOpenEmbedding_iff _).2
        (isOpenEmbedding_id _), D, U, 𝟙 (U : manSite.C), i.symm, hD, ⟨n, hU⟩,
        (manSite_isOpenEmbedding_iff _).2 (isOpenEmbedding_id _), ?_⟩, t, rfl⟩
    change 𝟙 (prodObj D U) ≫ sn = i.inv ≫ prod.snd ≫ 𝟙 U
    rw [Category.comp_id, Category.id_comp]
    exact ((prodIsProd D U).conePointUniqueUpToIso_inv_comp (prodFanIsLimit D U)
      ⟨WalkingPair.right⟩).symm
  refine ⟨prodObj D U, U, sn, (β ≫ E.inv) ≫ a, ψ ≫ b, hsub', ⟨n, hU⟩,
    isOpenEmbedding_comp ha (isOpenEmbedding_comp hVi hβ), isOpenEmbedding_comp hb hψ,
    ?_, ?_, ?_, Δ.symm (u₁, u₂), ?_⟩
  · refine ContMDiffMap.ext fun t => ?_
    refine (DFunLike.congr_fun hE (E.inv (β t)) :).trans ?_
    change b (sn (E.hom (E.inv (β t)))) = b (ψ (sn t))
    rw [show E.hom (E.inv (β t)) = β t from DFunLike.congr_fun E.inv_hom_id _]
    exact congrArg b (congrArg Prod.snd (Δ.apply_symm_apply (Prod.map ι ψ (Δ t))))
  · rintro _ ⟨t, rfl⟩
    exact hsub (show Prod.map ι ψ (Δ t) ∈ O₁ ×ˢ O₂ from
      ⟨hιO ⟨_, rfl⟩, (hψO ⟨_, rfl⟩).1⟩)
  · rintro _ ⟨t, rfl⟩
    exact (hψO ⟨_, rfl⟩).2
  · change a (E.inv (Δ.symm (Prod.map ι ψ (Δ (Δ.symm (u₁, u₂)))))) = _
    rw [Δ.apply_symm_apply, Prod.map_apply, hu₁, hu₂]
    exact hc

/-- A morphism of families that is an open embedding of total spaces is, near each point,
preceded by one that makes it an open embedding of the bases as well. -/
theorem exists_refinement_of_isOpenEmbedding_total {d : ℕ} {X Y : manSite.FEmb d} (φ : Y ⟶ X)
    (hl : StructuredManifoldSite.IsOpenEmbedding φ.hom.hom.left)
    (y : manSite.reduction.obj Y.obj.obj.left) :
    ∃ (Z : manSite.FEmb d) (g : Z ⟶ Y),
      (StructuredManifoldSite.IsOpenEmbedding (g ≫ φ).hom.hom.left ∧
        StructuredManifoldSite.IsOpenEmbedding (g ≫ φ).hom.hom.right) ∧
      manSite.reduction.map φ.hom.hom.left y ∈
        Set.range (manSite.reduction.map (g ≫ φ).hom.hom.left) := by
  let p : manSite.reduction.obj Y.obj.obj.left ⟶ manSite.reduction.obj Y.obj.obj.right :=
    manSite.reduction.map Y.obj.obj.hom
  let q : manSite.reduction.obj X.obj.obj.left ⟶ manSite.reduction.obj X.obj.obj.right :=
    manSite.reduction.map X.obj.obj.hom
  let f : manSite.reduction.obj Y.obj.obj.left ⟶ manSite.reduction.obj X.obj.obj.left :=
    manSite.reduction.map φ.hom.hom.left
  let k : manSite.reduction.obj Y.obj.obj.right ⟶ manSite.reduction.obj X.obj.obj.right :=
    manSite.reduction.map φ.hom.hom.right
  have hw : f ≫ q = p ≫ k := congrArg manSite.reduction.map (Arrow.w φ.hom.hom)
  have hY := ((StructuredManifoldSite.Sanity.fembObj_manSite_iff p).1 Y.obj.property).1 y
  have hX := ((StructuredManifoldSite.Sanity.fembObj_manSite_iff q).1 X.obj.property).1 (f y)
  have hfl : _root_.IsLocalDiffeomorphAt (𝓡 (manSite.reduction.obj Y.obj.obj.left).dim)
      (𝓡 (manSite.reduction.obj X.obj.obj.left).dim) ∞ f y := hl.2.2 y
  have hf : Function.Surjective (mfderiv (𝓡 (manSite.reduction.obj Y.obj.obj.left).dim)
      (𝓡 (manSite.reduction.obj X.obj.obj.left).dim) f y) := by
    rw [← hfl.mfderivToContinuousLinearEquiv_coe smoothness_ne_zero]
    exact ContinuousLinearEquiv.surjective _
  have hsurj : Function.Surjective
      (mfderiv (𝓡 (manSite.reduction.obj Y.obj.obj.right).dim)
        (𝓡 (manSite.reduction.obj X.obj.obj.right).dim) k (p y)) := by
    intro v
    have hpt : q (f y) = k (p y) := DFunLike.congr_fun hw y
    obtain ⟨w, hw'⟩ := hX.1 v
    obtain ⟨u, hu⟩ := hf w
    refine ⟨mfderiv (𝓡 (manSite.reduction.obj Y.obj.obj.left).dim)
      (𝓡 (manSite.reduction.obj Y.obj.obj.right).dim) p y u, ?_⟩
    rw [← mfderiv_hom_comp_apply p k y rfl, ← hw, mfderiv_hom_comp_apply f q y rfl]
    exact (congrArg _ hu).trans hw'
  have hdim : (manSite.reduction.obj Y.obj.obj.right).dim =
      (manSite.reduction.obj X.obj.obj.right).dim := by
    have h0 := StructuredManifoldSite.Sanity.dim_eq_of_isSmoothOpenEmbedding hl.2 y
    have h1 := hY.2
    have h2 := hX.2
    omega
  let L : EuclideanSpace ℝ (Fin (manSite.reduction.obj Y.obj.obj.right).dim) →L[ℝ]
      EuclideanSpace ℝ (Fin (manSite.reduction.obj X.obj.obj.right).dim) :=
    mfderiv (𝓡 (manSite.reduction.obj Y.obj.obj.right).dim)
      (𝓡 (manSite.reduction.obj X.obj.obj.right).dim) k (p y)
  have hbij : Function.Bijective L := ⟨(L.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [hdim])).2 hsurj, hsurj⟩
  obtain ⟨Θ, hΘy, hΘ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
    smoothness_ne_zero BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun z => k.contMDiff z) hbij
  obtain ⟨A, U, q₀, a, b, hq, hU, ha, hb, w, -, hO', t, ht⟩ :=
    exists_small_family (p := p) Y.obj.property.1 isOpen_univ
      (x := y) trivial Θ.open_source hΘy
  let Z : manSite.FEmb d := ⟨⟨Arrow.mk q₀, hq, hU⟩⟩
  let g : Z ⟶ Y := homOfOpenEmbeddings a b ha hb w
  have hbk : _root_.IsLocalDiffeomorph (𝓡 U.dim)
      (𝓡 (manSite.reduction.obj X.obj.obj.right).dim) ∞ (b ≫ k) := fun s =>
    IsLocalDiffeomorphAt.comp (hf := hb.2 s)
      (hg := (⟨Θ, hO' ⟨s, rfl⟩, hΘ⟩ : IsLocalDiffeomorphAt _ _ ∞ k (b s)))
  have hinj : Function.Injective (b ≫ k) := fun s s' hss =>
    hb.1.injective (Θ.toPartialEquiv.injOn (hO' ⟨s, rfl⟩) (hO' ⟨s', rfl⟩)
      ((hΘ (hO' ⟨s, rfl⟩)).symm.trans (hss.trans (hΘ (hO' ⟨s', rfl⟩)))))
  have hbo : Manifold.IsSmoothOpenEmbedding (b ≫ k) :=
    ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hbk.contMDiff.continuous hinj hbk.isOpenMap,
      hbk⟩
  refine ⟨Z, g, ⟨StructuredManifoldSite.Sanity.isOpenEmbedding_comp_of (S := manSite) ((manSite_isOpenEmbedding_iff _).2 ha) hl,
    (manSite_isOpenEmbedding_iff (M := U) (b ≫ k)).2 hbo⟩, t, ?_⟩
  exact congrArg f ht

/-- Two morphisms into one object, both open embeddings of total spaces and of bases, have at
every common point an object over both that reaches the point. -/
theorem exists_overlap_of_bases {X Y₁ Y₂ : manSite.FEmb d} (f₁ : Y₁ ⟶ X) (f₂ : Y₂ ⟶ X)
    (h₁ : StructuredManifoldSite.IsOpenEmbedding f₁.hom.hom.left ∧
      StructuredManifoldSite.IsOpenEmbedding f₁.hom.hom.right)
    (h₂ : StructuredManifoldSite.IsOpenEmbedding f₂.hom.hom.left ∧
      StructuredManifoldSite.IsOpenEmbedding f₂.hom.hom.right)
    (y₁ : manSite.reduction.obj Y₁.obj.obj.left) (y₂ : manSite.reduction.obj Y₂.obj.obj.left)
    (h : manSite.reduction.map f₁.hom.hom.left y₁ = manSite.reduction.map f₂.hom.hom.left y₂) :
    ∃ (T : manSite.FEmb d) (g₁ : T ⟶ Y₁) (g₂ : T ⟶ Y₂) (t : manSite.reduction.obj T.obj.obj.left),
      g₁ ≫ f₁ = g₂ ≫ f₂ ∧ manSite.reduction.map g₁.hom.hom.left t = y₁ ∧
        manSite.reduction.map g₂.hom.hom.left t = y₂ := by
  obtain ⟨A, U, q₀, a₁, b₁, hq, hU, ha₁, hb₁, w, hO, hO', t, ht⟩ := exists_small_family
    (p := manSite.reduction.map Y₁.obj.obj.hom) Y₁.obj.property.1
    (h₂.1.2.1.isOpen_range.preimage h₁.1.2.1.continuous) (x := y₁) ⟨y₂, h.symm⟩
    (h₂.2.2.1.isOpen_range.preimage h₁.2.2.1.continuous)
    ⟨manSite.reduction.map Y₂.obj.obj.hom y₂, by
      have e₁ := DFunLike.congr_fun (congrArg manSite.reduction.map (Arrow.w f₁.hom.hom)) y₁
      have e₂ := DFunLike.congr_fun (congrArg manSite.reduction.map (Arrow.w f₂.hom.hom)) y₂
      exact (e₂.symm.trans ((congrArg (manSite.reduction.map X.obj.obj.hom) h.symm).trans e₁) :)⟩
  let T : manSite.FEmb d := ⟨⟨Arrow.mk q₀, hq, hU⟩⟩
  let g : T ⟶ Y₁ := homOfOpenEmbeddings a₁ b₁ ha₁ hb₁ w
  obtain ⟨a, ha⟩ := exists_factor h₂.1.2
    (manSite.reduction.map (g ≫ f₁).hom.hom.left) fun s => hO ⟨s, rfl⟩
  obtain ⟨b, hb⟩ := exists_factor h₂.2.2
    (manSite.reduction.map (g ≫ f₁).hom.hom.right) fun s => hO' ⟨s, rfl⟩
  have hal : Manifold.IsSmoothOpenEmbedding a :=
    isOpenEmbedding_of_factor h₂.1.2 (ha.symm ▸
      isOpenEmbedding_comp (M := manSite.reduction.obj X.obj.obj.left)
        (N := manSite.reduction.obj Y₁.obj.obj.left) (W := A) h₁.1.2 ha₁)
  have hbr : Manifold.IsSmoothOpenEmbedding b :=
    isOpenEmbedding_of_factor h₂.2.2 (hb.symm ▸
      isOpenEmbedding_comp (M := manSite.reduction.obj X.obj.obj.right)
        (N := manSite.reduction.obj Y₁.obj.obj.right) (W := U) h₁.2.2 hb₁)
  have wab : a ≫ manSite.reduction.map Y₂.obj.obj.hom =
      manSite.reduction.map T.obj.obj.hom ≫ b := by
    refine ContMDiffMap.ext fun s => h₂.2.2.1.injective ?_
    exact ((DFunLike.congr_fun (congrArg manSite.reduction.map (Arrow.w f₂.hom.hom)) (a s)).symm.trans
      ((congrArg (manSite.reduction.map X.obj.obj.hom) (DFunLike.congr_fun ha s)).trans
        ((DFunLike.congr_fun
          (congrArg manSite.reduction.map (Arrow.w (g ≫ f₁).hom.hom)) s).trans
            (congrArg (fun φ => φ (manSite.reduction.map T.obj.obj.hom s)) hb).symm)) :)
  refine ⟨T, g, homOfOpenEmbeddings a b hal hbr wab, t, ?_, ht, h₂.1.2.1.injective ?_⟩
  · apply WideSubcategory.hom_ext
    apply ObjectProperty.hom_ext
    exact Arrow.hom_ext _ _ ha.symm hb.symm
  · exact (DFunLike.congr_fun ha t).trans ((congrArg _ ht).trans h)

/-- Two morphisms into one object, both open embeddings of total spaces, have at every common
point an object over both that reaches the point, whatever their maps of bases. -/
theorem exists_overlap {X Y₁ Y₂ : manSite.FEmb d} (f₁ : Y₁ ⟶ X) (f₂ : Y₂ ⟶ X)
    (h₁ : StructuredManifoldSite.IsOpenEmbedding f₁.hom.hom.left)
    (h₂ : StructuredManifoldSite.IsOpenEmbedding f₂.hom.hom.left)
    (y₁ : manSite.reduction.obj Y₁.obj.obj.left) (y₂ : manSite.reduction.obj Y₂.obj.obj.left)
    (h : manSite.reduction.map f₁.hom.hom.left y₁ = manSite.reduction.map f₂.hom.hom.left y₂) :
    ∃ (T : manSite.FEmb d) (g₁ : T ⟶ Y₁) (g₂ : T ⟶ Y₂) (t : manSite.reduction.obj T.obj.obj.left),
      g₁ ≫ f₁ = g₂ ≫ f₂ ∧ manSite.reduction.map g₁.hom.hom.left t = y₁ ∧
        manSite.reduction.map g₂.hom.hom.left t = y₂ := by
  obtain ⟨Z₁, k₁, hk₁, z₁, hz₁⟩ := exists_refinement_of_isOpenEmbedding_total f₁ h₁ y₁
  obtain ⟨Z₂, k₂, hk₂, z₂, hz₂⟩ := exists_refinement_of_isOpenEmbedding_total f₂ h₂ y₂
  obtain ⟨T, g₁, g₂, t, he, ht₁, ht₂⟩ := exists_overlap_of_bases (k₁ ≫ f₁) (k₂ ≫ f₂) hk₁ hk₂ z₁ z₂
    (hz₁.trans (h.trans hz₂.symm))
  refine ⟨T, g₁ ≫ k₁, g₂ ≫ k₂, t, by rw [Category.assoc, Category.assoc, he],
    h₁.2.1.injective ?_, h₂.2.1.injective ?_⟩
  · change manSite.reduction.map (k₁ ≫ f₁).hom.hom.left (manSite.reduction.map g₁.hom.hom.left t) = _
    rw [ht₁]; exact hz₁
  · change manSite.reduction.map (k₂ ≫ f₂).hom.hom.left (manSite.reduction.map g₂.hom.hom.left t) = _
    rw [ht₂]; exact hz₂

end StructuredManifoldSite.Overlap

end
