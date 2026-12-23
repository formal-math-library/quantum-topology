/-
Boundary curves of a surface in the tori of a sutured manifold.
-/
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Sutured.Proofs.TraceClass.BandLift
import Canon.Sutured.DecomposingSurface

/-!
# Boundary curves in a torus

The surface lies in a sutured manifold with a product neighbourhood that respects the parts of the
boundary.  For its boundary curves in one torus, homotopy and homology classes are read from the
pieces into which the curves cut the torus.

## Main definitions

* `Sutured.TraceClass.IsTube γ c`: the map `c` is a product neighbourhood of a neat surface that
  respects the parts of the boundary.

## Main results

* `Sutured.TraceClass.IsTube.isPreconnected_sdiff_iff`: a boundary curve is homotopically nontrivial
  exactly when it does not separate the torus.
* `Sutured.TraceClass.IsTube.curveClass_eq_iff_areCoorientedInParallel`: two disjoint nontrivial
  boundary curves have one homology class exactly when they are cooriented in parallel.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
open StandardForms.Blanchfield Published2.Links.AttachingCircles
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured.TraceClass

/-- A map of the plane to the circle has a continuous angle. -/
theorem exists_angle {f : ℝ × ℝ → Circle} (hf : Continuous f) :
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ ∀ u, Circle.exp (F u) = f u := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨f, hf⟩ (0 : ℝ × ℝ) e₀ he₀
  exact ⟨F, F.continuous, fun u => congrFun hF u⟩

/-- Two closed curves of a closed surface have one class exactly when every map to the circle turns
as often along both. -/
theorem curveClass_eq_iff {X : Type} [TopologicalSpace X] {g : ℕ} (hX : Surface.IsOfType X g 0 0)
    (l l' : C(Circle, X)) : curveClass l = curveClass l' ↔
      ∀ u : C(X, Circle), Circle.degree (u.comp l) = Circle.degree (u.comp l') := by
  have h := linearCombination_curveClass_eq_zero_iff hX ![l, l'] ![1, -1]
  rw [Fintype.linearCombination_apply] at h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    neg_mul, ← sub_eq_add_neg, sub_eq_zero, neg_smul] at h
  rw [← h]
  exact (Eq.congr (@one_smul ℤ _ _ (_) _) (@one_smul ℤ _ _ (_) _)).symm

/-- A simple closed curve of the torus of two angles is not null-homotopic exactly when it does not
separate. -/
theorem nullhomotopic_iff {l : C(Circle, AngleTorus)} (hl : Injective l) :
    l.Nullhomotopic ↔ ¬ IsConnected (range l)ᶜ := by
  let l' : C(Circle, Circle × Circle) := ⟨fun z => l z, l.continuous⟩
  have he : IsEmbedding l' := (l'.continuous.isClosedEmbedding hl).isEmbedding
  have h1 := (Surface.isContractibleCurve_range_torus_iff_loopClass_eq_zero he).symm.trans
    (Surface.IsSimpleClosedCurve.isContractibleCurve_torus_iff_not_isConnected_compl ⟨l', he, rfl⟩)
  rw [Torus.loopClass_eq_zero_iff] at h1
  exact h1

section Transport

variable {M : Type} [TopologicalSpace M] {e : AngleTorus → M} (he : IsEmbedding e) {T : Set M}
  (her : range e = T)
include he her

/-- A closed curve in an embedded torus is null-homotopic when it is so in the torus. -/
theorem nullhomotopic_iff_of_embedding {l : C(Circle, T)} {k : C(Circle, AngleTorus)}
    (h : ∀ z, e (k z) = l z) : l.Nullhomotopic ↔ k.Nullhomotopic := by
  subst her
  let E : AngleTorus ≃ₜ range e := he.toHomeomorph
  have hl : l = (E : C(AngleTorus, range e)).comp k :=
    ContinuousMap.ext fun z => Subtype.ext (h z).symm
  constructor
  · intro h
    have h1 := h.comp_right (E.symm : C(range e, AngleTorus))
    rw [hl] at h1
    convert h1 using 1
    ext z : 1
    exact (E.symm_apply_apply _).symm
  · intro h
    rw [hl]
    exact h.comp_right _

/-- The class of a closed curve in an embedded torus is read in the torus. -/
theorem curveClass_eq_iff_of_embedding {l l' : C(Circle, T)} {k k' : C(Circle, AngleTorus)}
    (h : ∀ z, e (k z) = l z) (h' : ∀ z, e (k' z) = l' z) : curveClass l = curveClass l' ↔
      ∀ u : C(AngleTorus, Circle), Circle.degree (u.comp k) = Circle.degree (u.comp k') := by
  subst her
  let E : AngleTorus ≃ₜ range e := he.toHomeomorph
  have hl : l = (E : C(AngleTorus, range e)).comp k :=
    ContinuousMap.ext fun z => Subtype.ext (h z).symm
  have hl' : l' = (E : C(AngleTorus, range e)).comp k' :=
    ContinuousMap.ext fun z => Subtype.ext (h' z).symm
  have hX : Surface.IsOfType (range e) 1 0 0 :=
    (show Surface.IsOfType AngleTorus 1 0 0 from Surface.isOfType_torus).of_homeomorph E
  rw [curveClass_eq_iff hX]
  constructor
  · intro H u
    have h1 := H (u.comp (E.symm : C(range e, AngleTorus)))
    rw [hl, hl'] at h1
    convert h1 using 2 <;> ext z : 1 <;> exact congrArg u (E.symm_apply_apply _).symm
  · intro H u
    rw [hl, hl']
    exact H (u.comp (E : C(AngleTorus, range e)))

end Transport

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {c : S × ℝ → M}

/-- The map `c` is a product neighbourhood of a neat surface of the sutured manifold whose fibres
over the boundary respect the parts of the boundary of `M`. -/
structure IsTube (γ : SuturedManifold o) (c : S × ℝ → M) : Prop where
  contMDiff : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ c
  isOpenEmbedding : IsOpenEmbedding c
  bijective : ∀ p, Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) c p)
  mem_boundary_iff : ∀ p : S × ℝ, c p ∈ (𝓡∂ 3).boundary M ↔ p.1 ∈ (𝓡∂ 2).boundary S
  mem_iff : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ t ∈ Icc (-1 : ℝ) 1,
    (c (x, t) ∈ γ.rPlus ↔ c (x, 0) ∈ γ.rPlus) ∧ (c (x, t) ∈ γ.rMinus ↔ c (x, 0) ∈ γ.rMinus) ∧
      (c (x, t) ∈ γ.annuli ↔ c (x, 0) ∈ γ.annuli)

namespace IsTube

variable (hc : IsTube γ c)
include hc

theorem mem_boundary {x : S} (hx : x ∈ (𝓡∂ 2).boundary S) (t : ℝ) :
    c (x, t) ∈ (𝓡∂ 3).boundary M :=
  (hc.mem_boundary_iff (x, t)).2 hx

/-- The fibres over the curves in a torus stay in it. -/
theorem mem_torus {y : M} {x : S} (hy : c (x, 0) ∈ connectedComponentIn γ.tori y) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : c (x, t) ∈ connectedComponentIn γ.tori y := by
  have h0 := connectedComponentIn_subset _ _ hy
  have hx : x ∈ (𝓡∂ 2).boundary S := (hc.mem_boundary_iff (x, 0)).1 (by
    rw [γ.boundary_eq]
    exact .inl (.inr h0))
  have hno : c (x, 0) ∉ γ.rPlus ∧ c (x, 0) ∉ γ.rMinus ∧ c (x, 0) ∉ γ.annuli := by
    refine ⟨fun h => γ.disjoint_tori.ne_of_mem h0 (.inl h) rfl,
      fun h => γ.disjoint_tori.ne_of_mem h0 (.inr h) rfl, fun h => ?_⟩
    obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 h
    exact (γ.disjoint_tori_collar i).ne_of_mem h0 (mem_range_self q) hq.symm
  have hsub : (fun t => c (x, t)) '' Icc (-1 : ℝ) 1 ⊆ γ.tori := by
    rintro _ ⟨t, ht, rfl⟩
    by_contra hn
    obtain ⟨h1, h2, h3⟩ := hc.mem_iff x hx t ht
    rcases γ.mem_or_mem_of_mem_boundary (hc.mem_boundary hx t) (mt h3.1 hno.2.2) hn with h | h
    exacts [hno.1 (h1.1 h), hno.2.1 (h2.1 h)]
  rw [connectedComponentIn_eq hy]
  exact (isPreconnected_Icc.image _ (hc.contMDiff.continuous.comp
    (by fun_prop)).continuousOn).subset_connectedComponentIn ⟨0, by simp, rfl⟩ hsub ⟨t, ht, rfl⟩

/-- **The band over a boundary loop in a torus**, in the coordinates of the torus. -/
theorem exists_band_torus {y : M} {e : AngleTorus → M} (he : IsEmbedding e)
    (her : range e = connectedComponentIn γ.tori y) (hp : IsPositivePlane o (e ∘ AngleTorus.proj))
    {b : Circle → S} (hb : IsBoundaryLoop o c b)
    (hby : ∀ z, c (b z, 0) ∈ connectedComponentIn γ.tori y) :
    ∃ G : ℝ × ℝ → AngleTorus, IsBand G ∧ IsPositiveAt G 0 ∧
      ∀ u, e (G u) = c (b (Circle.exp u.1), Real.sin u.2) := by
  have hmem : ∀ u : ℝ × ℝ, c (b (Circle.exp u.1), Real.sin u.2) ∈ range e := fun u =>
    her ▸ hc.mem_torus (hby _) (Real.sin_mem_Icc _)
  let K : ℝ × ℝ → AngleTorus := fun u => he.toHomeomorph.symm ⟨_, hmem u⟩
  have hK : ∀ u, e (K u) = c (b (Circle.exp u.1), Real.sin u.2) := fun u =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨_, hmem u⟩)
  have hKc : Continuous K := he.continuous_iff.2 (by
    rw [show e ∘ K = fun u : ℝ × ℝ => c (b (Circle.exp u.1), Real.sin u.2) from funext hK]
    exact hc.contMDiff.continuous.comp (((hb.contMDiff.continuous.comp
      (Circle.exp.continuous.comp continuous_fst))).prodMk (by fun_prop)))
  obtain ⟨F, hF, hFe⟩ := exists_angle (AngleTorus.continuous_fst.comp hKc)
  obtain ⟨H, hH, hHe⟩ := exists_angle (AngleTorus.continuous_snd.comp hKc)
  have hpk : ∀ u, AngleTorus.proj ((F u : ℂ) + (H u : ℂ) * Complex.I) = K u := fun u => by
    rw [AngleTorus.proj_ofReal_add, hFe, hHe]
    rfl
  have key := isBand_of_lift (k := fun u => (F u : ℂ) + (H u : ℂ) * Complex.I) hc.contMDiff
    hc.isOpenEmbedding.injective (fun p => (hc.bijective p).1) (fun x hx t => hc.mem_boundary hx t)
    hb hp (by fun_prop) (fun u => by rw [comp_apply, hpk, hK]) fun u v => he.injective.eq_iff.symm
  exact ⟨_, key.2.1, key.2.2.1, fun u => by rw [comp_apply, hpk, hK]⟩

end IsTube

omit [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- On which side of a curve a region lies can be read at one point. -/
theorem pointsInto_iff (hcj : Injective c) (hcc : Continuous c) {b : Circle → S} (hb : Continuous b)
    {X : Set M} {w : M} {σ : ℤˣ}
    (hX : ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1, c (b z, ((σ : ℤ) : ℝ) * t) ∈ X) :
    PointsInto c (range fun z => c (b z, 0)) (connectedComponentIn X w) σ ↔
      c (b 1, ((σ : ℤ) : ℝ) * Real.sin (1 / 2)) ∈ connectedComponentIn X w := by
  have hH : ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z', ∀ t' ∈ Ioo (0 : ℝ) 1,
      c (b z, ((σ : ℤ) : ℝ) * t) ∈ connectedComponentIn X w →
        c (b z', ((σ : ℤ) : ℝ) * t') ∈ connectedComponentIn X w := fun z t ht z' t' ht' h => by
    have hp : IsPreconnected ((fun q : Circle × ℝ => c (b q.1, ((σ : ℤ) : ℝ) * q.2)) ''
        univ ×ˢ Ioo (0 : ℝ) 1) :=
      (isPreconnected_univ.prod isPreconnected_Ioo).image _ (by fun_prop)
    rw [connectedComponentIn_eq h]
    refine hp.subset_connectedComponentIn ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩ ?_
      ⟨(z', t'), ⟨mem_univ _, ht'⟩, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hX _ _ hq.2
  have hs : Real.sin (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three]),
      (Real.sin_lt (by norm_num)).trans (by norm_num)⟩
  constructor
  · intro h
    obtain ⟨ε, hε, h⟩ := h (b 1) ⟨1, rfl⟩
    have h1 : min ε 1 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith [min_le_right ε 1]⟩
    exact hH 1 _ h1 1 _ hs (h _ ⟨h1.1, by linarith [min_le_left ε 1, lt_min hε one_pos]⟩)
  · rintro h x ⟨z, hz⟩
    obtain rfl : b z = x := congrArg Prod.fst (hcj hz)
    exact ⟨1, one_pos, fun t ht => hH 1 _ hs z t ht h⟩

namespace IsTube

variable (hc : IsTube γ c) {y : M}
include hc

/-- **One curve in a torus.**  A boundary curve in a torus is not null-homotopic exactly when it
does not separate the torus. -/
theorem isPreconnected_sdiff_iff (hy : y ∈ γ.tori) {b : Circle → S} (hb : IsBoundaryLoop o c b)
    {l : C(Circle, connectedComponentIn γ.tori y)} (hl : ∀ z, (l z : M) = c (b z, 0)) :
    IsPreconnected (connectedComponentIn γ.tori y \ range fun z => c (b z, 0)) ↔
      ¬ l.Nullhomotopic := by
  obtain ⟨e, he, her, hep⟩ := exists_embedding_torus γ hy
  obtain ⟨G, hG, hGp, hGe⟩ := hc.exists_band_torus he her hep hb fun z => hl z ▸ (l z).2
  have hcore : ∀ z, e (core hG z) = c (b z, 0) := fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [core_exp, hGe, Real.sin_zero]
  have hn := nullhomotopic_iff_of_embedding he her (l := l) (k := core hG) fun z =>
    (hcore z).trans (hl z).symm
  have hset : connectedComponentIn γ.tori y \ range (fun z => c (b z, 0)) =
      e '' (range (core hG))ᶜ := by
    rw [image_compl_eq_range_sdiff_image he.injective, her, ← range_comp]
    congr 2
    exact funext fun z => (hcore z).symm
  rw [hset, he.isInducing.isPreconnected_image, hn,
    nullhomotopic_iff (isSmoothEmbedding_core hG).isEmbedding.injective, not_not]
  refine ⟨fun h => ⟨⟨G (0, 1 / 2), fun h' => ?_⟩, h⟩, fun h => h.isPreconnected⟩
  obtain ⟨θ, h'⟩ := (mem_range_core hG).1 h'
  have := (hG.injective (θ, 0) (0, 1 / 2) (by simp) (by norm_num [abs_of_pos]) h').1
  norm_num at this

/-- **Two curves in a torus.**  Two disjoint boundary curves in a torus that are not null-homotopic
have the same class exactly when they are cooriented in parallel. -/
theorem curveClass_eq_iff_areCoorientedInParallel (hy : y ∈ γ.tori) {b b' : Circle → S}
    (hb : IsBoundaryLoop o c b) (hb' : IsBoundaryLoop o c b')
    {l l' : C(Circle, connectedComponentIn γ.tori y)} (hl : ∀ z, (l z : M) = c (b z, 0))
    (hl' : ∀ z, (l' z : M) = c (b' z, 0)) (hd : Disjoint (range b) (range b'))
    (hn : ¬ l.Nullhomotopic) (hn' : ¬ l'.Nullhomotopic) :
    curveClass l = curveClass l' ↔ ∀ w ∈ connectedComponentIn γ.tori y \
        ((range fun z => c (b z, 0)) ∪ range fun z => c (b' z, 0)),
      AreCoorientedInParallel c (range fun z => c (b z, 0)) (range fun z => c (b' z, 0))
        (connectedComponentIn (connectedComponentIn γ.tori y \
          ((range fun z => c (b z, 0)) ∪ range fun z => c (b' z, 0))) w) := by
  obtain ⟨e, he, her, hep⟩ := exists_embedding_torus γ hy
  obtain ⟨G, hG, hGp, hGe⟩ := hc.exists_band_torus he her hep hb fun z => hl z ▸ (l z).2
  obtain ⟨G', hG', hGp', hGe'⟩ := hc.exists_band_torus he her hep hb' fun z => hl' z ▸ (l' z).2
  have hcore : ∀ z, e (core hG z) = c (b z, 0) := fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [core_exp, hGe, Real.sin_zero]
  have hcore' : ∀ z, e (core hG' z) = c (b' z, 0) := fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [core_exp, hGe', Real.sin_zero]
  have hm : ∀ z, c (b z, 0) ∈ connectedComponentIn γ.tori y := fun z => hl z ▸ (l z).2
  have hm' : ∀ z, c (b' z, 0) ∈ connectedComponentIn γ.tori y := fun z => hl' z ▸ (l' z).2
  set C := range fun z => c (b z, 0)
  set C' := range fun z => c (b' z, 0)
  set T := connectedComponentIn γ.tori y
  let H : Fin 2 → ℝ × ℝ → AngleTorus := ![G, G']
  have hH : ∀ i, IsBand (H i) := Fin.forall_fin_two.2 ⟨hG, hG'⟩
  have hHp : ∀ i, IsPositiveAt (H i) 0 := Fin.forall_fin_two.2 ⟨hGp, hGp'⟩
  have hbb : ∀ (p q : ℝ × ℝ), G p ≠ G' q := fun p q h => by
    have h1 := congrArg e h
    rw [hGe, hGe'] at h1
    exact hd.ne_of_mem (mem_range_self _) (mem_range_self _)
      (congrArg Prod.fst (hc.isOpenEmbedding.injective h1))
  have hHd : ∀ i j : Fin 2, ∀ p q : ℝ × ℝ, |p.2| < 1 → |q.2| < 1 → H i p = H j q → i = j := by
    intro i j p q _ _ h
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd h (hbb p q), absurd h.symm (hbb q p), rfl]
  have := Surface.isOfType_torus.compactSpace
  have hS : Surface.IsOfType AngleTorus 1 0 0 := Surface.isOfType_torus
  have := hS.connectedSpace
  have hns : ∀ i, ∃ u : C(AngleTorus, Circle), Circle.degree (u.comp (core (hH i))) = 1 := by
    have key : ∀ {G : ℝ × ℝ → AngleTorus} (hG : IsBand G), IsPositiveAt G 0 →
        ¬ (core hG).Nullhomotopic → ∃ u : C(AngleTorus, Circle),
          Circle.degree (u.comp (core hG)) = 1 := fun hG hGp h => by
      rw [nullhomotopic_iff (isSmoothEmbedding_core hG).isEmbedding.injective, not_not] at h
      exact (isPreconnected_compl_core_iff hG hGp).1 h.isPreconnected
    refine Fin.forall_fin_two.2 ⟨key hG hGp ?_, key hG' hGp' ?_⟩
    · rwa [← nullhomotopic_iff_of_embedding he her fun z => (hcore z).trans (hl z).symm]
    · rwa [← nullhomotopic_iff_of_embedding he her fun z => (hcore' z).trans (hl' z).symm]
  rw [curveClass_eq_iff_of_embedding he her (k := core hG) (k' := core hG')
    (fun z => (hcore z).trans (hl z).symm) fun z => (hcore' z).trans (hl' z).symm]
  refine (degree_eq_iff hS hH hHp hHd hns).trans ?_
  -- the regions in the manifold
  have hset : T \ (C ∪ C') = e '' (cores hH)ᶜ := by
    have : e '' cores hH = C ∪ C' := by
      have h1 : cores hH = range (core hG) ∪ range (core hG') := by
        ext x
        rw [mem_cores, Fin.exists_fin_two, ← mem_range_core, ← mem_range_core]
        rfl
      rw [h1, image_union, ← range_comp, ← range_comp]
      exact congrArg₂ (· ∪ ·) (congrArg range (funext hcore)) (congrArg range (funext hcore'))
    rw [image_compl_eq_range_sdiff_image he.injective, her, this]
  have hX : ∀ {b₀ : Circle → S}, (∀ z, c (b₀ z, 0) ∈ T) → ∀ σ : ℤˣ, ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1,
      c (b₀ z, ((σ : ℤ) : ℝ) * t) ∈ T \ (C ∪ C') := fun h σ z t ht => by
    have hσ : ((σ : ℤ) : ℝ) * t ∈ Icc (-1 : ℝ) 1 ∧ ((σ : ℤ) : ℝ) * t ≠ 0 := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using ⟨⟨by linarith [ht.1], ht.2.le⟩, ht.1.ne'⟩
      · simpa using ⟨⟨ht.2.le, by linarith [ht.1]⟩, ht.1.ne'⟩
    refine ⟨hc.mem_torus (h z) hσ.1, ?_⟩
    rintro (⟨w, hw⟩ | ⟨w, hw⟩) <;>
      exact hσ.2 (congrArg Prod.snd (hc.isOpenEmbedding.injective hw)).symm
  rw [hset, forall_mem_image]
  rw [hset] at hX
  refine forall₂_congr fun z hz => ?_
  have hpt : ∀ {b₀ : Circle → S} {G₀ : ℝ × ℝ → AngleTorus}, Continuous b₀ →
      (∀ z, c (b₀ z, 0) ∈ T) → (∀ u, e (G₀ u) = c (b₀ (Circle.exp u.1), Real.sin u.2)) →
      (PointsInto c (range fun z => c (b₀ z, 0)) (connectedComponentIn (e '' (cores hH)ᶜ) (e z)) 1 ↔
        G₀ (0, 1 / 2) ∈ connectedComponentIn (cores hH)ᶜ z) ∧
      (PointsInto c (range fun z => c (b₀ z, 0)) (connectedComponentIn (e '' (cores hH)ᶜ) (e z))
          (-1) ↔ G₀ (0, -(1 / 2)) ∈ connectedComponentIn (cores hH)ᶜ z) := fun hb₀ h hG₀ => by
    rw [pointsInto_iff hc.isOpenEmbedding.injective hc.contMDiff.continuous hb₀ (hX h 1),
      pointsInto_iff hc.isOpenEmbedding.injective hc.contMDiff.continuous hb₀ (hX h (-1)),
      ← FloerTheory.BorderedUniqueness.image_connectedComponentIn_embedding he,
      ← he.injective.mem_set_image, hG₀, ← he.injective.mem_set_image, hG₀]
    simp [Real.sin_neg]
  have h1 := hpt hb.contMDiff.continuous hm hGe
  have h2 := hpt hb'.contMDiff.continuous hm' hGe'
  exact (or_congr (and_congr h1.1 h2.2) (and_congr h1.2 h2.1)).symm

theorem isEmbedding_zero : IsEmbedding fun x => c (x, 0) :=
  hc.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))

variable [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]

/-- The trace of the surface on a part of the boundary: the component along a boundary loop in this
part is the loop. -/
theorem connectedComponentIn_trace {A : Set M} (hA : A ⊆ (𝓡∂ 3).boundary M) {b : Circle → S}
    (hb : IsBoundaryLoop o c b) (hbA : ∀ z, c (b z, 0) ∈ A) (z : Circle) :
    connectedComponentIn (c '' {p | p.2 = 0} ∩ A) (c (b z, 0)) = range fun z => c (b z, 0) := by
  have := hc.isEmbedding_zero.t2Space
  have hr := hb.range_eq hc.contMDiff hc.bijective (fun x hx t => hc.mem_boundary hx t) z
  have hmem : ∀ z, c (b z, 0) ∈ c '' {p | p.2 = 0} ∩ A := fun z =>
    ⟨mem_image_of_mem c (show ((b z, (0 : ℝ)) : S × ℝ).2 = 0 from rfl), hbA z⟩
  refine Subset.antisymm ?_ ((isPreconnected_range (hc.isEmbedding_zero.continuous.comp
    hb.contMDiff.continuous)).subset_connectedComponentIn (mem_range_self z)
      (range_subset_iff.2 hmem))
  set P := connectedComponentIn (c '' {p | p.2 = 0} ∩ A) (c (b z, 0))
  have hP : P ⊆ range fun x => c (x, 0) := fun q hq => by
    obtain ⟨⟨x, t⟩, ht, rfl⟩ := (connectedComponentIn_subset _ _ hq).1
    obtain rfl : t = 0 := ht
    exact ⟨x, rfl⟩
  have e : (range fun z => c (b z, 0)) = (fun x => c (x, 0)) '' range b :=
    range_comp (fun x => c (x, 0)) b
  rw [e, hr, ← image_preimage_eq_of_subset hP]
  refine image_mono (IsPreconnected.subset_connectedComponentIn ?_
    (mem_connectedComponentIn (hmem z)) fun x hx => ?_)
  · rw [← hc.isEmbedding_zero.isInducing.isPreconnected_image, image_preimage_eq_of_subset hP]
    exact isPreconnected_connectedComponentIn
  · exact (hc.mem_boundary_iff (x, 0)).1 (hA (connectedComponentIn_subset _ _ hx).2)

end IsTube

end Sutured.TraceClass
