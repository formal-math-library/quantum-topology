import Canon.Lemmas.FurtherTheory.Manifold3.BoundaryEmbedding
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Lemmas.NormalSurfaces.SeifertBase.Charts

/-!
# Discs of the space of fibres are under fibred solid tori

`NormalSurfaces.SeifertBase.DiscChart` is a fibred solid torus in a Seifert fibred space, given
together with the disc of the space of fibres under it; the official
`Manifold3.SeifertFibration.FibredTube` is the fibred solid torus alone.  The disc is determined by
the torus, and every fibred solid torus lies over one, so the two are in bijection, with the same
parametrisation and the same type.  That the torus is a neighbourhood of its core, which only the
second asks for, is invariance of domain.

## Main results

* `Published3.Links.FibredTube.discChartEquiv`: the bijection.
* `Published3.Links.FibredTube.discChart_agreement`: what it keeps.
-/

open Set Topology Metric Manifold3 NormalSurfaces.SeifertBase

noncomputable section

namespace Published3.Links.FibredTube

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- Two points of the model lie over one point of its disc when they lie on one fibre. -/
theorem toDisc_eq_iff {p : ℤ} {q : ℕ} (hpq : IsCoprime p q) (hq : q ≠ 0)
    (a b : closedBall (0 : ℂ) 1 × Circle) :
    toDisc p q a = toDisc p q b ↔ (fibredSolidTorus p q).r a b := by
  rw [Subtype.ext_iff]
  refine (tubeProj_eq_iff hpq hq).trans ?_
  rw [fibredSolidTorus_rel_iff]
  refine exists_congr fun θ => ?_
  simp only [tubeAct, Prod.ext_iff, Subtype.ext_iff, solidTorusAct_fst, solidTorusAct_snd,
    zpow_natCast]

/-- An embedded solid torus is a neighbourhood of its core. -/
theorem range_mem_nhdsSet (hM : TopManifold.IsTopologicalManifold 3 M)
    {f : closedBall (0 : ℂ) 1 × Circle → M} (hf : IsClosedEmbedding f) :
    range f ∈ 𝓝ˢ (f '' {x | (x.1 : ℂ) = 0}) := by
  have hchart : ∀ a : ℂ × Circle,
      ∃ φ : OpenPartialHomeomorph (ℂ × Circle) (EuclideanSpace ℝ (Fin 3)), a ∈ φ.source :=
    fun a => TopManifold.exists_chart_prod (k := 2) (m := 1)
      ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, trivial⟩
      (TopManifold.exists_chart_circle a.2)
  let g : ℂ × Circle → M := fun a => f (SeifertFibration.FibredTube.discCoord a)
  have hd := isOpenEmbedding_discMap (0 : ℂ) one_pos
  have hg : IsOpenEmbedding g := by
    refine FurtherTheory.isOpenEmbedding_of_mapsTo_boundary
      (TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart hchart) hM
      (hf.continuous.comp (((hd.continuous.comp continuous_fst).subtype_mk _).prodMk
        continuous_snd)) (fun a b h => ?_) ?_
    · have h' := hf.injective h
      exact Prod.ext
        (hd.injective (congrArg (fun b : closedBall (0 : ℂ) 1 × Circle => (b.1 : ℂ)) h'))
        (congrArg (fun b : closedBall (0 : ℂ) 1 × Circle => b.2) h')
    · rw [TopManifold.boundary_eq_empty_of_forall_exists_chart hchart]
      exact fun x hx => hx.elim
  refine mem_nhdsSet_iff_exists.2 ⟨range g, hg.isOpen_range, ?_, ?_⟩
  · rintro _ ⟨⟨z, w⟩, hz, rfl⟩
    exact ⟨(0, w), congrArg f (Prod.ext (Subtype.ext ((discMap_zero 0 1).trans hz.symm)) rfl)⟩
  · rintro _ ⟨a, rfl⟩
    exact mem_range_self _

/-- The space of a Seifert fibration is a manifold with boundary. -/
theorem isTopologicalManifold (S : SeifertFibration M) :
    TopManifold.IsTopologicalManifold 3 M := by
  obtain ⟨h₁, h₂, h₃, -⟩ := S.isOrientableManifold
  exact TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2 ⟨h₂, h₁, ⟨h₃⟩⟩

/-- The disc of the space of fibres under a fibred solid torus. -/
def discUnder (V : S.FibredTube) (v : closedBall (0 : ℂ) 1) : Quotient S.fibres :=
  S.fibreMk (V.toFun (Function.surjInv (toDisc_surjective V.p V.α_pos.ne') v))

/-- Two points of a fibred solid torus lie on one fibre when they lie over one point of the disc of
the model. -/
theorem fibreMk_toFun_eq_iff (V : S.FibredTube) (a b : closedBall (0 : ℂ) 1 × Circle) :
    S.fibreMk (V.toFun a) = S.fibreMk (V.toFun b) ↔ toDisc V.p V.α a = toDisc V.p V.α b := by
  rw [S.fibreMk_eq_iff, toDisc_eq_iff V.isCoprime V.α_pos.ne', ← V.comap_fibres]
  rfl

/-- The fibred solid torus lies over its disc. -/
theorem fibreMk_toFun (V : S.FibredTube) (a : closedBall (0 : ℂ) 1 × Circle) :
    S.fibreMk (V.toFun a) = discUnder V (toDisc V.p V.α a) :=
  (fibreMk_toFun_eq_iff V _ _).2
    (Function.surjInv_eq (toDisc_surjective V.p V.α_pos.ne') _).symm

/-- Every map of the disc under which the fibred solid torus lies is the one above. -/
theorem discUnder_eq (V : S.FibredTube) {j : closedBall (0 : ℂ) 1 → Quotient S.fibres}
    (hj : ∀ a, S.fibreMk (V.toFun a) = j (toDisc V.p V.α a)) : discUnder V = j :=
  funext fun v => (hj _).trans
    (congrArg j (Function.surjInv_eq (toDisc_surjective V.p V.α_pos.ne') v))

/-- The fibred solid torus of a disc chart. -/
def ofDiscChart (D : DiscChart S) : S.FibredTube where
  toFun := D.torus
  p := D.p
  α := D.q
  isClosedEmbedding := D.isClosedEmbedding_torus
  isCoprime := D.isCoprime
  α_pos := Nat.pos_of_ne_zero D.q_ne_zero
  comap_fibres := Setoid.ext fun a b => by
    refine Iff.trans ?_ (toDisc_eq_iff D.isCoprime D.q_ne_zero a b)
    refine S.fibreMk_eq_iff.symm.trans ?_
    rw [D.fibreMk_torus, D.fibreMk_torus, D.isClosedEmbedding_disc.injective.eq_iff]
  mem_range_of_rel x y h hx := by
    rw [← D.preimage_range] at hx ⊢
    rwa [mem_preimage, ← S.fibreMk_eq_iff.2 h]
  range_mem_nhdsSet := range_mem_nhdsSet (isTopologicalManifold S) D.isClosedEmbedding_torus

/-- The disc chart of a fibred solid torus. -/
def toDiscChart (V : S.FibredTube) : DiscChart S where
  p := V.p
  q := V.α
  torus := V.toFun
  disc := discUnder V
  q_ne_zero := V.α_pos.ne'
  isCoprime := V.isCoprime
  isClosedEmbedding_torus := V.isClosedEmbedding
  isClosedEmbedding_disc := by
    have : T2Space M := S.isOrientableManifold.t2Space
    have := S.t2Space_fibreSpace
    have hs := toDisc_surjective V.p V.α_pos.ne'
    refine Continuous.isClosedEmbedding (((continuous_toDisc V.p V.α).isClosedMap.isQuotientMap
      (continuous_toDisc V.p V.α) hs).continuous_iff.2
        ((S.continuous_fibreMk.comp V.isClosedEmbedding.continuous).congr (fibreMk_toFun V)))
        fun v w h => ?_
    exact (Function.surjInv_eq hs v).symm.trans
      (((fibreMk_toFun_eq_iff V _ _).1 h).trans (Function.surjInv_eq hs w))
  fibreMk_torus := fibreMk_toFun V
  preimage_range := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun a => ⟨_, (fibreMk_toFun V a).symm⟩)
    rintro y ⟨v, hv⟩
    exact V.mem_range_of_rel _ _ (S.fibreMk_eq_iff.1 hv) (mem_range_self _)

/-- **A fibred solid torus with the disc under it is a fibred solid torus**: the disc is determined
by the torus, and each fibred solid torus lies over a disc. -/
def discChartEquiv (S : SeifertFibration M) : DiscChart S ≃ S.FibredTube where
  toFun := ofDiscChart
  invFun := toDiscChart
  left_inv D := by
    have h : discUnder (ofDiscChart D) = D.disc := discUnder_eq (ofDiscChart D) D.fibreMk_torus
    cases D
    simp only [toDiscChart, h]
    rfl
  right_inv _ := rfl

/-- **The bijection keeps the solid torus and its type**, and the disc is the image of the torus in
the space of fibres. -/
theorem discChart_agreement (D : DiscChart S) :
    (discChartEquiv S D).toFun = D.torus ∧ (discChartEquiv S D).p = D.p ∧
      (discChartEquiv S D).α = D.q ∧
        range D.disc = S.fibreMk '' range (discChartEquiv S D).toFun := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change _ = S.fibreMk '' range D.torus
  rw [← D.preimage_range, image_preimage_eq _ S.fibreMk_surjective]

end Published3.Links.FibredTube
