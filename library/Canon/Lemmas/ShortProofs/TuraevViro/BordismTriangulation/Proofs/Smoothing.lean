/-
A triangulation of a collapsed cobordism made smooth on the open tetrahedra.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoSmoothing
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.CollapsedManifold
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.SmoothingDomain
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.SmoothingSimplex
import Canon.Lemmas.TopManifold.Boundary

/-!
# Triangulations of collapsed cobordisms smooth on the open tetrahedra

Any triangulation of a collapsed cobordism without simplices of more than four vertices becomes
compatible with the smooth oriented cobordism after a change inside the open tetrahedra, so that
the complex and all points of the triangles, edges and vertices stay.

## Main results

* `ShortProofs.TuraevViroExtended.exists_smoothing_tetrahedra`

## See more

* E. E. Moise, *Affine structures in 3-manifolds V*
-/

open Set Function Filter Topology BordismB TriangulationB
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The open simplex is bounded. -/
theorem isBounded_openSimplex : Bornology.IsBounded (openSimplex 3 : Set E3) := by
  refine isBounded_iff_forall_norm_le.2 ⟨3, fun t ht => ?_⟩
  have h : ∀ i, ‖t i‖ ≤ 1 := fun i => by
    rw [Real.norm_of_nonneg (ht.1 i).le]
    exact le_trans (Finset.single_le_sum (fun j _ => (ht.1 j).le) (Finset.mem_univ i)) ht.2.le
  calc ‖t‖ = ‖∑ i, t i • EuclideanSpace.single i (1 : ℝ)‖ := by
        congr 1
        exact PiLp.ext fun i => by simp [Pi.single_apply]
    _ ≤ ∑ i : Fin 3, ‖t i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => by simpa [norm_smul] using h i
    _ = 3 := by simp

/-- The open simplex is convex. -/
theorem convex_openSimplex : Convex ℝ (openSimplex 3 : Set E3) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      simpa [hab] using hy.1 i
    · have h1 := mul_pos ha' (hx.1 i)
      have h2 := mul_nonneg hb (hy.1 i).le
      show (0 : ℝ) < a * x i + b * y i
      linarith
  · show ∑ i, (a * x i + b * y i) < 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      simpa [hab] using hy.2
    · have h1 := mul_lt_mul_of_pos_left hx.2 ha'
      have h2 := mul_le_mul_of_nonneg_left hy.2.le hb
      linarith

/-- The middle point of the open simplex. -/
theorem nonempty_openSimplex : Nonempty (openSimplex 3) :=
  ⟨⟨WithLp.toLp 2 fun _ => 1 / 4, fun _ => by norm_num, by simp; norm_num⟩⟩

/-- The exchange of the first two coordinates of space. -/
def exchange : E3 ≃L[ℝ] E3 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).toContinuousLinearEquiv

theorem exchange_apply (t : E3) (i : Fin 3) :
    exchange t i = t (Equiv.swap (0 : Fin 3) 1 i) := by
  simp [exchange, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

theorem exchange_exchange (t : E3) : exchange (exchange t) = t :=
  PiLp.ext fun i => by rw [exchange_apply, exchange_apply, Equiv.swap_apply_self]

theorem exchange_mem_openSimplex {t : E3} (ht : t ∈ openSimplex 3) :
    exchange t ∈ openSimplex 3 := by
  refine ⟨fun i => by rw [exchange_apply]; exact ht.1 _, ?_⟩
  simp only [exchange_apply]
  rw [Equiv.sum_comp (Equiv.swap (0 : Fin 3) 1) fun i => t i]
  exact ht.2

theorem det_exchange : LinearMap.det (exchange.toLinearEquiv : E3 →ₗ[ℝ] E3) = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, exchange_apply, Equiv.swap_apply_def]

/-- The exchange reverses the standard orientation. -/
theorem euclidean_preserves_neg_exchange :
    (Manifold.Orientation.euclidean 3).Preserves (-Manifold.Orientation.euclidean 3) exchange := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv exchange
    (_root_.Orientation.reindex ℝ E3
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
  rw [(_root_.Orientation.map_eq_neg_iff_det_neg _ exchange.toLinearEquiv (by simp)).2
    (by rw [det_exchange]; norm_num)] at h
  exact h

/-- The exchange of the last vertices of a tetrahedron is the exchange of the coordinates. -/
theorem affinePoint_comp_swap {n : ℕ} {s : Fin 4 → Fin n} (hs : Injective s) (t : E3) :
    affinePoint (s ∘ Equiv.swap (1 : Fin 4) 2) (exchange t) = affinePoint s t := by
  classical
  funext k
  by_cases hk : ∃ j, s j = k
  · obtain ⟨j, rfl⟩ := hk
    obtain ⟨i, rfl⟩ := (Equiv.swap (1 : Fin 4) 2).surjective j
    rw [affinePoint_apply hs, show s (Equiv.swap (1 : Fin 4) 2 i) =
      (s ∘ Equiv.swap (1 : Fin 4) 2) i from rfl, affinePoint_apply (hs.comp (Equiv.injective _))]
    have e : ∀ (a : ℝ) (f : Fin 3 → ℝ), (Fin.cons a f : Fin 4 → ℝ) = ![a, f 0, f 1, f 2] :=
      fun a f => by funext j; fin_cases j <;> rfl
    rw [e, e]
    fin_cases i <;> simp [Fin.sum_univ_three, exchange_apply, Equiv.swap_apply_def]
    ring
  · rw [affinePoint, affinePoint, FunOnFinite.linearMap_apply_apply,
      FunOnFinite.linearMap_apply_apply, Finset.sum_eq_zero, Finset.sum_eq_zero] <;>
      exact fun j hj => absurd ⟨_, (Finset.mem_filter.1 hj).2⟩ hk

variable {M N : ClosedOrientedManifold 1} {S S' : BordismB M N} (W : TwoBordism S S')

private abbrev J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 2)) :=
  (𝓡∂ 1).prod (𝓡∂ 2)

/-- An open embedding of the open simplex in the collapsed cobordism lifts to the interior and
becomes there, after a motion of space which rests outside the simplex, a map of constant sign
on orientations. -/
theorem exists_regular_lift {g : openSimplex 3 → W.Collapsed} (hg : IsOpenEmbedding g)
    (o : Manifold.Orientation J W.carrier) :
    ∃ τ : E3 ≃ₜ E3, ∃ F : openSimplex 3 → W.carrier,
      EqOn τ id ((openSimplex 3 : Set E3))ᶜ ∧
      (∀ (t : openSimplex 3) (h : τ t.1 ∈ openSimplex 3),
        Quot.mk W.SameSegment (F t) = g ⟨_, h⟩) ∧
      IsLocalDiffeomorph (𝓡 3) J ∞ F ∧
      (((Manifold.Orientation.euclidean 3).restrictOpens (openSimplex 3)).Preserves o F ∨
        ((Manifold.Orientation.euclidean 3).restrictOpens (openSimplex 3)).Preserves (-o) F) := by
  have := nonempty_openSimplex
  have hb : ∀ t, g t ∈ range fun p : ((J.boundary W.carrier)ᶜ : Set W.carrier) =>
      Quot.mk W.SameSegment (p : W.carrier) := fun t => by
    rw [range_mk_interior]
    refine TopManifold.notMem_boundary_of_mem_source
      ((hg.toOpenPartialHomeomorph g).symm.trans
        ((openSimplex 3).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
          (Subtype.val : openSimplex 3 → E3))) ?_
    exact ⟨by simp, mem_univ _⟩
  choose q hq using hb
  obtain ⟨L⟩ : Nonempty ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] E3) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
  let := BordismPresentation.interiorCharts (M := W.carrier) (I := J) L
  have : IsManifold (𝓡 3) ∞ (BordismPresentation.InteriorSpace J W.carrier) :=
    Canon.isManifold_rechartedSpace (I := J) _ _ L
  have hmem : ∀ p : ((J.boundary W.carrier)ᶜ : Set W.carrier), (p : W.carrier) ∈ J.interior _ :=
    fun p => by rw [← ModelWithCorners.compl_boundary]; exact p.2
  let κ : BordismPresentation.InteriorSpace J W.carrier → W.Collapsed := fun x =>
    Quot.mk W.SameSegment (BordismPresentation.interiorIncl J W.carrier x)
  have hκ : IsOpenEmbedding κ := by
    have h : IsOpenEmbedding fun x : BordismPresentation.InteriorSpace J W.carrier =>
        (⟨x.down.1, by rw [ModelWithCorners.compl_boundary]; exact x.down.2⟩ :
          ((J.boundary W.carrier)ᶜ : Set W.carrier)) :=
      (Homeomorph.ulift.trans
        (Homeomorph.setCongr (ModelWithCorners.compl_boundary (I := J) (M := W.carrier)).symm)
        ).isOpenEmbedding
    exact (isOpenEmbedding_mk_interior W).comp h
  let G : openSimplex 3 → BordismPresentation.InteriorSpace J W.carrier :=
    fun t => ⟨⟨(q t).1, hmem (q t)⟩⟩
  have hκG : ∀ t, κ (G t) = g t := hq
  have hG : IsOpenEmbedding G :=
    IsOpenEmbedding.of_comp G hκ (by rwa [show κ ∘ G = g from funext hκG])
  let e := ((openSimplex 3).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : openSimplex 3 → E3)).symm.trans (hG.toOpenPartialHomeomorph G)
  have hsrc : e.source = (openSimplex 3 : Set E3) := by
    simp [e]
  have he : ∀ t : openSimplex 3, e t.1 = G t := fun t => by
    simp [e, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  obtain ⟨τ, hτ, hreg⟩ := exists_homeomorph_regular_source e (hsrc.symm ▸ isBounded_openSimplex)
  rw [hsrc] at hτ hreg
  let F : openSimplex 3 → W.carrier := fun t =>
    BordismPresentation.interiorIncl J W.carrier (e (τ t.1))
  have hF : IsLocalDiffeomorph (𝓡 3) J ∞ F := fun t =>
    IsLocalDiffeomorphAt.comp J W.carrier
      (IsLocalDiffeomorphAt.comp (𝓡 3) (BordismPresentation.InteriorSpace J W.carrier)
        (FactorizationHomology.isLocalDiffeomorph_opens_val (openSimplex 3) t) (hreg _ t.2))
      (BordismPresentation.isLocalDiffeomorph_interiorIncl L _)
  refine ⟨τ, F, hτ, fun t h => ?_, hF, ?_⟩
  · show κ (e (τ t.1)) = _
    rw [show e (τ t.1) = G ⟨_, h⟩ from he ⟨_, h⟩]
    exact hκG _
  · have : PreconnectedSpace (openSimplex 3) :=
      isPreconnected_iff_preconnectedSpace.1 convex_openSimplex.isPreconnected
    obtain ⟨t₀⟩ := ‹Nonempty (openSimplex 3)›
    have hn : (1 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
    rcases Manifold.Orientation.preservesAt_or_neg
        ((Manifold.Orientation.euclidean 3).restrictOpens (openSimplex 3)) o
        ((hF t₀).mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).bijective with
      h | h
    · exact .inl fun t => h.of_isPreconnected_of_isLocalDiffeomorphAt hn isPreconnected_univ
        (fun y _ => hF y) (mem_univ _) (mem_univ t)
    · exact .inr fun t => h.of_isPreconnected_of_isLocalDiffeomorphAt hn isPreconnected_univ
        (fun y _ => hF y) (mem_univ _) (mem_univ t)

/-- A triangulation of a collapsed cobordism without simplices of more than four vertices can be
changed inside its open tetrahedra to one with a positive ordering of every tetrahedron: the
complex is the same and so are the points with weight at three vertices or fewer. -/
theorem exists_smoothing_tetrahedra (T : TriangulationB W.Collapsed)
    (hcard : ∀ a ∈ T.faces, a.card ≤ 4) (o : Manifold.Orientation J W.carrier) :
    ∃ h : T.complex.stdRealization ≃ₜ W.Collapsed,
      (∀ (z : T.complex.stdRealization) (b : Finset (Fin T.numVertices)), b.card ≤ 3 →
        (z : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace b →
          h z = T.toHomeomorph z) ∧
      (TriangulationB.ofHomeomorph T.complex h).IsSmoothlyOrientable o (Quot.mk W.SameSegment)
        3 := by
  classical
  -- every tetrahedron gets an order and a motion of the open simplex
  have key : ∀ a : {a : Finset (Fin T.numVertices) // a ∈ T.complex.faces ∧ a.card = 4},
      ∃ (v : Fin 4 → Fin T.numVertices) (hv : Finset.univ.image v ∈ T.complex.faces)
        (τ : E3 ≃ₜ E3) (F : openSimplex 3 → W.carrier),
        Injective v ∧ Finset.univ.image v = a.1 ∧ EqOn τ id ((openSimplex 3 : Set E3))ᶜ ∧
        (∀ (t : openSimplex 3) (h : τ t.1 ∈ openSimplex 3),
          Quot.mk W.SameSegment (F t) = T.toHomeomorph (simplexPoint T.complex hv ⟨_, h⟩)) ∧
        ((Manifold.Orientation.euclidean 3).restrictOpens (openSimplex 3)).Preserves o F := by
    intro a
    let v : Fin 4 → Fin T.numVertices := a.1.orderEmbOfFin a.2.2
    have hinj : Injective v := (a.1.orderEmbOfFin a.2.2).injective
    have hva : Finset.univ.image v = a.1 := Finset.image_orderEmbOfFin_univ a.1 a.2.2
    have hv : Finset.univ.image v ∈ T.complex.faces := hva.symm ▸ a.2.1
    obtain ⟨τ, F, hτ, hFg, hF, hsign⟩ := exists_regular_lift W
      (g := T.toHomeomorph ∘ simplexPoint T.complex hv)
      (T.toHomeomorph.isOpenEmbedding.comp (isOpenEmbedding_simplexPoint hcard hinj hv)) o
    rcases hsign with hsign | hsign
    · exact ⟨v, hv, τ, F, hinj, hva, hτ, hFg, hsign⟩
    -- otherwise two vertices are exchanged
    let A : openSimplex 3 → openSimplex 3 := fun t => ⟨_, exchange_mem_openSimplex t.2⟩
    let v' : Fin 4 → Fin T.numVertices := v ∘ Equiv.swap (1 : Fin 4) 2
    have hva' : Finset.univ.image v' = a.1 := by
      rw [← hva, ← Finset.image_image]
      exact congrArg _ (Finset.image_univ_equiv _)
    have hA : ContMDiff (𝓡 3) (𝓡 3) ∞ A :=
      Manifold.contMDiff_opens_iff.2 (exchange.contDiff.contMDiff.comp contMDiff_subtype_val)
    have hAo : ((Manifold.Orientation.euclidean 3).restrictOpens (openSimplex 3)).Preserves
        ((-Manifold.Orientation.euclidean 3).restrictOpens (openSimplex 3)) A :=
      Manifold.Orientation.preserves_restrictOpens_of_eq (φ := exchange)
        exchange.contDiff.contMDiff (fun t => euclidean_preserves_neg_exchange _) fun _ => rfl
    refine ⟨v', hva'.symm ▸ a.2.1,
      exchange.toHomeomorph.trans (τ.trans exchange.toHomeomorph), F ∘ A,
      hinj.comp (Equiv.injective _), hva', fun y hy => ?_, fun t ht => ?_, fun t => ?_⟩
    · show exchange (τ (exchange y)) = y
      rw [show τ (exchange y) = exchange y from hτ fun h => hy (by
        simpa only [exchange_exchange, SetLike.mem_coe] using exchange_mem_openSimplex h),
        exchange_exchange]
    · have ht' : τ (exchange t.1) ∈ openSimplex 3 := by
        have := exchange_mem_openSimplex ht
        rwa [show exchange ((exchange.toHomeomorph.trans (τ.trans exchange.toHomeomorph)) t.1) =
          τ (exchange t.1) from exchange_exchange _] at this
      refine (hFg (A t) ht').trans (congrArg T.toHomeomorph (Subtype.ext ?_))
      exact (affinePoint_comp_swap hinj (τ (exchange t.1))).symm
    · have h1 : ((-Manifold.Orientation.euclidean 3).restrictOpens (openSimplex 3)).PreservesAt o F
          (A t) := by
        have h := Manifold.Orientation.PreservesAt.neg_neg (hsign (A t))
        rwa [Manifold.Orientation.neg_neg] at h
      exact h1.comp (hAo t) ((hF (A t)).contMDiffAt.mdifferentiableAt (by simp))
        (hA.mdifferentiable (by simp) t)
  choose v hv τ F hinj hva hτ hF hFo using key
  obtain ⟨Φ, hΦ, hΦt⟩ := exists_homeomorph_openCells hcard v hinj hva τ hτ
  refine ⟨Φ.trans T.toHomeomorph, fun z b hb hzb => congrArg T.toHomeomorph (hΦ z fun a ha => ?_),
    fun s hs => ⟨hcard s hs, fun hs4 => ?_⟩⟩
  · have h : Finset.univ.image (v a) ⊆ b := fun k hk => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
      exact by_contra fun h => (ha j).ne' (hzb.2 _ h)
    have := Finset.card_le_card h
    rw [hva, a.2.2] at this
    omega
  · let a : {a : Finset (Fin T.numVertices) // a ∈ T.complex.faces ∧ a.card = 4} := ⟨s, hs, hs4⟩
    refine ⟨v a, hva a, hinj a, hv a, F a, fun t => ?_, hFo a⟩
    have hτt : τ a t.1 ∈ openSimplex 3 := by
      by_contra h
      have h2 : τ a (τ a t.1) = τ a t.1 := hτ a h
      exact h (by rw [(τ a).injective h2]; exact t.2)
    refine (hF a t hτt).trans (congrArg T.toHomeomorph (Subtype.ext ?_))
    exact (hΦt a (hv a) t).symm

end ShortProofs.TuraevViroExtended
