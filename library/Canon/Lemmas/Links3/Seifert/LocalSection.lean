import Canon.Lemmas.Manifold3.SeifertFibred.PositiveTransition
import Canon.Lemmas.Manifold3.SeifertFibred.TubeSection
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereTubes

/-!
# Sections around the core of a fibred solid torus

A section of a Seifert fibration over the fibres of a positive fibred solid torus other than its
core has an index at the core.  It is `-β` for the integer `β` read on the boundary torus, where the
meridian is `α Q + β H`, `Q` the curve in which the section meets the torus and `H` a fibre.

## Main results

* `Published3.Seifert.hasBoundaryPair_iff_hasIndex`: the index is `-β`.
* `Published3.Seifert.exists_fibredTube_of_hasIndex`: a fibred solid torus in which an index is
  read.
* `Published3.Seifert.exists_hasIndex_sphere`: the indices of a section of a fibration of the
  3-sphere.
-/

namespace Published3.Seifert

open Manifold3 Set Filter Topology Metric
open scoped Manifold
open Jordan (dir)

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- The fibres in a fibred solid torus other than its core, as points of the space of fibres. -/
def fibresOffCore (V : S.FibredTube) : Set (Quotient S.fibres) :=
  S.fibreMk '' range V.toFun \ {S.fibreMk V.centre}

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {s : Quotient S.fibres → M}

variable {V : S.FibredTube}

/-- A section over the fibres of a positive fibred solid torus other than its core has an index at
the core, and it is minus the integer read on the boundary torus. -/
theorem exists_hasBoundaryPair_hasIndex (hV : V.IsPositive o)
    (hsc : ContinuousOn s (fibresOffCore V)) (hs : ∀ b ∈ fibresOffCore V, S.fibreMk (s b) = b) :
    ∃ β, V.HasBoundaryPair (s '' fibresOffCore V) β ∧
      S.HasIndex o s (S.fibreMk V.centre) (-β) := by
  have hne : Nonempty (closedBall (0 : ℂ) 1 × Circle) := ⟨(⟨0, by simp⟩, 1)⟩
  obtain ⟨ψ, hψc, hψ⟩ := V.exists_extension
  obtain ⟨x, y, hxy⟩ := id V.isCoprime
  have hdet : y * (V.α : ℤ) - -x * V.p = 1 := by linear_combination hxy
  let J : ℂ → Quotient S.fibres := fun v => S.fibreMk (ψ (tubeSectionPoint V.α y (-x) v))
  -- a point of the tube over `v`
  have hpt : ∀ v ∈ closedBall (0 : ℂ) 1 \ {0}, ∃ z : closedBall (0 : ℂ) 1 × Circle,
      J v = S.fibreMk (V.toFun z) ∧ tubeProj V.p V.α ((z.1 : ℂ), z.2) = v := by
    intro v hv
    have e := tubeProj_tubeSectionPoint (p := V.p) V.α_pos.ne' hdet hv.2
    have hn : ‖(tubeSectionPoint V.α y (-x) v).1‖ ≤ 1 := by
      refine le_of_pow_le_pow_left₀ V.α_pos.ne' zero_le_one ?_
      rw [one_pow, ← norm_tubeProj (p := V.p), e]
      exact mem_closedBall_zero_iff.1 hv.1
    exact ⟨(⟨_, mem_closedBall_zero_iff.2 hn⟩, _),
      congrArg S.fibreMk (hψ (⟨_, mem_closedBall_zero_iff.2 hn⟩, _)), e⟩
  have hJF : MapsTo J (closedBall (0 : ℂ) 1 \ {0}) (fibresOffCore V) := fun v hv => by
    obtain ⟨z, hz, hzv⟩ := hpt v hv
    refine ⟨⟨V.toFun z, mem_range_self z, hz.symm⟩, fun hJ => hv.2 ?_⟩
    have hrel := S.fibreMk_eq_iff.1 (hz.symm.trans hJ)
    exact hzv.symm.trans (((V.rel_toFun_iff_tubeProj z _).1 hrel).trans V.tubeProj_centre)
  -- the section in the coordinates of the tube
  let L : ℂ → closedBall (0 : ℂ) 1 × Circle := fun v => Function.invFun V.toFun (s (J v))
  have hL : ∀ v ∈ closedBall (0 : ℂ) 1 \ {0}, V.toFun (L v) = s (J v) ∧
      tubeProj V.p V.α (((L v).1 : ℂ), (L v).2) = v := fun v hv => by
    obtain ⟨z, hz, hzv⟩ := hpt v hv
    have hrel : S.fibres (V.toFun z) (s (J v)) :=
      S.fibreMk_eq_iff.1 (hz.symm.trans (hs _ (hJF hv)).symm)
    have e : V.toFun (L v) = s (J v) :=
      Function.invFun_eq (V.mem_range_of_rel _ _ hrel (mem_range_self _))
    rw [← e] at hrel
    exact ⟨e, ((V.rel_toFun_iff_tubeProj _ _).1 hrel).symm.trans hzv⟩
  have hLc : ContinuousOn L (closedBall 0 1 \ {0}) := by
    rw [V.isClosedEmbedding.isInducing.continuousOn_iff]
    refine (hsc.comp ((S.continuous_fibreMk.comp hψc).comp_continuousOn
      (continuousOn_tubeSectionPoint.mono fun v hv => hv.2)) hJF).congr fun v hv => (hL v hv).1
  let G : ℂ → ℂ × Circle := fun v => (((L v).1 : ℂ), (L v).2)
  have hGc : ContinuousOn G (closedBall 0 1 \ {0}) :=
    (continuous_subtype_val.comp_continuousOn hLc.fst).prodMk hLc.snd
  have hsph : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 \ {0} := fun u =>
    ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe u).le, Circle.coe_ne_zero u⟩
  have hG1 : ∀ u : Circle, ‖(G u).1‖ = 1 := fun u => by
    refine (pow_left_inj₀ (norm_nonneg _) zero_le_one V.α_pos.ne').1 ?_
    rw [← norm_tubeProj (p := V.p), (hL u (hsph u)).2, Circle.norm_coe, one_pow]
  have hne0 : ∀ u : Circle, (G u).1 ≠ 0 := fun u => norm_ne_zero_iff.1 (by simp [hG1 u])
  have hGu : Continuous fun u : Circle => G u :=
    hGc.comp_continuous continuous_subtype_val hsph
  let γ₁ : C(Circle, Circle) :=
    ⟨fun u => dir (G u).1, Jordan.continuousOn_dir.comp_continuous hGu.fst hne0⟩
  let γ₂ : C(Circle, Circle) := ⟨fun u => (G u).2, hGu.snd⟩
  have hdir : ∀ u : Circle, ((γ₁ u : Circle) : ℂ) = (G u).1 := fun u => by
    have h := Jordan.norm_mul_dir (hne0 u)
    rwa [hG1, Complex.ofReal_one, one_mul] at h
  have hbp : ∀ u : Circle, V.boundaryPoint (γ₁ u, γ₂ u) = s (J u) := fun u => by
    rw [← (hL u (hsph u)).1]
    exact congrArg V.toFun (Prod.ext (Subtype.ext (hdir u)) rfl)
  have hid : ∀ u : Circle, γ₁ u ^ (V.α : ℤ) * γ₂ u ^ (-V.p) = u := fun u => by
    refine Circle.coe_injective ?_
    rw [Circle.coe_mul, zpow_natCast, Circle.coe_pow, hdir]
    exact (hL u (hsph u)).2
  have hdeg : (V.α : ℤ) * Circle.degree γ₁ + -V.p * Circle.degree γ₂ = 1 := by
    rw [← Circle.degree_zpow_mul_zpow, ← Circle.degree_id]
    congr 1
    ext1 u
    exact hid u
  have hwind : Circle.winding (fun v => (G v).2) 0 1 = Circle.degree γ₂ := by
    rw [Circle.winding_eq_degree zero_le_one (hGc.snd.mono fun v hv =>
      ⟨sphere_subset_closedBall hv, ne_of_mem_sphere hv one_ne_zero⟩)]
    congr 1
    ext1 z
    simp [γ₂]
  refine ⟨-Circle.degree γ₂, ⟨γ₁.prodMk γ₂, Circle.degree γ₁, Circle.degree γ₂,
    fun u u' h => ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 h
    simp only [ContinuousMap.prod_eval] at e₁ e₂
    rw [← hid u, e₁, e₂, hid u']
  · refine subset_antisymm (range_subset_iff.2 fun u => ⟨?_, mem_range_self _⟩) ?_
    · rw [ContinuousMap.prod_eval, hbp]
      exact mem_image_of_mem s (hJF (hsph u))
    · rintro _ ⟨⟨k, hk, hky⟩, b, rfl⟩
      refine ⟨b.1 ^ (V.α : ℤ) * b.2 ^ (-V.p), ?_⟩
      obtain ⟨z, hz, hzv⟩ := hpt _ (hsph (b.1 ^ (V.α : ℤ) * b.2 ^ (-V.p)))
      simp only [ContinuousMap.prod_eval]
      rw [hbp, hz, ← hky]
      rw [← hs k hk, hky]
      refine congrArg s (S.fibreMk_eq_iff.2 ((V.rel_toFun_iff_tubeProj z _).2 ?_))
      rw [hzv, Circle.coe_mul, zpow_natCast, Circle.coe_pow]
      rfl
  · exact (Circle.homotopic_of_degree_eq (g := ⟨fun t => t ^ Circle.degree γ₁, continuous_zpow _⟩)
      (Circle.degree_zpow _).symm).prodMk (Circle.homotopic_of_degree_eq
        (g := ⟨fun t => t ^ Circle.degree γ₂, continuous_zpow _⟩) (Circle.degree_zpow _).symm)
  · linear_combination hdeg
  · linear_combination hdeg
  · ring
  · rw [neg_neg, ← hwind]
    refine V.hasIndex_of_curve hV hψ hGc (fun v hv => (hL v hv).2) fun v hv => ?_
    have e : ψ (G v) = s (J v) := (hψ (L v)).trans (hL v hv).1
    rw [e]
    exact congrArg s (hs _ (hJF hv))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- Over a fibre of the boundary torus lies exactly one point of the image of a section. -/
theorem existsUnique_boundaryPoint (hs : ∀ b ∈ fibresOffCore V, S.fibreMk (s b) = b)
    (x : Circle × Circle) :
    ∃! y, y ∈ s '' fibresOffCore V ∧ S.fibres (V.boundaryPoint x) y := by
  have hx : S.fibreMk (V.boundaryPoint x) ∈ fibresOffCore V :=
    ⟨mem_image_of_mem _ (mem_range_self _), fun h => by
      have h' := ((V.rel_toFun_iff_tubeProj _ _).1 (S.fibreMk_eq_iff.1 h)).trans V.tubeProj_centre
      rw [tubeProj_eq_zero_iff V.α_pos.ne'] at h'
      exact Circle.coe_ne_zero x.1 h'⟩
  refine ⟨_, ⟨mem_image_of_mem s hx, S.fibreMk_eq_iff.1 (hs _ hx).symm⟩, ?_⟩
  rintro _ ⟨⟨b, hb, rfl⟩, hrel⟩
  rw [S.fibreMk_eq_iff.2 hrel, hs b hb]

/-- **The integer read on the boundary torus of a positive fibred solid torus is minus the index**
of the section at the core. -/
theorem hasBoundaryPair_iff_hasIndex (hV : V.IsPositive o) (hsc : ContinuousOn s (fibresOffCore V))
    (hs : ∀ b ∈ fibresOffCore V, S.fibreMk (s b) = b) {β : ℤ} :
    V.HasBoundaryPair (s '' fibresOffCore V) β ↔ S.HasIndex o s (S.fibreMk V.centre) (-β) := by
  obtain ⟨β₀, h₀, h₀'⟩ := exists_hasBoundaryPair_hasIndex hV hsc hs
  refine ⟨fun h => ?_, fun h => by rwa [neg_injective (h.unique h₀')]⟩
  have huniq := existsUnique_boundaryPoint (V := V) hs
  obtain ⟨γ, hγ, hγu, hγs⟩ := V.exists_curve_of_hasBoundaryPair h huniq
  obtain ⟨γ₀, hγ₀, hγ₀u, hγ₀s⟩ := V.exists_curve_of_hasBoundaryPair h₀ huniq
  have hγγ : γ = γ₀ := ContinuousMap.ext fun u => by
    have hrel : S.fibres (V.boundaryPoint (γ u)) (V.boundaryPoint (γ₀ u)) := by
      refine (V.rel_toFun_iff_tubeProj _ _).2 ?_
      have hcoe : ∀ x : Circle × Circle, tubeProj V.p V.α ((x.1 : ℂ), x.2) =
          ((x.1 ^ (V.α : ℤ) * x.2 ^ (-V.p) : Circle) : ℂ) := fun x => by
        simp [tubeProj, zpow_natCast]
      rw [hcoe, hcoe, hγu, hγ₀u]
    have e := (huniq (γ u)).unique ⟨hγs u, S.fibres.refl _⟩ ⟨hγ₀s u, hrel⟩
    obtain ⟨e', e''⟩ := Prod.ext_iff.1 (V.isClosedEmbedding.injective e)
    exact Prod.ext (Circle.coe_injective (congrArg Subtype.val e' :)) e''
  rw [← hγ, hγγ, hγ₀]
  exact h₀'

/-- An index is read in some positive fibred solid torus. -/
theorem exists_fibredTube_of_hasIndex {b : Quotient S.fibres} {d : ℤ} (h : S.HasIndex o s b d) :
    ∃ V : S.FibredTube, V.IsPositive o ∧ S.fibreMk V.centre = b ∧
      ContinuousOn s (fibresOffCore V) ∧ (∀ b ∈ fibresOffCore V, S.fibreMk (s b) = b) ∧
      V.HasBoundaryPair (s '' fibresOffCore V) (-d) := by
  have := S.t2Space
  obtain ⟨p, q, φ, j, δ, c, hT, hpos, rfl, hδ, hc, hcs, hd⟩ := id h
  have hr : 0 < min δ 1 := lt_min hδ one_pos
  let V := hT.isTube.toFibredTube hr
  have hV : V.IsPositive o := (hT.isTube.isPositive_toFibredTube_iff hr).2 hpos
  have hVj : ∀ x, S.fibreMk (V.toFun x) = j (tubeProj p q ((min δ 1 : ℝ) * x.1, x.2)) := fun x =>
    (hT.fibreMk_eq _).symm
  have hV0 : S.fibreMk V.centre = j 0 := by
    refine (hVj _).trans (congrArg j ((tubeProj_eq_zero_iff hT.isTube.ne_zero).2 (mul_zero _)))
  have hsub : fibresOffCore V ⊆ j '' (closedBall 0 δ \ {0}) := by
    rintro _ ⟨⟨_, ⟨x, rfl⟩, rfl⟩, hx⟩
    rw [hVj]
    refine mem_image_of_mem j ⟨mem_closedBall_zero_iff.2 ?_, fun h0 => hx ?_⟩
    · have hx1 : ‖((min δ 1 : ℝ) : ℂ) * x.1‖ ≤ min δ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 x.1.2)
      rw [norm_tubeProj]
      exact ((pow_le_pow_left₀ (norm_nonneg _) hx1 q).trans
        (pow_le_of_le_one hr.le (min_le_right _ _) hT.isTube.ne_zero)).trans (min_le_left _ _)
    · rw [mem_singleton_iff, hVj, mem_singleton_iff.1 h0, hV0]
  have hs : ∀ b ∈ fibresOffCore V, S.fibreMk (s b) = b := fun b hb => by
    obtain ⟨v, hv, rfl⟩ := hsub hb
    rw [← (hcs v hv).2, ← hT.fibreMk_eq, (hcs v hv).1]
  have hsc : ContinuousOn s (fibresOffCore V) := by
    refine ContinuousOn.mono ?_ hsub
    let e := hT.isOpenEmbedding.toOpenPartialHomeomorph j
    have he : ∀ v, e.symm (j v) = v := fun v =>
      hT.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
    refine ((hT.isTube.isOpenEmbedding.continuous.comp_continuousOn hc).comp
      (e.continuousOn_symm.mono ?_) ?_).congr ?_
    · rintro _ ⟨v, -, rfl⟩
      simp [e]
    · rintro _ ⟨v, hv, rfl⟩
      rwa [he]
    · rintro _ ⟨v, hv, rfl⟩
      simp only [Function.comp_apply, he, (hcs v hv).2]
  exact ⟨V, hV, hV0, hsc, hs,
    (hasBoundaryPair_iff_hasIndex hV hsc hs).2 (hV0 ▸ (neg_neg d).symm ▸ h)⟩

/-- In the fibration of the 3-sphere by the orbits of `θ • (u, v) = (θ u, θ² v)` some section has
the index `1` at a regular fibre, the index `-1` at the exceptional fibre and no other singular
points. -/
theorem exists_hasIndex_sphere :
    ∃ s, SphereOneTwo.fibration.IsSectionOn univ
        (range fun i => SphereOneTwo.fibration.fibreMk (SphereOneTwo.tubes i).centre) s ∧
      SphereOneTwo.fibration.HasIndex (Manifold.sphereOrientation 3) s
        (SphereOneTwo.fibration.fibreMk (SphereOneTwo.tubes 0).centre) 1 ∧
      SphereOneTwo.fibration.HasIndex (Manifold.sphereOrientation 3) s
        (SphereOneTwo.fibration.fibreMk (SphereOneTwo.tubes 1).centre) (-1) := by
  obtain ⟨s, hs, hd⟩ := SeifertFibration.exists_isSectionOn_of_isSectionOff
    (o := Manifold.sphereOrientation 3) SphereOneTwo.tubes_isTubeSystem.1.1 (β := ![-1, 1])
    (Fin.forall_fin_two.2 ⟨SphereOneTwo.isPositive_regular, SphereOneTwo.isPositive_singular.1⟩)
    SphereOneTwo.tubes_isTubeSystem.2 (Fin.forall_fin_two.2 SphereOneTwo.boundaryPair_values)
  exact ⟨s, hs, hd 0, hd 1⟩

end Published3.Seifert
