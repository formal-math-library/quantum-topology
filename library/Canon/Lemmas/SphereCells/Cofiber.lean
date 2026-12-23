import Canon.Lemmas.SphereCells.Spheres

/-!
# Sphere spectra are cofibers of smaller spheres in their cones

Over an infinite-dimensional universe every sphere spectrum `S^q`, `q ∈ ℤ`, is obtained from zero by
attaching the cone of `S^(q-1)`.

* `CoordinateFree.exists_isPushout_sphere`: the sphere spectrum is a pushout of a cone on a sphere.
-/

universe u v w

open CategoryTheory Limits OnePoint Topology Module unitInterval FoundationalLemmas.SphereLSpectrum

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A spectrum that is free on `S⁰` at a level is free on the sphere of the complement at every
larger level. -/
theorem IsFreeAt.of_sphereZero {A : IndexingSet U} {V' V : A} (h : V'.1 ≤ V.1)
    {E : Spectrum.{u, w} A} {ε : ContinuousMap.BasedMap (∞ : Sphere 0) (E.obj.base V')}
    (hE : IsFreeAt E ε) :
    IsFreeAt E (E.obj.adjointStructureMap V' V h (ε.1 (OnePoint.some 0))) where
  hom_ext {Y f g} hfg := by
    have e : f.hom.map V' (ε.1 (OnePoint.some 0)) = g.hom.map V' (ε.1 (OnePoint.some 0)) :=
      (Y.property V' V h).injective <| Subtype.ext <| ContinuousMap.ext fun a =>
        ((f.hom.map_structureMap V' V h _).symm.trans (hfg a)).trans
          (g.hom.map_structureMap V' V h _)
    refine hE.hom_ext fun x => ?_
    induction x using OnePoint.rec with
    | infty => rw [ε.2, f.hom.map_base, g.hom.map_base]
    | coe x => rwa [coe_eq_one]
  exists_hom {Y} φ := by
    obtain ⟨y, hy⟩ := (Y.property V' V h).surjective φ
    have := discreteTopology_sphereZero
    obtain ⟨f, hf⟩ := hE.exists_hom (Y := Y)
      ⟨⟨fun x => x.elim (Y.obj.base V') fun _ => y, continuous_of_discreteTopology⟩, rfl⟩
    refine ⟨f, fun a => (f.hom.map_structureMap V' V h (_, a)).trans ?_⟩
    rw [← hy]
    exact congrArg (fun z => Y.obj.structureMap V' V h (z, a)) (hf (OnePoint.some 0))

/-- The free spectrum on `S^(n+1)` is the cofiber of the free spectrum on `S^n` in its cone. -/
theorem IsFreeAt.exists_cone {A : IndexingSet U} {E E' Z : Spectrum.{u, u} A} {V : A} {n : ℕ}
    {ε : ContinuousMap.BasedMap (∞ : Sphere n) (E.obj.base V)} (hE : IsFreeAt E ε) {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (hW : finrank ℝ W = n + 1)
    {ε' : ContinuousMap.BasedMap (∞ : OnePoint W) (E'.obj.base V)} (hE' : IsFreeAt E' ε')
    (hZ : IsZero Z) : ∃ C : SmashWithSpace.{u, 0, u} E (1 : I), ∀ i : E ⟶ C.spectrum,
      (∀ e, i.hom.map V e = C.unit.map V (e, 0)) →
        ∃ q : C.spectrum ⟶ E', IsPushout (hZ.from_ E) i (hZ.to_ E') q := by
  have : FiniteDimensional ℝ W := .of_finrank_pos (hW ▸ n.succ_pos)
  have : ProperSpace W := FiniteDimensional.proper ℝ W
  obtain ⟨_, _, x₁, κ₁, hκ₁⟩ := exists_isCollapse
    (S := {p : Sphere n × I | p.1 = ∞ ∨ p.2 = 1}) ⟨(∞, 1), .inl rfl⟩
  obtain ⟨_, _, h₁⟩ := exists_isFreeAt V x₁
  obtain ⟨C⟩ := hE.nonempty_smashWithSpace h₁ hκ₁
  obtain ⟨κ, hκ⟩ := exists_isCollapse_interval (Z := EuclideanSpace ℝ (Fin n)) (Z' := W)
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp [hW])).toHomeomorph
  exact ⟨C, fun i hi => hE.exists_isPushout C hi hE' hκ hZ⟩

/-- A finite-dimensional subspace of an infinite-dimensional space lies in one of the next
dimension. -/
theorem exists_level_succ (hU : ¬ FiniteDimensional ℝ U) (V : (IndexingSet.univ : IndexingSet U)) :
    ∃ W : (IndexingSet.univ : IndexingSet U), V.1 ≤ W.1 ∧ finrank ℝ W.1 = finrank ℝ V.1 + 1 := by
  have : FiniteDimensional ℝ V.1 := V.2
  obtain ⟨x, hx⟩ : ∃ x, x ∉ V.1 := by
    by_contra! h
    exact hU (Module.finite_def.2 (by
      rw [← (Submodule.eq_top_iff'.2 h : V.1 = ⊤)]
      exact Module.Finite.iff_fg.1 ‹_›))
  refine ⟨⟨V.1 ⊔ ℝ ∙ x, (inferInstance : FiniteDimensional ℝ ↥(V.1 ⊔ ℝ ∙ x))⟩, le_sup_left, ?_⟩
  have hx0 : x ≠ 0 := fun h => hx (h ▸ V.1.zero_mem)
  have e := Submodule.finrank_sup_add_finrank_inf_eq V.1 (ℝ ∙ x)
  rwa [((Submodule.disjoint_span_singleton' hx0).2 hx).eq_bot, finrank_bot, add_zero,
    finrank_span_singleton hx0] at e

/-- A spectrum that is free on `S⁰` at a level `V` is the cofiber of the sphere
`S^(-(dim V + 1))` in its cone. -/
theorem IsFreeAt.exists_isPushout_sphereZero (hU : ¬ FiniteDimensional ℝ U)
    {V : (IndexingSet.univ : IndexingSet U)}
    {E Z : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
    {ε : ContinuousMap.BasedMap (∞ : Sphere 0) (E.obj.base V)} (hE : IsFreeAt E ε) (hZ : IsZero Z) :
    ∃ (S : IntSphereSpectrum.{u, u} (IndexingSet.univ : IndexingSet U) (.negSucc (finrank ℝ V.1)))
      (C : SmashWithSpace.{u, 0, u} S.spectrum (1 : I)) (c : C.spectrum ⟶ E),
      IsPushout (hZ.from_ _) (Spectrum.basicCell ⟨_, S, C⟩) (hZ.to_ E) c := by
  obtain ⟨W, hVW, hW⟩ := exists_level_succ hU V
  obtain ⟨T, _, hT⟩ := exists_isFreeAt W (∞ : Sphere 0)
  have : FiniteDimensional ℝ W.1 := W.2
  have hd : finrank ℝ ↥(W.1 ⊓ V.1ᗮ) = 0 + 1 := by
    have := Submodule.finrank_add_inf_finrank_orthogonal hVW
    rw [inf_comm]
    omega
  obtain ⟨C, hC⟩ := hT.exists_cone hd (hE.of_sphereZero hVW) hZ
  let S : IntSphereSpectrum.{u, u} (IndexingSet.univ : IndexingSet U) (.negSucc (finrank ℝ V.1)) :=
    ⟨⟨(W, 0), hW⟩, hT.shiftDesuspension⟩
  exact ⟨S, C, hC (Spectrum.basicCell ⟨_, S, C⟩) fun _ => rfl⟩

/-- **Every sphere spectrum `S^q`, `q ∈ ℤ`, is the cofiber of a sphere `S^(q-1)` in its cone.** -/
theorem exists_isPushout_sphere (hU : ¬ FiniteDimensional ℝ U) :
    ∀ {q : ℤ} (S : IntSphereSpectrum.{u, u} (IndexingSet.univ : IndexingSet U) q)
      {Z : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)} (hZ : IsZero Z),
      ∃ (a : Σ q : ℤ, Σ S : IntSphereSpectrum.{u, u} (IndexingSet.univ : IndexingSet U) q,
          SmashWithSpace.{u, 0, u} S.spectrum (1 : I)) (c : a.2.2.spectrum ⟶ S.spectrum),
        a.1 + 1 = q ∧ IsPushout (hZ.from_ _) (Spectrum.basicCell a) (hZ.to_ _) c
  | .ofNat (n + 1), S, Z, hZ => by
    obtain ⟨T, _, hT⟩ := exists_isFreeAt (zeroLevel U) (∞ : Sphere n)
    obtain ⟨C, hC⟩ := hT.exists_cone (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))
      (SuspensionSpectrum.toShiftDesuspension S).isFreeAt hZ
    obtain ⟨c, hc⟩ :=
      hC (Spectrum.basicCell ⟨.ofNat n, hT.shiftDesuspension.toSuspensionSpectrum, C⟩) fun _ => rfl
    exact ⟨⟨.ofNat n, hT.shiftDesuspension.toSuspensionSpectrum, C⟩, c, rfl, hc⟩
  | .ofNat 0, S, Z, hZ => by
    obtain ⟨T, C, c, hc⟩ :=
      (SuspensionSpectrum.toShiftDesuspension S).isFreeAt.exists_isPushout_sphereZero hU hZ
    refine ⟨⟨_, T, C⟩, c, ?_, hc⟩
    change Int.negSucc (finrank ℝ ↥(⊥ : Submodule ℝ U)) + 1 = 0
    rw [finrank_bot]
    rfl
  | .negSucc m, ⟨⟨(V, 0), hV⟩, D⟩, Z, hZ => by
    obtain ⟨T, C, c, hc⟩ := D.isFreeAt.exists_isPushout_sphereZero hU hZ
    refine ⟨⟨_, T, C⟩, c, ?_, hc⟩
    change Int.negSucc (finrank ℝ V.1) + 1 = Int.negSucc m
    rw [show finrank ℝ V.1 = m + 1 from hV]
    rfl
  | .negSucc m, ⟨⟨(V, n + 1), hV⟩, D⟩, Z, hZ => by
    obtain ⟨T, _, hT⟩ := exists_isFreeAt V (∞ : Sphere n)
    obtain ⟨C, hC⟩ := hT.exists_cone (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))
      D.isFreeAt hZ
    let S : IntSphereSpectrum.{u, u} (IndexingSet.univ : IndexingSet U) (.negSucc (m + 1)) :=
      ⟨⟨(V, n), (show finrank ℝ V.1 = m + 1 + (n + 1) from hV).trans (by omega)⟩,
        hT.shiftDesuspension⟩
    obtain ⟨c, hc⟩ := hC (Spectrum.basicCell ⟨_, S, C⟩) fun _ => rfl
    exact ⟨⟨_, S, C⟩, c, rfl, hc⟩

/-- There is a zero spectrum. -/
theorem exists_isZero_spectrum (A : IndexingSet U) : ∃ Z : Spectrum.{u, u} A, IsZero Z := by
  let Z : Spectrum.{u, u} A := ⟨_, Prespectrum.isSpectrum_piObj fun i : PEmpty.{u + 1} => i.elim⟩
  have hZ (V : A) : Subsingleton (Z.obj.space V) :=
    ⟨fun x y => funext fun i : PEmpty.{u + 1} => i.elim⟩
  refine ⟨Z, fun Y => ⟨⟨⟨ObjectProperty.homMk (Prespectrum.constHom _ _)⟩, fun f => ?_⟩⟩,
    fun Y => ⟨⟨⟨ObjectProperty.homMk (Prespectrum.constHom _ _)⟩, fun f => ?_⟩⟩⟩
  · refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
      ContinuousMap.ext fun x => ?_))
    rw [Subsingleton.elim x (Z.obj.base V)]
    exact f.hom.map_base V
  · exact ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x =>
      Subsingleton.elim _ _))

end CoordinateFree
