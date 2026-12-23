import Canon.Lemmas.SphereCells.Spheres

/-!
# Spheres at different levels

A spectrum that is free on a sphere at a level is free on a sphere at every larger level: the
dimension of the sphere grows by that of the complement. So the free spectra on `S^k` at a level of
dimension `d` depend, up to isomorphism, on `k - d` alone.

## Main results

* `CoordinateFree.IsFreeAt.exists_of_le`: a free spectrum on a sphere is free on a sphere at every
  larger level.
* `CoordinateFree.IsFreeAt.exists_bijective_eval`: a free spectrum on the sphere of a complement
  corepresents the space at the smaller level.
* `CoordinateFree.IsFreeAt.nonempty_iso_of_finrank_eq`: free spectra on spheres with the same
  difference of dimensions are isomorphic.
-/

universe u w

open CategoryTheory OnePoint Topology Module

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- Free spectra on a based space at a level are isomorphic. -/
theorem IsFreeAt.nonempty_iso {V : A} {X : Type*} [TopologicalSpace X] {x₀ : X}
    {E E' : Spectrum.{u, w} A} {ε : ContinuousMap.BasedMap x₀ (E.obj.base V)}
    {ε' : ContinuousMap.BasedMap x₀ (E'.obj.base V)} (hE : IsFreeAt E ε) (hE' : IsFreeAt E' ε') :
    Nonempty (E ≅ E') := by
  obtain ⟨f, hf⟩ := hE.exists_hom ε'
  obtain ⟨g, hg⟩ := hE'.exists_hom ε
  exact ⟨⟨f, g, hE.hom_ext fun x => (congrArg (g.hom.map V) (hf x)).trans (hg x),
    hE'.hom_ext fun x => (congrArg (f.hom.map V) (hg x)).trans (hf x)⟩⟩

/-- The dimension of the complement of a level in a larger one. -/
theorem finrank_complement {V W : A} (h : V.1 ≤ W.1) :
    finrank ℝ ↥(W.1 ⊓ V.1ᗮ) + finrank ℝ V.1 = finrank ℝ W.1 := by
  have := A.finiteDimensional_of_mem W.1 W.2
  rw [add_comm, inf_comm]
  exact Submodule.finrank_add_inf_finrank_orthogonal h

/-- The sphere of a sum of vector spaces is the quotient of the product of the two spheres by their
wedge. -/
theorem exists_isCollapse_sphere {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] {k m : ℕ} (hm : m = k + finrank ℝ B) :
    ∃ κ : C(Sphere k × OnePoint B, Sphere m), IsCollapse κ {p | p.1 = ∞ ∨ p.2 = ∞} ∞ := by
  have : ProperSpace B := FiniteDimensional.proper ℝ B
  let θ : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin k) × B :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hm])
  have hj : IsOpenEmbedding (Prod.map ((↑) : EuclideanSpace ℝ (Fin k) → Sphere k)
      ((↑) : B → OnePoint B) ∘ θ) :=
    (isOpenEmbedding_coe.prodMap isOpenEmbedding_coe).comp θ.toHomeomorph.isOpenEmbedding
  have e : (Set.range (Prod.map ((↑) : EuclideanSpace ℝ (Fin k) → Sphere k)
      ((↑) : B → OnePoint B) ∘ θ))ᶜ = {p | p.1 = ∞ ∨ p.2 = ∞} := by
    rw [θ.surjective.range_comp, Set.range_prodMap]
    ext ⟨x, b⟩
    rw [Set.mem_compl_iff, Set.mem_prod, not_and_or, notMem_range_coe_iff, notMem_range_coe_iff]
    rfl
  obtain ⟨κ, hκ⟩ := exists_isCollapse_of_isOpenEmbedding hj (e ▸ ⟨(∞, ∞), .inl rfl⟩)
  exact ⟨κ, e ▸ hκ⟩

/-- A spectrum that is free on a sphere at a level is free on a sphere at every larger level. -/
theorem IsFreeAt.exists_of_le {V W : A} (h : V.1 ≤ W.1) {k m : ℕ}
    (hm : m + finrank ℝ V.1 = k + finrank ℝ W.1) {E : Spectrum.{u, w} A}
    {ε : ContinuousMap.BasedMap (∞ : Sphere k) (E.obj.base V)} (hE : IsFreeAt E ε) :
    ∃ ε' : ContinuousMap.BasedMap (∞ : Sphere m) (E.obj.base W), IsFreeAt E ε' := by
  have := A.finiteDimensional_of_mem W.1 W.2
  have : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) := Submodule.finiteDimensional_inf_left W.1 V.1ᗮ
  obtain ⟨κ, hκ⟩ := exists_isCollapse_sphere (B := ↥(W.1 ⊓ V.1ᗮ)) (k := k) (m := m)
    (by have := finrank_complement h; omega)
  obtain ⟨ε', hε'⟩ := hκ.exists_lift (z₀ := E.obj.base W)
    ((E.obj.structureMap V W h).comp (ε.1.prodMap (.id _))) <| by
      rintro ⟨x, a⟩ (rfl | rfl)
      · exact (congrArg (fun y => E.obj.structureMap V W h (y, a)) ε.2).trans
          (E.obj.structureMap_base V W h a)
      · exact E.obj.structureMap_infty V W h _
  have key {Y : Spectrum.{u, w} A} (f : E ⟶ Y) (x : Sphere k) (a : OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
      f.hom.map W (ε'.1 (κ (x, a))) = Y.obj.structureMap V W h (f.hom.map V (ε.1 x), a) :=
    (congrArg (f.hom.map W) (hε' (x, a))).trans (f.hom.map_structureMap V W h _)
  refine ⟨ε', fun {Y f g} hfg => hE.hom_ext fun x => (Y.property V W h).injective
    (Subtype.ext (ContinuousMap.ext fun a => ?_)), fun {Y} φ => ?_⟩
  · exact (key f x a).symm.trans ((hfg _).trans (key g x a))
  · let e := (Y.property V W h).homeomorph
    let ψ : C(Sphere k, ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (Y.obj.base W)) :=
      ⟨fun x => ⟨(φ.1.comp κ).curry x,
        (congrArg φ.1 ((hκ.map_eq_iff (x, ∞)).2 (.inr rfl))).trans φ.2⟩,
        (φ.1.comp κ).curry.continuous.subtype_mk _⟩
    have hψ (x : Sphere k) (a : OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
        Y.obj.structureMap V W h (e.symm (ψ x), a) = φ.1 (κ (x, a)) :=
      congrArg (fun l : ContinuousMap.BasedMap _ (Y.obj.base W) => l.1 a)
        (e.apply_symm_apply (ψ x))
    have hb : e.symm (ψ ∞) = Y.obj.base V := by
      refine (e.symm_apply_eq).2 (Subtype.ext (ContinuousMap.ext fun a => ?_))
      exact ((congrArg φ.1 ((hκ.map_eq_iff (∞, a)).2 (.inl rfl))).trans φ.2).trans
        (Y.obj.structureMap_base V W h a).symm
    obtain ⟨f, hf⟩ := hE.exists_hom (Y := Y) ⟨(⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp ψ, hb⟩
    refine ⟨f, fun y => ?_⟩
    obtain ⟨⟨x, a⟩, rfl⟩ := hκ.isQuotientMap.surjective y
    exact (key f x a).trans ((congrArg (fun y => Y.obj.structureMap V W h (y, a)) (hf x)).trans
      (hψ x a))

/-- A spectrum that is free at a level on the sphere of the complement of a smaller level `V`
corepresents the space at `V`. -/
theorem IsFreeAt.exists_bijective_eval {V W : A} (h : V.1 ≤ W.1) {m : ℕ}
    (hm : m + finrank ℝ V.1 = finrank ℝ W.1) {E : Spectrum.{u, w} A}
    {ε : ContinuousMap.BasedMap (∞ : Sphere m) (E.obj.base W)} (hE : IsFreeAt E ε) :
    ∃ x : E.obj.space V, ∀ Y : Spectrum.{u, w} A,
      Function.Bijective fun f : E ⟶ Y => f.hom.map V x := by
  have := A.finiteDimensional_of_mem W.1 W.2
  have : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) := Submodule.finiteDimensional_inf_left W.1 V.1ᗮ
  let θ : OnePoint ↥(W.1 ⊓ V.1ᗮ) ≃ₜ Sphere m :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by
      have := finrank_complement h
      simp only [finrank_euclideanSpace_fin]
      omega)).toHomeomorph.onePointCongr
  obtain ⟨x, hx⟩ := (E.property V W h).surjective ⟨ε.1.comp θ, ε.2⟩
  have key {Y : Spectrum.{u, w} A} (f : E ⟶ Y) (a : OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
      Y.obj.structureMap V W h (f.hom.map V x, a) = f.hom.map W (ε.1 (θ a)) :=
    (f.hom.map_structureMap V W h (x, a)).symm.trans (congrArg
      (fun l : ContinuousMap.BasedMap _ (E.obj.base W) => f.hom.map W (l.1 a)) hx)
  refine ⟨x, fun Y => ⟨fun f g hfg => hE.hom_ext fun y => ?_, fun y => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := θ.surjective y
    exact (key f a).symm.trans ((congrArg (fun y => Y.obj.structureMap V W h (y, a)) hfg).trans
      (key g a))
  · let l := Y.obj.adjointStructureMap V W h y
    obtain ⟨f, hf⟩ := hE.exists_hom (Y := Y) ⟨l.1.comp θ.symm, l.2⟩
    refine ⟨f, (Y.property V W h).injective (Subtype.ext (ContinuousMap.ext fun a => ?_))⟩
    exact (key f a).trans ((hf _).trans (congrArg l.1 (θ.symm_apply_apply a)))

/-- Free spectra on spheres are isomorphic when the dimensions of the spheres differ from those of
the levels by the same amount. -/
theorem IsFreeAt.nonempty_iso_of_finrank_eq {V V' : A} {k k' : ℕ}
    (hk : k + finrank ℝ V'.1 = k' + finrank ℝ V.1) {E E' : Spectrum.{u, w} A}
    {ε : ContinuousMap.BasedMap (∞ : Sphere k) (E.obj.base V)}
    {ε' : ContinuousMap.BasedMap (∞ : Sphere k') (E'.obj.base V')} (hE : IsFreeAt E ε)
    (hE' : IsFreeAt E' ε') : Nonempty (E ≅ E') := by
  have := A.finiteDimensional_of_mem V.1 V.2
  have := A.finiteDimensional_of_mem V'.1 V'.2
  obtain ⟨W, hW, hle⟩ := A.exists_le (V.1 ⊔ V'.1) inferInstance
  have := A.finiteDimensional_of_mem W hW
  have h : V.1 ≤ W := le_sup_left.trans hle
  have h' : V'.1 ≤ W := le_sup_right.trans hle
  have hd := Submodule.finrank_mono h
  have hd' := Submodule.finrank_mono h'
  obtain ⟨_, h₁⟩ := hE.exists_of_le (W := ⟨W, hW⟩) (m := k + finrank ℝ W - finrank ℝ V.1) h
    (by simp only; omega)
  obtain ⟨_, h₂⟩ := hE'.exists_of_le (W := ⟨W, hW⟩) (m := k + finrank ℝ W - finrank ℝ V.1) h'
    (by simp only; omega)
  exact h₁.nonempty_iso h₂

end CoordinateFree
