/-
Changes of the analytic choices on diagrams of genus zero, over the integers.
-/
import Canon.HeegaardFloer.ContactClass
import Canon.Lemmas.FloerApplications.ContactIndependence.PointStrips
import Canon.Lemmas.FloerApplications.ContactIndependence.ScalarMaps
import Canon.Lemmas.StatementNotions.SignedPerturbation.SmallDeformation
import Canon.Lemmas.StatementNotions.StepMap.PointDiagram

/-!
# Changes of the analytic choices in genus zero

On a diagram of genus zero every family counts one strip, with the sign one.  So the maps of a
change of the analytic choices carry the class of a generator to the class of a generator, and the
negative of such a map is none.

## Main results

* `StatementNotions.isSignedStripCount_iff`: signed counts of strips as induced maps.
* `StatementNotions.signedStripCount_of_eq_zero`: the count of strips.
* `StatementNotions.exists_isClassAt_of_isSignedPerturbation`: generators go to generators.
* `StatementNotions.not_isClassAt_neg`: the class of a generator is not the negative of one.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace StatementNotions

section Algebra

variable {G G' : Type*} {L : Set ℤ} {c : G → G → ℤ → ℤ}

/-- Coefficients that live at level difference zero carry a generator to the generator. -/
theorem levelMap_single_of_subsingleton [Subsingleton G'] {k : G → G' → ℤ → ℤ} (x : G) (y : G')
    (hk : ∀ n, k x y n = if n = 0 then 1 else 0) (j : L) :
    levelMap k L (Finsupp.single (x, j) 1) = Finsupp.single (y, j) 1 := by
  rw [levelMap, Finsupp.linearCombination_single, one_smul, finsum_eq_single _ (y, j)]
  · simp [hk]
  · rintro ⟨y', i⟩ hne
    obtain rfl := Subsingleton.elim y' y
    rw [Finsupp.single_eq_zero, hk, if_neg]
    exact fun h => hne (Prod.ext rfl (Subtype.ext (sub_eq_zero.1 h).symm))

/-- Where the differential is zero, cycles with one class are equal. -/
theorem eq_of_mk_eq (hd : levelDifferential c L = 0) {v w : G × L →₀ ℤ}
    {hv : Module.AEval'.of (lowerLevel ℤ G L) v ∈
      stableCycles (lowerLevel ℤ G L) (levelDifferential c L)}
    {hw : Module.AEval'.of (lowerLevel ℤ G L) w ∈
      stableCycles (lowerLevel ℤ G L) (levelDifferential c L)}
    (h : (Submodule.Quotient.mk ⟨_, hv⟩ : levelHomology c L) = Submodule.Quotient.mk ⟨_, hw⟩) :
    v = w := by
  have e := (Submodule.Quotient.eq _).1 h
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
    AddSubgroupClass.coe_sub] at e
  erw [hd] at e
  simpa only [LinearMap.range_zero, Submodule.bot_coe, image_singleton, map_zero,
    Submodule.span_singleton_eq_bot.2, Submodule.mem_bot, sub_eq_zero,
    EmbeddingLike.apply_eq_iff_eq] using e

/-- Where the differential is zero and there is a generator, an injective map of homology that is
induced by one of chains has a generator in its range. -/
theorem nonempty_of_inducesOnHomology {c' : G' → G' → ℤ → ℤ} (hd : levelDifferential c L = 0)
    {f : (G × L →₀ ℤ) →ₗ[ℤ] (G' × L →₀ ℤ)} {m : levelHomology c L →ₗ[ℤ[X]] levelHomology c' L}
    (hm : Function.Injective m) (h : InducesOnHomology f m) (p : G × L) : Nonempty G' := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  obtain ⟨h1, e1⟩ := h.2.2 (Finsupp.single p 1) fun P => LinearMap.congr_fun hd _
  obtain ⟨h2, e2⟩ := h.2.2 0 fun P => LinearMap.congr_fun hd _
  have e := eq_of_mk_eq hd (hm (e1.trans ((congrArg Submodule.Quotient.mk (Subtype.ext
    (congrArg (Module.AEval'.of (lowerLevel ℤ G' L))
      (Subsingleton.elim (f (Finsupp.single p 1)) (f 0))))).trans e2.symm)))
  exact one_ne_zero (Finsupp.single_eq_zero.1 e)

/-- Where the differential is zero, the class of a generator is not the negative of itself. -/
theorem not_isGeneratorClass_neg (hd : levelDifferential c Flavour.hat.levels = 0) {x : G}
    {v : levelHomology c Flavour.hat.levels} (hx : IsGeneratorClass x v) :
    ¬ IsGeneratorClass x (-v) := by
  rintro ⟨hy, h⟩
  obtain ⟨hx, rfl⟩ := hx
  have hn : Module.AEval'.of (lowerLevel ℤ G Flavour.hat.levels)
      (-Finsupp.single (x, ⟨0, rfl⟩) 1) ∈ stableCycles (lowerLevel ℤ G Flavour.hat.levels)
        (levelDifferential c Flavour.hat.levels) := by
    rw [map_neg]
    exact neg_mem hx
  have e := eq_of_mk_eq hd (hw := hn) (h.trans ((Submodule.Quotient.mk_neg _).symm.trans
    (congrArg _ (Subtype.ext (map_neg _ _).symm))))
  simpa using DFunLike.congr_fun e (x, ⟨0, rfl⟩)

end Algebra

/-- On the symmetric product of no points a family counts one strip, with the sign one. -/
theorem signedStripCount_of_eq_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (hd : d = 0) (a b : Fin d → Set S) (z : S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJ : J ∈ 𝒥)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (T : ℝ)
    (x y : ↥(torus a ∩ torus b)) (n : ℤ) :
    signedStripCount z o J K T x y n = if n = 0 then 1 else 0 := by
  subst hd
  exact PointStrips.signedStripCount_point a b z o hJ K T x y n

/-- Without circles the differential over the integers is zero. -/
theorem differential_eq_zero_of_eq_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (hd : d = 0) (a b : Fin d → Set S) (z : S)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (w : ∀ x y : ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b),
      WhitneyClass (torus.model SymmetricProductSpace.mk a) (torus.model SymmetricProductSpace.mk b)
        (x : SymmetricProductSpace S d) y →
        Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → ℤ) (L : Set ℤ)
    (G : Set ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b)) :
    AnalyticDiagram.integralHomology.differential SymmetricProductSpace.mk a b z J w L G = 0 := by
  subst hd
  refine Finsupp.lhom_ext fun p t => ?_
  simp [AnalyticDiagram.integralHomology.differential, levelDifferential, ScalarMaps.count_eq_zero]

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The signed counts of strips are the maps induced by the coefficients of regular families. -/
theorem isSignedStripCount_iff {f : Flavour} {D : AnalyticDiagram X.orientation}
    {o : D.Orientations} {J J' : D.StructurePath}
    {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o J' f (D.spinGenerators s)}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)} :
    IsSignedStripCount o J J' m U ↔
      ∃ (T : ℝ) (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct),
        IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J'
          T K ∧ IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K ∧
        InducesOnHomology (levelMap (fun x y : D.spinGenerators s =>
          signedStripCount D.basepoint o J K T x.1 y.1) f.levels) m :=
  Iff.rfl

/-- The coefficients of the differential over the integers at the vertex `n`. -/
abbrev vertexCount (n : FloerVertex X .hat s) (o : n.diagram.Orientations) :
    n.diagram.spinGenerators s → n.diagram.spinGenerators s → ℤ → ℤ := fun x y =>
  AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ n.diagram.lower)
    (range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1 y.1
    (CoherentOrientation.diskSign o n.path)

/-- The element `v` of the group over the integers at the vertex `n` is the class of `x`. -/
abbrev IsClassAt (n : FloerVertex X .hat s) (o : n.diagram.Orientations)
    (x : n.diagram.spinGenerators s) (v : integralGroup n o) : Prop :=
  IsGeneratorClass (c := vertexCount n o) x v

theorem levelDifferential_vertexCount (n : FloerVertex X .hat s) (o : n.diagram.Orientations)
    (h0 : n.diagram.genus = 0) : levelDifferential (vertexCount n o) Flavour.hat.levels = 0 :=
  differential_eq_zero_of_eq_zero (by omega) _ _ _ _
    (fun _ _ φ O => CoherentOrientation.diskSign o n.path φ O) _ (n.diagram.spinGenerators s)

variable {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}

/-- In genus zero the class of a generator is not the negative of one. -/
theorem not_isClassAt_neg (h0 : n.diagram.genus = 0) {x y : n.diagram.spinGenerators s}
    {v : integralGroup n o} (hx : IsClassAt n o x v) : ¬ IsClassAt n o y (-v) := by
  have := subsingleton_spinGenerators (s := s) h0
  obtain rfl := Subsingleton.elim x y
  exact not_isGeneratorClass_neg (levelDifferential_vertexCount n o h0) hx

/-- In genus zero every generator has a class. -/
theorem exists_isClassAt (h0 : n.diagram.genus = 0) (x : n.diagram.spinGenerators s) :
    ∃ v, IsClassAt n o x v :=
  ⟨_, fun _ => LinearMap.congr_fun (levelDifferential_vertexCount n o h0) _, rfl⟩

/-- The identity of the generators carries the class of a generator to the class of one. -/
theorem exists_isClassAt_of_carries {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (he : IsInducedBySignedRelation (Carries k) 1 o o' .hat n.path n'.path
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) e.toLinearMap)
    (h0 : n.diagram.genus = 0) (h0' : n'.diagram.genus = 0) {x : n.diagram.spinGenerators s}
    {v : integralGroup n o} (hv : IsClassAt n o x v) : ∃ y, IsClassAt n' o' y (e v) := by
  have := subsingleton_spinGenerators (s := s) h0'
  obtain ⟨y⟩ := nonempty_of_inducesOnHomology (c := vertexCount n o) (c' := vertexCount n' o')
    (levelDifferential_vertexCount n o h0) e.injective he (x, ⟨0, rfl⟩)
  have hs := levelMap_single_of_subsingleton (L := Flavour.hat.levels)
    (k := signedPointCoefficient (fun (x : n.diagram.spinGenerators s)
      (y : n'.diagram.spinGenerators s) => Carries k x.1.1 y.1.1)
        fun x y => (1 : n.diagram.Generator → n'.diagram.Generator → ℤˣ) x.1 y.1) x y
    (fun m => by
      simp [signedPointCoefficient, carries_of_eq_zero (show n.diagram.genus + 1 - 1 = 0 by omega)
        (show n'.diagram.genus + 1 - 1 = 0 by omega)]) ⟨0, rfl⟩
  obtain ⟨hx, rfl⟩ := hv
  obtain ⟨hfv, h⟩ := he.2.2 _ hx
  simp only [levelMap] at hs
  simp only [hs] at hfv h
  exact ⟨y, hfv, h.symm⟩

/-- **Generators go to generators**: from a diagram of genus zero a map of a change of the analytic
choices carries the class of a generator to the class of a generator. -/
theorem exists_isClassAt_of_isSignedPerturbation (H : IsSignedPerturbation o o' e)
    (h0 : n.diagram.genus = 0) {x : n.diagram.spinGenerators s} {v : integralGroup n o}
    (hv : IsClassAt n o x v) : n'.diagram.genus = 0 ∧ ∃ y, IsClassAt n' o' y (e v) := by
  induction H with
  | @count n J hJ o U _ e he =>
    obtain ⟨T, K, -, -, -, -, he⟩ := isSignedStripCount_iff.1 he
    have := subsingleton_spinGenerators (s := s) h0
    have hs := levelMap_single_of_subsingleton (L := Flavour.hat.levels)
      (k := fun x y : n.diagram.spinGenerators s =>
        signedStripCount n.diagram.basepoint o n.path K T x.1 y.1) x x
      (signedStripCount_of_eq_zero (by omega) _ _ _ o n.mem_generic.1 K T x.1 x.1) ⟨0, rfl⟩
    obtain ⟨hx, rfl⟩ := hv
    obtain ⟨hfv, h⟩ := he _ hx
    simp only [hs] at hfv h
    exact ⟨h0, x, hfv, h.symm⟩
  | @unchanged E K h small hw hE hK hw' hE' hK' o o' _ e he =>
    have h1 := (small.isImageDiagram (right_mem_Icc.2 zero_le_one)).1.trans h0
    exact ⟨h1, exists_isClassAt_of_carries (n := ⟨E 0, K 0, hw, hE, hK⟩)
      (n' := ⟨E 1, K 1, hw', hE', hK'⟩) (k := h 1) he h0 h1 hv⟩
  | trans e e' h h' ih ih' =>
    obtain ⟨h1, y, hy⟩ := ih h0 hv
    exact ih' h1 hy

end StatementNotions

end
