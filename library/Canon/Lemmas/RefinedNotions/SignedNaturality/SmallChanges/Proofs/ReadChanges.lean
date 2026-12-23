/-
The members of small changes, read over marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.HatDatum
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.SmoothPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.Marking
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.VertexReading

/-!
# Reading small changes

The analytic choices that are joined by small changes belong to one embedded diagram.  So a pointed
diagram that reads one of them reads all of them.  Their paths are smooth, and read over the marked
surfaces they have no low discs either.

## Main results

* `RefinedNotions.SignedNaturality.isNearlySymmetricPathFor_of_isImageDiagram`: the paths are smooth.
* `RefinedNotions.SignedNaturality.exists_isDiagramMarking`: the same map reads all choices.
* `RefinedNotions.SignedNaturality.hasNoLowHatDiscs_path`: low discs.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality StatementNotions
open FloerAnalysis.SymFamily HeegaardFloer.PathCoefficients
open FurtherProofs.FloerNaturality
open FloerTheory.BorderedUniqueness (torus_eq_of_perm isMaslovIndex_of_perm
  isClassMultiplicity_of_perm)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

section Surface

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']

/-- **Smooth paths of almost complex structures.**  A path that is the complex structure near the
tuples with a repeated point is smooth when it depends smoothly on the time off these tuples. -/
theorem isAlmostComplexPath_of_dependsSmoothly {d : ℕ} (h : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    {V : Set (SymmetricProductSpace S' d)} (hV : IsOpen V) (hdiag : repeatedTuples S' d ⊆ V)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin d → ℂ), J s x (J s x v) = -v)
    (hJV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v)
    (hs : DependsSmoothly (P := ℝ) (E := Fin d → ℂ) (E' := fun _ => Fin d → ℂ)
      (Y := fun _ => SymmetricProductSpace S' d) (fun _ => SymmetricProductSpace.map h) J
      (Icc (0 : ℝ) 1) (repeatedTuples S d)ᶜ) : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J := by
  refine isAlmostComplexPath_of_contDiffOn_coefficients hsq fun x₀ => ?_
  set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ with hφ
  have hφc : ContinuousOn φ.symm φ.target := continuousOn_extChartAt_symm x₀
  have hφt : IsOpen φ.target := isOpen_extChartAt_target x₀
  have htgt : φ.target = (chartAt (Fin d → ℂ) x₀).target := by simp [hφ]
  rintro ⟨s₀, z₀⟩ ⟨hs₀, hz₀⟩
  by_cases hx : φ.symm z₀ ∈ V
  · have hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ)
        (complexStructurePath (SymmetricProductSpace S' d)) :=
      ComplexStructurePath.isAlmostComplexPath_smul_I
    have hc := contDiffOn_coefficients hI.2 x₀
    have hev : ∀ᶠ q : ℝ × (Fin d → ℂ) in 𝓝[Icc (0 : ℝ) 1 ×ˢ φ.target] (s₀, z₀),
        coefficients J x₀ q =
          coefficients (complexStructurePath (SymmetricProductSpace S' d)) x₀ q := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        ((hφc.continuousAt (hφt.mem_nhds hz₀)).preimage_mem_nhds (hV.mem_nhds hx))),
        self_mem_nhdsWithin] with q hq hq'
      exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] Fin d → ℂ =>
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ (φ.symm q.2) : _ →L[ℝ] Fin d → ℂ).comp
          (L.comp (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ.symm q.2)))
        (ContinuousLinearMap.ext (hJV q.1 hq'.1 _ hq))
    exact (hc _ ⟨hs₀, hz₀⟩).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ⟨hs₀, hz₀⟩)
  · set A₁ := {z | z ∈ φ.target ∧ φ.symm z ∈ (repeatedTuples S' d)ᶜ} with hA₁
    have hA₁o : IsOpen A₁ := hφc.isOpen_inter_preimage hφt (isOpen_compl_repeatedTuples _ d)
    obtain ⟨K, hK, hKJ⟩ := (hs.comp (E₁ := Fin d → ℂ) (E := Fin d → ℂ) (E' := fun _ => Fin d → ℂ)
      (Z₁ := Fin d → ℂ) (m := fun z => SymmetricProductSpace.map h.symm (φ.symm z)) (A₁ := A₁)
      (fun z hz => map_notMem_repeatedTuples h.symm.injective hz.2)
      (fun z hz => (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn
        (chartAt (Fin d → ℂ) x₀).symm (contMDiffOn_chart_symm (x := x₀))
        (contMDiffOn_chart (x := x₀)) (show z ∈ (chartAt (Fin d → ℂ) x₀).target from
          htgt ▸ hz.1)).comp (hg := isLocalDiffeomorphAt_map h.symm hz.2))
      fun p _ z hz => (isLocalDiffeomorphAt_map h hz).mdifferentiableAt
        (by simp)).exists_contDiffOn
    have hback : (SymmetricProductSpace.map h ∘ fun z =>
        SymmetricProductSpace.map h.symm (φ.symm z)) = φ.symm := funext fun z => by
      obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (φ.symm z)
      rw [comp_apply, ← hp, SymmetricProductSpace.map_mk, SymmetricProductSpace.map_mk]
      exact congrArg _ (funext fun k => h.apply_symm_apply (p k))
    have hcoef : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ A₁, coefficients J x₀ (s, z) = K s z := by
      intro s hs z hz
      have hinv := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) hz.1
      rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hinv
      rw [hback] at hKJ
      exact ContinuousLinearMap.ext fun v => (congrArg _ (hKJ s hs z hz v).symm).trans
        (DFunLike.congr_fun hinv (K s z v))
    refine ((hK.congr fun q hq => hcoef q.1 hq.1 q.2 hq.2) (s₀, z₀)
      ⟨hs₀, hz₀, fun h => hx (hdiag h)⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨{q | q.2 ∈ A₁}, hA₁o.preimage continuous_snd,
      ⟨hz₀, fun h => hx (hdiag h)⟩, fun q hq => ⟨hq.2.1, hq.1⟩⟩

/-- The map of tuples of a diffeomorphism, with two names for the number of points. -/
theorem exists_tupleMap (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') {n n' : ℕ} (e : n' = n) :
    ∃ M : SymmetricProductSpace S n ≃ₜ SymmetricProductSpace S' n', (∀ x, Carries Φ x (M x)) ∧
      ∀ x, (x ∈ repeatedTuples S n → M x ∈ repeatedTuples S' n') ∧ (x ∉ repeatedTuples S n →
        M x ∉ repeatedTuples S' n' ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n' → ℂ) ∞ M x) := by
  subst e
  refine ⟨symmetricHomeomorph Φ, fun x => ?_, fun x => ⟨?_, fun hx =>
    ⟨map_notMem_repeatedTuples Φ.injective hx, isLocalDiffeomorphAt_map Φ hx⟩⟩⟩
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, (symmetricMap_mk Φ p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Φ ∘ p, fun h => hp h.of_comp, (symmetricMap_mk Φ p).symm⟩

/-- The condition on low discs does not depend on the order of the circles. -/
theorem hasNoLowDiscs_of_perm {f : Flavour} {d : ℕ} {a b a' b' : Fin d → Set S}
    {π ρ : Equiv.Perm (Fin d)}
    (ha : ∀ k, a' k = a (π k)) (hb : ∀ k, b' k = b (ρ k)) {z : S}
    {G G' : Set (SymmetricProductSpace S d)} (hG : G' ⊆ G)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h : HasNoLowDiscs f a b z G J) : HasNoLowDiscs f a' b' z G' J := by
  have ha' : ∀ k, a k = a' (π.symm k) := fun k => by rw [ha, π.apply_symm_apply]
  have hb' : ∀ k, b k = b' (ρ.symm k) := fun k => by rw [hb, ρ.apply_symm_apply]
  have hw : ∀ {x y u}, IsWhitneyDisk (torus a') (torus b') x y u →
      IsWhitneyDisk (torus a) (torus b) x y u := fun h => by
    rwa [← torus_eq_of_perm ha, ← torus_eq_of_perm hb]
  have hab : ⋃ k, a' k ∪ b' k = ⋃ k, a k ∪ b k := by
    rw [iUnion_union_distrib, iUnion_union_distrib]
    exact congrArg₂ _ ((iUnion_congr ha).trans (π.surjective.iUnion_comp a))
      ((iUnion_congr hb).trans (ρ.surjective.iUnion_comp b))
  rintro x hx y hy _ μ hμ hi ⟨x', hx', y', hy', ψ, hψ, ⟨i, hi', j, hj, hz⟩, hle⟩ u
    ⟨hac, hu, rfl, hol⟩
  induction ψ using Quot.ind with
  | mk v =>
    exact h x (hG hx) y (hG hy) (Quot.mk _ ⟨u, hw hu⟩) μ hμ
      (isMaslovIndex_of_perm ha' hb' hu (hw hu) hi)
      ⟨x', hG hx', y', hG hy', Quot.mk _ ⟨v.1, hw v.2⟩,
        hψ.imp (isMaslovIndex_of_perm ha' hb' v.2 (hw v.2))
          (isMaslovIndex_of_perm ha' hb' v.2 (hw v.2)),
        ⟨i, hi', j, hj, isClassMultiplicity_of_perm ha' hb' v.2 (hw v.2) hz⟩,
        fun p hp m n hm hn => hle p (hab ▸ hp) m n
          (isClassMultiplicity_of_perm ha hb (hw hu) hu hm)
          (isClassMultiplicity_of_perm ha hb (hw v.2) v.2 hn)⟩ u ⟨hac, hw hu, rfl, hol⟩

end Surface

variable {X : BasedThreeManifold} {s : X.SpinClass} {Q : PointedDiagram}
  {B E : AnalyticDiagram X.orientation}

section Image

variable {g : B.Surface ≃ₜ E.Surface}
  (hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) B E g)
include hI

/-- **The members of small changes** are smooth paths. -/
theorem isNearlySymmetricPathFor_of_isImageDiagram {F : B.SymProduct → E.SymProduct}
    (hF : ∀ x, Carries g x (F x)) {K : E.StructurePath}
    (hK : ∀ r ∈ Icc (0 : ℝ) 1, IsNearlySymmetric (range ∘ E.lower) (range ∘ E.upper) E.marked
      E.nearDiagonal E.metric (K r))
    (hs : DependsSmoothly (P := ℝ) (E := Fin (B.genus + 1 - 1) → ℂ)
      (E' := fun _ => Fin (E.genus + 1 - 1) → ℂ) (Y := fun _ => E.SymProduct) (fun _ => F) K
      (Icc (0 : ℝ) 1) (repeatedTuples B.Surface (B.genus + 1 - 1))ᶜ) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk E.nearDiagonal E.metric K := by
  have hc := contMDiff_of_isImageDiagram hI
  obtain ⟨g', lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g' = B.genus := hI.1
  let h : B.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S' := ⟨g.toEquiv, hc.1, hc.2⟩
  obtain rfl : F = SymmetricProductSpace.map h :=
    funext fun x => (map_eq_of_carries (hF x)).symm
  have h0 := (hK 0 ⟨le_rfl, zero_le_one⟩).1.2.2
  have hV : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ nd, ∀ v : Fin (B.genus + 1 - 1) → ℂ,
      K r x v = Complex.I • v := fun r hr => (hK r hr).2.2.1 0 ⟨le_rfl, zero_le_one⟩
  exact ⟨isAlmostComplexPath_of_dependsSmoothly h h0.1 h0.2.1
    (fun r hr => (hK r hr).2.1.1 0 ⟨le_rfl, zero_le_one⟩) hV hs, hV,
    fun r hr => (hK r hr).2.2.2 0 ⟨le_rfl, zero_le_one⟩⟩

/-- **One embedded diagram with other analytic data** is read by the same map. -/
theorem exists_isDiagramMarking {Φ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B.Surface}
    (H : IsDiagramMarking Q B Φ) :
    ∃ κ : B.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface, ⇑κ = g ∧
      IsDiagramMarking Q E (Φ.trans κ) := by
  have hid : ∀ s : Set X.carrier, (Diffeomorph.refl (𝓡 3) X.carrier ∞) '' s = s := image_id
  obtain ⟨κ, hκ, hι⟩ := exists_marking (D := E) H.genus_pos (hI.2.1.symm.trans (hid _))
    (hI.2.2.1.symm.trans (hid _))
  have hκg : ⇑κ = g := funext fun p => E.isDiagram.complexStructure.isEmbedding.injective
    ((congrFun hι p).trans (congrFun hI.2.2.2.1 p).symm)
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_equiv_circles hI
  have key : ∀ {c : Fin Q.d → Circle → Q.Surface} {b : Fin (B.genus + 1 - 1) → Circle → B.Surface}
      {e : Fin (E.genus + 1 - 1) → Circle → E.Surface} {π : Fin (E.genus + 1 - 1) ≃ _},
      (range fun i => range (Φ ∘ c i)) = range (range ∘ b) →
      (∀ k, range (e k) = range (g ∘ b (π k))) →
        (range fun i => range (Φ.trans κ ∘ c i)) = range (range ∘ e) := fun {c b e π} h hπ => by
    have h' := congrArg (fun s => (κ '' ·) '' s) h
    simp only [← range_comp] at h'
    refine Eq.trans ?_ (h'.trans ?_)
    · simp only [comp_def, ← range_comp]
      rfl
    · rw [← π.surjective.range_comp]
      exact congrArg range (funext fun k => by simp [hπ, range_comp, hκg])
  exact ⟨κ, hκg, MarkedSurface.isOrientationPreservingOn
    (markedThrough H.surface ⟨E.Surface, κ, hκ⟩), fun m => (congrArg κ (H.basepoint m)).trans
      ((congrFun hκg _).trans hI.2.2.2.2.2.2), key H.lower hπ, key H.upper hρ⟩

/-- It reads the same generators. -/
theorem readsGenerators_of_isImageDiagram {Φ : Q.Surface → B.Surface} {S : Set Q.Generator}
    (hR : ReadsGenerators B s Φ S) : ReadsGenerators E s (g ∘ Φ) S := fun y => by
  obtain ⟨e, he⟩ := exists_equiv_spinGenerators s hI
  refine (hR y).trans ⟨fun ⟨x, hx⟩ => ⟨e x, hx.trans ((he _ _).2 rfl)⟩, fun ⟨x, hx⟩ =>
    ⟨e.symm x, ?_⟩⟩
  have := hx.trans (Carries.symm ((he (e.symm x) x).2 (e.apply_symm_apply x).symm))
  rwa [← comp_assoc, g.symm_comp_self, id_comp] at this

end Image

section Reading

variable {Φ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface} (H : IsDiagramMarking Q E Φ)
  {K : E.StructurePath}

/-- Paths without low discs are read as such paths. -/
theorem hasNoLowHatDiscs_path {S : Set Q.Generator} {m : Fin Q.k} (hR : ReadsGenerators E s Φ S)
    (h : HasNoLowDiscs .hat (range ∘ E.lower) (range ∘ E.upper) E.basepoint
      (Subtype.val '' E.spinGenerators s) K) : HasNoLowHatDiscs S m H.surface (H.path K) := by
  obtain ⟨π, ρ, hπ, hρ⟩ := H.exists_equiv_circles
  have hw := H.basepoint m
  have hd := H.points_eq
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := Q
  obtain rfl : E.genus + 1 - 1 = d' := hd
  have key := hasNoLowDiscs_of_perm (a' := fun k => range (Φ ∘ lo' k))
    (b' := fun k => range (Φ ∘ up' k)) (π := π.symm) (ρ := ρ.symm)
    (fun k => by simp [hπ]) (fun k => by simp [hρ])
    (G' := Subtype.val '' (markedGenerator _ H.surface '' S)) (by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨y, hy⟩ := (hR x).1 hx
      exact ⟨y.1, y.2, (map_eq_of_carries hy).symm⟩) h
  rw [← hw] at key
  exact key

variable {F : SymmetricProductSpace Q.Surface Q.d → E.SymProduct} (hF : ∀ x, Carries Φ x (F x))
  {r : ℝ} {z : SymmetricProductSpace Q.Surface Q.d}
include hF

/-- The map of tuples carries the same endomorphisms to both paths. -/
theorem mfderiv_map_path {v w : Fin Q.d → ℂ}
    (h : (show Fin (E.genus + 1 - 1) → ℂ from
        mfderiv 𝓘(ℝ, Fin Q.d → ℂ) 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) F z v) =
      K r (F z) (mfderiv 𝓘(ℝ, Fin Q.d → ℂ) 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) F z w)) :
    (show Fin Q.d → ℂ from mfderiv 𝓘(ℝ, Fin Q.d → ℂ) 𝓘(ℝ, Fin Q.d → ℂ)
        (SymmetricProductSpace.map H.surface.map) z v) =
      H.path K r (SymmetricProductSpace.map H.surface.map z) (mfderiv 𝓘(ℝ, Fin Q.d → ℂ)
        𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace.map H.surface.map) z w) := by
  have hd := H.points_eq
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := Q
  obtain rfl : E.genus + 1 - 1 = d' := hd
  obtain rfl : F = SymmetricProductSpace.map Φ :=
    funext fun x => (map_eq_of_carries (hF x)).symm
  exact h

/-- Where the path is the complex structure, so is the path over the marked surface. -/
theorem path_apply_eq_smul (h : ∀ v : Fin (E.genus + 1 - 1) → ℂ, K r (F z) v = Complex.I • v)
    (v : Fin Q.d → ℂ) : H.path K r (symmetricHomeomorph H.surface.map z) v = Complex.I • v := by
  have hd := H.points_eq
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := Q
  obtain rfl : E.genus + 1 - 1 = d' := hd
  obtain rfl : F = SymmetricProductSpace.map Φ :=
    funext fun x => (map_eq_of_carries (hF x)).symm
  exact h v

end Reading

end RefinedNotions.SignedNaturality
