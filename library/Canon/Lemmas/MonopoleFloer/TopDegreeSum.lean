/-
Sums of monopole Floer groups of the product of a surface and the circle in the top degree.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.SurfaceTimesCircle
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Product

/-!
# Sums of monopole Floer groups in the top degree

On the product of a closed surface of genus `g ≥ 2` and the circle one of the spin-c structures with
the value `2g - 2` on the surface has the group `ℤ`, and the groups of the others are trivial.  The
first Chern class of that structure vanishes on the tori over the curves of the surface.

## Main results

* `MonopoleFloer.hasChernValue_frame`: the class of a frame has the value zero on all surfaces.
* `MonopoleFloer.exists_isHomologySum_product`: the sums of these groups.
-/

open scoped Manifold ContDiff Polynomial DirectSum
open Set FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace MonopoleFloer

/-- The class of a field of a frame has the value zero on every surface. -/
theorem hasChernValue_frame {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) (k : Fin 3) {θ : Y → ℂ}
    (hθ : IsCircleMap θ) :
    HasChernValue o (.mk (e k) (SmoothEulerStructure.isRelativeVectorField_frame he k)) θ 0 := by
  refine ⟨e, he, e k, _, ho, rfl, Manifold.contMDiff_totalSpace_of_isLocalFrameOn he k,
    hθ.contMDiff, hθ.norm_eq_one, ?_⟩
  rw [SeibergWitten.IsTuraevClass.degree,
    SeibergWitten.integral_wedgeOne_halfChernForm_of_direction_const o he _ (e k) (Pi.single k 1)
      fun y => congrFun (SeibergWitten.direction_frame_eq he k) y, mul_zero, Int.cast_zero]

/-- **The product of a closed surface and the circle in the top degree**: one spin-c structure has
the group `ℤ`, all others the trivial group.  The maps that do not depend on the point of the circle
are dual to tori, where its first Chern class vanishes. -/
theorem exists_isHomologySum_product {S Y : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    (o : Manifold.Orientation (𝓡 3) Y) {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {η : Y → ℂ} {f : S × ℝ → Y} (hη : IsCircleMap η)
    (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
    (hper : ∀ p t, f (p, t + 1) = f (p, t)) (hbij : BijOn f (univ ×ˢ Ico 0 1) univ)
    (hηf : ∀ p t, η (f (p, t)) = Complex.exp (2 * Real.pi * t * .I)) :
    ∃ s₀ : Manifold.VectorFieldClass (𝓡 3) Y, HasChernValue o s₀ η (2 * g - 2) ∧
      (∀ θ : Y → ℂ, IsCircleMap θ → (∀ p t, θ (f (p, t)) = θ (f (p, 0))) →
        HasChernValue o s₀ θ 0) ∧
      ∀ T ⊆ {s | HasChernValue o s η (2 * g - 2)},
        (s₀ ∈ T → IsHomologySum o T (ModuleCat.of ℤ ℤ)) ∧
          (s₀ ∉ T → IsHomologySum o T (ModuleCat.of ℤ PUnit)) := by
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have := hS.connectedSpace
  have : ConnectedSpace Y := Function.Surjective.connectedSpace
    (fun y => (hbij.surjOn (mem_univ y)).imp fun _ h => h.2) hf.contMDiff.continuous
  obtain ⟨e, he, ξ, v, hv, ho, hξ, hvs, hvη, hvθ, ⟨a⟩, hall⟩ :=
    exists_exactPerturbation_of_product hS (o := o) hη hf hper hbij hηf hg
  let K : FramedSlice := ⟨Y, e, he⟩
  have hgroup {u : (x : Y) → TangentSpace (𝓡 3) x}
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
      (h : HasChernValue o (Manifold.VectorFieldClass.mk u hu) η (2 * g - 2)) :
      ∃ V : ModuleCat.{0} ℤ[X], IsCheckHomology o (.mk u hu) V ∧
        Nonempty (V ≃+ (CriticalClass he u (exactPerturbation he ξ) →₀ ℤ)) := by
    have := (hall u hu hus h).1
    obtain ⟨N, rfl, ⟨ψ⟩⟩ := exists_floerData_of_exact (K := K) ho hus hu.2.1 hη.contMDiff
      hη.norm_eq_one (fun h0 => by
        have h1 := hasChernValue_eq_degree h he ho hu rfl hus
        rw [show SeibergWitten.IsTuraevClass.degree o he η u = 0 from h0, mul_zero] at h1
        have h2 : (2 * g - 2 : ℤ) = 0 := by exact_mod_cast h1
        omega) hξ fun p hp => ⟨((hall u hu hus h).2 p hp).1, ((hall u hu hus h).2 p hp).2.1⟩
    obtain ⟨σ, hσ⟩ :=
      N.isRegular.exists_isGenericSection rfl N.isIrreducible (Classical.arbitrary Y)
    let χ := N.classEquiv.symm.trans ψ
    obtain ⟨-, V, hV, ⟨φ⟩⟩ := FurtherTheory.groups_of_rigidTrajectories_eq_empty
      (s := .mk N.field hu) ⟨ho, ⟨hu, rfl⟩, hus, N.isTame, N.isAdmissiblePerturbation⟩
      N.orientation hσ N.isIrreducible (fun b c => by
        obtain ⟨b, rfl⟩ := N.classEquiv.surjective b
        rw [χ.injective (Subsingleton.elim (χ c) (χ (N.classEquiv b)))]
        exact FurtherTheory.rigidTrajectories_self N.isRegular b) ℤ
    exact ⟨V, hV, ⟨φ.trans (Finsupp.domLCongr (R := ℤ) χ).toAddEquiv⟩⟩
  have key (s : {s | HasChernValue o s η (2 * g - 2)}) : ∃ V : ModuleCat.{0} ℤ[X],
      IsCheckHomology o s.1 V ∧ (s.1 = .mk v hv → Nonempty (V ≃+ ℤ)) ∧
        (s.1 ≠ .mk v hv → Subsingleton V) := by
    obtain ⟨s, hs⟩ := s
    by_cases h : s = .mk v hv
    · subst h
      have := (hall v hv hvs hvη).1
      let _ : Unique (CriticalClass he v (exactPerturbation he ξ)) :=
        ⟨⟨a⟩, fun _ => Subsingleton.elim _ _⟩
      obtain ⟨V, hV, ⟨φ⟩⟩ := hgroup hv hvs hvη
      exact ⟨V, hV, fun _ => ⟨φ.trans (Finsupp.uniqueLinearEquiv ℤ ℤ a).toAddEquiv⟩,
        fun h => (h rfl).elim⟩
    · obtain ⟨-, -, u, hu, -, rfl, hus, -⟩ := id hs
      have : IsEmpty (CriticalClass he u (exactPerturbation he ξ)) :=
        ⟨fun b => b.exists_rep.elim fun p _ => h ((hall u hu hus hs).2 p.1 p.2).2.2⟩
      obtain ⟨V, hV, ⟨φ⟩⟩ := hgroup hu hus hs
      exact ⟨V, hV, fun h' => (h h').elim, fun _ => φ.toEquiv.subsingleton⟩
  choose V hV hV1 hV0 using key
  refine ⟨.mk v hv, hvη, hvθ, fun T hT => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨φ⟩ := nonempty_directSum_addEquiv (A := fun s : T => V ⟨s, hT s.2⟩) (i := ⟨_, h⟩)
      fun s hs => hV0 _ fun h0 => hs (Subtype.ext h0)
    obtain ⟨ψ⟩ := hV1 ⟨_, hvη⟩ rfl
    exact ⟨_, fun s => hV ⟨s, hT s.2⟩, ⟨(φ.trans ψ).toIntLinearEquiv⟩⟩
  · have h1 (s : T) : Subsingleton (V ⟨s, hT s.2⟩) := hV0 _ fun h0 => h (h0 ▸ s.2)
    let _ : Unique (⨁ s : T, V ⟨s, hT s.2⟩) :=
      ⟨⟨0⟩, fun _ => DFinsupp.ext fun s => Subsingleton.elim _ _⟩
    exact ⟨_, fun s => hV ⟨s, hT s.2⟩, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩

end MonopoleFloer
