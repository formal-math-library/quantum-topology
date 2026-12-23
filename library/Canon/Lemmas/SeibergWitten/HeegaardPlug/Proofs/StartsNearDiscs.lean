/-
Near each holomorphic disc of a generic diagram there is one which exact lines follow.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FallingDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscStarts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnedReferences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.UniformDiscSurfaces

/-!
# Lines that follow discs near a given disc

Near each holomorphic disc of a generic diagram there are regular discs. For all fine fields there
are exact lines that follow such a disc. They lead from a monopole near a generator to another one,
and the degrees of these differ by the index of the disc.

## Main result

* `SeibergWitten.HeegaardPlug.exists_mem_closure_holds_isDiscStart`
-/

open ContinuousLog Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold
open MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot Set SymmetricProductSpace
open Topology
open scoped ContDiff ENNReal Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε r : ℝ}
  {F : PlugField o ι a b c thin T L} {Q : DataPath M} {K : Set S} {J : Type*}
  {y : J → SymmetricProductSpace S g} {v : J → M → Fin 3 → ℝ}

/-- Pairs that tend to a monopole near a generator have no zeros over the rest of the surface in the
end. -/
private theorem PlugField.IsReference.eventually_isClear {q : SymmetricProductSpace S g × ℕ}
    {w : MonopoleFloer.Field M} {δ : ℤ} (h : F.IsReference Q y v ε r q w δ)
    (hQ : ∀ z, Q.direction z ⬝ᵥ Q.direction z = 1) (hε : F.IsFine ε)
    (hK1 : Disjoint K (c.symm '' closedBall 0 1))
    (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε))
    (hy : ∀ j, y j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    {z : ℝ → MonopoleFloer.Field M} (hz : ∀ t, IsSmoothField (z t)) {l : Filter ℝ}
    (hzw : TendstoUniformly (fun t => (z t).2) w.2 l) :
    ∀ᶠ t in l, F.IsClear Q.direction K (z t) := by
  obtain ⟨-, j, hj, x, ⟨x', -, hx', hxx⟩, -, -, hw⟩ := h
  filter_upwards [Metric.tendstoUniformly_iff.1 hzw (1 / 32) (by norm_num)] with t ht
  refine hx'.isClear Q.contMDiff_direction hQ hε hK1 hK2 (hj ▸ hy j) (hz t) fun p => ?_
  have h2 := (ht p).le
  rw [hw, dist_comm, dist_eq_norm] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h2 (hxx p).le).trans (by norm_num))

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T)
  (hL : ∀ x : E.spinGenerators s, (F 0).action x.1.1 < L) {m : Y → Fin 3 → ℝ}
  (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT hL hm hm1

/-- **Lines that follow discs near a given disc** lead from a reference to another one, for all fine
fields. The degrees of these differ at least by the index of the disc. -/
theorem exists_mem_closure_holds_isDiscStart : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
        Disjoint K (chartDisc p ε₁)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ {y x : E.spinGenerators s} {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
        (hu : IsWhitneyDisk (torus fun j => range (E.upper j)) (torus fun j => range (E.lower j))
          y.1.1 x.1.1 u), IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ)
            (complexStructurePath _) u →
      ∀ {μ : ℤ}, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (E.upper j))
        (fun j => range (E.lower j)) y.1.1 x.1.1 u μ →
      ∀ {k l : ℕ}, HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (E.upper j))
        (fun j => range (E.lower j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) k → ((l + k : ℕ) : ℝ) < T →
      u ∈ closure {v | IsWhitneyDisk (torus fun j => range (E.upper j))
          (torus fun j => range (E.lower j)) y.1.1 x.1.1 v ∧
        IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) v ∧
        HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
          Q.direction = m → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∃ κ ∈ Icc 0 (ε n),
          (F n).HasReferenceStart Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field)
            ε₁ K (y.1.1, l) (x.1.1, l + k) μ (squeezedDisc κ v)} := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hp : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  obtain ⟨a, hx, haL⟩ := ((eventually_all.2 fun x => Ico_mem_nhdsLT (hL x)).and
    self_mem_nhdsWithin).exists
  obtain ⟨ε₀, hε₀, hturn⟩ := exists_holds_isReference (s := s) hE hD hz hF ht hcl hshort
    hwind hv hm hm1 hLT haL hw hA fun x => (hx x).1
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 hKlog {y x u} hu hh {μ} hμ {k l} hk hl => ?_⟩
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  obtain ⟨δ₁, η₁, hδ₁, hη₁, hstart⟩ := exists_holds_exists_isDiscStart (by simpa using hE.genus_pos)
    hD hF ht hv hwind hw hA hm hm1 hfine hgT
  refine closure_mono ?_ (hE.mem_closure_regularDisc (p := 3) (by norm_num) (by norm_num) hu hh hμ)
  rintro v ⟨⟨hvw, hvu⟩, i, rfl, ⟨D⟩⟩
  replace hk := (congrArg (HasClassMultiplicity SymmetricProductSpace.mk
    (fun j => range (E.upper j)) (fun j => range (E.lower j)) (c.symm 0) · k) hvu).mpr hk
  rw [← hz] at D
  obtain ⟨j, _, κ, ℓ, C, _, y', K', hj, -, hκ, hℓ, -, hy', -, hsurf⟩ :=
    exists_holds_exists_uniformSurface_of_regularDisc hE hD hz hF hcl hv hwind hw hA hx'
      (by norm_num) (by norm_num) D hk hδ₁ hη₁
  obtain rfl : j = k := by exact_mod_cast hj
  refine ⟨D.isWhitneyDisk, D.isHolomorphicDisk, ?_⟩
  classical
  have hx'' (z j) : P j (Function.update x' x y' z j) ∈ points z.1.1 := by
    obtain rfl | h := eq_or_ne z x
    · rw [Function.update_self]
      exact hy' j
    · rw [Function.update_of_ne h]
      exact hx' z j
  replace hstart := hstart D.isWhitneyDisk D.isHolomorphicDisk D.hasExponentialEnds hκ hℓ (hx' y)
    hy' C
  replace hturn := hturn ε₁ hε₁ hfine K hK hK1 hK2 hKlog x' _ hx' hx''
  have hthin : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => (F n).IsThin :=
    .of_eventually ((hF.eventually_isThin hD.lt).mono fun n hn _ => hn)
  refine ((hsurf.exists_scale.and hstart).and (hturn.and ((hA.holds_sizes hF hD hwind one_pos).and
    hthin))).mono fun {n d H μ B} η N _ h G G₀ Q hG hQm hs => ?_
  obtain ⟨⟨⟨_, hsurf⟩, hstart⟩, hturn, ⟨-, -, hμ, -⟩, hthin⟩ := h
  obtain ⟨⟨G₂, hG₂⟩, v', hv's, hv'0, hdir, -, hR⟩ := hsurf G G₀ Q hG hs
  obtain ⟨R, -⟩ := hR G₂ hG₂ l hl
  -- the star with the lift that the disc finds
  have hG' : N.IsStar η (Function.update x' x y') (Function.update G x G₂) G₀ Q :=
    { hG with
      isStill := fun z => by
        obtain rfl | h := eq_or_ne z x
        · rwa [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h, Function.update_of_ne h]
          exact hG.isStill z }
  obtain ⟨z, hz1, hz2⟩ := hstart R ((Nat.cast_le.2 (Nat.le_add_right l j)).trans_lt hl) hl hv's hv'0
    (hdir.trans hQm) (hG.isStill y) hG₂ hG.isFieldPath hG.frame_eq hQm (v := fun x => (G x).field)
    (v' := fun z => (Function.update G x G₂ z).field) rfl (by simp)
  refine ⟨ε n - μ, ⟨by linarith [hμ.2], by linarith [hμ.1]⟩, z, hQm.symm ▸ hz1, ?_⟩
  have hdir1 (y : Y) : Q.direction y ⬝ᵥ Q.direction y = 1 := by rw [hQm, hm1]
  have hfine' := (hF.isFine_iff n).2 hfine
  filter_upwards [hz2, hturn G _ G₀ Q hG hG' hQm hs,
    (hz1.followsPoints (1 / 2) (by norm_num) K hK hK0).eventually_isSmoothFamily]
    with r ⟨z₀, z₁, p, h0, h1, h2, h3⟩ hr hsm
  obtain ⟨z₁', h4, h5⟩ := hr x _ z₁ _ h3
  have hsm' := isSmoothField_slice hsm
  refine ⟨z₀, z₁', p, p - i, by omega, ⟨h2, h2.eventually_phaseClass_eq_one hthin hdir1 hfine'
    hK.isCompact hK1 hK2 hgT (.of_forall hsm') h0⟩, h4, ?_⟩
  · rw [← hQm] at h5
    filter_upwards [h3.eventually_isClear hdir1 hfine' hK1 hK2 hgT hsm' h1,
      h3.eventually_phaseClass_eq_one hthin hdir1 hfine' hK.isCompact hK1 hK2 hgT (.of_forall hsm')
        h1] with t ht1 ht2
    rw [← PlugField.phaseClass_mul_phaseClass hthin hK0 hdir1 Q.contMDiff_direction.continuous ht1
      (h3.isClear hdir1 hfine' hK1 hK2 hgT) (h4.isClear hdir1 hfine' hK1 hK2 hgT), ht2, h5, mul_one]

end SeibergWitten.HeegaardPlug
