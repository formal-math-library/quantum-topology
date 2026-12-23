/-
Extending a surgery by one of the first piece inside a ball.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.BallComplement
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueHomology
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueSystem
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.SystemTrans
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Classes

/-!
# A further surgery inside a ball

A surgery to a glued bordism is followed by one of the first piece on circles in a ball which the
spheres avoid: the old spheres keep the classes which they have in the two pieces.

## Main results

* `SimplyConnectedFour.exists_isBall_avoiding`: balls off the spheres.
* `SimplyConnectedFour.IsSurgerySystem.exists_extend`: the composed surgery.
-/

open Set Function Topology Metric
open BordismB (glue glueInl glueInr isGluing_glue)
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)
/-- The empty three-manifold. -/
private abbrev E3 : BordismB.ClosedOrientedManifold 3 :=
  BordismB.ClosedOrientedManifold.empty 3

variable {A L N : BordismB.ClosedOrientedManifold 3}

/-- The classes of cores which agree. -/
theorem coreClass_congr {W : BordismB A L} (γ : H₂ S2) {G G' : SphereModel → W.carrier}
    (hG : IsSphereTubeIn W G) (hG' : IsSphereTubeIn W G') (h : ∀ s, G (s, 0) = G' (s, 0)) :
    coreClass γ hG = coreClass γ hG' :=
  congrArg (fun f => push₂ f γ) (ContinuousMap.ext h)

variable {k n : ℕ}

/-- The cores of sphere tubes cover no nonempty open set. -/
theorem exists_notMem_sphereCores {W : BordismB A L} {G : Fin k → SphereModel → W.carrier}
    (hG : ∀ i, IsSphereTubeIn W (G i))
    (hd : Pairwise fun i j => Disjoint (range (G i)) (range (G j))) {O : Set W.carrier}
    (hO : IsOpen O) (hne : O.Nonempty) : ∃ x ∈ O, x ∉ sphereCores G := by
  obtain ⟨x, hx⟩ := hne
  by_cases hc : x ∈ sphereCores G
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hc
    have hopen : IsOpen ((fun v : EuclideanSpace ℝ (Fin 2) => G i (s, v)) ⁻¹' O) :=
      hO.preimage ((hG i).isOpenEmbedding.continuous.comp
        (continuous_const.prodMk continuous_id))
    obtain ⟨v, hv, hv0⟩ := (dense_compl_singleton
      (0 : EuclideanSpace ℝ (Fin 2))).inter_open_nonempty _ hopen ⟨0, hx⟩
    refine ⟨_, hv, fun hc' => ?_⟩
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hc'
    by_cases hji : j = i
    · subst hji
      exact hv0 (congrArg Prod.snd ((hG j).injective ht)).symm
    · exact disjoint_left.1 (hd hji) (mem_range_self _) ⟨_, ht.symm⟩
  · exact ⟨x, hx, hc⟩

/-- A piece of a glued bordism has a ball off the cores of given spheres. -/
theorem exists_isBall_avoiding (X : BordismB E3 L) (Y : BordismB L N) [Nonempty X.carrier]
    {G : Fin k → SphereModel → (glue X Y).carrier} (hG : ∀ i, IsSphereTubeIn (glue X Y) (G i))
    (hd : Pairwise fun i j => Disjoint (range (G i)) (range (G j))) :
    ∃ i : R4 → X.carrier, X.IsBall i ∧ ∀ v, glueInl X Y (i v) ∉ sphereCores G := by
  have hc : IsClosed (sphereCores G) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((hG i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  have hint : IsOpen ((𝓡∂ 4).interior X.carrier) :=
    (𝓡∂ 4).isOpen_interior (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  obtain ⟨-, ⟨x, hx, rfl⟩, hxG⟩ := exists_notMem_sphereCores hG hd
    (isOpen_image_interior (isGluing_glue X Y))
    (((𝓡∂ 4).dense_interior (M := X.carrier)).nonempty.image _)
  obtain ⟨i, hi, hiO⟩ := exists_isBall_subset (isGluing_glue X X.reverse)
    (O := (𝓡∂ 4).interior X.carrier ∩ glueInl X Y ⁻¹' (sphereCores G)ᶜ)
    (hint.inter (hc.isOpen_compl.preimage (BordismB.continuous_glueInl X Y))) ⟨x, hx, hxG⟩
    inter_subset_left
  exact ⟨i, hi, fun v => (hiO (mem_range_self v)).2⟩

variable {W : BordismB E3 N} {X M : BordismB E3 L} {Y : BordismB L N}
  {U : Fin k → CircleModel → W.carrier} {G : Fin k → SphereModel → (glue X Y).carrier}
  {K : W.carrier → (glue X Y).carrier} {U' : Fin n → CircleModel → X.carrier}
  {G' : Fin n → SphereModel → M.carrier} {K' : X.carrier → M.carrier}

/-- **A further surgery inside a ball.**  A surgery to a glued bordism followed by a surgery of
the first piece on circles in a ball off the spheres is a surgery; the old spheres keep their
classes in the two pieces and the new ones lie in the first. -/
theorem IsSurgerySystem.exists_extend [Nonempty W.carrier]
    (h : IsSurgerySystem W (glue X Y) U G K) (h' : IsSurgerySystem X M U' G' K')
    {i : R4 → X.carrier} (hi : X.IsBall i) (hav : ∀ v, glueInl X Y (i v) ∉ sphereCores G)
    (hUi : ∀ j, range (U' j) ⊆ i '' ball 0 1)
    (kM : C(↥(i '' closedBall 0 1)ᶜ, M.carrier)) (hk : ∀ x, kM x = K' x.1) :
    ∃ (U'' : Fin (k + n) → CircleModel → W.carrier)
      (G'' : Fin (k + n) → SphereModel → (glue M Y).carrier) (K'' : W.carrier → (glue M Y).carrier)
      (h'' : IsSurgerySystem W (glue M Y) U'' G'' K''),
      (∀ γ l x p, coreClass γ (h.sphereTube l) =
          push₂ (inlMap X Y) (push₂ (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(i '' closedBall 0 1)ᶜ, X.carrier)) x) + push₂ (inrMap X Y) p →
        coreClass γ (h''.sphereTube (Fin.castAdd n l)) =
          push₂ (inlMap M Y) (push₂ kM x) + push₂ (inrMap M Y) p) ∧
      ∀ γ j, coreClass γ (h''.sphereTube (Fin.natAdd k j)) =
        push₂ (inlMap M Y) (coreClass γ (h'.sphereTube j)) := by
  set B : Set (glue X Y).carrier := glueInl X Y '' (i '' closedBall 0 1) with hB
  have hBc : IsCompact B := ((isCompact_closedBall 0 1).image hi.isOpenEmbedding.continuous).image
    (BordismB.continuous_glueInl X Y)
  -- thin the old spheres off the ball
  choose r hr hrB using fun l => (h.sphereTube l).exists_thin_disjoint hBc fun s hs => by
    obtain ⟨_, ⟨v, -, rfl⟩, hv⟩ := hs
    exact hav v (mem_iUnion.2 ⟨l, s, hv.symm⟩)
  have ht := h.thin hr
  obtain ⟨Φ, K₁, hΦ, h₁, hK₁l, hK₁r⟩ := h'.exists_glue_left (isGluing_glue X Y) (isGluing_glue M Y)
  have hUB : ∀ j p, (glueInl X Y ∘ U' j) p ∈ B := fun j p =>
    ⟨U' j p, image_mono ball_subset_closedBall (hUi j (mem_range_self p)), rfl⟩
  obtain ⟨T, hT⟩ := ht.trans h₁ fun l j =>
    ((hrB l).mono_right (range_subset_iff.2 (hUB j))).symm
  refine ⟨_, _, _, hT, fun γ l x p hxp => ?_, fun γ j => ?_⟩
  · have hoff : ∀ z ∈ Bᶜ, z ∉ circleCores fun j => glueInl X Y ∘ U' j := fun z hz hc => by
      obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hc
      exact hz (hUB j _)
    let val : C(↥Bᶜ, (glue X Y).carrier) := ⟨Subtype.val, continuous_subtype_val⟩
    let J : C(↥Bᶜ, (glue M Y).carrier) := ⟨fun z => K₁ z.1, continuous_iff_continuousAt.2 fun z =>
      (h₁.isLocalDiffeomorphAt z.1 (hoff _ z.2)).contMDiffAt.continuousAt.comp
        continuous_subtype_val.continuousAt⟩
    let a : C(↥(i '' closedBall 0 1)ᶜ, ↥Bᶜ) :=
      ⟨fun z => ⟨glueInl X Y z.1, fun ⟨w, hw, e⟩ =>
        z.2 (BordismB.injective_glueInl X Y e ▸ hw)⟩,
        ((BordismB.continuous_glueInl X Y).comp continuous_subtype_val).subtype_mk _⟩
    let b : C(Y.carrier, ↥Bᶜ) :=
      ⟨fun y => ⟨glueInr X Y y, fun ⟨w, hw, e⟩ => by
        obtain ⟨v, -, rfl⟩ := hw
        obtain ⟨q, hq, -⟩ := (BordismB.glueInl_eq_glueInr_iff X Y _ _).1 e
        exact hi.notMem_boundary v (hq ▸ BordismB.outEnd_mem_boundary X q)⟩,
        (BordismB.continuous_glueInr X Y).subtype_mk _⟩
    let c : C(S2, ↥Bᶜ) := ⟨fun s => ⟨G l (s, 0), fun ⟨w, hw, e⟩ => by
        obtain ⟨v, -, rfl⟩ := hw
        exact hav v (mem_iUnion.2 ⟨l, s, e.symm⟩)⟩,
      ((h.sphereTube l).isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _⟩
    have hball : B = (glueInl X Y ∘ i) '' closedBall 0 1 := (image_comp _ _ _).symm
    have hopen : IsOpenEmbedding (glueInl X Y ∘ i) :=
      IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((BordismB.continuous_glueInl X Y).comp hi.isOpenEmbedding.continuous)
        ((BordismB.injective_glueInl X Y).comp hi.isOpenEmbedding.injective)
        (IsLocalDiffeomorph.isOpenMap (fun v => IsLocalDiffeomorphAt.comp _ _ (hi.1 v)
          ((isGluing_glue X Y).isLocalDiffeomorphAt_left _
            (notMem_outSeam_of_isInteriorPoint (hi.isInteriorPoint v)))))
    have hinj : Injective (push₂ val) := by
      have hb := (bijective_push₂_compl_closedBall hopen).1
      rw [← hball] at hb
      exact hb
    have e0 : push₂ val (push₂ c γ) = push₂ val (push₂ a x + push₂ b p) := by
      rw [map_add, push₂_comp, push₂_comp, push₂_comp]
      refine hxp.trans ?_
      rw [push₂_comp]
      rfl
    have e1 : coreClass γ (hT.sphereTube (Fin.castAdd n l)) = push₂ J (push₂ c γ) := by
      rw [push₂_comp]
      exact congrArg (fun f => push₂ f γ) (ContinuousMap.ext fun s =>
        (congrFun (Fin.append_left (fun l => K₁ ∘ thinSphere (r l) (G l))
          (fun j => glueInl M Y ∘ Φ ∘ G' j) l) (s, 0)).trans
          (congrArg (fun v => K₁ (G l (s, v))) (squash_zero (r l))))
    rw [e1, hinj e0, map_add, push₂_comp, push₂_comp, push₂_comp]
    refine congrArg₂ (· + ·) ?_ (congrArg (fun f => push₂ f p) (ContinuousMap.ext hK₁r))
    have e2 : J.comp a = ((inlMap M Y).comp ⟨Φ, Φ.continuous⟩).comp kM :=
      ContinuousMap.ext fun z => (hK₁l z.1).trans (congrArg (glueInl M Y ∘ Φ) (hk z).symm)
    rw [e2]
    exact LinearMap.congr_fun (push₂_congr (ContinuousMap.Homotopic.comp
      ((ContinuousMap.Homotopic.refl (inlMap M Y)).comp hΦ) (ContinuousMap.Homotopic.refl kM))) x
  · rw [coreClass, coreClass, push₂_comp,
      show coreMap (hT.sphereTube (Fin.natAdd k j)) =
        ((inlMap M Y).comp ⟨Φ, Φ.continuous⟩).comp (coreMap (h'.sphereTube j)) from
        ContinuousMap.ext fun s =>
          congrFun (Fin.append_right (fun l => K₁ ∘ thinSphere (r l) (G l))
            (fun j => glueInl M Y ∘ Φ ∘ G' j) j) (s, 0)]
    exact LinearMap.congr_fun (push₂_congr (ContinuousMap.Homotopic.comp
      ((ContinuousMap.Homotopic.refl (inlMap M Y)).comp hΦ) (ContinuousMap.Homotopic.refl _))) γ

end SimplyConnectedFour

end
