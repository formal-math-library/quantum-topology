import Canon.Other.Proofs.Lemmas.Analysis.PlaneIndexHomotopy
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Manifold.Link.LinkingHom
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.CarriedLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.LiftTransfer
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.LongitudeFrame
import Canon.Other.Proofs.Lemmas.Topology.WindingHom

/-!
# The charges of two presentations of one field

The windings of the transverse field of one presentation, moved along the homotopy of the fields,
about that of the other are integers at the components of the link. Through them the charge of
the first presentation is fixed by the carried cores and zeros of the second, and on longitudes of
the carried cores their parities are fixed by framings.

## Main results

* `Canon.SpatialFramedLink.exists_winding_relations`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

open SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace Link

/-- Every link in space has open tubes. -/
theorem exists_isOpenTubeFamily (L : Link) : ∃ τ, L.IsOpenTubeFamily τ := by
  choose v hv using fun i => exists_forall_ne_smul_deriv (L.smooth i)
  obtain ⟨τ, hτ⟩ := SpatialFramedLink.exists_hasTubeFramings
    ⟨L, fun i _ => v i, fun i => ⟨contDiff_const, fun _ => rfl, hv i⟩⟩
  exact ⟨τ, hτ.1⟩

/-- A component of a link is met by a disc positively, whose circles are its positive
meridians. -/
theorem exists_meridian_disc (L : Link) (i : Fin L.numComponents) :
    ∃ (x : ℂ → E3) (D : ℂ →L[ℝ] E3), Continuous x ∧ x 0 = L.curve i 0 ∧ HasFDerivAt x D 0 ∧
      0 < tripleProduct (deriv (L.curve i) 0) (D 1) (D Complex.I) ∧
      (∀ z, z ≠ 0 → x z ∉ L.image) ∧
      ∀ r : ℝ, 0 < r → ∃ γ : C(Circle, ↥L.complement),
        IsMeridianLoop (standardOrientation 3) L.image (L.curve i) univ γ ∧
          ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : E3) = x ((r : ℂ) * unitPoint t) := by
  obtain ⟨τ, hτ⟩ := L.exists_isOpenTubeFamily
  obtain ⟨hs, hpos⟩ := hτ.tubeSign_mul_tripleProduct_pos i (0, 0)
  set s := tubeSign (τ i)
  let m : ℂ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (Complex.reCLM.prod (s • Complex.imCLM))
  have hm : ∀ z : ℂ, m z = ⟨z.re, s * z.im⟩ := fun z => by
    apply Complex.ext <;> simp [m]
  have hm0 : ∀ z, z ≠ 0 → m z ≠ 0 := fun z hz e => by
    rw [hm] at e
    obtain ⟨e1, e2⟩ := Complex.ext_iff.1 e
    simp at e1 e2
    rcases e2 with e2 | e2
    · rcases hs with h | h <;> simp [h] at e2
    · exact hz (Complex.ext e1 e2)
  let J : ℂ →L[ℝ] ℝ × ℂ := (0 : ℂ →L[ℝ] ℝ).prod m
  have hd : HasDerivAt (L.curve i) (fderiv ℝ (τ i) (0, 0) (1, 0)) 0 := by
    have h := ((hτ.smooth i).differentiable (by simp) (0, (0 : ℂ))).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id 0).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
    rwa [show (τ i ∘ fun y => (id y, (0 : ℂ))) = L.curve i from funext (hτ.core i)] at h
  refine ⟨fun z => τ i (J z), (fderiv ℝ (τ i) (0, 0)).comp J,
    (hτ.smooth i).continuous.comp J.continuous, ?_, ?_, ?_, fun z hz => ?_, fun r hr => ?_⟩
  · show τ i (J 0) = _
    rw [map_zero]
    exact hτ.core i 0
  · refine HasFDerivAt.comp 0 ?_ J.hasFDerivAt
    rw [map_zero]
    exact ((hτ.smooth i).differentiable (by simp) _).hasFDerivAt
  · rw [hd.deriv]
    simp only [ContinuousLinearMap.comp_apply]
    have e1 : J 1 = (0, 1) := Prod.ext rfl (by show m 1 = 1; rw [hm]; apply Complex.ext <;> simp)
    have e2 : J Complex.I = s • ((0 : ℝ), Complex.I) :=
      Prod.ext (by simp [J]) (by show m _ = _; rw [hm]; apply Complex.ext <;> simp)
    rw [e1, e2, map_smul]
    refine hpos.trans_eq ?_
    simp [tripleProduct, Matrix.det_fin_three]
    ring
  · exact hτ.apply_notMem_image 0 (hm0 z hz)
  · have hδ : 0 < √2 * r := by positivity
    obtain ⟨γ, hγ, hγt⟩ :=
      (hτ.shrink (δ := fun _ => √2 * r) fun _ => hδ).exists_circle_meridian i
    refine ⟨γ, hγ, fun t => (hγt t).trans ?_⟩
    rw [hτ.tubeSign_shrink i hδ]
    show τ i (0, squeeze (√2 * r) _) = τ i (0, m _)
    rw [squeeze_unitPoint hδ, hm, ← mk_cos_sin_eq_unitPoint hs]
    congr 2
    rw [show √2 * r * (√2)⁻¹ = r by field_simp]
    apply Complex.ext <;> simp [unitPoint] <;> ring

end Link

namespace Link.IsSurgeryGluing

variable {L L' : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {τ' : Fin L'.numComponents → ℝ × ℂ → E3}
  {ψ' : SphereThree → M} {σ' : Fin L'.numComponents → ℝ × ℂ → M}

/-- A section read in the second space is carried to itself read in the first. -/
lemma fderiv_transition_pullVector (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o τ' ψ' σ') (s : ∀ q : M, TangentSpace (𝓡 3) q) {x : E3}
    (hx : x ∉ L.image) (hm : ψ (toSphereThree x) ∈ exteriorDomain ψ' σ') :
    fderiv ℝ (g.exteriorCoord ∘ ψ' ∘ toSphereThree) (g'.exteriorCoord (ψ (toSphereThree x)))
        (pullVector (ψ' ∘ toSphereThree) s (g'.exteriorCoord (ψ (toSphereThree x)))) =
      pullVector (ψ ∘ toSphereThree) s x := by
  obtain ⟨h1, h2, -⟩ := g'.exteriorCoord_spec hm
  rw [g'.pullVector_transition g s h1 (h2.symm ▸ g.apply_mem_exteriorDomain hx),
    g.transition_transition g' hx hm]

end Link.IsSurgeryGluing

namespace SpatialFramedLink

variable {F F' : SpatialFramedLink} {C C' : Link} {τ : Fin F.numComponents → ℝ × ℂ → E3}
  {ψ : SphereThree → M} {σ : Fin F.numComponents → ℝ × ℂ → M}
  {τ' : Fin F'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → M}
  {σ' : Fin F'.numComponents → ℝ × ℂ → M} {v v' : NonsingularVectorField 3 M}
  {w w' : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The windings at the components relate the charge to the carried cores and zeros and give the
parities on the longitudes of the carried cores. -/
theorem exists_winding_relations (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (g' : F'.toLink.IsSurgeryGluing o τ' ψ' σ') (hF : F.toLink.HasTubeFramings τ F.framingNumber)
    (hc : F.toLink.IsChargeField τ ψ σ v w C) (hc' : F'.toLink.IsChargeField τ' ψ' σ' v' w' C')
    (hN : ψ' northPole = ψ northPole) (hv : AreHomotopicOn {ψ northPole}ᶜ v'.toFun v.toFun)
    (hd : ∀ i t, σ' i (t, 0) ∈ exteriorDomain ψ σ) (hd' : ∀ l t, σ l (t, 0) ∈ exteriorDomain ψ' σ')
    (hdC : ∀ j t, ψ' (toSphereThree (C'.curve j t)) ∈ exteriorDomain ψ σ)
    (hCC : ∀ j t i u, ψ' (toSphereThree (C'.curve j t)) ≠ ψ (toSphereThree (C.curve i u)))
    (hKC : ∀ j t i u, σ' j (t, 0) ≠ ψ (toSphereThree (C.curve i u)))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hin : ∀ l t (z : ℂ), ‖z‖ ≤ δ → σ l (t, z) ∈ exteriorDomain ψ' σ')
    (hav : ∀ l t (z : ℂ), ‖z‖ ≤ δ → ∀ j u, σ l (t, z) ≠ ψ' (toSphereThree (C'.curve j u)))
    (hT : (g'.coresLink g hd').IsOpenTubeFamily fun l p => g'.coreMap g l (p.1, squeeze δ p.2))
    (hk : ∀ i j, AreDisjointLoops (C.curve j) (F.curve i))
    (hP : ∀ (j : Fin F'.numComponents) (l : Fin F.numComponents),
      AreDisjointLoops ((g.coresLink g' hd).curve j) (F.curve l))
    (hQ : ∀ (j : Fin C'.numComponents) (l : Fin F.numComponents),
      AreDisjointLoops ((g.carriedLink g' C' hc'.2.2.2.1 hdC).curve j) (F.curve l))
    (hX : ∀ (l : Fin F.numComponents) j,
      AreDisjointLoops ((g'.coresLink g hd').curve l) (F'.curve j))
    (hY : ∀ (l : Fin F.numComponents) j,
      AreDisjointLoops ((g'.coresLink g hd').curve l) (C'.curve j)) :
    ∃ d : Fin F.numComponents → ℤ,
      (∀ l, ∑ j, Canon.linkingNumber (hP j l) + ∑ j, Canon.linkingNumber (hQ j l) =
        F.toLink.locusCharge C hk l - 1 - ∑ i, F.linkingMatrix l i * d i) ∧
      ∀ l, (∑ j, (Canon.linkingNumber (hX l j) : ZMod 2)) +
          ∑ j, (Canon.linkingNumber (hY l j) : ZMod 2) =
        1 + (hT.framedTubes.linkingMatrix l l : ZMod 2) + (d l : ZMod 2) := by
  classical
  obtain ⟨H, hH, h0, hH0, hH1⟩ := hv
  have hp : ψ northPole = ψ' northPole := hN.symm
  obtain ⟨B, hB, hB0⟩ := hc'.exists_field_family g' hp hH h0 hH0
  set K := g.coresLink g' hd with hKdef
  set C'' := g.carriedLink g' C' hc'.2.2.2.1 hdC with hC''def
  have hKL : ∀ j t, K.curve j t ∉ F.toLink.image := g.coresLink_notMem g' hd
  have hC''L : ∀ j t, C''.curve j t ∉ F.toLink.image := fun j t =>
    (g.exteriorCoord_spec (hdC j t)).1
  have hψK : ∀ j t, ψ (toSphereThree (K.curve j t)) = σ' j (-tubeSign (τ' j) * t, 0) := fun j t =>
    (g.exteriorCoord_spec (hd j _)).2.1
  have hψC'' : ∀ j t, ψ (toSphereThree (C''.curve j t)) = ψ' (toSphereThree (C'.curve j t)) :=
    fun j t => (g.exteriorCoord_spec (hdC j t)).2.1
  have hmemI : ∀ {G : Link} {x : E3}, x ∈ G.image → ∃ j t, G.curve j t = x := fun hx => by
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hx
    exact ⟨j, t, ht⟩
  have hdisj0 : ∀ j t, C''.curve j t ∉ K.image := fun j t h => by
    obtain ⟨i, u, hu⟩ := hmemI h
    exact g'.core_notMem i _ ⟨_, Link.IsSurgeryGluing.toSphereThree_notMem _ (hc'.2.2.2.1 j t),
      ((hψK i u).symm.trans ((congrArg (fun x => ψ (toSphereThree x)) hu).trans (hψC'' j t))).symm⟩
  set LC := F.toLink.withLocus C hc.2.2.2.1
  set KC := K.withLocus C'' hdisj0
  have hKCoff : ∀ m t, KC.curve m t ∉ LC.image := fun m t h => by
    induction m using Fin.addCases with
    | left j =>
      rw [Link.withLocus_curve_castAdd] at h
      rcases (Link.mem_image_withLocus _).1 h with h | h
      · exact hKL j t h
      · obtain ⟨i, u, hu⟩ := hmemI h
        exact hKC j _ i u ((hψK j t).symm.trans (congrArg (fun x => ψ (toSphereThree x)) hu.symm))
    | right j =>
      rw [Link.withLocus_curve_natAdd] at h
      rcases (Link.mem_image_withLocus _).1 h with h | h
      · exact hC''L j t h
      · obtain ⟨i, u, hu⟩ := hmemI h
        exact hCC j t i u ((hψC'' j t).symm.trans (congrArg (fun x => ψ (toSphereThree x)) hu.symm))
  set Q := LC.withLocus KC hKCoff
  have hQm : ∀ {x}, x ∈ Q.complement ↔
      x ∉ F.toLink.image ∧ x ∉ C.image ∧ x ∉ K.image ∧ x ∉ C''.image := fun {x} => by
    refine ⟨fun h => ⟨fun e => h ?_, fun e => h ?_, fun e => h ?_, fun e => h ?_⟩, fun h e => ?_⟩
    iterate 2
      exact (Link.mem_image_withLocus _).2 (.inl ((Link.mem_image_withLocus _).2 (by simp [e])))
    iterate 2
      exact (Link.mem_image_withLocus _).2 (.inr ((Link.mem_image_withLocus _).2 (by simp [e])))
    rcases (Link.mem_image_withLocus _).1 e with e | e <;>
      rcases (Link.mem_image_withLocus _).1 e with e | e
    exacts [h.1 e, h.2.1 e, h.2.2.1 e, h.2.2.2 e]
  -- reading in the two spaces
  set θ : E3 → E3 := g'.exteriorCoord ∘ ψ ∘ toSphereThree with hθ
  set φ : E3 → E3 := g.exteriorCoord ∘ ψ' ∘ toSphereThree with hφ
  have hdom : ∀ {x}, x ∉ F.toLink.image → x ∉ K.image →
      ψ (toSphereThree x) ∈ exteriorDomain ψ' σ' := fun hx hxK =>
    g'.mem_exteriorDomain_of_notMem g hN.symm hd hx hxK
  have hθm : ∀ {x}, x ∉ F.toLink.image → x ∉ K.image →
      θ x ∉ F'.toLink.image ∧ ψ' (toSphereThree (θ x)) ∈ exteriorDomain ψ σ := fun hx hxK => by
    obtain ⟨h1, h2, -⟩ := g'.exteriorCoord_spec (hdom hx hxK)
    exact ⟨h1, h2.symm ▸ g.apply_mem_exteriorDomain hx⟩
  set O : Set E3 := (F.toLink.image ∪ (K.image ∪ C''.image))ᶜ
  have hO : ∀ {x}, x ∈ O ↔ x ∉ F.toLink.image ∧ x ∉ K.image ∧ x ∉ C''.image := fun {x} => by
    simp [O]
  have hθO : ∀ {x}, x ∈ O → θ x ∉ F'.toLink.image ∪ C'.image := fun {x} hx => by
    obtain ⟨hx1, hx2, hx3⟩ := hO.1 hx
    rintro (h | h)
    · exact (hθm hx1 hx2).1 h
    · obtain ⟨j, t, ht⟩ := hmemI h
      refine hx3 (mem_iUnion.2 ⟨j, t, ?_⟩)
      show g.exteriorCoord (ψ' (toSphereThree (C'.curve j t))) = x
      rw [ht]
      exact g.transition_transition g' hx1 (hdom hx1 hx2)
  have htr : ∀ (s : ∀ q : M, TangentSpace (𝓡 3) q) {x}, x ∉ F.toLink.image → x ∉ K.image →
      fderiv ℝ φ (θ x) (pullVector (ψ' ∘ toSphereThree) s (θ x)) =
        pullVector (ψ ∘ toSphereThree) s x :=
    fun s x hx hxK => g.fderiv_transition_pullVector g' s hx (hdom hx hxK)
  have hdet : ∀ {x}, x ∉ F.toLink.image → x ∉ K.image →
      0 < LinearMap.det (fderiv ℝ φ (θ x) : E3 →ₗ[ℝ] E3) := fun hx hxK =>
    (g'.det_fderiv_transition_pos g (hθm hx hxK).1 (hθm hx hxK).2).2
  have hinj : ∀ {x}, x ∉ F.toLink.image → x ∉ K.image → Injective (fderiv ℝ φ (θ x)) :=
      fun hx hxK =>
    (g.contDiffAt_transition g' (hθm hx hxK).1 (hθm hx hxK).2).2.1
  have hθc : ∀ {x}, x ∉ F.toLink.image → x ∉ K.image → ContinuousAt θ x := fun hx hxK =>
    (g'.contDiffAt_transition g hx (hdom hx hxK)).1.continuousAt
  have hDc : ∀ {x}, x ∉ F.toLink.image → x ∉ K.image → ContinuousAt (fun y => fderiv ℝ φ (θ y)) x :=
    fun hx hxK => (g.contDiffAt_transition g' (hθm hx hxK).1 (hθm hx hxK).2).2.2.comp (hθc hx hxK)
  set Z : ℝ × E3 → E3 := fun q => fderiv ℝ φ (θ q.2) (B (q.1, θ q.2)) with hZ
  have hZc : ContinuousOn Z (univ ×ˢ O) := by
    rintro ⟨s, x⟩ ⟨-, hx⟩
    obtain ⟨hx1, hx2, -⟩ := hO.1 hx
    refine ContinuousWithinAt.clm_apply ?_ ?_
    · exact ((hDc hx1 hx2).comp (f := Prod.snd) (x := (s, x))
        continuousAt_snd).continuousWithinAt
    · refine ContinuousWithinAt.comp (f := fun q : ℝ × E3 => (q.1, θ q.2))
        (hB _ ⟨mem_univ _, hθO hx⟩) (continuousAt_fst.prodMk
          ((hθc hx1 hx2).comp (f := Prod.snd) (x := (s, x)) continuousAt_snd)).continuousWithinAt
        fun q hq => ⟨mem_univ _, hθO hq.2⟩
  set A : ℝ × E3 → E3 := fun q => pullVector (ψ ∘ toSphereThree) (punctureField H q.1) q.2 with hA
  have hAc : ContinuousOn A (univ ×ˢ F.toLink.imageᶜ) :=
    g.continuousOn_pullVector_punctureField rfl hH
  have hA0 : ∀ {x}, x ∉ F.toLink.image → A (0, x) =
      pullVector (ψ ∘ toSphereThree) (fun q => v' q) x :=
    fun hx => g.pullVector_punctureField_of_apply (s := 0) rfl hH0 hx
  have hA1 : ∀ {x}, x ∉ F.toLink.image → A (1, x) =
      pullVector (ψ ∘ toSphereThree) (fun q => v q) x :=
    fun hx => g.pullVector_punctureField_of_apply (s := 1) rfl hH1 hx
  have hZli : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ O, LinearIndependent ℝ ![A (s, x), Z (s, x)] :=
    fun s hs x hx => by
      obtain ⟨hx1, hx2, -⟩ := hO.1 hx
      have h := linearIndependent_pair_map (fderiv ℝ φ (θ x)) (hinj hx1 hx2)
        ((hB0 _ (hθO hx)).2 s hs)
      rwa [htr _ hx1 hx2] at h
  set V : E3 → E3 := pullVector (ψ ∘ toSphereThree) fun q => v q with hV
  set W : E3 → E3 := pullVector (ψ ∘ toSphereThree) w with hW
  have hVc : ∀ {x}, x ∉ F.toLink.image → ContinuousAt V x := fun hx =>
    continuousAt_pullVector (g.isLocalDiffeomorphAt_exterior hx) v.continuous_toFun
  have hWc : ∀ {x}, x ∉ F.toLink.image → ContinuousAt W x := fun hx =>
    continuousAt_pullVector (g.isLocalDiffeomorphAt_exterior hx) hc.1
  have hVW : ∀ {x}, x ∉ F.toLink.image → x ∉ C.image → LinearIndependent ℝ ![V x, W x] :=
      fun hx hxC =>
    hc.linearIndependent_pullVector g hx hxC
  have hVZ : ∀ x ∈ O, LinearIndependent ℝ ![V x, Z (1, x)] := fun x hx => by
    have h := hZli 1 ⟨zero_le_one, le_rfl⟩ x hx
    rwa [hA1 (hO.1 hx).1] at h
  -- the winding on the homology of the complement
  have hQO : ∀ {x}, x ∈ Q.complement → x ∈ O := fun hx =>
    hO.2 ⟨(hQm.1 hx).1, (hQm.1 hx).2.2⟩
  set F₀ : E3 → ℂ := fun x => acrossCoord (V x) (W x) (Z (1, x)) with hF₀
  let f : C(↥Q.complement, ℂ) := ⟨fun x => F₀ x, continuous_acrossCoord
    (continuous_iff_continuousAt.2 fun x => (hVc (hQm.1 x.2).1).comp continuousAt_subtype_val)
    (continuous_iff_continuousAt.2 fun x => (hWc (hQm.1 x.2).1).comp continuousAt_subtype_val)
    (hZc.comp_continuous (f := fun x : ↥Q.complement => ((1 : ℝ), (x : E3))) (by fun_prop)
      fun x => ⟨mem_univ _, hQO x.2⟩)⟩
  have hf : ∀ x, f x ≠ 0 := fun x =>
    acrossCoord_ne_zero (hVW (hQm.1 x.2).1 (hQm.1 x.2).2.1) (hVZ _ (hQO x.2))
  have hpair : ∀ {x}, x ∈ Q.complement →
      LinearIndependent ℝ ![pullVector (ψ' ∘ toSphereThree) (fun q => v q) (θ x),
          pullVector (ψ' ∘ toSphereThree) w (θ x)] ∧
        LinearIndependent ℝ
          ![pullVector (ψ' ∘ toSphereThree) (fun q => v q) (θ x), B (1, θ x)] := fun {x} hx => by
    obtain ⟨h1, hxC, h2, -⟩ := hQm.1 hx
    refine ⟨LinearIndependent.of_comp (fderiv ℝ φ (θ x)).toLinearMap ?_, ?_⟩
    · have h := hVW h1 hxC
      simp only [hV, hW, ← htr _ h1 h2] at h
      convert h using 1
      funext i
      fin_cases i <;> rfl
    · have h := (hB0 _ (hθO (hQO hx))).2 1 ⟨zero_le_one, le_rfl⟩
      have e : pullVector (ψ' ∘ toSphereThree) (punctureField H 1) (θ x) =
          pullVector (ψ' ∘ toSphereThree) (fun q => v q) (θ x) :=
        g'.pullVector_punctureField_of_apply (s := 1) hp hH1 (hθm h1 h2).1
      rwa [e] at h
  obtain ⟨k, hkχ⟩ := Q.exists_eq_sum_linkingNumber_smul (planarWindingHom f hf)
  have hval : ∀ (γ : ℝ → E3), ContDiff ℝ 1 γ → Periodic γ 1 → (∀ t, γ t ∈ Q.complement) →
      ∀ (hγ : ∀ i, AreDisjointLoops γ (Q.curve i)) (m : ℤ), HasLogShift (fun t => F₀ (γ t)) m →
        m = ∑ i, Canon.linkingNumber (hγ i) * k i := by
    intro γ hs hper hmem hγ m hm
    obtain ⟨c, hct⟩ := exists_circleLoop (S := Q.complement) hs.continuous hper hmem
    have h := hkχ c γ hγ hct
    rw [planarWindingHom_loopHomologyClass hf (k := m) (by simpa [f, hct] using hm)] at h
    simpa [smul_eq_mul] using h
  -- a coefficient is the winding on small circles of a disc
  have hcoef : ∀ (i : Fin Q.numComponents) (x : ℂ → E3) (m : ℤ),
      (∀ r : ℝ, 0 < r → ∃ μ : C(Circle, ↥Q.complement),
        IsMeridianLoop (standardOrientation 3) Q.image (Q.curve i) univ μ ∧
          ∀ t : ℝ, (μ (Circle.exp (2 * π * t)) : E3) = x ((r : ℂ) * unitPoint t)) →
      (∀ᶠ r : ℝ in 𝓝[>] 0, HasLogShift (fun t => F₀ (x ((r : ℂ) * unitPoint t))) m) → k i = m := by
    intro i x m hx hev
    obtain ⟨r, hr, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨μ, hμ, hμt⟩ := hx r hr0
    have hd₁ := Q.areDisjointLoops_of_isMeridianLoop hμ
    have h := hkχ μ _ hd₁ fun t => rfl
    rw [planarWindingHom_loopHomologyClass hf (k := m) (by simpa [f, hμt] using hr),
      Finset.sum_eq_single i (fun j _ hji => by
        rw [Q.linkingNumber_isMeridianLoop hμ j (hd₁ j), if_neg hji, zero_smul]) (by simp),
      Q.linkingNumber_isMeridianLoop hμ i (hd₁ i), if_pos rfl, one_smul] at h
    exact h.symm
  -- the circles of zeros of the first presentation
  have hkC : ∀ j : Fin C.numComponents,
      k (Fin.castAdd KC.numComponents (Fin.natAdd F.toLink.numComponents j)) = -1 := fun j => by
    set i := Fin.castAdd KC.numComponents (Fin.natAdd F.toLink.numComponents j) with hi
    have hcurve : Q.curve i = C.curve j :=
      (Link.withLocus_curve_castAdd hKCoff _).trans (Link.withLocus_curve_natAdd hc.2.2.2.1 j)
    obtain ⟨x, D, hxc, hx0, hxD, hpos, hxoff, hμ⟩ := Q.exists_meridian_disc i
    rw [hcurve] at hx0 hpos
    have hxO : ∀ z, x z ∈ O := fun z => by
      rcases eq_or_ne z 0 with rfl | hz
      · rw [hx0]
        refine hO.2 ⟨hc.2.2.2.1 j 0, fun e => ?_, fun e => ?_⟩ <;>
          obtain ⟨i', u, hu⟩ := hmemI e
        · exact hKC i' _ j 0 ((hψK i' u).symm.trans
            (congrArg (fun x => ψ (toSphereThree x)) hu))
        · exact hCC i' u j 0 ((hψC'' i' u).symm.trans
            (congrArg (fun x => ψ (toSphereThree x)) hu))
      · exact hQO (hxoff z hz)
    obtain ⟨v₀, W₀, hv₀, hW₀, hWd, hWpos⟩ := hc.2.2.2.2.2.2 j 0
    have hp0 := hc.2.2.2.1 j 0
    have hV0 : V (C.curve j 0) = v₀ :=
      pullVector_eq_of_differential (g.isLocalDiffeomorphAt_exterior hp0) hv₀
    have hWe : W =ᶠ[𝓝 (C.curve j 0)] W₀ := by
      filter_upwards [hW₀, F.toLink.isCompact_image.isClosed.isOpen_compl.mem_nhds hp0]
          with y hy hyL
      exact pullVector_eq_of_differential (g.isLocalDiffeomorphAt_exterior hyL) hy
    have hW0 : W (C.curve j 0) = 0 :=
      pullVector_eq_of_differential (g.isLocalDiffeomorphAt_exterior hp0) (by
        rw [map_zero]; exact (hc.2.2.2.2.1 j 0).symm)
    refine hcoef i x (-1) hμ ?_
    refine (eventually_hasLogShift_acrossCoord (a := fun z => V (x z)) (c := fun z => Z (1, x z))
      (b := fun z => W (x z)) (D := (fderiv ℝ W₀ (C.curve j 0)).comp D) (U := univ) univ_mem
      (fun z _ => ((hVc (hO.1 (hxO z)).1).comp hxc.continuousAt).continuousWithinAt)
      (hZc.comp (continuous_const.prodMk hxc).continuousOn fun z _ => ⟨mem_univ _, hxO z⟩)
      (fun z _ => ((hWc (hO.1 (hxO z)).1).comp hxc.continuousAt).continuousWithinAt)
      ((hx0.symm ▸ hWd.hasFDerivAt.congr_of_eventuallyEq hWe :
        HasFDerivAt W (fderiv ℝ W₀ (C.curve j 0)) (x 0)).comp 0 hxD)
      (by simp only [hx0, hW0]) (hVZ _ (hxO 0)) (by
        simp only [hx0, hV0]
        exact hWpos _ _ hpos)).mono fun r hr => ?_
    have h := hr.conjugate
    simp only [conj_acrossCoord] at h
    exact h
  -- the carried cores and zeros of the other presentation
  have hone : ∀ (m : Fin KC.numComponents) (DW : E3 →L[ℝ] E3),
      pullVector (ψ ∘ toSphereThree) w' (KC.curve m 0) = 0 →
      HasFDerivAt (pullVector (ψ ∘ toSphereThree) w') DW (KC.curve m 0) →
      (∀ a b, 0 < tripleProduct (deriv (KC.curve m) 0) a b →
        0 < tripleProduct (A (0, KC.curve m 0)) (DW a) (DW b)) →
      k (Fin.natAdd LC.numComponents m) = 1 := by
    intro m DW hzero hDW hDpos
    set i := Fin.natAdd LC.numComponents m with hi
    have hcurve : Q.curve i = KC.curve m := Link.withLocus_curve_natAdd _ _
    obtain ⟨x, D, hxc, hx0, hxD, hpos, hxoff, hμ⟩ := Q.exists_meridian_disc i
    rw [hcurve] at hx0 hpos
    have hxLC : ∀ z, x z ∉ F.toLink.image ∧ x z ∉ C.image := fun z => by
      rcases eq_or_ne z 0 with rfl | hz
      · rw [hx0]
        exact ⟨fun e => hKCoff m 0 ((Link.mem_image_withLocus _).2 (.inl e)),
          fun e => hKCoff m 0 ((Link.mem_image_withLocus _).2 (.inr e))⟩
      · exact ⟨(hQm.1 (hxoff z hz)).1, (hQm.1 (hxoff z hz)).2.1⟩
    refine hcoef i x 1 hμ ((eventually_hasLogShift_acrossCoord_homotopy
      (A := fun q => A (q.1, x q.2)) (B := fun q => Z (q.1, x q.2)) (w := fun z => W (x z))
      (b := fun z => pullVector (ψ ∘ toSphereThree) w' (x z)) (D := DW.comp D) (U := univ)
      univ_mem
      (hAc.comp (continuous_fst.prodMk (hxc.comp continuous_snd)).continuousOn
        fun q _ => ⟨mem_univ _, (hxLC q.2).1⟩)
      (fun z _ => ((hWc (hxLC z).1).comp hxc.continuousAt).continuousWithinAt)
      (fun z _ => ((continuousAt_pullVector (g.isLocalDiffeomorphAt_exterior (hxLC z).1)
        hc'.1).comp hxc.continuousAt).continuousWithinAt)
      (fun s _ z _ => g.pullVector_punctureField_ne_zero rfl h0 s (hxLC z).1)
      (fun z _ => by rw [hA1 (hxLC z).1]; exact hVW (hxLC z).1 (hxLC z).2)
      (hZc.comp (continuous_fst.prodMk (hxc.comp continuous_snd)).continuousOn
        fun q hq => ⟨mem_univ _, hQO (hxoff q.2 hq.2.2)⟩)
      (fun s hs z hz => hZli s hs _ (hQO (hxoff z hz.2))) (fun z hz => ?_)
      ((hx0.symm ▸ hDW :
        HasFDerivAt (pullVector (ψ ∘ toSphereThree) w') DW (x 0)).comp 0 hxD)
      (by simp only [hx0, hzero]) (by
        simp only [hx0]
        exact hDpos _ _ hpos)).mono fun r hr => ?_)
    · obtain ⟨h1, -, h2, -⟩ := hQm.1 (hxoff z hz.2)
      simp only [hZ]
      rw [(hB0 _ (hθO (hQO (hxoff z hz.2)))).1]
      exact htr _ h1 h2
    · simp only [hA1 (hxLC _).1] at hr
      exact hr
  have hkK : ∀ j : Fin K.numComponents,
      k (Fin.natAdd LC.numComponents (Fin.castAdd C''.numComponents j)) = 1 := fun j => by
    obtain ⟨hzero, DW, hDW, hvol⟩ := g.exists_hasFDerivAt_core g' hc' (i := j) (hd j 0)
    have hcurve : KC.curve (Fin.castAdd C''.numComponents j) = K.curve j :=
      Link.withLocus_curve_castAdd _ _
    have hv0 := (g.pullVector_coreMap g' hc' (i := j) (p := (0, 0))
      (by simpa using hd j 0) (by simp)).1
    have hder : deriv (K.curve j) 0 = fderiv ℝ (g.coreMap g' j) (0, 0) (1, 0) := by
      rw [show K.curve j = g.coreMap g' j ∘ fun y : ℝ => (id y, (0 : ℂ)) from rfl]
      exact (((g.contDiffAt_coreMap g' (i := j) (p := (0, 0))
        (by simpa using hd j 0)).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_id 0).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ)))).deriv
    refine hone _ DW (by rw [hcurve]; exact hzero) (by rw [hcurve]; exact hDW) fun a b hab => ?_
    rw [hcurve] at hab ⊢
    rw [hA0 (hKL j 0)]
    show 0 < tripleProduct (pullVector _ _ (g.coreMap g' j (0, 0))) _ _
    rw [hvol, hv0, ← hder]
    exact hab
  have hkC'' : ∀ j : Fin C''.numComponents,
      k (Fin.natAdd LC.numComponents (Fin.natAdd K.numComponents j)) = 1 := fun j => by
    have hcurve : KC.curve (Fin.natAdd K.numComponents j) = C''.curve j :=
      Link.withLocus_curve_natAdd _ _
    have hL0 := hC''L j 0
    have hK0 := hdisj0 j 0
    have hθcur : ∀ t, θ (C''.curve j t) = C'.curve j t := fun t =>
      g'.transition_transition g (hc'.2.2.2.1 j t) (hdC j t)
    obtain ⟨v₀, W₀, hv₀, hW₀, hWd, hWpos⟩ := hc'.2.2.2.2.2.2 j 0
    have hp0 := hc'.2.2.2.1 j 0
    have hWz : W₀ (C'.curve j 0) = 0 := by
      refine (bijective_differential (g'.isLocalDiffeomorphAt_exterior hp0) (by simp)).1 ?_
      rw [hW₀.self_of_nhds, map_zero]
      exact hc'.2.2.2.2.1 j 0
    have hθd : HasFDerivAt θ (fderiv ℝ θ (C''.curve j 0)) (C''.curve j 0) :=
      ((g'.contDiffAt_transition g hL0 (hdom hL0 hK0)).1.differentiableAt (by simp)).hasFDerivAt
    have hW0θ : HasFDerivAt (fun x => W₀ (θ x))
        ((fderiv ℝ W₀ (C'.curve j 0)).comp (fderiv ℝ θ (C''.curve j 0))) (C''.curve j 0) :=
      (show HasFDerivAt W₀ (fderiv ℝ W₀ (C'.curve j 0)) (θ (C''.curve j 0)) by
        rw [hθcur]; exact hWd.hasFDerivAt).comp _ hθd
    have hφd : HasFDerivAt (fun x => fderiv ℝ φ (θ x))
        ((fderiv ℝ (fderiv ℝ φ) (C'.curve j 0)).comp (fderiv ℝ θ (C''.curve j 0)))
        (C''.curve j 0) :=
      (show HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (C'.curve j 0)) (θ (C''.curve j 0)) by
        rw [hθcur]
        exact (((g.contDiffAt_transition g' hp0 (hdC j 0)).1.fderiv_right (m := 1)
          (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).hasFDerivAt).comp _ hθd
    have hev : pullVector (ψ ∘ toSphereThree) w' =ᶠ[𝓝 (C''.curve j 0)]
        fun x => fderiv ℝ φ (θ x) (W₀ (θ x)) := by
      have hc₀ : ContinuousAt θ (C''.curve j 0) := hθd.continuousAt
      have h1 : ∀ᶠ x in 𝓝 (C''.curve j 0),
          differential (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree) (θ x) (W₀ (θ x)) =
            (w' (ψ' (toSphereThree (θ x))) : E3) :=
        hc₀.eventually (p := fun y => differential (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree) y (W₀ y) =
          (w' (ψ' (toSphereThree y)) : E3)) (by rw [hθcur 0]; exact hW₀)
      filter_upwards [h1, (F.toLink.isCompact_image.isClosed.union
        K.isCompact_image.isClosed).isOpen_compl.mem_nhds (fun h => h.elim hL0 hK0)] with x hx hxO'
      have hxL : x ∉ F.toLink.image := fun e => hxO' (.inl e)
      have hxK : x ∉ K.image := fun e => hxO' (.inr e)
      rw [← htr w' hxL hxK, pullVector_eq_of_differential
        (g'.isLocalDiffeomorphAt_exterior (hθm hxL hxK).1) hx]
    have hzero : pullVector (ψ ∘ toSphereThree) w' (C''.curve j 0) = 0 := by
      rw [hev.self_of_nhds]
      simp only [hθcur, hWz, map_zero]
    refine hone _ ((fderiv ℝ φ (C'.curve j 0)).comp
      ((fderiv ℝ W₀ (C'.curve j 0)).comp (fderiv ℝ θ (C''.curve j 0))))
      (by rw [hcurve]; exact hzero)
      (by
        rw [hcurve]
        refine ((hφd.clm_apply hW0θ).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
          ).congr_of_eventuallyEq hev
        simp [hθcur, hWz]) fun a b hab => ?_
    rw [hcurve] at hab ⊢
    have hder : deriv (C'.curve j) 0 = fderiv ℝ θ (C''.curve j 0) (deriv (C''.curve j) 0) := by
      have h := hθd.comp_hasDerivAt (0 : ℝ) ((C''.smooth j).differentiable (by simp) 0).hasDerivAt
      rw [show θ ∘ C''.curve j = C'.curve j from funext hθcur] at h
      exact h.deriv
    have hdθ := (g.det_fderiv_transition_pos g' hL0 (hdom hL0 hK0)).2
    have hpos' : 0 < tripleProduct (deriv (C'.curve j) 0) (fderiv ℝ θ (C''.curve j 0) a)
        (fderiv ℝ θ (C''.curve j 0) b) := by
      have h := CircleSurgery.tripleProduct_map (fderiv ℝ θ (C''.curve j 0)).toLinearMap
        (deriv (C''.curve j) 0) a b
      simp only [ContinuousLinearMap.coe_coe] at h
      rw [hder, h]
      exact mul_pos hdθ hab
    have hv₀' : pullVector (ψ' ∘ toSphereThree) (fun q => v' q) (C'.curve j 0) = v₀ :=
      pullVector_eq_of_differential (g'.isLocalDiffeomorphAt_exterior hp0) hv₀
    have hAv : A (0, C''.curve j 0) = fderiv ℝ φ (C'.curve j 0) v₀ := by
      rw [hA0 hL0, ← htr (fun q => v' q) hL0 hK0, hθcur, hv₀']
    have h := CircleSurgery.tripleProduct_map (fderiv ℝ φ (C'.curve j 0)).toLinearMap v₀
      (fderiv ℝ W₀ (C'.curve j 0) (fderiv ℝ θ (C''.curve j 0) a))
      (fderiv ℝ W₀ (C'.curve j 0) (fderiv ℝ θ (C''.curve j 0) b))
    simp only [ContinuousLinearMap.coe_coe] at h
    simp only [hAv, ContinuousLinearMap.comp_apply]
    rw [h]
    exact mul_pos (g'.det_fderiv_transition_pos g hp0 (hdC j 0)).2 (hWpos _ _ hpos')
  set d : Fin F.numComponents → ℤ :=
    fun i => k (Fin.castAdd KC.numComponents (Fin.castAdd C.numComponents i)) with hdd
  have hdisj : ∀ {γ : ℝ → E3}, ContDiff ℝ 1 γ → Periodic γ 1 → ∀ (G : Link),
      (∀ t, γ t ∉ G.image) → ∀ i, AreDisjointLoops γ (G.curve i) := fun hs hp G h i =>
    ⟨hs, (G.smooth i).of_le (by simp), hp, G.periodic i,
      fun t u e => h t (mem_iUnion.2 ⟨i, u, e.symm⟩)⟩
  have hsum : ∀ (γ : ℝ → E3) (hγ : ∀ i, AreDisjointLoops γ (Q.curve i))
      (h1 : ∀ i, AreDisjointLoops γ (F.toLink.curve i)) (h2 : ∀ i, AreDisjointLoops γ (C.curve i))
      (h3 : ∀ i, AreDisjointLoops γ (K.curve i)) (h4 : ∀ i, AreDisjointLoops γ (C''.curve i)),
      ∑ i, Canon.linkingNumber (hγ i) * k i =
        ∑ i, Canon.linkingNumber (h1 i) * d i - ∑ i, Canon.linkingNumber (h2 i) +
          (∑ i, Canon.linkingNumber (h3 i) + ∑ i, Canon.linkingNumber (h4 i)) := by
    intro γ hγ h1 h2 h3 h4
    refine (Fin.sum_univ_add (a := LC.numComponents) (b := KC.numComponents) _).trans ?_
    rw [show ∀ e : Fin LC.numComponents → ℤ, ∑ i, e i =
        ∑ i : Fin F.toLink.numComponents, e (Fin.castAdd C.numComponents i) +
          ∑ i : Fin C.numComponents, e (Fin.natAdd F.toLink.numComponents i) from fun e =>
        Fin.sum_univ_add e,
      show ∀ e : Fin KC.numComponents → ℤ, ∑ i, e i =
        ∑ i : Fin K.numComponents, e (Fin.castAdd C''.numComponents i) +
          ∑ i : Fin C''.numComponents, e (Fin.natAdd K.numComponents i) from fun e =>
        Fin.sum_univ_add e, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_) <;>
      refine Finset.sum_congr rfl fun i _ => ?_
    · congr 2
      exact (Link.withLocus_curve_castAdd hKCoff _).trans
        (Link.withLocus_curve_castAdd hc.2.2.2.1 i)
    · rw [hkC, mul_neg_one]
      congr 2
      exact (Link.withLocus_curve_castAdd hKCoff _).trans (Link.withLocus_curve_natAdd hc.2.2.2.1 i)
    · rw [hkK, mul_one]
      congr 1
      exact (Link.withLocus_curve_natAdd hKCoff _).trans (Link.withLocus_curve_castAdd hdisj0 i)
    · rw [hkC'', mul_one]
      congr 1
      exact (Link.withLocus_curve_natAdd hKCoff _).trans (Link.withLocus_curve_natAdd hdisj0 i)
  -- windings read in the other space are kept
  have hmap : ∀ (γ : ℝ → E3), Continuous γ → Periodic γ 1 → (∀ t, γ t ∈ Q.complement) →
      ∀ m, HasLogShift (fun t => acrossCoord
          (pullVector (ψ' ∘ toSphereThree) (fun q => v q) (θ (γ t)))
          (pullVector (ψ' ∘ toSphereThree) w (θ (γ t))) (B (1, θ (γ t)))) m →
        HasLogShift (fun t => F₀ (γ t)) m := by
    intro γ hγ hγp hmem m hm
    have h1 : ∀ t, γ t ∉ F.toLink.image := fun t => (hQm.1 (hmem t)).1
    have h2 : ∀ t, γ t ∉ K.image := fun t => (hQm.1 (hmem t)).2.2.1
    have hθγ : Continuous fun t => θ (γ t) := continuous_iff_continuousAt.2 fun t =>
      (hθc (h1 t) (h2 t)).comp hγ.continuousAt
    have hpc : ∀ {s : ∀ q : M, TangentSpace (𝓡 3) q},
        (Continuous fun q => (⟨q, s q⟩ : TangentBundle (𝓡 3) M)) →
          Continuous fun t => pullVector (ψ' ∘ toSphereThree) s (θ (γ t)) := fun hs =>
      continuous_iff_continuousAt.2 fun t =>
        (continuousAt_pullVector (g'.isLocalDiffeomorphAt_exterior (hθm (h1 t) (h2 t)).1) hs).comp
          (f := fun t => θ (γ t)) hθγ.continuousAt
    have h := hasLogShift_acrossCoord_map (hpc v.continuous_toFun) (hpc hc.1)
      (hB.comp_continuous (f := fun t => ((1 : ℝ), θ (γ t))) (continuous_const.prodMk hθγ)
        fun t => ⟨mem_univ _, hθO (hQO (hmem t))⟩)
      (fun t => by simp only [hγp t]) (fun t => by simp only [hγp t])
      (fun t => by simp only [Function.comp_apply, hγp t]) (D := fun t => fderiv ℝ φ (θ (γ t)))
      (continuous_iff_continuousAt.2 fun t => (hDc (h1 t) (h2 t)).comp hγ.continuousAt)
      (fun t => by simp only [hγp t]) (fun t => hdet (h1 t) (h2 t))
      (fun t => (hpair (hmem t)).1) (fun t => (hpair (hmem t)).2) hm
    simp only [fun t => htr (fun q => v q) (h1 t) (h2 t), fun t => htr w (h1 t) (h2 t)] at h
    exact h
  -- the old tubes off the carried cores and zeros
  have hτoff : ∀ l t (z : ℂ), ‖z‖ ≤ δ → τ l (t, z) ∉ C.image ∧ τ l (t, z) ∉ K.image ∧
      τ l (t, z) ∉ C''.image := by
    intro l t z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · have hcore : τ l (t, 0) ∈ F.toLink.image := mem_iUnion.2 ⟨l, t, (g.tubes.core l t).symm⟩
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> obtain ⟨j, u, hu⟩ := hmemI e
      exacts [hc.2.2.2.1 j u (hu ▸ hcore), hKL j u (hu ▸ hcore), hC''L j u (hu ▸ hcore)]
    · obtain ⟨r, b, hr, rfl⟩ := exists_eq_mul_unitPoint hz0
      have e0 : ψ (toSphereThree (τ l (t, (r : ℂ) * unitPoint b))) =
          σ l (b, (r : ℂ) * unitPoint t) := (g.gluing l b t r hr).symm
      have hn : ‖(r : ℂ) * unitPoint t‖ ≤ δ := by
        rwa [norm_mul, norm_unitPoint] at hz ⊢
      refine ⟨hc.apply_notMem_locus g t hz0 (hz.trans_lt hδ1), fun e => ?_, fun e => ?_⟩ <;>
        obtain ⟨j, u, hu⟩ := hmemI e <;>
        have e1 := (congrArg (fun x => ψ (toSphereThree x)) hu).trans e0
      · rw [hψK] at e1
        exact hin l b _ hn (mem_insert_of_mem _ (mem_iUnion.2 ⟨j, _, e1⟩))
      · rw [hψC''] at e1
        exact hav l b _ hn j u e1.symm
  have hT1 : ∀ l, tubeSign (fun p => g'.coreMap g l (p.1, squeeze δ p.2)) = 1 := fun l =>
    g'.tubeSign_coresTube g (hd' l 0) hδ
  refine ⟨d, fun l => ?_, fun l => ?_⟩
  · -- the winding along a longitude of the link
    obtain ⟨hzero, DW, hDW, hvol⟩ := g'.exists_hasFDerivAt_core g hc (i := l) (hd' l 0)
    set T : ℝ × ℂ → E3 := fun p => g'.coreMap g l (p.1, squeeze δ p.2) with hTdef
    let x' : ℂ → E3 := fun z => T (0, z)
    have hx'c : Continuous x' := (hT.smooth l).continuous.comp (by fun_prop)
    have hx'0 : x' 0 = g'.coreMap g l (0, 0) := by simp [x', hTdef, squeeze_zero]
    have hx'off : ∀ z, x' z ∉ F'.toLink.image ∪ C'.image := fun z h => by
      obtain ⟨h1, h2, -⟩ := g'.exteriorCoord_spec (hin l (-tubeSign (τ l) * 0) _
        (norm_squeeze_lt hδ z).le)
      rcases h with h | h
      · exact h1 h
      · obtain ⟨j, u, hu⟩ := hmemI h
        refine hav l (-tubeSign (τ l) * 0) _ (norm_squeeze_lt hδ z).le j u ?_
        rw [hu]
        exact h2.symm
    let J : ℂ →L[ℝ] ℝ × ℂ := (0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ)
    have hx'D : HasFDerivAt x' ((fderiv ℝ T (0, 0)).comp J) 0 :=
      ((hT.smooth l).differentiable (by simp) (0, (0 : ℂ))).hasFDerivAt.comp (0 : ℂ)
        (f := fun z : ℂ => ((0 : ℝ), z)) J.hasFDerivAt
    have hlp : g'.coreMap g l (0, 0) ∉ F'.toLink.image := fun e => hx'off 0 (.inl (hx'0.symm ▸ e))
    have hv0 := (g'.pullVector_coreMap g hc (i := l) (p := (0, 0))
      (by simpa using hd' l 0) (by simp)).1
    have hder : fderiv ℝ T (0, 0) (1, 0) = fderiv ℝ (g'.coreMap g l) (0, 0) (1, 0) := by
      have hl : HasDerivAt (fun s : ℝ => (s, (0 : ℂ))) (1, 0) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))
      have h1 := ((hT.smooth l).differentiable (by simp) (0, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hl
      have h2 := ((g'.contDiffAt_coreMap g (i := l) (p := (0, 0))
        (by simpa using hd' l 0)).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hl
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => by
        simp [Function.comp, squeeze_zero])).unique h2
    have hTpos := (hT.tubeSign_mul_tripleProduct_pos l (0, 0)).2
    rw [hT1 l, one_mul] at hTpos
    have hev := eventually_hasLogShift_acrossCoord
      (a := fun z => pullVector (ψ' ∘ toSphereThree) (fun q => v q) (x' z))
      (c := fun z => B (1, x' z)) (b := fun z => pullVector (ψ' ∘ toSphereThree) w (x' z))
      (D := DW.comp ((fderiv ℝ T (0, 0)).comp J)) (U := univ) univ_mem
      (fun z _ => ((continuousAt_pullVector (g'.isLocalDiffeomorphAt_exterior
        fun e => hx'off z (.inl e)) v.continuous_toFun).comp hx'c.continuousAt).continuousWithinAt)
      (hB.comp (continuous_const.prodMk hx'c).continuousOn fun z _ => ⟨mem_univ _, hx'off z⟩)
      (fun z _ => ((continuousAt_pullVector (g'.isLocalDiffeomorphAt_exterior
        fun e => hx'off z (.inl e)) hc.1).comp hx'c.continuousAt).continuousWithinAt)
      ((hx'0.symm ▸ hDW :
        HasFDerivAt (pullVector (ψ' ∘ toSphereThree) w) DW (x' 0)).comp 0 hx'D)
      (by simp only [hx'0, hzero]) (by
        have h := (hB0 _ (hx'off 0)).2 1 ⟨zero_le_one, le_rfl⟩
        have e : pullVector (ψ' ∘ toSphereThree) (punctureField H 1) (x' 0) =
            pullVector (ψ' ∘ toSphereThree) (fun q => v q) (x' 0) :=
          g'.pullVector_punctureField_of_apply (s := 1) hp hH1 fun e => hx'off 0 (.inl e)
        rwa [e] at h) (by
        simp only [hx'0, ContinuousLinearMap.comp_apply]
        rw [hvol, hv0, ← hder]
        exact hTpos)
    obtain ⟨r, hr, hr0, hr1⟩ := (hev.and (Ioo_mem_nhdsGT one_half_pos)).exists
    set ρ : ℝ := δ * (√(1 + r ^ 2))⁻¹ * r with hρdef
    have hρ : 0 < ρ := by positivity
    have hρ2 : √2 * ρ ≤ δ := by
      have h1 : (√(1 + r ^ 2))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg r)))
      have h2 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
      calc √2 * ρ ≤ 2 * (δ * 1 * r) := by
            rw [hρdef]; gcongr
        _ ≤ δ := by nlinarith
    have hρδ : ρ ≤ δ := le_trans (le_mul_of_one_le_left hρ.le
      (Real.one_le_sqrt.2 one_le_two)) hρ2
    have hsq : ∀ t, squeeze δ ((r : ℂ) * unitPoint t) = (ρ : ℂ) * unitPoint t := fun t => by
      rw [squeeze_eq hδ, norm_mul, norm_unitPoint, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Complex.real_smul, hρdef]
      push_cast
      ring
    let γ : ℝ → E3 := fun t => τ l (t, (ρ : ℂ))
    have hγs : ContDiff ℝ 1 γ :=
      ((g.tubes.smooth l).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hγp : Periodic γ 1 := fun t => g.tubes.periodic l t _
    have hρn : ‖(ρ : ℂ)‖ ≤ δ := by rwa [Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have hγL : ∀ t, γ t ∉ F.toLink.image := fun t =>
      g.tubes.apply_notMem_image t (Complex.ofReal_ne_zero.2 hρ.ne')
    have hγm : ∀ t, γ t ∈ Q.complement := fun t => hQm.2 ⟨hγL t, hτoff l t _ hρn⟩
    have hθγ : ∀ t, θ (γ t) = x' ((r : ℂ) * unitPoint t) := fun t => by
      show g'.exteriorCoord (ψ (toSphereThree (τ l (t, (ρ : ℂ))))) =
        g'.exteriorCoord (σ l (-tubeSign (τ l) * 0, squeeze δ ((r : ℂ) * unitPoint t)))
      rw [hsq, mul_zero, g.gluing l 0 t ρ hρ, unitPoint_zero, mul_one]
    have hm : HasLogShift (fun t => F₀ (γ t)) (-1) := hmap γ hγs.continuous hγp hγm _ (by
      have h := hr.conjugate
      simp only [conj_acrossCoord] at h
      simpa only [hθγ] using h)
    have e := hval γ hγs hγp hγm (hdisj hγs hγp Q fun t h => hγm t h) _ hm
    rw [hsum γ _ (hdisj hγs hγp F.toLink hγL) (hdisj hγs hγp C fun t => (hτoff l t _ hρn).1)
      (hdisj hγs hγp K fun t => (hτoff l t _ hρn).2.1)
      (hdisj hγs hγp C'' fun t => (hτoff l t _ hρn).2.2)] at e
    have hS := g.tubes.shrink (δ := fun _ => √2 * ρ) fun _ => by positivity
    have hS1 : squeeze (√2 * ρ) (1 : ℂ) = (ρ : ℂ) := by
      have h := squeeze_unitPoint (δ := √2 * ρ) (by positivity) 0
      rw [unitPoint_zero, mul_one, show √2 * ρ * (√2)⁻¹ = ρ by field_simp] at h
      exact h
    have hlon : ∀ {c : ℝ → E3} (h : AreDisjointLoops (F.toLink.curve l) c)
        (hl : AreDisjointLoops γ c), (∀ t z, ‖z‖ ≤ δ → ∀ s, τ l (t, z) ≠ c s) →
        Canon.linkingNumber hl = Canon.linkingNumber h := by
      intro c h hl hoff
      have hl' : AreDisjointLoops (fun t => τ l (t, squeeze (√2 * ρ) 1)) c := by
        simpa only [hS1] using hl
      rw [← hS.linkingNumber_longitude_eq l h hl' fun x _ t s => hoff t _
        ((norm_squeeze_lt (by positivity) _).le.trans hρ2) s]
      congr 1
      funext t
      simp only [γ, hS1]
    have eB : ∀ i, Canon.linkingNumber ((hdisj hγs hγp F.toLink hγL) i) = F.linkingMatrix l i :=
      fun i => by
        rw [← linkingNumber_longitude_of_pos hF l i hρ ((hdisj hγs hγp F.toLink hγL) i).symm,
          linkingNumber_comm]
    have eC : ∀ j, Canon.linkingNumber ((hdisj hγs hγp C fun t => (hτoff l t _ hρn).1) j) =
        Canon.linkingNumber (hk l j) := fun j => by
      rw [hlon (hk l j).symm _ fun t z hz s e => (hτoff l t z hz).1 (mem_iUnion.2 ⟨j, s, e.symm⟩),
        linkingNumber_comm]
    have eK : ∀ j, Canon.linkingNumber ((hdisj hγs hγp K fun t => (hτoff l t _ hρn).2.1) j) =
        Canon.linkingNumber (hP j l) := fun j => by
      rw [hlon (hP j l).symm _ fun t z hz s e => (hτoff l t z hz).2.1 (mem_iUnion.2 ⟨j, s, e.symm⟩),
        linkingNumber_comm]
    have eC'' : ∀ j, Canon.linkingNumber ((hdisj hγs hγp C'' fun t => (hτoff l t _ hρn).2.2) j) =
        Canon.linkingNumber (hQ j l) := fun j => by
      rw [hlon (hQ j l).symm _ fun t z hz s e => (hτoff l t z hz).2.2 (mem_iUnion.2 ⟨j, s, e.symm⟩),
        linkingNumber_comm]
    simp only [eB, eC, eK, eC''] at e
    show (∑ j : Fin K.numComponents, Canon.linkingNumber (hP j l)) +
      (∑ j : Fin C''.numComponents, Canon.linkingNumber (hQ j l)) =
      (∑ j, Canon.linkingNumber (hk l j)) - 1 - _
    linarith
  · -- the winding on a meridian read along the longitude of the carried core
    set ρ : ℝ := δ * (√2)⁻¹ with hρdef
    have hρ : 0 < ρ := by positivity
    set s := tubeSign (τ l) with hsdef
    have hs' := (g.tubes.tubeSign_mul_tripleProduct_pos l (0, 0)).1
    have hns : -s = 1 ∨ -s = -1 := by rcases hs' with h | h <;> simp [hsdef, h]
    let γ : ℝ → E3 := fun t => τ l (0, (ρ : ℂ) * unitPoint (-s * t))
    have hγe : γ = fun t => τ l (0, squeeze δ (unitPoint (-s * t))) := funext fun t => by
      simp only [γ, squeeze_unitPoint hδ, hρdef]
    have hS := g.tubes.shrink (δ := fun _ => δ) fun _ => hδ
    have hγs : ContDiff ℝ 1 γ := by
      rw [hγe]
      exact ((hS.smooth l).comp (contDiff_const.prodMk
        (contDiff_unitPoint.comp (contDiff_const.mul contDiff_id)))).of_le (by simp)
    have hγp : Periodic γ 1 := fun t => by
      simp only [γ]
      rcases hns with h | h
      · simp only [h, one_mul, unitPoint_periodic t]
      · simp only [h, show (-1 : ℝ) * (t + 1) = -1 * t - 1 by ring, unitPoint_periodic.sub_eq]
    have hρn : ∀ t, ‖(ρ : ℂ) * unitPoint t‖ ≤ δ := fun t => by
      have h := (norm_squeeze_lt hδ (unitPoint t)).le
      rwa [squeeze_unitPoint hδ] at h
    have hγL : ∀ t, γ t ∉ F.toLink.image := fun t =>
      g.tubes.apply_notMem_image 0 (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne')
        (unitPoint_ne_zero _))
    have hγm : ∀ t, γ t ∈ Q.complement := fun t => hQm.2 ⟨hγL t, hτoff l 0 _ (hρn _)⟩
    have hθγ : ∀ t, θ (γ t) = g'.coreMap g l (t, squeeze δ 1) := fun t => by
      show g'.exteriorCoord (ψ (toSphereThree (τ l (0, (ρ : ℂ) * unitPoint (-s * t))))) =
        g'.exteriorCoord (σ l (-s * t, squeeze δ 1))
      rw [← g.gluing l _ 0 ρ hρ, ← unitPoint_zero, squeeze_unitPoint hδ]
    have hγO := fun t => hθO (hQO (hγm t))
    have hγc : Continuous fun t => θ (γ t) := by
      simp only [hθγ]
      exact (hT.smooth l).continuous.comp (by fun_prop : Continuous fun t : ℝ => (t, (1 : ℂ)))
    have hθp : Periodic (fun t => θ (γ t)) 1 := fun t => by simp only [hγp t]
    have hne : ∀ t, acrossCoord (pullVector (ψ' ∘ toSphereThree) (fun q => v q) (θ (γ t)))
        (pullVector (ψ' ∘ toSphereThree) w (θ (γ t))) (B (1, θ (γ t))) ≠ 0 := fun t =>
      acrossCoord_ne_zero (hpair (hγm t)).1 (hpair (hγm t)).2
    obtain ⟨m, hm⟩ := exists_hasLogShift
      (f := fun t => acrossCoord (pullVector (ψ' ∘ toSphereThree) (fun q => v q) (θ (γ t)))
        (pullVector (ψ' ∘ toSphereThree) w (θ (γ t))) (B (1, θ (γ t))))
      (continuous_acrossCoord
        (continuous_iff_continuousAt.2 fun t => (continuousAt_pullVector
          (g'.isLocalDiffeomorphAt_exterior fun e => hγO t (.inl e)) v.continuous_toFun).comp
            (f := fun t => θ (γ t)) hγc.continuousAt)
        (continuous_iff_continuousAt.2 fun t => (continuousAt_pullVector
          (g'.isLocalDiffeomorphAt_exterior fun e => hγO t (.inl e)) hc.1).comp
            (f := fun t => θ (γ t)) hγc.continuousAt)
        (hB.comp_continuous (f := fun t => ((1 : ℝ), θ (γ t))) (continuous_const.prodMk hγc)
          fun t => ⟨mem_univ _, hγO t⟩))
      (fun t => by simp only [hγp t]) hne
    have hm' : HasLogShift (fun t => F₀ (γ t)) m := hmap γ hγs.continuous hγp hγm _ hm
    have e := hval γ hγs hγp hγm (hdisj hγs hγp Q fun t h => hγm t h) _ hm'
    rw [hsum γ _ (hdisj hγs hγp F.toLink hγL) (hdisj hγs hγp C fun t => (hτoff l 0 _ (hρn _)).1)
      (hdisj hγs hγp K fun t => (hτoff l 0 _ (hρn _)).2.1)
      (hdisj hγs hγp C'' fun t => (hτoff l 0 _ (hρn _)).2.2)] at e
    have hlk0 : ∀ {c : ℝ → E3} (hl : AreDisjointLoops γ c),
        (∀ z : ℂ, ‖z‖ ≤ δ → ∀ u, τ l (0, z) ≠ c u) → Canon.linkingNumber hl = 0 := by
      intro c hl hoff
      have hl' : AreDisjointLoops (fun t => τ l (0, squeeze δ (unitPoint (-s * t)))) c := by
        rwa [hγe] at hl
      rw [← hS.linkingNumber_circle_eq_zero l hns hl' fun z _ u => hoff _
        (norm_squeeze_lt hδ z).le u]
      congr 1
    obtain ⟨μ, hμ, hμt⟩ := hS.exists_circle_meridian l
    rw [g.tubes.tubeSign_shrink l hδ, ← hsdef] at hμt
    have hμd := F.toLink.areDisjointLoops_of_isMeridianLoop hμ
    have eL : ∀ i, Canon.linkingNumber ((hdisj hγs hγp F.toLink hγL) i) =
        -(if i = l then 1 else 0) :=
      fun i => by
        have e' : γ = fun t : ℝ => (μ (Circle.exp (2 * π * (((-1 : ℤ) : ℝ) * t))) : E3) :=
          funext fun t => by
            rw [hμt, hγe]
            show τ l (0, squeeze δ _) = τ l (0, squeeze δ _)
            congr 4
            push_cast
            ring
        have h2 := hdisj hγs hγp F.toLink hγL i
        rw [e'] at h2
        rw [← F.toLink.linkingNumber_isMeridianLoop hμ i (hμd i), ← neg_one_mul,
          ← linkingNumber_comp_sense (Or.inr rfl) (hμd i) h2]
        congr 1
    have eC : ∀ j, Canon.linkingNumber ((hdisj hγs hγp C
        fun t => (hτoff l 0 _ (hρn _)).1) j) = 0 :=
      fun j => hlk0 _ fun z hz u e => (hτoff l 0 z hz).1 (mem_iUnion.2 ⟨j, u, e.symm⟩)
    have eK : ∀ j, Canon.linkingNumber ((hdisj hγs hγp K
        fun t => (hτoff l 0 _ (hρn _)).2.1) j) = 0 :=
      fun j => hlk0 _ fun z hz u e => (hτoff l 0 z hz).2.1 (mem_iUnion.2 ⟨j, u, e.symm⟩)
    have eC'' : ∀ j, Canon.linkingNumber ((hdisj hγs hγp C''
        fun t => (hτoff l 0 _ (hρn _)).2.2) j) = 0 :=
      fun j => hlk0 _ fun z hz u e => (hτoff l 0 z hz).2.2 (mem_iUnion.2 ⟨j, u, e.symm⟩)
    simp only [eL, eC, eK, eC'', Finset.sum_const_zero, sub_zero, add_zero, neg_mul,
      Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at e
    simp only [hθγ] at hm
    rw [g.intCast_linking_longitude_eq g' hc hc' hp
      hH hH0 hH1 hd' hδ hδ1 hin hT hav hB hB0 l (hX l) (hY l) hm, e]
    simp [ZMod.neg_eq_self_mod_two]

end SpatialFramedLink

end Canon

end
