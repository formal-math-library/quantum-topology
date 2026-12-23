import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CollisionTimes
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Isotopy classes of framed links of space and of the three-sphere

Every framed link of the sphere is isotopic to the image of one of space, and the images of two
framed links of space are isotopic exactly when the links are isotopic without regard to the
directions of their components.

## Main results

* `Canon.SpatialFramedLink.exists_isIsotopic_toSphereLink`
* `Canon.SpatialFramedLink.isIsotopic_toSphereLink_iff`
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace Canon.SpatialFramedLink

private abbrev Space := EuclideanSpace ℝ (Fin 3)

lemma curveVelocity_space (c : ℝ → Space) (t : ℝ) : curveVelocity 𝓘(ℝ, Space) c t = deriv c t := by
  rw [curveVelocity, mfderiv_eq_fderiv]
  exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := c) (x := t)

lemma contMDiff_point_vector {c v : ℝ × ℝ → Space} (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space).tangent ∞
      (fun p => (⟨c p, v p⟩ : TangentBundle 𝓘(ℝ, Space) Space)) :=
  (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, Space)) (n := ∞)).comp
    (contMDiff_iff_contDiff.2 (hc.prodMk hv) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space × Space) ∞ _)

/-- Reversing components does not change the framed link in the manifold. -/
theorem isIsotopic_toFramedLink_reverseComponents (F : SpatialFramedLink)
    (r : Fin F.numComponents → Bool) :
    (F.reverseComponents r).toFramedLink.IsIsotopic F.toFramedLink := by
  refine .rel _ _ (.of_band_eq (Equiv.refl _) r fun i t => ?_)
  show (⟨F.curve i _, F.framing i _⟩ : TangentBundle 𝓘(ℝ, Space) Space) =
    ⟨if r i then F.curve i (-t) else F.curve i t, if r i then F.framing i (-t) else F.framing i t⟩
  refine congrArg₂ (fun x y => (⟨x, y⟩ : TangentBundle 𝓘(ℝ, Space) Space)) ?_ ?_ <;>
    exact apply_ite _ (r i = true) (-t) t

/-- Ambient isotopy of framed links gives isotopy by a family. -/
theorem isIsotopic_toFramedLink {F G : SpatialFramedLink} (h : F.IsIsotopic G) :
    F.toFramedLink.IsIsotopic G.toFramedLink := by
  obtain ⟨e, ψ, g, H, K⟩ := h
  have hψ : ∀ s, ContDiff ℝ ∞ (ψ.toFun s) := fun s =>
    ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have himm : ∀ s x, Function.Injective (fderiv ℝ (ψ.toFun s) x) := fun s x a b hab => by
    have hinv : ContDiff ℝ ∞ (ψ.invFun s) := ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
    have h2 := (hinv.differentiable (by simp) _).hasFDerivAt.comp x
      ((hψ s).differentiable (by simp) x).hasFDerivAt
    rw [show ψ.invFun s ∘ ψ.toFun s = id from funext (ψ.left_inv s)] at h2
    have e2 := DFunLike.congr_fun (h2.unique (hasFDerivAt_id _))
    exact (e2 a).symm.trans ((congrArg _ hab).trans (e2 b))
  -- the ambient isotopy moves the link by a family
  let Φ : Fin F.numComponents → ℝ × ℝ → TangentBundle 𝓘(ℝ, Space) Space := fun i p =>
    ⟨ψ.toFun p.1 (F.curve i p.2), fderiv ℝ (ψ.toFun p.1) (F.curve i p.2) (F.framing i p.2)⟩
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space).tangent ∞ (Φ i) := fun i => by
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => F.curve i p.2 := (F.smooth i).comp contDiff_snd
    exact contMDiff_point_vector (ψ.smooth.comp (contDiff_fst.prodMk hc))
      (((ψ.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).fderiv
        (f := fun (p : ℝ × ℝ) (x : Space) => ψ.toFun p.1 x) hc (by simp)).clm_apply
          ((F.isFraming i).smooth.comp contDiff_snd))
  have hband : ∀ s, IsFramedLinkBand fun i t => Φ i (s, t) := fun s => by
    have h2 := F.toFramedLink.isFramedLinkBand.map (J := 𝓘(ℝ, Space)) (hψ s).contMDiff
      (Function.LeftInverse.injective (ψ.left_inv s))
      (fun x => by rw [mfderiv_eq_fderiv]; exact himm s x)
    have e2 : ∀ i t, tangentMap 𝓘(ℝ, Space) 𝓘(ℝ, Space) (ψ.toFun s) (F.toFramedLink.band i t) =
        Φ i (s, t) := fun i t => by
      simp only [tangentMap, SpatialFramedLink.toFramedLink, Φ, mfderiv_eq_fderiv]
      rfl
    exact (funext₂ e2) ▸ h2
  let A : FramedLink 𝓘(ℝ, Space) Space := ⟨F.numComponents, fun i t => Φ i (1, t), hband 1⟩
  have hA : F.toFramedLink.IsIsotopic A := by
    refine .rel _ _ ⟨Equiv.refl _, fun _ => false, Φ, hΦ, hband, fun i t => ?_, fun i t => rfl⟩
    have h0 : ψ.toFun 0 = id := funext ψ.map_zero
    show (⟨ψ.toFun 0 (F.curve i t), fderiv ℝ (ψ.toFun 0) (F.curve i t) (F.framing i t)⟩ :
      TangentBundle 𝓘(ℝ, Space) Space) = ⟨F.curve i t, F.framing i t⟩
    rw [h0]; simp
  -- then the framings are deformed
  choose W hW hWf hW0 hW1 using K
  let Ψ : Fin F.numComponents → ℝ × ℝ → TangentBundle 𝓘(ℝ, Space) Space := fun i p =>
    ⟨ψ.toFun 1 (F.curve i p.2), W i p.1 p.2⟩
  have hΨ : ∀ s, IsFramedLinkBand fun i t => Ψ i (s, t) := fun s => by
    have hc : ∀ i, ContDiff ℝ ∞ fun t => ψ.toFun 1 (F.curve i t) := fun i =>
      (hψ 1).comp (F.smooth i)
    refine ⟨fun i => (contMDiff_point_vector ((hc i).comp contDiff_snd) (hW i)).comp
      (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)), fun i t => ?_,
      fun i j a b hab => (hband 1).injective i j a b hab, fun i t => ?_⟩
    · exact congrArg₂ (fun x y => (⟨x, y⟩ : TangentBundle 𝓘(ℝ, Space) Space))
        (congrArg (ψ.toFun 1) (F.periodic i t)) ((hWf i s).periodic t)
    · have hne : deriv (fun u => ψ.toFun 1 (F.curve i u)) t ≠ 0 := fun h0 => by
        refine ((hband 1).independent i t).ne_zero 0 ?_
        exact (curveVelocity_space _ t).trans h0
      change LinearIndependent ℝ (M := Space) ![curveVelocity 𝓘(ℝ, Space) _ t, W i s t]
      rw [curveVelocity_space]
      refine (LinearIndependent.pair_iff' hne).2 fun a ha => (hWf i s).ne_smul_deriv t a ?_
      rw [← ha]
      exact congrArg (a • ·) (congrArg (fun c => deriv c t) (funext fun u => H i u))
  let B : FramedLink 𝓘(ℝ, Space) Space := ⟨F.numComponents, fun i t => Ψ i (1, t), hΨ 1⟩
  have hB : A.IsIsotopic B := by
    refine .rel _ _ ⟨Equiv.refl _, fun _ => false, Ψ, fun i => contMDiff_point_vector
      (((hψ 1).comp (F.smooth i)).comp contDiff_snd) (hW i), hΨ, fun i t => ?_, fun i t => rfl⟩
    exact congrArg₂ (fun x y => (⟨x, y⟩ : TangentBundle 𝓘(ℝ, Space) Space)) rfl
      (congrFun (hW0 i) t)
  -- the result is the second link with new parameters
  refine (hA.trans _ _ _ hB).trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_)
  have e3 : ∀ i t, Ψ i (1, t) = G.toFramedLink.band (e i) ((g i).toFun t) := fun i t =>
    congrArg₂ (fun x y => (⟨x, y⟩ : TangentBundle 𝓘(ℝ, Space) Space)) (H i t)
      (congrFun (hW1 i) t)
  ext p
  simp only [FramedLink.support, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩; exact ⟨e i, (g i).toFun t, (e3 i t).symm⟩
  · rintro ⟨j, t, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨w, rfl⟩ := (g i).surjective t
    exact ⟨i, w, e3 i w⟩

/-- Isotopy of unoriented framed links in space gives isotopy of framed links in the manifold. -/
theorem isIsotopic_toFramedLink_of_isIsotopicUnoriented {F G : SpatialFramedLink}
    (h : F.IsIsotopicUnoriented G) :
    F.toFramedLink.IsIsotopic G.toFramedLink := by
  obtain ⟨r, hr⟩ := h
  exact ((isIsotopic_toFramedLink_reverseComponents F r).symm _ _).trans _ _ _ (isIsotopic_toFramedLink hr)

/-- Isotopy in space, without regard to directions, gives isotopy in the sphere. -/
theorem isIsotopic_toSphereLink {F G : SpatialFramedLink} (h : F.IsIsotopicUnoriented G) :
    F.toSphereLink.IsIsotopic G.toSphereLink :=
  FramedLink.IsIsotopic.map (isIsotopic_toFramedLink_of_isIsotopicUnoriented h) contMDiff_toSphereThree
    toSphereThree_injective mfderiv_toSphereThree_injective

/-- The image misses the north pole. -/
theorem toSphereLink_ne_northPole (F : SpatialFramedLink) (i : Fin F.numComponents) (t : ℝ) :
    (F.toSphereLink.band i t).proj ≠ SphereThree.northPole :=
  toSphereThree_ne_northPole _

/-- Conversely every framed link of the sphere off the north pole is the image of one in space, so
the map matches framed links in space with exactly those links. -/
theorem exists_toSphereLink_eq (L : FramedLink (𝓡 3) SphereThree)
    (hL : ∀ i t, (L.band i t).proj ≠ SphereThree.northPole) :
    ∃ F : SpatialFramedLink, F.toSphereLink = L := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  let up : SphereThree → EuclideanSpace ℝ (Fin 4) := Subtype.val
  let c : Fin L.numComponents → ℝ → Space := fun i t =>
    stereographicExtension (up (L.band i t).proj)
  let w : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 4) := fun i t =>
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) up (L.band i t).proj (L.band i t).2
  let v : Fin L.numComponents → ℝ → Space := fun i t =>
    fderiv ℝ stereographicExtension (up (L.band i t).proj) (w i t)
  have h3 : ∀ i t, (up (L.band i t).proj) 3 ≠ 1 := fun i t h =>
    hL i t ((SphereThree.eq_northPole_iff _).2 h)
  have hval : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ up := contMDiff_coe_sphere
  have hsmooth : ∀ i, ContDiff ℝ ∞ (c i) ∧ ContDiff ℝ ∞ (v i) := fun i => by
    have h := (hval.contMDiff_tangentMap (m := ∞) (by simp)).comp (L.isFramedLinkBand.smooth i)
    have hx : ContDiff ℝ ∞ fun t => up (L.band i t).proj :=
      contMDiff_iff_contDiff.1 ((Bundle.contMDiff_proj (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) :
          EuclideanSpace ℝ (Fin 4) → Type _)).comp h)
    have hw : ContDiff ℝ ∞ (w i) := contMDiff_iff_contDiff.1
      ((contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin 4))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4))).comp h)
    refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, contDiff_iff_contDiffAt.2 fun t => ?_⟩
    · exact ContDiffAt.comp t (g := stereographicExtension) (f := fun u => up (L.band i u).proj)
        (contDiffAt_stereographicExtension (h3 i t)) hx.contDiffAt
    · refine ContDiffAt.clm_apply ?_ hw.contDiffAt
      exact ContDiffAt.comp t (g := fderiv ℝ stereographicExtension)
        ((contDiffAt_stereographicExtension (h3 i t)).fderiv_right (by simp)) hx.contDiffAt
  have hpoint : ∀ i t, toSphereThree (c i t) = (L.band i t).proj := fun i t =>
    toSphereThree_ofSphereThree (hL i t)
  have hband : ∀ i t, tangentMap 𝓘(ℝ, Space) (𝓡 3) toSphereThree ⟨c i t, v i t⟩ = L.band i t := by
    intro i t
    let A : Space →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv 𝓘(ℝ, Space) (𝓡 3) toSphereThree (c i t)).toLinearMap
    obtain ⟨a, ha⟩ := (A.injective_iff_surjective.1 (mfderiv_toSphereThree_injective _))
      (L.band i t).2
    have hτ := (contDiff_coe_toSphereThree.differentiable (by simp) (c i t)).hasFDerivAt
    have hcomp : mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (up ∘ toSphereThree) (c i t) =
        (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) up (toSphereThree (c i t))).comp
          (mfderiv 𝓘(ℝ, Space) (𝓡 3) toSphereThree (c i t)) :=
      mfderiv_comp _ (hval.mdifferentiableAt (by simp))
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hcomp
    have hid := ((differentiableAt_stereographicExtension
      (coe_toSphereThree_three_ne_one (c i t))).hasFDerivAt.comp (c i t) hτ).unique
      ((hasFDerivAt_id (c i t)).congr_of_eventuallyEq
        (f₁ := stereographicExtension ∘ fun p => (toSphereThree p).1)
        (.of_forall fun x => ofSphereThree_toSphereThree x))
    have hva : v i t = a := by
      have h1 := DFunLike.congr_fun hid a
      have h2 : w i t = fderiv ℝ (fun p => (toSphereThree p).1) (c i t) a := by
        refine Eq.trans ?_ (DFunLike.congr_fun hcomp a).symm
        show mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) up (L.band i t).proj (L.band i t).2 =
          mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) up (toSphereThree (c i t)) (A a)
        rw [ha, hpoint]
      show fderiv ℝ stereographicExtension (up (L.band i t).proj) (w i t) = a
      rw [h2, ← hpoint]
      exact h1
    exact Bundle.TotalSpace.ext (hpoint i t) (heq_of_eq ((congrArg _ hva).trans ha))
  have hind : ∀ i t, LinearIndependent ℝ ![deriv (c i) t, v i t] := fun i t => by
    have h := L.isFramedLinkBand.independent i t
    have hfun : (fun u => (L.band i u).proj) = toSphereThree ∘ c i :=
      funext fun u => (hpoint i u).symm
    let A : Space →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv 𝓘(ℝ, Space) (𝓡 3) toSphereThree (c i t)).toLinearMap
    have hvel : curveVelocity (𝓡 3) (fun u => (L.band i u).proj) t = A (deriv (c i) t) := by
      rw [hfun, curveVelocity, mfderiv_comp t (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        ((hsmooth i).1.contMDiff.mdifferentiableAt (by simp))]
      exact congrArg A (curveVelocity_space (c i) t)
    have hvec : ((L.band i t).2 : EuclideanSpace ℝ (Fin 3)) = A (v i t) :=
      (eq_of_heq (Bundle.TotalSpace.mk.inj (hband i t)).2).symm
    refine LinearIndependent.of_comp A ?_
    have h' : LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
        ![A (deriv (c i) t), A (v i t)] := by
      rw [← hvel, ← hvec]
      exact h
    convert h' using 1
    funext k
    fin_cases k <;> rfl
  refine ⟨{
    toLink := ⟨L.numComponents, c, fun i => (hsmooth i).1,
      fun i t => congrArg (fun q => stereographicExtension (up q.proj))
        (L.isFramedLinkBand.periodic i t),
      fun i t => (hind i t).ne_zero 0,
      fun i j s t e => L.isFramedLinkBand.injective i j s t
        ((hpoint i s).symm.trans ((congrArg toSphereThree e).trans (hpoint j t)))⟩
    framing := v
    isFraming := fun i => ⟨(hsmooth i).2, fun t => congrArg
        (fun q : TangentBundle (𝓡 3) SphereThree => fderiv ℝ stereographicExtension (up q.proj)
          (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) up q.proj q.2))
        (L.isFramedLinkBand.periodic i t),
      fun t a ha => (LinearIndependent.pair_iff' ((hind i t).ne_zero 0)).1 (hind i t) a ha.symm⟩ },
    ?_⟩
  obtain ⟨n, b, hb⟩ := L
  show FramedLink.mk n _ _ = _
  congr 1
  funext i t
  exact hband i t

/-- Up to isotopy every framed link of the sphere is the image of one in space. -/
theorem exists_isIsotopic_toSphereLink (L : FramedLink (𝓡 3) SphereThree) :
    ∃ F : SpatialFramedLink, L.IsIsotopic F.toSphereLink := by
  obtain ⟨L', hiso, -, hd⟩ := Skein.exists_isotopic_disjoint (ι := Unit) finrank_euclideanSpace_fin L
    (k := fun _ _ => SphereThree.northPole) (fun _ => contMDiff_const) (fun _ _ => rfl) isOpen_univ
    (Set.subset_univ _)
  obtain ⟨F, rfl⟩ := exists_toSphereLink_eq L' fun i t e =>
    Set.disjoint_left.1 (hd ()) (FramedLink.mem_image.2 ⟨i, t, e⟩) ⟨0, rfl⟩
  exact ⟨F, hiso⟩

/-- Conversely a family in the manifold comes from an ambient isotopy of space: the two notions
of isotopy have the same classes. -/
theorem isIsotopicUnoriented_of_toFramedLink_isIsotopic {F G : SpatialFramedLink}
    (h : F.toFramedLink.IsIsotopic G.toFramedLink) : F.IsIsotopicUnoriented G := by
  obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := FramedLink.isIsotopic_iff_isotopyStep.1 h
  refine ⟨r, SpatialFramedLink.isIsotopic_of_family (F := F.reverseComponents r) e
    (H := fun i u t => (Φ i (u, if r i then -t else t)).proj)
    (W := fun i u t => (Φ i (u, if r i then -t else t)).2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    have hH : ContDiff ℝ ∞ fun p => (Φ i p).proj :=
      contMDiff_iff_contDiff.1 ((Bundle.contMDiff_proj (IB := 𝓘(ℝ, Space))
        (TangentSpace 𝓘(ℝ, Space) : Space → Type _)).comp (hs i))
    cases hr : r i <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact hH
    · exact hH.comp (contDiff_fst.prodMk contDiff_snd.neg)
  · intro i
    have hW : ContDiff ℝ ∞ fun p => ((Φ i p).2 : Space) :=
      contMDiff_iff_contDiff.1
        ((contMDiff_snd_tangentBundle_modelSpace Space 𝓘(ℝ, Space)).comp (hs i))
    cases hr : r i
    · exact hW
    · exact hW.comp (contDiff_fst.prodMk contDiff_snd.neg)
  · intro i u t
    have hp : ∀ x, Φ i (u, x + 1) = Φ i (u, x) := (hb u).periodic i
    cases hr : r i <;> simp only [Bool.false_eq_true, if_false, if_true]
    · rw [hp]
    · rw [← hp (-(t + 1)), show -(t + 1) + 1 = -t by ring]
  · intro i u t
    have hd : ∀ x, deriv (fun v => (Φ i (u, v)).proj) x ≠ 0 := fun x hx =>
      ((hb u).independent i x).ne_zero 0 ((curveVelocity_space _ x).trans hx)
    cases hr : r i <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact hd t
    · rw [deriv_comp_neg (f := fun v => (Φ i (u, v)).proj)]
      exact neg_ne_zero.2 (hd _)
  · intro u i j s t hst
    obtain ⟨hij, m, hm⟩ := (hb u).injective i j _ _ hst
    refine ⟨hij, ?_⟩
    subst hij
    cases hr : r i <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at hm
    · exact ⟨m, hm⟩
    · exact ⟨-m, by push_cast; linarith⟩
  · intro i u
    have hfr : IsFraming (fun v => (Φ i (u, v)).proj) (fun v => ((Φ i (u, v)).2 : Space)) := by
      refine ⟨contMDiff_iff_contDiff.1 ((contMDiff_snd_tangentBundle_modelSpace Space
        𝓘(ℝ, Space)).comp ((hb u).smooth i)), fun t => congrArg
          (fun p : TangentBundle 𝓘(ℝ, Space) Space => (p.2 : Space)) ((hb u).periodic i t),
        fun t c hc => ?_⟩
      have h2 := (hb u).independent i t
      change LinearIndependent ℝ (M := Space) ![curveVelocity 𝓘(ℝ, Space) _ t, _] at h2
      rw [curveVelocity_space] at h2
      exact ((LinearIndependent.pair_iff' (h2.ne_zero 0)).1 h2) c hc.symm
    cases hr : r i <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact hfr
    · exact hfr.comp contDiff_neg (fun t => ⟨-1, by push_cast; ring⟩)
        (contMDiff_iff_contDiff.1 ((Bundle.contMDiff_proj (IB := 𝓘(ℝ, Space))
          (TangentSpace 𝓘(ℝ, Space) : Space → Type _)).comp ((hb u).smooth i)))
  · intro i
    funext t
    show (Φ i (0, if r i then -t else t)).proj = if r i then F.curve i (-t) else F.curve i t
    cases r i <;> exact congrArg Bundle.TotalSpace.proj (h0 i _)
  · intro i
    funext t
    show ((Φ i (0, if r i then -t else t)).2 : Space) =
      if r i then F.framing i (-t) else F.framing i t
    cases r i <;>
      exact congrArg (fun p : TangentBundle 𝓘(ℝ, Space) Space => (p.2 : Space)) (h0 i _)
  · intro i
    funext t
    refine (congrArg Bundle.TotalSpace.proj (h1 i _)).trans ?_
    cases r i <;> simp [SpatialFramedLink.toFramedLink] <;> rfl
  · intro i
    funext t
    refine (congrArg (fun p : TangentBundle 𝓘(ℝ, Space) Space => (p.2 : Space)) (h1 i _)).trans ?_
    cases r i <;> simp [SpatialFramedLink.toFramedLink] <;> rfl

/-- A vector at a point of the sphere, read in space by stereographic projection. -/
def toSpacePair (v : TangentBundle (𝓡 3) SphereThree) : Space × Space :=
  (stereographicExtension (v.proj : EuclideanSpace ℝ (Fin 4)),
    fderiv ℝ stereographicExtension (v.proj : EuclideanSpace ℝ (Fin 4))
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val v.proj v.2))

lemma toSpacePair_band (F : SpatialFramedLink) (i : Fin F.numComponents) (t : ℝ) :
    toSpacePair (F.toSphereLink.band i t) = (F.curve i t, F.framing i t) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  set x := F.curve i t
  have hτ := (contDiff_coe_toSphereThree.differentiable (by simp) x).hasFDerivAt
  have hid := ((differentiableAt_stereographicExtension
    (coe_toSphereThree_three_ne_one x)).hasFDerivAt.comp x hτ).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq
      (f₁ := stereographicExtension ∘ fun p => (toSphereThree p).1)
      (.of_forall fun x => ofSphereThree_toSphereThree x))
  have hcomp : mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (Subtype.val ∘ toSphereThree) x =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (toSphereThree x)).comp
        (mfderiv 𝓘(ℝ, Space) (𝓡 3) toSphereThree x) :=
    mfderiv_comp _ ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hcomp
  refine Prod.ext (ofSphereThree_toSphereThree x) ?_
  exact (congrArg (fderiv ℝ stereographicExtension ((toSphereThree x).1))
    (DFunLike.congr_fun hcomp (F.framing i t)).symm).trans (DFunLike.congr_fun hid (F.framing i t))

lemma contDiff_toSpacePair {Φ : ℝ × ℝ → TangentBundle (𝓡 3) SphereThree}
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ Φ)
    (hne : ∀ p, (Φ p).proj ≠ SphereThree.northPole) :
    ContDiff ℝ ∞ fun p => toSpacePair (Φ p) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  let up : SphereThree → EuclideanSpace ℝ (Fin 4) := Subtype.val
  have h3 : ∀ p, (up (Φ p).proj) 3 ≠ 1 := fun p h =>
    hne p ((SphereThree.eq_northPole_iff _).2 h)
  have hval : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ up := contMDiff_coe_sphere
  have h := (hval.contMDiff_tangentMap (m := ∞) (by simp)).comp hΦ
  have hx : ContDiff ℝ ∞ fun p => up (Φ p).proj :=
    contMDiff_iff_contDiff.1 ((Bundle.contMDiff_proj (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) :
        EuclideanSpace ℝ (Fin 4) → Type _)).comp h)
  have hw : ContDiff ℝ ∞ fun p =>
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) up (Φ p).proj (Φ p).2 :
        EuclideanSpace ℝ (Fin 4)) := contMDiff_iff_contDiff.1
    ((contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin 4))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4))).comp h)
  refine contDiff_iff_contDiffAt.2 fun p => ContDiffAt.prodMk
    (ContDiffAt.comp p (g := stereographicExtension) (f := fun q => up (Φ q).proj)
      (contDiffAt_stereographicExtension (h3 p)) hx.contDiffAt) ?_
  refine ContDiffAt.clm_apply ?_ hw.contDiffAt
  exact ContDiffAt.comp p (g := fderiv ℝ stereographicExtension)
    ((contDiffAt_stereographicExtension (h3 p)).fderiv_right (by simp)) hx.contDiffAt

/-- A family of framed links in the sphere can be pushed off the pole, so isotopy in the sphere is
isotopy in space: the classes in the two correspond one to one. -/
theorem isIsotopic_toSphereLink_iff {F G : SpatialFramedLink} :
    F.toSphereLink.IsIsotopic G.toSphereLink ↔ F.IsIsotopicUnoriented G := by
  refine ⟨fun h => ?_, isIsotopic_toSphereLink⟩
  obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := FramedLink.isIsotopic_iff_isotopyStep.1 h
  let σ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 1)
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hfam : FramedLink.IsSmoothFamily fun i p => Φ i (σ p.1, p.2) :=
    ⟨fun i => (hs i).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contMDiff, fun s => hb (σ s)⟩
  -- near the two ends the family rests, away from the pole
  have hend : ∀ i (p : ℝ × ℝ), p.1 ≤ 1 / 3 ∨ 2 / 3 ≤ p.1 →
      (Φ i (σ p.1, p.2)).proj ≠ SphereThree.northPole := fun i p hp => by
    rcases hp with hp | hp
    · rw [show σ p.1 = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), h0]
      exact toSphereLink_ne_northPole F i _
    · rw [show σ p.1 = 1 from Real.smoothTransition.one_of_one_le (by linarith), h1]
      exact toSphereLink_ne_northPole G _ _
  let O : Set ((ℝ × ℝ) × SphereThree) :=
    {q | q.1.1 ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) ∨ q.2 ≠ SphereThree.northPole}
  have hO : IsOpen O :=
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).union
      ((isOpen_compl_singleton (x := SphereThree.northPole)).preimage continuous_snd)
  obtain ⟨Ψ, hΨ, hout, hin, hreg⟩ := Skein.exists_regular_family (ι := Unit)
    finrank_euclideanSpace_fin (k := fun _ _ => SphereThree.northPole) (fun _ => contMDiff_const)
    hfam (η := 1 / 4) (by norm_num) hO fun i p _ => by
      by_cases hp : p.1 ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)
      · exact .inl hp
      · refine .inr (hend i p ?_)
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hp
        exact hp.imp (fun h => h.trans (by norm_num)) fun h => le_trans (by norm_num) h
  have hne : ∀ i p, (Ψ i p).proj ≠ SphereThree.northPole := by
    rintro i ⟨s, t⟩
    by_cases hs' : s ∈ Set.Ioo (0 : ℝ) 1
    · obtain ⟨u, hu, ht⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => Ψ i (s, t))
        ((hΨ.2 s).periodic i) one_pos t
      rw [show Ψ i (s, t) = Ψ i (s, u) from ht]
      rcases hin i (s, u) ⟨Set.Ioo_subset_Icc_self hs', Set.Ico_subset_Icc_self hu⟩ with hq | hq
      · intro e
        have hind := (hreg i () (s, u, 0) ⟨by linarith [hq.1], by linarith [hq.2]⟩
          (Set.Ico_subset_Icc_self hu) ⟨le_rfl, zero_le_one⟩ e).2
        refine hind.ne_zero 2 ?_
        show curveVelocity (𝓡 3) (fun _ : ℝ => SphereThree.northPole) 0 = 0
        rw [curveVelocity, mfderiv_const]
        rfl
      · exact hq
    · rw [hout i (s, t) hs']
      refine hend i (s, t) ?_
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hs'
      exact hs'.imp (fun h => h.trans (by norm_num)) fun h => le_trans (by norm_num) h
  let toBand : Space × Space → TangentBundle 𝓘(ℝ, Space) Space := fun q => ⟨q.1, q.2⟩
  have hpair : ∀ (H : SpatialFramedLink) j u,
      toBand (toSpacePair (H.toSphereLink.band j u)) = H.toFramedLink.band j u := fun H j u =>
    congrArg toBand (toSpacePair_band H j u)
  refine isIsotopicUnoriented_of_toFramedLink_isIsotopic (.rel _ _ ⟨e, r,
    fun i p => toBand (toSpacePair (Ψ i p)), fun i => ?_, fun s => ?_, fun i t => ?_,
    fun i t => ?_⟩)
  · exact contMDiff_point_vector (contDiff_toSpacePair (hΨ.1 i) (hne i)).fst
      (contDiff_toSpacePair (hΨ.1 i) (hne i)).snd
  · obtain ⟨Fs, hFs⟩ := exists_toSphereLink_eq (hΨ.member s) fun i t => hne i (s, t)
    have key : ∀ L : FramedLink (𝓡 3) SphereThree, Fs.toSphereLink = L →
        IsFramedLinkBand fun i t => toBand (toSpacePair (L.band i t)) := by
      rintro L rfl
      exact (congrArg IsFramedLinkBand
        (funext fun i => funext fun t => hpair Fs i t)).mpr Fs.toFramedLink.isFramedLinkBand
    exact key _ hFs
  · have hz : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hq : Ψ i (0, t) = F.toSphereLink.band i t :=
      (hout i (0, t) (by simp)).trans ((congrArg (fun u => Φ i (u, t)) hz).trans (h0 i t))
    exact (congrArg (fun v => toBand (toSpacePair v)) hq).trans (hpair F i t)
  · have hz : σ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hq : Ψ i (1, t) = G.toSphereLink.band (e i) (if r i then -t else t) :=
      (hout i (1, t) (by simp)).trans ((congrArg (fun u => Φ i (u, t)) hz).trans (h1 i t))
    exact (congrArg (fun v => toBand (toSpacePair v)) hq).trans (hpair G _ _)

end Canon.SpatialFramedLink
