import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FieldHomotopy
import Canon.Other.Proofs.Manifold.Surgery.Charge

/-!
# Fields carried by diffeomorphisms

A vector field carried by a diffeomorphism isotopic to the identity is homotopic to it. Hence the
point off which homologous fields are homotopic may be any point of the manifold, and the fields
of a charge are carried to the fields of a charge of the moved gluing.

## Main results

* `Canon.areHomotopicOn_map`
* `Canon.NonsingularVectorField.IsHomologous.areHomotopicOn`
* `Canon.Link.IsChargeField.map`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A vector field carried by a diffeomorphism. -/
def pushforwardField (φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) (X : ∀ x : M, TangentSpace (𝓡 n) x) :
    ∀ y : M, TangentSpace (𝓡 n) y := fun y =>
  (mfderiv (𝓡 n) (𝓡 n) φ (φ.symm y) (X (φ.symm y)) : EuclideanSpace ℝ (Fin n))

omit [IsManifold (𝓡 n) ∞ M] in
lemma pushforwardField_apply (φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) (X : ∀ x : M, TangentSpace (𝓡 n) x)
    (x : M) : (pushforwardField φ X (φ x) : EuclideanSpace ℝ (Fin n)) =
      mfderiv (𝓡 n) (𝓡 n) φ x (X x) := by
  show (mfderiv (𝓡 n) (𝓡 n) φ (φ.symm (φ x)) (X (φ.symm (φ x))) : EuclideanSpace ℝ (Fin n)) = _
  rw [φ.symm_apply_apply]

/-- A continuous family of vectors at moving points is carried continuously. -/
lemma continuous_map_family {α : Type*} [TopologicalSpace α] (φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M)
    {f : α → TangentBundle (𝓡 n) M} (hf : Continuous f) (y : α → M)
    (hy : ∀ a, φ (f a).proj = y a) :
    Continuous fun a => (⟨y a, mfderiv (𝓡 n) (𝓡 n) φ (f a).proj (f a).2⟩ :
      TangentBundle (𝓡 n) M) := by
  refine ((φ.contMDiff.continuous_tangentMap (by simp)).comp hf).congr fun a => ?_
  exact Bundle.TotalSpace.ext (hy a) HEq.rfl

lemma continuous_pushforwardField (φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) {X : ∀ x : M, TangentSpace (𝓡 n) x}
    (hX : Continuous fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) :
    Continuous fun y => (⟨y, pushforwardField φ X y⟩ : TangentBundle (𝓡 n) M) :=
  continuous_map_family φ (hX.comp φ.symm.contMDiff.continuous) id φ.apply_symm_apply

omit [IsManifold (𝓡 n) ∞ M] in
lemma mfderiv_diffeomorph_ne_zero (φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) (x : M)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    (mfderiv (𝓡 n) (𝓡 n) φ x v : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h =>
  hv ((bijective_differential (φ.isLocalDiffeomorph x) (by simp)).1 (h.trans (map_zero _).symm))

/-- A nonsingular vector field carried by a diffeomorphism. -/
def NonsingularVectorField.map (φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) (u : NonsingularVectorField n M) :
    NonsingularVectorField n M where
  toFun := pushforwardField φ u.toFun
  continuous_toFun := continuous_pushforwardField φ u.continuous_toFun
  ne_zero _ := mfderiv_diffeomorph_ne_zero φ _ (u.ne_zero _)

namespace AreHomotopicOn

variable {A B : Set M} {u v w : ∀ x : M, TangentSpace (𝓡 n) x}

/-- A diffeomorphism carries a homotopy of fields to one. -/
theorem map (h : AreHomotopicOn A u v) (φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) (hBA : ∀ y ∈ B, φ.symm y ∈ A) :
    AreHomotopicOn B (pushforwardField φ u) (pushforwardField φ v) := by
  obtain ⟨H, hc, hne, h0, h1⟩ := h
  refine ⟨fun s y => (mfderiv (𝓡 n) (𝓡 n) φ (φ.symm y) (H s ⟨φ.symm y, hBA y y.2⟩) :
      EuclideanSpace ℝ (Fin n)), ?_, fun s y => mfderiv_diffeomorph_ne_zero φ _ (hne _ _),
    fun y => ?_, fun y => ?_⟩
  · have hf : Continuous fun p : unitInterval × B =>
        (⟨φ.symm p.2, H p.1 ⟨φ.symm p.2, hBA _ p.2.2⟩⟩ :
        TangentBundle (𝓡 n) M) := hc.comp (continuous_fst.prodMk
      ((φ.symm.contMDiff.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
        fun p : unitInterval × B => hBA _ p.2.2))
    exact continuous_map_family φ hf (fun p => (p.2 : M)) fun p => φ.apply_symm_apply _
  · exact congrArg (fun z => (mfderiv (𝓡 n) (𝓡 n) φ (φ.symm y) z : EuclideanSpace ℝ (Fin n)))
      (h0 ⟨φ.symm y, hBA y y.2⟩)
  · exact congrArg (fun z => (mfderiv (𝓡 n) (𝓡 n) φ (φ.symm y) z : EuclideanSpace ℝ (Fin n)))
      (h1 ⟨φ.symm y, hBA y y.2⟩)

end AreHomotopicOn

/-- A field is homotopic to its image under a diffeomorphism isotopic to the identity, through
fields without zeros off a set that contains the tracks of its zeros. -/
theorem areHomotopicOn_map_of_tracks {Φ : ℝ → (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M)}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × M => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × M => (Φ p.1).symm p.2)
    (hΦ0 : ∀ x, Φ 0 x = x) {X : ∀ x : M, TangentSpace (𝓡 n) x}
    (hX : Continuous fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) {K : Set M}
    (hK : ∀ x, X x = 0 → ∀ t ∈ Icc (0 : ℝ) 1, Φ t x ∈ K) :
    AreHomotopicOn Kᶜ X (pushforwardField (Φ 1) X) := by
  let F : ℝ × M → M := fun p => Φ p.1 p.2
  have hd : ∀ (s : ℝ) (y : M) (v : EuclideanSpace ℝ (Fin n)),
      mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) F (s, y) ((0 : ℝ), v) =
        mfderiv (𝓡 n) (𝓡 n) (Φ s) y v := fun s y v => by
    have h := mfderiv_comp y (g := F) (f := fun z : M => (s, z))
      ((hΦ.mdifferentiable (by simp)) _)
      ((mdifferentiableAt_const).prodMk mdifferentiableAt_id)
    have h2 : mfderiv (𝓡 n) (𝓘(ℝ).prod (𝓡 n)) (fun z : M => (s, z)) y =
        (mfderiv (𝓡 n) 𝓘(ℝ) (fun _ : M => s) y).prod (mfderiv (𝓡 n) (𝓡 n) id y) :=
      mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id
    rw [show F ∘ (fun z : M => (s, z)) = ⇑(Φ s) from rfl, h2, mfderiv_const, mfderiv_id] at h
    rw [h]
    rfl
  have hback : Continuous fun p : unitInterval × ↥Kᶜ => (Φ (p.1 : ℝ)).symm (p.2 : M) :=
    hΦ'.continuous.comp (f := fun p : unitInterval × ↥Kᶜ => ((p.1 : ℝ), (p.2 : M)))
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  refine ⟨fun s x => (mfderiv (𝓡 n) (𝓡 n) (Φ s) ((Φ s).symm x) (X ((Φ s).symm x)) :
      EuclideanSpace ℝ (Fin n)), ?_, fun s x => mfderiv_diffeomorph_ne_zero _ _ fun h => x.2 ?_,
    fun x => ?_, fun x => ?_⟩
  · have hc : Continuous fun p : unitInterval × ↥Kᶜ =>
        (equivTangentBundleProd 𝓘(ℝ) ℝ (𝓡 n) M).symm
          ((⟨(p.1 : ℝ), (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ),
            (⟨(Φ (p.1 : ℝ)).symm p.2, X ((Φ (p.1 : ℝ)).symm p.2)⟩ : TangentBundle (𝓡 n) M)) :=
      (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
        (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)).prodMk
            (hX.comp hback))
    refine ((hΦ.continuous_tangentMap (by simp)).comp hc).congr fun p => ?_
    exact Bundle.TotalSpace.ext ((Φ (p.1 : ℝ)).apply_symm_apply _) (heq_of_eq (hd _ _ _))
  · simpa using hK _ h _ s.2
  · show (pushforwardField (Φ ((0 : unitInterval) : ℝ)) X x : EuclideanSpace ℝ (Fin n)) = X x
    rw [show Φ ((0 : unitInterval) : ℝ) = Diffeomorph.refl (𝓡 n) M ∞ from
      Diffeomorph.ext fun y => hΦ0 y]
    refine (pushforwardField_apply (Diffeomorph.refl (𝓡 n) M ∞) X x).trans ?_
    rw [show ⇑(Diffeomorph.refl (𝓡 n) M ∞) = id from rfl, mfderiv_id]
    rfl
  · rfl

/-- A field is homotopic to its image under a diffeomorphism isotopic to the identity. -/
theorem areHomotopicOn_map {U : Set M} {φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M}
    (hφ : IsIsotopicToIdIn (𝓡 n) U φ) (u : NonsingularVectorField n M) :
    AreHomotopicOn univ u.toFun (pushforwardField φ u.toFun) := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hΦ1, -⟩ := hφ
  have h := areHomotopicOn_map_of_tracks hΦ hΦ' hΦ0 u.continuous_toFun (K := ∅)
    fun x h => absurd h (u.ne_zero x)
  rwa [compl_empty, show Φ 1 = φ from Diffeomorph.ext fun y => congrFun hΦ1 y] at h

/-- Homologous fields are homotopic off any point. -/
theorem NonsingularVectorField.IsHomologous.areHomotopicOn [T2Space M] [ConnectedSpace M]
    {u v : NonsingularVectorField n M} (h : u.IsHomologous v) (q : M) :
    AreHomotopicOn {q}ᶜ u.toFun v.toFun := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨g, hg, hgq⟩ := exists_isIsotopicToIdIn_apply_eq (n := n) (U := (univ : Set M))
    isOpen_univ isPreconnected_univ (mem_univ p) (mem_univ q)
  obtain ⟨φ, rfl⟩ := hg.exists_diffeomorph
  exact (((areHomotopicOn_map hg u).mono (subset_univ _)).trans (hp.map (B := {q}ᶜ) φ fun y hy e =>
    (mem_compl_singleton_iff.1 hy) (by rw [← hgq, ← (e : φ.symm y = p), φ.apply_symm_apply]))).trans
      ((areHomotopicOn_map hg v).mono (subset_univ _)).symm

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The fields of a charge carried by a diffeomorphism are those of a charge of the gluing
followed by it. -/
theorem Link.IsChargeField.map {L C : Link} {o : ManifoldOrientation (𝓡 3) N}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → N}
    {σ : Fin L.numComponents → ℝ × ℂ → N} {v : NonsingularVectorField 3 N}
    {w : ∀ x : N, TangentSpace (𝓡 3) x} (hg : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C) (φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    L.IsChargeField τ (φ ∘ ψ) (fun i => φ ∘ σ i) (v.map φ) (pushforwardField φ w) C := by
  obtain ⟨hwc, hv, hw, hoff, hzero, hind, hidx⟩ := hc
  have hd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) φ x := fun x =>
    φ.contMDiff.mdifferentiableAt (by simp)
  have hσ : ∀ i p, differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ σ i) p =
      (differential (𝓡 3) (𝓡 3) φ (σ i p)).comp (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p) :=
    fun i p => mfderiv_comp p (hd _) ((hg.solid_localDiffeomorph i p).mdifferentiableAt (by simp))
  have hψ : ∀ y ∉ L.image, differential (𝓡 3) (𝓡 3) ((φ ∘ ψ) ∘ toSphereThree) y =
      (differential (𝓡 3) (𝓡 3) φ (ψ (toSphereThree y))).comp
        (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y) := fun y hy =>
    mfderiv_comp y (hd _) ((hg.isLocalDiffeomorphAt_exterior hy).mdifferentiableAt (by simp))
  refine ⟨continuous_pushforwardField φ hwc, fun i p hp => ?_, fun i p hp => ?_, hoff,
    fun j t => ?_, fun q hq hq' => ?_, fun j t => ?_⟩
  · show (pushforwardField φ v.toFun (φ (σ i p)) : EuclideanSpace ℝ (Fin 3)) = _
    rw [pushforwardField_apply, hσ]
    refine (congrArg (differential (𝓡 3) (𝓡 3) φ (σ i p)) (hv i p hp)).trans ?_
    rw [map_smul]
    rfl
  · show (pushforwardField φ w (φ (σ i p)) : EuclideanSpace ℝ (Fin 3)) = _
    rw [pushforwardField_apply, hσ]
    exact congrArg (differential (𝓡 3) (𝓡 3) φ (σ i p)) (hw i p hp)
  · show (pushforwardField φ w (φ (ψ (toSphereThree (C.curve j t)))) :
      EuclideanSpace ℝ (Fin 3)) = 0
    rw [pushforwardField_apply]
    exact (congrArg (differential (𝓡 3) (𝓡 3) φ _) (hzero j t)).trans (map_zero _)
  · obtain ⟨x, rfl⟩ := φ.surjective q
    show LinearIndependent ℝ ![(pushforwardField φ v.toFun (φ x) : EuclideanSpace ℝ (Fin 3)),
      (pushforwardField φ w (φ x) : EuclideanSpace ℝ (Fin 3))]
    rw [pushforwardField_apply, pushforwardField_apply]
    have h := hind x (fun i t e => hq i t (congrArg φ e)) fun j t e => hq' j t (congrArg φ e)
    refine LinearIndependent.pair_iff.2 fun a b e => LinearIndependent.pair_iff.1 h a b
      ((bijective_differential (φ.isLocalDiffeomorph x) (by simp)).1 ?_)
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      differential (𝓡 3) (𝓡 3) φ x
    exact (D.map_add _ _).trans ((congrArg₂ (· + ·) (D.map_smul a _) (D.map_smul b _)).trans
      (e.trans D.map_zero.symm))
  · obtain ⟨v₀, W, hv₀, hW, hWd, hpos⟩ := hidx j t
    refine ⟨v₀, W, ?_, ?_, hWd, hpos⟩
    · show _ = (pushforwardField φ v.toFun (φ (ψ (toSphereThree (C.curve j t)))) :
        EuclideanSpace ℝ (Fin 3))
      rw [pushforwardField_apply, hψ _ (hoff j t)]
      exact congrArg (differential (𝓡 3) (𝓡 3) φ _) hv₀
    · filter_upwards [hW, L.isCompact_image.isClosed.isOpen_compl.mem_nhds (hoff j t)]
        with y hy hyL
      show _ = (pushforwardField φ w (φ (ψ (toSphereThree y))) : EuclideanSpace ℝ (Fin 3))
      rw [pushforwardField_apply, hψ y hyL]
      exact congrArg (differential (𝓡 3) (𝓡 3) φ _) hy

end Canon

end
