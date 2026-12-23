import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.LinkFiltration
import Canon.Other.Proofs.Lemmas.Knot.UnlinkOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotSurgery
import Canon.Other.Proofs.Knot.Link.Sublink

/-!
# Blowing down an unknotted component of an algebraically split link

Surgery in the sphere on an unknotted component framed `±1` gives the sphere back. So such a
component of an algebraically split link may be blown down: the other tubes are carried into the
sphere again, keep their linking and their Seifert framings, and surgery on some of them gives
what surgery on these and the component gave, with the same tubes about the components left.

## Main results

* `Canon.Link.HasTubeFramings.exists_isFramedSurgeryGluing_sphere`
* `Canon.IsFramedSurgeryGluing.exists_blowDown`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology

namespace Canon

open CircleSurgery

namespace Link

open IsOpenTubeFamily (sphereTube)

/-- Surgery on a knot that is unknotted, along tubes framed `±1`, gives the sphere. -/
theorem HasTubeFramings.exists_isSurgeryGluing_sphere {K : Link}
    {τ : Fin K.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {b : Bool}
    (h : K.HasTubeFramings τ fun _ => twistFraming b) (hu : K.IsUnknot) :
    ∃ ψ σ, K.IsSurgeryGluing (ManifoldOrientation.sphere 3) τ ψ σ := by
  obtain ⟨r, hr⟩ := hu
  have hn : K.numComponents = 1 := hr.numComponents_eq
  have hU : K.IsUnlink := ⟨r, hn.symm ▸ hr⟩
  have hiso := hU.isIsotopic_unlink
  rw [hn] at hiso
  obtain ⟨e, φ, g, H⟩ := hiso
  obtain ⟨θ, hθ⟩ := Link.exists_ambientIsotopy_curve_eq e φ g H
  obtain ⟨φ₀, hφ₀c, hφ₀⟩ := θ.exists_compactEnd_eqOn K.isCompact_image
  have H₀ : ∀ i t, φ₀.toFun 1 (K.curve i t) =
      (unlink 1).curve (e i) (CircleReparam.id.toFun t) :=
    fun i t => (hφ₀.self_of_nhdsSet (mem_iUnion.2 ⟨i, t, rfl⟩)).trans (hθ i t)
  have hc : (unlink 1).HasTubeFramings (fun _ => circleTube (twistFraming b))
      fun _ => twistFraming b := ⟨isOpenTubeFamily_circleTube _, fun i => by
    obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
    rw [curve_unlink_one]
    exact linkingNumber_circleTube (by cases b <;> simp [twistFraming])⟩
  have hpull := hc.pulledTube (g := fun _ => CircleReparam.id) H₀
  obtain ⟨β, φ₁, hφ₁c, hφ₁⟩ := h.exists_hasTubeGerm hpull
  obtain ⟨X, ψ, σ, gX⟩ := h.1.exists_isSurgeryGluing
  obtain ⟨f, hf⟩ := gX.exists_diffeomorph_of_germ (isSurgeryGluing_twist b) (φ := φ₁.trans φ₀)
    (e := e) (b := β) (AmbientIsotopy.compactEnd_trans hφ₁c hφ₀c) fun i => by
      filter_upwards [hφ₁ i] with z hz t
      show φ₀.toFun 1 (φ₁.toFun 1 (τ i (t, z))) = _
      rw [hz t, Link.discFlip_apply]
      show φ₀.toFun 1 (φ₀.invFun 1 (circleTube _ (t, _))) = _
      rw [φ₀.right_inv]
  exact ⟨_, _, gX.comp_diffeomorph f hf⟩

/-- Surgery on one component of a link, unknotted by itself and framed `±1`, gives the sphere. -/
theorem HasTubeFramings.exists_isFramedSurgeryGluing_sphere {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {f : Fin L.numComponents → ℤ}
    (h : L.HasTubeFramings τ f)
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube τ))
    (i : Fin L.numComponents) (hu : (L.sublink {i}).IsUnknot) (hf : f i = 1 ∨ f i = -1)
    (κ : Type*) [Unique κ] :
    IsFramedSurgery (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      fun _ : κ => sphereTube τ i := by
  set K := L.sublink {i}
  let emb : Fin K.numComponents → Fin L.numComponents := ({i} : Finset _).orderEmbOfFin rfl
  have hemb : ∀ k, emb k = i := fun k =>
    Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem {i} rfl k)
  have : Subsingleton (Fin K.numComponents) :=
    ⟨fun k k' => (({i} : Finset _).orderEmbOfFin rfl).injective ((hemb k).trans (hemb k').symm)⟩
  obtain ⟨b, hb⟩ : ∃ b, f i = twistFraming b := hf.elim
    (fun h => ⟨true, by simp [h, twistFraming]⟩) fun h => ⟨false, by simp [h, twistFraming]⟩
  let τK : Fin K.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun k => τ (emb k)
  have hK : K.HasTubeFramings τK fun _ => twistFraming b :=
    ⟨⟨fun k => h.1.smooth _, fun k => h.1.periodic _, fun k => h.1.deriv_bijective _,
      fun k k' p q e => ⟨Subsingleton.elim _ _, (h.1.eq_imp _ _ p q e).2⟩, fun k => h.1.core _⟩,
      fun k => by
        obtain ⟨hd, hk⟩ := h.2 (emb k)
        exact ⟨hd, hk.trans ((congrArg f (hemb k)).trans hb)⟩⟩
  obtain ⟨ψ, σ, g⟩ := hK.exists_isSurgeryGluing_sphere hu
  have hlK : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube τK) :=
    ⟨fun k => hl.tube (emb k), fun k k' hne => (hne (Subsingleton.elim _ _)).elim, inferInstance⟩
  have hpos : 0 < K.numComponents := Finset.card_pos.2 (Finset.singleton_nonempty i)
  let e : κ ≃ Fin K.numComponents :=
    { toFun := fun _ => ⟨0, hpos⟩
      invFun := fun _ => default
      left_inv := fun k => Subsingleton.elim _ _
      right_inv := fun k => Subsingleton.elim _ _ }
  have hg := (g.isFramedSurgery hlK).reindex e
  rwa [show sphereTube τK ∘ e = fun _ : κ => sphereTube τ i from funext fun k => by
    show sphereTube τ (emb (e k)) = _
    rw [hemb]] at hg

end Link

variable {M : OrientedHomologySphere} {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : ManifoldOrientation (𝓡 3) M'} {d : ℕ} {τ : Fin (d + 1) → Circle × ℂ → M.carrier}
  {σ₁ : ↥({0} : Finset (Fin (d + 1))) → Circle × ℂ → M'} {ψ₁ : M.carrier → M'}

/-- Blowing down the component `0` of an algebraically split link: the other tubes are carried to
tubes of an algebraically split link with the same Seifert framings, and surgery on some of them
gives the result of surgery on these and the component `0`, agreeing on the tubes left. -/
theorem IsFramedSurgeryGluing.exists_blowDown
    (h₁ : IsFramedSurgeryGluing M.orientation o'
      (fun i : ↥({0} : Finset (Fin (d + 1))) => τ i) σ₁ ψ₁)
    (hl : IsFramedLinkTubes M.orientation τ) (hs : IsAlgebraicallySplit τ) :
    IsFramedLinkTubes o' (fun i : Fin d => ψ₁ ∘ τ i.succ) ∧
      IsAlgebraicallySplit (fun i : Fin d => ψ₁ ∘ τ i.succ) ∧
      (∀ (i : Fin d) (n : ℤ),
        IsSeifertFramedTube M.orientation (coreCircle (τ i.succ))
          (fun p => τ i.succ (p.1, p.2 * ((p.1 ^ n : Circle) : ℂ))) →
        IsSeifertFramedTube o' (coreCircle (ψ₁ ∘ τ i.succ))
          fun p => ψ₁ (τ i.succ (p.1, p.2 * ((p.1 ^ n : Circle) : ℂ)))) ∧
      ∀ {ι : Type} {f : ι → Fin d} {N : Type} [TopologicalSpace N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
        {o₂ : ManifoldOrientation (𝓡 3) N}
        {σ₂ : ↥({0} : Finset (Fin (d + 1))) ⊕ ι → Circle × ℂ → N} {ψ₂ : M.carrier → N},
        IsFramedSurgeryGluing M.orientation o₂
          (Sum.elim (fun i : ↥({0} : Finset (Fin (d + 1))) => τ i) fun b => τ (f b).succ) σ₂ ψ₂ →
        ∃ φ : M' → N,
          IsFramedSurgeryGluing o' o₂ (fun b => ψ₁ ∘ τ (f b).succ) (σ₂ ∘ Sum.inr) φ ∧
            ∀ k ∉ range f, ∀ p, φ (ψ₁ (τ k.succ p)) = ψ₂ (τ k.succ p) := by
  refine ⟨h₁.isFramedLinkTubes_succ hl,
    h₁.isAlgebraicallySplit_image hl.comp_succ hl.range_succ_subset hs.exists_null_off_zero
      fun i j hij => hs _ _ ((Fin.succ_injective d).ne hij),
    fun i n ht => ?_, fun {ι f N} _ _ _ {o₂ σ₂ ψ₂} h₂ => ?_⟩
  · rw [IsFramedSurgeryGluing.coreCircle_comp]
    exact h₁.isSeifertFramedTube_image ht
      (fun _ ⟨p, hp⟩ => hl.range_succ_subset i (hp ▸ mem_range_self _))
      (by simpa using hs.exists_null_off_zero i)
  · obtain ⟨φ, hφ, hψ⟩ := h₁.exists_sublink_map h₂
    refine ⟨φ, hφ, fun k hk p => hψ _ fun hm => ?_⟩
    obtain ⟨a | b, hc⟩ := mem_iUnion.1 hm
    · exact hl.range_succ_subset k (mem_range_self p) (mem_iUnion.2 ⟨a, hc⟩)
    · exact disjoint_left.1 (hl.disjoint ((Fin.succ_injective d).ne fun e => hk ⟨b, e⟩))
        (coreCircle_subset_range _ hc) (mem_range_self p)

end Canon

end
