import Canon.Other.Proofs.Lemmas.Manifold.Casson.BlowDown
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SpatialTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp

/-!
# Blowing down an unknotted component of a pair presentation

A component other than that of the knot which is unknotted by itself can be blown down. The link
left has one component fewer and presents the same knot in the same homology sphere, and with any
framing on the knot's component it presents what the larger link presented.

## Main results

* `Canon.IsPairPresentation.exists_blowDown`
-/

noncomputable section

open Set Function Topology Module Canon.Link Canon.Link.IsOpenTubeFamily
open scoped Manifold ContDiff

namespace Canon.IsPairPresentation

variable {M : OrientedHomologySphere} {K : Set M.carrier} {L : Link} {k₀ : Fin L.numComponents}
  {f : Fin L.numComponents → ℤ}

/-- A component other than the knot's, unknotted by itself, can be blown down. -/
theorem exists_blowDown (h : IsPairPresentation M K L k₀ f) {i : Fin L.numComponents} (hi : i ≠ k₀)
    (hu : (L.sublink {i}).IsUnknot) :
    ∃ (L' : Link) (k₀' : Fin L'.numComponents) (f' : Fin L'.numComponents → ℤ),
      L'.numComponents + 1 = L.numComponents ∧ IsPairPresentation M K L' k₀' f' ∧
      ∀ (ε : ℤ) {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] {o₂ : ManifoldOrientation (𝓡 3) N},
        L.IsIntegralSurgery (Function.update f k₀ ε) o₂ →
          L'.IsIntegralSurgery (Function.update f' k₀' ε) o₂ := by
  classical
  obtain ⟨T, ψ, σ, hT, hl, g, hK⟩ := h.gluing
  obtain ⟨hs, hS⟩ := hT.isSplit_sphereTube h.linking hl
  obtain ⟨n, hn⟩ : ∃ n, L.numComponents = n + 1 := ⟨L.numComponents - 1, by have := i.2; omega⟩
  obtain ⟨e, he₀⟩ : ∃ e : Fin (n + 1) ≃ Fin L.numComponents, e 0 = i :=
    ⟨(Equiv.swap 0 (Fin.cast hn i)).trans (finCongr hn.symm), by
      simp [Equiv.swap_apply_left]⟩
  let τ : Fin (n + 1) → Circle × ℂ → OrientedHomologySphere.sphere.carrier :=
    fun a => sphereTube T (e a)
  have hlτ : IsFramedLinkTubes OrientedHomologySphere.sphere.orientation τ :=
    ⟨fun a => hl.tube _, fun a b hab => hl.disjoint (e.injective.ne hab), inferInstance⟩
  have hsτ : IsAlgebraicallySplit τ := fun a b hab => hs _ _ (e.injective.ne hab)
  let u₀ : Unique ↥({0} : Finset (Fin (n + 1))) :=
    ⟨⟨⟨0, Finset.mem_singleton_self _⟩⟩, fun c => Subtype.ext (Finset.mem_singleton.1 c.2)⟩
  obtain ⟨σ₁, ψ₁, h₁⟩ := @Link.HasTubeFramings.exists_isFramedSurgeryGluing_sphere _ _ _ hT hl i hu
    (Int.isUnit_iff.1 (h.unit i hi)) ↥({0} : Finset (Fin (n + 1))) u₀
  rw [show (fun _ : ↥({0} : Finset (Fin (n + 1))) => sphereTube T i) = fun k => τ k.1 from
    funext fun k => congrArg (sphereTube T) (by rw [Finset.mem_singleton.1 k.2, he₀])] at h₁
  obtain ⟨D, hD, L', hn', T', hT', hTe⟩ :=
    (IsFramedSurgeryGluing.isFramedLinkTubes_succ (M := OrientedHomologySphere.sphere) h₁
      hlτ).exists_spatialTubes
  subst hn'
  have h₁' : IsFramedSurgeryGluing OrientedHomologySphere.sphere.orientation
      (ManifoldOrientation.sphere 3) (fun k : ↥({0} : Finset (Fin (L'.numComponents + 1))) => τ k.1)
      (fun k => D ∘ σ₁ k) (D ∘ ψ₁) := h₁.postcomp_diffeomorph D hD
  obtain ⟨hl', hs', hS', htr⟩ := h₁'.exists_blowDown hlτ hsτ
  have hTe' : sphereTube T' = fun a => (D ∘ ψ₁) ∘ τ a.succ := funext fun a => hTe a
  replace hl' : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T') := by
    rw [hTe']; exact hl'
  replace hs' : IsAlgebraicallySplit (sphereTube T') := by rw [hTe']; exact hs'
  let f' : Fin L'.numComponents → ℤ := fun a => f (e a.succ)
  obtain ⟨hTf, hlk⟩ := hT'.hasTubeFramings_of_split hl' hs' (f := f') fun a => by
    have := hS' a (-f' a) (hS (e a.succ))
    rw [hTe']
    exact this
  obtain ⟨k', hk'⟩ : ∃ k', Fin.succ k' = e.symm k₀ := Fin.exists_succ_eq.2 fun e0 =>
    hi (by rw [← he₀, ← e0, Equiv.apply_symm_apply])
  have hek : e k'.succ = k₀ := by rw [hk', Equiv.apply_symm_apply]
  have hek' : ∀ a, a ≠ k' → e a.succ ≠ k₀ := fun a ha e' =>
    ha (Fin.succ_injective _ (e.injective (e'.trans hek.symm)))
  have hf0 : f' k' = 0 := (congrArg f hek).trans h.knot
  refine ⟨L', k', f', hn.symm, ⟨hf0, fun a ha => h.unit _ (hek' a ha), hlk, ?_⟩, ?_⟩
  · -- the other components
    let C := L.otherComponents k₀
    let C' := L'.otherComponents k'
    let emb' : Fin C'.card → Fin L'.numComponents := C'.orderEmbOfFin rfl
    have hemb' : ∀ b, emb' b ≠ k' := fun b => Finset.ne_of_mem_erase (C'.orderEmbOfFin_mem rfl b)
    let v : ↥({0} : Finset (Fin (L'.numComponents + 1))) ⊕ Fin C'.card → ↥C := fun x =>
      ⟨e (Sum.elim (fun k => k.1) (fun b => (emb' b).succ) x), Finset.mem_erase.2 ⟨by
        rcases x with k | b
        · show e k.1 ≠ k₀
          rw [Finset.mem_singleton.1 k.2, he₀]; exact hi
        · exact hek' _ (hemb' b), Finset.mem_univ _⟩⟩
    have hv : Bijective v := by
      refine ⟨fun x y hxy => ?_, fun ⟨j, hj⟩ => ?_⟩
      · have := e.injective (congrArg Subtype.val hxy)
        rcases x with a | a <;> rcases y with b | b
        · exact congrArg Sum.inl (Subtype.ext this)
        · exact absurd (this.symm.trans (Finset.mem_singleton.1 a.2)) (Fin.succ_ne_zero _)
        · exact absurd (this.trans (Finset.mem_singleton.1 b.2)) (Fin.succ_ne_zero _)
        · exact congrArg Sum.inr ((C'.orderEmbOfFin rfl).injective (Fin.succ_injective _ this))
      · rcases Fin.eq_zero_or_eq_succ (e.symm j) with h0 | ⟨a, ha⟩
        · exact ⟨.inl ⟨0, Finset.mem_singleton_self _⟩, Subtype.ext (by
            show e 0 = j
            rw [← h0, Equiv.apply_symm_apply])⟩
        · obtain ⟨b, rfl⟩ : a ∈ range emb' := by
            show a ∈ range (C'.orderEmbOfFin rfl)
            rw [Finset.range_orderEmbOfFin]
            refine Finset.mem_erase.2 ⟨fun e' => Finset.ne_of_mem_erase hj ?_, Finset.mem_univ _⟩
            rw [← Equiv.apply_symm_apply e j, ha, e', hek]
          exact ⟨.inr b, Subtype.ext (by
            show e (emb' b).succ = j
            rw [← ha, Equiv.apply_symm_apply])⟩
    let u := (Equiv.ofBijective v hv).trans (C.orderIsoOfFin rfl).symm.toEquiv
    have huv : ∀ x, C.orderEmbOfFin rfl (u x) = (v x).1 := fun x => by
      rw [← Finset.coe_orderIsoOfFin_apply]
      simp [u]
    have h₂ := (g.isFramedSurgeryGluing (Link.isFramedLinkTubes_sublink hl C)).reindex u
    have h₂' : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) M.orientation
        (Sum.elim (fun k : ↥({0} : Finset (Fin (L'.numComponents + 1))) => τ k.1)
          fun b => τ (emb' b).succ) (fun x => onSolidTorus (σ (u x))) ψ := by
      convert h₂ using 1
      swap
      · rfl
      funext x
      show _ = sphereTube T (C.orderEmbOfFin rfl (u x))
      rw [huv]
      rcases x with k | b <;> rfl
    obtain ⟨φ, hφ, hφk⟩ := htr (f := emb') h₂'
    have hφ' : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) M.orientation
        (sphereTube (L := L'.sublink C') fun b => T' (emb' b))
        (fun b => onSolidTorus (σ (u (.inr b)))) φ := by
      rw [show sphereTube (L := L'.sublink C') (fun b => T' (emb' b)) =
        fun b => (D ∘ ψ₁) ∘ τ (emb' b).succ from funext fun b => congrFun hTe' (emb' b)]
      exact hφ
    refine ⟨T', φ, _, hTf, hl', (hT'.sublink C').isSurgeryGluing_of_isFramedSurgeryGluing hφ', ?_⟩
    rw [coreCircle, ← range_comp, ← hK, coreCircle, ← range_comp]
    refine congrArg range (funext fun z => ?_)
    show φ (sphereTube T' k' (z, 0)) = ψ (sphereTube T k₀ (z, 0))
    rw [hTe', ← hek]
    exact hφk k' (fun ⟨b, hb⟩ => hemb' b hb) (z, 0)
  · intro ε N _ _ _ o₂ hN
    obtain ⟨T₁, hT₁, hl₁, hne₁, hk₁⟩ := hT.twistComponent hl k₀ ε
    rw [h.knot, zero_add] at hT₁
    obtain ⟨T₂, hT₂, hl₂, hne₂, hk₂⟩ := hTf.twistComponent hl' k' ε
    rw [hf0, zero_add] at hT₂
    obtain ⟨N₀, φ₁, ρ₁, g₁⟩ := hT₁.1.exists_isSurgeryGluing
    let w : ↥({0} : Finset (Fin (L'.numComponents + 1))) ⊕ Fin L'.numComponents →
        Fin L.numComponents := fun x => e (Sum.elim (fun k => k.1) Fin.succ x)
    have hw : Bijective w := e.bijective.comp
      ⟨Function.Injective.sumElim Subtype.val_injective (Fin.succ_injective _)
        fun c a e' => Fin.succ_ne_zero a (e'.symm.trans (Finset.mem_singleton.1 c.2)), fun j => by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨a, rfl⟩
        · exact ⟨.inl ⟨0, Finset.mem_singleton_self _⟩, rfl⟩
        · exact ⟨.inr a, rfl⟩⟩
    have h₂ := (g₁.isFramedSurgeryGluing hl₁).reindex (Equiv.ofBijective w hw)
    rw [show sphereTube T₁ ∘ Equiv.ofBijective w hw =
      Sum.elim (fun k => τ k.1) (fun a => sphereTube T₁ (e a.succ)) from funext fun x => by
        rcases x with k | a
        · show sphereTube T₁ (e k.1) = sphereTube T (e k.1)
          have hne : e k.1 ≠ k₀ := by rw [Finset.mem_singleton.1 k.2, he₀]; exact hi
          simp only [sphereTube, hne₁ _ hne]
        · rfl] at h₂
    obtain ⟨χ, hχ⟩ := h₁'.sublink h₂
    have hχ' : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) N₀.orientation (sphereTube T₂)
        (fun a => onSolidTorus (ρ₁ (w (.inr a)))) χ := by
      rw [show sphereTube T₂ = fun a => (D ∘ ψ₁) ∘ sphereTube T₁ (e a.succ) from
        funext fun a => by
          rcases eq_or_ne a k' with rfl | ha
          · rw [hk₂, hek, hk₁, hTe']
            simp only [τ, hek]
            rfl
          · simp only [sphereTube, hne₂ a ha, hne₁ _ (hek' a ha)]
            exact congrFun hTe' a]
      exact hχ
    obtain ⟨v, hv, hvf⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L
      (Function.update f k₀ ε)
    let F : SpatialFramedLink := ⟨L, v, hv⟩
    have hFf : F.framingNumber = Function.update f k₀ ε := funext hvf
    obtain ⟨d, hd⟩ := SpatialFramedLink.exists_diffeomorph_of_isIntegralSurgery (K := F) (K' := F)
      (SpatialFramedLink.isIsotopic_refl F)
      (show F.toLink.IsIntegralSurgery F.framingNumber N₀.orientation from
        hFf ▸ ⟨T₁, φ₁, ρ₁, hT₁, g₁⟩) (hFf ▸ hN)
    exact ⟨T₂, _, _, hT₂,
      (hT₂.1.isSurgeryGluing_of_isFramedSurgeryGluing hχ').comp_diffeomorph d hd⟩

end Canon.IsPairPresentation

end
