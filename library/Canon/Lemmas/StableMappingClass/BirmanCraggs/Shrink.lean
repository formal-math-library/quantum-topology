/-
Extensions by the identity along an embedding pushed into the interior.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.StableMappingClass.BirmanCraggs.ExtendByIdentity

/-!
# Extensions along a pushed embedding

Let an isotopy push a compact surface with boundary into its interior by smooth embeddings, and
let the surface be embedded in a surface without boundary.  A homeomorphism fixing the boundary
pointwise then has two extensions by the identity, along the embedding and along the pushed
embedding.  They differ by an isotopy of the surface without boundary.

## Main results

* `StableMappingClass.BirmanCraggs.extendFun_comp`: extensions along a composition.
* `StableMappingClass.BirmanCraggs.exists_isotopy_extendFun_push`: the isotopy between the two
  extensions.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace StableMappingClass.BirmanCraggs

/-- Extending along `φ` and then along `e` is extending along `e ∘ φ`. -/
theorem extendFun_comp {S X : Type*} {e : S → X} (he : Injective e) {φ : S → S}
    (hφ : Injective φ) (f : S → S) :
    extendFun e (extendFun φ f) = extendFun (e ∘ φ) f := funext fun y => by
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    rw [extendFun_apply he]
    by_cases hx : x ∈ range φ
    · obtain ⟨s, rfl⟩ := hx
      rw [extendFun_apply hφ, show e (φ s) = (e ∘ φ) s from rfl, extendFun_apply (he.comp hφ)]
      rfl
    · rw [extendFun_of_notMem _ hx, extendFun_of_notMem]
      rintro ⟨s, hs⟩
      exact hx ⟨s, he hs⟩
  · rw [extendFun_of_notMem _ hy, extendFun_of_notMem]
    rintro ⟨s, rfl⟩
    exact hy ⟨φ s, rfl⟩

variable {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S]
  {X : Type*} [TopologicalSpace X] [T2Space X]

/-- If `φ u` is a smooth family of embeddings of `S` into itself which starts at the identity and
keeps interior points in the interior, then the extension of a homeomorphism fixing the boundary
along an embedding `e` is joined to its extension along `e ∘ φ 1` by an isotopy of the ambient
manifold. -/
theorem exists_isotopy_extendFun_push {φ : ℝ → S → S}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ fun p : ℝ × S => φ p.1 p.2)
    (hφ0 : ∀ x, φ 0 x = x) (hinj : ∀ u, Injective (φ u))
    (hd : ∀ u x, Injective (mfderiv (𝓡∂ n) (𝓡∂ n) (φ u) x))
    (hint : ∀ u x, (𝓡∂ n).IsInteriorPoint x → (𝓡∂ n).IsInteriorPoint (φ u x))
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ φ.source)
    (hS : TopManifold.IsTopologicalManifold n S) {e : S → X} (he : IsEmbedding e) (f : S ≃ₜ S)
    (hfix : ∀ s ∈ TopManifold.boundary n S, f s = s) (ψ : X ≃ₜ X) (hψ : ⇑ψ = extendFun e f) :
    ∃ Ψ : I → (X ≃ₜ X), Continuous (fun p : I × X => Ψ p.1 p.2) ∧ (∀ y, Ψ 1 y = y) ∧
      ∀ y, extendFun (e ∘ φ 1) f y = Ψ 0 (ψ y) := by
  set B := TopManifold.boundary n S with hB
  have hBc : Bᶜ = (𝓡∂ n).interior S := by
    rw [hB, TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]
  have hBmem : ∀ {u : ℝ} {x : S}, φ u x ∈ B → x ∈ B := fun {u x} hx => by
    by_contra h
    have h' : x ∈ (𝓡∂ n).interior S := hBc ▸ h
    have h'' : φ u x ∈ Bᶜ := by rw [hBc]; exact hint u x h'
    exact h'' hx
  -- the track of the family, open on the interior
  let Q : ℝ × S → ℝ × S := fun p => (p.1, φ p.1 p.2)
  have hQ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓘(ℝ, ℝ).prod (𝓡∂ n)) ∞ Q :=
    contMDiff_fst.prodMk hφ
  have hQloc : ∀ p : ℝ × S, p.2 ∈ Bᶜ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓘(ℝ, ℝ).prod (𝓡∂ n)) ∞ Q p := fun p hp => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
      (Filter.Eventually.of_forall fun q => hQ q) (Manifold.bijective_mfderiv_of_injective ?_)
    · show p ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ n)).interior (ℝ × S)
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, hBc ▸ hp⟩
    · exact (Manifold.injective_mfderiv_iff_of_fst_eq ((hQ p).mdifferentiableAt (by simp))
        fun _ => rfl).2 (hd p.1 p.2)
  have hQopen : IsOpen (Q '' univ ×ˢ Bᶜ) := by
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Φ, hpΦ, hΦ⟩ := hQloc p hp.2
    have hBo : IsOpen (Bᶜ) := hBc ▸ ModelWithCorners.isOpen_interior (n := ∞) (by simp)
    have hs : Φ.source ∩ univ ×ˢ Bᶜ ⊆ Φ.source := inter_subset_left
    refine ⟨Q '' (Φ.source ∩ univ ×ˢ Bᶜ), image_mono inter_subset_right, ?_,
      mem_image_of_mem Q ⟨hpΦ, hp⟩⟩
    rw [(hΦ.mono hs).image_eq]
    exact Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter (isOpen_univ.prod hBo)) hs
  -- the family of extensions inside the surface
  let P : I × S → I × S := fun p => (p.1, φ p.1 p.2)
  have hφc : Continuous fun p : I × S => φ p.1 p.2 :=
    hφ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hP : IsEmbedding P := ((continuous_fst.prodMk hφc).isClosedEmbedding fun p q h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    simp only at h₁ h₂
    rw [h₁] at h₂
    exact Prod.ext h₁ (hinj _ h₂)).isEmbedding
  have hPopen : IsOpen (P '' (univ ×ˢ B)ᶜ) := by
    have : P '' (univ ×ˢ B)ᶜ = (fun p : I × S => ((p.1 : ℝ), p.2)) ⁻¹' (Q '' univ ×ˢ Bᶜ) := by
      ext ⟨t, y⟩
      constructor
      · rintro ⟨⟨s, x⟩, hx, h⟩
        simp only [P, Prod.ext_iff] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨(s, x), ⟨trivial, fun hxB => hx ⟨trivial, hxB⟩⟩, rfl⟩
      · rintro ⟨⟨s, x⟩, hx, h⟩
        simp only [Q, Prod.ext_iff] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨(t, x), fun h => hx.2 h.2, rfl⟩
    rw [this]
    exact hQopen.preimage (by fun_prop)
  have hG : Continuous fun p : I × S => extendFun (φ p.1) f p.2 := by
    refine ((continuous_snd.comp ((continuous_extendFun (T := Unit) hP hPopen
      (F := fun _ q => (q.1, f q.2)) (by fun_prop)
      fun _ q hq => Prod.ext rfl (hfix _ hq.2)).comp
        (continuous_const (y := ()) |>.prodMk continuous_id)))).congr fun p => ?_
    obtain ⟨t, y⟩ := p
    simp only [comp_apply, id_eq]
    by_cases hy : y ∈ range (φ t)
    · obtain ⟨x, rfl⟩ := hy
      rw [extendFun_apply (hinj _), show ((t, φ t x) : I × S) = P (t, x) from rfl,
        extendFun_apply hP.injective]
    · rw [extendFun_of_notMem _ hy, extendFun_of_notMem]
      rintro ⟨⟨s, x⟩, h⟩
      simp only [P, Prod.ext_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hy ⟨x, rfl⟩
  have hk : ∀ t : I, ∃ k : S ≃ₜ S, ⇑k = extendFun (φ t) f := fun t => by
    have hc : Continuous (φ t) := hφc.comp (Continuous.prodMk_right t)
    refine exists_extend (hc.isClosedEmbedding (hinj t)).isEmbedding ?_ f hfix
    have : φ t '' Bᶜ = (fun y : S => ((t : ℝ), y)) ⁻¹' (Q '' univ ×ˢ Bᶜ) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨((t : ℝ), x), ⟨trivial, hx⟩, rfl⟩
      · rintro ⟨⟨s, x⟩, hx, h⟩
        simp only [Q, Prod.ext_iff] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨x, hx.2, rfl⟩
    rw [this]
    exact hQopen.preimage (by fun_prop)
  choose k hk using hk
  have hkfix : ∀ t : I, ∀ b ∈ B, k t b = b := fun t b hb => by
    rw [hk]
    by_cases hy : b ∈ range (φ t)
    · obtain ⟨x, rfl⟩ := hy
      rw [extendFun_apply (hinj _), hfix x (hBmem hb)]
    · exact extendFun_of_notMem _ hy
  -- the isotopy
  let K : I → S ≃ₜ S := fun t => f.symm.trans (k (unitInterval.symm t))
  have hKfix : ∀ t : I, ∀ b ∈ B, K t b = b := fun t b hb => by
    simp only [K, Homeomorph.trans_apply]
    rw [show f.symm b = b by rw [Homeomorph.symm_apply_eq, hfix b hb], hkfix _ b hb]
  have hopen : IsOpen (e '' Bᶜ) := isOpen_image_compl_boundary hS hX he
  choose Ψ hΨ using fun t => exists_extend he hopen (K t) (hKfix t)
  have hK : Continuous fun p : I × S => K p.1 p.2 := by
    refine (hG.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (f.symm.continuous.comp continuous_snd))).congr fun p => ?_
    simp [K, hk]
  refine ⟨Ψ, (continuous_extendFun he hopen hK hKfix).congr fun p => by rw [hΨ],
    fun y => ?_, fun y => ?_⟩
  · rw [hΨ]
    by_cases hy : y ∈ range e
    · obtain ⟨x, rfl⟩ := hy
      rw [extendFun_apply he.injective]
      simp only [K, Homeomorph.trans_apply, hk, unitInterval.symm_one]
      congr 1
      have h0 : ∀ z, φ ((0 : I) : ℝ) z = z := fun z => hφ0 z
      conv_lhs => rw [← h0 (f.symm x)]
      rw [extendFun_apply (hinj _), f.apply_symm_apply, h0]
    · exact extendFun_of_notMem _ hy
  · rw [hψ, hΨ, ← extendFun_comp he.injective (hinj 1) f]
    by_cases hy : y ∈ range e
    · obtain ⟨x, rfl⟩ := hy
      simp [K, hk, extendFun_apply he.injective]
    · simp [extendFun_of_notMem _ hy]

end StableMappingClass.BirmanCraggs
