import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedSetup
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExteriorFlags
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.OffCoresSign

/-!
# Tubes about the cores and an auxiliary circle

A homeomorphism that carries circles onto subcomplexes carries their tubes to open periodic tubes
about the subcomplexes, and in a setup of a surgery the points of these tubes come from explicit
points of the sphere.

## Main results

* `Canon.exists_carriedTubes`
* `Canon.Link.IsSurgeryGluing.coe_symm_eq_tubePoint`
* `Canon.Link.IsSurgeryGluing.exists_setupTubes`
-/

noncomputable section

open Set Function Topology Complex
open scoped Manifold ContDiff
open Canon.BasedChainComplex (IsSquareZero twist ofFaces weightTwist)

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A homeomorphism carries disjoint periodic tubes to open periodic tubes, each about the image
of its axis and, off it, missing all of them. -/
theorem exists_carriedTubes {ι : Type*} {σ : ι → ℝ × ℂ → M}
    (hd : ∀ a p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ a) p)
    (hper : ∀ a t z, σ a (t + 1, z) = σ a (t, z))
    (hinj : ∀ a b p q, σ a p = σ b q → a = b ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) (h : M ≃ₜ M)
    {A : ι → Set M} (hcore : ∀ a, h '' range (fun t => σ a (t, 0)) = A a) :
    ∃ Φ : ι → C(ℝ × ℂ, M), ∀ a, (∀ p, Φ a p = h (σ a p)) ∧
      (∀ (p : ℝ × ℂ) (k : ℤ), Φ a (p.1 + k, p.2) = Φ a p) ∧ IsOpenMap (Φ a) ∧
      (∀ p q, Φ a p = Φ a q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) ∧
      range (fun t : ℝ => Φ a (t, 0)) = A a ∧ A a ⊆ range (Φ a) ∧ IsOpen (range (Φ a)) ∧
      ∀ p : ℝ × ℂ, p.2 ≠ 0 → Φ a p ∉ ⋃ b, A b := by
  have hloc : ∀ a, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ a) := hd
  let Φ : ι → C(ℝ × ℂ, M) := fun a =>
    ⟨h ∘ σ a, h.continuous.comp (hloc a).isLocalHomeomorph.continuous⟩
  have hopen : ∀ a, IsOpenMap (Φ a) := fun a => h.isOpenMap.comp (hloc a).isOpenMap
  refine ⟨Φ, fun a => ⟨fun p => rfl, fun p k => congrArg h ?_, hopen a,
    fun p q e => (hinj a a p q (h.injective e)).2, ?_, ?_, (hopen a).isOpen_range, ?_⟩⟩
  · obtain ⟨t, z⟩ := p
    simpa using (show Periodic (fun t => σ a (t, z)) 1 from fun t => hper a t z).int_mul k t
  · rw [← hcore a, ← range_comp]
    rfl
  · rw [← hcore a]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨(t, 0), rfl⟩
  · intro p hp hmem
    obtain ⟨b, hb⟩ := mem_iUnion.1 hmem
    rw [← hcore b] at hb
    obtain ⟨_, ⟨t, rfl⟩, e⟩ := hb
    exact hp (hinj b a _ p (h.injective e)).2.1

namespace Link

variable [IsManifold (𝓡 3) ∞ M] {L : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Where a homeomorphism between complements is the gluing map followed by a homeomorphism, the
preimage of the image of a point off the link is that point. -/
theorem IsSurgeryGluing.coe_symm_eq (g : L.IsSurgeryGluing o τ ψ σ) {K : Set SphereThree}
    (hK : L.sphereImage ⊆ K) {C : Set M} {h : M ≃ₜ M} (e : ↥Kᶜ ≃ₜ ↥Cᶜ)
    (he : ∀ q, (e q : M) = h (ψ q)) {y : ↥Cᶜ} {x : SphereThree} (hx : x ∉ L.sphereImage)
    (hy : (y : M) = h (ψ x)) : (e.symm y : SphereThree) = x := by
  have h' := he (e.symm y)
  rw [e.apply_symm_apply, hy] at h'
  exact (g.exterior_injective hx (fun hm => (e.symm y).2 (hK hm)) (h.injective h')).symm

/-- In the coordinates of the sphere a point of a carried new solid torus off its core is the
point of the tube with the circle factors exchanged. -/
theorem IsSurgeryGluing.coe_symm_eq_tubePoint (g : L.IsSurgeryGluing o τ ψ σ)
    {K : Set SphereThree} (hK : L.sphereImage ⊆ K) {C : Set M} {h : M ≃ₜ M}
    (e : ↥Kᶜ ≃ₜ ↥Cᶜ) (he : ∀ q, (e q : M) = h (ψ q)) {y : ↥Cᶜ} {i : Fin L.numComponents}
    {t u r : ℝ} (hr : 0 < r) (hy : (y : M) = h (σ i (t, r * unitPoint u))) :
    (e.symm y : SphereThree) = toSphereThree (τ i (u, r * unitPoint t)) := by
  refine g.coe_symm_eq hK e he ?_ (hy.trans (congrArg h (g.gluing i t u r hr)))
  rintro ⟨x, hx, e'⟩
  obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
  have h' := (g.tubes.eq_imp j i (s, 0) (u, r * unitPoint t)
    ((g.tubes.core j s).trans (toSphereThree_injective e'))).2.1
  simp [unitPoint, hr.ne', Circle.coe_exp] at h'

/-- In a setup of a surgery and a link off it the complement of both links maps onto that of the
images of their curves, and the thinned tori and the tubes are carried to open periodic tubes. -/
theorem IsSurgeryGluing.exists_setupTubes {U : Link} {δ : Fin L.numComponents → ℝ}
    {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (g : L.IsSurgeryGluing o τ ψ fun i q => σ i (q.1, squeeze (δ i) q.2))
    (hτU : U.IsOpenTubeFamily τU) (hoff : ∀ j q, toSphereThree (τU j q) ∉ L.sphereImage)
    (hinj : ∀ a b x y, coresLinkTubes δ ψ σ τU a x = coresLinkTubes δ ψ σ τU b y →
      a = b ∧ y.2 = x.2 ∧ ∃ m : ℤ, y.1 = x.1 + m)
    (h : M ≃ₜ M) {A : Fin L.numComponents ⊕ Fin U.numComponents → Set M}
    (hcore : ∀ i, h '' range (fun t => σ i (t, 0)) = A (Sum.inl i))
    (hlink : ∀ j, h '' range (fun t => ψ (toSphereThree (U.curve j t))) = A (Sum.inr j))
    {C : Set M} (hC : C = ⋃ a, A a) {K : Set SphereThree}
    (hK : K = L.sphereImage ∪ U.sphereImage) :
    ∃ (e : ↥Kᶜ ≃ₜ ↥Cᶜ) (Φ : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ × ℂ, M)),
      (∀ q, (e q : M) = h (ψ q)) ∧
      ∀ a, (∀ p, Φ a p = h (coresLinkTubes δ ψ σ τU a p)) ∧
        (∀ (p : ℝ × ℂ) (k : ℤ), Φ a (p.1 + k, p.2) = Φ a p) ∧ IsOpenMap (Φ a) ∧
        (∀ p q, Φ a p = Φ a q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) ∧
        range (fun t : ℝ => Φ a (t, 0)) = A a ∧ A a ⊆ range (Φ a) ∧ IsOpen (range (Φ a)) ∧
        (∀ p : ℝ × ℂ, p.2 ≠ 0 → Φ a p ∉ C) := by
  subst hC hK
  obtain ⟨Φ, hΦ⟩ := exists_carriedTubes (isLocalDiffeomorphAt_coresLinkTubes g hτU hoff)
    (coresLinkTubes_periodic g hτU) hinj h (A := A) fun a => by
      rcases a with i | j
      · simpa only [coresLinkTubes, Sum.elim_inl, squeeze_zero] using hcore i
      · simpa only [coresLinkTubes, Sum.elim_inr, hτU.core] using hlink j
  obtain ⟨-, -, -, _, hψ⟩ := g.exists_coresHomeomorph
  let E : ↥((L.sphereImage ∪ U.sphereImage)ᶜ : Set SphereThree) → M := fun q => h (ψ q)
  have hE : IsEmbedding E :=
    h.isEmbedding.comp ((IsEmbedding.subtypeVal.comp hψ.homeomorph.isEmbedding).comp
      (IsEmbedding.inclusion (compl_subset_compl.2 subset_union_left)))
  have hr : range E = (⋃ a, A a)ᶜ := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨⟨q, hq⟩, rfl⟩ hm
      obtain ⟨i | j, ha⟩ := mem_iUnion.1 hm
      · rw [← hcore] at ha
        obtain ⟨_, ⟨t, rfl⟩, ht⟩ := ha
        exact g.core_notMem i t ⟨q, fun h' => hq (Or.inl h'), by
          simpa [squeeze_zero] using (h.injective ht).symm⟩
      · rw [← hlink] at ha
        obtain ⟨_, ⟨t, rfl⟩, ht⟩ := ha
        have hU : toSphereThree (U.curve j t) ∉ L.sphereImage := hτU.core j t ▸ hoff j (t, 0)
        refine hq (Or.inr ?_)
        rw [← g.exterior_injective hU (fun h' => hq (Or.inl h')) (h.injective ht)]
        exact ⟨_, mem_iUnion.2 ⟨j, t, rfl⟩, rfl⟩
    · rcases g.cover (h.symm x) with ⟨q, hq, e'⟩ | ⟨i, t, e'⟩
      · refine ⟨⟨q, fun h' => h'.elim hq fun hU => hx ?_⟩, (congrArg h e').trans (by simp)⟩
        obtain ⟨y, hy, rfl⟩ := hU
        obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
        refine mem_iUnion.2 ⟨Sum.inr j, hlink j ▸ ⟨_, ⟨t, rfl⟩, ?_⟩⟩
        exact (congrArg h e').trans (by simp)
      · refine (hx (mem_iUnion.2 ⟨Sum.inl i, hcore i ▸ ⟨_, ⟨t, rfl⟩, ?_⟩⟩)).elim
        simp only [squeeze_zero] at e'
        exact (congrArg h e').trans (by simp)
  exact ⟨hE.toHomeomorph.trans (Homeomorph.setCongr hr), Φ, fun q => rfl, hΦ⟩

end Link

namespace SmoothTriangulation

variable [IsManifold (𝓡 3) 1 M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)}

variable [T2Space M]

end SmoothTriangulation

end Canon

end
