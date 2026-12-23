/-
The mapping class group of a punctured surface is the group of the symmetries of its Farey set.
-/
import Canon.Lemmas.Covering.LiftConjugation
import Canon.Lemmas.FareySet.SymmetryIsotopy
import Canon.Lemmas.FareySet.SymmetryOrientation
import Canon.Lemmas.QuantumTeichmuller.SymmetryRealization
import Canon.Lemmas.Surface.IdealTriangulation.Proofs.Baer

/-!
# Mapping classes as symmetries of the Farey set

For a surface with an ideal triangulation, sending the isotopy class of an orientation-preserving
homeomorphism to the action of its lifts on the cusps of the universal cover is an isomorphism onto
the group of the symmetries of the Farey set modulo the deck transformations.

* `FareySet.IdealTriangulation.exists_mulEquiv_orderNormalizer`: the isomorphism.
-/

noncomputable section

open Set Surface
open scoped Manifold

namespace FareySet.IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C ι : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E}

/-- A homeomorphism whose lift acts on the cusps as a deck transformation acts on the fundamental
group as an inner automorphism. -/
theorem induces_one_of_isSymmetryOver (T : IdealTriangulation G p cusp ι) {φ : S ≃ₜ S}
    {Φ : Equiv.Perm C} (h : IsSymmetryOver p cusp φ Φ) {g : G} (hg : ∀ c, Φ c = g • c) (x : S) :
    φ.Induces (MonoidHom.id (FundamentalGroup S x)) 1 := by
  obtain ⟨Ψ, hΨ, hc⟩ := h
  have hp := T.isQuotientCoveringMap
  have := hp.toContinuousConstSMul
  obtain ⟨α, hα, hαc⟩ := T.exists_mulEquiv_of_lift hΨ hc
  -- the automorphism of the deck group is the conjugation by `g`
  have hconj : ∀ h : G, α h = g * h * g⁻¹ := fun h => by
    obtain ⟨a, b, -, hab, -, -⟩ := T.exists_three
    have key : ∀ c, (g * h * g⁻¹)⁻¹ • α h • (g • c) = g • c := fun c => by
      rw [← hg c, ← hαc, hg, hg, mul_inv_rev, mul_inv_rev, inv_inv]
      simp [mul_smul]
    have := T.eq_one_of_smul_eq ((g * h * g⁻¹)⁻¹ * α h) (g • a) (g • b)
      (fun e => hab (smul_left_cancel g e)) (by rw [mul_smul, key]) (by rw [mul_smul, key])
    exact (inv_mul_eq_one.1 this).symm
  obtain ⟨e, rfl⟩ := hp.surjective x
  have : PathConnectedSpace S := hp.surjective.pathConnectedSpace hp.continuous
  let r := PathConnectedSpace.somePath (φ (p e)) (p e)
  obtain ⟨δ, hδ⟩ := hp.exists_deckEquiv_map (ψ := (φ : C(S, S))) (θ := α.toMonoidHom)
    Ψ.continuous hΨ hα ⟨e, rfl⟩ r
  let c := (hp.deckEquiv ⟨e, rfl⟩).symm (δ * g)
  have h1 : φ.Induces (MonoidHom.id (FundamentalGroup S (p e))) (MulAut.conj c) := by
    refine ⟨r, fun z => (hp.deckEquiv ⟨e, rfl⟩).injective ?_⟩
    rw [MonoidHom.id_apply, MonoidHom.id_apply, hδ, MulAut.conj_apply, map_mul, map_mul, map_inv,
      MulEquiv.apply_symm_apply]
    show _ = δ * α _ * δ⁻¹
    rw [hconj, mul_inv_rev]
    simp only [mul_assoc]
  have h2 := h1.conj_mul c⁻¹
  rwa [← map_mul, inv_mul_cancel, map_one] at h2

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S}

/-- **The mapping class group of a punctured surface is the group of the symmetries of its Farey
set modulo the deck transformations.**  Let the surface `S` have an ideal triangulation.  Let `H` be
the group of the homeomorphisms of `S` that preserve orientation, and `N` the normal subgroup of
those isotopic to the identity.  Every member of `H` has a lift to the universal cover, every lift
acts on the cusps by a symmetry of the Farey set, and sending the homeomorphism to this symmetry is
an isomorphism from the group `H ⧸ N` of the isotopy classes. -/
theorem exists_mulEquiv_orderNormalizer (T : IdealTriangulation G p cusp ι) :
    ∃ (H : Subgroup (S ≃ₜ S)) (N : Subgroup H) (_ : N.Normal)
      (Θ : H ⧸ N ≃* orderNormalizer G C ⧸ deckSymmetries G C),
      (∀ φ, φ ∈ H ↔ o.HomeomorphPreserves o φ) ∧
      (∀ φ : H, φ ∈ N ↔ ∃ F : C(unitInterval × S, S), (∀ t, IsHomeomorph fun x => F (t, x)) ∧
        (∀ x, F (0, x) = (φ : S ≃ₜ S) x) ∧ ∀ x, F (1, x) = x) ∧
      ∀ φ : H, (∃ Ψ : E ≃ₜ E, ∀ e, p (Ψ e) = (φ : S ≃ₜ S) (p e)) ∧
        ∀ Ψ : E ≃ₜ E, (∀ e, p (Ψ e) = (φ : S ≃ₜ S) (p e)) → ∃ Φ : orderNormalizer G C,
          (∀ c, Filter.map Ψ (cusp c) = cusp ((Φ : Equiv.Perm C) c)) ∧ Θ φ = Φ := by
  have hp := T.isQuotientCoveringMap
  obtain ⟨n, T₀, -⟩ := T.exists_surface
  have := T₀.t2Space
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have := hp.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  have : PathConnectedSpace S := hp.surjective.pathConnectedSpace hp.continuous
  have hlift : ∀ φ : S ≃ₜ S, ∃ Φ, IsSymmetryOver p cusp φ Φ := fun φ => by
    obtain ⟨Ψ, -, hΨ, -⟩ := hp.exists_lift_homeomorph φ
    obtain ⟨Φ, hΦ⟩ := T.exists_perm_cusp hΨ
    exact ⟨Φ, Ψ, hΨ, hΦ⟩
  have hH : ∀ φ, φ ∈ homeoGroup o (∅ : Set S) ↔ o.HomeomorphPreserves o φ := fun φ =>
    ⟨fun h => h.1, fun h => ⟨h, fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact absurd hx (notMem_empty x), image_empty _⟩⟩
  -- isotopic homeomorphisms have the same class
  have huniq : ∀ {φ φ' : S ≃ₜ S} (F : C(unitInterval × S, S)),
      (∀ t, IsHomeomorph fun x => F (t, x)) → (∀ x, F (0, x) = φ x) → (∀ x, F (1, x) = φ' x) →
      ∀ {Φ Φ' : orderNormalizer G C}, IsSymmetryOver p cusp φ Φ → IsSymmetryOver p cusp φ' Φ' →
        (Φ : MappingClassGroup G C) = Φ' := by
    intro φ φ' F hF h0 h1 Φ Φ' h h'
    obtain ⟨g, hg⟩ := T.exists_smul_of_isotopy ⟨fun q => F (q.1, φ.symm q.2), by fun_prop⟩
      (fun t => (hF t).comp φ.symm.isHomeomorph) (fun x => by simp [h0]) (fun x => by simp [h1])
      h h'
    obtain ⟨g', hg'⟩ := (Φ⁻¹).2.2.1 g
    refine QuotientGroup.eq.2 (mem_deckSymmetries.2 ⟨g', fun c => ?_⟩)
    rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, hg, hg']
    exact congrArg (g' • ·) ((Φ : Equiv.Perm C).symm_apply_apply c)
  have hsame : ∀ {φ : S ≃ₜ S} {Φ Φ' : orderNormalizer G C}, IsSymmetryOver p cusp φ Φ →
      IsSymmetryOver p cusp φ Φ' → (Φ : MappingClassGroup G C) = Φ' := fun {φ} =>
    huniq ((φ : C(S, S)).comp .snd) (fun _ => φ.isHomeomorph) (fun _ => rfl) fun _ => rfl
  choose Φ hΦ using fun φ : homeoGroup o (∅ : Set S) => hlift φ
  let Φ' (φ : homeoGroup o (∅ : Set S)) : orderNormalizer G C :=
    ⟨Φ φ, T.mem_orderNormalizer_of_isSymmetryOver φ.2.1 (hΦ φ)⟩
  let f : homeoGroup o (∅ : Set S) →* MappingClassGroup G C :=
    MonoidHom.mk' (fun φ => Φ' φ) fun φ φ' =>
      hsame (Φ' := Φ' φ * Φ' φ') (hΦ (φ * φ')) ((hΦ φ).mul (hΦ φ'))
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨φ, Ψ, hΨ, -, hne⟩ := T.exists_homeomorph_of_orderNormalizer y
    obtain ⟨Φ₀, hΦ₀⟩ := T.exists_perm_cusp hΨ
    have h : IsSymmetryOver p cusp φ y := ⟨Ψ, hΨ, fun c => by
      rw [hΦ₀]
      by_contra hne'
      have := hne c
      rw [hΦ₀] at this
      exact this.ne (disjoint_iff.1 (T.disjoint_cusp _ _ fun e => hne' (congrArg cusp e)))⟩
    exact ⟨⟨φ, (hH φ).2 (T.homeomorphPreserves_of_isSymmetryOver h)⟩, hsame (hΦ _) h⟩
  refine ⟨homeoGroup o ∅, f.ker, inferInstance, QuotientGroup.quotientKerEquivOfSurjective f hsurj,
    hH, fun φ => ⟨fun h => ?_, fun ⟨F, hF, h0, h1⟩ => huniq F hF h0 (φ' := 1) h1 (Φ' := 1) (hΦ φ)
      IsSymmetryOver.one⟩, fun φ => ⟨(hΦ φ).imp fun _ h => h.1, fun Ψ hΨ => ?_⟩⟩
  · obtain ⟨g, hg⟩ := mem_deckSymmetries.1 ((QuotientGroup.eq_one_iff _).1 h)
    obtain ⟨x⟩ : Nonempty S := PathConnectedSpace.nonempty
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 <| T₀.isotopicThrough_one_of_induces
      (fun s => ⟨chartAt _ s, mem_chart_source _ s⟩) (T.induces_one_of_isSymmetryOver (hΦ φ) hg x)
    exact ⟨F, fun t => (hF t).elim fun k hk => (funext hk.2 : ⇑k = _) ▸ k.isHomeomorph, h0, h1⟩
  · obtain ⟨Φ₀, hΦ₀⟩ := T.exists_perm_cusp hΨ
    exact ⟨⟨Φ₀, T.mem_orderNormalizer_of_isSymmetryOver φ.2.1 ⟨Ψ, hΨ, hΦ₀⟩⟩, hΦ₀,
      hsame (hΦ φ) ⟨Ψ, hΨ, hΦ₀⟩⟩

end FareySet.IdealTriangulation
