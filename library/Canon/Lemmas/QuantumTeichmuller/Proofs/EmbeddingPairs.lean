/-
The modular groupoid by pairs of embeddings in the surface.
-/
import Canon.Lemmas.QuantumTeichmuller.MarkedEmbedding
import Canon.Lemmas.QuantumTeichmuller.Proofs.MappingClassSymmetry

/-!
# The modular groupoid of Chekhov and Fock

The morphisms of the modular groupoid of a punctured surface are the pairs of embedded graphs, up to
homotopy and up to the homeomorphisms of the surface.

* `FareySet.exists_modularGroupoid_hom_of_homeomorph`: the morphisms and their composition.
-/

open CategoryTheory
open scoped Manifold

namespace FareySet

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C ι : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S}

/-- **The morphisms of the modular groupoid are classes of pairs of embedded graphs.**  Let `s a` be
an embedded graph of the combinatorial type `a`, given by its dual triangulation, for every `a`.
Another embedding of this graph is the first one followed by a homeomorphism `φ` of the surface that
preserves orientation, and its homotopy class is that of `φ` up to isotopy.  A pair `(φ, ψ)` of
embeddings of the graphs of types `a` and `b` has a class `|φ, ψ|`, and
* every morphism from `a` to `b` is the class of a pair;
* two pairs have the same class exactly when a homeomorphism `χ` carries the first to the second,
  up to isotopy;
* `|φ, ψ|` followed by `|ψ, χ|` is `|φ, χ|`;
* `|φ, ψ|` is a class of the triangulations `φ (s a)` and `ψ (s b)`, on which a homeomorphism acts
  through its lifts to the universal cover. -/
theorem exists_modularGroupoid_hom_of_homeomorph
    (s : modularGroupoid G p cusp ι → IdealTriangulation G p cusp ι)
    (hs : ∀ a, (s a).modularClass = a) :
    ∃ F : ∀ a b : modularGroupoid G p cusp ι, {φ : S ≃ₜ S // o.HomeomorphPreserves o φ} →
        {φ : S ≃ₜ S // o.HomeomorphPreserves o φ} → (a ⟶ b),
      (∀ a b f, ∃ φ ψ, F a b φ ψ = f) ∧
      (∀ a b φ ψ φ' ψ', F a b φ ψ = F a b φ' ψ' ↔
        ∃ (χ : {χ : S ≃ₜ S // o.HomeomorphPreserves o χ}) (H K : C(unitInterval × S, S)),
          (∀ t, (IsHomeomorph fun x => H (t, x)) ∧ IsHomeomorph fun x => K (t, x)) ∧
          (∀ x, H (0, x) = χ.1 (φ.1 x) ∧ K (0, x) = χ.1 (ψ.1 x)) ∧
          ∀ x, H (1, x) = φ'.1 x ∧ K (1, x) = ψ'.1 x) ∧
      (∀ a b c φ ψ χ, F a b φ ψ ≫ F b c ψ χ = F a c φ χ) ∧
      ∀ a b φ ψ (u v : E ≃ₜ E) (Φ Ψ : orderNormalizer G C),
        (∀ e, p (u e) = φ.1 (p e) ∧ p (v e) = ψ.1 (p e)) →
        (∀ c, Filter.map u (cusp c) = cusp ((Φ : Equiv.Perm C) c) ∧
          Filter.map v (cusp c) = cusp ((Ψ : Equiv.Perm C) c)) →
        (Φ • s a).IsModularHom (Ψ • s b) (F a b φ ψ) := by
  rcases isEmpty_or_nonempty (modularGroupoid G p cusp ι) with h | ⟨⟨a₀⟩⟩
  · exact ⟨fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a,
      fun a => isEmptyElim a, fun a => isEmptyElim a⟩
  obtain ⟨H, N, hN, Θ, hH, hNH, hΘ⟩ := (s a₀).exists_mulEquiv_orderNormalizer (o := o)
  choose e he using fun a => MarkedEmbedding.exists_image_eq (hs a)
  let c (φ : {φ : S ≃ₜ S // o.HomeomorphPreserves o φ}) : MappingClassGroup G C :=
    Θ (⟨φ.1, (hH _).2 φ.2⟩ : H)
  have hc (y : MappingClassGroup G C) : ∃ φ, c φ = y := by
    obtain ⟨φ, hφ⟩ := QuotientGroup.mk_surjective (Θ.symm y)
    exact ⟨⟨φ, (hH _).1 φ.2⟩, (congrArg Θ hφ).trans (Θ.apply_symm_apply y)⟩
  -- two products agree exactly if the homeomorphisms are isotopic
  have key (χ φ φ') : c χ * c φ = c φ' ↔ ∃ K : C(unitInterval × S, S),
      (∀ t, IsHomeomorph fun x => K (t, x)) ∧ (∀ x, K (0, x) = χ.1 (φ.1 x)) ∧
        ∀ x, K (1, x) = φ'.1 x := by
    rw [← map_mul, Θ.injective.eq_iff, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem, hNH]
    constructor
    · rintro ⟨K, hK, h0, h1⟩
      refine ⟨K.comp ⟨fun q => (q.1, φ'.1 q.2), by fun_prop⟩, fun t => (hK t).comp
        φ'.1.isHomeomorph, fun x => (h0 _).trans ?_, fun x => h1 _⟩
      simp [div_eq_mul_inv]
    · rintro ⟨K, hK, h0, h1⟩
      refine ⟨K.comp ⟨fun q => (q.1, φ'.1.symm q.2), by fun_prop⟩, fun t => (hK t).comp
        φ'.1.symm.isHomeomorph, fun x => (h0 _).trans ?_, fun x => (h1 _).trans (by simp)⟩
      rfl
  refine ⟨fun a b φ ψ => (c φ • e a).hom (c ψ • e b), fun a b f => ?_, fun a b φ ψ φ' ψ' => ?_,
    fun a b d φ ψ χ => MarkedEmbedding.hom_comp_hom _ _ _, fun a b φ ψ u v Φ Ψ huv hc' => ?_⟩
  · obtain ⟨φ, hφ⟩ := hc 1
    obtain ⟨e', rfl⟩ := (e a).exists_eq_hom f
    obtain ⟨y, rfl⟩ := (e b).exists_smul_eq e'
    obtain ⟨ψ, rfl⟩ := hc y
    exact ⟨φ, ψ, congrArg (fun x : MarkedEmbedding a => x.hom (c ψ • e b))
      ((congrArg (· • e a) hφ).trans (one_smul _ (e a)))⟩
  · rw [MarkedEmbedding.hom_eq_hom_iff]
    constructor
    · rintro ⟨y, h1, h2⟩
      obtain ⟨χ, rfl⟩ := hc y
      rw [← mul_smul] at h1 h2
      obtain ⟨K, hK, h0, h1⟩ := (key χ φ φ').1 (MarkedEmbedding.smul_left_injective h1)
      obtain ⟨K', hK', h0', h1'⟩ := (key χ ψ ψ').1 (MarkedEmbedding.smul_left_injective h2)
      exact ⟨χ, K, K', fun t => ⟨hK t, hK' t⟩, fun x => ⟨h0 x, h0' x⟩, fun x => ⟨h1 x, h1' x⟩⟩
    · rintro ⟨χ, K, K', hK, h0, h1⟩
      refine ⟨c χ, ?_, ?_⟩
      · rw [← mul_smul, (key χ φ φ').2 ⟨K, fun t => (hK t).1, fun x => (h0 x).1, fun x => (h1 x).1⟩]
      · rw [← mul_smul, (key χ ψ ψ').2 ⟨K', fun t => (hK t).2, fun x => (h0 x).2,
          fun x => (h1 x).2⟩]
  · have hlift (φ : {φ : S ≃ₜ S // o.HomeomorphPreserves o φ}) (u : E ≃ₜ E)
        (Φ : orderNormalizer G C) (hu : ∀ e, p (u e) = φ.1 (p e))
        (hΦ : ∀ c, Filter.map u (cusp c) = cusp ((Φ : Equiv.Perm C) c)) : c φ = Φ := by
      obtain ⟨Φ', hΦ', h⟩ := (hΘ ⟨φ.1, (hH _).2 φ.2⟩).2 u hu
      refine h.trans (congrArg _ (Subtype.ext (Equiv.ext fun x => ?_)))
      by_contra hne
      have hd := (s a₀).disjoint_cusp _ _ hne
      have := (s a₀).cusp_neBot ((Φ' : Equiv.Perm C) x)
      rw [← hΦ, hΦ', disjoint_self] at hd
      exact this.ne hd
    refine ⟨c φ • e a, c ψ • e b, ?_, ?_, rfl⟩
    · rw [hlift φ u Φ (fun x => (huv x).1) fun x => (hc' x).1]
      exact congrArg (Φ • ·) (he a)
    · rw [hlift ψ v Ψ (fun x => (huv x).2) fun x => (hc' x).2]
      exact congrArg (Ψ • ·) (he b)

end FareySet
