import Canon.QuantumTrace.GluingHom

/-!
# The maps of Chekhov–Fock algebras induced by gluings

The embedding of Chekhov–Fock algebras induced by a gluing of two triangulated surfaces sends a
monomial to the tensor product of the monomials whose exponents are pulled back along the two
maps of edges; it is determined by its values on the generators, it is injective, it carries
the balanced subalgebra into the tensor product of the balanced subalgebras, and a tensor
product of two monomials lies in its image exactly when the exponents at the two glued edges
agree.  The map of balanced algebras induced by a self-gluing sends a balanced monomial to the
monomial with the pulled back exponent, and it is injective as well.

## Main results

* `Surface.IdealTriangulation.Gluing.chekhovFockHom_monomial`,
  `Surface.IdealTriangulation.Gluing.chekhovFockHom_gen_glued`,
  `Surface.IdealTriangulation.Gluing.chekhovFockHom_gen_edgeMap₁`,
  `Surface.IdealTriangulation.Gluing.chekhovFockHom_gen_edgeMap₂`,
  `Surface.IdealTriangulation.Gluing.chekhovFockHom_injective`,
  `Surface.IdealTriangulation.Gluing.eq_chekhovFockHom`,
  `Surface.IdealTriangulation.Gluing.chekhovFockHom_mem_range_map_val`,
  `Surface.IdealTriangulation.Gluing.tmul_mem_range_chekhovFockHom_iff`.
* `Surface.IdealTriangulation.SelfGluing.balancedHom_monomial`,
  `Surface.IdealTriangulation.SelfGluing.balancedHom_injective`,
  `Surface.IdealTriangulation.SelfGluing.coe_balancedHom_gen_sq_glued`,
  `Surface.IdealTriangulation.SelfGluing.monomial_notMem_range_balancedHom`.
* `Surface.IdealTriangulation.SelfGluing.coe_balancedHom`: the map of balanced algebras induced
  by a self-gluing is the restriction of the embedding of the full Chekhov–Fock algebras.
-/

open scoped TensorProduct

namespace Surface.IdealTriangulation

open Skein

universe u v w

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂] [Fintype F] {E₁ E₂ E : Type w}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E} {R : Type*} [CommRing R]

/-! ### The embedding induced by a gluing of two surfaces -/

/-- The embedding of Chekhov–Fock algebras induced by a gluing, on a monomial. -/
theorem Gluing.chekhovFockHom_monomial (G : Gluing T₁ T₂ T) (w : Rˣ) (k : E → ℤ) :
    G.chekhovFockHom w (ChekhovFock.monomial (R := R) w T.side k) =
      ChekhovFock.monomial w T₁.side (k ∘ G.edgeMap₁) ⊗ₜ[R]
        ChekhovFock.monomial w T₂.side (k ∘ G.edgeMap₂) := by
  rw [ChekhovFock.monomial_eq_e, ChekhovFock.monomial_eq_e, ChekhovFock.monomial_eq_e]
  exact QuantumTorus.mapTensor_e _ _ _ k

/-- The embedding of Chekhov–Fock algebras induced by a gluing sends the generator of the glued
edge to the tensor product of the generators of the two glued edges. -/
theorem Gluing.chekhovFockHom_gen_glued [DecidableEq E₁] [DecidableEq E₂] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (w : Rˣ) :
    G.chekhovFockHom w (ChekhovFock.gen w T.side (G.edgeMap₁ G.edge₁) : ChekhovFock R w T.side) =
      (ChekhovFock.gen w T₁.side G.edge₁ : ChekhovFock R w T₁.side) ⊗ₜ[R]
        (ChekhovFock.gen w T₂.side G.edge₂ : ChekhovFock R w T₂.side) := by
  rw [ChekhovFock.coe_gen, G.chekhovFockHom_monomial, G.single_comp_edgeMap₁,
    G.single_edgeMap₁_edge₁_comp_edgeMap₂, ChekhovFock.coe_gen, ChekhovFock.coe_gen]

/-- The embedding of Chekhov–Fock algebras induced by a gluing sends the generator of an edge of
the first piece other than the glued one to the generator of that edge, in the first factor. -/
theorem Gluing.chekhovFockHom_gen_edgeMap₁ [DecidableEq E₁] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (w : Rˣ) {a : E₁} (ha : a ≠ G.edge₁) :
    G.chekhovFockHom w (ChekhovFock.gen w T.side (G.edgeMap₁ a) : ChekhovFock R w T.side) =
      (ChekhovFock.gen w T₁.side a : ChekhovFock R w T₁.side) ⊗ₜ[R] 1 := by
  rw [ChekhovFock.coe_gen, G.chekhovFockHom_monomial, G.single_comp_edgeMap₁,
    G.single_edgeMap₁_comp_edgeMap₂ ha, ChekhovFock.monomial_zero, ChekhovFock.coe_gen]

/-- The embedding of Chekhov–Fock algebras induced by a gluing sends the generator of an edge of
the second piece other than the glued one to the generator of that edge, in the second
factor. -/
theorem Gluing.chekhovFockHom_gen_edgeMap₂ [DecidableEq E₂] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (w : Rˣ) {b : E₂} (hb : b ≠ G.edge₂) :
    G.chekhovFockHom w (ChekhovFock.gen w T.side (G.edgeMap₂ b) : ChekhovFock R w T.side) =
      1 ⊗ₜ[R] (ChekhovFock.gen w T₂.side b : ChekhovFock R w T₂.side) := by
  rw [ChekhovFock.coe_gen, G.chekhovFockHom_monomial, G.single_comp_edgeMap₂,
    G.single_edgeMap₂_comp_edgeMap₁ hb, ChekhovFock.monomial_zero, ChekhovFock.coe_gen]

/-- The embedding of Chekhov–Fock algebras induced by a gluing is injective. -/
theorem Gluing.chekhovFockHom_injective (G : Gluing T₁ T₂ T) (w : Rˣ) :
    Function.Injective (G.chekhovFockHom (R := R) w) := by
  refine QuantumTorus.mapTensor_injective _ _ _ fun a b h => ?_
  funext e
  rcases G.exists_edgeMap e with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact congrFun (congrArg Prod.fst h) x
  · exact congrFun (congrArg Prod.snd h) x

/-- With finitely many edges, an algebra map that takes the values of the embedding induced by
a gluing on the generators is that embedding. -/
theorem Gluing.eq_chekhovFockHom [Finite E] [DecidableEq E₁] [DecidableEq E₂] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (w : Rˣ)
    (Φ : ChekhovFock R w T.side →ₐ[R] ChekhovFock R w T₁.side ⊗[R] ChekhovFock R w T₂.side)
    (h₀ : Φ (ChekhovFock.gen w T.side (G.edgeMap₁ G.edge₁) : ChekhovFock R w T.side) =
      (ChekhovFock.gen w T₁.side G.edge₁ : ChekhovFock R w T₁.side) ⊗ₜ[R]
        (ChekhovFock.gen w T₂.side G.edge₂ : ChekhovFock R w T₂.side))
    (h₁ : ∀ a, a ≠ G.edge₁ →
      Φ (ChekhovFock.gen w T.side (G.edgeMap₁ a) : ChekhovFock R w T.side) =
        (ChekhovFock.gen w T₁.side a : ChekhovFock R w T₁.side) ⊗ₜ[R] 1)
    (h₂ : ∀ b, b ≠ G.edge₂ →
      Φ (ChekhovFock.gen w T.side (G.edgeMap₂ b) : ChekhovFock R w T.side) =
        1 ⊗ₜ[R] (ChekhovFock.gen w T₂.side b : ChekhovFock R w T₂.side)) :
    Φ = G.chekhovFockHom w := by
  refine ChekhovFock.algHom_ext_gen w T.side fun e => ?_
  rcases G.exists_edgeMap e with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · by_cases ha : a = G.edge₁
    · subst ha
      rw [h₀, G.chekhovFockHom_gen_glued]
    · rw [h₁ a ha, G.chekhovFockHom_gen_edgeMap₁ w ha]
  · by_cases hb : b = G.edge₂
    · subst hb
      rw [← G.edgeMap₁_edge₁, h₀, G.chekhovFockHom_gen_glued]
    · rw [h₂ b hb, G.chekhovFockHom_gen_edgeMap₂ w hb]

/-- The embedding of Chekhov–Fock algebras induced by a gluing carries the balanced subalgebra
of the glued triangulation into the tensor product of the balanced subalgebras of the two
pieces, read in the tensor product of the two Chekhov–Fock algebras. -/
theorem Gluing.chekhovFockHom_mem_range_map_val (G : Gluing T₁ T₂ T) (w : Rˣ)
    {x : ChekhovFock R w T.side} (hx : x ∈ ChekhovFock.balanced (R := R) w T.side) :
    G.chekhovFockHom w x ∈
      (Algebra.TensorProduct.map (ChekhovFock.balanced (R := R) w T₁.side).val
        (ChekhovFock.balanced (R := R) w T₂.side).val).range := by
  refine Submodule.span_induction
    (p := fun y _ => G.chekhovFockHom w y ∈
      (Algebra.TensorProduct.map (ChekhovFock.balanced (R := R) w T₁.side).val
        (ChekhovFock.balanced (R := R) w T₂.side).val).range) ?_ ?_ ?_ ?_
    ((ChekhovFock.mem_balanced_iff w T.side).1 hx)
  · rintro _ ⟨k, hk, rfl⟩
    refine ⟨(⟨ChekhovFock.monomial w T₁.side (k ∘ G.edgeMap₁),
        ChekhovFock.monomial_mem_balanced w T₁.side (G.comp_edgeMap₁_mem hk)⟩ :
          ChekhovFock.balanced (R := R) w T₁.side) ⊗ₜ[R]
      (⟨ChekhovFock.monomial w T₂.side (k ∘ G.edgeMap₂),
        ChekhovFock.monomial_mem_balanced w T₂.side (G.comp_edgeMap₂_mem hk)⟩ :
          ChekhovFock.balanced (R := R) w T₂.side), ?_⟩
    change Algebra.TensorProduct.map _ _ (_ ⊗ₜ[R] _) = _
    rw [Algebra.TensorProduct.map_tmul, G.chekhovFockHom_monomial]
    rfl
  · rw [map_zero]
    exact zero_mem _
  · intro u v _ _ ihu ihv
    rw [map_add]
    exact add_mem ihu ihv
  · intro r u _ ihu
    rw [map_smul]
    exact Subalgebra.smul_mem _ ihu r

/-- Over a nontrivial ring, the tensor product of a monomial of the first piece and a monomial
of the second piece lies in the image of the embedding induced by a gluing exactly when the two
monomials have the same exponent at the two glued edges. -/
theorem Gluing.tmul_mem_range_chekhovFockHom_iff [Nontrivial R] (G : Gluing T₁ T₂ T) (w : Rˣ)
    (a : E₁ → ℤ) (b : E₂ → ℤ) :
    ChekhovFock.monomial (R := R) w T₁.side a ⊗ₜ[R] ChekhovFock.monomial (R := R) w T₂.side b ∈
        Set.range (G.chekhovFockHom (R := R) w) ↔ a G.edge₁ = b G.edge₂ := by
  constructor
  · intro h
    by_contra hab
    rw [ChekhovFock.monomial_eq_e, ChekhovFock.monomial_eq_e] at h
    refine QuantumTorus.e_tmul_e_notMem_range_mapTensor (R := R) (q := w) _ _
      (fun x y => (G.edgeForm_eq x y).symm) (a := a) (b := b) (fun c hc => hab ?_) h
    have h₁ : c (G.edgeMap₁ G.edge₁) = a G.edge₁ := congrFun (congrArg Prod.fst hc) G.edge₁
    have h₂ : c (G.edgeMap₂ G.edge₂) = b G.edge₂ := congrFun (congrArg Prod.snd hc) G.edge₂
    rw [← h₁, ← h₂, G.edgeMap₁_edge₁]
  · intro hab
    obtain ⟨k, rfl, rfl⟩ := G.exists_comp_edgeMap_eq hab
    exact ⟨_, G.chekhovFockHom_monomial w k⟩

/-! ### The map of balanced algebras induced by a self-gluing -/

/-- The map of balanced Chekhov–Fock algebras induced by a self-gluing, on the image of a
generator under `latticeEquiv`. -/
theorem SelfGluing.balancedHom_latticeEquiv_e (G : SelfGluing T₁ T) (w : Rˣ)
    (k : balancedExponents T.side) :
    G.balancedHom w (QuantumTorus.latticeEquiv (R := R) w (edgeForm T.side)
        (balancedExponents T.side) (QuantumTorus.e w _ k)) =
      QuantumTorus.latticeEquiv (R := R) w (edgeForm T₁.side) (balancedExponents T₁.side)
          (QuantumTorus.e w _ (G.balancedPullback k)) := by
  change QuantumTorus.latticeEquiv w _ _ (QuantumTorus.map _ _
    ((QuantumTorus.latticeEquiv w _ _).symm (QuantumTorus.latticeEquiv w _ _ _))) = _
  rw [AlgEquiv.symm_apply_apply, QuantumTorus.map_e]

/-- The map of balanced Chekhov–Fock algebras induced by a self-gluing sends the monomial with
balanced exponent `k` to the monomial with exponent `k ∘ G.edgeMap`. -/
theorem SelfGluing.balancedHom_monomial (G : SelfGluing T₁ T) (w : Rˣ) {k : E → ℤ}
    (hk : k ∈ balancedExponents T.side) :
    G.balancedHom w ⟨ChekhovFock.monomial w T.side k,
        ChekhovFock.monomial_mem_balanced w T.side hk⟩ =
      (⟨ChekhovFock.monomial w T₁.side (k ∘ G.edgeMap),
          ChekhovFock.monomial_mem_balanced w T₁.side (G.comp_edgeMap_mem hk)⟩ :
        ChekhovFock.balanced (R := R) w T₁.side) := by
  have h := G.balancedHom_latticeEquiv_e (R := R) w ⟨k, hk⟩
  rw [latticeEquiv_e, latticeEquiv_e] at h
  exact h

/-- The map of balanced Chekhov–Fock algebras induced by a self-gluing is injective. -/
theorem SelfGluing.balancedHom_injective (G : SelfGluing T₁ T) (w : Rˣ) :
    Function.Injective (G.balancedHom (R := R) w) := by
  have h₁ : Function.Injective
      (QuantumTorus.latticeEquiv (R := R) w (edgeForm T.side) (balancedExponents T.side)).symm :=
    AlgEquiv.injective _
  have h₂ := QuantumTorus.map_injective (R := R) (q := w) _ G.restrict_edgeForm_eq
    G.balancedPullback_injective
  have h₃ : Function.Injective
      (QuantumTorus.latticeEquiv (R := R) w (edgeForm T₁.side) (balancedExponents T₁.side)) :=
    AlgEquiv.injective _
  exact (h₃.comp h₂).comp h₁

/-- The map of balanced Chekhov–Fock algebras induced by a self-gluing is the restriction of
the embedding of the full Chekhov–Fock algebras. -/
theorem SelfGluing.coe_balancedHom (G : SelfGluing T₁ T) (w : Rˣ)
    (x : ChekhovFock.balanced (R := R) w T.side) :
    (G.balancedHom w x : ChekhovFock R w T₁.side) =
      G.chekhovFockHom w (x : ChekhovFock R w T.side) := by
  obtain ⟨x, hx⟩ := x
  refine Submodule.span_induction
    (p := fun y hy => (ChekhovFock.balanced (R := R) w T₁.side).val
        (G.balancedHom w ⟨y, (ChekhovFock.mem_balanced_iff w T.side).2 hy⟩) =
      G.chekhovFockHom w y) ?_ ?_ ?_ ?_ ((ChekhovFock.mem_balanced_iff w T.side).1 hx)
  · rintro _ ⟨k, hk, rfl⟩
    rw [G.balancedHom_monomial w hk]
    exact (G.chekhovFockHom_monomial w k).symm
  · change (ChekhovFock.balanced (R := R) w T₁.side).val (G.balancedHom w 0) = _
    rw [map_zero, map_zero, map_zero]
  · intro u v hu hv ihu ihv
    change (ChekhovFock.balanced (R := R) w T₁.side).val (G.balancedHom w
      (⟨u, (ChekhovFock.mem_balanced_iff w T.side).2 hu⟩ +
        ⟨v, (ChekhovFock.mem_balanced_iff w T.side).2 hv⟩)) = _
    rw [map_add, map_add, map_add, ihu, ihv]
  · intro r u hu ihu
    change (ChekhovFock.balanced (R := R) w T₁.side).val (G.balancedHom w
      (r • ⟨u, (ChekhovFock.mem_balanced_iff w T.side).2 hu⟩)) = _
    rw [map_smul, map_smul, map_smul, ihu]

/-! ### Values on the squares of the generators -/

section Values

variable [DecidableEq E₁] [DecidableEq E]

/-- The map induced by a self-gluing sends the square of the generator of an edge that is not
glued to the square of the generator of that edge. -/
theorem SelfGluing.balancedHom_gen_sq (G : SelfGluing T₁ T) (w : Rˣ) {a : E₁}
    (ha₁ : a ≠ G.edge₁) (ha₂ : a ≠ G.edge₂) :
    G.balancedHom w ⟨(ChekhovFock.gen w T.side (G.edgeMap a) : ChekhovFock R w T.side) ^ 2,
        ChekhovFock.gen_sq_mem_balanced w T.side _⟩ =
      (⟨(ChekhovFock.gen w T₁.side a : ChekhovFock R w T₁.side) ^ 2,
          ChekhovFock.gen_sq_mem_balanced w T₁.side _⟩ :
        ChekhovFock.balanced (R := R) w T₁.side) := by
  rw [gen_sq_eq_monomial_subtype, gen_sq_eq_monomial_subtype,
    G.balancedHom_monomial w (single_two_mem_balancedExponents _ _)]
  exact Subtype.ext (congrArg (ChekhovFock.monomial w T₁.side)
    (G.single_comp_edgeMap ha₁ ha₂ 2))

/-- The map induced by a self-gluing sends the square of the generator of the glued edge to the
Weyl ordered product of the squares of the generators of the two glued edges. -/
theorem SelfGluing.coe_balancedHom_gen_sq_glued (G : SelfGluing T₁ T) (w : Rˣ) :
    (G.balancedHom w ⟨(ChekhovFock.gen w T.side (G.edgeMap G.edge₁) :
          ChekhovFock R w T.side) ^ 2, ChekhovFock.gen_sq_mem_balanced w T.side _⟩ :
        ChekhovFock R w T₁.side) =
      ((w ^ (-(4 * edgeForm T₁.side (Pi.single G.edge₁ 1) (Pi.single G.edge₂ 1))) : Rˣ) : R) •
        ((ChekhovFock.gen w T₁.side G.edge₁ : ChekhovFock R w T₁.side) ^ 2 *
          (ChekhovFock.gen w T₁.side G.edge₂ : ChekhovFock R w T₁.side) ^ 2) := by
  rw [gen_sq_eq_monomial_subtype, G.balancedHom_monomial w (single_two_mem_balancedExponents _ _)]
  change ChekhovFock.monomial w T₁.side _ = _
  rw [G.single_edgeMap_edge₁_comp_edgeMap, ChekhovFock.monomial_single_add_single,
    zpow_ofNat, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  norm_num

end Values

/-! ### Elements outside the image -/

/-- Over a nontrivial ring, a balanced monomial whose exponents at the two glued edges differ
does not lie in the image of the map induced by a self-gluing. -/
theorem SelfGluing.monomial_notMem_range_balancedHom [Nontrivial R] (G : SelfGluing T₁ T)
    (w : Rˣ) {a : E₁ → ℤ} (ha : a ∈ balancedExponents T₁.side) (hab : a G.edge₁ ≠ a G.edge₂) :
    (⟨ChekhovFock.monomial w T₁.side a, ChekhovFock.monomial_mem_balanced w T₁.side ha⟩ :
        ChekhovFock.balanced (R := R) w T₁.side) ∉ Set.range (G.balancedHom (R := R) w) := by
  rintro ⟨x, hx⟩
  have h₃ : Function.Injective
      (QuantumTorus.latticeEquiv (R := R) w (edgeForm T₁.side) (balancedExponents T₁.side)) :=
    AlgEquiv.injective _
  refine QuantumTorus.e_notMem_range_map (R := R) (q := w) _ G.restrict_edgeForm_eq
    (a := ⟨a, ha⟩) ?_
    ⟨(QuantumTorus.latticeEquiv (R := R) w (edgeForm T.side) (balancedExponents T.side)).symm x,
      h₃ ?_⟩
  · intro c hc
    apply hab
    have h₁ := congrArg (fun p => ((p : balancedExponents T₁.side) : E₁ → ℤ) G.edge₁) hc
    have h₂ := congrArg (fun p => ((p : balancedExponents T₁.side) : E₁ → ℤ) G.edge₂) hc
    simp only at h₁ h₂
    rw [← h₁, ← h₂]
    change (c : E → ℤ) (G.edgeMap G.edge₁) = (c : E → ℤ) (G.edgeMap G.edge₂)
    rw [G.edgeMap_edge₁]
  · exact Eq.trans hx (latticeEquiv_e w T₁.side ⟨a, ha⟩).symm

/-- A balanced monomial with the same exponent at the two glued edges lies in the image of the
map induced by a self-gluing. -/
theorem SelfGluing.monomial_mem_range_balancedHom (G : SelfGluing T₁ T) (w : Rˣ)
    {a : E₁ → ℤ} (ha : a ∈ balancedExponents T₁.side) (hab : a G.edge₁ = a G.edge₂) :
    (⟨ChekhovFock.monomial w T₁.side a, ChekhovFock.monomial_mem_balanced w T₁.side ha⟩ :
        ChekhovFock.balanced (R := R) w T₁.side) ∈ Set.range (G.balancedHom (R := R) w) := by
  obtain ⟨k, hk, rfl⟩ := G.exists_comp_edgeMap_eq ha hab
  exact ⟨_, G.balancedHom_monomial w hk⟩

end Surface.IdealTriangulation
