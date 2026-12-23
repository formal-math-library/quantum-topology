/-
The cohomology of the outgoing open collars in degree zero.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Exchange
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.AbsoluteLine

/-!
# The cohomology of the outgoing collars in degree zero

## Main statements

* `StatementNotions.OpenModuli.exists_collarEquiv`: it consists of one number for each collar.
* `StatementNotions.OpenModuli.OpenClosedFamily.nonempty_lineEquiv`: the determinant line of a family
  of surfaces has rank one.
-/

open AlgebraicTopology ChainFactorization DetCohomology Function Module Set Topology

universe u v w

noncomputable section

namespace StatementNotions.OpenModuli

section Collars

variable {k n : ℕ} {T : Type} [TopologicalSpace T]
  {a : Fin k → C(ExtendedSimplex n × halfAnnulus, T)} {A : Set T}

/-- The cohomology of disjoint collars in degree `0` consists of one number for each of them. -/
theorem exists_collarEquiv (ha : ∀ i, IsOpenEmbedding (a i))
    (hne : ∀ i j, i ≠ j → ∀ p q, a i p ≠ a j q) (hA : ∀ q, q ∈ A ↔ ∃ i p, a i p = q) :
    ∃ e : relativeCohomology ℤ A ℤ ∅ 0 ≃ₗ[ℤ] (Fin k → ℤ),
      ∀ c i u (h : a i u ∈ A), e c i = (relH0Equiv ∅ c).1.1 ⟨a i u, h⟩ := by
  have h := isPairGluing_collarMap ha hne hA
  have hW : A = ∅ ∪ range (collarMap a) := Set.ext h.mem_left
  subst hW
  have hb := bijective_map_of_isQuis (isQuis_of_bijective h.bijective_right₀ h.bijective_right₁) 0
    two_pos
  refine ⟨(LinearEquiv.ofBijective _ hb).trans (CollarSpace.h0Equiv k n), fun c i u hu => ?_⟩
  have hc := congrFun (congrArg Subtype.val (relH0Equiv_map (h := h.mapsTo_toUnion) c))
    ⟨i, Classical.arbitrary _⟩
  exact hc.trans (eq_of_relCoboundary_eq_zero (relH0Equiv ∅ c).2
    ((PathConnectedSpace.somePath u (Classical.arbitrary _)).map
      (((toUnion ∅ (collarMap a)).comp (CollarSpace.part i)).continuous)))

end Collars

theorem det_symm_eq {V : Type*} [AddCommGroup V] (e : V ≃ₗ[ℤ] V) {ε : ℤˣ}
    (h : LinearMap.det e.toLinearMap = ε) : LinearEquiv.det e.symm = ε := by
  have : LinearEquiv.det e.symm * ε = 1 := by
    refine Units.ext ?_
    rw [Units.val_mul, ← h, LinearEquiv.coe_det, ← LinearMap.det_comp]
    simp
  exact (eq_inv_of_mul_eq_one_left this).trans (Int.units_inv_eq_self ε)

namespace OpenClosedFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} (X : OpenClosedFamily α β n)

/-- The groups in the determinant line of a family of surfaces are free of finite rank. -/
theorem exists_bases : ∃ m k,
    Nonempty (Basis (Fin m) ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 0 ×
      relativeCohomology ℤ X.outgoingPart ℤ ∅ 0)) ∧
    Nonempty (Basis (Fin k) ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 1)) := by
  obtain ⟨m, k, ⟨b⟩, hc⟩ := X.nonempty_res_empty.elim OpenModuli.exists_bases
  have h := exists_collarEquiv X.isOpenEmbedding_outgoingMap X.outgoingMap_ne X.mem_outgoingPart
  exact h.elim fun h _ => ⟨_, k, ⟨(b.prod (Basis.ofEquivFun h)).reindex finSumFinEquiv⟩, hc⟩

variable (α β) in
/-- Maps of families that respect the outgoing open collars respect the numbers of which the
cohomology of these collars consists. -/
theorem exists_outgoingEquiv :
    ∃ e : ∀ {n : ℕ} (X : OpenClosedFamily α β n),
        relativeCohomology ℤ X.outgoingPart ℤ ∅ 0 ≃ₗ[ℤ] (Fin β.numOpen → ℤ),
      ∀ {m n : ℕ} {X : OpenClosedFamily α β m} {Y : OpenClosedFamily α β n}
        (f : C(ExtendedSimplex m × X.carrier, ExtendedSimplex n × Y.carrier))
        (hf : MapsTo f X.outgoingPart Y.outgoingPart),
        (∀ k u, ∃ v, f (X.outgoingMap k u) = Y.outgoingMap k v) → ∀ c,
          e X (relativeCohomology.map ℤ ℤ 0 (restrictPair f hf) (mapsTo_empty _ ∅) c) = e Y c := by
  choose e he using fun {n : ℕ} (X : OpenClosedFamily α β n) =>
    exists_collarEquiv X.isOpenEmbedding_outgoingMap X.outgoingMap_ne X.mem_outgoingPart
  refine ⟨e, fun {m n X Y} f hf h c => funext fun i => ?_⟩
  obtain ⟨v, hv⟩ := h i (Classical.arbitrary _)
  rw [he X _ i _ ((X.mem_outgoingPart _).2 ⟨i, Classical.arbitrary _, rfl⟩),
    he Y _ i v ((Y.mem_outgoingPart _).2 ⟨i, v, rfl⟩)]
  refine (congrFun (congrArg Subtype.val (relH0Equiv_map c)) _).trans ?_
  exact congrArg (relH0Equiv ∅ c).1.1 (Subtype.ext hv)

variable {X} in
/-- Automorphisms act on the determinant line by their determinants on cohomology. -/
theorem pull_eq_smul {K : Type v} [CommRing K] {d : ℤ}
    {f : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × X.carrier)}
    {h : MapsTo f X.outgoingPart X.outgoingPart} (hf : IsLineIso f h)
    (hk : ∀ k u, ∃ v, f (X.outgoingMap k u) = X.outgoingMap k v) {ε ε' : ℤˣ}
    (hε : LinearMap.det (relativeCohomology.map ℤ ℤ 0 f (mapsTo_empty _ ∅)) = ε)
    (hε' : LinearMap.det (relativeCohomology.map ℤ ℤ 1 f (mapsTo_empty _ ∅)) = ε')
    (s : surfaceLine K d X.outgoingPart) :
    surfaceLine.pull f h hf s = (ε * ε') ^ d • s := by
  have hb := X.nonempty_res_empty.elim OpenModuli.exists_bases
  obtain ⟨m, k, ⟨b⟩, -⟩ := hb
  refine (exists_outgoingEquiv α β).elim fun e he => ?_
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis (Basis.ofEquivFun (e X))
  have := Module.Finite.of_basis (Basis.ofEquivFun (e X))
  have h₀ : (LinearEquiv.ofBijective _ hf.2).toLinearMap = .id :=
    LinearMap.ext fun v => (e X).injective (he f h hk v)
  refine (linePower.map_eq_smul _ _ s).trans (congrArg (· ^ d • s) (congrArg₂ (· * ·)
    (det_symm_eq _ ?_) (det_symm_eq _ hε')))
  refine (LinearMap.det_prodMap (relativeCohomology.map ℤ ℤ 0 f (mapsTo_empty _ ∅))
    (LinearEquiv.ofBijective _ hf.2).toLinearMap).trans ?_
  rw [h₀, LinearMap.det_id, mul_one, hε]

theorem nonempty_lineEquiv (K : Type v) [CommRing K] (d : ℤ) :
    Nonempty (surfaceLine K d X.outgoingPart ≃ₗ[K] K) := by
  obtain ⟨m, k, ⟨b⟩, ⟨c⟩⟩ := X.exists_bases
  exact (linePower.exists_coordEquiv K d b c).elim fun e _ => ⟨e⟩

end OpenClosedFamily

end StatementNotions.OpenModuli

end
