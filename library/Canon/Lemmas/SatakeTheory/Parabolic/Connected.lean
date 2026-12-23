import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.SatakeTheory.Parabolic.Filtration
import Canon.Lemmas.SatakeTheory.Parabolic.LieAlgebra

/-!
# Connectedness of attractors

Let `G` be a connected affine algebraic group in characteristic zero and let `l` be a one-parameter
group of automorphisms of `G`.  Products of points of the identity component of the attractor `P` of
`l` and points of the opposite subgroup `U` are dense in `G`, as the two Lie algebras add up to that
of `G`, and `P` meets `U` only in the unit.  So `P` is connected, and with it its quotient, the
fixed subgroup of `l`.

## Main results

* `SatakeTheory.Parabolic.exists_mul_mul_eq`: products of two subgroups whose Lie algebras add up to
  the whole one meet each of their translates.
* `SatakeTheory.Parabolic.connectedSpace_attractor`, `connectedSpace_fixed`: connectedness.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra WithConv

namespace SatakeTheory.Parabolic

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The points of a closed subgroup are closed under products. -/
theorem mul_mem_points (J : Ideal H) [J.IsHopfIdeal k] {g h : H →ₐ[k] k} (hg : ∀ a ∈ J, g a = 0)
    (hh : ∀ a ∈ J, h a = 0) : ∀ a ∈ J, (toConv g * toConv h).ofConv a = 0 := by
  obtain ⟨g', hg'⟩ := exists_subgroupPoints_eq J (g := Points.ofAlgHom k H g) hg
  obtain ⟨h', hh'⟩ := exists_subgroupPoints_eq J (g := Points.ofAlgHom k H h) hh
  intro a ha
  have := subgroupPoints_vanish J (g' * h') ha
  rw [map_mul, hg', hh'] at this
  exact this

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]

/-- A function that vanishes at the rational points of a closed subgroup lies in its ideal. -/
theorem mem_of_forall_point (J : Ideal H) [J.IsHopfIdeal k] {a : H}
    (ha : ∀ g : H →ₐ[k] k, (∀ b ∈ J, g b = 0) → g a = 0) : a ∈ J := by
  have : Algebra.FiniteType k (H ⧸ J) :=
    .of_surjective (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ_surjective k J)
  have : IsReduced (H ⧸ J) := isReduced_of_charZero (k := k)
  refine Ideal.Quotient.eq_zero_iff_mem.1 (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g => ?_)
  exact ha (g.comp (Ideal.Quotient.mkₐ k J)) fun b hb => by
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero]

/-- The powers of a tangent vector of a closed subgroup are supported on its points. -/
theorem pow_mem_pointSpan_of_mem_idealLie (J : Ideal H) [J.IsHopfIdeal k] {ξ : PointDerivation k H}
    (hξ : ξ ∈ idealLie k J) (n : ℕ) :
    toConv (PointDerivation.toForm k H ξ) ^ n ∈ pointSpan {g : H →ₐ[k] k | ∀ a ∈ J, g a = 0} := by
  refine pow_mem_pointSpan (M := {g : H →ₐ[k] k | ∀ a ∈ J, g a = 0})
    (show ∀ a ∈ J, _ from fun a ha => (‹J.IsHopfIdeal k›).counit_eq_zero ha) ?_
    (fun a ha => hξ a (mem_of_forall_point J ha)) n
  rintro _ ⟨g, hg, h, hh, rfl⟩
  exact mul_mem_points J hg hh

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- A product of a list of sets of points of a first subgroup and a list of sets of points of a
second one consists of products of two points. -/
theorem exists_mul_of_mem_pointProd (I J : Ideal H) [I.IsHopfIdeal k] [J.IsHopfIdeal k]
    (L L' : List (Set (H →ₐ[k] k))) (hL : ∀ M ∈ L, ∀ g ∈ M, ∀ a ∈ I, g a = 0)
    (hL' : ∀ M ∈ L', ∀ g ∈ M, ∀ a ∈ J, g a = 0) {g : H →ₐ[k] k} (hg : g ∈ pointProd (L ++ L')) :
    ∃ (p : Points k (H ⧸ I) k) (u : Points k (H ⧸ J) k),
      Points.ofAlgHom k H g = subgroupPoints I p * subgroupPoints J u := by
  induction L generalizing g with
  | nil =>
    suffices h : ∀ a ∈ J, g a = 0 by
      obtain ⟨u, hu⟩ := exists_subgroupPoints_eq J (g := Points.ofAlgHom k H g) h
      exact ⟨1, u, by rw [map_one, one_mul, hu]⟩
    rw [List.nil_append] at hg
    induction L' generalizing g with
    | nil =>
      obtain rfl : g = _ := hg
      exact fun a ha => (‹J.IsHopfIdeal k›).counit_eq_zero ha
    | cons M L' ih =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hg
      exact mul_mem_points J (hL' M List.mem_cons_self x hx)
        (ih (fun N hN => hL' N (List.mem_cons_of_mem _ hN)) hy)
  | cons M L ih =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hg
    obtain ⟨p, u, h'⟩ := ih (fun N hN => hL N (List.mem_cons_of_mem _ hN)) hy
    obtain ⟨q, hq⟩ := exists_subgroupPoints_eq I (g := Points.ofAlgHom k H x)
      (hL M List.mem_cons_self x hx)
    refine ⟨q * p, u, ?_⟩
    rw [map_mul, hq, mul_assoc, ← h']
    have hval : ∀ f, (Points.ofAlgHom k H f).val = (toConv f : WithConv (H →ₐ[k] k)) := fun _ => rfl
    exact Units.ext (by rw [Units.val_mul, hval, hval, hval, toConv_ofConv])

/-- If the Lie algebras of two closed subgroups of a connected group add up to the whole one, then
the products of their points meet each of their translates. -/
theorem exists_mul_mul_eq [ConnectedSpace (PrimeSpectrum H)] (I J : Ideal H) [I.IsHopfIdeal k]
    [J.IsHopfIdeal k] (h : ∀ ξ, ∃ η ∈ idealLie k I, ∃ ζ ∈ idealLie k J, η + ζ = ξ)
    (z : Points k H k) :
    ∃ (p p' : Points k (H ⧸ I) k) (u u' : Points k (H ⧸ J) k),
      z * (subgroupPoints I p * subgroupPoints J u) =
        subgroupPoints I p' * subgroupPoints J u' := by
  let b := Module.finBasis k (idealLie k I)
  let c := Module.finBasis k (idealLie k J)
  let v : Fin _ ⊕ₗ Fin _ → PointDerivation k H := fun i =>
    Sum.elim (fun i => (b i : PointDerivation k H)) (fun j => (c j : PointDerivation k H)) (ofLex i)
  let M : Fin (Module.finrank k (idealLie k I)) ⊕ₗ Fin (Module.finrank k (idealLie k J)) →
      Set (H →ₐ[k] k) := fun i => Sum.elim (fun _ => {g : H →ₐ[k] k | ∀ a ∈ I, g a = 0})
        (fun _ => {g : H →ₐ[k] k | ∀ a ∈ J, g a = 0}) (ofLex i)
  have hv : Submodule.span k (Set.range v) = ⊤ := by
    refine eq_top_iff.2 fun ξ _ => ?_
    obtain ⟨η, hη, ζ, hζ, rfl⟩ := h ξ
    refine add_mem ?_ ?_
    · rw [← Subtype.coe_mk η hη, ← b.sum_repr ⟨η, hη⟩, AddSubmonoidClass.coe_finsetSum]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨toLex (.inl i), rfl⟩)
    · rw [← Subtype.coe_mk ζ hζ, ← c.sum_repr ⟨ζ, hζ⟩, AddSubmonoidClass.coe_finsetSum]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨toLex (.inr i), rfl⟩)
  have hM : ∀ i n, toConv (PointDerivation.toForm k H (v i)) ^ n ∈ pointSpan (M i) := by
    rintro (i | j) n
    · exact pow_mem_pointSpan_of_mem_idealLie I (b i).2 n
    · exact pow_mem_pointSpan_of_mem_idealLie J (c j).2 n
  have hR : ∀ i, ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : H →ₐ[k] R),
      Algebra.FiniteType k R ∧ M i = Set.range fun h : R →ₐ[k] k => h.comp φ := by
    have key : ∀ K : Ideal H, {g : H →ₐ[k] k | ∀ a ∈ K, g a = 0} =
        Set.range fun h : H ⧸ K →ₐ[k] k => h.comp (Ideal.Quotient.mkₐ k K) := fun K => by
      ext g
      refine ⟨fun hg => ⟨Ideal.Quotient.liftₐ K g hg, AlgHom.ext fun _ => rfl⟩, ?_⟩
      rintro ⟨g, rfl⟩ a ha
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 ha,
        map_zero]
    have hfin : ∀ K : Ideal H, Algebra.FiniteType k (H ⧸ K) := fun K =>
      .of_surjective (Ideal.Quotient.mkₐ k K) (Ideal.Quotient.mkₐ_surjective k K)
    rintro (i | j)
    · exact ⟨H ⧸ I, _, _, _, hfin I, key I⟩
    · exact ⟨H ⧸ J, _, _, _, hfin J, key J⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_mul_mem_pointProd v hv M hM hR
    ((List.finRange _).map (fun i => toLex (.inl i)) ++
      (List.finRange _).map (fun i => toLex (.inr i))) (by
        refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
        · exact List.pairwise_map.2 ((List.sortedLT_finRange _).pairwise.imp
            fun h => Sum.Lex.inl_lt_inl_iff.2 h)
        · exact List.pairwise_map.2 ((List.sortedLT_finRange _).pairwise.imp
            fun h => Sum.Lex.inr_lt_inr_iff.2 h)
        · simp only [List.mem_map]
          rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
          exact Sum.Lex.inl_lt_inr i j) (by
        rintro (i | j)
        · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
        · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j))) (pointHom z)
  rw [List.map_append, List.map_map, List.map_map] at hx hy
  have hL : ∀ N ∈ (List.finRange _).map (M ∘ fun i => toLex (.inl i)), ∀ g ∈ N, ∀ a ∈ I,
      g a = 0 := fun N hN => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hN
    exact fun g hg => hg
  have hL' : ∀ N ∈ (List.finRange _).map (M ∘ fun i => toLex (.inr i)), ∀ g ∈ N, ∀ a ∈ J,
      g a = 0 := fun N hN => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hN
    exact fun g hg => hg
  obtain ⟨p, u, hx⟩ := exists_mul_of_mem_pointProd I J _ _ hL hL' hx
  obtain ⟨p', u', hy⟩ := exists_mul_of_mem_pointProd I J _ _ hL hL' hy
  exact ⟨p, p', u, u', by rw [← hx, ← hy]; exact Units.ext hxy⟩

variable {X : Type u} [AddCommGroup X] (T : CharacterAction k H X) (l : X →+ ℤ)

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The attractor and the opposite subgroup of points with limit `1` meet in the unit. -/
theorem eq_one_of_attractor_of_unipotent {R : Type u} [CommRing R] [Algebra k R] {g : Points k H R}
    (hg : ∀ a ∈ attractorIdeal T l, pointHom g a = 0)
    (hg' : ∀ a ∈ unipotentIdeal T (-l), pointHom g a = 0) : g = 1 := by
  refine Units.ext (WithConv.ext (AlgHom.toLinearMap_injective (linearMap_ext_grading T
    fun x a ha => ?_)))
  change pointHom g a = pointHom (1 : Points k H R) a
  rcases lt_or_ge (l x) 0 with hx | hx
  · rw [pointHom_eq_zero_of_neg T l hg hx ha, pointHom_one,
      counit_eq_zero_of_mem T ha (by rintro rfl; simp at hx), map_zero]
  · rw [← levelIdeal_one] at hg'
    exact (forall_levelIdeal_iff T (-l) 1 g).1 hg' x (by
      rw [AddMonoidHom.neg_apply]; push_cast; omega) a ha

variable [ConnectedSpace (PrimeSpectrum H)]

/-- The attractor is generated by its Lie algebra. -/
theorem attractorIdeal_eq_generatedIdeal :
    attractorIdeal T l = generatedIdeal (idealLie k (attractorIdeal T l)).toSubmodule := by
  have := isHopfIdeal_generatedIdeal (idealLie k (attractorIdeal T l)).toSubmodule
  set I := generatedIdeal (idealLie k (attractorIdeal T l)).toSubmodule with hI
  have hle : attractorIdeal T l ≤ I := le_generatedIdeal_idealLie _
  refine le_antisymm hle fun a ha => mem_of_forall_point (k := k) (attractorIdeal T l)
    fun g hg => ?_
  obtain ⟨p, p', u, u', h⟩ := exists_mul_mul_eq I (unipotentIdeal T (-l)) (fun ξ => by
    obtain ⟨η, hη, ζ, hζ, h⟩ := exists_add_eq_of_attractor T l ξ
    exact ⟨η, le_idealLie_generatedIdeal _ hη, ζ, hζ, h⟩) (Points.ofAlgHom k H g)
  obtain ⟨g', hg'⟩ := exists_subgroupPoints_eq (attractorIdeal T l) (g := Points.ofAlgHom k H g) hg
  have hI' : ∀ q : Points k (H ⧸ I) k, ∃ q', subgroupPoints (attractorIdeal T l) q' =
      subgroupPoints I q := fun q =>
    exists_subgroupPoints_eq _ fun b hb => subgroupPoints_vanish I q (hle hb)
  obtain ⟨q, hq⟩ := hI' p
  obtain ⟨q', hq'⟩ := hI' p'
  have h1 : subgroupPoints (attractorIdeal T l) (q'⁻¹ * g' * q) =
      subgroupPoints (unipotentIdeal T (-l)) (u' * u⁻¹) := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hq, hq', hg', eq_mul_inv_iff_mul_eq, mul_assoc,
      mul_assoc, inv_mul_eq_iff_eq_mul, h]
  have h2 : subgroupPoints (attractorIdeal T l) (q'⁻¹ * g' * q) = 1 :=
    eq_one_of_attractor_of_unipotent T l (fun b hb => subgroupPoints_vanish _ _ hb)
      (h1 ▸ fun b hb => subgroupPoints_vanish _ _ hb)
  rw [map_mul, map_mul, map_inv, hq, hq', hg', mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul,
    ← map_inv, ← map_mul] at h2
  exact (congrArg (pointHom · a) h2).trans (subgroupPoints_vanish I _ ha)

/-- **The attractor in a connected group is connected.** -/
instance connectedSpace_attractor : ConnectedSpace (PrimeSpectrum (H ⧸ attractorIdeal T l)) := by
  rw [attractorIdeal_eq_generatedIdeal]
  exact connectedSpace_generatedIdeal _

/-- The fixed subgroup in a connected group is connected. -/
instance connectedSpace_fixed : ConnectedSpace (PrimeSpectrum (H ⧸ fixedIdeal T l)) := by
  have h := connectedSpace_attractor T l
  rw [AlgebraicGeometry.AffineGroupScheme.ConnectedExample.connectedSpace_primeSpectrum_iff] at h ⊢
  have hinj : Function.Injective (leviHom T l) :=
    Function.LeftInverse.injective (inclusionHom_leviHom T l)
  obtain ⟨_, h⟩ := h
  refine ⟨⟨0, 1, fun h0 => zero_ne_one (α := H ⧸ attractorIdeal T l) ?_⟩, fun a ha => ?_⟩
  · rw [← map_zero (leviHom T l), h0, map_one]
  · refine (h _ (ha.map (leviHom T l))).imp (fun h0 => hinj ?_) fun h1 => hinj ?_
    · rw [h0, map_zero]
    · rw [h1, map_one]

omit [ConnectedSpace (PrimeSpectrum H)] [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The subgroup of points with limit `1` is connected. -/
instance connectedSpace_unipotent : ConnectedSpace (PrimeSpectrum (H ⧸ unipotentIdeal T l)) := by
  classical
  obtain ⟨I, ⟨G⟩⟩ := exists_generators (k := k)
    (restrictAction (isStable_unipotentIdeal T l)).grading
  have := (G.aevalEquiv (isPositiveGrading_unipotent T l)).symm.toMulEquiv.isDomain
  infer_instance

end SatakeTheory.Parabolic
