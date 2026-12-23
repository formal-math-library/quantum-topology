import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.CircleFundamentalGroup
import Mathlib.Topology.Homotopy.Lifting

/-!
# A closed surface with one homomorphism to `ℤ/2` is a sphere

If the fundamental group has no homomorphism onto `ℤ/2`, it has none onto a nontrivial subgroup of
`ℤ` either, so every map to the circle and to the projective plane lifts to the universal cover,
and a closed connected surface with liftable maps is the sphere.
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- Without homomorphisms onto `ℤ/2` there are none other than the trivial one to `ℤ`. -/
theorem eq_one_of_forall_hom_zmodTwo {G : Type*} [Group G]
    (h : ∀ φ : G →* Multiplicative (ZMod 2), φ = 1) (φ : G →* Multiplicative ℤ) : φ = 1 := by
  -- every value is even, so every value is divisible by all powers of two
  have key : ∀ (n : ℕ) (g : G), (2 : ℤ) ^ n ∣ Multiplicative.toAdd (φ g) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro g
      choose c hc using ih
      let ψ : G →* Multiplicative (ZMod 2) :=
        MonoidHom.mk' (fun g => Multiplicative.ofAdd (c g : ZMod 2)) fun a b => by
          have : c (a * b) = c a + c b := mul_left_cancel₀ (pow_ne_zero n two_ne_zero) (by
            rw [mul_add, ← hc, ← hc, ← hc, map_mul, toAdd_mul])
          rw [this, Int.cast_add, ofAdd_add]
      have h2 : (c g : ZMod 2) = 0 :=
        congrArg (fun f : G →* Multiplicative (ZMod 2) => Multiplicative.toAdd (f g)) (h ψ)
      obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
      exact ⟨d, by rw [hc g, hd]; ring⟩
  refine MonoidHom.ext fun g => Multiplicative.toAdd.injective ?_
  refine Int.eq_zero_of_abs_lt_dvd (key (Multiplicative.toAdd (φ g)).natAbs g) ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_two_pow_self

variable {S : Type*} [TopologicalSpace S]

/-- A path-connected, locally path-connected space without nontrivial homomorphisms of its
fundamental group to `ℤ/2` has liftable maps. -/
theorem HasLiftableMaps.of_forall_hom_zmodTwo [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (a : S) (h : ∀ φ : FundamentalGroup S a →* Multiplicative (ZMod 2), φ = 1) :
    HasLiftableMaps S := by
  constructor
  · intro g _
    have cov := Circle.isCoveringMap_exp
    obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts_of_range_le
      (f := g) (a₀ := a) (Circle.exp_arg (g a)) (by
        have := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
        obtain ⟨e⟩ := Circle.nonempty_fundamentalGroup_mulEquiv_int.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (PathConnectedSpace.somePath (g a) 1)).trans
        have h1 := eq_one_of_forall_hom_zmodTwo h (e.toMonoidHom.comp (FundamentalGroup.map g a))
        rintro _ ⟨γ, rfl⟩
        have h2 : FundamentalGroup.map g a γ = 1 :=
          e.injective ((DFunLike.congr_fun h1 γ).trans (map_one e).symm)
        exact h2 ▸ one_mem _)
    exact ⟨F, congrFun hF⟩
  · intro g _
    obtain ⟨e, he⟩ := RealProjectivePlane.surjective_mk (g a)
    have cov := RealProjectivePlane.isCoveringMap_mk
    obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts_of_range_le
      (f := g) (a₀ := a) he (by
        classical
        obtain ⟨s, hs⟩ : ∃ u : RealProjectivePlane.mk ⁻¹' {g a}, u.1 = e := ⟨⟨e, he⟩, rfl⟩
        obtain ⟨t, ht⟩ : ∃ u : RealProjectivePlane.mk ⁻¹' {g a}, u.1 = -e :=
          ⟨⟨-e, (RealProjectivePlane.mk_neg e).trans he⟩, rfl⟩
        have hst : ∀ u, u = s ∨ u = t := fun u =>
          (RealProjectivePlane.mk_eq_mk_iff.1 (u.2.trans he.symm)).imp
            (fun h => Subtype.ext (h.trans hs.symm)) fun h => Subtype.ext (h.trans ht.symm)
        let := cov.fundamentalGroupMulAction (g a)
        -- the swap of the two sheets
        let ψ : FundamentalGroup S a →* Multiplicative (ZMod 2) :=
          MonoidHom.mk' (fun γ => Multiplicative.ofAdd
            (if FundamentalGroup.map g a γ • s = s then 0 else 1)) fun γ δ => by
            have hinj : ∀ β : FundamentalGroup RealProjectivePlane (g a), β • s = s ∨ β • t = s :=
              fun β => by
                obtain ⟨u, hu⟩ := MulAction.surjective β s
                rcases hst u with rfl | rfl
                · exact Or.inl hu
                · exact Or.inr hu
            rw [map_mul, mul_smul, ← ofAdd_add]
            generalize FundamentalGroup.map g a γ = A
            generalize FundamentalGroup.map g a δ = B
            have hst' : t ≠ s := fun hh => ne_neg_of_mem_unit_sphere ℝ e
              (hs.symm.trans ((congrArg Subtype.val hh).symm.trans ht))
            have hA : A • t = if A • s = s then t else s := by
              split_ifs with hA
              · exact (hst _).resolve_left fun hh =>
                  hst' (MulAction.injective A (hh.trans hA.symm))
              · exact (hinj A).resolve_left hA
            rcases hst (B • s) with hB | hB <;> rcases hst (A • s) with hA' | hA' <;>
              simp only [hB, hA', hA, hst', if_true, if_false] <;> rfl
        rintro _ ⟨γ, rfl⟩
        have h2 : FundamentalGroup.map g a γ • s = s := by
          by_contra hne
          have h3 : Multiplicative.ofAdd
              (if FundamentalGroup.map g a γ • s = s then (0 : ZMod 2) else 1) = 1 :=
            DFunLike.congr_fun (h ψ) γ
          rw [if_neg hne] at h3
          exact absurd h3 (by decide)
        set A := FundamentalGroup.map g a γ
        obtain rfl : s.1 = e := hs
        refine ⟨(cov.liftPathQuotient A s).cast rfl (congrArg Subtype.val h2).symm, ?_⟩
        rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.map_cast,
          IsCoveringMap.map_liftPathQuotient]
        exact (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
          ((Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
            (Path.Homotopic.Quotient.cast_rfl_rfl _)))
    exact ⟨F, congrFun hF⟩

/-- A compact connected surface without boundary with one homomorphism of its fundamental group to
`ℤ/2` is a sphere. -/
theorem nonempty_homeomorph_sphere_of_homTwoCard_eq_one [CompactSpace S] [ConnectedSpace S]
    (hS : IsTopologicalManifoldWithBoundary 2 S) (hb : manifoldBoundary 2 S = ∅)
    (h1 : homTwoCard S = 1) : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := hS.t2Space
  have := hS.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨a⟩ := (inferInstance : Nonempty S)
  rw [homTwoCard_eq a, Nat.card_eq_one_iff_unique] at h1
  have := h1.1
  exact nonempty_homeomorph_sphere_of_hasLiftableMaps (manifoldBoundary_eq_empty_iff.1 hb)
    (.of_forall_hom_zmodTwo a fun φ => Subsingleton.elim φ 1)

end Canon
