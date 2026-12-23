import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.MeridianHom
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.MeridianLinking
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Presentation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHomTransport

/-!
# Homomorphisms of the group of a link to a commutative group

In a commutative group the values at the two ends of a lower arc of a crossing agree, so a
homomorphism has one value on all meridians of a component. It is therefore a product of powers,
the exponents being the linking numbers with the components.

## Main results

* `Canon.Link.exists_eq_prod_zpow_angleHom`
-/

noncomputable section

open Set Filter Topology

namespace Canon

namespace LinkDiagram.Visits

variable {D : LinkDiagram} {L : Link} (V : D.Visits L) {x₀ : ↥L.complement}
  (hx₀ : x₀ ∈ L.upperRegion)

/-- A homomorphism to a commutative group takes one value at all meridians of a component. -/
theorem exists_map_meridian_eq {G : Type*} [CommGroup G]
    (φ : FundamentalGroup ↥L.complement x₀ →* G) :
    ∃ k : Fin L.numComponents → G, ∀ i u, ¬ V.IsUnder i u →
      φ (L.meridian hx₀ V.generic i u) = k i := by
  have hμ := V.isArcFunction_meridian hx₀
  obtain ⟨g, hg⟩ := hμ.exists_hasEndValues
  have hlow : ∀ c, φ (g (c, 2)) = φ (g (c, 0)) := fun c => by
    rw [(V.isWirtingerLabelling_meridian hx₀ hg).lower c]
    split_ifs <;> simp only [map_mul, map_inv, mul_inv_cancel_comm, inv_mul_cancel_comm]
  let M : Fin L.numComponents → ℝ → G := fun i u => φ (L.meridian hx₀ V.generic i u)
  have hpunct : ∀ i t, ∃ k, ∀ᶠ u in 𝓝[≠] t, M i u = k := fun i t => by
    by_cases ht : V.IsUnder i t
    swap
    · exact ⟨M i t, ((hμ.eventually_eq i t ht).filter_mono nhdsWithin_le_nhds).mono
        fun u hu => congrArg φ hu⟩
    obtain ⟨c, m, rfl, rfl⟩ := ht
    set τ := (V.strand (c, false)).2
    set j := (V.strand (c, false)).1
    have hper : ∀ u, M j u = M j (u - m) := fun u => by
      refine congrArg φ ?_
      have := hμ.add_int j (u - m) m
      rwa [sub_add_cancel] at this
    refine ⟨φ (g (c, 0)), ?_⟩
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    have hsub : Continuous fun u : ℝ => u - (m : ℝ) := continuous_id.sub continuous_const
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun u : ℝ => u - (m : ℝ)) (𝓝[<] (τ + m)) (𝓝[<] τ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((hsub.tendsto' _ _ (by ring)).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun u (hu : u < τ + m) =>
            show u - (m : ℝ) < τ by linarith)
      filter_upwards [h.eventually (hg.before c)] with u hu
      rw [hper]
      exact congrArg φ hu
    · have h : Tendsto (fun u : ℝ => u - (m : ℝ)) (𝓝[>] (τ + m)) (𝓝[>] τ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((hsub.tendsto' _ _ (by ring)).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun u (hu : τ + m < u) =>
            show τ < u - (m : ℝ) by linarith)
      filter_upwards [h.eventually (hg.after c)] with u hu
      rw [hper]
      exact (congrArg φ hu).trans (hlow c)
  choose K hK using hpunct
  -- the limit is locally constant, hence constant
  have hconst : ∀ i, IsLocallyConstant (K i) := fun i =>
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      have h : ∀ᶠ u in 𝓝 t, u ∈ ({t}ᶜ : Set ℝ) → M i u = K i t :=
        eventually_nhdsWithin_iff.1 (hK i t)
      filter_upwards [h.eventually_nhds] with u hu
      rcases eq_or_ne u t with rfl | hne
      · rfl
      obtain ⟨v, hv, hvK⟩ := ((hK i u).and ((hu.and
        (isOpen_compl_singleton.mem_nhds hne)).filter_mono nhdsWithin_le_nhds)).exists
      exact hv.symm.trans (hvK.1 hvK.2)
  refine ⟨fun i => K i 0, fun i u hu => ?_⟩
  obtain ⟨v, hv, hvM⟩ :=
    ((hK i u).and ((hμ.eventually_eq i u hu).filter_mono nhdsWithin_le_nhds)).exists
  beta_reduce
  rw [← hvM, ← (hconst i).apply_eq_of_preconnectedSpace u 0]
  exact hv

end LinkDiagram.Visits

namespace Link

variable (L : Link)

/-- The product of the powers of given elements whose exponents are the linking numbers with the
components, as a homomorphism of the group of the link. -/
private def prodZpowHom {G : Type*} [CommGroup G] (k : Fin L.numComponents → G)
    (x : ↥L.complement) : FundamentalGroup ↥L.complement x →* G :=
  MonoidHom.mk' (fun γ => ∏ i, k i ^
    (L.angleHom (L.complementMap x) (FundamentalGroup.map L.complementMap x γ)).toAdd i)
    fun a b => by simp only [map_mul, toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- A change of base point commutes with the map to the sphere. -/
lemma map_complementMap_conj {x y : ↥L.complement} (a : Path x y)
    (g : FundamentalGroup ↥L.complement x) :
    FundamentalGroup.map L.complementMap y (FundamentalGroup.fundamentalGroupMulEquivOfPath a g) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (a.map L.complementMap.continuous)
        (FundamentalGroup.map L.complementMap x g) := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((a.symm.trans (p.trans a)).map L.complementMap.continuous)) = _
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

/-- For a link in general position and a base point seen from above. -/
private lemma exists_eq_prod_of_isGeneric {G : Type*} [CommGroup G] (hL : L.IsGeneric)
    {x₀ : ↥L.complement} (hx₀ : x₀ ∈ L.upperRegion)
    (φ : FundamentalGroup ↥L.complement x₀ →* G) :
    ∃ k : Fin L.numComponents → G, φ = L.prodZpowHom k x₀ := by
  obtain ⟨D, hD⟩ := hL.exists_isProjectionOf
  obtain ⟨V⟩ := hD.nonempty_visits
  obtain ⟨k, hk⟩ := V.exists_map_meridian_eq hx₀ φ
  refine ⟨k, MonoidHom.ext fun γ => ?_⟩
  have htop := V.eq_top_of_meridian_mem hx₀
    (H := MonoidHom.eqLocus φ (L.prodZpowHom k x₀)) fun i u hu => by
      show φ _ = _
      rw [hk i u hu]
      simp only [prodZpowHom, MonoidHom.mk'_apply,
        angleHom_meridian hx₀ V.generic i (V.exists_onlyUnder hu)]
      rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, zpow_one]
  exact (htop ▸ Subgroup.mem_top γ : γ ∈ MonoidHom.eqLocus φ (L.prodZpowHom k x₀))

/-- A homomorphism of the group of a link to a commutative group is a product of powers, the
exponents being the linking numbers with the components. -/
theorem exists_eq_prod_zpow_angleHom {G : Type*} [CommGroup G] (x : ↥L.complement)
    (φ : FundamentalGroup ↥L.complement x →* G) :
    ∃ k : Fin L.numComponents → G, ∀ γ, φ γ = ∏ i, k i ^
      (L.angleHom (L.complementMap x) (FundamentalGroup.map L.complementMap x γ)).toAdd i := by
  obtain ⟨L', hiso, hgen⟩ := L.exists_isIsotopic_isGeneric
  obtain ⟨e, ψ, g, H⟩ := hiso.symm
  obtain ⟨x', hx'⟩ := L'.isPathConnected_upperRegion.nonempty
  set h := complementHomeomorph e ψ g H
  have hpc := isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement
  let a : Path (h x') x := PathConnectedSpace.somePath _ _
  obtain ⟨k, hk⟩ := exists_eq_prod_of_isGeneric L' hgen hx'
    ((φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath a).toMonoidHom).comp
      (FundamentalGroup.map (h : C(↥L'.complement, ↥L.complement)) x'))
  refine ⟨fun j => k (e.symm j), fun γ => ?_⟩
  obtain ⟨γ₁, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath a).surjective γ
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ₁)
  let q : Path x' x' := (p.map h.symm.continuous).cast (h.symm_apply_apply x').symm
    (h.symm_apply_apply x').symm
  have hq : FundamentalGroup.map (h : C(↥L'.complement, ↥L.complement)) x'
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
    congrArg (fun r => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r))
      (Path.ext (funext fun t => h.apply_symm_apply (p t)))
  have hφ := DFunLike.congr_fun hk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
  simp only [prodZpowHom, MonoidHom.mk'_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    hq] at hφ
  have key := fun i => IsLinkingHom.apply_isotopy e ψ g H (L'.isLinkingHom_angleHom x')
    (L.isLinkingHom_angleHom (h x'))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) i
  rw [hq] at key
  rw [map_complementMap_conj, angleHom_conj]
  refine hφ.trans (Eq.trans ?_ (Equiv.prod_comp e _))
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Equiv.symm_apply_apply]
  exact congrArg (k i ^ ·) (key i).symm

end Link

end Canon
