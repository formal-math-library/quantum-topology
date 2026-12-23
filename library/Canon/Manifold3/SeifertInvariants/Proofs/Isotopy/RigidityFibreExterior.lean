/-
The fibre in the group of the complement of a fibre.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.RigidityTubeFit
import Canon.Lemmas.Manifold3.SeifertIsotopy.ExceptionalTube
import Canon.Lemmas.Manifold3.SeifertIsotopy.ExteriorFilling
import Canon.Lemmas.Manifold3.SeifertIsotopy.PunctureQuotient
import Canon.Lemmas.Manifold3.SeifertIsotopy.TorusGroup
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Cases
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.Exists
import Canon.Manifold3.SeifertInvariants.Proofs.Spherical

/-!
# The fibre in the group of the complement of a fibre

For any fibration with Seifert invariants and any of its fibres, the fibre on the torus of a tube
about the given one has infinite order in the countable group of the complement and generates a
normal subgroup of it.  If the symbol is not excluded no other slope of the torus does: the complement maps onto orbifold groups in which
the loop round the removed point has any large order.

## Main results

* `Manifold3.SeifertFibration.exists_tube_slope`: the tube with these properties.
-/

open Set Topology FundamentalGroup NormalSurfaces.SeifertClass
open Canon.AxisPunctures (base)
open scoped Manifold

noncomputable section

universe u

namespace Manifold3.SeifertFibration

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {S : SeifertFibration M} {I : SeifertSymbol}

/-- An element generates a normal subgroup exactly when its image under an isomorphism does. -/
theorem normal_zpowers_mulEquiv_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g : G) :
    (Subgroup.zpowers (e g)).Normal ↔ (Subgroup.zpowers g).Normal := by
  constructor <;> intro h
  · have := h.map e.symm.toMonoidHom e.symm.surjective
    rwa [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, e.symm_apply_apply] at this
  · have := h.map e.toMonoidHom e.surjective
    rwa [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom] at this

/-- Homotopic maps, at any points joined by a path, carry a class to generators of normal
subgroups together. -/
theorem normal_zpowers_map_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f f' : C(X, Y)} (H : f.Homotopy f') {x y : X} (q : Path x y) (g : FundamentalGroup X x) :
    (Subgroup.zpowers (FundamentalGroup.map f' y (fundamentalGroupMulEquivOfPath q g))).Normal ↔
      (Subgroup.zpowers (FundamentalGroup.map f x g)).Normal := by
  rw [map_eq_mulEquivOfPath_evalAt H, map_fundamentalGroupMulEquivOfPath,
    normal_zpowers_mulEquiv_iff, normal_zpowers_mulEquiv_iff]

/-- The fibre generates a normal subgroup of a twisted free group. -/
theorem normal_zpowers_of_isTwistedFree {E : Type*} [Group E] {ε : Bool} {g r : ℕ}
    {x : Option (Gen ε g r) → E} (h : IsTwistedFree x) :
    (Subgroup.zpowers (x none)).Normal := by
  have key : ∀ z ∈ Subgroup.closure (range x), ∀ n ∈ Subgroup.zpowers (x none),
      z * n * z⁻¹ ∈ Subgroup.zpowers (x none) ∧ z⁻¹ * n * z ∈ Subgroup.zpowers (x none) := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem z hz =>
      intro n hn
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
      rcases hz with ⟨_ | a, rfl⟩
      · constructor
        · rw [← (Commute.refl (x none)).zpow_left k |>.eq, mul_inv_cancel_right]
          exact Subgroup.zpow_mem_zpowers _ _
        · rw [mul_assoc, ((Commute.refl (x none)).zpow_left k).eq, inv_mul_cancel_left]
          exact Subgroup.zpow_mem_zpowers _ _
      have h1 := h.conj a
      have h2 : (x (some a))⁻¹ * x none * x (some a) = x none ^ (baseSign a : ℤ) := by
        have h3 : x none = (x (some a))⁻¹ * x none ^ (baseSign a : ℤ) * x (some a) := by
          rw [← h1]
          group
        rcases Int.units_eq_one_or (baseSign a) with e | e <;>
          simp only [e, Units.val_one, Units.val_neg, zpow_one, zpow_neg] at h3 ⊢
        · exact h3.symm
        · have h4 := congrArg (·⁻¹) h3
          simp only [mul_inv_rev, inv_inv] at h4 ⊢
          rw [mul_assoc]
          exact h4.symm
      constructor
      · rw [← conj_zpow, h1, ← zpow_mul]
        exact Subgroup.zpow_mem_zpowers _ _
      · have h3 := congrArg (· ^ k) h2
        simp only [← zpow_mul] at h3
        rw [show (x (some a))⁻¹ * x none ^ k * x (some a) =
          ((x (some a))⁻¹ * x none * x (some a)) ^ k by
            simpa using (conj_zpow (i := k) (a := (x (some a))⁻¹) (b := x none)).symm, h2,
          ← zpow_mul]
        exact Subgroup.zpow_mem_zpowers _ _
    | one => intro n hn; simpa using hn
    | mul a b _ _ ha hb =>
      intro n hn
      exact ⟨by simpa [mul_assoc] using (ha _ (hb n hn).1).1,
        by simpa [mul_assoc] using (hb _ (ha n hn).2).2⟩
    | inv a _ ha =>
      intro n hn
      exact ⟨by simpa using (ha n hn).2, by simpa using (ha n hn).1⟩
  exact ⟨fun n hn z => (key z (h.closure_eq ▸ Subgroup.mem_top z) n hn).1⟩

/-- Tubes, a section and a chart with the given fibre last, and enough exceptional fibres before
it when the symbol is not excluded. -/
theorem exists_setup_at (h : S.HasInvariants o I) (x : M) :
    ∃ (r : ℕ) (W : Fin (r + 1) → S.FibredTube) (β : Fin (r + 1) → ℤ)
      (J : ℂ → Quotient S.fibres) (F : Set (Quotient S.fibres)) (s : Quotient S.fibres → M),
      (∀ k, (W k).IsPositive o) ∧ IsOpenEmbedding J ∧
      (∀ k : Fin (r + 1), J ((k : ℕ) : ℂ) = S.fibreMk (W k).centre) ∧
      (F = range fun k : Fin (r + 1) => J ((k : ℕ) : ℂ)) ∧ Fᶜ ⊆ S.regularPart ∧
      S.IsSectionOn univ F s ∧
      (∀ k : Fin (r + 1), S.HasIndex o s (J ((k : ℕ) : ℂ)) (β k)) ∧
      PathConnectedSpace ↥(S.fibreMk ⁻¹' Fᶜ) ∧ IsPathConnected (outerPart J r) ∧
      S.fibreMk (W (Fin.last r)).centre = S.fibreMk x ∧
      (¬ I.IsIsotopyExcluded →
        (I.orientableBase = false → I.genus = 1 → ∃ i : Fin r, 2 ≤ (W i.castSucc).α) ∧
        (I.orientableBase = true → I.genus = 0 →
          3 ≤ (Finset.univ.filter fun i : Fin r => 2 ≤ (W i.castSucc).α).card ∨
            ((Finset.univ.filter fun i : Fin r => 2 ≤ (W i.castSucc).α).card = 2 ∧
              ∃ i : Fin r, 3 ≤ (W i.castSucc).α))) := by
  classical
  obtain ⟨-, r₀, V₀, σ, β₀, hV, hpos, hσ, hβ, -, hpairs⟩ := h
  obtain ⟨s, hs, -⟩ := exists_isSectionOn_of_isSectionOff hV.1 hpos hσ hβ
  have := S.t2Space
  have := S.t2Space_fibreSpace
  obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  let c₀ : Fin (r₀ + 1) → Quotient S.fibres := fun i => S.fibreMk (V₀ i).centre
  let P : Finset (Quotient S.fibres) := (Finset.univ.image c₀).erase (S.fibreMk x)
  let c : Fin (P.card + 1) → Quotient S.fibres :=
    Fin.snoc (fun k => (P.equivFin.symm k : Quotient S.fibres)) (S.fibreMk x)
  have hc : Function.Injective c := Fin.snoc_injective_of_injective
    (Subtype.val_injective.comp P.equivFin.symm.injective) fun ⟨k, hk⟩ =>
      Finset.ne_of_mem_erase (P.equivFin.symm k).2 hk
  have hcov : ∀ i, c₀ i ≠ S.fibreMk x → ∃ k : Fin P.card, c k.castSucc = c₀ i := fun i hi =>
    ⟨P.equivFin ⟨c₀ i, Finset.mem_erase.2 ⟨hi, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩,
      by simp [c]⟩
  choose p q φ j hch hposc hj0 using fun k => S.exists_positive_chart o (c k)
  let W : Fin (P.card + 1) → S.FibredTube := fun k => (hch k).isTube.toFibredTube one_pos
  have hW : ∀ k, S.fibreMk (W k).centre = c k := fun k => by
    show S.fibreMk (φ k (((1 : ℝ) : ℂ) * 0, 1)) = _
    rw [← (hch k).fibreMk_eq, ← hj0 k]
    simp [tubeProj, (hch k).isTube.ne_zero]
  obtain ⟨J, hJ, hJc, hJout⟩ := exists_discChart hc
  have hJW : ∀ k : Fin (P.card + 1), J ((k : ℕ) : ℂ) = S.fibreMk (W k).centre := fun k =>
    (hJc k).trans (hW k).symm
  have hF : (range fun i => S.fibreMk (V₀ i).centre) ⊆
      range fun k : Fin (P.card + 1) => J ((k : ℕ) : ℂ) := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : c₀ i = S.fibreMk x
    · exact ⟨Fin.last _, (hJc _).trans (by simpa [c] using hi.symm)⟩
    · obtain ⟨k, hk⟩ := hcov i hi
      exact ⟨k.castSucc, (hJc _).trans hk⟩
  have hs' : S.IsSectionOn univ (range fun k : Fin (P.card + 1) => J ((k : ℕ) : ℂ)) s :=
    ⟨finite_range _, hs.continuousOn.mono fun b hb => ⟨hb.1, fun h' => hb.2 (hF h')⟩,
      fun b hb => hs.fibreMk_eq b ⟨hb.1, fun h' => hb.2 (hF h')⟩⟩
  choose β hidx using fun k : Fin (P.card + 1) => S.exists_hasIndex o hs' (J ((k : ℕ) : ℂ))
  refine ⟨P.card, W, β, J, _, s, fun k => ?_, hJ, hJW, rfl, fun b hb => ?_, hs', hidx, ?_,
    hJout _ (by positivity), ?_, fun he => ?_⟩
  · exact ((hch k).isTube.isPositive_toFibredTube_iff one_pos).2 (hposc k)
  · exact hV.mem_regularPart_iff.2 fun i hi => hb (hF ⟨i.succ, hi.symm⟩)
  · refine pathConnectedSpace_preimage (finite_range _).isClosed.isOpen_compl ?_
    have hcc := Surface.isConnected_compl_discs_union (M := Quotient S.fibres) (n := 0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (finite_range fun k : Fin (P.card + 1) => J ((k : ℕ) : ℂ))
      (fun x _ => isPlanarAt_of_charted x) fun j => j.elim0
    simpa using hcc
  · simp [hW, c]
  -- the exceptional fibres other than the given one
  set T := Finset.univ.filter fun i : Fin P.card => 2 ≤ (W i.castSucc).α
  set s₂ := Finset.univ.filter fun i : Fin r₀ => c₀ i.succ ≠ S.fibreMk x
  have hs₂ : r₀ ≤ s₂.card + 1 := by
    have h1 : (Finset.univ.filter fun i : Fin r₀ => ¬ c₀ i.succ ≠ S.fibreMk x).card ≤ 1 :=
      Finset.card_le_one.2 fun i hi i' hi' => Fin.succ_injective _ (hV.injective_centre
        ((not_not.1 (Finset.mem_filter.1 hi).2).trans (not_not.1 (Finset.mem_filter.1 hi').2).symm))
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      fun i : Fin r₀ => c₀ i.succ ≠ S.fibreMk x
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    simp only [s₂]
    omega
  have hπ : ∀ i ∈ s₂, ∃ k ∈ T, c k.castSucc = c₀ i.succ ∧
      (W k.castSucc).α = (V₀ i.succ).α := fun i hi => by
    obtain ⟨k, hk⟩ := hcov i.succ (Finset.mem_filter.1 hi).2
    have hα := (W k.castSucc).α_eq_of_fibreMk_eq (V₀ i.succ) ((hW _).trans hk)
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hα ▸ hV.2.2.1 i⟩, hk, hα⟩
  choose π hπT hπc hπα using hπ
  have hle : s₂.card ≤ T.card := by
    rw [← Finset.card_attach]
    exact Finset.card_le_card_of_injOn (fun i => π i.1 i.2) (fun i _ => hπT _ _)
      fun i _ i' _ e => Subtype.ext (Fin.succ_injective _ (hV.injective_centre
        ((hπc i.1 i.2).symm.trans ((congrArg (fun k : Fin P.card => c k.castSucc) e).trans
          (hπc i'.1 i'.2)))))
  have hcard : Multiset.card I.pairs = r₀ := by simp [hpairs]
  simp only [SeifertSymbol.IsIsotopyExcluded, not_or, not_and] at he
  obtain ⟨e1, e2, e3, -⟩ := he
  refine ⟨fun ho hg => ?_, fun ho hg => ?_⟩
  · have := e3 ho hg
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (show 0 < T.card by omega)
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  have := e1 ho hg
  by_cases hT : 3 ≤ T.card
  · exact Or.inl hT
  refine Or.inr ⟨by omega, by_contra fun hall => ?_⟩
  push Not at hall
  refine e2 ho hg (by omega) ?_
  rw [hpairs, Multiset.map_map, Multiset.count_map]
  refine le_trans (show 2 ≤ s₂.card by omega) (Finset.card_le_card
    (t := Finset.univ.filter fun i : Fin r₀ => 2 = (V₀ i.succ).α) fun i hi => ?_)
  rw [Finset.mem_filter]
  have h1 := hπα i hi
  have h2 := hall (π i hi)
  have h3 := hV.2.2.1 i
  exact ⟨Finset.mem_univ _, by omega⟩

/-- **The slope of the fibre.** About every fibre there is a tube on whose torus the fibre
has infinite order in the countable group of the complement and generates a normal subgroup of
it, and, if the symbol is not excluded, the other slopes do not. -/
theorem exists_tube_slope (h : S.HasInvariants o I) (x : M) :
    ∃ (V : S.FibredTube) (hV : ∀ z, V.boundaryPoint z ∈ V.coreᶜ),
      S.fibreMk V.centre = S.fibreMk x ∧
      Canon.IsTube (fun a : Canon.SolidTorus => V.toFun (a.2, a.1)) ∧
      (∀ z, (Subgroup.zpowers
        (FundamentalGroup.map (boundaryMap V hV) z (torusClass z V.p V.α))).Normal) ∧
      (∀ z, S.fibreMk (V.boundaryPoint z) ∈ S.regularPart ∧
        ¬ IsOfFinOrder (FundamentalGroup.map (boundaryMap V hV) z (torusClass z V.p V.α)) ∧
        Countable (FundamentalGroup ↥V.coreᶜ (boundaryMap V hV z))) ∧
      (¬ I.IsIsotopyExcluded → ∀ z (m n : ℤ), (Subgroup.zpowers
        (FundamentalGroup.map (boundaryMap V hV) z (torusClass z m n))).Normal →
          m * V.α = n * V.p) := by
  classical
  have := S.t2Space
  have hg := genus_ne_zero_of_hasInvariants h
  obtain ⟨r, W, β, J, F, s, hpos, hJ, hJW, hF, hreg, hs, hidx, hpc, hout, hlast, hcount⟩ :=
    exists_setup_at h x
  obtain ⟨D, hsub, gen, hgen, hgen₀, hgen₁, hgen₂⟩ := exists_twistedFree_of_chart
    (hasSignedBases_of_hasInvariants h) hpos hJ hJW hF hreg hs hidx hpc hout
  subst hF
  have hdisj : Pairwise fun k l => Disjoint (range (D.tube k).toFun) (range (D.tube l).toFun) :=
    fun k l h => D.disjoint_tube hJ.injective h
  set U := S.fibreMk ⁻¹' (range fun k : Fin (r + 1) => J ((k : ℕ) : ℂ))ᶜ with hUdef
  have hU : U = (⋃ k, (D.tube k).core)ᶜ := by
    rw [hUdef, preimage_compl]
    congr 1
    ext y
    simp only [mem_preimage, mem_range, mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, (D.tube k).mem_core_iff.2 (hk.symm.trans (D.tube_centre k).symm)⟩,
      fun ⟨k, hk⟩ => ⟨k, ((D.tube_centre k).symm.trans ((D.tube k).mem_core_iff.1 hk).symm)⟩⟩
  have hU0 : U ⊆ (D.tube (Fin.last r)).coreᶜ :=
    hU ▸ compl_subset_compl.2 (subset_iUnion (fun l => (D.tube l).core) (Fin.last r))
  set D₀ := D.tube (Fin.last r) with hD₀
  let ι₀ : C(discSpace S J (r + 1), U) := ContinuousMap.inclusion hsub
  have hAU : ∀ k z, (D.tube k).boundaryPoint z ∈ U := fun k z =>
    hsub (boundaryPoint_mem (D.tube k) (D.tube_mem k) z)
  let t : ∀ k, Path (boundaryMap (D.tube k) (hAU k) (1, 1))
      (ι₀ (D.sectionMap (base (r + 1)))) := fun k => (D.tether k).map ι₀.continuous
  obtain ⟨hsurj, -, hext⟩ :=
    surjective_and_exists_monoidHom_of_tubes_ne hdisj hU hAU t (Fin.last r) hU0
  let ι : C(U, ↥D₀.coreᶜ) := ContinuousMap.inclusion hU0
  set π := FundamentalGroup.map ι (ι₀ (D.sectionMap (base (r + 1))))
  have htr : ∀ k (m n : ℤ), fundamentalGroupMulEquivOfPath (t k)
      (FundamentalGroup.map (boundaryMap (D.tube k) (hAU k)) _ (torusClass (1, 1) m n)) =
      FundamentalGroup.map ι₀ _ (fundamentalGroupMulEquivOfPath (D.tether k)
        (FundamentalGroup.map (boundaryMap (D.tube k) (boundaryPoint_mem _ (D.tube_mem k))) _
          (torusClass (1, 1) m n))) := fun k m n => by
    rw [map_fundamentalGroupMulEquivOfPath]
    exact congrArg (fundamentalGroupMulEquivOfPath (t k)) (map_comp_apply ι₀
      (boundaryMap (D.tube k) (boundaryPoint_mem (D.tube k) (D.tube_mem k))) (1, 1)
      (torusClass (1, 1) m n))
  -- the torus of the small tube in the complement
  have hb₀ : ∀ z, D₀.boundaryPoint z ∈ D₀.coreᶜ := fun z => hU0 (hAU _ z)
  let e := fundamentalGroupMulEquivOfPath ((t (Fin.last r)).map ι.continuous)
  let Θ := e.toMonoidHom.comp (FundamentalGroup.map (boundaryMap D₀ hb₀) (1, 1))
  have hΘ : ∀ m n, Θ (torusClass (1, 1) m n) = π (FundamentalGroup.map ι₀ _
      (fundamentalGroupMulEquivOfPath (D.tether (Fin.last r)) (FundamentalGroup.map
        (boundaryMap D₀ (boundaryPoint_mem _ (D.tube_mem (Fin.last r)))) _
          (torusClass (1, 1) m n)))) := fun m n => by
    rw [← htr, map_fundamentalGroupMulEquivOfPath]
    exact congrArg e (map_comp_apply ι (boundaryMap D₀ (hAU (Fin.last r))) (1, 1)
      (torusClass (1, 1) m n))
  set d : ℤ := (D.sign (Fin.last r) : ℤ)
  set C := π (FundamentalGroup.map ι₀ _ (D.conj (Fin.last r)))
  have hfib : Θ (torusClass (1, 1) D₀.p D₀.α) = C * π (gen none) ^ (-d) * C⁻¹ := by
    rw [hΘ, D.map_tubeFibre, hgen₀]
    simp only [map_mul, map_inv, map_zpow, C, d, ι₀]
  have hN : (Subgroup.zpowers (π (gen none))).Normal := by
    have := (normal_zpowers_of_isTwistedFree hgen).map π hsurj
    rwa [MonoidHom.map_zpowers] at this
  have hnormal : (Subgroup.zpowers
      (FundamentalGroup.map (boundaryMap D₀ hb₀) (1, 1) (torusClass (1, 1) D₀.p D₀.α))).Normal := by
    refine (normal_zpowers_mulEquiv_iff e _).1 ?_
    show (Subgroup.zpowers (Θ _)).Normal
    rw [hfib, show C * π (gen none) ^ (-d) * C⁻¹ = MulAut.conj C (π (gen none) ^ (-d)) from rfl,
      normal_zpowers_mulEquiv_iff]
    rcases Int.units_eq_one_or (D.sign (Fin.last r)) with h | h <;> simpa [d, h] using hN
  -- the fibre is a translation, and the other generators are translations and reflections
  have hinf : ¬ IsOfFinOrder
      (FundamentalGroup.map (boundaryMap D₀ hb₀) (1, 1) (torusClass (1, 1) D₀.p D₀.α)) := by
    let T : Multiplicative ℚ →* Equiv.Perm ℚ :=
      { toFun := fun a => Equiv.addRight a.toAdd
        map_one' := Equiv.ext fun q => by simp
        map_mul' := fun a b => Equiv.ext fun q => by simp; ring }
    let f : Option (Gen I.orientableBase I.genus r) → Equiv.Perm ℚ := fun a => a.elim
      (T (Multiplicative.ofAdd 1)) fun b => Sum.elim
        (fun i => T (Multiplicative.ofAdd (-(β i.castSucc : ℚ) / ((W i.castSucc).α : ℚ))))
        (fun _ => cond I.orientableBase 1 (Equiv.neg ℚ)) b
    obtain ⟨χ, hχ⟩ := hgen.exists_hom f fun a => by
      rcases a with i | j
      · simp [f, baseSign, ← map_mul, ← map_inv]
      · rcases Bool.eq_false_or_eq_true I.orientableBase with h | h <;>
          simp [f, baseSign, h, Equiv.ext_iff, T, Equiv.Perm.mul_def, add_comm]
    obtain ⟨ψ, hψ⟩ := hext χ fun k hk => by
      obtain ⟨i, rfl⟩ : ∃ i : Fin r, i.castSucc = k := Fin.exists_castSucc_eq.2 hk
      have hα : ((W i.castSucc).α : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (W i.castSucc).α_pos.ne'
      rw [htr, D.map_meridian]
      simp only [map_mul, map_inv, map_zpow, map_pow, ι₀] at *
      rw [← hgen₁, ← hgen₀, hχ, hχ]
      have : T (Multiplicative.ofAdd (-(β i.castSucc : ℚ) / ((W i.castSucc).α : ℚ))) ^
          (W i.castSucc).α * T (Multiplicative.ofAdd 1) ^ β i.castSucc = 1 := by
        rw [← map_pow, ← map_zpow, ← map_mul, ← ofAdd_nsmul, ← ofAdd_zsmul, ← ofAdd_add]
        convert map_one T
        rw [← ofAdd_zero]
        congr 1
        rw [nsmul_eq_mul, zsmul_eq_mul]
        field_simp
        ring
      simp [f, this]
    intro hfin
    have h1 := ψ.isOfFinOrder (e.toMonoidHom.isOfFinOrder hfin)
    change IsOfFinOrder (ψ (Θ _)) at h1
    rw [hfib, map_mul, map_mul, map_inv, ← MulAut.conj_apply, ← orderOf_pos_iff, MulEquiv.orderOf_eq,
      orderOf_pos_iff, map_zpow, hψ, hχ] at h1
    obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.1 h1
    have h2 := congrArg (fun σ : Equiv.Perm ℚ => σ 0) hn1
    simp only [f, Option.elim_none, ← map_pow, ← map_zpow] at h2
    rcases Int.units_eq_one_or (D.sign (Fin.last r)) with hs | hs <;>
      simp [T, d, hs] at h2 <;> omega
  have hcount' : Countable (FundamentalGroup ↥D₀.coreᶜ (boundaryMap D₀ hb₀ (1, 1))) := by
    have hs : Function.Surjective ((π.comp (FreeGroup.lift gen))) := hsurj.comp
      (MonoidHom.range_eq_top.1 (by rw [FreeGroup.range_lift_eq_closure, hgen.closure_eq]))
    have : Countable (cond I.orientableBase Bool Unit) := by
      cases I.orientableBase <;> simp only [cond_false, cond_true] <;> infer_instance
    have : Countable (FundamentalGroup ↥D₀.coreᶜ (ι (ι₀ (D.sectionMap (base (r + 1)))))) :=
      hs.countable
    exact e.injective.countable
  -- no other slope
  have honly : ¬ I.IsIsotopyExcluded → ∀ m n : ℤ, (Subgroup.zpowers
      (FundamentalGroup.map (boundaryMap D₀ hb₀) (1, 1) (torusClass (1, 1) m n))).Normal →
        m * D₀.α = n * D₀.p := by
    intro he m n hmn
    obtain ⟨a, ha, hsec⟩ := D.map_sectionCurve (Fin.last r)
    set j : ℤ := D₀.α * m - D₀.p * n with hj
    suffices j = 0 by rw [hj] at this; linarith
    set N := j.natAbs + 6
    obtain ⟨Q, _, f, hf, hfα, hford, hfin⟩ := exists_punctureQuotient
      (ε := I.orientableBase) (g := I.genus) (fun i : Fin r => (W i.castSucc).α) hg
      (hcount he).1 (hcount he).2 (N := N) (by omega)
    obtain ⟨χ, hχ⟩ := hgen.exists_hom (fun a => a.elim 1 f) fun a => by simp
    have hχw : ∀ w, χ (FreeGroup.lift gen (liftWord w)) = FreeGroup.lift f w := fun w =>
      DFunLike.congr_fun (FreeGroup.ext_hom
        (χ.comp ((FreeGroup.lift gen).comp liftWord)) (FreeGroup.lift f)
        fun a => by simp [liftWord, hχ]) w
    have hχf : χ (FundamentalGroup.map ι₀ _ D.fibreClass) = 1 := by
      rw [← hgen₀, hχ]; rfl
    obtain ⟨ψ, hψ⟩ := hext χ fun k hk => by
      obtain ⟨i, rfl⟩ : ∃ i : Fin r, i.castSucc = k := Fin.exists_castSucc_eq.2 hk
      rw [htr, D.map_meridian]
      simp only [map_mul, map_inv, map_zpow, map_pow, hχf, one_zpow, mul_one, ι₀] at *
      rw [← hgen₁, hχ]
      simp [hfα i]
    have hψπ : ∀ y, ψ (π y) = χ y := hψ
    set B := FreeGroup.lift f (baseWord I.orientableBase I.genus r)
    set Sw := FreeGroup.lift f (surfaceWord I.orientableBase I.genus r)
    have hsurjψ : Function.Surjective ψ := by
      rw [← MonoidHom.range_eq_top, ← top_le_iff, ← hf, Subgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨π (gen (some a)), (hψπ _).trans (hχ (some a))⟩
    have hw : torusClass ((1, 1) : Circle × Circle) m n =
        torusClass (1, 1) a (β (Fin.last r)) ^ j *
          torusClass (1, 1) D₀.p D₀.α ^ (a * n - β (Fin.last r) * m) := by
      rw [torusClass_zpow, torusClass_zpow, torusClass_mul]
      have ha' : a * (D₀.α : ℤ) - β (Fin.last r) * D₀.p = 1 := by rw [D.tube_α]; exact ha
      congr 1
      · rw [hj]; linear_combination (-m) * ha'
      · rw [hj]; linear_combination (-n) * ha'
    have h1 : ψ (Θ (torusClass (1, 1) m n)) =
        (MulAut.conj (χ (FundamentalGroup.map ι₀ _ (D.conj (Fin.last r))) * Sw) B⁻¹) ^ (d * j) := by
      rw [hw, map_mul, map_zpow, map_zpow, hfib, hΘ, hsec]
      simp only [map_mul, map_inv, map_zpow, hψπ, hgen₂, hχw, hχ none, Option.elim_none, one_zpow,
        mul_one, mul_inv_cancel, C, ι₀]
      rw [zpow_mul]
      congr 1
      rw [← conj_zpow]
      congr 1
      simp only [MulAut.mul_apply, MulAut.conj_apply, B, Sw]
      group
    have h2 : (Subgroup.zpowers (ψ (Θ (torusClass (1, 1) m n)))).Normal := by
      have := ((normal_zpowers_mulEquiv_iff e _).2 hmn).map ψ hsurjψ
      rwa [MonoidHom.map_zpowers] at this
    have hord : orderOf (MulAut.conj (χ (FundamentalGroup.map ι₀ _ (D.conj (Fin.last r))) * Sw)
        B⁻¹) = N := by
      rw [MulEquiv.orderOf_eq, orderOf_inv, hford]
    have h3 := hfin _ (h1 ▸ ((orderOf_pos_iff.1 (by omega)).zpow)) h2
    rw [h1, ← orderOf_dvd_iff_zpow_eq_one, hord] at h3
    have h4 : (N : ℤ) ∣ j := by
      rcases Int.units_eq_one_or (D.sign (Fin.last r)) with h | h <;> simpa [d, h] using h3
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h4 (by omega)
  -- a smaller tube
  let V := D₀.isTube_openTube.toFibredTube one_pos
  have hcentre : S.fibreMk V.centre = S.fibreMk D₀.centre := by
    show S.fibreMk (D₀.openTube (((1 : ℝ) : ℂ) * 0, 1)) = _
    rw [mul_zero, D₀.openTube_zero_one]
  have hcore : V.core = D₀.core := Set.ext fun y => by
    rw [V.mem_core_iff, D₀.mem_core_iff, hcentre]
  have hseg : ∀ (t : unitInterval) (u : Circle),
      (((1 - (t : ℝ)) + t * (√2)⁻¹ : ℝ) : ℂ) * u ∈ Metric.closedBall (0 : ℂ) 1 ∧
        (((1 - (t : ℝ)) + t * (√2)⁻¹ : ℝ) : ℂ) * u ≠ 0 := fun t u => by
    have h0 : (0 : ℝ) < (√2)⁻¹ := by positivity
    have h1 : (√2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
    have hpos : (0 : ℝ) < (1 - (t : ℝ)) + t * (√2)⁻¹ := by nlinarith [t.2.1, t.2.2]
    refine ⟨mem_closedBall_zero_iff.2 ?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne')
      (Circle.coe_ne_zero u)⟩
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hpos.le]
    nlinarith [t.2.1]
  have hVmem : ∀ z, V.boundaryPoint z ∈ D₀.coreᶜ := fun z =>
    hU0 (hsub (D.tube_mem (Fin.last r) _ fun h0 => by
      simp [FibredTube.discCoord, discMap] at h0
      exact (Real.sqrt_pos.2 (by positivity)).ne' h0))
  let H : (boundaryMap D₀ hb₀).Homotopy
      ((boundaryMap V hVmem)) := {
    toFun := fun a => ⟨D₀.toFun (⟨_, (hseg a.1 a.2.1).1⟩, a.2.2),
      hU0 (hsub (D.tube_mem (Fin.last r) _ (hseg a.1 a.2.1).2))⟩
    continuous_toFun := (D₀.isClosedEmbedding.continuous.comp
      ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop))).subtype_mk _
    map_zero_left := fun z => Subtype.ext (congrArg D₀.toFun
      (Prod.ext (Subtype.ext (by simp)) rfl))
    map_one_left := fun z => Subtype.ext (congrArg D₀.toFun (Prod.ext (Subtype.ext (by
      simp [FibredTube.discCoord, discMap, Circle.norm_coe, one_add_one_eq_two])) rfl)) }
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have key : ∀ z m n, (Subgroup.zpowers
      (FundamentalGroup.map (boundaryMap V hVmem) z (torusClass z m n))).Normal ↔ (Subgroup.zpowers
      (FundamentalGroup.map (boundaryMap D₀ hb₀) (1, 1) (torusClass (1, 1) m n))).Normal :=
    fun z m n => by
      rw [← mulEquivOfPath_torusClass (PathConnectedSpace.somePath (1, 1) z) m n]
      exact normal_zpowers_map_iff H _ _
  refine ⟨V, fun z => hcore ▸ hVmem z, hcentre.trans (((D.tube_centre _).trans (hJW _)).trans hlast),
    ⟨fun a => D₀.openTube (a.2, a.1), D₀.isTube_openTube.isOpenEmbedding.comp
      (Homeomorph.prodComm _ _).isOpenEmbedding, fun a => by
        show D₀.openTube _ = _
        simp⟩, ?_⟩
  generalize_proofs hmem
  revert hmem
  rw [hcore]
  intro hmem
  have hmove : ∀ z m n, ∃ E : FundamentalGroup ↥D₀.coreᶜ (boundaryMap D₀ hb₀ (1, 1)) ≃*
      FundamentalGroup ↥D₀.coreᶜ (boundaryMap V hmem z),
      E (FundamentalGroup.map (boundaryMap D₀ hb₀) (1, 1) (torusClass (1, 1) m n)) =
        FundamentalGroup.map (boundaryMap V hmem) z (torusClass z m n) := fun z m n => by
    refine ⟨(fundamentalGroupMulEquivOfPath
      ((PathConnectedSpace.somePath (1, 1) z).map (boundaryMap D₀ hb₀).continuous)).trans
      (fundamentalGroupMulEquivOfPath (H.evalAt z)), ?_⟩
    rw [MulEquiv.trans_apply, ← map_fundamentalGroupMulEquivOfPath, mulEquivOfPath_torusClass,
      ← map_eq_mulEquivOfPath_evalAt H]
  refine ⟨fun z => (key z _ _).2 hnormal, fun z => ?_, fun he z m n hz =>
    honly he m n ((key z m n).1 hz)⟩
  obtain ⟨E, hE⟩ := hmove z D₀.p D₀.α
  refine ⟨?_, fun hz => hinf (orderOf_pos_iff.1 ((orderOf_pos_iff.2 hz).trans_eq
    ((congrArg orderOf hE).symm.trans (E.orderOf_eq _)))), E.symm.injective.countable⟩
  exact D₀.isTube_openTube.mem_regularPart_of_ne_zero (a := (((1 : ℝ) : ℂ) * z.1, z.2)) (by simp)

end Manifold3.SeifertFibration

end
