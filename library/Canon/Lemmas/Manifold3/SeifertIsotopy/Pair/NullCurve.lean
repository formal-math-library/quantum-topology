/-
A non-separating curve of a surface of genus two, off a given one, that dies where an essential
curve off it dies.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelCurves
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.PuncturedTorusLine
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Lemmas.Surface.TorusType

/-!
# A non-separating null curve

Let a map of a closed surface of genus two into a space with free groups kill an essential curve.
Up to homotopy the curve is the core of a band off any curve disjoint from it.  If the core
separates, each side is a torus with one hole whose boundary dies, so its group has commutative
image, and some straight line of the side dies and does not separate.  So a simple curve off the
given one dies and does not separate the surface.

## Main results

* `Manifold3.SeifertIsotopy.exists_nonseparating_null_curve`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Topology Surface FundamentalGroup
open Surface.FiniteOrderSimple (annulusMap core)
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The interior of a torus with one hole is the punctured torus. -/
theorem exists_puncturedTorus_interior {T : Type*} [TopologicalSpace T] (hT : IsOfType T 1 1 0) :
    ∃ h : C(Surface.puncturedTorus, T), Injective h ∧ range h = {x | IsPlanarAt x} := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hT.setOf_isPlanarAt
  obtain ⟨p₀, rfl⟩ := Finset.card_eq_one.1 hP
  let a := torusHomeomorphStandard.symm p₀
  have hne : ∀ x : Surface.puncturedTorus,
      torusHomeomorphStandard (a * (x : Circle × Circle)) ≠ p₀ := fun x h => x.2 (by
    have := congrArg torusHomeomorphStandard.symm h
    rw [Homeomorph.symm_apply_apply] at this
    exact mul_eq_left.1 this)
  have hmem : ∀ x : Surface.puncturedTorus,
      torusHomeomorphStandard (a * (x : Circle × Circle)) ∈
        ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪ (({p₀} : Finset (standard 1)) : Set _))ᶜ :=
    fun x => by simpa using hne x
  let h₀ : C(Surface.puncturedTorus, {x : T // IsPlanarAt x}) :=
    ⟨fun x => e.symm ⟨_, hmem x⟩, e.symm.continuous.comp
      ((torusHomeomorphStandard.continuous.comp
        (continuous_const.mul continuous_subtype_val)).subtype_mk hmem)⟩
  refine ⟨⟨fun x => (h₀ x : T), continuous_subtype_val.comp h₀.continuous⟩, fun x y h => ?_,
    Set.ext fun y => ⟨fun ⟨x, hx⟩ => hx ▸ (h₀ x).2, fun hy => ?_⟩⟩
  · have h' := congrArg Subtype.val (e.symm.injective (Subtype.ext h))
    exact Subtype.ext (mul_left_cancel (torusHomeomorphStandard.injective h'))
  · have hy' := (e ⟨y, hy⟩).2
    simp only [iUnion_of_empty, empty_union, Finset.coe_singleton, mem_compl_iff,
      mem_singleton_iff] at hy'
    have hx : a⁻¹ * torusHomeomorphStandard.symm (e ⟨y, hy⟩ : standard 1) ≠ 1 := fun h =>
      hy' (torusHomeomorphStandard.symm.injective (inv_mul_eq_one.1 h).symm)
    refine ⟨⟨_, hx⟩, congrArg Subtype.val (show h₀ ⟨_, hx⟩ = ⟨y, hy⟩ from
      (Homeomorph.symm_apply_eq e).2 (Subtype.ext ?_))⟩
    show torusHomeomorphStandard (a * (a⁻¹ * _)) = _
    rw [mul_inv_cancel_left, Homeomorph.apply_symm_apply]

/-- **A null curve in a side.** A side that is a torus with one hole, whose boundary dies in a
space with free groups, has in its interior a simple curve that dies and does not separate. -/
theorem exists_null_curve_of_side {M A : Type} [TopologicalSpace M] [TopologicalSpace A]
    (j : C(M, A)) (hfree : ∀ a, IsFreeGroup (FundamentalGroup A a)) {T B : Set M}
    (hBc : IsClosed B) (hcov : T ∪ B = univ) (hB : IsPreconnected B) (hT : IsOfType ↥T 1 1 0)
    (γ : C(Circle, ↥T)) (hγi : Injective γ) (hγp : ∀ z, ¬IsPlanarAt (γ z))
    (hγB : T ∩ B = range fun z => (γ z : M)) (hclos : T ∩ B ⊆ closure Bᶜ) [T2Space M]
    (hM : ∀ x : M, IsPlanarAt x)
    (hnull : (j.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥T, M)).comp γ)).Nullhomotopic) :
    ∃ f : C(Circle, M), Injective f ∧ range f ⊆ Bᶜ ∧ IsPreconnected (range f)ᶜ ∧
      (j.comp f).Nullhomotopic := by
  set i : C(↥T, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨h, hh, hhr⟩ := exists_puncturedTorus_interior hT
  let ρ := (j.comp i).comp h
  have := hfree (ρ Surface.puncturedTorus.basePoint)
  -- the group of the side has commutative image
  have hcomm : ∀ (x : ↥T) g g', Commute (FundamentalGroup.map (j.comp i) x g)
      (FundamentalGroup.map (j.comp i) x g') := by
    obtain ⟨e, he⟩ := hT.exists_mulEquiv_circleClass γ hγi hγp
    have hrel : FundamentalGroup.map (j.comp i) (γ 1) (circleClass γ) = 1 :=
      ((representsLoop_circleClass γ).map (j.comp i)).eq_one_iff_nullhomotopic.2 hnull
    have h0 : ∀ g g', Commute (FundamentalGroup.map (j.comp i) (γ 1) g)
        (FundamentalGroup.map (j.comp i) (γ 1) g') := fun g g' => by
      set φ := (FundamentalGroup.map (j.comp i) (γ 1)).comp e.symm.toMonoidHom
      have hle := commutator_range_le_of_genus_one φ (N := ⊥) (by
        rw [← he]
        show FundamentalGroup.map (j.comp i) (γ 1) (e.symm (e (circleClass γ))) ∈ _
        rw [e.symm_apply_apply, hrel]
        exact one_mem _)
      refine commutatorElement_eq_one_iff_commute.1 (Subgroup.mem_bot.1 (hle
        (Subgroup.commutator_mem_commutator ⟨e g, ?_⟩ ⟨e g', ?_⟩))) <;>
      exact congrArg (FundamentalGroup.map (j.comp i) (γ 1)) (e.symm_apply_apply _)
    intro x g g'
    have : PathConnectedSpace ↥T := by
      have : ConnectedSpace ↥T := hT.connectedSpace
      have : LocallyPathConnectedSpace ↥T := hT.locallyPathConnectedSpace
      exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨q⟩ := PathConnectedSpace.joined x (γ 1)
    refine (fundamentalGroupMulEquivOfPath (q.map (j.comp i).continuous)).injective ?_
    rw [map_mul, map_mul, ← map_fundamentalGroupMulEquivOfPath,
      ← map_fundamentalGroupMulEquivOfPath]
    exact h0 _ _
  obtain ⟨ℓ, hℓi, hℓc, hℓn⟩ := exists_null_line_of_commute ρ fun g g' => by
    rw [map_comp_apply (j.comp i) h, map_comp_apply (j.comp i) h]
    exact hcomm _ _ _
  let f : C(Circle, M) := i.comp (h.comp ℓ)
  have hfp : ∀ x, (i (h x) : M) ∈ Bᶜ := fun x hx => by
    obtain ⟨z, hz⟩ := hγB.subset ⟨(h x).2, hx⟩
    exact hγp z ((Subtype.ext hz : γ z = h x) ▸ hhr.subset ⟨x, rfl⟩)
  refine ⟨f, Subtype.val_injective.comp (hh.comp hℓi), range_subset_iff.2 fun z => hfp _, ?_,
    hℓn⟩
  -- the complement
  set K : Set M := (fun x => i (h x)) '' (range ℓ)ᶜ
  have hK : IsPreconnected K := hℓc.image _ (i.continuous.comp h.continuous).continuousOn
  have hfc : IsClosed (range f) := (isCompact_range f.continuous).isClosed
  have hKsub : K ⊆ T \ range f := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(h x).2, fun ⟨z, hz⟩ => hx ⟨z, hh (Subtype.ext hz)⟩⟩
  have hopen : ∀ x, x ∈ Bᶜ → x ∉ range f → x ∈ K := fun x hxB hxf => by
    have hxT : x ∈ T := ((hcov ▸ mem_univ x : x ∈ T ∪ B)).resolve_right hxB
    have hint : x ∈ interior T := mem_interior.2 ⟨Bᶜ, fun y hy =>
      ((hcov ▸ mem_univ y : y ∈ T ∪ B)).resolve_right hy, hBc.isOpen_compl, hxB⟩
    obtain ⟨p, hp⟩ := hhr.ge (show (⟨x, hxT⟩ : ↥T) ∈ {y | IsPlanarAt y} from
      (hM x).of_mem_interior hint)
    exact ⟨p, fun ⟨z, hz⟩ => hxf ⟨z, show i (h (ℓ z)) = x by rw [hz, hp]; rfl⟩,
      show i (h p) = x by rw [hp]; rfl⟩
  have hTK : IsPreconnected (T \ range f) := by
    refine hK.subset_closure hKsub fun x ⟨hxT, hxf⟩ => ?_
    by_cases hxB : x ∈ B
    · refine mem_closure_iff.2 fun O hO hxO => ?_
      obtain ⟨y, ⟨hyO, hyf⟩, hyB⟩ :=
        mem_closure_iff.1 (hclos ⟨hxT, hxB⟩) _ (hO.inter hfc.isOpen_compl) ⟨hxO, hxf⟩
      exact ⟨y, hyO, hopen y hyB hyf⟩
    · exact subset_closure (hopen x hxB hxf)
  have hcompl : (range f)ᶜ = (T \ range f) ∪ B := by
    refine subset_antisymm (fun x hx => ?_) (union_subset (fun x hx => hx.2) fun x hx hxf => ?_)
    · exact ((hcov ▸ mem_univ x : x ∈ T ∪ B)).imp_left fun h' => ⟨h', hx⟩
    · obtain ⟨z, rfl⟩ := hxf
      exact hfp _ hx
  rw [hcompl]
  have hγ1 : (γ 1 : M) ∈ T ∩ B := hγB.ge ⟨1, rfl⟩
  exact hTK.union _ ⟨hγ1.1, fun ⟨z, hz⟩ => hfp (ℓ z) (hz ▸ hγ1.2)⟩ hγ1.2 hB

/-- **A non-separating null curve off a given curve.** -/
theorem exists_nonseparating_null_curve {S A : Type} [TopologicalSpace S] [TopologicalSpace A]
    (hS : IsOfType S 2 0 0) (j : C(S, A)) (hfree : ∀ a, IsFreeGroup (FundamentalGroup A a))
    (b c : C(Circle, S)) (hb : Injective b) (hd : Disjoint (range b) (range c))
    (hess : ¬b.Nullhomotopic) (hnull : (j.comp b).Nullhomotopic) :
    ∃ f : C(Circle, S), Injective f ∧ Disjoint (range f) (range c) ∧
      IsPreconnected (range f)ᶜ ∧ (j.comp f).Nullhomotopic := by
  obtain ⟨M, _, _, _, _, _, _, _, o, hM, ⟨e⟩⟩ := exists_smooth_genus_two hS
  let E : C(S, M) := e
  let E' : C(M, S) := e.symm
  have hE' : ∀ g : C(Circle, S), E'.comp (E.comp g) = g := fun g =>
    ContinuousMap.ext fun z => e.symm_apply_apply (g z)
  suffices ∃ f : C(Circle, M), Injective f ∧ Disjoint (range f) (range (E.comp c)) ∧
      IsPreconnected (range f)ᶜ ∧ ((j.comp E').comp f).Nullhomotopic by
    obtain ⟨f, hf, hfd, hfc, hfn⟩ := this
    refine ⟨E'.comp f, e.symm.injective.comp hf, ?_, ?_, hfn⟩
    · rw [← hE' c]
      show Disjoint (range (e.symm ∘ f)) (range (e.symm ∘ E.comp c))
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective e.symm.injective hfd
    · show IsPreconnected (range (e.symm ∘ f))ᶜ
      rw [range_comp, ← e.symm.image_compl]
      exact hfc.image _ e.symm.continuous.continuousOn
  have hbe : IsEmbedding (E.comp b) :=
    ((E.comp b).continuous.isClosedEmbedding (e.injective.comp hb)).isEmbedding
  have hd' : Disjoint (range (E.comp b)) (range (E.comp c)) := by
    show Disjoint (range (e ∘ b)) (range (e ∘ c))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective e.injective hd
  obtain ⟨U, Ψ, hoff, hcore⟩ := exists_band_off_curve o (E.comp b) (E.comp c) hbe hd'
    fun h => hess (hE' b ▸ h.comp_right E')
  have hΦ := FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ
  have hbnull : ((j.comp E').comp (E.comp b)).Nullhomotopic := by
    rw [ContinuousMap.comp_assoc, hE']
    exact hnull
  have hcnull : ((j.comp E').comp (coreMap Ψ)).Nullhomotopic := by
    have h1 := ((representsLoop_circleClass (E.comp b)).map (j.comp E')).eq_one_iff_nullhomotopic.2
      hbnull
    rcases hcore with h | h <;> refine (h.map (j.comp E')).eq_one_iff_nullhomotopic.1 ?_
    · exact h1
    · rw [map_inv, h1, inv_one]
  have hcore1 : ¬(coreMap Ψ).Nullhomotopic := fun h1 => by
    have hbn : (E.comp b).Nullhomotopic :=
      (representsLoop_circleClass _).eq_one_iff_nullhomotopic.1 (by
        rcases hcore with h' | h'
        · exact h'.eq_one_iff_nullhomotopic.2 h1
        · exact inv_eq_one.1 (h'.eq_one_iff_nullhomotopic.2 h1))
    exact hess (hE' b ▸ hbn.comp_right E')
  have hcr : range (coreMap Ψ) = core Ψ := (FiniteOrderSimple.core_eq_range Ψ).symm
  have hcd : Disjoint (range (E.comp c)) (core Ψ) := disjoint_left.2 <| by
    rintro _ ⟨z, rfl⟩ ⟨p, -, hp⟩
    exact hoff z p hp.symm
  by_cases hcon : IsPreconnected (core Ψ)ᶜ
  · exact ⟨coreMap Ψ, fun z w h => congrArg Prod.fst (hΦ.injective h), by
      rw [hcr]; exact hcd.symm, by rwa [hcr], hcnull⟩
  · obtain ⟨h, k, P, Q, hP, hQ, hcov, hPQ, hPU, hQU, htP, htQ, hpP, hpQ, htM⟩ :=
      FiniteOrderSimple.exists_sides Ψ o hcon
    have hgenus : h + k = 2 := htM.genus_eq_of_punctured hM rfl
    have hside : ∀ {T : Set M} {m : ℕ}, IsOfType ↥T m 1 0 → core Ψ ⊆ T →
        (∀ x : ↥T, (x : M) ∈ core Ψ → ¬IsPlanarAt x) → m ≠ 0 := by
      rintro T _ hT hsub hp rfl
      obtain ⟨d⟩ := hT.nonempty_homeomorph_closedBall
      have : ContractibleSpace
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        (convex_closedBall 0 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      have : ContractibleSpace ↥T := d.toHomotopyEquiv.contractibleSpace
      let c₀ : C(Circle, ↥T) := ⟨fun z => ⟨coreMap Ψ z, hsub (hcr ▸ mem_range_self z)⟩,
        (coreMap Ψ).continuous.subtype_mk _⟩
      exact hcore1 (((id_nullhomotopic ↥T).comp_left c₀).comp_right
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥T, M)))
    have hh0 := hside htP (fun x hx => (hPQ.ge hx).1) hpP
    have hk0 := hside htQ (fun x hx => (hPQ.ge hx).2) hpQ
    obtain rfl : h = 1 := by omega
    obtain rfl : k = 1 := by omega
    have main : ∀ (T B : Set M), IsClosed B → T ∪ B = univ → T ∩ B = core Ψ →
        IsOfType ↥T 1 1 0 → (∀ x : ↥T, (x : M) ∈ core Ψ → ¬IsPlanarAt x) → IsPreconnected B →
        core Ψ ⊆ closure Bᶜ → range (E.comp c) ⊆ B →
        ∃ f : C(Circle, M), Injective f ∧ Disjoint (range f) (range (E.comp c)) ∧
          IsPreconnected (range f)ᶜ ∧ ((j.comp E').comp f).Nullhomotopic := by
      intro T B hBc hcov' hTB hT hp hB hcl hcB
      let γ : C(Circle, ↥T) := ⟨fun z => ⟨coreMap Ψ z, (hTB.ge (hcr ▸ mem_range_self z)).1⟩,
        (coreMap Ψ).continuous.subtype_mk _⟩
      obtain ⟨f, hf, hfB, hfc, hfn⟩ := exists_null_curve_of_side (j.comp E') hfree hBc hcov' hB hT
        γ (fun z w h => congrArg Prod.fst (hΦ.injective
          (show annulusMap Ψ (z, 0) = annulusMap Ψ (w, 0) from
            congrArg (fun x : ↥T => (x : M)) h)))
        (fun z => hp _ (hcr ▸ mem_range_self z)) (hTB.trans hcr.symm) (hTB.symm ▸ hcl)
        FiniteOrderSimple.isPlanarAt_of_boundaryless hcnull
      exact ⟨f, hf, disjoint_left.2 fun x hx hxc => hfB hx (hcB hxc), hfc, hfn⟩
    have hpre : ∀ {T : Set M}, IsOfType ↥T 1 1 0 → IsPreconnected T := fun hT => by
      have := hT.connectedSpace
      exact (isConnected_iff_connectedSpace.2 inferInstance).isPreconnected
    have hclosure : ∀ (B : Set M) (s : ℝ), (∀ t : ℝ, 0 < t → ∀ z, annulusMap Ψ (z, s * t) ∉ B) →
        core Ψ ⊆ closure Bᶜ := by
      rintro B s hB _ ⟨⟨z, r⟩, rfl, rfl⟩
      refine mem_closure_of_tendsto (f := fun t : ℝ => annulusMap Ψ (z, s * t))
        (b := nhdsWithin (0 : ℝ) (Ioi 0)) ?_ ?_
      · have hc : Continuous fun t : ℝ => annulusMap Ψ (z, s * t) :=
          hΦ.continuous.comp (by fun_prop)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact hB t ht z
    have hcnc : IsPreconnected (range (E.comp c)) := isPreconnected_range (E.comp c).continuous
    have hdis : range (E.comp c) ∩ (P ∩ Q) = ∅ := by
      rw [hPQ]
      exact hcd.inter_eq
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hcnc) P Q hP hQ
        (hcov ▸ subset_univ _) hdis with hc' | hc'
    · exact main Q P hP (by rw [union_comm, hcov]) (by rw [inter_comm, hPQ]) htQ hpQ (hpre htP)
        (hclosure P 1 fun t ht z => by simp [hPU, ht]) hc'
    · exact main P Q hQ hcov hPQ htP hpP (hpre htQ)
        (hclosure Q (-1) fun t ht z => by simp [hQU, ht]) hc'

end Manifold3.SeifertIsotopy

end
