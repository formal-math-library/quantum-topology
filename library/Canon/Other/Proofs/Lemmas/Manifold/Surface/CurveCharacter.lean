import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.CollarHom
import Canon.Other.Proofs.Lemmas.Topology.SmallLoops

/-!
# The character of a curve which does not separate

A simple closed curve with connected complement in a surface has a character of the fundamental
group: it counts the crossings, so it is trivial on the loops off the curve and takes the value one
on a loop which crosses once. It is unique up to multiples, so every homeomorphism which keeps the
curve keeps it up to sign.

## Main results

* `Canon.Collar.exists_character`: the character of a collared wall.
* `Canon.SimpleClosedCurve.exists_loop_character`: a loop which crosses once, inside any open set
  that the curve does not separate.
* `Canon.SimpleClosedCurve.exists_character`: the character and its invariance up to sign.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- The fundamental group of a space cut along a collared wall has a character which counts the
crossings, unique up to multiples among those trivial off the wall. -/
theorem Collar.exists_character {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyPathConnectedSpace X] [PathConnectedSpace Y] {b : C(Y × ℝ, X)}
    (hb : IsOpenEmbedding b) (y₀ : Y)
    (β : Path (level hb (neg_ne_zero.2 one_ne_zero) y₀ : rest b) (level hb one_ne_zero y₀))
    (hclosed : IsClosed (b '' (univ ×ˢ {0}))) (hR : IsPathConnected (rest b))
    (hsmall : ∀ U : Set X, IsOpen U → ∀ x : U, ∃ V ∈ 𝓝 x, ∀ (a : U) (l : Path a a),
      (∀ t, l t ∈ V) → l.Homotopic (Path.refl a)) :
    ∃ ρ : FundamentalGroup X (b (y₀, 1)) →* Multiplicative ℤ,
      (∀ a, ρ (inclHom hb y₀ a) = 1) ∧ ρ (crossing hb y₀ β) = Multiplicative.ofAdd 1 ∧
      ∀ ρ' : FundamentalGroup X (b (y₀, 1)) →* Multiplicative ℤ,
        (∀ a, ρ' (inclHom hb y₀ a) = 1) → ∃ k : ℤ, ∀ x, ρ' x = ρ x ^ k := by
  obtain ⟨ρ, ⟨hρ, hρt⟩, -⟩ := existsUnique_hom hb y₀ β hclosed hR hsmall
    (1 : _ →* Multiplicative ℤ) (Multiplicative.ofAdd 1) fun c => by simp
  refine ⟨ρ, fun a => by simpa using hρ a, hρt, fun ρ' hρ' => ?_⟩
  obtain ⟨ρ₀, -, huniq⟩ := existsUnique_hom hb y₀ β hclosed hR hsmall
    (1 : _ →* Multiplicative ℤ) (ρ' (crossing hb y₀ β)) fun c => by simp
  refine ⟨(ρ' (crossing hb y₀ β)).toAdd, fun x => ?_⟩
  have h₁ := huniq ρ' ⟨fun a => by simpa using hρ' a, rfl⟩
  have h₂ := huniq ((zpowGroupHom (ρ' (crossing hb y₀ β)).toAdd).comp ρ)
    ⟨fun a => by simp [hρ a], by simp [hρt, ← ofAdd_zsmul]⟩
  exact DFunLike.congr_fun (h₁.trans h₂.symm) x

/-- Going back along a path undoes the change of base point along it. -/
private theorem equivOfPath_conj_back {X : Type*} [TopologicalSpace X] {x y : X} (c : Path x y)
    (q : Path y y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath c (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (c.trans (q.trans c.symm)))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) := by
  show FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (c.symm.trans ((c.trans (q.trans c.symm)).trans c))) = _
  refine congrArg FundamentalGroup.fromPath ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

namespace SimpleClosedCurve

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- In an open connected set around a curve which the curve does not separate, and at any point
off the curve, there is a loop crossing once: the character of the curve takes the value one on
it. The characters trivial off the curve are its multiples, if the curve does not separate the
surface. -/
theorem exists_loop_character (o : ManifoldOrientation (𝓡 2) M) (γ : SimpleClosedCurve (𝓡 2) M)
    (hγ : IsPreconnected γ.rangeᶜ) {U : Set M} (hU : IsOpen U) (hγU : γ.range ⊆ U)
    (hUγ : IsPreconnected (U \ γ.range)) {p : M} (hp : p ∈ U \ γ.range) :
    ∃ χ : FundamentalGroup M p →* Multiplicative ℤ,
      (∀ l : Path p p,
        Set.range l ⊆ γ.rangeᶜ → χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = 1) ∧
      (∃ l : Path p p, Set.range l ⊆ U ∧
        χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = Multiplicative.ofAdd 1) ∧
      ∀ χ' : FundamentalGroup M p →* Multiplicative ℤ,
        (∀ l : Path p p, Set.range l ⊆ γ.rangeᶜ → χ'
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = 1) →
          ∃ k : ℤ, ∀ x, χ' x = χ x ^ k := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨e, he, hcore, heU⟩ := γ.exists_band_subset o hU hγU
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  let b' : C(Circle × ℝ, M) := ⟨b, hb.continuous⟩
  have hb' : IsOpenEmbedding b' := hb
  have hwall : b' '' (univ ×ˢ {0}) = γ.range := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
      obtain rfl : s = 0 := hs
      obtain ⟨t, rfl⟩ := surjective_exp_two_pi u
      exact ⟨t, ((hbe t 0).trans (hcore t)).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨(Circle.exp (2 * Real.pi * t), 0), ⟨trivial, rfl⟩, (hbe t 0).trans (hcore t)⟩
  have hrest : Collar.rest b' = γ.rangeᶜ := congrArg compl hwall
  have hbU : Set.range b' ⊆ U := by
    rintro _ ⟨⟨u, s⟩, rfl⟩
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi u
    exact heU ⟨(t, s), (hbe t s).symm⟩
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hmem : ∀ s : ℝ, s ≠ 0 → b' (1, s) ∈ U \ γ.range := fun s hs =>
    ⟨hbU ⟨_, rfl⟩, hrest.subset (Collar.apply_mem_rest hb' 1 hs)⟩
  have hUp : IsPathConnected (U \ γ.range) :=
    (hU.sdiff γ.isCompact_range.isClosed).isConnected_iff_isPathConnected.1 ⟨⟨p, hp⟩, hUγ⟩
  have hR : IsPathConnected (Collar.rest b') := hrest.symm ▸
    γ.isCompact_range.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨p, hp.2⟩, hγ⟩
  obtain ⟨w, hw⟩ := hUp.joinedIn p hp _ (hmem 1 one_ne_zero)
  obtain ⟨v, hv⟩ := hUp.joinedIn _ (hmem (-1) (neg_ne_zero.2 one_ne_zero)) _ (hmem 1 one_ne_zero)
  let β : Path (Collar.level hb' (neg_ne_zero.2 one_ne_zero) (1 : Circle) : Collar.rest b')
      (Collar.level hb' one_ne_zero 1) :=
    { toFun := fun t => ⟨v t, hrest.symm.subset (hv t).2⟩
      source' := Subtype.ext v.source
      target' := Subtype.ext v.target }
  obtain ⟨ρ, hρ, hρt, huniq⟩ := Collar.exists_character hb' 1 β (hwall ▸ γ.isCompact_range.isClosed)
    hR fun O hO x => exists_nhds_loops_nullhomotopic (EuclideanSpace ℝ (Fin 2)) hO x
  let Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath w
  have hloop : ∀ {a : M} (l : Path a a) (c : Path a (b' (1, 1))),
      FundamentalGroup.fundamentalGroupMulEquivOfPath c
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c.symm.trans (l.trans c))) :=
          fun l c => rfl
  have hlift : ∀ l : Path (b' (1, 1)) (b' (1, 1)), Set.range l ⊆ γ.rangeᶜ →
      ∃ a, Collar.inclHom hb' 1 a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) :=
        fun l hl =>
    ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ({ toFun := fun t => ⟨l t, hrest.symm.subset (hl (mem_range_self t))⟩
         source' := Subtype.ext l.source
         target' := Subtype.ext l.target } :
        Path (Collar.level hb' one_ne_zero (1 : Circle)) (Collar.level hb' one_ne_zero 1))), rfl⟩
  refine ⟨ρ.comp Φ.toMonoidHom, fun l hl => ?_, ?_, fun χ' hχ' => ?_⟩
  · obtain ⟨a, ha⟩ := hlift (w.symm.trans (l.trans w)) (by
      simp only [Path.trans_range, Path.symm_range, union_subset_iff]
      exact ⟨range_subset_iff.2 fun t => (hw t).2, hl, range_subset_iff.2 fun t => (hw t).2⟩)
    show ρ (Φ _) = 1
    rw [show Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = _ from hloop l w, ← ha,
      hρ]
  · let c : Path (b' (1, 1)) (b' (1, 1)) :=
      (((Path.refl (1 : Circle)).prod (Path.segment (1 : ℝ) (-1))).map b'.continuous).trans
        (Collar.back hb' 1 β)
    refine ⟨w.trans (c.trans w.symm), ?_, ?_⟩
    · simp only [c, Path.trans_range, Path.symm_range, union_subset_iff]
      exact ⟨range_subset_iff.2 fun t => (hw t).1,
        ⟨range_subset_iff.2 fun t => hbU ⟨_, rfl⟩, range_subset_iff.2 fun t => (hv t).1⟩,
        range_subset_iff.2 fun t => (hw t).1⟩
    · show ρ (Φ _) = _
      rw [← hρt]
      exact congrArg ρ (equivOfPath_conj_back w c)
  · obtain ⟨k, hk⟩ := huniq (χ'.comp Φ.symm.toMonoidHom) fun a => by
      induction a using Path.Homotopic.Quotient.ind with | mk l => ?_
      show χ' (Φ.symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.map continuous_subtype_val)))) = 1
      let l' : Path (b' (1, 1)) (b' (1, 1)) := l.map continuous_subtype_val
      show χ' (Φ.symm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l'))) = 1
      rw [← equivOfPath_conj_back w l', Φ.symm_apply_apply]
      refine hχ' _ ?_
      simp only [Path.trans_range, Path.symm_range, union_subset_iff]
      exact ⟨range_subset_iff.2 fun t => (hw t).2,
        range_subset_iff.2 fun t => hrest.subset (l t).2, range_subset_iff.2 fun t => (hw t).2⟩
    exact ⟨k, fun x => by simpa using hk (Φ x)⟩

/-- A curve which does not separate has a nonzero character that every homeomorphism keeping the
curve and a point off it keeps up to sign. -/
theorem exists_character (o : ManifoldOrientation (𝓡 2) M) (γ : SimpleClosedCurve (𝓡 2) M)
    (hγ : IsPreconnected γ.rangeᶜ) {p : M} (hp : p ∉ γ.range) :
    ∃ χ : FundamentalGroup M p →* Multiplicative ℤ, Surjective χ ∧
      ∀ (h : M ≃ₜ M) (hhp : h p = p), h '' γ.range = γ.range →
        (∀ x, χ (FundamentalGroup.mapOfEq (h : C(M, M)) hhp x) = χ x) ∨
          ∀ x, χ (FundamentalGroup.mapOfEq (h : C(M, M)) hhp x) = (χ x)⁻¹ := by
  obtain ⟨χ, hχ, ⟨l, -, hl⟩, huniq⟩ := γ.exists_loop_character o hγ isOpen_univ (subset_univ _)
    (by rwa [← compl_eq_univ_sdiff]) (show p ∈ univ \ γ.range from ⟨trivial, hp⟩)
  refine ⟨χ, fun k => ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) ^ k.toAdd, by
    rw [map_zpow, hl, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩, ?_⟩
  have hmap : ∀ (g : M ≃ₜ M) (hgp : g p = p), g '' γ.range = γ.range →
      ∃ k : ℤ, ∀ x, χ (FundamentalGroup.mapOfEq (g : C(M, M)) hgp x) = χ x ^ k :=
    fun g hgp hg => by
    refine huniq (χ.comp (FundamentalGroup.mapOfEq (g : C(M, M)) hgp)) fun q hq => ?_
    show χ (FundamentalGroup.mapOfEq _ hgp _) = 1
    rw [FundamentalGroup.mapOfEq_apply]
    refine hχ ((q.map g.continuous).cast hgp.symm hgp.symm) (range_subset_iff.2 fun t ht => ?_)
    have ht' : g (q t) ∈ g '' γ.range := by
      rw [hg]
      exact ht
    exact hq (mem_range_self t) (g.injective.mem_set_image.1 ht')
  intro h hhp hc
  have hhp' : h.symm p = p := h.injective (by rw [h.apply_symm_apply, hhp])
  obtain ⟨k, hk⟩ := hmap h hhp hc
  obtain ⟨k', hk'⟩ := hmap h.symm hhp' (by
    conv_lhs => rw [← hc]
    exact h.toEquiv.symm_image_image γ.range)
  have hinv : ∀ x, FundamentalGroup.mapOfEq (h : C(M, M)) hhp
      (FundamentalGroup.mapOfEq (h.symm : C(M, M)) hhp' x) = x := fun x => by
    induction x using Path.Homotopic.Quotient.ind with | mk q => ?_
    simp only [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => h.apply_symm_apply (q t)))
  have h1 : Multiplicative.ofAdd (1 : ℤ) = Multiplicative.ofAdd (k' * k) := by
    conv_lhs => rw [← hl, ← hinv (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))]
    rw [hk, hk', hl, ← ofAdd_zsmul, ← ofAdd_zsmul]
    simp [mul_comm]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm k' k ▸
    (Multiplicative.ofAdd.injective h1).symm) with rfl | rfl
  · exact .inl fun x => by rw [hk, zpow_one]
  · exact .inr fun x => by rw [hk, zpow_neg_one]

end SimpleClosedCurve

end Canon

end
