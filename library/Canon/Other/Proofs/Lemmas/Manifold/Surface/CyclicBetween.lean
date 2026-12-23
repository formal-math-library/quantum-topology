import Canon.Other.Proofs.Lemmas.Manifold.Surface.CyclicLoop

/-!
# Between two bands of one class

On a connected oriented surface with cyclic fundamental group let the core of one essential band
be homotopic to a loop that goes out to the core of a second band, runs in it and comes back. Then
what lies between the two cores has compact closure: otherwise an arc across the first band could
join two far points without meeting the second core, and the circle map dual to it would turn once
along the first core and not at all along the other loop.

## Main results

* `Canon.IsAnnularBand.isCompact_closure_between`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff unitInterval Real

namespace Canon.IsAnnularBand

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [ConnectedSpace M]

/-- What lies between two cores of one class on a surface with cyclic fundamental group has
compact closure. -/
theorem isCompact_closure_between (o : ManifoldOrientation (𝓡 2) M) {e f : ℝ × ℝ → M}
    (he : IsAnnularBand (𝓡 2) e) (hf : IsAnnularBand (𝓡 2) f)
    (hdis : Disjoint (range e) (range f)) (hcyc : IsCyclic (FundamentalGroup M (e (0, 0))))
    (h1 : FundamentalGroup.fromPath (.mk he.coreLoop) ≠ 1) (ζ : Path (e (0, 0)) (f (0, 0)))
    (γ : Path (f (0, 0)) (f (0, 0))) (hγ : ∀ t, ∃ s, f (s, 0) = γ t)
    (hom : ((ζ.trans γ).trans ζ.symm).Homotopic he.coreLoop)
    (hfO : f (0, 0) ∈ closure (connectedComponentIn
      ((range fun t : ℝ => e (t, 0)) ∪ range fun t : ℝ => f (t, 0))ᶜ (e (0, 1)))) :
    IsCompact (closure (connectedComponentIn
      ((range fun t : ℝ => e (t, 0)) ∪ range fun t : ℝ => f (t, 0))ᶜ (e (0, 1)))) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  set W := ((range fun t : ℝ => e (t, 0)) ∪ range fun t : ℝ => f (t, 0))ᶜ
  set O := connectedComponentIn W (e (0, 1))
  have hcomm : ∀ a b : FundamentalGroup M (e (0, 0)), Commute a b := fun a b => by
    let _ := hcyc.commGroup
    exact mul_comm a b
  obtain ⟨θ, hsign, hneg, hzero⟩ := he.exists_sideFunction hcyc h1
  obtain ⟨hsign', hzero'⟩ := flip_sideFunction hneg hzero
  have hWo : IsOpen W := by
    refine (IsClosed.union ?_ ?_).isOpen_compl
    · rw [← he.range_coreLoop]; exact (isCompact_range he.coreLoop.continuous).isClosed
    · rw [← hf.range_coreLoop]; exact (isCompact_range hf.coreLoop.continuous).isClosed
  have hstart : e (0, 1) ∈ W := by
    rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · simpa using (he.injective_mod _ _ ht).1
    · exact disjoint_left.1 hdis (mem_range_self (0, 1)) ⟨_, ht⟩
  -- the region and the second core are on the positive side
  have hside : ∀ {S : Set M}, IsPreconnected S → (∀ x ∈ S, θ x ≠ 0) →
      ∀ x ∈ S, 0 ≤ θ x → ∀ y ∈ S, 0 < θ y := by
    intro S hS h0 x hx hxθ y hy
    refine lt_of_not_ge fun hyθ => ?_
    obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hy hx θ.continuous.continuousOn ⟨hyθ, hxθ⟩
    exact h0 z hz hz0
  have hOpos : ∀ x ∈ O, 0 < θ x := hside isPreconnected_connectedComponentIn
    (fun x hx h0 => connectedComponentIn_subset W _ hx (.inl ((hzero x).1 h0)))
    _ (mem_connectedComponentIn hstart) ((hsign _).2 one_pos).le
  have hfpos : ∀ s, 0 < θ (f (s, 0)) := fun s => hside
    (S := range fun t : ℝ => f (t, 0))
    (isPreconnected_range (hf.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)))
    (by
      rintro _ ⟨t, rfl⟩ h0
      obtain ⟨u, hu⟩ := (hzero _).1 h0
      exact disjoint_left.1 hdis ⟨_, hu⟩ (mem_range_self (t, (0 : ℝ))))
    _ ⟨0, rfl⟩
    (closure_minimal (fun x hx => (hOpos x hx).le) (isClosed_le continuous_const θ.continuous) hfO)
    _ ⟨s, rfl⟩
  obtain ⟨H⟩ := hom
  set K := range H
  have hK : IsCompact K := isCompact_range H.continuous
  by_contra hnc
  obtain ⟨a, ha, haK⟩ : ∃ a ∈ O, a ∉ K := by
    by_contra! hsub
    exact hnc (hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed))
  obtain ⟨-, b, hb, hbK⟩ := he.exists_notMem o hcomm h1 θ hsign hneg hzero hK
  let U : Set M := {a, b}ᶜ
  obtain ⟨ψ, hψ, c, hψc⟩ := he.exists_circleMap_of_sides (A := O) (B := {x | 0 < (-θ) x})
    hWo.connectedComponentIn isPreconnected_connectedComponentIn
    (isOpen_lt continuous_const (-θ).continuous)
    (he.flip.isPreconnected_pos (-θ) hsign' fun y => (hzero' y).1)
    (disjoint_left.2 fun y h1 (h2 : 0 < (-θ) y) => by
      simp only [ContinuousMap.neg_apply] at h2
      linarith [hOpos y h1])
    (mem_connectedComponentIn hstart) ((hsign' (0, 1)).2 one_pos)
    (fun t => by
      rintro (h | h)
      · exact connectedComponentIn_subset W _ h (.inl ⟨t, rfl⟩)
      · simp [(hzero (e (t, 0))).2 ⟨t, rfl⟩] at h)
    ha (show 0 < (-θ) b from neg_pos.2 hb)
  have hKU : K ⊆ U := fun y hy hy' => by
    rcases hy' with rfl | rfl
    exacts [haK hy, hbK hy]
  have hH0 : ∀ t, ((ζ.trans γ).trans ζ.symm) t ∈ U := fun t => hKU ⟨(0, t), H.apply_zero t⟩
  have hmem : ∀ (y : M), y ∈ range ζ ∨ y ∈ range γ → y ∈ U := by
    intro y hy
    obtain ⟨t, rfl⟩ : y ∈ range ((ζ.trans γ).trans ζ.symm) := by
      rw [Path.trans_range, Path.trans_range]
      exact .inl hy
    exact hH0 t
  let z : U := ⟨e (0, 0), hmem _ (.inl ⟨0, ζ.source⟩)⟩
  let w : U := ⟨f (0, 0), hmem _ (.inl ⟨1, ζ.target⟩)⟩
  let ζU : Path z w := ⟨⟨fun t => ⟨ζ t, hmem _ (.inl ⟨t, rfl⟩)⟩, ζ.continuous.subtype_mk _⟩,
    Subtype.ext ζ.source, Subtype.ext ζ.target⟩
  let γU : Path w w := ⟨⟨fun t => ⟨γ t, hmem _ (.inr ⟨t, rfl⟩)⟩, γ.continuous.subtype_mk _⟩,
    Subtype.ext γ.source, Subtype.ext γ.target⟩
  let bU : Path z z := ⟨⟨fun t => ⟨he.coreLoop t, hKU ⟨(1, t), H.apply_one t⟩⟩,
    he.coreLoop.continuous.subtype_mk _⟩, Subtype.ext he.coreLoop.source,
    Subtype.ext he.coreLoop.target⟩
  have hhom : ((ζU.trans γU).trans ζU.symm).Homotopic bU := by
    have hval : ∀ t, (((ζU.trans γU).trans ζU.symm) t : M) = ((ζ.trans γ).trans ζ.symm) t := by
      intro t
      simp only [Path.trans_apply]
      split_ifs <;> rfl
    exact ⟨{
      toFun := fun s => ⟨H s, hKU (mem_range_self s)⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext ((H.apply_zero t).trans (hval t).symm)
      map_one_left := fun t => Subtype.ext (H.apply_one t)
      prop' := fun s t ht => Subtype.ext ((H.prop' s t ht).trans (hval t).symm) }⟩
  have hψb : ∀ t : I, ψ (bU t) = Circle.exp (2 * π * t) := fun t => hψ t _ rfl
  have hψz : ψ z = 1 := by rw [← bU.source, hψb]; simp
  have hγc : γU.map ψ.continuous = Path.refl (ψ w) := by
    refine Path.ext (funext fun t => ?_)
    have hout : ∀ s, f (s, 0) ∉ O ∪ {x | 0 < (-θ) x} := fun s => by
      rintro (h | h)
      · exact connectedComponentIn_subset W _ h (.inr ⟨s, rfl⟩)
      · have := hfpos s
        simp only [mem_ofPred_eq, ContinuousMap.neg_apply] at h
        linarith
    have hc : ∀ (x : U) (s : ℝ), f (s, 0) = (x : M) → ψ x = c := fun x s hs =>
      hψc x (hs ▸ hout s) (hs ▸ disjoint_right.1 hdis (mem_range_self _))
    obtain ⟨s, hs⟩ := hγ t
    show ψ (γU t) = ψ w
    rw [hc _ s hs, hc w 0 rfl]
  have h0 : (Path.Homotopic.Quotient.mk (bU.map ψ.continuous) : Path.Homotopic.Quotient (ψ z) (ψ z))
      = Path.Homotopic.Quotient.refl _ := by
    rw [← Path.Homotopic.Quotient.eq.2 (hhom.map ψ), Path.map_trans, Path.map_trans, hγc,
      ← Path.map_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
  have h2 : Circle.degreeEquiv (FundamentalGroup.mapOfEq ψ hψz
      (FundamentalGroup.fromPath (.mk bU))) = Multiplicative.ofAdd (1 : ℤ) := by
    rw [FundamentalGroup.mapOfEq_apply]
    exact Circle.degreeEquiv_of_lift (p := (bU.map ψ.continuous).cast hψz.symm hψz.symm)
      ⟨fun s => 2 * π * s, by fun_prop⟩ (fun s => (hψb s).symm) (by simp)
  have h3 : FundamentalGroup.mapOfEq ψ hψz (FundamentalGroup.fromPath (.mk bU)) = 1 := by
    rw [FundamentalGroup.mapOfEq_apply]
    show (Path.Homotopic.Quotient.mk (bU.map ψ.continuous)).cast _ _ = _
    have key : ∀ (q : Circle) (h : q = 1),
        (Path.Homotopic.Quotient.refl q).cast h.symm h.symm = Path.Homotopic.Quotient.refl 1 := by
      rintro _ rfl
      simp
    rw [h0]
    exact key _ hψz
  rw [h3, map_one] at h2
  exact absurd (congrArg Multiplicative.toAdd h2) (by simp)

end Canon.IsAnnularBand

end
