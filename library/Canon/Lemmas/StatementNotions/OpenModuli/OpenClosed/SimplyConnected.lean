/-
The cohomology of simply connected surfaces and of their disjoint unions.
-/
import Canon.Lemmas.RiemannSurface.CayleyDisc
import Canon.Lemmas.StatementNotions.OpenModuli.FreeSurface
import Canon.Lemmas.StatementNotions.OpenModuli.HalfPlaneDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Exchange
import Canon.Lemmas.StatementNotions.OpenModuli.UnionExists

/-!
# The cohomology of simply connected surfaces

Two equal surfaces without open boundaries have an automorphism that exchanges them.

## Main statements

* `StatementNotions.OpenModuli.OpenClosedFamily.finrank_cohomology_of_simplyConnected`
* `StatementNotions.OpenModuli.exists_exchange`: the exchange of two equal simply connected surfaces
  has the determinant `-1` on cohomology.
-/

open AlgebraicTopology ChainFactorization DetCohomology Function Module Set Topology

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section TwoPieces

variable {H S : Type} [TopologicalSpace H] [TopologicalSpace S] [SimplyConnectedSpace H]

/-- A space that consists of disjoint simply connected open pieces has no cohomology in
degree `1`. -/
theorem subsingleton_cohomology_one {K : Type*} {a : K → C(H, S)} (ha : ∀ k, IsOpenEmbedding (a k))
    (hne : ∀ k l, k ≠ l → ∀ p q, a k p ≠ a l q) (hS : ∀ x, ∃ k z, a k z = x) :
    Subsingleton (relativeCohomology ℤ S ℤ ∅ 1) := by
  have : Subsingleton (relCocycles (∅ : Set S) ⧸ LinearMap.range (relCoboundary ∅)) :=
    Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 fun c => by
      obtain ⟨e, -, he⟩ := c.2.exists_primitive_iUnion ha hne (Classical.arbitrary _)
      exact ⟨⟨e, fun _ h => h.elim⟩, Subtype.ext (funext fun x => funext fun y => funext fun p =>
        (he p fun t => hS (p t)).symm)⟩)
  exact (relH1Equiv _).toEquiv.subsingleton

/-- The cohomology in degree `0` of a space that consists of disjoint connected open pieces consists
of one number for each piece. -/
theorem exists_zeroEquiv {K : Type*} {a : K → C(H, S)} (ha : ∀ k, IsOpenEmbedding (a k))
    (hne : ∀ k l, k ≠ l → ∀ p q, a k p ≠ a l q) (hS : ∀ x, ∃ k z, a k z = x) :
    ∃ e : relativeCohomology ℤ S ℤ ∅ 0 ≃ₗ[ℤ] (K → ℤ),
      ∀ c k u, e c k = (relH0Equiv ∅ c).1.1 (a k u) := by
  have key : ∀ (c : relativeCohomology ℤ S ℤ ∅ 0) k u v,
      (relH0Equiv ∅ c).1.1 (a k u) = (relH0Equiv ∅ c).1.1 (a k v) := fun c k u v =>
    eq_of_relCoboundary_eq_zero (relH0Equiv ∅ c).2
      ((PathConnectedSpace.somePath v u).map (a k).continuous)
  let u₀ : H := Classical.arbitrary H
  let E : relativeCohomology ℤ S ℤ ∅ 0 →ₗ[ℤ] (K → ℤ) :=
    { toFun := fun c k => (relH0Equiv ∅ c).1.1 (a k u₀)
      map_add' := fun c c' => by rw [map_add]; rfl
      map_smul' := fun r c => by rw [map_smul]; rfl }
  choose k z hk using hS
  have hR : ∀ {x y}, Joined x y → k x = k y := fun {x y} h => by
    obtain ⟨v, hv⟩ := mem_of_joined (R := fun k => range (a k)) (fun k => (ha k).isOpen_range)
      (fun k l hkl => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => hne k l hkl p q (hp.trans hq.symm))
      (fun x => ⟨k x, z x, hk x⟩) h (k := k x) ⟨z x, hk x⟩
    exact by_contra fun hxy => hne _ _ hxy v (z y) (hv.trans (hk y).symm)
  refine ⟨.ofBijective E ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun v => ?_⟩,
    fun c k u => key c k u₀ u⟩
  · refine (relH0Equiv ∅).map_eq_zero_iff.1 (Subtype.ext (Subtype.ext (funext fun x => ?_)))
    have := congrFun hc (k x)
    exact (congrArg _ (hk x).symm).trans ((key c _ _ u₀).trans this)
  · let m : LinearMap.ker (relCoboundary (∅ : Set S)) := ⟨⟨fun x => v (k x), fun _ h => h.elim⟩,
      Subtype.ext (funext fun x => funext fun y => funext fun p =>
        sub_eq_zero.2 (congrArg v (hR ⟨p⟩).symm))⟩
    refine ⟨(relH0Equiv ∅).symm m, funext fun l => ?_⟩
    have hl : k (a l u₀) = l := by_contra fun h => hne _ _ h _ _ (hk (a l u₀))
    exact (congrArg (fun c : LinearMap.ker (relCoboundary (∅ : Set S)) => c.1.1 (a l u₀))
      ((relH0Equiv ∅).apply_symm_apply m)).trans (congrArg v hl)

/-- The cohomology of a simply connected space in the degrees `0` and `1`. -/
theorem finrank_zero_of_simplyConnected (S : Type) [TopologicalSpace S]
    [SimplyConnectedSpace S] : finrank ℤ (relativeCohomology ℤ S ℤ ∅ 0) = 1 ∧
      Subsingleton (relativeCohomology ℤ S ℤ ∅ 1) := by
  have ha : ∀ _ : Unit, IsOpenEmbedding (ContinuousMap.id S) := fun _ => .id
  have hne : ∀ k l : Unit, k ≠ l → ∀ p q : S, ContinuousMap.id S p ≠ ContinuousMap.id S q :=
    fun k l h => (h rfl).elim
  exact ⟨(exists_zeroEquiv ha hne fun x => ⟨(), x, rfl⟩).elim fun e _ =>
    e.finrank_eq.trans (by simp), subsingleton_cohomology_one ha hne fun x => ⟨(), x, rfl⟩⟩

end TwoPieces

variable {L : Type u} {n : ℕ}

/-- The cohomology of a family of simply connected surfaces. -/
theorem OpenClosedFamily.finrank_cohomology_of_simplyConnected {α β : OpenClosedBoundary L}
    (X : OpenClosedFamily α β n) [SimplyConnectedSpace X.carrier] :
    finrank ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 0) = 1 ∧
      finrank ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 1) = 0 := by
  have : SimplyConnectedSpace (ExtendedSimplex n × X.carrier) := SimplyConnectedSpace.prod
  obtain ⟨h, h'⟩ := finrank_zero_of_simplyConnected (ExtendedSimplex n × X.carrier)
  exact ⟨h, finrank_zero_of_subsingleton⟩

/-- The closed unit disc is a surface without open and closed boundaries. -/
theorem exists_isExceptional (L : Type u) [Nonempty L] (n : ℕ) :
    ∃ D : SurfaceFamily (noBoundary L) (noBoundary L) n,
      SimplyConnectedSpace D.carrier ∧ ∀ p : D.carrier, IsExceptional p := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hd : SimplyConnectedSpace Canon.Models.CayleyDisc.Surface :=
    inferInstanceAs (SimplyConnectedSpace (Metric.closedBall (0 : ℂ) 1))
  have h (x : Canon.Models.CayleyDisc.Surface) : connectedComponent x = univ :=
    PreconnectedSpace.connectedComponent_eq_univ x
  refine ⟨freeSurface Canon.Models.CayleyDisc.Surface (fun x => ?_)
    (fun _ => Classical.arbitrary L) (IsLocallyConstant.const _) n, hd, fun p =>
      .inl ⟨(Homeomorph.setCongr (h p)).trans (Homeomorph.Set.univ _)⟩⟩
  rw [h, univ_inter]
  exact ⟨Canon.Models.CayleyDisc.pole true, (Canon.Models.CayleyDisc.mem_boundary_iff _).2
    (Canon.Models.CayleyDisc.norm_centre true)⟩

/-- There is a simply connected surface without open and closed boundaries. -/
theorem exists_disc (L : Type u) [Nonempty L] (n : ℕ) :
    ∃ D : SurfaceFamily (noBoundary L) (noBoundary L) n, SimplyConnectedSpace D.carrier :=
  (exists_isExceptional L n).imp fun _ h => h.1

/-- The thinnest strip is simply connected. -/
theorem simplyConnectedSpace_strip (s t : L) (n : ℕ) :
    SimplyConnectedSpace (strip s t 1 le_rfl n).carrier := by
  have h : (HalfDiscs.concentric 1 le_rfl).region = halfAnnulus := TopologicalSpace.Opens.ext
    (Set.ext fun x => by
      show ‖x.1‖ < 8 * 1 ∧ (∀ _ : Fin 1, 1 < ‖x.1 - realPoint 0‖) ↔ 1 < ‖x.1‖ ∧ ‖x.1‖ < 8
      rw [show realPoint 0 = 0 by ext i; fin_cases i <;> simp [realPoint], sub_zero]
      simp [and_comm])
  show SimplyConnectedSpace (HalfDiscs.concentric 1 le_rfl).region
  rw [h]
  infer_instance

/-- The type of the boundary of two surfaces without open and closed boundaries. -/
abbrev noBoundaries (L : Type u) : OpenBoundary L := ⟨(noBoundary L).union (noBoundary L), rfl⟩

/-- The exchange of two equal simply connected surfaces. -/
theorem exists_exchange (D : SurfaceFamily (noBoundary L) (noBoundary L) n)
    [SimplyConnectedSpace D.carrier] :
    ∃ (X : OpenClosedFamily (noBoundaries L).1 (noBoundaries L).1 n)
      (φ : ExtendedSimplex n → X.carrier → X.carrier) (h : X.IsIso X φ),
      LinearMap.det (relativeCohomology.map ℤ ℤ 0 (totalMap h.isEmbeddingFamily)
        (mapsTo_empty _ ∅)) = -1 ∧
      finrank ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 0) = 2 ∧
      Subsingleton (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 1) := by
  obtain ⟨Z, i, j, h⟩ := D.exists_isUnion D
  have h' : SurfaceFamily.IsUnion D D Z j i := .of_collars h.right h.left
    (fun b z => (h.mem_range b z).symm) (fun b x y e => h.ne b y x e.symm) (fun k => k.elim0)
    (fun k => k.elim0) (fun k => k.elim0) fun k => k.elim0
  obtain ⟨χ, hχ, h₁, h₂⟩ := h.exists_isIso h' (.refl D) (.refl D)
  let Y := Z.toOpenClosed (α := noBoundaries L) (β := noBoundaries L)
  have hχ' : Y.IsIso Y χ := OpenClosedFamily.isIso_toOpen_iff.1 hχ
  have : SimplyConnectedSpace (ExtendedSimplex n × D.carrier) := SimplyConnectedSpace.prod
  let a : Bool → C(ExtendedSimplex n × D.carrier, ExtendedSimplex n × Z.carrier) := fun k =>
    cond k (totalMap h.left.1.isEmbeddingFamily) (totalMap h.right.1.isEmbeddingFamily)
  have ha : ∀ k, IsOpenEmbedding (a k)
    | true => isOpenEmbedding_totalMap h.left.1.isEmbeddingFamily
    | false => isOpenEmbedding_totalMap h.right.1.isEmbeddingFamily
  have hne : ∀ k l, k ≠ l → ∀ p q, a k p ≠ a l q := by
    have key : ∀ p q, a true p ≠ a false q := fun p q e => h.ne p.1 p.2 q.2
      ((congrArg Prod.snd e).trans (congrArg (j · q.2) (congrArg Prod.fst e).symm))
    rintro (_ | _) (_ | _) hkl p q
    exacts [(hkl rfl).elim, (key q p).symm, key p q, (hkl rfl).elim]
  have hS : ∀ x, ∃ k z, a k z = x := fun x => (h.mem_range x.1 x.2).elim
    (fun ⟨z, hz⟩ => ⟨true, (x.1, z), Prod.ext rfl hz⟩)
    fun ⟨z, hz⟩ => ⟨false, (x.1, z), Prod.ext rfl hz⟩
  refine ⟨Y, _, hχ', ?_, (exists_zeroEquiv ha hne hS).elim fun e _ =>
    e.finrank_eq.trans (by simp), subsingleton_cohomology_one ha hne hS⟩
  let u : ExtendedSimplex n × D.carrier := Classical.arbitrary _
  have hf : ∀ k, totalMap hχ'.isEmbeddingFamily (a k u) = a (!k) u
    | true => Prod.ext rfl (h₁ u.1 u.2)
    | false => Prod.ext rfl (h₂ u.1 u.2)
  refine det_map_eq_neg_one _ (p := a true u) (q := a false u) (fun hj => ?_) (fun x => ?_)
    (hf true ▸ .refl _) (hf false ▸ .refl _)
  · obtain ⟨v, hv⟩ := mem_of_joined (R := fun k => range (a k)) (fun k => (ha k).isOpen_range)
      (fun k l hkl => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
        hne k l hkl p q (hp.trans hq.symm)) hS hj (k := true) ⟨u, rfl⟩
    exact hne true false (by decide) v u hv
  · obtain ⟨k, v, rfl⟩ := hS x
    have hk : Joined (a k u) (a k v) := ⟨(PathConnectedSpace.somePath u v).map (a k).continuous⟩
    cases k
    exacts [.inr hk, .inl hk]

end StatementNotions.OpenModuli

end
