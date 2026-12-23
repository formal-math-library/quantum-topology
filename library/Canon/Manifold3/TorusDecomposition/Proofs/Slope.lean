/-
Slopes of annuli in pieces with a normal cyclic subgroup, and pieces that are virtually boundary.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Manifold3.TorusDecomposition.Proofs.Slopes
import Canon.Manifold3.TorusDecomposition.Proofs.ProductPiece
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Other.Proofs.Manifold.FirstHomology
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Distinct

/-!
# Slopes of annuli and pieces that are virtually boundary

Let a power of a class `h` of infinite order lie in the boundary groups at both rims of an
essential annulus, moved along its spanning arc.  The core and that power are classes of one
boundary torus moved along one arc, so either they have a relation or that torus has a group of
finite index.  A piece of the second kind has a connected boundary or is the product of the torus
with the interval.

## Main results

* `NormalSurfaces.TorusUniqueness.commensurable_or_isVirtuallyBoundary`
* `NormalSurfaces.TorusUniqueness.IsVirtuallyBoundary.product_or_connected`

This file contains auxiliary lemmas only.
-/

open Set Function Topology Canon
open Path.Homotopic (Quotient)
open scoped unitInterval

noncomputable section

namespace NormalSurfaces.TorusUniqueness

/-- The fundamental group of the torus is free abelian of rank two. -/
theorem nonempty_mulEquiv_torus (z : Circle × Circle) :
    Nonempty (FundamentalGroup (Circle × Circle) z ≃* Multiplicative (ℤ × ℤ)) := by
  let f₁ : C(Circle × Circle, Circle) := ⟨Prod.fst, continuous_fst⟩
  let f₂ : C(Circle × Circle, Circle) := ⟨Prod.snd, continuous_snd⟩
  let φ := (FundamentalGroup.map f₁ z).prod (FundamentalGroup.map f₂ z)
  have hφ : Bijective φ := by
    refine ⟨fun γ δ h => ?_, fun p => ⟨Path.Homotopic.prod p.1 p.2, ?_⟩⟩
    · rw [← Path.Homotopic.prod_projLeft_projRight γ, ← Path.Homotopic.prod_projLeft_projRight δ]
      exact congrArg₂ Path.Homotopic.prod (congrArg Prod.fst h) (congrArg Prod.snd h)
    · exact Prod.ext (Path.Homotopic.projLeft_prod _ _) (Path.Homotopic.projRight_prod _ _)
  exact ⟨((MulEquiv.ofBijective φ hφ).trans
    ((Circle.fundamentalGroupEquiv z.1).prodCongr (Circle.fundamentalGroupEquiv z.2))).trans
      (MulEquiv.prodMultiplicative ℤ ℤ).symm⟩

/-- Round an annulus the loop at one rim and the loop at the other differ by the spanning arc. -/
theorem map_curveClass_trans_arc {X : Type*} [TopologicalSpace X] (a : C(Circle × I, X))
    (arc : Path (a (1, 0)) (a (1, 1))) (harc : ∀ t, arc t = a (1, t)) :
    Path.Homotopic.Quotient.trans
        (curveClass (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))))
        (.mk arc) =
      Path.Homotopic.Quotient.trans (.mk arc)
        (curveClass (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 1)))) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let seg : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  let L : ∀ s : I, Path ((1 : Circle), s) (1, s) := fun s => circlePath.prod (Path.refl s)
  let γ : Path ((1 : Circle), (0 : I)) (1, 1) := (Path.refl 1).prod seg
  have hsq : (Path.Homotopic.Quotient.mk (L 0)).trans (.mk γ) =
      (Path.Homotopic.Quotient.mk γ).trans (.mk (L 1)) := by
    rw [← Path.Homotopic.prod_projLeft_projRight ((Path.Homotopic.Quotient.mk (L 0)).trans _),
      ← Path.Homotopic.prod_projLeft_projRight ((Path.Homotopic.Quotient.mk γ).trans _)]
    refine congrArg₂ Path.Homotopic.prod ?_ (Subsingleton.elim _ _)
    show Path.Homotopic.Quotient.map _ ⟨Prod.fst, continuous_fst⟩ =
      Path.Homotopic.Quotient.map _ ⟨Prod.fst, continuous_fst⟩
    rw [quotient_map_trans, quotient_map_trans]
    have h₁ : ∀ s, (Path.Homotopic.Quotient.mk (L s)).map ⟨Prod.fst, continuous_fst⟩ =
        Path.Homotopic.Quotient.mk circlePath := fun s => rfl
    have h₂ : (Path.Homotopic.Quotient.mk γ).map ⟨Prod.fst, continuous_fst⟩ =
        Path.Homotopic.Quotient.refl (1 : Circle) := rfl
    rw [h₁, h₁, h₂]
    exact (Path.Homotopic.Quotient.trans_refl _).trans (Path.Homotopic.Quotient.refl_trans _).symm
  have h := congrArg (fun q => Path.Homotopic.Quotient.map q a) hsq
  simp only [quotient_map_trans] at h
  have hγ : (Path.Homotopic.Quotient.mk γ).map a = Path.Homotopic.Quotient.mk arc :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (harc t).symm))
  rwa [hγ] at h

/-- A class moved along a path, read round the path. -/
theorem trans_eq_trans_of_conj {X : Type*} [TopologicalSpace X] {x y : X} (l : Path x y)
    {g : FundamentalGroup X x} {g' : FundamentalGroup X y}
    (h : FundamentalGroup.fundamentalGroupMulEquivOfPath l g = g') :
    Path.Homotopic.Quotient.trans g (.mk l) = Path.Homotopic.Quotient.trans (.mk l) g' := by
  subst h
  show _ = (Path.Homotopic.Quotient.mk l).trans ((Path.Homotopic.Quotient.mk l).symm.trans
    (Path.Homotopic.Quotient.trans g (.mk l)))
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk l),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- An injective homomorphism between free abelian groups of rank two has an image of finite
index. -/
theorem finiteIndex_range_of_injective {G H : Type*} [Group G] [Group H]
    (f : G ≃* Multiplicative (ℤ × ℤ)) (g : H ≃* Multiplicative (ℤ × ℤ)) {ψ : H →* G}
    (hψ : Injective ψ) : ψ.range.FiniteIndex := by
  have := TorusFamily.finiteIndex_closure_pair f (u := ψ (g.symm (.ofAdd (1, 0))))
    (v := ψ (g.symm (.ofAdd (0, 1)))) fun m n h => by
      have h' : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ m *
          Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ n = 1 := g.symm.injective (hψ (by
        rw [map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow, h, map_one, map_one]))
      simpa [← ofAdd_zsmul, ← ofAdd_add, Prod.ext_iff] using h'
  refine Subgroup.finiteIndex_of_le (H := Subgroup.closure
    {ψ (g.symm (.ofAdd (1, 0))), ψ (g.symm (.ofAdd (0, 1)))}) ((Subgroup.closure_le _).2 ?_)
  rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩

variable {X : Type} [TopologicalSpace X]

/-- A component of the boundary of a piece has a free abelian group of rank two. -/
theorem IsToralPiece.nonempty_mulEquiv (hX : IsToralPiece X) (c : manifoldBoundary 3 X) :
    Nonempty (FundamentalGroup (manifoldBoundary 3 X) c ≃* Multiplicative (ℤ × ℤ)) := by
  obtain ⟨e⟩ := hX.nonempty_torus c c.2
  let S : Set (manifoldBoundary 3 X) := connectedComponent c
  let e' : S ≃ₜ Circle × Circle :=
    ((IsEmbedding.subtypeVal.homeomorphImage S).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image c.2).symm)).trans e
  obtain ⟨f⟩ := nonempty_mulEquiv_torus (e' ⟨c, mem_connectedComponent⟩)
  exact ⟨((MulEquiv.ofBijective _ (bijective_map_val_of_connectedComponent_subset
    mem_connectedComponent (subset_refl S))).symm.trans
      (MulEquiv.ofBijective _ (bijective_fundamentalGroup_map_homeomorph e'
        ⟨c, mem_connectedComponent⟩))).trans f⟩

/-- If a power of `h` lies in the boundary groups at both rims of an essential annulus, moved
along the spanning arc, then the piece is virtually boundary or `h` and the core of the annulus
have common powers. -/
theorem commensurable_or_isVirtuallyBoundary (hX : IsToralPiece X) (a : C(Circle × I, X))
    (ha : IsEssentialAnnulus a) (h : FundamentalGroup X (a (1, 0))) (hinf : ¬ IsOfFinOrder h)
    (h0 : ∃ n : ℤ, n ≠ 0 ∧ h ^ n ∈ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X))
        ⟨a (1, 0), (ha.mem_boundary_iff _).2 (.inl rfl)⟩).range)
    (h1 : ∃ n : ℤ, n ≠ 0 ∧ FundamentalGroup.fundamentalGroupMulEquivOfPath
      ({ toFun := fun t => a (1, t)
         continuous_toFun := a.continuous.comp (continuous_const.prodMk continuous_id)
         source' := rfl
         target' := rfl } : Path (a (1, 0)) (a (1, 1))) (h ^ n) ∈ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X))
        ⟨a (1, 1), (ha.mem_boundary_iff _).2 (.inr rfl)⟩).range) :
    IsVirtuallyBoundary X ∨ ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧
      (curveClass (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) :
        FundamentalGroup X (a (1, 0))) ^ m = h ^ n := by
  have := hX.compactSpace
  have := hX.connectedSpace
  let ι : C(manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let x₀ : manifoldBoundary 3 X := ⟨a (1, 0), (ha.mem_boundary_iff _).2 (.inl rfl)⟩
  let x₁ : manifoldBoundary 3 X := ⟨a (1, 1), (ha.mem_boundary_iff _).2 (.inr rfl)⟩
  let arc : Path (a (1, 0)) (a (1, 1)) :=
    { toFun := fun t => a (1, t)
      continuous_toFun := a.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := rfl }
  obtain ⟨n₀, hn₀, β₀, hβ₀⟩ := h0
  obtain ⟨n₁, hn₁, β₁, hβ₁⟩ := h1
  let Ψ : FundamentalGroup X (a (1, 0)) ≃* FundamentalGroup X (a (1, 1)) :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath arc
  let u₀ : FundamentalGroup X (a (1, 0)) :=
    curveClass (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0)))
  let f : I → (s : I) → (s = 0 ∨ s = 1) → C(Circle, manifoldBoundary 3 X) := fun _ s hs =>
    ⟨fun z => ⟨a (z, s), (ha.mem_boundary_iff _).2 hs⟩,
      (a.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let w₀ : FundamentalGroup (manifoldBoundary 3 X) x₀ := curveClass (f 0 0 (.inl rfl))
  let w₁ : FundamentalGroup (manifoldBoundary 3 X) x₁ := curveClass (f 1 1 (.inr rfl))
  have hw₀ : FundamentalGroup.map ι x₀ w₀ = u₀ :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  have hu : Ψ u₀ = FundamentalGroup.map ι x₁ w₁ := by
    have hw₁ : FundamentalGroup.map ι x₁ w₁ =
        (curveClass (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 1))) :
          FundamentalGroup X (a (1, 1))) := congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
    rw [hw₁]
    show Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.symm (.mk arc))
      (Path.Homotopic.Quotient.trans u₀ (.mk arc)) = _
    refine (congrArg (Path.Homotopic.Quotient.trans _)
      (map_curveClass_trans_arc a arc fun t => rfl)).trans ?_
    exact (Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans ((congrArg
      (fun q => Path.Homotopic.Quotient.trans q _) (Path.Homotopic.Quotient.symm_trans _)).trans
        (Path.Homotopic.Quotient.refl_trans _))
  have hv : Ψ (h ^ (n₀ * n₁)) = FundamentalGroup.map ι x₁ (β₁ ^ n₀) := by
    rw [mul_comm, zpow_mul, map_zpow Ψ (h ^ n₁) n₀, map_zpow (FundamentalGroup.map ι x₁) β₁ n₀]
    exact congrArg (· ^ n₀) hβ₁.symm
  by_cases hind : ∀ p q : ℤ, w₁ ^ p * (β₁ ^ n₀) ^ q = 1 → p = 0 ∧ q = 0
  · obtain ⟨e⟩ := hX.nonempty_mulEquiv x₁
    refine .inl ⟨x₀, (TorusFamily.finiteIndex_range_of_two_slopes hX.isOrientableManifold.1
      (hX.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hX.isOrientableManifold
        hX.boundary_nonempty) IsEmbedding.subtypeVal Subtype.range_val (ι := ι) (a := x₀)
      (c := x₁) (hX.isPi1Injective x₀) (.mk arc) (fun η hη => ?_) e hind ⟨w₀, ?_⟩
      ⟨β₀ ^ n₁, ?_⟩).1⟩
    · induction η using Path.Homotopic.Quotient.ind with | mk l => ?_
      exact ha.not_homotopic_boundary (l.map ι.continuous) (fun t => (l t).2)
        (Path.Homotopic.Quotient.exact hη)
    · show Path.Homotopic.Quotient.trans (FundamentalGroup.map ι x₀ w₀) _ =
        Path.Homotopic.Quotient.trans _ (FundamentalGroup.map ι x₁ w₁)
      exact hw₀ ▸ trans_eq_trans_of_conj arc hu
    · show Path.Homotopic.Quotient.trans (FundamentalGroup.map ι x₀ (β₀ ^ n₁)) _ =
        Path.Homotopic.Quotient.trans _ (FundamentalGroup.map ι x₁ (β₁ ^ n₀))
      rw [map_zpow, show FundamentalGroup.map ι x₀ β₀ = h ^ n₀ from hβ₀, ← zpow_mul]
      exact trans_eq_trans_of_conj arc hv
  · push Not at hind
    obtain ⟨p, q, hpq, hne⟩ := hind
    have hrel : u₀ ^ p * h ^ (n₀ * n₁ * q) = 1 := Ψ.injective (by
      rw [map_mul, map_zpow, hu, zpow_mul, map_zpow, hv, ← map_zpow, ← map_zpow, ← map_mul, hpq,
        map_one, map_one])
    have hcore : ∀ k : ℤ, u₀ ^ k = 1 → k = 0 := fun k hk => by
      have h' : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circlePath)) ^ k = 1 :=
        ha.core_injective 1 ((map_zpow _ _ k).trans (hk.trans (map_one _).symm))
      have h'' := congrArg (Circle.fundamentalGroupEquiv 1) h'
      rw [map_zpow, map_one, show Circle.fundamentalGroupEquiv 1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circlePath)) =
          Multiplicative.ofAdd 1 from Circle.fundamentalGroupEquiv_circleClass_id] at h''
      simpa [← ofAdd_zsmul] using h''
    refine .inr ⟨p, -(n₀ * n₁ * q), fun hp => ?_, fun hq => ?_, ?_⟩
    · refine hne hp ?_
      rw [hp, zpow_zero, one_mul] at hrel
      by_contra hq
      exact hinf (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, mul_ne_zero (mul_ne_zero hn₀ hn₁) hq, hrel⟩)
    · have hq' : q = 0 := by simpa [hn₀, hn₁] using hq
      rw [hq', mul_zero, zpow_zero, mul_one] at hrel
      exact hne (hcore p hrel) hq'
    · rw [zpow_neg]
      exact eq_inv_of_mul_eq_one_left hrel

/-- A piece that is virtually boundary has a connected boundary or is the product of the torus
with the interval. -/
theorem IsVirtuallyBoundary.product_or_connected (hX : IsToralPiece X)
    (h : IsVirtuallyBoundary X) :
    IsConnected (manifoldBoundary 3 X) ∨ Nonempty (X ≃ₜ (Circle × Circle) × I) := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let ι : C(manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨x, hx⟩ := h
  by_cases hc : ∀ z, z ∈ connectedComponent x
  · refine .inl ?_
    rw [← Subtype.range_val (s := manifoldBoundary 3 X), ← image_univ,
      ← (eq_univ_iff_forall.2 hc)]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  obtain ⟨c, hc⟩ := not_forall.1 hc
  refine .inr ?_
  let l : Path (x : X) c := PathConnectedSpace.somePath _ _
  let Φ : FundamentalGroup X (ι x) ≃* FundamentalGroup X (ι c) :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath l
  have hne : ∀ η : Quotient x c, η.map ι ≠ .mk l := fun η _ => by
    induction η using Path.Homotopic.Quotient.ind with | mk r => ?_
    exact hc ((isPreconnected_range r.continuous).subset_connectedComponent r.source_mem_range
      r.target_mem_range)
  have hconj : ∀ α β, Φ (FundamentalGroup.map ι x α) = FundamentalGroup.map ι c β →
      (Path.Homotopic.Quotient.map α ι).trans (.mk l) =
        (Path.Homotopic.Quotient.mk l).trans (Path.Homotopic.Quotient.map β ι) := fun α β hαβ =>
    trans_eq_trans_of_conj l hαβ
  have : ((FundamentalGroup.map ι x).range.map Φ.toMonoidHom).FiniteIndex :=
    ⟨by rw [show ((FundamentalGroup.map ι x).range.map Φ.toMonoidHom).index = _ from
        Subgroup.index_map_equiv _ Φ]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  let K := ((FundamentalGroup.map ι x).range.map Φ.toMonoidHom).comap (FundamentalGroup.map ι c)
  have : K.FiniteIndex :=
    ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have hfin := TorusFamily.finiteIndex_range_of_commensurable_boundary_groups
    hX.isOrientableManifold.1
    (hX.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hX.isOrientableManifold
      hX.boundary_nonempty) IsEmbedding.subtypeVal Subtype.range_val (ι := ι) (hX.isPi1Injective x)
    (.mk l) hne K fun β hβ => by
      obtain ⟨_, ⟨α, rfl⟩, hα⟩ := hβ
      exact ⟨α, hconj α β hα⟩
  obtain ⟨htop, -⟩ := hfin.2 hc
  obtain ⟨e⟩ := hX.nonempty_torus x x.2
  let e' : connectedComponent x ≃ₜ Circle × Circle :=
    ((IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x)).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image x.2).symm)).trans e
  have hns : IsEmpty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun s => isEmpty_sphere_homeomorph_torus.false (e'.symm.trans s)⟩
  -- the group of the other torus has finite index as well, so it is everything
  let eX : FundamentalGroup (manifoldBoundary 3 X) x ≃* FundamentalGroup X (ι x) :=
    MulEquiv.ofBijective (FundamentalGroup.map ι x)
      ⟨hX.isPi1Injective x, MonoidHom.range_eq_top.1 htop⟩
  let ψ : FundamentalGroup (manifoldBoundary 3 X) c →*
      FundamentalGroup (manifoldBoundary 3 X) x :=
    (eX.symm.toMonoidHom.comp Φ.symm.toMonoidHom).comp (FundamentalGroup.map ι c)
  have hψ : ∀ β, Φ (FundamentalGroup.map ι x (ψ β)) = FundamentalGroup.map ι c β := fun β =>
    (congrArg Φ (eX.apply_symm_apply (Φ.symm (FundamentalGroup.map ι c β)))).trans
      (Φ.apply_symm_apply _)
  have : ψ.range.FiniteIndex := by
    obtain ⟨f⟩ := hX.nonempty_mulEquiv x
    obtain ⟨g⟩ := hX.nonempty_mulEquiv c
    exact finiteIndex_range_of_injective f g
      (eX.symm.injective.comp (Φ.symm.injective.comp (hX.isPi1Injective c)))
  have hfin' := TorusFamily.finiteIndex_range_of_commensurable_boundary_groups
    hX.isOrientableManifold.1
    (hX.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hX.isOrientableManifold
      hX.boundary_nonempty) IsEmbedding.subtypeVal Subtype.range_val (ι := ι)
    (hX.isPi1Injective c) (Path.Homotopic.Quotient.mk l).symm (fun η hη => by
      induction η using Path.Homotopic.Quotient.ind with | mk r => ?_
      exact hc ((isPreconnected_range r.continuous).subset_connectedComponent r.target_mem_range
        r.source_mem_range)) ψ.range fun α ⟨β, hβ⟩ => ⟨β, by
      have h := congrArg (fun q => ((Path.Homotopic.Quotient.mk l).symm.trans q).trans
        (Path.Homotopic.Quotient.mk l).symm) (hconj (ψ β) β (hψ β))
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl] at h
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk l).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at h
      rw [← hβ]
      exact h.symm⟩
  obtain ⟨htop', -⟩ := hfin'.2 fun h' => hc (connectedComponent_eq h' ▸ mem_connectedComponent)
  refine (TorusFamily.nonempty_homeomorph_prod_of_boundary_groups hX.isOrientableManifold
    hX.isIrreducible hX.isPi1Injective hns hc (.mk l) (fun β => ⟨ψ β, hconj _ β (hψ β)⟩)
      fun α => ?_).map fun g => g.trans (e'.prodCongr (Homeomorph.refl I))
  obtain ⟨β, hβ⟩ : Φ (FundamentalGroup.map ι x α) ∈ (FundamentalGroup.map ι c).range :=
    htop' ▸ Subgroup.mem_top _
  exact ⟨β, hconj α β hβ.symm⟩

end NormalSurfaces.TorusUniqueness

end
