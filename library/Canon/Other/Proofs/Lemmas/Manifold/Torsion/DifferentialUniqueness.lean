import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Translation
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LocalDegree

/-!
# Uniqueness of the cellular differential

A combination of lifted cells that is, in the preimage of the skeleton, a boundary modulo the
preimage of the lower skeleton has coefficients zero: it is read at the centre of each lifted
cell.
-/

noncomputable section

namespace Canon

open Topology Metric Set

/-- A chain with integer coefficients, in the complex of `Canon.singularChains`. -/
def toIntChain {X : Type} [TopologicalSpace X] {n : ℕ} :
    (singularChainsOver ℤ X).X n →+ singularChains X n where
  toFun c := c
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem toIntChain_simplexChain {X : Type} [TopologicalSpace X] {n : ℕ} (σ : SingularSimplex X n) :
    toIntChain (simplexChain ℤ σ) = σ.toChain :=
  rfl

theorem toIntChain_d {X : Type} [TopologicalSpace X] {n : ℕ}
    (c : (singularChainsOver ℤ X).X (n + 1)) :
    toIntChain (((singularChainsOver ℤ X).d (n + 1) n).hom c)
      = singularBoundary X n (toIntChain c) :=
  rfl

theorem toIntChain_mem {X : Type} [TopologicalSpace X] {n : ℕ} {A : Set X}
    {c : (singularChainsOver ℤ X).X n} (h : c ∈ chainsSupportedIn ℤ n A) :
    toIntChain c ∈ chainsWithin A n := by
  refine Submodule.span_induction (p := fun c _ => toIntChain c ∈ chainsWithin A n) ?_
    (by rw [map_zero]; exact zero_mem _)
    (fun a b _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2) (fun m c _ hc => ?_) h
  · rintro _ ⟨σ, hσ, rfl⟩
    exact toChain_mem_chainsOf hσ
  · convert zsmul_mem hc m using 1
    exact (congrArg toIntChain
      (int_smul_eq_zsmul ((singularChainsOver ℤ X).X n).isModule m c)).trans
      (map_zsmul toIntChain m c)

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {n : ℕ}

/-- Only the centre of the cell itself is sent to the centre of a cell of the same dimension. -/
theorem eq_of_cellMap_eq_center {a b : Cell X n} {v : closedBall (0 : Fin n → ℝ) 1}
    (h : cellMap n b v = cellCenter n a) : b = a ∧ (v : Fin n → ℝ) = 0 := by
  have ha : cellCenter n a ∈ RelCWComplex.openCell n a := RelCWComplex.map_zero_mem_openCell n a
  rcases (mem_closedBall_zero_iff.1 v.2).lt_or_eq with hv | hv
  · have hb : cellCenter n a ∈ RelCWComplex.openCell n b :=
      ⟨v, mem_ball_zero_iff.2 hv, h⟩
    obtain rfl : b = a := eq_of_heq (Sigma.mk.inj_iff.1
      (RelCWComplex.eq_of_not_disjoint_openCell fun hd => hd.le_bot ⟨hb, ha⟩)).2
    refine ⟨rfl, (RelCWComplex.map n b).injOn (x₁ := (v : Fin n → ℝ)) (x₂ := 0) ?_ ?_ h⟩ <;>
      rw [RelCWComplex.source_eq] <;> simp [hv]
  · exfalso
    have hb : cellCenter n a ∈ RelCWComplex.cellFrontier n b :=
      ⟨v, mem_sphere_zero_iff_norm.2 hv, h⟩
    exact (RelCWComplex.disjoint_skeletonLT_openCell le_rfl).le_bot
      ⟨RelCWComplex.cellFrontier_subset_skeletonLT n b hb, ha⟩

theorem cellCenter_notMem_skeletonLT (a : Cell X n) :
    cellCenter n a ∉ (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X) := fun h =>
  (RelCWComplex.disjoint_skeletonLT_openCell le_rfl).le_bot
    ⟨h, RelCWComplex.map_zero_mem_openCell n a⟩

/-- An open cell is open in the skeleton of its dimension. -/
theorem isOpen_preimage_openCell [RelCWComplex.Finite (univ : Set X)] (a : Cell X n) :
    IsOpen ((↑) ⁻¹' RelCWComplex.openCell (C := (univ : Set X)) n a :
      Set ↥(RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X)) := by
  classical
  have : _root_.Finite (Σ n, Cell X n) := RelCWComplex.finite_iff_finite_cells.mp ‹_›
  have : _root_.Finite (Cell X n) := Finite.of_injective (Sigma.mk n) sigma_mk_injective
  let C : Set X := (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X) ∪
    ⋃ b : {b : Cell X n // b ≠ a}, RelCWComplex.closedCell n b.1
  have hC : IsClosed C := (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ)).closed.union
    (isClosed_iUnion_of_finite fun _ => RelCWComplex.isClosed_closedCell)
  convert hC.isOpen_compl.preimage continuous_subtype_val using 1
  ext ⟨y, hy⟩
  simp only [mem_preimage, mem_compl_iff, C, mem_union, mem_iUnion, not_or, not_exists,
    Subtype.forall]
  refine ⟨fun hya => ⟨fun h => (RelCWComplex.disjoint_skeletonLT_openCell le_rfl).le_bot
    ⟨h, hya⟩, fun b hb h => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at h
    rcases h with h | h
    · exact (RelCWComplex.disjoint_skeletonLT_openCell le_rfl).le_bot
        ⟨RelCWComplex.cellFrontier_subset_skeletonLT n b h, hya⟩
    · exact (RelCWComplex.disjoint_openCell_of_ne (by simpa using hb)).le_bot ⟨h, hya⟩
  · rw [Nat.cast_add, Nat.cast_one,
      ← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hy
    rcases hy with hy | hy
    · exact absurd hy h1
    obtain ⟨b, hb⟩ := mem_iUnion.1 hy
    obtain rfl : b = a := by
      by_contra hne
      exact h2 b hne hb
    rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hb
    rcases hb with hb | hb
    · exact absurd (RelCWComplex.cellFrontier_subset_skeletonLT n b hb) h1
    · exact hb

namespace MaximalAbelianCover

variable {x : X} (P : MaximalAbelianCover X x)

omit [T2Space X] [CWComplex (univ : Set X)] in
theorem t1Space_total [T2Space X] : T1Space P.Total := by
  refine ⟨fun e => isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun e' (he' : e' ≠ e) => ?_)⟩
  by_cases h : P.proj e' = P.proj e
  · obtain ⟨U, V, hU, -, heU, heV, hUV⟩ :=
      P.isQuotientCoveringMap.isCoveringMap.isSeparatedMap e' e h he'
    exact ⟨U, fun z hz (hze : z = e) => hUV.le_bot ⟨hz, hze ▸ heV⟩, hU, heU⟩
  · exact ⟨P.proj ⁻¹' {P.proj e}ᶜ, fun z hz (hze : z = e) => hz (congrArg P.proj hze),
      isOpen_compl_singleton.preimage P.isQuotientCoveringMap.continuous, h⟩

theorem range_cellLift_subset {a : Cell X n} (L : CellLift P n a) :
    range L.map ⊆ P.skeletonPreimage (n + 1) := by
  rintro _ ⟨v, rfl⟩
  rw [skeletonPreimage, mem_preimage, L.proj_map]
  exact range_cellMap_subset a ⟨v, rfl⟩

theorem eq_of_smul_map_eq_center {ι : Type*} {e : ι → Cell X n} (he : Function.Injective e)
    (L : ∀ k, CellLift P n (e k)) {k k₀ : ι}
    {h h₀ : Abelianization (FundamentalGroup X x)} {v : closedBall (0 : Fin n → ℝ) 1}
    (hv : h • (L k).map v = h₀ • (L k₀).center) : k = k₀ ∧ h = h₀ := by
  have hp := congrArg P.proj hv
  rw [P.isQuotientCoveringMap.map_smul, P.isQuotientCoveringMap.map_smul, (L k).proj_map] at hp
  obtain ⟨hk, hv0⟩ := eq_of_cellMap_eq_center (hp.trans ((L k₀).proj_map _))
  obtain rfl := he hk
  obtain rfl : v = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hv0
  exact ⟨rfl, smul_injective P _ hv⟩

/-- No multiple other than zero of a lifted cell is null away from its centre in the preimage of
the skeleton. -/
theorem eq_zero_of_isNullAway [RelCWComplex.Finite (univ : Set X)] {a : Cell X n}
    (L : CellLift P n a) {m : ℤ}
    (h : IsNullAway {(⟨L.center, range_cellLift_subset P L ⟨_, rfl⟩⟩ :
        P.skeletonPreimage (n + 1))}
      (m • SingularSimplex.toChain
        (⟨fun t => ⟨L.map (simplexToCube n t), range_cellLift_subset P L ⟨_, rfl⟩⟩,
          (L.map.continuous.comp (simplexToCube n).continuous).subtype_mk _⟩ :
          SingularSimplex (P.skeletonPreimage (n + 1)) n))) : m = 0 := by
  classical
  have := t1Space_total P
  set Y := P.skeletonPreimage (n + 1)
  let ℓ : C(closedBall (0 : Fin n → ℝ) 1, Y) :=
    ⟨fun v => ⟨L.map v, range_cellLift_subset P L ⟨v, rfl⟩⟩, L.map.continuous.subtype_mk _⟩
  let o : closedBall (0 : Fin n → ℝ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let p : Y := ℓ o
  let i : C(ball (0 : Fin n → ℝ) 1, closedBall (0 : Fin n → ℝ) 1) :=
    ⟨Set.inclusion ball_subset_closedBall, continuous_inclusion _⟩
  let o' : ball (0 : Fin n → ℝ) 1 := ⟨0, mem_ball_self one_pos⟩
  let τ := (shrunkCubeSimplex n).toChain
  have hℓ : MapsTo ℓ {o}ᶜ {p}ᶜ := fun v hv hvp => hv <| by
    have : P.proj (L.map v) = P.proj (L.map o) :=
      congrArg P.proj (congrArg Subtype.val (hvp : ℓ v = ℓ o))
    rw [L.proj_map, L.proj_map] at this
    exact Subtype.ext (eq_of_cellMap_eq_center this).2
  -- replace the lifted cell by the shrunk one
  have hshr : IsNullAway {p} (m • pushChain (ℓ.comp i) n τ) := by
    have h1 := (isNullAway_sub_shrunkCubeSimplex n).pushChain ℓ hℓ
    rw [map_sub, pushChain_toChain, ← pushChain_comp] at h1
    obtain ⟨w, hw⟩ := h1
    have h2 : IsNullAway {p} (m • (SingularSimplex.toChain (ℓ.comp (simplexToCube n)) -
        pushChain (ℓ.comp i) n τ)) :=
      ⟨m • w, by rw [map_zsmul, ← zsmul_sub]; exact zsmul_mem hw m⟩
    have h3 : IsNullAway {p} (m • SingularSimplex.toChain (ℓ.comp (simplexToCube n))) := h
    have := h3.sub h2
    rwa [← zsmul_sub, sub_sub_cancel] at this
  -- the open lifted cell is an open part of the preimage of the skeleton
  let O : Set Y := (fun y => (⟨P.proj y.1, y.2⟩ :
      ↥(RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X))) ⁻¹'
    ((↑) ⁻¹' RelCWComplex.openCell (C := (univ : Set X)) n a)
  have hO : IsOpen O := (isOpen_preimage_openCell a).preimage
    ((P.isQuotientCoveringMap.continuous.comp continuous_subtype_val).subtype_mk _)
  let φ := RelCWComplex.map (C := (univ : Set X)) n a
  have hsrc : φ.source = ball 0 1 := RelCWComplex.source_eq n a
  have htgt : ∀ y : O, P.proj y.1.1 ∈ φ.target := fun y => by
    rw [← φ.image_source_eq_target, hsrc]
    exact y.2
  have hball : ∀ y : O, φ.symm (P.proj y.1.1) ∈ ball (0 : Fin n → ℝ) 1 := fun y =>
    hsrc ▸ φ.map_target (htgt y)
  let f : C(O, ball (0 : Fin n → ℝ) 1) :=
    ⟨fun y => ⟨φ.symm (P.proj y.1.1), hball y⟩,
      ((RelCWComplex.continuousOn_symm n a).comp_continuous
        (P.isQuotientCoveringMap.continuous.comp (continuous_subtype_val.comp
          continuous_subtype_val)) htgt).subtype_mk _⟩
  let U : Set Y := range (ℓ.comp i)
  have hUO : U ⊆ O := by
    rintro _ ⟨v, rfl⟩
    change P.proj (L.map (i v)) ∈ RelCWComplex.openCell (C := (univ : Set X)) n a
    rw [L.proj_map]
    exact ⟨v.1, v.2, rfl⟩
  have hUopen : IsOpen U := by
    refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
    obtain ⟨ψ, hyψ, hψ⟩ := P.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph y.1
    let S : Set O := {z | z.1.1 ∈ ψ.source ∧ (ℓ.comp i (f z)).1 ∈ ψ.source}
    have hS : IsOpen S :=
      (ψ.open_source.preimage (continuous_subtype_val.comp continuous_subtype_val)).inter
        (ψ.open_source.preimage
          (continuous_subtype_val.comp ((ℓ.comp i).continuous.comp f.continuous)))
    have key : ∀ z : O, P.proj (ℓ.comp i (f z)).1 = P.proj z.1.1 := fun z => by
      change P.proj (L.map (i (f z))) = _
      rw [L.proj_map]
      exact φ.right_inv (htgt z)
    have hfix : ∀ v, f ⟨ℓ.comp i v, hUO ⟨v, rfl⟩⟩ = v := fun v => Subtype.ext <| by
      change φ.symm (P.proj (L.map (i v))) = _
      rw [L.proj_map]
      exact φ.left_inv (hsrc.symm ▸ v.2)
    refine ⟨Subtype.val '' S, ?_, hO.isOpenMap_subtype_val S hS, ?_⟩
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨f z, Subtype.ext (ψ.injOn hz' hz (by simpa [hψ] using key z))⟩
    · obtain ⟨v, rfl⟩ := hy
      refine ⟨⟨_, hUO ⟨v, rfl⟩⟩, ⟨hyψ, ?_⟩, rfl⟩
      rw [hfix v]
      exact hyψ
  -- excision to the open cell and comparison with the ball
  let g : C(ball (0 : Fin n → ℝ) 1, U) :=
    ⟨fun v => ⟨ℓ.comp i v, ⟨v, rfl⟩⟩, (ℓ.comp i).continuous.subtype_mk _⟩
  have hcyc : IsCycleAway ({o'} : Set (ball (0 : Fin n → ℝ) 1)) (m • τ) :=
    show _ ∈ chainsWithin _ _ by rw [map_zsmul]; exact zsmul_mem (isCycleAway_shrunkCubeSimplex n) m
  have hU' : IsNullAway (((↑) : U → Y) ⁻¹' {p}) (pushChain g n (m • τ)) := by
    refine IsNullAway.of_pushChain isClosed_singleton
      (singleton_subset_iff.2 (by rw [hUopen.interior_eq]; exact ⟨o', rfl⟩))
      (hcyc.pushChain g fun v hv hvp => hv ?_) ?_
    · exact Subtype.ext (congrArg (fun w : closedBall (0 : Fin n → ℝ) 1 => (w : Fin n → ℝ))
        (not_not.1 fun hne : i v ≠ o => hℓ hne hvp))
    · rw [map_zsmul, map_zsmul, ← pushChain_comp]
      exact hshr
  have hf := hU'.pushChain (f.comp ⟨Set.inclusion hUO, continuous_inclusion _⟩) (B := {o'})
    fun y hy hyo => hy <| by
      obtain ⟨v, hv⟩ := y.2
      change (y : Y) = p
      have : v = o' := by
        refine Eq.trans ?_ hyo
        refine Subtype.ext ?_
        change _ = φ.symm (P.proj (y : Y).1)
        rw [← hv]
        change _ = φ.symm (P.proj (L.map (i v)))
        rw [L.proj_map]
        exact (φ.left_inv (hsrc.symm ▸ v.2)).symm
      rw [← hv, this]
      rfl
  rw [← pushChain_comp] at hf
  refine eq_zero_of_isNullAway_shrunkCubeSimplex n m ?_
  rw [show (f.comp ⟨Set.inclusion hUO, continuous_inclusion _⟩).comp g = ContinuousMap.id _ from
    ContinuousMap.ext fun v => Subtype.ext (by
      change φ.symm (P.proj (L.map (i v))) = _
      rw [L.proj_map]
      exact φ.left_inv (hsrc.symm ▸ v.2)), pushChain_id] at hf
  exact hf

/-- In a combination of lifted cells that agrees with a chain modulo boundaries and the preimage
of the lower skeleton, the coefficient of a lifted cell vanishes unless the chain reaches its
centre. -/
theorem coeff_eq_zero_of_sum_cellChain_sub [RelCWComplex.Finite (univ : Set X)] {r : ℕ}
    {e : Fin r → Cell X n} (he : Function.Injective e) (L : ∀ k, CellLift P n (e k))
    (c : Fin r → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) {A : Set P.Total}
    {z : (singularChainsOver ℤ P.Total).X n} (hz : z ∈ chainsSupportedIn ℤ n A)
    {w : (singularChainsOver ℤ P.Total).X (n + 1)}
    (hw : w ∈ chainsSupportedIn ℤ (n + 1) (P.skeletonPreimage (n + 1)))
    (h : (∑ k, P.cellChain (L k) (c k)) - z - ((singularChainsOver ℤ P.Total).d (n + 1) n).hom w
      ∈ chainsSupportedIn ℤ n (P.skeletonPreimage n))
    {k₀ : Fin r} {h₀ : Abelianization (FundamentalGroup X x)}
    (hA : h₀ • (L k₀).center ∉ A) : (c k₀).coeff h₀ = 0 := by
  classical
  let L₀ := translateLift P h₀ (L k₀)
  set Y := P.skeletonPreimage (n + 1)
  let p : Y := ⟨L₀.center, range_cellLift_subset P L₀ ⟨_, rfl⟩⟩
  let R := (chainRestriction Y n).comp toIntChain
  let σ : SingularSimplex Y n :=
    ⟨fun t => ⟨L₀.map (simplexToCube n t), range_cellLift_subset P L₀ ⟨_, rfl⟩⟩,
      (L₀.map.continuous.comp (simplexToCube n).continuous).subtype_mk _⟩
  refine eq_zero_of_isNullAway P L₀ (?_ : IsNullAway {p} ((c k₀).coeff h₀ • σ.toChain))
  -- restricted to the preimage of the skeleton, everything but the one simplex avoids the centre
  have hwY := toIntChain_mem hw
  have hbd : R (((singularChainsOver ℤ P.Total).d (n + 1) n).hom w)
      = singularBoundary Y n (chainRestriction Y (n + 1) (toIntChain w)) := by
    refine pushChain_subtypeInclusion_injective Y ?_
    change pushChain _ n (chainRestriction Y n (singularBoundary P.Total n (toIntChain w))) = _
    rw [pushChain_chainRestriction (singularBoundary_mem_chainsWithin hwY),
      pushChain_singularBoundary, pushChain_chainRestriction hwY]
  have hlow : IsNullAway {p}
      (R ((∑ k, P.cellChain (L k) (c k)) - z - ((singularChainsOver ℤ P.Total).d (n + 1) n).hom w)) := by
    refine isNullAway_of_mem (chainsWithin_mono ?_
      (chainRestriction_mem_preimage (U := Y) (toIntChain_mem h)))
    rintro y hy rfl
    have hy' : L₀.center ∈ P.skeletonPreimage n := hy
    rw [skeletonPreimage, mem_preimage,
      show P.proj L₀.center = cellCenter n (e k₀) from L₀.proj_map _] at hy'
    exact cellCenter_notMem_skeletonLT _ hy'
  rw [map_sub, map_sub, hbd] at hlow
  have hzp : IsNullAway {p} (R z) := by
    refine isNullAway_of_mem (chainsWithin_mono ?_
      (chainRestriction_mem_preimage (U := Y) (toIntChain_mem hz)))
    rintro y hy rfl
    exact hA hy
  have hsum : IsNullAway {p} (R (∑ k, P.cellChain (L k) (c k))) := by
    simpa using (hlow.add (isNullAway_boundary (chainRestriction Y (n + 1) (toIntChain w)))).add hzp
  have hterm : ∀ k h' (m : ℤ), (k, h') ≠ (k₀, h₀) →
      IsNullAway {p} (R (P.cellChain (L k) (MonoidAlgebra.single h' m))) := by
    intro k h' m hne
    rw [cellChain_single, map_zsmul]
    refine isNullAway_of_mem (zsmul_mem (chainsWithin_mono ?_
      (chainRestriction_mem_preimage (U := Y)
        (toChain_mem_chainsOf (Set.Subset.refl _)))) m)
    rintro y ⟨t, ht⟩ rfl
    exact hne (Prod.ext_iff.2 (eq_of_smul_map_eq_center P he L ht))
  have hzero : IsNullAway {p} (0 : singularChains Y n) := isNullAway_of_mem (zero_mem _)
  have hσ : R (P.cellChain (L k₀) (MonoidAlgebra.single h₀ 1)) = σ.toChain := by
    rw [cellChain_single, one_zsmul]
    rw [AddMonoidHom.comp_apply, toIntChain_simplexChain, chainRestriction, evalChain_toChain,
      dif_pos (by
      rintro _ ⟨t, rfl⟩
      exact (σ t).2)]
    rfl
  have hsplit : ∀ k (a : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))),
      IsNullAway {p} (R (P.cellChain (L k) a) -
        (if k = k₀ then a.coeff h₀ • σ.toChain else 0)) := by
    intro k a
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      rw [cellChain_zero, map_zero]
      simpa using hzero
    | add a b ha hb =>
      convert ha.add hb using 1
      rw [cellChain_add, map_add, MonoidAlgebra.coeff_add]
      split_ifs
      · simp only [Finsupp.coe_add, Pi.add_apply, add_zsmul]
        abel
      · simp
    | single h' m =>
      rw [MonoidAlgebra.coeff_single]
      by_cases hk : (k, h') = (k₀, h₀)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hk
        rw [if_pos rfl, Finsupp.single_eq_same, ← hσ, ← map_zsmul, ← mul_one m,
          show P.cellChain (L k) (MonoidAlgebra.single h' (m * 1)) =
            m • P.cellChain (L k) (MonoidAlgebra.single h' 1) by
            rw [cellChain_single, cellChain_single, mul_one, one_zsmul], mul_one, sub_self]
        exact hzero
      · convert hterm k h' m hk using 1
        by_cases hkk : k = k₀
        · rw [if_pos hkk, Finsupp.single_eq_of_ne (fun e => hk (by rw [hkk, e])), zero_zsmul,
            sub_zero]
        · rw [if_neg hkk, sub_zero]
  have key : ∀ s : Finset (Fin r), IsNullAway {p}
      (R (∑ k ∈ s, P.cellChain (L k) (c k)) -
        if k₀ ∈ s then (c k₀).coeff h₀ • σ.toChain else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | insert k s hk ih =>
      convert (hsplit k (c k)).add ih using 1
      rw [Finset.sum_insert hk, map_add]
      by_cases hkk : k = k₀
      · subst hkk
        simp [hk]
        abel
      · simp [hkk, Ne.symm hkk]
        abel
  have := hsum.sub (key Finset.univ)
  simpa using this

/-- A combination of lifted cells that is a boundary modulo the preimage of the lower skeleton
has coefficients zero. -/
theorem eq_zero_of_sum_cellChain [RelCWComplex.Finite (univ : Set X)] {r : ℕ}
    {e : Fin r → Cell X n} (he : Function.Injective e) (L : ∀ k, CellLift P n (e k))
    (c : Fin r → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))
    {w : (singularChainsOver ℤ P.Total).X (n + 1)}
    (hw : w ∈ chainsSupportedIn ℤ (n + 1) (P.skeletonPreimage (n + 1)))
    (h : (∑ k, P.cellChain (L k) (c k)) - ((singularChainsOver ℤ P.Total).d (n + 1) n).hom w
      ∈ chainsSupportedIn ℤ n (P.skeletonPreimage n)) :
    c = 0 :=
  funext fun _ => MonoidAlgebra.ext (Finsupp.ext fun _ =>
    coeff_eq_zero_of_sum_cellChain_sub P he L c (zero_mem (chainsSupportedIn ℤ n (∅ : Set P.Total)))
      hw (by rwa [sub_zero]) (notMem_empty _))

end MaximalAbelianCover

end Canon

end
