/-
Commuting involutions in the finite fundamental group of a closed 3-manifold.
-/
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.EulerCount
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.VertexStar
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.NormalSurfaces.EdgeGroup.Walks
import Canon.Lemmas.NormalSurfaces.Haken.Klein.Count
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The finite fundamental groups of closed 3-manifolds contain no Klein four group

The cover of two commuting involutions of the finite fundamental group of a closed triangulated
3-manifold would have as many cells in even as in odd dimensions, a first cohomology modulo two
of dimension two and a second of dimension at least three. So the involutions agree, and the
kernel of a homomorphism to the group of two elements that is odd on an involution has none.

## Main results

* `NormalSurfaces.Haken.hasUniversalLabels_edgeLoop`: edge loops are universal labels.
* `NormalSurfaces.Haken.eq_of_commute_involutions`: commuting involutions agree.
* `NormalSurfaces.Haken.eq_one_of_hom_eq_one`: the kernel has no involution.
-/

open Canon AbstractSimplicialComplex Finset

namespace NormalSurfaces.Haken

open Klein EdgeGroup

section EdgeLabels

variable {ι : Type} [Fintype ι] [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {tets : Finset (Finset ι)}

omit [LinearOrder ι] in
/-- The edge loops label the tetrahedra. -/
theorem isLabel_edgeLoop (hT : ∀ t ∈ tets, t ∈ K.faces) (x₀ : K.stdRealization) :
    IsLabel tets fun u v => toFundamentalGroup K x₀ (PresentedGroup.of (u, v)) :=
  fun t ht u hu v hv w hw => by rw [← map_mul, of_mul_of (hT t ht) hu hv hw]

/-- **Edge loops are universal labels.** -/
theorem hasUniversalLabels_edgeLoop [PathConnectedSpace K.stdRealization]
    (hT : ∀ t ∈ tets, t ∈ K.faces) (hcov : ∀ s ∈ K.faces, ∃ t ∈ tets, s ⊆ t) (i₀ : ι) :
    HasUniversalLabels tets
      fun u v => toFundamentalGroup K (K.vertex i₀) (PresentedGroup.of (u, v)) := by
  intro G _ N hN
  classical
  let F := toFundamentalGroup K (K.vertex i₀)
  let N' : ι × ι → G := fun p => if ∃ s ∈ K.faces, p.1 ∈ s ∧ p.2 ∈ s then N p.1 p.2 else 1
  have hrel : ∀ r ∈ edgeRels K, FreeGroup.lift N' r = 1 := by
    rintro _ (⟨i, j, rfl, hno⟩ | ⟨i, j, k, rfl, s, hs, hi, hj, hk⟩)
    · rw [FreeGroup.lift_apply_of]
      exact if_neg hno
    · obtain ⟨t, ht, hst⟩ := hcov s hs
      have e : ∀ {u v}, u ∈ s → v ∈ s → N' (u, v) = N u v := fun hu hv => if_pos ⟨s, hs, hu, hv⟩
      rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, e hi hj, e hj hk, e hi hk,
        hN t ht i (hst hi) j (hst hj) k (hst hk), mul_inv_cancel]
  let Ψ : Presentation K →* G := PresentedGroup.toGroup hrel
  let τ : FundamentalGroup K.stdRealization (K.vertex i₀) →* Presentation K :=
    { toFun := fun g => Quotient.liftOn g (fun γ => (edgeTransport K).toFun γ.symm)
        fun γ γ' h => (edgeTransport K).map_homotopic h.symm₂
      map_one' := by
        show (edgeTransport K).toFun (Path.refl _).symm = 1
        rw [Path.refl_symm, (edgeTransport K).map_refl]
      map_mul' := fun g h => by
        induction g using Path.Homotopic.Quotient.ind
        induction h using Path.Homotopic.Quotient.ind
        rw [FundamentalGroup.mul_def, ← Path.Homotopic.Quotient.mk_trans]
        show (edgeTransport K).toFun (Path.trans _ _).symm = _
        rw [Path.trans_symm, (edgeTransport K).map_trans]
        rfl }
  obtain ⟨c, hc₁, hc⟩ := exists_baseTransport_eq K (K.vertex i₀)
  have hFτ : ∀ γ : Path (K.vertex i₀) (K.vertex i₀), F ((edgeTransport K).toFun γ) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ := fun γ => by
    rw [← baseTransport_loop, hc γ, hc₁, inv_one, one_mul, mul_one]
  have hτ : ∀ γ : Path (K.vertex i₀) (K.vertex i₀),
      τ (F ((edgeTransport K).toFun γ)) = (edgeTransport K).toFun γ := fun γ => by
    rw [hFτ, FundamentalGroup.inv_def]
    show τ (Path.Homotopic.Quotient.mk γ.symm) = _
    show (edgeTransport K).toFun γ.symm.symm = _
    rw [Path.symm_symm]
  have hsec : ∀ g, F (τ g) = g := fun g => by
    induction g using Path.Homotopic.Quotient.ind with
    | mk γ =>
      show F ((edgeTransport K).toFun γ.symm) = _
      rw [hFτ, FundamentalGroup.inv_def]
      exact congrArg Path.Homotopic.Quotient.mk (Path.symm_symm γ)
  let ρ : ι → Presentation K := fun v =>
    (edgeTransport K).toFun (PathConnectedSpace.somePath (K.vertex i₀) (K.vertex v))
  refine ⟨Ψ.comp τ, fun v => (Ψ (τ (F (ρ v))))⁻¹ * Ψ (ρ v), ?_, ?_⟩
  · intro t ht u hu v hv
    have hseg := K.lineMap_vertex_vertex_mem_realization (hT t ht) hu hv
    have hline := edgeTransport_linePath K (hT t ht) hu hv hseg
    set pu := PathConnectedSpace.somePath (K.vertex i₀) (K.vertex u)
    set pv := PathConnectedSpace.somePath (K.vertex i₀) (K.vertex v)
    have hinv : (edgeTransport K).toFun pv.symm = (ρ v)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← (edgeTransport K).map_trans,
        (edgeTransport K).map_homotopic ⟨(Path.Homotopy.reflSymmTrans pv).symm⟩,
        (edgeTransport K).map_refl]
    have hloop := hτ ((pu.trans (K.linePath _ _ hseg)).trans pv.symm)
    rw [(edgeTransport K).map_trans, (edgeTransport K).map_trans, hline, hinv] at hloop
    have h := congrArg Ψ hloop
    simp only [map_mul, map_inv] at h
    have hN' : Ψ (PresentedGroup.of (u, v)) = N u v :=
      (PresentedGroup.toGroup.of hrel).trans (if_pos ⟨t, hT t ht, hu, hv⟩)
    simp only [MonoidHom.comp_apply, mul_inv_rev, inv_inv]
    rw [← hN']
    calc Ψ (PresentedGroup.of (u, v))
        = (Ψ (ρ u))⁻¹ * (Ψ (ρ u) * Ψ (PresentedGroup.of (u, v)) * (Ψ (ρ v))⁻¹) * Ψ (ρ v) := by
          group
      _ = _ := by rw [← h]; group; rfl
  · intro π hπ p
    have hcomp : π.comp Ψ = F := by
      refine PresentedGroup.ext fun q => ?_
      rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of hrel]
      by_cases hq : ∃ s ∈ K.faces, q.1 ∈ s ∧ q.2 ∈ s
      · obtain ⟨s, hs, h1, h2⟩ := id hq
        obtain ⟨t, ht, hst⟩ := hcov s hs
        exact (congrArg π (if_pos hq)).trans (hπ t ht q.1 (hst h1) q.2 (hst h2))
      · rw [show (PresentedGroup.of q : Presentation K) = 1 from PresentedGroup.one_of_mem
          (rels := edgeRels K) (.inl ⟨q.1, q.2, rfl, hq⟩), map_one]
        exact (congrArg π (if_neg hq)).trans (map_one π)
    exact (DFunLike.congr_fun hcomp (τ p)).trans (hsec p)

omit [Fintype ι] [LinearOrder ι] in
/-- Along a walk the sheets are joined to those moved by its value. -/
theorem reflTransGen_sheetStep {P : Type} [Group P] {S : Type} [MulAction P S]
    (F : Presentation K →* P) (hcov : ∀ s ∈ K.faces, ∃ t ∈ tets, s ⊆ t) :
    ∀ (a : ι) (l : List ι) (y : S), (a :: l).IsChain (InFace K.faces) →
      Relation.ReflTransGen (SheetStep tets fun u v => F (PresentedGroup.of (u, v)))
        (a, F (walkVal K a l) • y) ((a :: l).getLast (List.cons_ne_nil _ _), y)
  | a, [], y, _ => by simpa [walkVal] using .refl
  | a, b :: l, y, hl => by
    obtain ⟨⟨s, hs, ha, hb⟩, hl'⟩ := List.isChain_cons_cons.1 hl
    obtain ⟨t, ht, hst⟩ := hcov s hs
    rw [List.getLast_cons_cons]
    refine Relation.ReflTransGen.head (b := (b, F (walkVal K b l) • y))
      ⟨t, ht, hst ha, hst hb, ?_⟩ (reflTransGen_sheetStep F hcov b l y hl')
    simp [walkVal, mul_smul]

omit [LinearOrder ι] in
/-- The sheets of the edge loops are connected. -/
theorem reflTransGen_sheetStep_edgeLoop [PathConnectedSpace K.stdRealization]
    (hcov : ∀ s ∈ K.faces, ∃ t ∈ tets, s ⊆ t) (i₀ : ι) {S : Type}
    [MulAction (FundamentalGroup K.stdRealization (K.vertex i₀)) S]
    (htrans : ∀ x y : S, ∃ p : FundamentalGroup K.stdRealization (K.vertex i₀), p • y = x)
    (p q : ι × S) :
    Relation.ReflTransGen (SheetStep tets
      fun u v => toFundamentalGroup K (K.vertex i₀) (PresentedGroup.of (u, v))) p q := by
  classical
  obtain ⟨u, x⟩ := p
  obtain ⟨v, y⟩ := q
  obtain ⟨g, rfl⟩ := htrans x y
  set F := toFundamentalGroup K (K.vertex i₀)
  obtain ⟨c, hc₁, hc⟩ := exists_baseTransport_eq K (K.vertex i₀)
  set pu := PathConnectedSpace.somePath (K.vertex i₀) (K.vertex u)
  set pv := PathConnectedSpace.somePath (K.vertex i₀) (K.vertex v)
  let w : FundamentalGroup K.stdRealization (K.vertex i₀) :=
    (F ((edgeTransport K).toFun pu) * g * (F ((edgeTransport K).toFun pv))⁻¹)⁻¹
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective w
  replace hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = w := hγ
  have hloop : F ((edgeTransport K).toFun γ) =
      F ((edgeTransport K).toFun pu) * g * (F ((edgeTransport K).toFun pv))⁻¹ := by
    have h := hc γ
    rw [baseTransport_loop, hc₁, inv_one, one_mul, mul_one] at h
    exact h.symm.trans ((congrArg Inv.inv hγ).trans (inv_inv _))
  let δ := (pu.symm.trans γ).trans pv
  have hδ : F ((edgeTransport K).toFun δ) = g := by
    have hinv : (edgeTransport K).toFun pu.symm = ((edgeTransport K).toFun pu)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← (edgeTransport K).map_trans,
        (edgeTransport K).map_homotopic ⟨(Path.Homotopy.reflSymmTrans pu).symm⟩,
        (edgeTransport K).map_refl]
    rw [(edgeTransport K).map_trans, (edgeTransport K).map_trans, map_mul, map_mul, hloop, hinv,
      map_inv]
    group
  obtain ⟨l, hl, hlast, hval⟩ := exists_walk (K := K) (𝓕 := K.faces) subset_rfl δ fun t => by
    obtain ⟨s, hs, hts⟩ := Set.mem_iUnion₂.1 (δ t).2
    exact ⟨s, hs, hts⟩
  rw [hval, starVertex_vertex] at hδ
  rw [starVertex_vertex] at hl hlast
  rw [starVertex_vertex] at hlast
  have h := reflTransGen_sheetStep F hcov u l y hl
  rwa [hδ, hlast] at h

end EdgeLabels

/-- The elements of two commuting involutions, numbered by pairs modulo two. -/
theorem exists_klein_hom {P : Type*} [Group P] {a b : P} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hne : a ≠ b) :
    ∃ j : ZMod 2 × ZMod 2 → P,
      (∀ x x', j (x + x') = j x * j x') ∧ Function.Injective j := by
  have hpow : ∀ {c : P}, c * c = 1 → ∀ i i' : ZMod 2,
      c ^ (i + i').val = c ^ i.val * c ^ i'.val := fun {c} hc i i' => by
    rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ ((pow_two c).trans hc)]
  have hj : ∀ x x' : ZMod 2 × ZMod 2, a ^ (x + x').1.val * b ^ (x + x').2.val =
      a ^ x.1.val * b ^ x.2.val * (a ^ x'.1.val * b ^ x'.2.val) := fun x x' => by
    rw [Prod.fst_add, Prod.snd_add, hpow ha, hpow hb,
      (Commute.pow_pow (show Commute b a from hab.symm) _ _).mul_mul_mul_comm]
  refine ⟨fun x => a ^ x.1.val * b ^ x.2.val, hj, fun x x' h => ?_⟩
  dsimp only at h
  have hd : a ^ (x + x').1.val * b ^ (x + x').2.val = 1 := by
    rw [hj, h, ← hj, CharTwo.add_self_eq_zero]
    simp
  refine CharTwo.add_eq_zero.1 (Prod.ext ?_ ?_)
  all_goals
    generalize (x + x') = y at hd ⊢
    obtain ⟨i, k⟩ := y
    have hi : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    rcases hi i with rfl | rfl <;> rcases hi k with rfl | rfl <;>
      simp [ha1, hb1, ZMod.val_one] at hd ⊢
    exact hne (mul_right_cancel ((hd.trans hb.symm)))

/-- Two commuting involutions of the finite fundamental group of a triangulation are equal. -/
theorem eq_of_commute_involutions_complex {M : Type} [TopologicalSpace M]
    (T : Canon.Triangulation M) (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hb : manifoldBoundary 3 M = ∅) [ConnectedSpace M] (i₀ : Fin T.numVertices)
    [Finite (FundamentalGroup T.complex.stdRealization (T.complex.vertex i₀))]
    {a b : FundamentalGroup T.complex.stdRealization (T.complex.vertex i₀)} (ha : a * a = 1)
    (hb' : b * b = 1) (hab : a * b = b * a) (ha1 : a ≠ 1) (hb1 : b ≠ 1) : a = b := by
  classical
  by_contra hne
  obtain ⟨j, hj, hinj⟩ := exists_klein_hom ha hb' hab ha1 hb1 hne
  have hj0 : j 0 = 1 := mul_eq_left.1 ((hj 0 0).symm.trans (congrArg j (add_zero 0)))
  let H : Subgroup (FundamentalGroup T.complex.stdRealization (T.complex.vertex i₀)) :=
    { carrier := Set.range j
      one_mem' := ⟨0, hj0⟩
      mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩; exact ⟨x + x', hj x x'⟩
      inv_mem' := by
        rintro _ ⟨x, rfl⟩
        refine ⟨x, (inv_eq_of_mul_eq_one_left ?_).symm⟩
        rw [← hj, CharTwo.add_self_eq_zero, hj0] }
  have : ConnectedSpace T.complex.stdRealization := T.homeo.symm.surjective.connectedSpace
    T.homeo.symm.continuous
  have : PathConnectedSpace T.complex.stdRealization :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hX := T.isPLManifoldSet_geometricComplex hM
  have hcov : ∀ s ∈ T.complex.faces, ∃ t ∈ T.simplicesOfDim 3, s ⊆ t := fun s hs =>
    T.exists_tet_superset hX hs
  have hmem : ∀ {k : ℕ} {s}, s ∈ T.simplicesOfDim k ↔ s ∈ T.complex.faces ∧ s.card = k + 1 :=
    fun {k s} => by simp [Triangulation.simplicesOfDim]
  have hT : ∀ t ∈ T.simplicesOfDim 3, t ∈ T.complex.faces := fun t ht => (hmem.1 ht).1
  have hcells : ∀ k, cells (T.simplicesOfDim 3) k = T.simplicesOfDim k := fun k => by
    ext σ
    rw [mem_cells, hmem]
    constructor
    · rintro ⟨t, ht, hσ, hc⟩
      exact ⟨(T.complex.isRelLowerSet_faces (hT t ht)).2 hσ (card_pos.1 (by omega)), hc⟩
    · rintro ⟨hσ, hc⟩
      obtain ⟨t, ht, hst⟩ := hcov σ hσ
      exact ⟨t, ht, hst, hc⟩
  obtain ⟨t₀, ht₀, -⟩ := hcov {i₀} (T.complex.singleton_mem i₀)
  let _ : Fintype (_ ⧸ H) := Fintype.ofFinite _
  refine false_of_cover (S := _ ⧸ H) (isLabel_edgeLoop hT _)
    (hasUniversalLabels_edgeLoop hT hcov i₀) (fun t ht => (hmem.1 ht).2) ⟨t₀, ht₀⟩ ?_ ?_ ?_ ?_
    (reflTransGen_sheetStep_edgeLoop hcov i₀ fun x y => MulAction.exists_smul_eq _ y x)
    ?_ (QuotientGroup.mk (s := H) 1) (MulAction.exists_smul_eq _ _) hj hinj fun f => ?_
  · intro F hF
    rw [hcells, hmem] at hF
    exact T.card_tetsAt_eq_two hM hb hF.1 hF.2
  · rw [hcells, hcells, T.card_edgeFaces_eq_add hM hb]
  · rw [hcells, T.card_triangleFaces_eq hM hb]
  · intro u
    obtain ⟨t, ht, hut⟩ := hcov {u} (T.complex.singleton_mem u)
    exact ⟨t, ht, hut (mem_singleton_self u)⟩
  · intro u t ht t' ht' hu hu'
    have h := T.reflTransGen_starAdj_vertex hM ht ht' hu hu'
    induction h with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      obtain ⟨hc, hd, huc, hud, hcd⟩ := hcd
      exact (ih hc (huc (mem_singleton_self u))).tail
        ⟨hc, hd, huc (mem_singleton_self u), hud (mem_singleton_self u), hcd⟩
  · rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_one, mul_one,
      inv_mem_iff]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx⟩⟩

/-- **Klein lemma**: two commuting involutions of the finite fundamental group of a closed
triangulated 3-manifold are equal. -/
theorem eq_of_commute_involutions {M : Type} [TopologicalSpace M] (T : Canon.Triangulation M)
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hb : manifoldBoundary 3 M = ∅)
    [ConnectedSpace M] {x : M} [Finite (FundamentalGroup M x)] {a b : FundamentalGroup M x}
    (ha : a * a = 1) (hb' : b * b = 1) (hab : a * b = b * a) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    a = b := by
  have := hM.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨y⟩ := (inferInstance : Nonempty M)
  obtain ⟨s, hs, -⟩ := Set.mem_iUnion₂.1 (T.homeo.symm y).2
  obtain ⟨i₀, -⟩ := (T.complex.isRelLowerSet_faces hs).1
  let h : T.complex.stdRealization ≃ₜ M := T.homeo
  let e := (FundamentalGroup.mulEquivOfHomotopyEquiv h.toHomotopyEquiv
    (T.complex.vertex i₀)).trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ x)
  have := Finite.of_equiv _ e.symm.toEquiv
  refine e.symm.injective (eq_of_commute_involutions_complex T hM hb i₀ ?_ ?_ ?_ ?_ ?_)
  · rw [← map_mul, ha, map_one]
  · rw [← map_mul, hb', map_one]
  · rw [← map_mul, ← map_mul, hab]
  · exact fun h => ha1 (e.symm.injective (h.trans (map_one _).symm))
  · exact fun h => hb1 (e.symm.injective (h.trans (map_one _).symm))

/-- **The kernel has no involution**: with an involution on which a homomorphism to the group of
two elements is not trivial, no involution lies in its kernel. -/
theorem eq_one_of_hom_eq_one {M : Type} [TopologicalSpace M] (T : Canon.Triangulation M)
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hb : manifoldBoundary 3 M = ∅)
    [ConnectedSpace M] {x : M} [Finite (FundamentalGroup M x)]
    (χ : FundamentalGroup M x →* Multiplicative (ZMod 2)) {d k : FundamentalGroup M x}
    (hd : d * d = 1) (hχd : χ d ≠ 1) (hk : k * k = 1) (hχk : χ k = 1) : k = 1 := by
  by_contra hk1
  have hd1 : d ≠ 1 := fun h => hχd (h ▸ map_one χ)
  obtain ⟨n, hn, he⟩ := (isOfFinOrder_of_finite (d * k)).exists_pow_eq_one
  have hmin := pow_orderOf_eq_one (d * k)
  have heven : Even (orderOf (d * k)) := by
    have h := congrArg χ hmin
    rw [map_pow, map_mul, hχk, mul_one, map_one] at h
    have h2 : orderOf (χ d) = 2 :=
      orderOf_eq_prime (by rw [pow_two, ← map_mul, hd, map_one]) hχd
    exact even_iff_two_dvd.2 (h2 ▸ orderOf_dvd_of_pow_eq_one h)
  obtain ⟨m, hm⟩ := heven
  have hpos : 0 < orderOf (d * k) := orderOf_pos _
  set z := (d * k) ^ m
  have hz : z * z = 1 := by rw [← pow_add, ← hm, hmin]
  have hz1 : z ≠ 1 := fun h => by
    have := orderOf_le_of_pow_eq_one (show 0 < m by omega) h
    omega
  have hdinv : d⁻¹ = d := inv_eq_of_mul_eq_one_right hd
  have hkinv : k⁻¹ = k := inv_eq_of_mul_eq_one_right hk
  have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz
  have hconj : ∀ c : FundamentalGroup M x, c * (d * k) * c⁻¹ = (d * k)⁻¹ →
      c * z = z * c := fun c h => by
    have := congrArg (· ^ m) h
    simp only [conj_pow, inv_pow] at this
    rw [show (d * k) ^ m = z from rfl, hzinv] at this
    exact mul_inv_eq_iff_eq_mul.1 this
  have h1 : d * z = z * d := hconj d (by
    rw [mul_inv_rev, hdinv, hkinv, ← mul_assoc d d k, hd, one_mul])
  have h2 : k * z = z * k := hconj k (by
    rw [mul_inv_rev, hdinv, hkinv, mul_assoc, mul_assoc d k k, hk, mul_one])
  have e1 := eq_of_commute_involutions T hM hb hd hz h1 hd1 hz1
  have e2 := eq_of_commute_involutions T hM hb hk hz h2 hk1 hz1
  exact hχd (by rw [e1, ← e2]; exact hχk)

end NormalSurfaces.Haken
