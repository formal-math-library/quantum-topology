/-
The pieces of a 3-manifold cut open along finitely many tori.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.TopManifold.OpenEmbedding
import Canon.Manifold3.ToroidalBoundary
import Canon.Manifold3.TorusDecomposition

/-!
# The pieces of a manifold cut along tori

Let `M` be a compact 3-manifold with empty or toroidal boundary and `N` be `M` cut along a set
`S` that is homeomorphic to finitely many tori. The product neighbourhood gives charts of the
half-space at the two copies of `S` in `N`, so `N` is a compact manifold whose boundary is that
of `M` and these two copies. Its components are open in it, hence finitely many, and each is a
manifold with empty or toroidal boundary, oriented by an orientation of `M`.

## Main results

* `Manifold3.GromovThurston.cutPieces_of_isCutAlong`: the general statement.
* `Manifold3.GromovThurston.cutPieces_of_isTorusDecomposition`: for a torus decomposition.
-/

noncomputable section

open Set Topology TopManifold
open scoped Manifold ContDiff

universe u

namespace Manifold3.GromovThurston

/-- A clopen part of a space made of finitely many copies of a connected space is again made of
finitely many copies. -/
theorem nonempty_homeomorph_fin_prod_of_isClopen {X B : Type*} [TopologicalSpace X]
    [TopologicalSpace B] [PreconnectedSpace X] [Nonempty X] {K : ℕ} (e : B ≃ₜ Fin K × X)
    {A : Set B} (hA : IsClopen A) : ∃ k : ℕ, Nonempty (↥A ≃ₜ Fin k × X) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let s : Set (Fin K) := {i | e.symm (i, x₀) ∈ A}
  have h : ∀ b, b ∈ A ↔ (e b).1 ∈ s := fun b => by
    obtain ⟨⟨i, x⟩, rfl⟩ := e.symm.surjective b
    rw [e.apply_symm_apply]
    have hi : IsClopen {x | e.symm (i, x) ∈ A} :=
      hA.preimage (e.symm.continuous.comp (by fun_prop))
    rcases isClopen_iff.1 hi with h0 | h1
    · exact ⟨fun hx => absurd hx fun hx => (Set.ext_iff.1 h0 x).1 hx,
        fun hs => absurd ((Set.ext_iff.1 h0 x₀).1 hs) id⟩
    · exact ⟨fun _ => (Set.ext_iff.1 h1 x₀).2 trivial, fun _ => (Set.ext_iff.1 h1 x).2 trivial⟩
  let f : Fin (Fintype.card s) × X → ↥A := fun p =>
    ⟨e.symm (((Fintype.equivFin s).symm p.1 : Fin K), p.2),
      (h _).2 (by rw [e.apply_symm_apply]; exact ((Fintype.equivFin s).symm p.1).2)⟩
  let g : ↥A → Fin (Fintype.card s) × X := fun b =>
    (Fintype.equivFin s ⟨(e b.1).1, (h _).1 b.2⟩, (e b.1).2)
  exact ⟨_, ⟨{
    toFun := g
    invFun := f
    left_inv := fun b => Subtype.ext <| by simp [f, g]
    right_inv := fun p => by simp [f, g]
    continuous_toFun := (continuous_of_discreteTopology.comp
      (((e.continuous.comp continuous_subtype_val).fst).subtype_mk _)).prodMk
        (e.continuous.comp continuous_subtype_val).snd
    continuous_invFun := (e.symm.continuous.comp
      ((continuous_of_discreteTopology (f := fun i => ((Fintype.equivFin s).symm i : Fin K))).comp
        continuous_fst |>.prodMk continuous_snd)).subtype_mk _ }⟩⟩

/-- A space homeomorphic to finitely many tori has charts in the plane. -/
theorem exists_chart_of_homeomorph_tori {X : Type*} [TopologicalSpace X] {k : ℕ}
    (e : X ≃ₜ Fin k × (Circle × Circle)) (x : X) :
    ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source := by
  obtain ⟨φ, hφ⟩ := exists_chart_circle_prod_circle (e x).2
  have hι : IsOpenEmbedding fun q : Circle × Circle => e.symm ((e x).1, q) :=
    e.symm.isOpenEmbedding.comp ⟨isEmbedding_prodMkRight (e x).1,
      by convert (isOpen_discrete {(e x).1}).prod (isOpen_univ (X := Circle × Circle)) using 1
         aesop⟩
  refine ⟨(hι.toOpenPartialHomeomorph _).symm.trans φ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨?_, ?_⟩
  · simp only [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨(e x).2, e.symm_apply_apply x⟩
  · have h := hι.toOpenPartialHomeomorph_left_inv (x := (e x).2)
    simp only [Prod.mk.eta, e.symm_apply_apply] at h
    rw [mem_preimage, h]
    exact hφ

variable {M : Type u} [TopologicalSpace M]

/-- On each side `σ = ±1` of the open band taken away, a half-space times the surface is an open
part of what is left. -/
theorem exists_bandSide {S N : Set M} {c : S × ℝ → M} (hc : IsOpenEmbedding c)
    (hN : N = (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ f : EuclideanHalfSpace 1 × S → ↥N, IsOpenEmbedding f ∧
      (∀ q, (f q : M) = c (q.2, σ * (1 + q.1.1 0))) ∧
      ∀ (x : ↥N) p, c p = (x : M) → 0 < σ * p.2 → x ∈ range f := by
  have hmem : ∀ p, c p ∈ N ↔ p.2 ∉ Ioo (-1 : ℝ) 1 := fun p => by
    simp [hN, hc.injective.mem_set_image]
  have hside : ∀ q : EuclideanHalfSpace 1 × S, c (q.2, σ * (1 + q.1.1 0)) ∈ N := fun q => by
    have := q.1.2
    rw [hmem, mem_Ioo]
    rcases hσ with rfl | rfl <;> intro h <;> linarith [h.1, h.2]
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let r : ℝ → EuclideanHalfSpace 1 := fun t => ⟨WithLp.toLp 2 fun _ => max t 0, le_max_right _ _⟩
  have hg : IsEmbedding fun q : EuclideanHalfSpace 1 × S => (q.2, σ * (1 + q.1.1 0)) := by
    refine Function.LeftInverse.isEmbedding
      (f := fun p : S × ℝ => (r (σ * p.2 - 1), p.1)) (fun q => ?_) (by fun_prop) (by fun_prop)
    refine Prod.ext (Subtype.ext ?_) rfl
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    show max (σ * (σ * (1 + q.1.1 0)) - 1) 0 = q.1.1 0
    rw [← mul_assoc, hσ2, one_mul, add_sub_cancel_left, max_eq_left q.1.2]
  let f : EuclideanHalfSpace 1 × S → ↥N := fun q => ⟨_, hside q⟩
  have hrange : ∀ x : ↥N, ∀ p, c p = (x : M) → 0 < σ * p.2 → x ∈ range f := by
    intro x p hp h0
    have hn := (hmem p).1 (hp ▸ x.2)
    have h1 : 1 ≤ σ * p.2 := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hn
      rcases hσ with rfl | rfl <;> rcases hn with hn | hn <;> linarith
    refine ⟨(r (σ * p.2 - 1), p.1), Subtype.ext ?_⟩
    show c (p.1, σ * (1 + max (σ * p.2 - 1) 0)) = x
    rw [max_eq_left (by linarith), add_sub_cancel, ← mul_assoc, hσ2, one_mul]
    exact hp
  refine ⟨f, ⟨(hc.isEmbedding.comp hg).codRestrict N hside, ?_⟩, fun _ => rfl, hrange⟩
  have : range f = Subtype.val ⁻¹' (c '' {p | 0 < σ * p.2}) := by
    refine Subset.antisymm ?_ fun x ⟨p, hp, hpx⟩ => hrange x p hpx hp
    rintro _ ⟨q, rfl⟩
    refine ⟨_, ?_, rfl⟩
    show 0 < σ * (σ * (1 + q.1.1 0))
    rw [← mul_assoc, hσ2, one_mul]
    linarith [q.1.2]
  rw [this]
  exact (hc.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))).preimage
    continuous_subtype_val

/-- A half-space times finitely many tori is a 3-manifold whose boundary lies over that of the
half-space, seen along an open embedding. -/
theorem exists_chart_and_mem_boundary_of_halfSpace_prod {S : Set M} {N : Type*} [TopologicalSpace N]
    {k : ℕ} (eS : S ≃ₜ Fin k × (Circle × Circle)) {f : EuclideanHalfSpace 1 × S → N}
    (hf : IsOpenEmbedding f) (q : EuclideanHalfSpace 1 × S) :
    (∃ Φ : OpenPartialHomeomorph N (EuclideanHalfSpace 3), f q ∈ Φ.source) ∧
      (f q ∈ TopManifold.boundary 3 N ↔ q.1.1 0 = 0) := by
  have : SecondCountableTopology (EuclideanHalfSpace 1) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have hH : IsTopologicalManifold 1 (EuclideanHalfSpace 1) :=
    IsTopologicalManifold.of_chartedSpace
  have : SecondCountableTopology S := eS.secondCountableTopology
  have : T2Space S := eS.symm.t2Space
  refine ⟨(IsTopologicalManifold.prod (k := 1) (m := 2) hH (exists_chart_of_homeomorph_tori eS)
    ).exists_halfSpace_chart_apply hf q, ?_⟩
  rw [mem_boundary_iff_of_isOpenEmbedding hf,
    mem_boundary_prod_iff (k := 1) (m := 2) (y := q.1) (x := q.2)
      (hH.exists_halfSpace_chart q.1) (exists_chart_of_homeomorph_tori eS q.2), boundary_halfSpace]
  rfl

/-- A space covered without repetition by `m` and twice `k` tori is homeomorphic to
`m + (k + k)` tori. -/
theorem nonempty_homeomorph_tori_of_bijective {X A B : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace A] [TopologicalSpace B] {m k : ℕ} (eA : A ≃ₜ Fin m × (Circle × Circle))
    (eB : B ≃ₜ Fin k × (Circle × Circle)) {ψ : A ⊕ (B ⊕ B) → X} (hψc : Continuous ψ)
    (hψ : Function.Bijective ψ) :
    Nonempty (X ≃ₜ Fin (m + (k + k)) × (Circle × Circle)) := by
  have : CompactSpace A := eA.symm.compactSpace
  have : CompactSpace B := eB.symm.compactSpace
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψ) hψc).symm.trans <|
    (eA.sumCongr (eB.sumCongr eB)).trans <|
    ((Homeomorph.refl _).sumCongr ((Homeomorph.sumProdDistrib).symm.trans
      ((finSumFinEquiv (m := k) (n := k)).toHomeomorphOfDiscrete.prodCongr
        (Homeomorph.refl _)))).trans <|
    (Homeomorph.sumProdDistrib).symm.trans
      ((finSumFinEquiv (m := m) (n := k + k)).toHomeomorphOfDiscrete.prodCongr
        (Homeomorph.refl _))⟩

variable [T2Space M] [CompactSpace M]

/-- What is left on cutting a compact manifold with empty or toroidal boundary along tori is a
manifold with empty or toroidal boundary; away from the boundary it lies openly in `M`. -/
theorem cut_isManifold (hM : IsTopologicalManifold 3 M) (hbd : HasToroidalBoundary M)
    {S N : Set M} {k : ℕ} (eS : S ≃ₜ Fin k × (Circle × Circle)) (hN : IsCutAlong S N) :
    IsClosed N ∧ IsTopologicalManifold 3 ↥N ∧ HasToroidalBoundary ↥N ∧
      ∃ U : Set M, IsOpen U ∧ U ⊆ N ∧
        ∀ x : ↥N, x ∉ TopManifold.boundary 3 ↥N →
          (x : M) ∈ U ∧ (x : M) ∉ TopManifold.boundary 3 M := by
  obtain ⟨m, ⟨eM⟩⟩ := hbd
  obtain ⟨c, hc, -, hcl, hNdef⟩ := hN
  have hNc : IsClosed N := hNdef ▸
    (hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have : CompactSpace ↥N := isCompact_iff_compactSpace.1 hNc.isCompact
  have hcb : ∀ p, c p ∉ TopManifold.boundary 3 M := fun p h => by
    obtain ⟨Θ, hΘ⟩ := exists_chart_prod (k := 2) (m := 1) (y := p.1) (x := p.2)
      (exists_chart_of_homeomorph_tori eS p.1)
      ⟨((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
        ).symm.toHomeomorph.toOpenPartialHomeomorph, mem_univ _⟩
    exact notMem_boundary_of_mem_source Θ hΘ ((mem_boundary_iff_of_isOpenEmbedding hc p).1 h)
  -- the part away from the closed band
  set U := (c '' {p : S × ℝ | p.2 ∈ Icc (-1 : ℝ) 1})ᶜ
  have hUN : U ⊆ N :=
    hNdef ▸ compl_subset_compl.2 (image_mono fun p hp => Ioo_subset_Icc_self hp)
  have hUi : IsOpenEmbedding (Set.inclusion hUN) :=
    ⟨IsEmbedding.inclusion hUN, by
      rw [range_inclusion]; exact hcl.isOpen_compl.preimage continuous_subtype_val⟩
  have hUb : ∀ x : ↥N, (x : M) ∈ U →
      (x ∈ TopManifold.boundary 3 ↥N ↔ (x : M) ∈ TopManifold.boundary 3 M) := fun x hx => by
    rw [show x = Set.inclusion hUN ⟨x, hx⟩ from rfl, mem_boundary_iff_of_isOpenEmbedding hUi]
    exact (mem_boundary_iff_of_isOpenEmbedding hcl.isOpen_compl.isOpenEmbedding_subtypeVal
      (⟨x, hx⟩ : U)).symm
  have hUc : ∀ x : ↥N, (x : M) ∉ range c → (x : M) ∈ U := fun x hx ⟨p, _, hp⟩ => hx ⟨p, hp⟩
  -- the two sides of the band
  obtain ⟨f, hf, hfv, hfr⟩ := exists_bandSide hc hNdef (σ := 1) (Or.inl rfl)
  obtain ⟨g, hg, hgv, hgr⟩ := exists_bandSide hc hNdef (σ := -1) (Or.inr rfl)
  have hF := exists_chart_and_mem_boundary_of_halfSpace_prod eS hf
  have hG := exists_chart_and_mem_boundary_of_halfSpace_prod eS hg
  have hcov : ∀ x : ↥N, x ∈ range f ∨ x ∈ range g ∨ (x : M) ∉ range c := fun x => by
    by_cases hx : (x : M) ∈ range c
    · obtain ⟨p, hp⟩ := hx
      rcases lt_or_ge 0 p.2 with h | h
      · exact Or.inl (hfr x p hp (by linarith))
      · have : p.2 ≠ 0 := fun h0 => by
          have hx' : (x : M) ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := hNdef ▸ x.2
          exact hx' ⟨p, by simp [h0], hp⟩
        exact Or.inr (Or.inl (hgr x p hp (by linarith [lt_of_le_of_ne h this])))
    · exact Or.inr (Or.inr hx)
  refine ⟨hNc, isTopologicalManifold_of_compactSpace fun x => ?_, ⟨m + (k + k), ?_⟩, U,
    hcl.isOpen_compl, hUN, fun x hx => ?_⟩
  · rcases hcov x with ⟨q, rfl⟩ | ⟨q, rfl⟩ | hx
    · exact (hF q).1
    · exact (hG q).1
    · exact (hM.of_isOpen hcl.isOpen_compl).exists_halfSpace_chart_apply hUi ⟨x, hUc x hx⟩
  · -- the boundary
    have hbN : ∀ b : ↥(TopManifold.boundary 3 M), (b : M) ∈ N ∧ (b : M) ∉ range c := fun b =>
      ⟨hNdef ▸ fun ⟨p, _, hp⟩ => hcb p (hp ▸ b.2), fun ⟨p, hp⟩ => hcb p (hp ▸ b.2)⟩
    let z : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩
    have hz : ∀ q : EuclideanHalfSpace 1 × S, q.1.1 0 = 0 → q = (z, q.2) := fun q hq => by
      refine Prod.ext (Subtype.ext ?_) rfl
      ext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simpa [z] using hq
    refine nonempty_homeomorph_tori_of_bijective eM eS
      (ψ := Sum.elim
        (fun b => ⟨⟨b, (hbN b).1⟩, (hUb _ (hUc ⟨b, (hbN b).1⟩ (hbN b).2)).2 b.2⟩)
        (Sum.elim (fun s => ⟨f (z, s), (hF (z, s)).2.2 rfl⟩)
          fun s => ⟨g (z, s), (hG (z, s)).2.2 rfl⟩))
      (Continuous.sumElim (by fun_prop) (Continuous.sumElim
        ((hf.continuous.comp (by fun_prop)).subtype_mk _)
        ((hg.continuous.comp (by fun_prop)).subtype_mk _))) ⟨?_, ?_⟩
    · intro a a' h
      have h' := congrArg (fun w : ↥(TopManifold.boundary 3 ↥N) => ((w : ↥N) : M)) h
      rcases a with b | s | s <;> rcases a' with b' | s' | s' <;>
        simp only [Sum.elim_inl, Sum.elim_inr, hfv, hgv] at h'
      · exact congrArg Sum.inl (Subtype.ext h')
      · exact absurd ⟨_, h'.symm⟩ (hbN b).2
      · exact absurd ⟨_, h'.symm⟩ (hbN b).2
      · exact absurd ⟨_, h'⟩ (hbN b').2
      · exact congrArg (Sum.inr ∘ Sum.inl) (congrArg Prod.fst (hc.injective h') :)
      · have := congrArg Prod.snd (hc.injective h')
        norm_num [z] at this
      · exact absurd ⟨_, h'⟩ (hbN b').2
      · have := congrArg Prod.snd (hc.injective h')
        norm_num [z] at this
      · exact congrArg (Sum.inr ∘ Sum.inr) (congrArg Prod.fst (hc.injective h') :)
    · rintro ⟨x, hx⟩
      rcases hcov x with ⟨q, rfl⟩ | ⟨q, rfl⟩ | hxc
      · exact ⟨Sum.inr (Sum.inl q.2), Subtype.ext (congrArg f (hz q ((hF q).2.1 hx))).symm⟩
      · exact ⟨Sum.inr (Sum.inr q.2), Subtype.ext (congrArg g (hz q ((hG q).2.1 hx))).symm⟩
      · exact ⟨Sum.inl ⟨x, (hUb x (hUc x hxc)).1 hx⟩, rfl⟩
  · have hxU : (x : M) ∈ U := by
      rcases hcov x with ⟨q, rfl⟩ | ⟨q, rfl⟩ | hxc
      · rintro ⟨p, hp, hpq⟩
        rw [hfv] at hpq
        have he := congrArg Prod.snd (hc.injective hpq)
        have hq : 0 < q.1.1 0 := lt_of_le_of_ne q.1.2 fun h => hx ((hF q).2.2 h.symm)
        simp only [mem_ofPred_eq, mem_Icc] at hp
        linarith [hp.2]
      · rintro ⟨p, hp, hpq⟩
        rw [hgv] at hpq
        have he := congrArg Prod.snd (hc.injective hpq)
        have hq : 0 < q.1.1 0 := lt_of_le_of_ne q.1.2 fun h => hx ((hG q).2.2 h.symm)
        simp only [mem_ofPred_eq, mem_Icc] at hp
        linarith [hp.1]
      · exact hUc x hxc
    exact ⟨hxU, fun h => hx ((hUb x hxU).2 h)⟩

/-- The pieces of a compact manifold with empty or toroidal boundary cut along tori are finitely
many compact manifolds with empty or toroidal boundary, oriented by the manifold. -/
theorem cutPieces_of_isCutAlong (hM : IsTopologicalManifold 3 M) (hbd : HasToroidalBoundary M)
    {S N : Set M} {k : ℕ} (eS : S ≃ₜ Fin k × (Circle × Circle)) (hN : IsCutAlong S N) :
    {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x}.Finite ∧
    ∀ P ∈ {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      CompactSpace ↥P ∧ IsTopologicalManifold 3 ↥P ∧ HasToroidalBoundary ↥P ∧
        (Nonempty (ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) M)ᶜ) →
          Nonempty (ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥P)ᶜ)) := by
  obtain ⟨hNc, hNm, ⟨K, ⟨eN⟩⟩, U, hU, hUN, hint⟩ := cut_isManifold hM hbd eS hN
  have : CompactSpace ↥N := isCompact_iff_compactSpace.1 hNc.isCompact
  have := hNm.locallyPathConnectedSpace
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : ↥N => connectedComponent x)
      (fun x => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
    refine (t.finite_toSet.image fun y : ↥N => connectedComponentIn N y).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ (⟨x, hx⟩ : ↥N)))
    refine ⟨y, hy, connectedComponentIn_eq ?_⟩
    rw [connectedComponentIn_eq_image y.2]
    exact ⟨_, hxy, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    set P := connectedComponentIn N x with hP
    have hPN : P ⊆ N := connectedComponentIn_subset N x
    have hPeq : P = Subtype.val '' connectedComponent (⟨x, hx⟩ : ↥N) :=
      connectedComponentIn_eq_image hx
    have hι : IsOpenEmbedding (Set.inclusion hPN) :=
      ⟨IsEmbedding.inclusion hPN, by
        rw [range_inclusion]
        convert isOpen_connectedComponent (x := (⟨x, hx⟩ : ↥N)) using 1
        ext y
        rw [mem_ofPred_eq, hPeq, Subtype.val_injective.mem_set_image]⟩
    have hPc : IsClosed P := hPeq ▸
      hNc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    have : CompactSpace ↥P := isCompact_iff_compactSpace.1 hPc.isCompact
    refine ⟨inferInstance, hNm.of_isOpenEmbedding hι, ?_, fun ⟨μ⟩ => ?_⟩
    · let A : Set ↥(TopManifold.boundary 3 ↥N) :=
        Subtype.val ⁻¹' connectedComponent (⟨x, hx⟩ : ↥N)
      have hA : IsClopen A :=
        IsClopen.preimage ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
          continuous_subtype_val
      obtain ⟨j, ⟨eA⟩⟩ := nonempty_homeomorph_fin_prod_of_isClopen eN hA
      have hmemP : ∀ y : ↥N, y ∈ connectedComponent (⟨x, hx⟩ : ↥N) ↔ (y : M) ∈ P := fun y => by
        rw [hPeq, Subtype.val_injective.mem_set_image]
      refine ⟨j, ⟨Homeomorph.trans ?_ eA⟩⟩
      exact
        { toFun := fun y => ⟨⟨Set.inclusion hPN y.1,
              (mem_boundary_iff_of_isOpenEmbedding hι _).2 y.2⟩, (hmemP _).2 y.1.2⟩
          invFun := fun y => ⟨⟨(y.1.1 : M), (hmemP _).1 y.2⟩,
            (mem_boundary_iff_of_isOpenEmbedding hι _).1 y.1.2⟩
          left_inv := fun y => rfl
          right_inv := fun y => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
    · have hnb : ∀ y : ↥(TopManifold.boundary 3 ↥P)ᶜ,
          ((y : ↥P) : M) ∈ U ∧ ((y : ↥P) : M) ∉ TopManifold.boundary 3 M := fun y =>
        hint _ fun h => y.2 ((mem_boundary_iff_of_isOpenEmbedding hι _).1 h)
      let g : ↥(TopManifold.boundary 3 ↥P)ᶜ → ↥(TopManifold.boundary 3 M)ᶜ :=
        fun y => ⟨((y : ↥P) : M), (hnb y).2⟩
      have hg : IsOpenEmbedding g := by
        refine ⟨(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _
          fun y => (hnb y).2, ?_⟩
        obtain ⟨O, hO, hOP⟩ := isOpen_induced_iff.1 hι.isOpen_range
        have hr : range g = Subtype.val ⁻¹' (U ∩ O) := by
          ext y
          constructor
          · rintro ⟨w, rfl⟩
            refine ⟨(hnb w).1, ?_⟩
            exact (Set.ext_iff.1 hOP (Set.inclusion hPN (w : ↥P))).2 ⟨_, rfl⟩
          · rintro ⟨hyU, hyO⟩
            obtain ⟨w, hw⟩ := (Set.ext_iff.1 hOP ⟨(y : M), hUN hyU⟩).1 hyO
            have hwy : (w : M) = y := congrArg Subtype.val hw
            refine ⟨⟨w, fun hb => y.2 ?_⟩, Subtype.ext hwy⟩
            have hbN := (mem_boundary_iff_of_isOpenEmbedding hι w).2 hb
            rw [hw, show (⟨(y : M), hUN hyU⟩ : ↥N) = Set.inclusion hUN ⟨y, hyU⟩ from rfl,
              mem_boundary_iff_of_isOpenEmbedding (f := Set.inclusion hUN) ⟨IsEmbedding.inclusion _,
                by rw [range_inclusion]; exact hU.preimage continuous_subtype_val⟩,
              ← mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal] at hbN
            exact hbN
        rw [hr]
        exact (hU.inter hO).preimage continuous_subtype_val
      obtain ⟨ν, -⟩ := ROrientation.exists_map_eq g hg μ
      exact ⟨ν⟩

/-- The pieces of a torus decomposition of a compact 3-manifold with empty or toroidal boundary
are finitely many compact manifolds with empty or toroidal boundary, oriented by the manifold. -/
theorem cutPieces_of_isTorusDecomposition [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (hbd : HasToroidalBoundary M)
    {𝒯 : Set (Set M)} (h𝒯 : IsTorusDecomposition (𝓡∂ 3) 𝒯) {N : Set M}
    (hN : IsCutAlong (⋃₀ 𝒯) N)
    (μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) M)ᶜ) :
    {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x}.Finite ∧
    ∀ P ∈ {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      CompactSpace ↥P ∧ IsTopologicalManifold 3 ↥P ∧ HasToroidalBoundary ↥P ∧
        Nonempty (ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥P)ᶜ) := by
  obtain ⟨hfin, hdis, htor, -⟩ := h𝒯
  have : Fintype 𝒯 := hfin.fintype
  let e := Fintype.equivFin 𝒯
  choose f hf hfr using fun T : 𝒯 => (htor T.1 T.2).1
  let φ : Fin (Fintype.card 𝒯) × (Circle × Circle) → ↥(⋃₀ 𝒯) := fun p =>
    ⟨f (e.symm p.1) p.2, _, (e.symm p.1).2, (Set.ext_iff.1 (hfr _) _).1 ⟨p.2, rfl⟩⟩
  have hφc : Continuous φ := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun i => ?_) _
    exact (hf (e.symm i)).isEmbedding.continuous
  have hφ : Function.Bijective φ := by
    refine ⟨fun p q hpq => ?_, ?_⟩
    · have h' : f (e.symm p.1) p.2 = f (e.symm q.1) q.2 := congrArg Subtype.val hpq
      by_cases hij : (e.symm p.1 : Set M) = (e.symm q.1 : Set M)
      · have hij' := e.symm.injective (Subtype.ext hij)
        rw [hij'] at h'
        exact Prod.ext hij' ((hf _).isEmbedding.injective h')
      · exact absurd ((Set.ext_iff.1 (hfr _) _).1 ⟨p.2, h'⟩)
          (fun hm => disjoint_left.1 (hdis (e.symm p.1).2 (e.symm q.1).2 hij) hm
            ((Set.ext_iff.1 (hfr _) _).1 ⟨q.2, rfl⟩))
    · rintro ⟨y, T, hT, hy⟩
      obtain ⟨p, hp⟩ := (Set.ext_iff.1 (hfr ⟨T, hT⟩) y).2 hy
      exact ⟨(e ⟨T, hT⟩, p), Subtype.ext (by simp only [φ, e.symm_apply_apply]; exact hp)⟩
  obtain ⟨h₁, h₂⟩ := cutPieces_of_isCutAlong (IsTopologicalManifold.of_chartedSpace) hbd
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ) hφc).symm hN
  exact ⟨h₁, fun P hP => let ⟨a, b, c, d⟩ := h₂ P hP; ⟨a, b, c, d ⟨μ⟩⟩⟩

end Manifold3.GromovThurston
