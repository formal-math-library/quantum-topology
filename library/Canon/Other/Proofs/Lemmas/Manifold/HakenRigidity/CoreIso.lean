import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.BandInduces
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.CoreIso
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfGroupIso
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SideSigns
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred.FibreClass
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.SurfaceCover
import Canon.Other.Proofs.Lemmas.Topology.BandInjective
import Canon.Other.Proofs.Manifold.ThreeManifold.Peripheral

/-!
# The cores of corresponding surfaces in closed manifolds

Two closed 3-manifolds with an isomorphism of fundamental groups are cut along π₁-injective
surfaces, connected on the first, labelled by the edges of one tree compatibly with the
isomorphism. The stabilisers of a common edge give an isomorphism of the groups of the surfaces,
and a homeomorphism of the surfaces inducing it gives a correspondence of the path classes of the
two cores along the two copies of the surface: the base point lies on the surface, as there is no
boundary. A map that extends the homeomorphism over the band and induces the correspondence on the
cores induces the isomorphism.

## Main results

* `Canon.Labelling.exists_mulEquiv_of_edge_eq`
* `Canon.SurfaceBand.exists_core_boundaryPathIso_of_edge`
* `Canon.SurfaceBand.exists_core_boundaryPathIso_of_tree`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic renaming Quotient.mk → cls

namespace Canon

/-- The inclusion of a subset. -/
private abbrev sub {X : Type*} [TopologicalSpace X] (s : Set X) : C(s, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Loops read from the start of a class. -/
private def loopAt {X : Type*} [TopologicalSpace X] {x₀ x : X} (q : Quotient x₀ x) :
    FundamentalGroup X x ≃* FundamentalGroup X x₀ where
  toEquiv := conjClassEquiv q.symm q.symm
  map_mul' γ δ := conjClassEquiv_trans _ _ _ δ γ

private theorem loopAt_apply {X : Type*} [TopologicalSpace X] {x₀ x : X} (q : Quotient x₀ x)
    (γ : Quotient x x) :
    loopAt q (FundamentalGroup.fromPath γ) = FundamentalGroup.fromPath (q.trans (γ.trans q.symm)) :=
  congrArg (fun r => Quotient.trans r (γ.trans q.symm)) (by
    induction q using Path.Homotopic.Quotient.ind with | mk a => ?_
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm])

private theorem loopAt_trans {X : Type*} [TopologicalSpace X] {x₀ x : X} (q : Quotient x₀ x)
    (γ : FundamentalGroup X x) : (loopAt q γ).toPath.trans q = q.trans γ.toPath := by
  show (loopAt q (FundamentalGroup.fromPath γ.toPath)).toPath.trans q = _
  rw [loopAt_apply]
  show (q.trans (γ.toPath.trans q.symm)).trans q = _
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

private theorem label_congr {X : Type*} [TopologicalSpace X] {x₀ : X} {V : Type*}
    {act : FundamentalGroup X x₀ → V → V} {W : Set X} (L : Labelling act W) {x z w : X}
    (h : z = w) (hz : z ∈ W) (hw : w ∈ W) (q : Quotient x₀ x) (η : Path x z) (η' : Path x w)
    (he : ∀ s, η s = η' s) :
    L.toFun z hz (q.trans (cls η)) = L.toFun w hw (q.trans (cls η')) := by
  subst h
  rw [Path.ext (funext he)]

private theorem trans_conj {X : Type*} [TopologicalSpace X] {o a x y c : X} (q : Quotient o a)
    (f : Quotient x a) (γ : Quotient x y) (h : Quotient y c) :
    (q.trans f.symm).trans γ = (q.trans (conjClassEquiv f h γ)).trans h.symm := by
  show _ = (q.trans (f.symm.trans (γ.trans h))).trans h.symm
  simp [Path.Homotopic.Quotient.trans_assoc]

universe u v

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {F : Set M}
  {S : Set N} {x₀ : M} {y₀ : N} (e : FundamentalGroup M x₀ ≃* FundamentalGroup N y₀) {V : Type*}
  [MulAction (FundamentalGroup M x₀) V] [MulAction (FundamentalGroup N y₀) V]
  {Lc : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Fᶜ}
  {Ls : Labelling (fun (g : FundamentalGroup M x₀) (p : V × V) => g • p) F}
  {Lc' : Labelling (fun (g : FundamentalGroup N y₀) (v : V) => g • v) Sᶜ}
  {Ls' : Labelling (fun (g : FundamentalGroup N y₀) (p : V × V) => g • p) S}

/-- A loop lies in the image of the group of the surface exactly when it fixes the edge. -/
private theorem mem_range_iff_smul_eq
    (hfibre : ∀ x (hx : x ∈ F) q y (hy : y ∈ F) q',
      s((Ls.toFun y hy q').1, (Ls.toFun y hy q').2) =
          s((Ls.toFun x hx q).1, (Ls.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ F) ∧ q' = q.trans (cls η))
    (x : F) (q : Quotient x₀ (x : M)) (h : FundamentalGroup M x₀) :
    h ∈ ((loopAt q).toMonoidHom.comp (FundamentalGroup.map (sub F) x)).range ↔
      h • Ls.toFun x x.2 q = Ls.toFun x x.2 q := by
  obtain ⟨γ, rfl⟩ := (loopAt q).surjective h
  have h1 := Labelling.exists_surface_class_iff hfibre x x q γ.toPath
  rw [← loopAt_trans, Ls.map_loop] at h1
  rw [eq_comm, ← inv_smul_eq_iff]
  refine Iff.trans ⟨?_, ?_⟩ h1
  · rintro ⟨δ, hδ⟩
    exact ⟨δ, (loopAt q).injective hδ⟩
  · rintro ⟨δ, hδ⟩
    exact ⟨δ, congrArg (loopAt q) hδ⟩

/-- The groups of two π₁-injective surfaces at classes with one edge, carried into those of the
manifolds, correspond under an isomorphism that respects the labels. -/
theorem Labelling.exists_mulEquiv_of_edge_eq (he : ∀ g (v : V), e g • v = g • v)
    (hinj : ∀ x : F, Injective (FundamentalGroup.map (sub F) x))
    (hinj' : ∀ y : S, Injective (FundamentalGroup.map (sub S) y))
    (hfibre : ∀ x (hx : x ∈ F) q y (hy : y ∈ F) q',
      s((Ls.toFun y hy q').1, (Ls.toFun y hy q').2) =
          s((Ls.toFun x hx q).1, (Ls.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ F) ∧ q' = q.trans (cls η))
    (hfibre' : ∀ x (hx : x ∈ S) q y (hy : y ∈ S) q',
      s((Ls'.toFun y hy q').1, (Ls'.toFun y hy q').2) =
          s((Ls'.toFun x hx q).1, (Ls'.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ S) ∧ q' = q.trans (cls η))
    (x : F) (q : Quotient x₀ (x : M)) (y : S) (q' : Quotient y₀ (y : N))
    (hedge : s((Ls.toFun x x.2 q).1, (Ls.toFun x x.2 q).2) =
      s((Ls'.toFun y y.2 q').1, (Ls'.toFun y y.2 q').2)) :
    ∃ ψ : FundamentalGroup F x ≃* FundamentalGroup S y, ∀ α : Quotient x x,
      e (FundamentalGroup.fromPath (q.trans ((α.map ⟨Subtype.val, continuous_subtype_val⟩).trans
          q.symm))) =
        FundamentalGroup.fromPath (q'.trans
          (((ψ (FundamentalGroup.fromPath α)).toPath.map
            ⟨Subtype.val, continuous_subtype_val⟩).trans q'.symm)) := by
  set j := (loopAt q).toMonoidHom.comp (FundamentalGroup.map (sub F) x)
  set j' := (loopAt q').toMonoidHom.comp (FundamentalGroup.map (sub S) y)
  have hj : Injective j := (loopAt q).injective.comp (hinj x)
  have hj' : Injective j' := (loopAt q').injective.comp (hinj' y)
  have hfix : ∀ h, e h • Ls'.toFun y y.2 q' = Ls'.toFun y y.2 q' ↔
      h • Ls.toFun x x.2 q = Ls.toFun x x.2 q := fun h => by
    rcases Sym2.eq_iff.1 hedge with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, he, ← e₁, ← e₂]
    exact and_comm
  have hrange : j.range.map e.toMonoidHom = j'.range := by
    ext k
    obtain ⟨h, rfl⟩ := e.surjective k
    rw [mem_range_iff_smul_eq hfibre', hfix, ← mem_range_iff_smul_eq hfibre]
    exact Subgroup.mem_map_iff_mem e.injective
  let ψ := (MonoidHom.ofInjective hj).trans ((e.subgroupMap j.range).trans
    ((MulEquiv.subgroupCongr hrange).trans (MonoidHom.ofInjective hj').symm))
  refine ⟨ψ, fun α => ?_⟩
  refine (congrArg e (loopAt_apply q _).symm).trans (Eq.trans ?_ (loopAt_apply q' _))
  show e (j (FundamentalGroup.fromPath α)) = j' (ψ (FundamentalGroup.fromPath α))
  exact (MonoidHom.apply_ofInjective_symm hj' (MulEquiv.subgroupCongr hrange
    (e.subgroupMap j.range (MonoidHom.ofInjective hj (FundamentalGroup.fromPath α))))).symm

/-- A map induces an isomorphism when it does so on the loops at one point, read along classes to
the point and to its image. -/
private theorem induces_of_loops (Φ : C(M, N)) {x : M} {w : N} (q : Quotient x₀ x)
    (κ : Quotient y₀ w) (h : Φ x = w)
    (hl : ∀ ℓ : FundamentalGroup M x, e (loopAt q ℓ) =
      loopAt κ (FundamentalGroup.fromPath ((ℓ.toPath.map Φ).cast h.symm h.symm))) :
    InducesOnFundamentalGroup Φ e.toMonoidHom := by
  subst h
  induction q using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction κ using Path.Homotopic.Quotient.ind with | mk k => ?_
  refine ⟨(a.map Φ.continuous).trans k.symm, fun γ => ?_⟩
  obtain ⟨ℓ, rfl⟩ := (loopAt (cls a)).surjective γ
  refine (hl ℓ).trans ?_
  rw [loopAt_apply, show loopAt (cls a) ℓ = _ from loopAt_apply _ ℓ.toPath]
  show _ = (cls ((a.map Φ.continuous).trans k.symm)).symm.trans
    ((((cls a).trans (ℓ.toPath.trans (cls a).symm)).map Φ).trans
      (cls ((a.map Φ.continuous).trans k.symm)))
  generalize ℓ.toPath = L
  induction L using Path.Homotopic.Quotient.ind with | mk l => ?_
  simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.trans_symm, Path.symm_symm,
    Path.Homotopic.Quotient.cast_rfl_rfl]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.map_symm, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm]
  have hc : ∀ {u v w : N} (A : Quotient u v) (B : Quotient v w), A.symm.trans (A.trans B) = B :=
    fun A B => by
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
  rw [hc, hc]

namespace SurfaceBand

variable {A₀ : Set M} {A₀' : Set N} {T : SimpleGraph V}

/-- A homeomorphism of the surfaces that induces the isomorphism at an edge gives a
correspondence of the path classes of the cores along the two copies of the surface. -/
theorem exists_core_boundaryPathIso_of_edge [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] (hM : manifoldInterior 3 M = univ) (hN : manifoldInterior 3 N = univ)
    (u : SurfaceBand A₀ F) (u' : SurfaceBand A₀' S) (hA : A₀ = ∅) (hA' : A₀' = ∅)
    (hF : IsPathConnected F) (hinj : ∀ x : F, Injective (FundamentalGroup.map (sub F) x))
    (hinj' : ∀ y : S, Injective (FundamentalGroup.map (sub S) y))
    (he : ∀ g (v : V), e g • v = g • v) (hT : T.IsTree)
    (hadj : ∀ x hx q, T.Adj (Ls.toFun x hx q).1 (Ls.toFun x hx q).2) (hsides : Lc.HasSides Ls)
    (hfibre : ∀ x (hx : x ∈ F) q y (hy : y ∈ F) q',
      s((Ls.toFun y hy q').1, (Ls.toFun y hy q').2) =
          s((Ls.toFun x hx q).1, (Ls.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ F) ∧ q' = q.trans (cls η))
    (hadj' : ∀ x hx q, T.Adj (Ls'.toFun x hx q).1 (Ls'.toFun x hx q).2)
    (hsides' : Lc'.HasSides Ls')
    (hfibre' : ∀ x (hx : x ∈ S) q y (hy : y ∈ S) q',
      s((Ls'.toFun y hy q').1, (Ls'.toFun y hy q').2) =
          s((Ls'.toFun x hx q).1, (Ls'.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ S) ∧ q' = q.trans (cls η))
    (g : F ≃ₜ S) (x₁ : F) (q : Quotient x₀ (x₁ : M)) (κ : Quotient y₀ (g x₁ : N))
    (hedge : s((Ls.toFun x₁ x₁.2 q).1, (Ls.toFun x₁ x₁.2 q).2) =
      s((Ls'.toFun (g x₁) (g x₁).2 κ).1, (Ls'.toFun (g x₁) (g x₁).2 κ).2))
    (hconj : ∀ α : Quotient x₁ x₁,
      e (FundamentalGroup.fromPath (q.trans ((α.map ⟨Subtype.val, continuous_subtype_val⟩).trans
          q.symm))) =
        FundamentalGroup.fromPath (κ.trans (((α.map (g : C(F, S))).map
          ⟨Subtype.val, continuous_subtype_val⟩).trans κ.symm))) :
    ∃ (δ : Bool) (b : u.edge ≃ₜ u'.edge),
      (∀ z, |(z.2 : ℝ)| = 1 → ∀ hz : u.band z ∈ u.edge,
        (b ⟨u.band z, hz⟩ : N) = u'.band (g z.1, turn δ z.2)) ∧
      ∃ Θc : BoundaryPathIso (ContinuousMap.inclusion u.edge_subset_core)
        (ContinuousMap.inclusion u'.edge_subset_core) (b : C(u.edge, u'.edge)),
      ∀ Φ : C(M, N), (∀ z, |(z.2 : ℝ)| ≤ 1 → Φ (u.band z) = u'.band (g z.1, turn δ z.2)) →
        (∀ (x y : u.edge) (γ : Quotient (ContinuousMap.inclusion u.edge_subset_core x)
          (ContinuousMap.inclusion u.edge_subset_core y)) (hx : Φ x = b x) (hy : Φ y = b y),
          ((γ.map ⟨Subtype.val, continuous_subtype_val⟩).map Φ) =
            ((Θc.toEquiv x y γ).map ⟨Subtype.val, continuous_subtype_val⟩).cast hx hy) →
        InducesOnFundamentalGroup Φ e.toMonoidHom := by
  classical
  subst hA hA'
  have hMm := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have hNm := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hN
  have := hMm.locallyPathConnectedSpace
  have := hNm.locallyPathConnectedSpace
  have : PathConnectedSpace F := isPathConnected_iff_pathConnectedSpace.1 hF
  obtain ⟨W, _, p, hp⟩ := hMm.exists_isUniversalCover
  obtain ⟨W', _, p', hp'⟩ := hNm.exists_isUniversalCover
  -- the correspondence along the surface
  let φ : FundamentalGroup M x₁ ≃* FundamentalGroup N (g x₁) :=
    (loopAt q).trans (e.trans (loopAt κ).symm)
  obtain ⟨Θ, hΘ⟩ := exists_boundaryPathIso (i := sub F) (i' := sub S) (b := (g : C(F, S))) x₁ φ
    fun α => (loopAt κ).symm_apply_eq.2 ((congrArg e (loopAt_apply q _)).trans
      ((hconj α.toPath).trans (loopAt_apply κ _).symm))
  -- the vertices out of the surface
  let L : ∀ (z : F × Icc (-2 : ℝ) 2), (z.2 : ℝ) ≠ 0 → Quotient x₀ (z.1 : M) → V := fun z hz r =>
    Lc.toFun (u.band z) (fun h => hz ((u.band_mem_iff_mem z).1 h)) (r.trans (cls (u.outPath z)))
  let L' : ∀ (z : S × Icc (-2 : ℝ) 2), (z.2 : ℝ) ≠ 0 → Quotient y₀ (z.1 : N) → V := fun z hz r =>
    Lc'.toFun (u'.band z) (fun h => hz ((u'.band_mem_iff_mem z).1 h))
      (r.trans (cls (u'.outPath z)))
  let p1 : Icc (-2 : ℝ) 2 := ⟨1, by norm_num⟩
  let m1 : Icc (-2 : ℝ) 2 := ⟨-1, by norm_num⟩
  let δ : Bool := decide (L' (g x₁, p1) one_ne_zero κ = L (x₁, p1) one_ne_zero q)
  have hturn : ∀ t : Icc (-2 : ℝ) 2, |(t : ℝ)| = 1 → (turn δ t : ℝ) ≠ 0 := fun t ht h => by
    simp [← abs_turn δ, h] at ht
  have hL' : ∀ {t t' : Icc (-2 : ℝ) 2} (ht : (t : ℝ) ≠ 0) (ht' : (t' : ℝ) ≠ 0), t = t' →
      L' (g x₁, t) ht κ = L' (g x₁, t') ht' κ := by
    rintro t _ ht ht' rfl
    rfl
  have hbase : ∀ (t : Icc (-2 : ℝ) 2) (ht : |(t : ℝ)| = 1) (ht0 : (t : ℝ) ≠ 0),
      L' (g x₁, turn δ t) (hturn t ht) κ = L (x₁, t) ht0 q := by
    have hs := u.sym2_label_outPath u.isClosed_surface.isCompact hsides
      (fun x hx r => (hadj x hx r).ne) x₁ q
    have hs' := u'.sym2_label_outPath u'.isClosed_surface.isCompact hsides'
      (fun x hx r => (hadj' x hx r).ne) (g x₁) κ
    rw [← hedge] at hs'
    have hpair : s(L' (g x₁, p1) one_ne_zero κ, L' (g x₁, m1) (neg_ne_zero.2 one_ne_zero) κ) =
        s(L (x₁, p1) one_ne_zero q, L (x₁, m1) (neg_ne_zero.2 one_ne_zero) q) := hs'.trans hs.symm
    intro t ht ht0
    have htt : t = p1 ∨ t = m1 := ((abs_eq one_pos.le).1 ht).imp Subtype.ext Subtype.ext
    by_cases hd : L' (g x₁, p1) one_ne_zero κ = L (x₁, p1) one_ne_zero q
    · have hd' : δ = true := decide_eq_true hd
      have htr : turn δ t = t := Subtype.ext (by simp [turn, hd'])
      refine (hL' _ ht0 htr).trans ?_
      rcases htt with rfl | rfl
      · exact hd
      · rcases Sym2.eq_iff.1 hpair with ⟨-, h⟩ | ⟨h, h'⟩
        exacts [h, h'.trans (hd.symm.trans h)]
    · have hd' : δ = false := decide_eq_false hd
      have hsw := (Sym2.eq_iff.1 hpair).resolve_left fun h => hd h.1
      rcases htt with rfl | rfl
      · exact (hL' _ (neg_ne_zero.2 one_ne_zero)
          (Subtype.ext (by simp [turn, hd', p1, m1]))).trans hsw.2
      · exact (hL' _ one_ne_zero (Subtype.ext (by simp [turn, hd', p1, m1]))).trans hsw.1
  -- the labels agree along the correspondence
  have hlab : ∀ (a : F) (γ : Quotient (x₁ : M) a) (t : Icc (-2 : ℝ) 2) (ht : |(t : ℝ)| = 1)
      (ht0 : (t : ℝ) ≠ 0), L' (g a, turn δ t) (hturn t ht) (κ.trans (Θ.toEquiv x₁ a γ)) =
        L (a, t) ht0 (q.trans γ) := by
    intro a γ t ht ht0
    let α : Path x₁ a := PathConnectedSpace.somePath x₁ a
    let ℓ : FundamentalGroup M x₁ :=
      FundamentalGroup.fromPath (γ.trans ((cls α).map (sub F)).symm)
    have hγ : γ = ℓ.toPath.trans ((cls α).map (sub F)) := by
      show γ = (γ.trans _).trans _
      simp [Path.Homotopic.Quotient.trans_assoc]
    have h1 : q.trans γ = (loopAt q ℓ).toPath.trans (q.trans ((cls α).map (sub F))) := by
      rw [← Path.Homotopic.Quotient.trans_assoc, loopAt_trans,
        Path.Homotopic.Quotient.trans_assoc, ← hγ]
    have h2 : κ.trans (Θ.toEquiv x₁ a γ) = (e (loopAt q ℓ)).toPath.trans
        (κ.trans (((cls α).map (g : C(F, S))).map (sub S))) := by
      rw [← Path.Homotopic.Quotient.trans_assoc,
        show e (loopAt q ℓ) = loopAt κ (φ ℓ) from ((loopAt κ).apply_symm_apply _).symm,
        loopAt_trans, Path.Homotopic.Quotient.trans_assoc]
      refine congrArg κ.trans ?_
      conv_lhs => rw [hγ]
      rw [Θ.map_trans, Θ.map_boundary]
      exact congrArg (fun r => Quotient.trans r _) (hΘ ℓ.toPath)
    show Lc'.toFun _ _ ((κ.trans _).trans _) = Lc.toFun _ _ ((q.trans γ).trans _)
    rw [h1, h2, Path.Homotopic.Quotient.trans_assoc (loopAt q ℓ).toPath, Lc.map_loop,
      Path.Homotopic.Quotient.trans_assoc (e _).toPath, Lc'.map_loop]
    show (e (loopAt q ℓ))⁻¹ • _ = (loopAt q ℓ)⁻¹ • _
    rw [← map_inv, he]
    refine congrArg _ ?_
    exact (u'.label_outPath Lc' (α.map g.continuous) _ (hturn t ht) κ).trans
      ((hbase t ht ht0).trans (u.label_outPath Lc α t ht0 q).symm)
  -- the two copies
  have hedge₁ : u.edge = u.band '' {z | |(z.2 : ℝ)| = 1} := by simp [edge]
  have hedge₂ : u'.edge = u'.band '' {z | |(z.2 : ℝ)| = 1} := by simp [edge]
  let B := bandMap g (IsLocallyConstant.const δ)
  let R := u.isClosedEmbedding.isEmbedding.homeomorphImage {z | |(z.2 : ℝ)| = 1}
  let R' := u'.isClosedEmbedding.isEmbedding.homeomorphImage {z | |(z.2 : ℝ)| = 1}
  let b : u.edge ≃ₜ u'.edge := (Homeomorph.setCongr hedge₁).trans (R.symm.trans
    ((B.subtype fun z => (congrArg (· = (1 : ℝ)) (abs_turn δ z.2)).symm.to_iff).trans
      (R'.trans (Homeomorph.setCongr hedge₂.symm))))
  let co : C(u.edge, F × Icc (-2 : ℝ) 2) :=
    ⟨fun z => (R.symm (Homeomorph.setCongr hedge₁ z)).1, by fun_prop⟩
  have hco : ∀ z : u.edge, u.band (co z) = z := fun z =>
    congrArg Subtype.val (R.apply_symm_apply (Homeomorph.setCongr hedge₁ z))
  have hco1 : ∀ z, |((co z).2 : ℝ)| = 1 := fun z => (R.symm (Homeomorph.setCongr hedge₁ z)).2
  have hb : ∀ z : u.edge, (b z : N) = u'.band (g (co z).1, turn δ (co z).2) := fun z => rfl
  refine ⟨δ, b, fun z hz hze => ?_, ?_⟩
  · rw [hb, u.isClosedEmbedding.injective (hco ⟨_, hze⟩)]
  -- squeezed onto the surface
  let r : C(u.edge, F) := ⟨fun z => (co z).1, by fun_prop⟩
  have hin : ∀ w : I × u.edge, (1 - (w.1 : ℝ)) * (co w.2).2 ∈ Icc (-2 : ℝ) 2 := fun w => by
    refine abs_le.1 ?_
    rw [abs_mul, hco1, mul_one, abs_of_nonneg (sub_nonneg.2 w.1.2.2)]
    linarith [w.1.2.1]
  let H : ContinuousMap.Homotopy (sub u.edge) ((sub F).comp r) :=
    { toFun := fun w => u.band ((co w.2).1, ⟨_, hin w⟩)
      continuous_toFun := u.isClosedEmbedding.continuous.comp ((by fun_prop :
        Continuous fun w : I × u.edge => (co w.2).1).prodMk (Continuous.subtype_mk (by fun_prop) _))
      map_zero_left := fun z => by
        refine Eq.trans ?_ (hco z)
        exact congrArg u.band (Prod.ext rfl (Subtype.ext (by simp)))
      map_one_left := fun z => Eq.trans
        (congrArg (fun s => u.band ((co z).1, s)) (Subtype.ext (by simp))) (u.band_zero _) }
  have hin' : ∀ w : I × u.edge, (1 - (w.1 : ℝ)) * turn δ (co w.2).2 ∈ Icc (-2 : ℝ) 2 := fun w => by
    refine abs_le.1 ?_
    rw [abs_mul, abs_turn, hco1, mul_one, abs_of_nonneg (sub_nonneg.2 w.1.2.2)]
    linarith [w.1.2.1]
  have hcont : Continuous fun w : I × u.edge => ((B (co w.2)).2 : ℝ) := by fun_prop
  let H' : ContinuousMap.Homotopy ((sub u'.edge).comp (b : C(u.edge, u'.edge)))
      ((sub S).comp ((g : C(F, S)).comp r)) :=
    { toFun := fun w => u'.band (g (co w.2).1, ⟨_, hin' w⟩)
      continuous_toFun := u'.isClosedEmbedding.continuous.comp ((by fun_prop :
        Continuous fun w : I × u.edge => g (co w.2).1).prodMk (Continuous.subtype_mk
          (((continuous_const (y := (1 : ℝ))).sub
            (continuous_subtype_val.comp continuous_fst)).mul hcont) _))
      map_zero_left := fun z => by
        refine Eq.trans ?_ (hb z).symm
        exact congrArg u'.band (Prod.ext rfl (Subtype.ext (by simp)))
      map_one_left := fun z => Eq.trans
        (congrArg (fun s => u'.band (g (co z).1, s)) (Subtype.ext (by simp))) (u'.band_zero _) }
  let Θ₂ := Θ.pullback (j := sub u.edge) (j' := sub u'.edge) (b₂ := (b : C(_, _))) r H H'
  -- the classes of the cores correspond
  have hinjc : ∀ x y, Injective fun γ : Quotient (ContinuousMap.inclusion u.edge_subset_core x)
      (ContinuousMap.inclusion u.edge_subset_core y) => γ.map (sub u.core) := fun x y =>
    u.injective_map_core (exists_simplyConnected_nhds_of_manifoldInterior hM) hinj _ _
  have hinjc' : ∀ x y, Injective fun γ : Quotient (ContinuousMap.inclusion u'.edge_subset_core
    (b x))
      (ContinuousMap.inclusion u'.edge_subset_core (b y)) => γ.map (sub u'.core) := fun x y =>
    u'.injective_map_core (exists_simplyConnected_nhds_of_manifoldInterior hN) hinj' _ _
  suffices hrange : ∀ (x y : u.edge) (γ : Quotient (x : M) (y : M)),
      (∃ δ : Quotient (ContinuousMap.inclusion u.edge_subset_core x)
        (ContinuousMap.inclusion u.edge_subset_core y), δ.map (sub u.core) = γ) ↔
        ∃ δ : Quotient (ContinuousMap.inclusion u'.edge_subset_core (b x))
          (ContinuousMap.inclusion u'.edge_subset_core (b y)),
          δ.map (sub u'.core) = Θ₂.toEquiv x y γ by
    have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    let Θc := BoundaryPathIso.restrict (k := sub u.core) (k' := sub u'.core)
      (j := ContinuousMap.inclusion u.edge_subset_core)
      (j' := ContinuousMap.inclusion u'.edge_subset_core) Θ₂ hinjc hinjc' hrange
    refine ⟨Θc, fun Φ hband hcore => ?_⟩
    have hΦ : ∀ v : F, Φ v = g v := fun v => by
      rw [← u.band_zero v, hband _ (by simp)]
      exact Eq.trans (congrArg (fun r => u'.band (g v, r)) (Subtype.ext (by simp [turn])))
        (u'.band_zero _)
    have hle : ∀ (s : I) (t : Icc (-2 : ℝ) 2), |(t : ℝ)| = 1 → |(s : ℝ) * t| ≤ 1 := fun s t ht => by
      rw [abs_mul, ht, mul_one, abs_of_nonneg s.2.1]
      exact s.2.2
    have hΘΦ := u.toEquiv_eq_map_of_core Θ Φ hΦ fun a c ha hc η hη => by
      let x : u.edge := ⟨u.band a, hedge₁.ge ⟨a, ha, rfl⟩⟩
      let y : u.edge := ⟨u.band c, hedge₁.ge ⟨c, hc, rfl⟩⟩
      have hxa : co x = a := u.isClosedEmbedding.injective (hco x)
      have hyc : co y = c := u.isClosedEmbedding.injective (hco y)
      have hbx : ∀ z : u.edge, Φ z = b z := fun z => by
        rw [hb, ← hband _ (hco1 z).le, hco]
      let ε : Path (ContinuousMap.inclusion u.edge_subset_core x)
          (ContinuousMap.inclusion u.edge_subset_core y) :=
        ⟨⟨fun t => ⟨η t, hη t⟩, by fun_prop⟩, Subtype.ext η.source, Subtype.ext η.target⟩
      have h2 : Θ₂.toEquiv x y (cls η) = ((cls η).map Φ).cast (hbx x).symm (hbx y).symm := by
        have h := hcore x y (cls ε) (hbx x) (hbx y)
        erw [Equiv.apply_ofInjective_symm (hinjc' x y)] at h
        rw [show (cls ε).map (sub u.core) = cls η from congrArg cls (Path.ext rfl)] at h
        refine Eq.trans ?_ (congrArg (fun r => Quotient.cast r (hbx x).symm (hbx y).symm) h).symm
        exact ((congrArg (Θ₂.toEquiv x y) (congrArg cls (Path.ext rfl))).trans
          (Path.Homotopic.Quotient.cast_rfl_rfl _).symm).trans
          (Path.Homotopic.Quotient.cast_cast ..).symm
      have h3 : Θ.toEquiv (r x) (r y) (conjClassEquiv (cls (H.evalAt x)) (cls (H.evalAt y))
        (cls η)) =
          conjClassEquiv (cls (H'.evalAt x)) (cls (H'.evalAt y)) (Θ₂.toEquiv x y (cls η)) :=
        ((conjClassEquiv _ _).apply_symm_apply _).symm
      rw [h2] at h3
      have key : ∀ (a' c' : F × Icc (-2 : ℝ) 2), a' = a → c' = c →
          (∀ (η₁ : Path (u.band a') (u.band c')), (∀ t, η₁ t = η t) →
            Θ.toEquiv a'.1 c'.1 (u.throughPath a' c' (cls η₁)) =
              ((u.throughPath a' c' (cls η₁)).map Φ).cast (hΦ a'.1).symm (hΦ c'.1).symm) →
          Θ.toEquiv a.1 c.1 (u.throughPath a c (cls η)) =
            ((u.throughPath a c (cls η)).map Φ).cast (hΦ a.1).symm (hΦ c.1).symm := by
        rintro a' c' rfl rfl h
        exact h η fun t => rfl
      refine key _ _ hxa hyc fun η₁ hη₁ => ?_
      refine Eq.trans (congrArg (Θ.toEquiv (r x) (r y)) ?_) (h3.trans ?_)
      · show (cls (u.outPath (co x))).trans ((cls η₁).trans (cls (u.outPath (co y))).symm) =
          (cls (H.evalAt x)).symm.trans ((cls η).trans (cls (H.evalAt y)))
        simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
        refine congrArg cls (Path.ext (funext fun t => ?_))
        simp only [Path.trans_apply, Path.symm_apply, hη₁]
        split_ifs
        · exact congrArg u.band (Prod.ext rfl (Subtype.ext (by simp)))
        · rfl
        · exact congrArg u.band (Prod.ext rfl (Subtype.ext (by simp)))
      · show (cls (H'.evalAt x)).symm.trans ((((cls η).map Φ).cast (hbx x).symm (hbx y).symm).trans
          (cls (H'.evalAt y))) = ((u.throughPath (co x) (co y) (cls η₁)).map Φ).cast _ _
        simp only [throughPath, ← Path.Homotopic.Quotient.mk_symm,
          ← Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.Quotient.mk_map]
        refine congrArg cls (Path.ext (funext fun t => ?_))
        simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply,
          Path.symm_apply]
        split_ifs
        · refine (Eq.trans ?_ (hband _ ?_).symm)
          · exact congrArg u'.band (Prod.ext rfl (Subtype.ext (by simp [turn])))
          · exact hle _ _ (hco1 _)
        · rw [hη₁]
        · refine (Eq.trans ?_ (hband _ ?_).symm)
          · exact congrArg u'.band (Prod.ext rfl (Subtype.ext (by simp [turn])))
          · exact hle _ _ (hco1 _)
    exact induces_of_loops e Φ q κ (hΦ x₁) fun ℓ =>
      ((loopAt κ).apply_symm_apply _).symm.trans
        (congrArg (loopAt κ) ((hΘ ℓ.toPath).symm.trans (hΘΦ x₁ x₁ ℓ.toPath)))
  intro x y γ
  have hM' := Labelling.exists_compl_class_iff (Lc := Lc) hp hT u.isClosed_surface hadj hsides
    hfibre ⟨x, u.core_subset_compl (u.edge_subset_core x.2)⟩
    ⟨y, u.core_subset_compl (u.edge_subset_core y.2)⟩
  have hN' := Labelling.exists_compl_class_iff (Lc := Lc') hp' hT u'.isClosed_surface hadj' hsides'
    hfibre' ⟨b x, u'.core_subset_compl (u'.edge_subset_core (b x).2)⟩
    ⟨b y, u'.core_subset_compl (u'.edge_subset_core (b y).2)⟩
  -- from the base point on the surface to the first end
  let α₀ : Quotient (x₁ : M) (r x) :=
    (cls (PathConnectedSpace.somePath x₁ (r x))).map (sub F)
  let γ₀ : Quotient (r x : M) (r y) :=
    conjClassEquiv (cls (H.evalAt x)) (cls (H.evalAt y)) γ
  let P : Quotient x₀ (x : M) := (q.trans α₀).trans (cls (H.evalAt x)).symm
  let P' : Quotient y₀ (b x : N) :=
    (κ.trans (Θ.toEquiv x₁ (r x) α₀)).trans (cls (H'.evalAt x)).symm
  have hMγ := (exists_map_subtype_eq_iff _).symm.trans (hM' P γ)
  have hNγ := (exists_map_subtype_eq_iff _).symm.trans (hN' P' (Θ₂.toEquiv x y γ))
  refine ((exists_core_class_iff u (ContinuousMap.inclusion u.edge_subset_core x)
    (ContinuousMap.inclusion u.edge_subset_core y) γ).trans hMγ).trans (Iff.trans ?_
    (hNγ.symm.trans (exists_core_class_iff u'
      ⟨b x, u'.edge_subset_core (b x).2⟩ ⟨b y, u'.edge_subset_core (b y).2⟩ _).symm))
  have hne : ∀ z, ((co z).2 : ℝ) ≠ 0 := fun z h => by simpa [h] using hco1 z
  have hlabel : ∀ (z : u.edge) (c : Quotient (x₁ : M) (r z)),
      Lc'.toFun (b z) (u'.core_subset_compl (u'.edge_subset_core (b z).2))
          ((κ.trans (Θ.toEquiv x₁ (r z) c)).trans (cls (H'.evalAt z)).symm) =
        Lc.toFun z (u.core_subset_compl (u.edge_subset_core z.2))
          ((q.trans c).trans (cls (H.evalAt z)).symm) := by
    intro z c
    have key := hlab (r z) c (co z).2 (hco1 z) (hne z)
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm]
    refine Eq.trans ?_ (key.trans ?_)
    · refine label_congr Lc' (hb z) _ _ _ _ _ fun s => ?_
      exact congrArg u'.band (Prod.ext rfl (Subtype.ext (by simp)))
    · refine label_congr Lc (hco z) _ _ _ _ _ fun s => ?_
      exact congrArg u.band (Prod.ext rfl (Subtype.ext (by simp)))
  have e1 : P.trans γ = (q.trans (α₀.trans γ₀)).trans (cls (H.evalAt y)).symm := by
    rw [← Path.Homotopic.Quotient.trans_assoc q α₀ γ₀]
    exact trans_conj _ _ γ _
  have e2 : P'.trans (Θ₂.toEquiv x y γ) =
      (κ.trans (Θ.toEquiv x₁ (r y) (α₀.trans γ₀))).trans (cls (H'.evalAt y)).symm := by
    rw [Θ.map_trans]
    show P'.trans ((cls (H'.evalAt x)).trans ((Θ.toEquiv (r x) (r y) γ₀).trans
      (cls (H'.evalAt y)).symm)) = _
    simp only [P', Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (cls (H'.evalAt x)).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  show Lc.toFun y (u.core_subset_compl (u.edge_subset_core y.2)) _ = _ ↔ Lc'.toFun (b y) _ _ = _
  erw [e1, e2, hlabel y (α₀.trans γ₀), hlabel x α₀]

/-- When isomorphisms of the groups of the surfaces are induced by homeomorphisms up to a path,
the cores of surfaces with the edges of one tree correspond along a homeomorphism of the
surfaces. -/
theorem exists_core_boundaryPathIso_of_tree [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] (hM : manifoldInterior 3 M = univ) (hN : manifoldInterior 3 N = univ)
    (u : SurfaceBand A₀ F) (u' : SurfaceBand A₀' S) (hA : A₀ = ∅) (hA' : A₀' = ∅)
    (hF : IsPathConnected F) (hinj : ∀ x : F, Injective (FundamentalGroup.map (sub F) x))
    (hinj' : ∀ y : S, Injective (FundamentalGroup.map (sub S) y))
    (he : ∀ g (v : V), e g • v = g • v) (hT : T.IsTree)
    (hadj : ∀ x hx q, T.Adj (Ls.toFun x hx q).1 (Ls.toFun x hx q).2) (hsides : Lc.HasSides Ls)
    (hfibre : ∀ x (hx : x ∈ F) q y (hy : y ∈ F) q',
      s((Ls.toFun y hy q').1, (Ls.toFun y hy q').2) =
          s((Ls.toFun x hx q).1, (Ls.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ F) ∧ q' = q.trans (cls η))
    (hadj' : ∀ x hx q, T.Adj (Ls'.toFun x hx q).1 (Ls'.toFun x hx q).2)
    (hsides' : Lc'.HasSides Ls')
    (hfibre' : ∀ x (hx : x ∈ S) q y (hy : y ∈ S) q',
      s((Ls'.toFun y hy q').1, (Ls'.toFun y hy q').2) =
          s((Ls'.toFun x hx q).1, (Ls'.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ S) ∧ q' = q.trans (cls η))
    (hedges' : ∀ a c, T.Adj a c → ∃ (y : N) (hy : y ∈ S) (q' : Quotient y₀ y),
      s((Ls'.toFun y hy q').1, (Ls'.toFun y hy q').2) = s(a, c))
    (hC : ∀ (x : F) (y : S) (ψ : FundamentalGroup F x ≃* FundamentalGroup S y),
      ∃ (g : F ≃ₜ S) (r : Path (g x) y), ∀ α,
        FundamentalGroup.fundamentalGroupMulEquivOfPath r
          (FundamentalGroup.map (g : C(F, S)) x α) = ψ α) :
    ∃ (g : F ≃ₜ S) (δ : Bool) (b : u.edge ≃ₜ u'.edge),
      (∀ z, |(z.2 : ℝ)| = 1 → ∀ hz : u.band z ∈ u.edge,
        (b ⟨u.band z, hz⟩ : N) = u'.band (g z.1, turn δ z.2)) ∧
      ∃ Θc : BoundaryPathIso (ContinuousMap.inclusion u.edge_subset_core)
        (ContinuousMap.inclusion u'.edge_subset_core) (b : C(u.edge, u'.edge)),
      ∀ Φ : C(M, N), (∀ z, |(z.2 : ℝ)| ≤ 1 → Φ (u.band z) = u'.band (g z.1, turn δ z.2)) →
        (∀ (x y : u.edge) (γ : Quotient (ContinuousMap.inclusion u.edge_subset_core x)
          (ContinuousMap.inclusion u.edge_subset_core y)) (hx : Φ x = b x) (hy : Φ y = b y),
          ((γ.map ⟨Subtype.val, continuous_subtype_val⟩).map Φ) =
            ((Θc.toEquiv x y γ).map ⟨Subtype.val, continuous_subtype_val⟩).cast hx hy) →
        InducesOnFundamentalGroup Φ e.toMonoidHom := by
  have hMm := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have := hMm.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x, hx⟩ := hF.nonempty
  let q : Quotient x₀ x := cls (PathConnectedSpace.somePath x₀ x)
  obtain ⟨y, hy, q', hedge⟩ := hedges' _ _ (hadj x hx q)
  obtain ⟨ψ, hψ⟩ := Labelling.exists_mulEquiv_of_edge_eq e he hinj hinj' hfibre hfibre' ⟨x, hx⟩ q
    ⟨y, hy⟩ q' hedge.symm
  obtain ⟨g, r, hr⟩ := hC ⟨x, hx⟩ ⟨y, hy⟩ ψ
  let κ : Quotient y₀ (g ⟨x, hx⟩ : N) := q'.trans ((cls r).map (sub S)).symm
  have hκ : Ls'.toFun _ (g ⟨x, hx⟩).2 κ = Ls'.toFun y hy q' :=
    Ls'.map_path y _ hy _ q' (r.map continuous_subtype_val).symm fun t => (r _).2
  refine ⟨g, exists_core_boundaryPathIso_of_edge e hM hN u u' hA hA' hF hinj hinj' he hT hadj
    hsides hfibre hadj' hsides' hfibre' g ⟨x, hx⟩ q κ ?_ fun α => ?_⟩
  · rw [hκ]
    exact hedge.symm
  refine (hψ α).trans (congrArg FundamentalGroup.fromPath ?_)
  rw [← hr (FundamentalGroup.fromPath α)]
  show q'.trans ((((cls r).symm.trans ((α.map (g : C(F, S))).trans (cls r))).map (sub S)).trans
    q'.symm) =
    (q'.trans ((cls r).map (sub S)).symm).trans (((α.map (g : C(F, S))).map (sub S)).trans
      (q'.trans ((cls r).map (sub S)).symm).symm)
  rw [quotient_map_trans, quotient_map_trans, quotient_map_symm]
  generalize (cls r).map (sub S) = a
  generalize (α.map (g : C(F, S))).map (sub S) = c
  induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction c using Path.Homotopic.Quotient.ind with | mk c => ?_
  induction q' using Path.Homotopic.Quotient.ind with | mk q' => ?_
  simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    Path.trans_symm, Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

end SurfaceBand

end Canon
