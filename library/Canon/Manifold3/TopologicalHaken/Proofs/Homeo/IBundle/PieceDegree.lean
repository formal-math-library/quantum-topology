/-
The degree of a homeomorphism of a piece that is an interval bundle, and a reversing symmetry.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.IBundle.PieceStructure
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Homeomorph
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.BoundaryColours

/-!
# One sign for a homeomorphism of an interval bundle, and both for the bundle

A homeomorphism from a piece with a boundary group of finite index multiplies the pairing of
every boundary component by one sign, as transports of the piece pair to zero.  Such a piece has
a symmetry of sign `-1` that keeps each component: a deck translation when there is one
component, a reversal of the surface when there are two.

## Main results

* `LowDimensionalTopology.IsPiece.exists_degree_forall`: one sign on all components.
* `LowDimensionalTopology.IsPiece.exists_reversing`: the symmetry.
-/

open Set Topology Function Subgroup
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign LowDimensionalTopology.IBundle
open Manifold3 (tetrahedraSpace)
open NormalSurfaces (tetraList)
open Canon (manifoldBoundary)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology

/-- A surface group with two crosscaps or more has a homomorphism onto a subgroup of the
integers that is not trivial. -/
theorem exists_hom_squares_ne_one {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : PresentedGroup {Port.SurfaceWord.squaresWord k} →* Multiplicative ℤ, c ≠ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let f : Fin (m + 2) → Multiplicative ℤ := fun i =>
    if (i : ℕ) = 0 then Multiplicative.ofAdd 1
    else if (i : ℕ) = 1 then Multiplicative.ofAdd (-1) else 1
  have hrel : ∀ r ∈ ({Port.SurfaceWord.squaresWord (m + 2)} : Set (FreeGroup (Fin (m + 2)))),
      FreeGroup.lift f r = 1 := fun r hr => by
    rw [Set.mem_singleton_iff.1 hr]
    rw [Port.SurfaceWord.squaresWord, map_list_prod, List.map_ofFn]
    have h1 : ∀ i : Fin m, f i.succ.succ = 1 := fun i => by
      simp [f]
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    rw [List.prod_eq_one fun z hz => ?_]
    · simp [f]
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
      rw [Function.comp_apply, map_pow, FreeGroup.lift_apply_of, h1, one_pow]
  refine ⟨PresentedGroup.toGroup hrel, fun h => ?_⟩
  have h0 := DFunLike.congr_fun h (PresentedGroup.of 0)
  rw [PresentedGroup.toGroup.of] at h0
  exact absurd (congrArg Multiplicative.toAdd h0) (by simp [f])

/-- A homomorphism prescribed on the group of the piece, read on the boundary. -/
theorem map_boundaryIncl_eq {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {p : manifoldBoundary 3 M} {q : manifoldBoundary 3 N}
    (H : M ≃ₜ N) (e : manifoldBoundary 3 M ≃ₜ manifoldBoundary 3 N)
    (he : ∀ z : manifoldBoundary 3 M, H z = e z) (P : Path (H p) (q : N))
    {φ : FundamentalGroup M (p : M) ≃* FundamentalGroup N (q : N)}
    (hφ : ∀ g, φ g = fundamentalGroupMulEquivOfPath P
      (FundamentalGroup.map (H : C(M, N)) (p : M) g))
    (δ : Path (e p) q)
    (hδ : Path.Homotopic (((Path.refl (p : M)).map H.continuous).trans P)
      (((δ.map continuous_subtype_val).trans (Path.refl (q : N))).cast (he p) rfl))
    (l : FundamentalGroup (manifoldBoundary 3 M) p) :
    φ (FundamentalGroup.map (boundaryIncl M) p l) =
      FundamentalGroup.map (boundaryIncl N) q (fundamentalGroupMulEquivOfPath δ
        (FundamentalGroup.map
          (e : C(manifoldBoundary 3 M, manifoldBoundary 3 N)) p l)) := by
  have hh : Path.Homotopic (((Path.refl (p : M)).map H.continuous).trans P)
      (((δ.map continuous_subtype_val).trans ((Path.refl (q : N)).trans
        (Path.refl (q : N)))).cast (he p) rfl) := by
    refine hδ.trans ?_
    rw [Path.refl_trans_refl]
  have h := map_equivOfPath_boundary H e he P (Path.refl _) (Path.refl _) (Path.refl _) δ hh l
  simp only [FundamentalGroup.fundamentalGroupMulEquivOfPath_refl] at h
  rw [hφ]
  refine h.trans ?_
  rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (q : N))) = 1
    from rfl, one_mul, inv_one, mul_one]

/-- The group carried along the constant path. -/
theorem peripheralSubgroupB_refl {M : Type} [TopologicalSpace M] (p : manifoldBoundary 3 M) :
    FundamentalGroup.peripheralSubgroupB _ p (Path.refl (p : M)) =
      (FundamentalGroup.map (boundaryIncl M) p).range := by
  ext g
  simp [mem_peripheralSubgroupB_iff, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]

/-- At a component with the whole group every path carries the whole group. -/
theorem peripheralSubgroupB_eq_top {M : Type} [TopologicalSpace M] {p : manifoldBoundary 3 M}
    (hb : Bijective (FundamentalGroup.map (boundaryIncl M) p)) {q : M}
    (γ : Path (p : M) q) :
    FundamentalGroup.peripheralSubgroupB _ p γ = ⊤ := eq_top_iff.2 fun g _ => by
  obtain ⟨g', rfl⟩ := (fundamentalGroupMulEquivOfPath γ).surjective g
  obtain ⟨l, rfl⟩ := hb.2 g'
  exact mem_peripheralSubgroupB_iff.2 ⟨l, rfl⟩

/-- A point of the sides is joined to a label. -/
theorem exists_label_joined {x : PieceInput} (p : tetrahedraSpace x.sides) :
    ∃ (v : ℕ) (hv : SameMember x.sides v v), Joined (labelVertex hv) p := by
  obtain ⟨k, rep, hmem, -, hjoin⟩ := exists_classReps x.1 (sideList x.1)
  obtain ⟨j, hj, -⟩ := hjoin p
  exact ⟨rep j, hmem j, hj⟩

/-- The part of a component depends only on the values of the transports. -/
theorem PieceInput.classPairing_congr (x : PieceInput) (v : ℕ)
    {σ σ' τ τ' : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ)}
    (hσ : ∀ {a b} (γ : Path a b), σ.toFun γ = σ'.toFun γ)
    (hτ : ∀ {a b} (γ : Path a b), τ.toFun γ = τ'.toFun γ) :
    x.classPairing v σ τ = x.classPairing v σ' τ' := by
  have h : x.edgeValue σ = x.edgeValue σ' ∧ x.edgeValue τ = x.edgeValue τ' := by
    constructor <;> funext a b <;> simp only [PieceInput.edgeValue, hσ, hτ]
  rw [PieceInput.classPairing, PieceInput.classPairing, h.1, h.2]

namespace IsPiece

variable {x y : PieceInput} (hx : IsPiece x) (hy : IsPiece y)

include hx in
/-- Joined labels have one part. -/
theorem classPairing_eq_of_joined {v w : ℕ} (hv : SameMember x.sides v v)
    (hw : SameMember x.sides w w) (h : Joined (labelVertex hv) (labelVertex hw))
    (σ τ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ)) :
    x.classPairing v σ τ = x.classPairing w σ τ := by
  refine Finset.sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
  rw [List.mem_toFinset, List.mem_toFinset]
  by_cases hu : u ∈ sideList x.1
  · rw [mem_classList_iff_joined hx hv hu, mem_classList_iff_joined hx hw hu]
    exact ⟨h.symm.trans, h.trans⟩
  · exact iff_of_false (fun h => hu (mem_classList.1 h).1) fun h => hu (mem_classList.1 h).1

include hx in
/-- At a component with the whole group some transports of the piece have a non-zero part. -/
theorem exists_classPairing_sideInclusion_ne_zero {v : ℕ} {hv : SameMember x.sides v v}
    (hb : Bijective (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv))) :
    ∃ ρ ρ' : PathTransport x.space (Multiplicative ℤ),
      x.classPairing v (ρ.comap x.sideInclusion) (ρ'.comap x.sideInclusion) ≠ 0 := by
  have := hx.pathConnectedSpace
  obtain ⟨l, -, hpair, -, hnd, c, hc⟩ := hx.exists_boundaryLabelling hv
  obtain ⟨d, hd⟩ := hnd c hc
  let ι := MulEquiv.ofBijective _ hb
  obtain ⟨ρ, hρ⟩ := exists_loopValueHom_eq (p := (hx.boundaryPoint hv : x.space))
    (c.comp ι.symm.toMonoidHom)
  obtain ⟨ρ', hρ'⟩ := exists_loopValueHom_eq (p := (hx.boundaryPoint hv : x.space))
    (d.comp ι.symm.toMonoidHom)
  have hcomp : ∀ c : FundamentalGroup (manifoldBoundary 3 x.space) (hx.boundaryPoint hv) →*
      Multiplicative ℤ, (c.comp ι.symm.toMonoidHom).comp
        (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv)) = c := fun c =>
    MonoidHom.ext fun a => congrArg c (ι.symm_apply_apply a)
  refine ⟨ρ, ρ', ?_⟩
  rw [hpair, hx.boundaryHom_comap_sideInclusion, hx.boundaryHom_comap_sideInclusion, hρ, hρ',
    hcomp, hcomp]
  exact hd

include hx hy in
/-- **A homeomorphism has one degree on all components.** -/
theorem exists_degree_forall (hfin : HasFiniteIndexBoundary x.space) (h : x.space ≃ₜ y.space) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ (v v' : ℕ) (hv : SameMember x.sides v v)
      (hv' : SameMember y.sides v' v'),
      Joined (labelVertex hv') (hx.sideMap hy h (labelVertex hv)) → ∀ σ τ,
        x.classPairing v (σ.comap (hx.sideMap hy h : C(_, _)))
            (τ.comap (hx.sideMap hy h : C(_, _))) = d * y.classPairing v' σ τ := by
  obtain ⟨v, hv, hcase⟩ := hx.exists_label_bundle hfin
  obtain ⟨v', hv', hj⟩ := exists_label_joined (hx.sideMap hy h (labelVertex hv))
  obtain ⟨d, hd, hdeg⟩ := exists_classDegree hx hy h hv hv' hj
  set g := hx.sideMap hy h
  have move : ∀ {a a' : ℕ} {ha : SameMember x.sides a a} {ha' : SameMember y.sides a' a'}
      {u u' : ℕ} (hu : SameMember x.sides u u) (hu' : SameMember y.sides u' u') {k : ℤ},
      (∀ σ τ, x.classPairing a (σ.comap (g : C(_, _))) (τ.comap (g : C(_, _))) =
        k * y.classPairing a' σ τ) →
      Joined (labelVertex ha) (labelVertex hu) → Joined (labelVertex ha') (g (labelVertex ha)) →
      Joined (labelVertex hu') (g (labelVertex hu)) → ∀ σ τ,
        x.classPairing u (σ.comap (g : C(_, _))) (τ.comap (g : C(_, _))) =
          k * y.classPairing u' σ τ := fun {a a' ha ha' u u'} hu hu' {k} hk hau hja hju σ τ => by
    rw [← hx.classPairing_eq_of_joined ha hu hau, hk,
      hy.classPairing_eq_of_joined ha' hu' (hja.trans ((hau.map g.continuous).trans hju.symm))]
  refine ⟨d, hd, fun u u' hu hu' hju => ?_⟩
  rcases hcase with ⟨hall, -, -⟩ | ⟨hbv, w, hw, hvw, hall, -⟩
  · exact move hu hu' hdeg (hall _) hj hju
  obtain ⟨w', hw', hjw⟩ := exists_label_joined (g (labelVertex hw))
  obtain ⟨d', -, hdeg'⟩ := exists_classDegree hx hy h hw hw' hjw
  suffices hdd : d' = d by
    rcases hall (labelVertex hu) with hvu | hwu
    · exact move hu hu' hdeg hvu hj hju
    · exact move hu hu' (hdd ▸ hdeg') hwu hjw hju
  -- the parts of the transports of the piece cancel on both sides
  have hv'w' : ¬ Joined (labelVertex hv') (labelVertex hw') := fun hh => hvw (by
    simpa using (hj.symm.trans (hh.trans hjw)).map g.symm.continuous)
  have hall' : ∀ p, Joined (labelVertex hv') p ∨ Joined (labelVertex hw') p := fun p => by
    refine (hall (g.symm p)).imp (fun hh => hj.trans ?_) fun hh => hjw.trans ?_ <;>
      simpa using hh.map g.continuous
  obtain ⟨ρ, ρ', hne⟩ := hx.exists_classPairing_sideInclusion_ne_zero hbv
  have hpull : ∀ (ρ : PathTransport x.space (Multiplicative ℤ)) {a b} (γ : Path a b),
      (((ρ.comap ⟨h.symm, h.symm.continuous⟩).comap y.sideInclusion).comap (g : C(_, _))).toFun γ =
        (ρ.comap x.sideInclusion).toFun γ := fun ρ a b γ => toFun_congr ρ _ _ fun t => by
    show h.symm (y.sideInclusion (g (γ t))) = x.sideInclusion (γ t)
    rw [h.symm_apply_eq]
    exact Subtype.ext (hx.coe_sideMap hy h (γ t) (x.sideInclusion (γ t)) rfl).symm
  let P := fun a => y.classPairing a
    ((ρ.comap ⟨h.symm, h.symm.continuous⟩).comap y.sideInclusion)
    ((ρ'.comap ⟨h.symm, h.symm.continuous⟩).comap y.sideInclusion)
  have h1 : x.classPairing v (ρ.comap x.sideInclusion) (ρ'.comap x.sideInclusion) = d * P v' :=
    (x.classPairing_congr v (hpull ρ) (hpull ρ')).symm.trans (hdeg _ _)
  have h2 : x.classPairing w (ρ.comap x.sideInclusion) (ρ'.comap x.sideInclusion) = d' * P w' :=
    (x.classPairing_congr w (hpull ρ) (hpull ρ')).symm.trans (hdeg' _ _)
  have h3 := classPairing_add_eq_zero hx hv hw hvw hall ρ ρ'
  have h4 : P v' + P w' = 0 := classPairing_add_eq_zero hy hv' hw' hv'w' hall'
    (ρ.comap ⟨h.symm, h.symm.continuous⟩) (ρ'.comap ⟨h.symm, h.symm.continuous⟩)
  refine mul_right_cancel₀ (b := P v') (fun h0 => hne (by rw [h1, h0, mul_zero])) ?_
  rw [h1, h2, show P w' = -P v' by omega] at h3
  linarith

include hx in
/-- **The reversing symmetry.** -/
theorem exists_reversing (hfin : HasFiniteIndexBoundary x.space) :
    ∃ R : x.space ≃ₜ x.space, (∀ p, boundaryImage R p ∈ connectedComponent p) ∧
      HasSign x x R false := by
  have := hx.compactSpace
  have := hx.connectedSpace
  have hMo := hx.isOrientableManifold
  have hM := hx.isIrreducible
  have hMi := hx.isPi1Injective
  suffices key : ∃ R : x.space ≃ₜ x.space, (∀ p, boundaryImage R p ∈ connectedComponent p) ∧
      ∀ d : ℤ, (d = 1 ∨ d = -1) → (∀ (v v' : ℕ) (hv : SameMember x.sides v v)
        (hv' : SameMember x.sides v' v'),
        Joined (labelVertex hv') (hx.sideMap hx R (labelVertex hv)) → ∀ σ τ,
          x.classPairing v (σ.comap (hx.sideMap hx R : C(_, _)))
              (τ.comap (hx.sideMap hx R : C(_, _))) = d * x.classPairing v' σ τ) → d = -1 by
    obtain ⟨R, hR, hneg⟩ := key
    obtain ⟨d, hd, hdeg⟩ := hx.exists_degree_forall hx hfin R
    refine ⟨R, hR, hasSign_of_forall_classPairing hx hx R fun v v' hv hv' hj σ τ => ?_⟩
    rw [hdeg v v' hv hv' hj σ τ, hneg d hd hdeg]
    rfl
  obtain ⟨v, hv, hcase⟩ := hx.exists_label_bundle hfin
  obtain ⟨l, hl, hpair, hex, hnd, c₀, hc₀⟩ := hx.exists_boundaryLabelling hv
  let bv := hx.boundaryPoint hv
  let j := FundamentalGroup.map (boundaryIncl x.space) bv
  rcases hcase with ⟨hall, hidx, hconn⟩ | ⟨hbv, w, hw, hvw, hall, hbw⟩
  · -- the deck translation
    have : ConnectedSpace (manifoldBoundary 3 x.space) := isConnected_iff_connectedSpace.1 hconn
    obtain ⟨a, ha⟩ : ∃ a, a ∉ j.range := by
      by_contra! hall'
      rw [show j.range = ⊤ from eq_top_iff.2 fun g _ => hall' g, index_top] at hidx
      omega
    have : j.range.Normal := Subgroup.normal_of_index_eq_two hidx
    have hper : (FundamentalGroup.peripheralSubgroupB _ bv (Path.refl (bv : x.space))).map
        (MulAut.conj a).toMonoidHom =
          FundamentalGroup.peripheralSubgroupB _ bv (Path.refl (bv : x.space)) := by
      rw [peripheralSubgroupB_refl]
      ext g
      rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h' := (inferInstance : j.range.Normal).conj_mem _ h a
        rwa [show a * (a⁻¹ * g * a) * a⁻¹ = g by group] at h'
      · have h' := (inferInstance : j.range.Normal).conj_mem _ h a⁻¹
        rwa [inv_inv] at h'
    have hbij : Bijective fun _ : Unit => ConnectedComponents.mk bv :=
      ⟨fun _ _ _ => rfl, fun q => ⟨(), Subsingleton.elim _ _⟩⟩
    obtain ⟨H, e, he, P, hP, hδ⟩ := exists_homeomorph_of_boundary_pairing hM hM hMo hMo hMi hMi
      hx.isEmpty_sphere (MulAut.conj a) (fun _ : Unit => bv) (fun _ => Path.refl (bv : x.space))
      (fun _ => bv) (fun _ => Path.refl (bv : x.space)) hbij hbij fun _ => hper
    obtain ⟨δ, hδ⟩ := hδ ()
    refine ⟨H, fun p => by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
      fun d hd hdeg => ?_⟩
    let β := (fundamentalGroupMulEquivOfPath δ).toMonoidHom.comp (FundamentalGroup.map
      (e : C(manifoldBoundary 3 x.space, manifoldBoundary 3 x.space)) bv)
    have hβ : ∀ g, j (β g) = a * j g * a⁻¹ := fun g =>
      ((map_boundaryIncl_eq H e he P hP δ hδ g).symm.trans (MulAut.conj_apply a _))
    let ι := MonoidHom.ofInjective (f := j) (hMi _)
    have hι : ∀ g : j.range, j (ι.symm g) = g := fun g => MonoidHom.apply_ofInjective_symm _ g
    refine eq_neg_one_of_index_two hidx ha
      (fun c e => cupPairing (tetraList x.1) x.2.1 (sideList x.1) l (c.comp ι.toMonoidHom)
        (e.comp ι.toMonoidHom))
      (fun c e e' => by rw [MonoidHom.mul_comp]; exact cupPairing_mul_right _ _ _)
      (fun c e => hx.cupPairing_restrict_eq_zero hall hpair c e)
      (τ := ι.toMonoidHom.comp (β.comp ι.symm.toMonoidHom))
      (fun f => (hβ (ι.symm f)).trans (by rw [hι])) hd (fun c e => ?_) ?_
    · obtain ⟨σ, hσ⟩ := hex (c.comp ι.toMonoidHom)
      obtain ⟨τ, hτ⟩ := hex (e.comp ι.toMonoidHom)
      have h := hdeg v v hv hv (hall _) σ τ
      rw [hpair, hpair, hx.boundaryHom_comap_sideMap hx H _ he σ δ,
        hx.boundaryHom_comap_sideMap hx H _ he τ δ, hσ, hτ] at h
      refine Eq.trans ?_ h
      congr 1 <;> ext g <;> simp [β]
    · obtain ⟨k, hk, ⟨ψ⟩⟩ := hx.exists_surfaceGroup_of_forall_joined hall hidx hconn
      obtain ⟨c, hc⟩ := exists_hom_squares_ne_one hk
      let c' := c.comp ψ.toMonoidHom
      have hne : c'.comp j ≠ 1 := fun h => hc (MonoidHom.ext fun s => by
        obtain ⟨g, rfl⟩ := ψ.surjective s
        obtain ⟨u, hu⟩ := (Subgroup.mul_mem_iff_of_index_two hidx).2 (Iff.rfl (a := g ∈ j.range))
        have h2 : c (ψ (g * g)) = 1 := hu ▸ (DFunLike.congr_fun h u : c (ψ (j u)) = 1)
        rw [map_mul, map_mul] at h2
        have h3 := congrArg Multiplicative.toAdd h2
        rw [toAdd_mul, toAdd_one] at h3
        exact Multiplicative.toAdd.injective (by rw [MonoidHom.one_apply, toAdd_one]; omega))
      obtain ⟨d', hd'⟩ := hnd _ hne
      refine ⟨c', d'.comp ι.symm.toMonoidHom, fun h0 => hd' (Eq.trans ?_ h0)⟩
      congr 1
      ext g
      simp
  · -- the reversal of the surface
    obtain ⟨g, -, ⟨e₀⟩⟩ := exists_surfaceGroup_of_component hMo hx.isEmpty_sphere bv
    obtain ⟨π, hπ, hker⟩ := exists_presentation_of_mulEquiv e₀
    obtain ⟨α, hα⟩ := exists_reversal hπ hker
    let ι := MulEquiv.ofBijective j hbv
    let φ : FundamentalGroup x.space (bv : x.space) ≃* FundamentalGroup x.space (bv : x.space) :=
      ι.symm.trans (α.trans ι)
    let bw := hx.boundaryPoint hw
    have hbij : Bijective fun b : Bool => ConnectedComponents.mk (cond b bv bw) := by
      have hne : ConnectedComponents.mk bv ≠ ConnectedComponents.mk bw := fun h => hvw (by
        simpa [bv, bw] using
          hx.joined_boundaryEquiv (ConnectedComponents.coe_eq_coe'.1 h.symm))
      refine ⟨fun b b' h => ?_, fun q => ?_⟩
      · cases b <;> cases b' <;> first | rfl | exact absurd h hne | exact absurd h.symm hne
      · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe q
        rcases hall (hx.boundaryEquiv p) with h | h
        · exact ⟨true, ConnectedComponents.coe_eq_coe'.2
            (by simpa using hx.mem_connectedComponent_of_joined h.symm)⟩
        · exact ⟨false, ConnectedComponents.coe_eq_coe'.2
            (by simpa using hx.mem_connectedComponent_of_joined h.symm)⟩
    let pt : Bool → manifoldBoundary 3 x.space := fun b => cond b bv bw
    let γ : ∀ b : Bool, Path (pt b : x.space) (bv : x.space) := fun b =>
      match b with
      | true => Path.refl _
      | false => have := hx.pathConnectedSpace; PathConnectedSpace.somePath _ _
    obtain ⟨H, e, he, P, hP, hδ⟩ := exists_homeomorph_of_boundary_pairing hM hM hMo hMo hMi hMi
      hx.isEmpty_sphere φ pt γ pt γ hbij hbij fun b => by
        cases b
        · rw [show FundamentalGroup.peripheralSubgroupB _ (pt false) (γ false) = ⊤ from
            peripheralSubgroupB_eq_top hbw _]
          exact Subgroup.map_top_of_surjective _ φ.surjective
        · rw [show FundamentalGroup.peripheralSubgroupB _ (pt true) (γ true) = ⊤ from
            peripheralSubgroupB_eq_top hbv _]
          exact Subgroup.map_top_of_surjective _ φ.surjective
    refine ⟨H, fun p => ?_, fun d _ hdeg => ?_⟩
    · obtain ⟨b, hb⟩ := hbij.2 (ConnectedComponents.mk p)
      obtain ⟨δ, -⟩ := hδ b
      have hp : p ∈ connectedComponent (cond b bv bw) := ConnectedComponents.coe_eq_coe'.1 hb.symm
      rw [show boundaryImage H p = e p from Subtype.ext (he p), connectedComponent_eq hp |>.symm,
        connectedComponent_eq ((isPreconnected_range δ.continuous).subset_connectedComponent
          ⟨0, δ.source⟩ ⟨1, δ.target⟩ : cond b bv bw ∈ connectedComponent (e (cond b bv bw)))
          |>.symm]
      exact e.continuous.mapsTo_connectedComponent _ hp
    · obtain ⟨(δ : Path (e bv) bv), hδ⟩ := hδ true
      let β := (fundamentalGroupMulEquivOfPath δ).toMonoidHom.comp (FundamentalGroup.map
        (e : C(manifoldBoundary 3 x.space, manifoldBoundary 3 x.space)) bv)
      have hβ : β = α.toMonoidHom := MonoidHom.ext fun g' => hbv.1 (by
        refine (map_boundaryIncl_eq H e he P hP δ hδ g').symm.trans ?_
        show j (α (ι.symm (j g'))) = _
        rw [show ι.symm (j g') = g' from ι.symm_apply_apply g']
        rfl)
      obtain ⟨d', hd'⟩ := hnd c₀ hc₀
      obtain ⟨σ, hσ⟩ := hex c₀
      obtain ⟨τ, hτ⟩ := hex d'
      have hjv : Joined (labelVertex hv) (hx.sideMap hx H (labelVertex hv)) := by
        have h : Joined (hx.boundaryEquiv bv) (hx.boundaryEquiv (e bv)) :=
          ⟨δ.symm.map hx.boundaryEquiv.continuous⟩
        rwa [show hx.boundaryEquiv (e bv) = hx.sideMap hx H (labelVertex hv) from Subtype.ext
          ((congrArg Subtype.val (he bv)).symm.trans
            (hx.coe_sideMap hx H (labelVertex hv) bv rfl)), Homeomorph.apply_symm_apply] at h
      have h := hdeg v v hv hv hjv σ τ
      rw [hpair, hpair, hx.boundaryHom_comap_sideMap hx H _ he σ δ,
        hx.boundaryHom_comap_sideMap hx H _ he τ δ, hσ, hτ,
        show (fundamentalGroupMulEquivOfPath δ).toMonoidHom.comp (FundamentalGroup.map
          (e : C(manifoldBoundary 3 x.space, manifoldBoundary 3 x.space)) bv) = α.toMonoidHom
          from hβ,
        cupPairing_comp_reversal hπ hker hx.isSignedSurface.bounds hl (α := α.toMonoidHom) hα] at h
      exact mul_right_cancel₀ hd' (h.symm.trans (neg_one_mul _).symm)

end IsPiece

end LowDimensionalTopology

end
