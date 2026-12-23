/-
Every regular element of a semisimple Lie algebra is conjugate into a Kostant slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Triple
import Canon.Lemmas.StatementNotions.RegularSlice.BorelElement
import Canon.Lemmas.StatementNotions.RegularSlice.OpenOrbits

/-!
# Regular elements and the slice

Let `(h, e, f)` be a principal `sl₂`-triple in the Lie algebra of a connected semisimple group, and
let `x` be regular: its centraliser has the dimension of the rank.  In a Borel subalgebra `b` with
nilradical `n`, into which `x` may be moved, the brackets of `x` with `b` are all of `n`.  The same
holds for the sum of `e` and the part of `x` in the Lie algebra of the torus.  So the two elements
are conjugate, and the second is conjugate into `e + ker (ad f)`.

## Main results

* `StatementNotions.exists_adjoint_eq_add`: a regular element is conjugate into the slice.
-/

noncomputable section

open FurtherTheory.KostantSection HopfAlgebra Module SatakeCategory WithConv

universe u

namespace StatementNotions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- Two open orbits in an affine subspace of the Lie algebra are equal. -/
theorem exists_adjoint_eq_of_lie {s W : Submodule k (PointDerivation k H)}
    {v v' : PointDerivation k H} (hs : ∀ ξ ∈ s, ∀ w ∈ W, ⁅ξ, w⁆ ∈ W) (hsv : ∀ ξ ∈ s, ⁅ξ, v⁆ ∈ W)
    (hv : ∀ w ∈ W, ∃ ξ ∈ s, ⁅ξ, v⁆ = w) (hv' : ∀ w ∈ W, ∃ ξ ∈ s, ⁅ξ, v'⁆ = w)
    (hvv' : v' - v ∈ W) : ∃ g, lieAdjointRepresentation k H g v = v' := by
  obtain ⟨g, hg⟩ := exists_pointAct_eq (M := adjointComodule k H) (s := s) (W := W)
    (fun ξ hξ w hw ↦ Set.mem_of_eq_of_mem (lieAction_adjointComodule ξ w) (hs ξ hξ w hw))
    (fun ξ hξ ↦ Set.mem_of_eq_of_mem (lieAction_adjointComodule ξ v) (hsv ξ hξ))
    (fun w hw ↦ (hv w hw).imp fun ξ h ↦ ⟨h.1, (lieAction_adjointComodule ξ v).trans h.2⟩)
    (fun w hw ↦ (hv' w hw).imp fun ξ h ↦ ⟨h.1, (lieAction_adjointComodule ξ v').trans h.2⟩) hvv'
  exact ⟨g, (convAction_adjointComodule_point g.ofConv v).symm.trans hg⟩

section Borel

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι : Type*} {Y : Type u} [AddCommGroup Y] [Finite ι] {R : RootDatum ι X Y}
  (F : RootDecomposition φ R) (b : R.Base)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The Lie algebra of the torus meets the span of the root vectors in zero. -/
theorem disjoint_range_torusLieHom_rootSpan (S : Set ι) :
    Disjoint (LinearMap.range (torusLieHom φ)) (F.rootSpan S) := by
  have := Fintype.ofFinite ι
  refine Submodule.disjoint_def.2 ?_
  rintro _ ⟨l, rfl⟩ hl
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
    (Submodule.span_mono (Set.image_subset_range _ _) hl)
  refine (F.eq_zero_of_torusLie_add_sum_eq_zero (l := l) (c := -c) ?_).1
  simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  rw [hc, torusLieHom_apply, add_neg_cancel]

/-- The brackets of a regular element of a Borel subalgebra with the subalgebra are all of the
nilradical. -/
theorem exists_lie_eq_of_finrank {x : PointDerivation k H} (hx : x ∈ F.borelSubalgebra b)
    (hreg : finrank k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) x)) ≤
      LieAlgebra.rank k (PointDerivation k H)) {w : PointDerivation k H}
    (hw : w ∈ F.heightSpan b 1) : ∃ ξ ∈ F.borelSubalgebra b, ⁅ξ, x⁆ = w := by
  let T := (LieAlgebra.ad k (PointDerivation k H) x).domRestrict (F.borelSubalgebra b).toSubmodule
  have hle : LinearMap.range T ≤ F.heightSpan b 1 := by
    rintro _ ⟨ξ, rfl⟩
    exact F.lie_mem_heightSpan_one b hx ξ.2
  have h1 : finrank k (F.borelSubalgebra b).toSubmodule =
      finrank k (LinearMap.range (torusLieHom φ)) + finrank k (F.heightSpan b 1) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (torusLieHom φ))
      (F.heightSpan b 1)
    have hd : LinearMap.range (torusLieHom φ) ⊓ F.heightSpan b 1 = ⊥ :=
      (disjoint_range_torusLieHom_rootSpan F _).eq_bot
    rw [hd, finrank_bot, add_zero] at h
    rw [F.borelSubalgebra_toSubmodule]
    exact h
  have h2 := T.finrank_range_add_finrank_ker
  have h3 : finrank k (LinearMap.ker T) ≤
      finrank k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) x)) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have h4 := F.rank_le
  obtain ⟨ξ, hξ⟩ := (Submodule.eq_of_le_of_finrank_le hle (by omega)).ge hw
  exact ⟨-ξ, neg_mem ξ.2, by rw [neg_lie, lie_skew]; exact hξ⟩

variable {F b} [R.IsReduced] {y : PointDerivation k (AddMonoidAlgebra k X)}
  {e f : PointDerivation k H}

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The homogeneous elements of degree at least zero lie in the Borel subalgebra. -/
theorem mem_borelSubalgebra_of_mem_weightPiece (hF : IsPrincipalFrame F b y e) {m : ℕ}
    {v : PointDerivation k H}
    (hv : v ∈ weightPiece (k := k) (halfNeutral k (PointDerivation.map φ y)) m) :
    v ∈ F.borelSubalgebra b := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [Nat.cast_zero, hF.weightPiece_zero, ← range_torusLieHom] at hv
    exact Submodule.mem_sup_left hv
  · obtain ⟨l, rfl⟩ := exists_torusVector_eq y
    rw [mem_weightPiece_halfNeutral, map_torusVector] at hv
    refine Submodule.mem_sup_right (Submodule.span_mono (Set.image_mono fun i hi ↦ ?_)
      (F.mem_rootSpan_of_lie_torusLie (by exact_mod_cast (by omega : 2 * m ≠ 0)) hv))
    have h := hF.root_eq_height i
    rw [characterDifferential_torusVector, show l (R.root i) = _ from hi] at h
    have : (2 * m : ℤ) = 2 * b.height i := by exact_mod_cast h
    exact b.isPos_iff.2 (by omega)

omit [IsAlgClosed k] in
/-- The brackets of the sum of `e` and an element of the Lie algebra of the torus with the Borel
subalgebra are all of the nilradical. -/
theorem exists_lie_torusLie_add_eq (hF : IsPrincipalFrame F b y e)
    (t : IsSl2Triple (PointDerivation.map φ y) e f) (l : X →+ k) {w : PointDerivation k H}
    (hw : w ∈ F.heightSpan b 1) : ∃ ξ ∈ F.borelSubalgebra b, ⁅ξ, torusLie φ l + e⁆ = w := by
  let d := halfNeutral k (PointDerivation.map φ y)
  have key (m : ℕ) : ∀ w ∈ weightPiece (k := k) d (m + 1 : ℕ),
      ∃ ξ ∈ F.borelSubalgebra b, ⁅ξ, torusLie φ l + e⁆ = w := by
    have hstep (m : ℕ) (w : PointDerivation k H) (hw : w ∈ weightPiece (k := k) d (m + 1 : ℕ)) :
        ∃ v ∈ weightPiece (k := k) d m, ⁅e, v⁆ = w := by
      rw [mem_weightPiece_halfNeutral] at hw
      obtain ⟨v, hv, hev⟩ := SatakeTheory.Sl2.exists_lie_e_eq (K := k) t (a := 2 * m) (w := w)
        (Module.End.mem_eigenspace_iff.2 (by
          rw [LieModule.toEnd_apply_apply, hw]
          push_cast
          ring_nf))
      refine ⟨v, mem_weightPiece_halfNeutral.2 ?_, hev⟩
      simpa using Module.End.mem_eigenspace_iff.1 hv
    induction m with
    | zero =>
      intro w hw
      obtain ⟨v, hv, rfl⟩ := hstep 0 w hw
      refine ⟨-v, neg_mem (mem_borelSubalgebra_of_mem_weightPiece hF hv), ?_⟩
      rw [Nat.cast_zero, hF.weightPiece_zero, ← range_torusLieHom] at hv
      obtain ⟨m, rfl⟩ := hv
      rw [torusLieHom_apply, neg_lie, lie_skew, add_lie, lie_torusLie_torusLie, zero_add]
    | succ m ih =>
      intro w hw
      obtain ⟨v, hv, rfl⟩ := hstep (m + 1) w hw
      have hl : torusLie φ l ∈ weightPiece (k := k) d 0 := by
        rw [← map_torusVector]
        exact IsPrincipalFrame.map_mem_weightPiece_zero _
      have htv : ⁅torusLie φ l, v⁆ ∈ weightPiece (k := k) d (m + 1 : ℕ) := by
        simpa only [zero_add] using lie_mem_weightPiece d hl hv
      obtain ⟨ξ, hξ, h⟩ := ih _ htv
      refine ⟨-v - ξ, sub_mem (neg_mem (mem_borelSubalgebra_of_mem_weightPiece hF hv)) hξ, ?_⟩
      rw [sub_lie, h, neg_lie, lie_skew, add_lie, add_sub_cancel_left]
  induction hw using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, zero_lie _⟩
  | add u v _ _ hu hv =>
    obtain ⟨ξ, hξ, rfl⟩ := hu
    obtain ⟨η, hη, rfl⟩ := hv
    exact ⟨ξ + η, add_mem hξ hη, add_lie ..⟩
  | smul c u _ hu =>
    obtain ⟨ξ, hξ, rfl⟩ := hu
    exact ⟨c • ξ, SMulMemClass.smul_mem c hξ, smul_lie ..⟩
  | mem u hu =>
    obtain ⟨i, hi, rfl⟩ := hu
    refine key (b.height i - 1).toNat _ ?_
    have h := hF.rootVec_mem_weightPiece i
    rwa [show ((((b.height i - 1).toNat + 1 : ℕ) : ℤ)) = b.height i by
      have : ((1 : ℕ) : ℤ) ≤ b.height i := hi
      omega]

end Borel

variable [ConnectedSpace (PrimeSpectrum H)] [LieAlgebra.IsKilling k (PointDerivation k H)]
  {e h f : PointDerivation k H}

/-- **Every regular element is conjugate into the slice of a principal triple.** -/
theorem exists_adjoint_eq_add (t : IsSl2Triple h e f)
    (he : finrank k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) e)) =
      LieAlgebra.rank k (PointDerivation k H)) {x : PointDerivation k H}
    (hx : finrank k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) x)) ≤
      LieAlgebra.rank k (PointDerivation k H)) :
    ∃ g s, ⁅f, s⁆ = 0 ∧ lieAdjointRepresentation k H g x = e + s := by
  obtain ⟨X, _, _, _, φ, ι, _, R, _, F, b, y, rfl, hF⟩ := exists_isPrincipalFrame t he
  obtain ⟨g, hg⟩ := exists_adjoint_mem_borelSubalgebra F b hF.root_eq_height x
  have hreg : finrank k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H)
      (lieAdjointRepresentation k H g x))) ≤ LieAlgebra.rank k (PointDerivation k H) := by
    refine (Submodule.finrank_mono (fun z hz ↦ ?_)).trans ((Submodule.finrank_map_le
      (lieAdjointRepresentation k H g) (LinearMap.ker (LieAlgebra.ad k _ x))).trans hx)
    refine ⟨lieAdjointRepresentation k H g⁻¹ z, ?_,
      (lieAdjointRepresentation k H).self_inv_apply g z⟩
    have h0 := PointDerivation.adjoint_bracket (g⁻¹).ofConv (lieAdjointRepresentation k H g x) z
    rw [show ⁅lieAdjointRepresentation k H g x, z⁆ = 0 from hz, map_zero] at h0
    exact (congrArg (⁅·, lieAdjointRepresentation k H g⁻¹ z⁆)
      ((lieAdjointRepresentation k H).inv_self_apply g x)).symm.trans h0.symm
  obtain ⟨_, ⟨l, rfl⟩, n, hn, hgx⟩ := Submodule.mem_sup.1 hg
  have he1 : e ∈ F.heightSpan b 1 := by
    obtain ⟨c, -, rfl⟩ := hF.exists_eq_sum
    exact sum_mem fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, b.isPos_of_mem_support hi, rfl⟩)
  obtain ⟨g', hg'⟩ := exists_adjoint_eq_of_lie (s := (F.borelSubalgebra b).toSubmodule)
    (W := F.heightSpan b 1) (v := lieAdjointRepresentation k H g x) (v' := torusLie φ l + e)
    (fun ξ hξ w hw ↦ F.lie_mem_heightSpan_one b hξ (Submodule.mem_sup_right hw))
    (fun ξ hξ ↦ F.lie_mem_heightSpan_one b hξ hg)
    (fun w hw ↦ exists_lie_eq_of_finrank F b hg hreg hw)
    (fun w hw ↦ exists_lie_torusLie_add_eq hF t l hw)
    (by
      rw [← hgx, torusLieHom_apply, add_sub_add_left_eq_sub]
      exact sub_mem he1 hn)
  obtain ⟨σ, -, hσ⟩ := exists_retraction hF.iSup_weightPiece_eq_top t
    hasExponentials_adjointRepresentation
  obtain ⟨h0, g'', -, h1⟩ := hσ (torusLie φ l) (weightPiece_le_lowerPart _ le_rfl
    (map_torusVector φ l ▸ IsPrincipalFrame.map_mem_weightPiece_zero _))
  refine ⟨g'' * g' * g, σ (torusLie φ l), h0, ?_⟩
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hg', add_comm, h1]

end StatementNotions
