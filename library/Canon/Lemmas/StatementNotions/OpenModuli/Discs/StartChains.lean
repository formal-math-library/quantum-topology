/-
Chains whose simplices begin with a given vertex.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.ChainCone
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Flagged
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.FlagChains
import Canon.Lemmas.StatementNotions.OpenModuli.ProductCells

/-!
# Chains that begin with a given vertex

The chains of the simplices of an oriented simplicial set with a given first vertex. If the vertex
is a thick surface with a filling system, they are chains of filling systems of this surface.

## Main definitions

* `StatementNotions.OpenModuli.OrientedSimplicialSet.startChains`: the chains of the simplices with
  first vertex `v`.

## Main results

* `StatementNotions.OpenModuli.OrientedSimplicialSet.OrientedPairing.cross_mem_startChains`: products.
* `StatementNotions.OpenModuli.exists_chains_eq_of_mem_startChains`: chains that begin with a filling
  system of a thick surface are chains of its filling systems.
* `StatementNotions.OpenModuli.flagCone_mem_startChains`,
  `StatementNotions.OpenModuli.Universal.discCone_mem_startChains`: cones over chains of discs begin
  with the least filling system.
-/

open CategoryTheory Simplicial ChainFactorization Set Manifold Opposite

universe u

noncomputable section

namespace StatementNotions.OpenModuli

namespace OrientedSimplicialSet

variable {K : Type u} [CommRing K] {d : ℤ} {X Y Z : OrientedSimplicialSet.{u}}

/-- The first vertex of a simplex. -/
def firstVertex {n : ℕ} (σ : X.simplices _⦋n⦌) : X.simplices _⦋0⦌ :=
  X.simplices.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ

theorem firstVertex_map {m n : ℕ} {θ : ⦋m⦌ ⟶ ⦋n⦌} (h : θ.toOrderHom 0 = 0)
    (σ : X.simplices _⦋n⦌) : firstVertex (X.simplices.map θ.op σ) = firstVertex σ := by
  rw [firstVertex, firstVertex, ← Functor.map_comp_apply, ← op_comp]
  refine congrArg (fun θ : ⦋0⦌ ⟶ ⦋n⦌ => X.simplices.map θ.op σ) ?_
  ext i
  exact congrArg Fin.val h

variable (K d) in
/-- The chains of simplices with first vertex `v`. -/
def startChains (v : X.simplices _⦋0⦌) : Submodule K (X.Chains K d) :=
  Submodule.span K {x | ∃ (n : ℕ) (σ : X.simplices _⦋n⦌), firstVertex σ = v ∧ x = chain K d σ}

theorem chain_mem_startChains {n : ℕ} (σ : X.simplices _⦋n⦌) :
    chain K d σ ∈ startChains K d (firstVertex σ) :=
  Submodule.subset_span ⟨n, σ, rfl, rfl⟩

/-- The first vertices of products of simplices are products. -/
theorem OrientedPairing.cross_mem_startChains (P : OrientedPairing X Y Z) {v : X.simplices _⦋0⦌}
    {w : Y.simplices _⦋0⦌} {x : X.Chains K d} {y : Y.Chains K d} (hx : x ∈ startChains K d v)
    (hy : y ∈ startChains K d w) : P.cross K d x y ∈ startChains K d (P.toFun 0 v w) := by
  refine (Submodule.span_le (p := (startChains K d (P.toFun 0 v w)).comap
    ((P.cross K d).flip y))).2 ?_ hx
  rintro _ ⟨p, a, rfl, rfl⟩
  refine (Submodule.span_le (p := (startChains K d (P.toFun 0 _ w)).comap
    (P.cross K d (chain K d a)))).2 ?_ hy
  rintro _ ⟨q, b, rfl, rfl⟩
  rw [Submodule.comap_coe, Set.mem_preimage, OrientedPairing.cross_chain, OrientedPairing.shuffle]
  refine Submodule.smul_mem _ _ (sum_mem fun S _ => Submodule.smul_mem _ _ ?_)
  have h : firstVertex (P.term (p + q) a b S) = P.toFun 0 (firstVertex a) (firstVertex b) := by
    refine (P.map_toFun _ _ _).trans (congrArg₂ (P.toFun 0) (firstVertex_map (Fin.ext ?_) a)
      (firstVertex_map (Fin.ext ?_) b))
    · exact (congrArg (min · p) (Nat.le_zero.1 (EilenbergZilber.EZ.lv_le S 0))).trans
        (Nat.zero_min p)
    · exact (congrArg (min · q) (Nat.zero_sub _)).trans (Nat.zero_min q)
  exact h ▸ chain_mem_startChains _

end OrientedSimplicialSet

open OrientedSimplicialSet SurfaceFamily OrientedCategory Universal

section Read

variable {L K : Type u} [Field K] {d : ℤ} {α β : OpenBoundary L}

/-- The first vertex of a surface with filling systems. -/
theorem firstVertex_flagClass {T : OrientationTheory L} {n : ℕ}
    (x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1)))
    (y : FlaggedFamily T α.1 β.1 0 (Fin (0 + 1))) (h : y = ⟨x.surface, x.orientation,
      fun _ => x.flag 0, fun _ => x.isFilling_flag 0, fun _ _ _ => le_rfl⟩) :
    firstVertex (flagClass x) = flagClass y := by
  subst h
  obtain ⟨φ, h⟩ := FlaggedFamily.exists_isIso_pull_id (T := T) (α := α.1) (β := β.1) (n := 0)
    (P := Fin (0 + 1)) ⟨x.surface, x.orientation, fun _ => x.flag 0, fun _ => x.isFilling_flag 0,
      fun _ _ _ => le_rfl⟩
  exact (map_flagClass _ x).trans (flagClass_eq_of_isIso h)

variable {S : SurfaceFamily α.1 β.1 0} (hS : S.IsThick) (o : (orientationTheory L).Or S)
  (A : S.Fillings)

include hS

/-- **Chains that begin with one filling system** of a thick surface are chains of its filling
systems. -/
theorem exists_chains_eq_of_mem_startChains
    {f : ((fillingFlags (orientationTheory L)).hom α β).Chains K d}
    (hf : f ∈ startChains K d ((S.allFillings o).simplex (ComposableArrows.mk₀ ⟨A⟩))) :
    ∃ c, startPart K ⟨A⟩ c = c ∧ (S.allFillings o).chains (α := α) (β := β) K d c = f := by
  have hT := isSmooth_orientationTheory L
  let v : ULift.{u} S.Fillings := ⟨A⟩
  refine (Submodule.span_le (p := (LinearMap.eqLocus (startPart K v) .id).map
    ((S.allFillings o).chains (α := α) (β := β) K d))).2 ?_ hf
  rintro _ ⟨n, σ, hσ, rfl⟩
  obtain ⟨x, rfl⟩ := flagClass_surjective σ
  obtain ⟨x', hx', h⟩ := exists_joined_isThick hT x
  rw [flagClass_eq.2 h] at hσ ⊢
  let y : FlaggedFamily (orientationTheory L) α.1 β.1 0 (Fin (0 + 1)) :=
    ⟨S, o, fun _ => A.1, fun _ => A.2, fun _ _ _ => le_rfl⟩
  have hy : (S.allFillings o).simplex (α := α) (β := β) (ComposableArrows.mk₀ v) = flagClass y :=
    flagClass_eq_of_isIso y.exists_isIso_pull_id.choose_spec
  obtain ⟨φ, hφ, ho, hA⟩ := exists_isSmoothIso_of_joined (y := y) (flagClass_eq.1
    ((firstVertex_flagClass x' _ rfl).symm.trans (hσ.trans hy))) hx' hS
  replace hφ : IsSmoothIso x'.surface S φ := hφ
  let θ : Fin (n + 1) →o S.Fillings := ⟨fun i => hφ.fillings ⟨_, x'.isFilling_flag i⟩,
    fun i j hij => hφ.fillings.monotone (x'.monotone_flag hij)⟩
  have hθ : θ 0 = A := Subtype.ext (hA 0).symm
  let τ : (nerve (ULift.{u} (Fin (n + 1)))) _⦋n⦌ :=
    (show Monotone fun i : Fin (n + 1) => (ULift.up i : ULift.{u} (Fin (n + 1))) from
      fun _ _ h => h).functor
  have hτ : x'.simplex (α := α) (β := β) τ = flagClass x' :=
    flagClass_eq_of_isIso x'.exists_isIso_pull_id.choose_spec
  refine ⟨_, ?_, (hφ.chains_eq_allFillings (x := x') hT ho θ (fun _ => rfl)
    K d (chain K 0 (X := ofSSet _) τ)).symm.trans
    ((x'.chains_chain K d τ).trans (congrArg _ hτ))⟩
  rw [SetLike.mem_coe, LinearMap.mem_eqLocus, Hom.mapChains_chain]
  exact (startPart_chain _ _).trans (if_pos (congrArg ULift.up hθ))

end Read

section Cone

variable {L K : Type u} [CommRing K] {d : ℤ}

/-- Every part of the free boundary of a disc ends at an open boundary. -/
theorem exists_sideMark_eq {N M : ℕ} (hM : M ≤ 1) (e : Fin N ⊕ Fin M) :
    ∃ e' : Fin N ⊕ Fin M, sideMark e e.isRight = sideMark e' e'.isLeft := by
  rcases e with ⟨_ | k, hk⟩ | ⟨k, hk⟩
  · obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hM
    · exact ⟨.inl ⟨N - 1, by omega⟩, by simp [sideMark, Nat.sub_add_cancel hk]⟩
    · exact ⟨.inr 0, rfl⟩
  · exact ⟨.inl ⟨k, by omega⟩, by simp [sideMark, hk.ne]⟩
  · obtain rfl : M = 1 := by omega
    obtain _ | N := N
    · exact ⟨.inr 0, rfl⟩
    · exact ⟨.inl (.last N), by simp [sideMark]⟩

/-- **Cones of discs** begin with the least filling system of the disc. -/
theorem flagCone_mem_startChains {α β : OpenBoundary L}
    [Nonempty (Fin α.1.numOpen ⊕ Fin β.1.numOpen)] (hβ : β.1.numOpen ≤ 1)
    {x : FlaggedFamily (orientationTheory L) α.1 β.1 0 (Fin (0 + 1))} (hx : x.IsDisc sideMark)
    (hl : x.IsLeastAt 0) {r : ℤ} {f : ((fillingFlags (orientationTheory L)).hom α β).Chains K d}
    (hf : f ∈ partChains K d (discPart (orientationTheory L) α β r)) :
    (flagCone α β r).chains K d f ∈ startChains K d (flagClass x) := by
  have hT := isSmooth_orientationTheory L
  refine (Submodule.span_le (p := (startChains K d (flagClass x)).comap
    ((flagCone α β r).chains K d))).2 ?_ hf
  rintro _ ⟨n, σ, ⟨y, hy, -, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, Cone.chains_chain]
  have := hy.simplyConnectedSpace
  have key (y : FlaggedFamily (orientationTheory L) α.1 β.1 0 (Fin (n + 1)))
      (hy : y.IsDisc sideMark) :
      chain K d (coneClass n (flagClass y)) ∈ startChains K d (flagClass x) := by
    have := hy.isPolygon.simplyConnectedSpace
    rw [coneClass_flagClass]
    exact Submodule.subset_span ⟨n + 1, _, (firstVertex_flagClass y.cone _ rfl).trans
      (flagClass_eq.2 (FlaggedFamily.IsDisc.joined (v := sideMark) (w := sideMark)
        ⟨hy.isPolygon, hy.isStandard⟩ hx (hy.isPolygon.next_eq_of_marks hx.isPolygon
          (exists_sideMark_eq hβ)) (fun _ => if_pos this) fun k => by
            rw [Subsingleton.elim (α := Fin 1) k 0, hl.flag_eq])), rfl⟩
  obtain ⟨a, ha⟩ := exists_isStandard (X := y.surface) hβ
  obtain h | h := hT.eq_or_eq_neg y.orientation a
  · exact key y ⟨hy, h ▸ ha⟩
  · have h1 := key y.reverse ⟨hy, (congrArg IsStandard ((congrArg (orientationTheory L).neg h).trans
      ((orientationTheory L).neg_neg a))).mpr ha⟩
    rw [(congrArg (coneClass n) (reverse_flagClass y).symm).trans
      ((flagCone α β r).reverse_toFun n (flagClass y)).symm, chain_reverse] at h1
    have h2 := Submodule.smul_mem _ ((d.negOnePow : ℤ) : K) h1
    rwa [smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_smul] at h2

/-- Contractions of discs begin with the least filling system of the disc. -/
theorem Universal.discCone_mem_startChains {a b : List (L × L)} (h : a ≠ [] ∨ b ≠ [])
    (hb : b.length ≤ 1) {x : FlaggedFamily (orientationTheory L) (openBoundary a) (openBoundary b) 0
      (Fin (0 + 1))} (hx : x.IsDisc sideMark) (hl : x.IsLeastAt 0)
    {f : (sequence a : ChainCategory (fillingFlags (orientationTheory L)) K d) ⟶ sequence b}
    (hf : f ∈ discChains (orientationTheory L) K d a b) :
    discCone (orientationTheory L) K d a b f ∈
      startChains K d (flagClass (α := seqBoundary a) (β := seqBoundary b) x) := by
  have : Nonempty (Fin (openBoundary a).numOpen ⊕ Fin (openBoundary b).numOpen) :=
    h.elim (fun h => ⟨.inl ⟨0, List.length_pos_iff.2 h⟩⟩) fun h =>
      ⟨.inr ⟨0, List.length_pos_iff.2 h⟩⟩
  exact flagCone_mem_startChains (α := seqBoundary a) (β := seqBoundary b) hb hx hl hf

end Cone

end StatementNotions.OpenModuli
