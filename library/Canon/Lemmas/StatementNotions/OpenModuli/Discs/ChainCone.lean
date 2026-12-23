/-
The contraction of the chains of discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Feeding
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Contraction

/-!
# The contraction of the chains of discs

The cones over chains of discs respect permutations of the incoming boundaries and the gluing of a
small disc, up to sign.

## Main definitions

* `StatementNotions.OpenModuli.Universal.discChains`: the chains of discs.
* `StatementNotions.OpenModuli.Universal.discCone`: their contraction.

## Main results

* `StatementNotions.OpenModuli.Universal.between_comp_mem_discChains`: discs fed into discs.
* `StatementNotions.OpenModuli.Universal.between_discCone_comp`,
  `StatementNotions.OpenModuli.Universal.between_comp_discCone`: small discs and contractions.
-/

open CategoryTheory Simplicial ChainFactorization Set DerivedExtension
open scoped Manifold Prod

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet OrientedCategory Universal ChainDGCategory DGSymmetricMonoidalCategory

section General

variable {K : Type u} [CommRing K] {d : ℤ} {X Y Z : OrientedSimplicialSet.{u}}

/-- Products of chains of parts are chains of a part that contains the products of simplices. -/
theorem OrientedPairing.cross_mem_partChains (P : OrientedPairing X Y Z)
    {A : X.simplices.Subcomplex} {B : Y.simplices.Subcomplex} {C : Z.simplices.Subcomplex}
    (h : ∀ {n : ℕ} {a : X.simplices _⦋n⦌} {b : Y.simplices _⦋n⦌}, a ∈ A.obj (.op ⦋n⦌) →
      b ∈ B.obj (.op ⦋n⦌) → P.toFun n a b ∈ C.obj (.op ⦋n⦌)) {x : X.Chains K d} {y : Y.Chains K d}
    (hx : x ∈ partChains K d A) (hy : y ∈ partChains K d B) :
    P.cross K d x y ∈ partChains K d C := by
  refine (Submodule.span_le (p := (partChains K d C).comap ((P.cross K d).flip y))).2 ?_ hx
  rintro _ ⟨p, a, ha, rfl⟩
  refine (Submodule.span_le (p := (partChains K d C).comap (P.cross K d (chain K d a)))).2 ?_ hy
  rintro _ ⟨q, b, hb, rfl⟩
  rw [Submodule.comap_coe, Set.mem_preimage, cross_chain, shuffle]
  exact Submodule.smul_mem _ _ (sum_mem fun S _ => Submodule.smul_mem _ _
    (chain_mem_partChains (h (A.map _ ha) (B.map _ hb))))

end General

variable {L : Type u} {T : OrientationTheory L} {K : Type u} [CommRing K] {d : ℤ} {n : ℕ}

section Least

variable {α β : OpenBoundary L}

/-- The simplices of simply connected surfaces whose flags begin with the least filling system. -/
def IsLeast (σ : ((fillingFlags T).hom α β).simplices _⦋n⦌) : Prop :=
  ∃ x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1)), x.IsLeastAt 0 ∧ flagClass x = σ

/-- A flag that begins with the least filling system is a cone. -/
theorem IsLeast.coneClass_δ {σ : ((fillingFlags T).hom α β).simplices _⦋n + 1⦌} (hσ : IsLeast σ) :
    coneClass n (((fillingFlags T).hom α β).simplices.δ 0 σ) = σ := by
  obtain ⟨x, hx, rfl⟩ := hσ
  have h₁ : ((fillingFlags T).hom α β).simplices.δ 0 (flagClass x) = flagClass (x.pull id _) :=
    map_flagClass (SimplexCategory.δ 0) x
  rw [h₁, coneClass_flagClass]
  obtain ⟨φ, h⟩ := x.exists_isIso_pull_id
  refine (congrArg flagClass ?_).trans (flagClass_eq_of_isIso h)
  refine FlaggedFamily.ext_flag rfl rfl (Fin.cases ?_ fun i => rfl)
  refine (if_pos hx.simplyConnectedSpace).trans (Eq.trans ?_ hx.flag_eq.symm)
  exact SurfaceFamily.leastArcs_comap _

end Least

/-- Maps of simplices that keep the least filling systems commute with cones. -/
theorem map_flagCone {α β α' β' : OpenBoundary L} {r r' : ℤ}
    (F : ((fillingFlags T).hom α β).Chains K d →ₗ[K] ((fillingFlags T).hom α' β').Chains K d)
    (ψ : ∀ n, ((fillingFlags T).hom α β).simplices _⦋n⦌ →
      ((fillingFlags T).hom α' β').simplices _⦋n⦌)
    (e : ℤ) (hF : ∀ (n : ℕ) σ, F (chain K d σ) = (((e * n).negOnePow : ℤ) : K) • chain K d (ψ n σ))
    (hδ : ∀ n σ, ((fillingFlags T).hom α' β').simplices.δ 0 (ψ (n + 1) σ) =
      ψ n (((fillingFlags T).hom α β).simplices.δ 0 σ))
    (hψ : ∀ n (x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))), x.IsLeastAt 0 →
      IsLeast (ψ n (flagClass x))) {f : ((fillingFlags T).hom α β).Chains K d}
    (hf : f ∈ partChains K d (discPart T α β r)) :
    F ((flagCone α β r).chains K d f) =
      ((e.negOnePow : ℤ) : K) • (flagCone α' β' r').chains K d (F f) := by
  refine Cone.partChains_eq (f := F ∘ₗ (flagCone α β r).chains K d)
    (g := ((e.negOnePow : ℤ) : K) • ((flagCone α' β' r').chains K d ∘ₗ F)) (fun {n σ} hσ => ?_) hf
  obtain ⟨x, hx, -, rfl⟩ := hσ
  have := hx.simplyConnectedSpace
  have h : ψ (n + 1) (coneClass n (flagClass x)) = coneClass n (ψ n (flagClass x)) := by
    have h₁ := hψ (n + 1) x.cone ⟨hx.simplyConnectedSpace, if_pos hx.simplyConnectedSpace⟩
    rw [← coneClass_flagClass] at h₁
    rw [← h₁.coneClass_δ, hδ, δ_zero_coneClass]
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, Cone.chains_chain, hF, hF,
    map_smul, Cone.chains_chain, smul_smul]
  refine congrArg₂ (· • ·) ?_ (congrArg _ h)
  rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  congr 3
  push_cast
  ring

namespace Universal

variable (T K d) in
/-- The chains of discs between sequences of intervals. -/
def discChains (a b : List (L × L)) :
    Submodule K ((sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence b) :=
  partChains K d (discPart T (seqBoundary a) (seqBoundary b) (1 - b.length))

variable (T K d) in
/-- The contraction of the chains of discs. -/
def discCone (a b : List (L × L)) :
    ((sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence b) →ₗ[K]
      ((sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence b) :=
  (flagCone (T := T) (seqBoundary a) (seqBoundary b) (1 - b.length)).chains K d

theorem between_comp_mem_discChains {a c e b : List (L × L)} {x : L × L}
    {f : (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence [x]}
    {g : (sequence ((c ++ [x]) ++ e) : ChainCategory (fillingFlags T) K d) ⟶ sequence b}
    (ha : a ≠ []) (h : e ≠ [] ∨ b ≠ []) (hf : f ∈ discChains T K d a [x])
    (hg : g ∈ discChains T K d ((c ++ [x]) ++ e) b) :
    between c f e ≫ g ∈ discChains T K d ((c ++ a) ++ e) b := by
  rw [between_comp_eq]
  refine OrientedPairing.cross_mem_partChains _ (fun {n τ σ} hτ hσ => ?_) hg hf
  obtain ⟨y, hy, dy, rfl⟩ := hτ
  obtain ⟨x', hx, dx, rfl⟩ := hσ
  obtain ⟨z, hz, dz, pz, -⟩ := exists_feeding c a e b x x' y
  refine ⟨z, (pz ha h hx hy).1, ?_, hz.symm⟩
  rw [dz, dy, dx]
  simp

/-- The flags that are constant at the least filling system. -/
theorem _root_.StatementNotions.OpenModuli.FlaggedFamily.IsLeastAt.pull_const
    {α β : OpenClosedBoundary L} {v : FlaggedFamily T α β 0 (Fin (0 + 1))} (hv : v.IsLeastAt 0)
    (θ : Fin (n + 1) →o Fin (0 + 1)) (k : Fin (n + 1)) : (v.pull id θ).IsLeastAt k :=
  ⟨hv.simplyConnectedSpace, (congrArg v.flag (Subsingleton.elim (α := Fin 1) _ _)).trans
    (hv.flag_eq.trans (SurfaceFamily.leastArcs_comap _).symm)⟩

theorem _root_.StatementNotions.OpenModuli.SurfaceFamily.IsPolygon.comap {α β : OpenClosedBoundary L}
    {X : SurfaceFamily α β n} {V : Type*} {v : Fin α.numOpen ⊕ Fin β.numOpen → Bool → V}
    (h : X.IsPolygon v) {m : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) : (X.comap θ).IsPolygon v :=
  ⟨h.simplyConnectedSpace, fun he => by
    rw [SurfaceFamily.side_comap, SurfaceFamily.side_comap, h.side_eq he]⟩

/-- Contracting a disc that is fed into a small one. -/
theorem between_discCone_comp {a c e b : List (L × L)} {x : L × L}
    {v : FlaggedFamily T (openBoundary ((c ++ [x]) ++ e)) (openBoundary b) 0 (Fin (0 + 1))}
    (hv : v.IsLeastAt 0)
    (h : a = [] ∨ b = [] ∧ c.length + e.length = 1 ∧ v.surface.IsPolygon sideMark)
    {g : (sequence ((c ++ [x]) ++ e) : ChainCategory (fillingFlags T) K d) ⟶ sequence b}
    (hg : g = chain K d (flagClass (α := seqBoundary _) (β := seqBoundary b) v))
    {f : (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence [x]}
    (hf : f ∈ discChains T K d a [x]) :
    between c (discCone T K d a [x] f) e ≫ g = (((d * T.degree v.surface).negOnePow : ℤ) : K) •
      discCone T K d ((c ++ a) ++ e) b (between c f e ≫ g) := by
  rw [between_comp_eq, between_comp_eq]
  refine map_flagCone ((feeding (fillingFlags T) c a [x] e b).cross K d g)
    (fun n σ => (feeding (fillingFlags T) c a [x] e b).toFun n
      (((fillingFlags T).hom _ _).simplices.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
        (flagClass (α := seqBoundary _) (β := seqBoundary b) v)) σ)
    (d * T.degree v.surface) (fun n σ => ?_) (fun n σ => ?_) (fun n x' hx => ?_) hf
  · rw [hg]
    refine (OrientedPairing.cross_vertex _ _ _ (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).trans ?_
    rw [degree_flagClass]
  · refine ((feeding (fillingFlags T) c a [x] e b).map_toFun (SimplexCategory.δ 0) _ _).trans ?_
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl
  · obtain ⟨z, hz, -, -, lz⟩ := exists_feeding c a e b x x'
      (v.pull id (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom)
    refine ⟨z, lz 0 hx (hv.pull_const _ 0) (h.imp_right fun h => ⟨h.1, h.2.1, h.2.2.comap id⟩),
      hz.symm.trans ?_⟩
    exact congrArg (fun τ => (feeding (fillingFlags T) c a [x] e b).toFun n τ _)
      (map_flagClass (α := seqBoundary _) (β := seqBoundary b) _ v).symm

/-- Contracting a disc into which a small one is fed. -/
theorem between_comp_discCone {a c e b : List (L × L)} {x : L × L}
    {v : FlaggedFamily T (openBoundary a) (openBoundary [x]) 0 (Fin (0 + 1))} (hv : v.IsLeastAt 0)
    (ha : a = []) {f : (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence [x]}
    (hf : f = chain K d (flagClass (α := seqBoundary a) (β := seqBoundary [x]) v))
    {g : (sequence ((c ++ [x]) ++ e) : ChainCategory (fillingFlags T) K d) ⟶ sequence b}
    (hg : g ∈ discChains T K d ((c ++ [x]) ++ e) b) :
    between c f e ≫ discCone T K d _ b g = discCone T K d _ b (between c f e ≫ g) := by
  rw [between_comp_eq, between_comp_eq]
  refine (map_flagCone (r' := 1 - b.length)
    (((feeding (fillingFlags T) c a [x] e b).cross K d).flip f)
    (fun n σ => (feeding (fillingFlags T) c a [x] e b).toFun n σ
      (((fillingFlags T).hom _ _).simplices.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
        (flagClass (α := seqBoundary a) (β := seqBoundary [x]) v)))
    0 (fun n σ => ?_) (fun n σ => ?_) (fun n y hy => ?_) hg).trans ?_
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
    exact (congrArg ((feeding (fillingFlags T) c a [x] e b).cross K d (chain K d σ)) hf).trans
      ((feeding (fillingFlags T) c a [x] e b).cross_vertex_right σ
        (flagClass (α := seqBoundary a) (β := seqBoundary [x]) v)
          (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))
  · refine ((feeding (fillingFlags T) c a [x] e b).map_toFun (SimplexCategory.δ 0) _ _).trans ?_
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl
  · obtain ⟨z, hz, -, -, lz⟩ := exists_feeding c a e b x
      (v.pull id (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom) y
    refine ⟨z, lz 0 (hv.pull_const _ 0) hy (.inl ha), hz.symm.trans ?_⟩
    exact congrArg (fun τ => (feeding (fillingFlags T) c a [x] e b).toFun n _ τ)
      (map_flagClass (α := seqBoundary a) (β := seqBoundary [x]) _ v).symm
  · rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
    rfl

/-- Contractions respect permutations of the incoming boundaries. -/
theorem perm_comp_discCone {a b c : List (L × L)} (σ : IntervalPerm a b)
    {f : (sequence b : ChainCategory (fillingFlags T) K d) ⟶ sequence c}
    (hf : f ∈ discChains T K d b c) :
    perm σ ≫ discCone T K d b c f = discCone T K d a c (perm σ ≫ f) := by
  have h : ∀ g : (sequence b : ChainCategory (fillingFlags T) K d) ⟶ sequence c, perm σ ≫ g =
      ((fillingFlags T).before (α := seqBoundary a) (β := seqBoundary b) σ.boundaryIso
        (seqBoundary c)).mapChains K d g := fun g => ((fillingFlags T).mapChains_before _ _).symm
  rw [h, h]
  refine (map_flagCone (r' := 1 - c.length) (((fillingFlags T).before (α := seqBoundary a)
    (β := seqBoundary b) σ.boundaryIso (seqBoundary c)).mapChains K d)
      ((fillingFlags T).before (α := seqBoundary a) (β := seqBoundary b) σ.boundaryIso
        (seqBoundary c)).toFun 0 (fun n τ => ?_) (fun n τ => ?_) (fun n y hy => ?_) hf).trans ?_
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
    exact Hom.mapChains_chain _ _
  · exact ((fillingFlags T).before (α := seqBoundary a) (β := seqBoundary b) σ.boundaryIso
      (seqBoundary c)).map_toFun (SimplexCategory.δ 0) τ
  · obtain ⟨z, hz, -, lz, -⟩ := exists_before (T := T) (n := n) (α := seqBoundary a)
      (β := seqBoundary b) (γ := seqBoundary c) σ.boundaryIso y
    exact ⟨z, lz 0 hy, hz.symm⟩
  · rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
    rfl

/-- The boundary of the contraction of a small disc. -/
theorem d_discCone_vertex {a b : List (L × L)}
    {v w : FlaggedFamily T (openBoundary a) (openBoundary b) 0 (Fin (0 + 1))}
    [hv : SimplyConnectedSpace v.surface.carrier] (h : v.surface = w.surface)
    (ho : h ▸ v.orientation = w.orientation) (hw : w.flag 0 = w.surface.leastArcs) :
    ChainDGCategory.d _ _ (discCone T K d a b
      (chain K d (flagClass (α := seqBoundary a) (β := seqBoundary b) v))) =
        (show (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence b from
          chain K d (flagClass (α := seqBoundary a) (β := seqBoundary b) v)) -
            (show (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence b from
              chain K d (flagClass (α := seqBoundary a) (β := seqBoundary b) w)) := by
  obtain ⟨X, o, f, hf, hf'⟩ := v
  obtain ⟨Y, o', g, hg, hg'⟩ := w
  obtain rfl : X = Y := h
  obtain rfl : o = o' := ho
  set v : FlaggedFamily T (openBoundary a) (openBoundary b) 0 (Fin (0 + 1)) := ⟨X, o, f, hf, hf'⟩
    with hv'
  set w : FlaggedFamily T (openBoundary a) (openBoundary b) 0 (Fin (0 + 1)) := ⟨X, o, g, hg, hg'⟩
    with hw'
  have h₁ : ((fillingFlags T).hom _ _).simplices.δ 1 (coneClass 0
      (flagClass (α := seqBoundary a) (β := seqBoundary b) v)) = flagClass w := by
    rw [coneClass_flagClass]
    refine (map_flagClass (SimplexCategory.δ 1) _).trans ?_
    obtain ⟨φ, h⟩ := w.exists_isIso_pull_id
    refine (congrArg flagClass ?_).trans (flagClass_eq_of_isIso h)
    refine FlaggedFamily.ext_flag rfl rfl fun k => ?_
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (if_pos hv).trans hw.symm
  refine (congrArg _ ((flagCone _ _ _).chains_chain _)).trans
    (((flagCone _ _ (1 - b.length)).boundary_chain_toFun_zero _).trans ?_)
  exact congrArg (fun x => _ - chain K d x) h₁

end Universal

end StatementNotions.OpenModuli

end
