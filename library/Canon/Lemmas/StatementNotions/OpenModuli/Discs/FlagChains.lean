/-
Chains of filling systems on one surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.FillingCover

/-!
# Chains of filling systems on one surface

An oriented surface with a monotone family of filling systems sends the chains of the ordered set of
indices to the chains of the moduli of filling systems.

## Main definitions

* `StatementNotions.OpenModuli.FlaggedFamily.chains`: this map.
* `StatementNotions.OpenModuli.SurfaceFamily.allFillings`: a surface with all of its filling systems.

* `StatementNotions.OpenModuli.SurfaceFamily.IsSmoothIso.fillings`: smoothly isomorphic surfaces have
  the same filling systems.

## Main results

* `StatementNotions.OpenModuli.FlaggedFamily.comp_chains`: gluing a surface with constant systems.
* `StatementNotions.OpenModuli.SurfaceFamily.IsSmoothIso.chains_allFillings`: the chains of smoothly
  isomorphic surfaces.
-/

open CategoryTheory Simplicial ChainFactorization Opposite Set Function

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet

variable {L : Type u} {T : OrientationTheory L} {α β γ : OpenBoundary L} {n : ℕ} {P Q : Type}
  [PartialOrder P] [PartialOrder Q]

/-- The elements of a simplex of a nerve. -/
def nerveHom (A : (nerve (ULift.{u} P)) _⦋n⦌) : Fin (n + 1) →o P :=
  ⟨fun k => (A.obj k).down, fun _ _ h => A.monotone h⟩

namespace FlaggedFamily

variable (x : FlaggedFamily T α.1 β.1 0 P)

/-- The simplex of a chain of filling systems on an oriented surface. -/
def simplex (A : (nerve (ULift.{u} P)) _⦋n⦌) : ((fillingFlags T).hom α β).simplices _⦋n⦌ :=
  flagClass (x.pull id (nerveHom A))

theorem map_simplex {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (A : (nerve (ULift.{u} P)) _⦋n⦌) :
    ((fillingFlags T).hom α β).simplices.map θ.op (x.simplex A) =
      x.simplex ((nerve (ULift.{u} P)).map θ.op A) := by
  rw [simplex, map_flagClass]
  exact flagClass_eq.2 (((flagSystem T).joined _ _ _).symm (GluingSystem.joined_of_iso
    (x.exists_isIso_pull_comp id id (nerveHom A) θ.toOrderHom)))

theorem simplex_eq {y : FlaggedFamily T α.1 β.1 0 P} (h : (flagSystem T).joined α β (.of P) x y)
    (A : (nerve (ULift.{u} P)) _⦋n⦌) : x.simplex A = y.simplex A := by
  have h' := (flagSystem T).components.pull_iso (c := .of (Fin (n + 1))) (c' := .of P)
    (Preord.ofHom (nerveHom A)) h
  exact flagClass_eq.2 h'

theorem simplex_pull (η : Q →o P) (A : (nerve (ULift.{u} Q)) _⦋n⦌) :
    (x.pull id η).simplex A =
      x.simplex ((nerveMap (OrderHom.uliftMap η).monotone.functor).app _ A) :=
  (flagClass_eq.2 (GluingSystem.joined_of_iso (S := flagSystem T) (α := α) (β := β)
    (d := .of (Fin (n + 1))) (x.exists_isIso_pull_comp id id η (nerveHom A)))).symm

/-- The simplices of filling systems on a glued surface. -/
theorem comp_simplex {y : FlaggedFamily T β.1 γ.1 0 P} {z : FlaggedFamily T α.1 γ.1 0 P} {i j}
    (h : IsComposite x y z i j) (A : (nerve (ULift.{u} P)) _⦋n⦌) :
    ((fillingFlags T).comp α β γ).toFun n (y.simplex A) (x.simplex A) = z.simplex A :=
  ((flagSystem T).components.restrict simplexPreord).comp_cls (n := n)
    ⟨_, _, h.pull id (nerveHom A)⟩

/-- The simplices of constant filling systems are degenerate. -/
theorem simplex_const (v : FlaggedFamily T α.1 β.1 0 (Fin (0 + 1))) (η : P →o Fin (0 + 1))
    (A : (nerve (ULift.{u} P)) _⦋n⦌) : (v.pull id η).simplex A =
      ((fillingFlags T).hom α β).simplices.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
        (flagClass v) := by
  rw [map_flagClass]
  have h := GluingSystem.joined_of_iso (S := flagSystem T) (α := α) (β := β)
    (d := .of (Fin (n + 1))) (v.exists_isIso_pull_comp id id η (nerveHom A))
  refine (flagClass_eq.2 h).symm.trans (congrArg (fun θ => flagClass (v.pull id θ)) ?_)
  exact OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)

theorem reverse_simplex (A : (nerve (ULift.{u} P)) _⦋n⦌) :
    x.reverse.simplex A = ((fillingFlags T).hom α β).reverse (x.simplex A) := by
  rw [simplex, pull_reverse]
  exact (((flagSystem T).components.restrict simplexPreord).reverse_cls
    (α := α) (β := β) (n := n) (x.pull id (nerveHom A))).symm

variable (K : Type u) [CommRing K] (d : ℤ)

/-- The chains of filling systems on an oriented surface. -/
def chains : (ofSSet (nerve (ULift.{u} P))).Chains K 0 →ₗ[K]
    ((fillingFlags T).hom α β).Chains K d :=
  lift (fun _ A => chain K d (x.simplex A)) (fun n A => by
    rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]) fun n A hA => by
    obtain ⟨m, hm, θ, B, rfl⟩ := hA
    exact chain_degenerate ⟨m, hm, θ, x.simplex B, x.map_simplex θ B⟩

theorem chains_chain (A : (nerve (ULift.{u} P)) _⦋n⦌) :
    x.chains K d (chain K 0 (X := ofSSet (nerve (ULift.{u} P))) A) = chain K d (x.simplex A) :=
  lift_chain _ _ _ _

theorem chains_eq {y : FlaggedFamily T α.1 β.1 0 P}
    (h : (flagSystem T).joined α β (.of P) x y) : x.chains K d = y.chains K d :=
  chains_ext fun A => by
    rw [chains_chain, chains_chain, x.simplex_eq h]

/-- The chains of a family of filling systems with other indices. -/
theorem chains_pull (η : Q →o P) (c : (ofSSet (nerve (ULift.{u} Q))).Chains K 0) :
    (x.pull id η).chains K d c = x.chains K d
      ((homOfSSet (nerveMap (OrderHom.uliftMap η).monotone.functor)).mapChains K 0 c) := by
  refine LinearMap.congr_fun (f := (x.pull id η).chains K d) (g := x.chains K d ∘ₗ
    (homOfSSet (nerveMap (OrderHom.uliftMap η).monotone.functor)).mapChains K 0)
    (chains_ext fun A => ?_) c
  rw [LinearMap.comp_apply, Hom.mapChains_chain, chains_chain, simplex_pull]
  exact (x.chains_chain K d _).symm

theorem reverse_chains (c : (ofSSet (nerve (ULift.{u} P))).Chains K 0) :
    x.reverse.chains K d c = ((d.negOnePow : ℤ) : K) • x.chains K d c := by
  refine LinearMap.congr_fun (f := x.reverse.chains K d) (g := ((d.negOnePow : ℤ) : K) •
    x.chains K d) (chains_ext fun A => ?_) c
  rw [LinearMap.smul_apply, chains_chain, chains_chain, reverse_simplex, chain_reverse]

/-- Chains of filling systems on a surface glued from two, one of them with constant systems. -/
theorem comp_chains {v : FlaggedFamily T α.1 β.1 0 (Fin (0 + 1))} {η : P →o Fin (0 + 1)}
    {y : FlaggedFamily T β.1 γ.1 0 P} {z : FlaggedFamily T α.1 γ.1 0 P} {i j}
    (hx : (flagSystem T).joined α β (.of P) x (v.pull id η)) (h : IsComposite x y z i j)
    (c : (ofSSet (nerve (ULift.{u} P))).Chains K 0) :
    ((fillingFlags T).comp α β γ).cross K d (y.chains K d c) (chain K d (flagClass v)) =
      z.chains K d c := by
  refine LinearMap.congr_fun (f := (((fillingFlags T).comp α β γ).cross K d).flip
    (chain K d (flagClass v)) ∘ₗ y.chains K d) (g := z.chains K d) (chains_ext fun {n} A => ?_) c
  rw [LinearMap.comp_apply, chains_chain, chains_chain, LinearMap.flip_apply,
    OrientedPairing.cross_vertex_right _ _ _ (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0),
    ← simplex_const v η A, ← x.simplex_eq hx, comp_simplex _ h]

end FlaggedFamily

/-- Families of bijective embeddings permute the classes of arcs. -/
theorem IsEmbeddingFamily.bijective_arcs {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] {φ : ExtendedSimplex n → M → N}
    (h : IsEmbeddingFamily φ) (hs : ∀ b, Surjective (φ b)) : Bijective h.arcs := by
  obtain ⟨ψ, hψ, h', -⟩ := h.exists_desc h (fun b y => .inl (hs b y)) (.refl _) (.refl _)
    fun b x y => (h.injective b).eq_iff
  refine bijective_iff_has_inverse.2 ⟨hψ.arcs, fun A => ?_, fun A => ?_⟩
  · rw [← h.arcs_comp hψ (.refl _) fun b x => (h' b x).symm,
      IsEmbeddingFamily.arcs_eq_self _ fun _ _ => rfl]
  · rw [← hψ.arcs_comp h (.refl _) fun b y => ?_, IsEmbeddingFamily.arcs_eq_self _ fun _ _ => rfl]
    obtain ⟨x, rfl⟩ := hs b y
    rw [h']

namespace SurfaceFamily

/-- An oriented surface with all of its filling systems. -/
def allFillings {α β : OpenClosedBoundary L} (X : SurfaceFamily α β 0) (o : T.Or X) :
    FlaggedFamily T α β 0 X.Fillings where
  surface := X
  orientation := o
  flag A := A.1
  isFilling_flag A := A.2
  monotone_flag _ _ h := h

/-- Any two orientations agree up to the opposite. -/
theorem exists_eq_ite {α β : OpenClosedBoundary L} {X : SurfaceFamily α β n} (hT : T.IsSmooth)
    (a b : T.Or X) : ∃ k : ℤ, a = if Even k then b else T.neg b := by
  rcases hT.eq_or_eq_neg a b with rfl | rfl
  exacts [⟨0, (if_pos .zero).symm⟩, ⟨1, (if_neg Int.not_even_one).symm⟩]

/-- The chains of filling systems for two orientations. -/
theorem chains_allFillings_ite {X : SurfaceFamily α.1 β.1 0} (a : T.Or X) (k : ℤ) (K : Type u)
    [CommRing K] (d : ℤ) (c : (ofSSet (nerve (ULift.{u} X.Fillings))).Chains K 0) :
    (X.allFillings (if Even k then a else T.neg a)).chains (α := α) (β := β) K d c =
      (((d * k).negOnePow : ℤ) : K) • (X.allFillings a).chains K d c := by
  split_ifs with h
  · rw [Int.negOnePow_even _ (h.mul_left d), Units.val_one, Int.cast_one, one_smul]
  · obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.1 h
    rw [(Int.negOnePow_eq_iff _ d).2 ⟨d * m, by ring⟩]
    exact (X.allFillings a).reverse_chains K d c

namespace IsSmoothIso

section Fillings

variable {α β : OpenClosedBoundary L} {X Y : SurfaceFamily α β n}
  {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsSmoothIso X Y φ)

/-- The filling systems of smoothly isomorphic surfaces correspond to each other. -/
def fillings : X.Fillings ≃o Y.Fillings :=
  .ofSurjective (.ofMapLEIff (fun A => ⟨_, h.isFilling A.2⟩) fun _ _ =>
    image_subset_image_iff (h.isEmbeddingFamily.bijective_arcs h.surjective).1) fun A => by
      obtain ⟨ψ, hψ, -, h'⟩ := h.exists_symm
      exact ⟨⟨_, hψ.isFilling A.2⟩, Subtype.ext ((hψ.isEmbeddingFamily.image_arcs_comp _ (.refl _)
        (fun b x => (h' b x).symm) _).trans (IsEmbeddingFamily.image_arcs_eq_self _
          (fun _ _ => rfl) _))⟩

end Fillings

/-- The chains of a family of filling systems are chains of all filling systems of any smoothly
isomorphic surface. -/
theorem chains_eq_allFillings {x : FlaggedFamily T α.1 β.1 0 P} {Y : SurfaceFamily α.1 β.1 0}
    {φ : ExtendedSimplex 0 → x.surface.carrier → Y.carrier} (h : IsSmoothIso x.surface Y φ)
    (hT : T.IsSmooth) {b : T.Or Y} (hb : T.Carries φ x.orientation b) (θ : P →o Y.Fillings)
    (hθ : ∀ k, (θ k).1 = h.isEmbeddingFamily.arcs '' x.flag k) (K : Type u) [CommRing K] (d : ℤ)
    (c : (ofSSet (nerve (ULift.{u} P))).Chains K 0) :
    x.chains K d c = (Y.allFillings b).chains (α := α) (β := β) K d
      ((homOfSSet (nerveMap (OrderHom.uliftMap θ).monotone.functor)).mapChains K 0 c) := by
  let y : FlaggedFamily T α.1 β.1 0 P :=
    ⟨Y, b, fun k => (θ k).1, fun k => (θ k).2, fun _ _ h' => θ.monotone h'⟩
  have h1 : (flagSystem T).joined α β (.of P) x y := joined_of_isSmoothIso hT h hb hθ
  rw [x.chains_eq K d (((flagSystem _).joined _ _ _).trans h1 (((flagSystem _).joined _ _ _).symm
    (GluingSystem.joined_of_iso y.exists_isIso_pull_id)))]
  exact (Y.allFillings b).chains_pull K d θ c

/-- The chains of filling systems of smoothly isomorphic surfaces. -/
theorem chains_allFillings {X Y : SurfaceFamily α.1 β.1 0}
    {φ : ExtendedSimplex 0 → X.carrier → Y.carrier} (h : IsSmoothIso X Y φ) (hT : T.IsSmooth)
    {a : T.Or X} {b : T.Or Y} (hab : T.Carries φ a b) (K : Type u) [CommRing K] (d : ℤ)
    (c : (ofSSet (nerve (ULift.{u} X.Fillings))).Chains K 0) :
    (X.allFillings a).chains (α := α) (β := β) K d c =
      (Y.allFillings b).chains K d ((homOfSSet (nerveMap (OrderHom.uliftMap
        (h.fillings : X.Fillings →o Y.Fillings)).monotone.functor)).mapChains K 0 c) :=
  h.chains_eq_allFillings (x := X.allFillings a) hT hab _ (fun _ => rfl) K d c

end IsSmoothIso

end SurfaceFamily

end StatementNotions.OpenModuli

end
