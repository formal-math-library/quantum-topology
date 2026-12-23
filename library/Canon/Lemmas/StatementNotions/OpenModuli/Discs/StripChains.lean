/-
Chains of filling systems of surfaces that are glued to strips.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Feeding
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.FlagChains

/-!
# Chains of filling systems and strips

Strips that are glued to a surface bring no new filling systems. So chains of filling systems that
are composed with strips are chains of the glued surface.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.chains_comp_strip`: strips after a surface.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.strip_comp_chains`: strips before a surface.
-/

open CategoryTheory Simplicial ChainFactorization Opposite Set

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet SurfaceFamily

variable {L : Type u}

namespace FlaggedFamily

variable {T : OrientationTheory L} {α β γ : OpenBoundary L} {P : Type} [PartialOrder P]
  (K : Type u) [CommRing K] (d : ℤ)

/-- Chains of filling systems followed by strips. -/
theorem stripChain_comp_chains {e : BoundaryIso β.1 γ.1} {x : FlaggedFamily T α.1 β.1 0 P}
    {y : FlaggedFamily T β.1 γ.1 0 P} {z : FlaggedFamily T α.1 γ.1 0 P} {i j} (hy : IsStrip e y)
    (h : IsComposite x y z i j) (c : (ofSSet (nerve (ULift.{u} P))).Chains K 0) :
    ((fillingFlags T).comp α β γ).cross K d ((fillingFlags T).stripChain K d e)
      (x.chains K d c) = z.chains K d c := by
  rw [← OrientedCategory.mapChains_after]
  refine LinearMap.congr_fun (f := ((fillingFlags T).after α e).mapChains K d ∘ₗ x.chains K d)
    (chains_ext fun A => ?_) c
  rw [LinearMap.comp_apply, chains_chain, chains_chain, Hom.mapChains_chain]
  exact congrArg _ ((congrArg (((fillingFlags T).comp α β γ).toFun _ · (x.simplex A))
    (strip_eq_flagClass (hy.pull id (nerveHom A)))).trans (x.comp_simplex h A))

/-- Strips followed by chains of filling systems. -/
theorem chains_comp_stripChain {e : BoundaryIso α.1 β.1} {x : FlaggedFamily T α.1 β.1 0 P}
    {y : FlaggedFamily T β.1 γ.1 0 P} {z : FlaggedFamily T α.1 γ.1 0 P} {i j} (hx : IsStrip e x)
    (h : IsComposite x y z i j) (c : (ofSSet (nerve (ULift.{u} P))).Chains K 0) :
    ((fillingFlags T).comp α β γ).cross K d (y.chains K d c)
      ((fillingFlags T).stripChain K d e) = z.chains K d c := by
  rw [← OrientedCategory.mapChains_before]
  refine LinearMap.congr_fun (f := ((fillingFlags T).before e γ).mapChains K d ∘ₗ y.chains K d)
    (chains_ext fun A => ?_) c
  rw [LinearMap.comp_apply, chains_chain, chains_chain, Hom.mapChains_chain]
  exact congrArg _ ((congrArg (((fillingFlags T).comp α β γ).toFun _ (y.simplex A))
    (strip_eq_flagClass (hx.pull id (nerveHom A)))).trans (x.comp_simplex h A))

end FlaggedFamily

namespace SurfaceFamily.IsComposite

variable {K : Type u} [Field K] {d : ℤ} {α β γ γ' : OpenBoundary L}

/-- Chains of filling systems of a surface followed by strips. -/
theorem chains_comp_strip {f : BoundaryIso γ.1 γ'.1} {S : SurfaceFamily γ.1 γ'.1 0}
    (hS : IsStrip f S) {B : SurfaceFamily α.1 γ.1 0} {B' Y : SurfaceFamily α.1 γ'.1 0} {i j}
    (h : IsComposite B S B' i j) {a a' b}
    (ha : (orientationTheory L).Glues i j a ((orientationTheory L).one hS) a') {φ}
    (hφ : IsSmoothIso B' Y φ) (hb : (orientationTheory L).Carries φ a' b)
    (θ : B.Fillings →o Y.Fillings)
    (hθ : ∀ A, (θ A).1 = hφ.isEmbeddingFamily.arcs '' (h.left.isEmbeddingFamily.arcs '' A.1)) (c) :
    ((fillingFlags (orientationTheory L)).comp α γ γ').cross K d
        ((fillingFlags (orientationTheory L)).stripChain K d f) ((B.allFillings a).chains K d c) =
      (Y.allFillings b).chains K d
        ((homOfSSet (nerveMap (OrderHom.uliftMap θ).monotone.functor)).mapChains K 0 c) := by
  let s : FlaggedFamily (orientationTheory L) γ.1 γ'.1 0 B.Fillings :=
    ⟨S, (orientationTheory L).one hS, fun _ => univ, fun _ => hS.isFilling_iff.2 rfl,
      monotone_const⟩
  have hA : ∀ A : B.Fillings, h.left.isEmbeddingFamily.arcs '' A.1 ∪
      h.right.isEmbeddingFamily.arcs '' univ = h.left.isEmbeddingFamily.arcs '' A.1 :=
    fun A => hS.image_arcs_union_right h A.2 univ
  let z : FlaggedFamily (orientationTheory L) α.1 γ'.1 0 B.Fillings :=
    ⟨B', a', fun A => h.left.isEmbeddingFamily.arcs '' A.1, fun A => hA A ▸ h.isFilling A.2
      (hS.isFilling_iff.2 rfl), fun _ _ => image_mono⟩
  rw [FlaggedFamily.stripChain_comp_chains (y := s) (z := z) K d ⟨hS, rfl⟩
    ⟨h, ha, fun A => (hA A).symm⟩]
  exact hφ.chains_eq_allFillings (isSmooth_orientationTheory L) hb θ hθ K d c

/-- Strips followed by chains of filling systems of a surface. -/
theorem strip_comp_chains {f : BoundaryIso γ.1 γ'.1} {S : SurfaceFamily γ.1 γ'.1 0}
    (hS : IsStrip f S) {D : SurfaceFamily γ'.1 β.1 0} {D' Y : SurfaceFamily γ.1 β.1 0} {i j}
    (h : IsComposite S D D' i j) {a a' b}
    (ha : (orientationTheory L).Glues i j ((orientationTheory L).one hS) a a') {φ}
    (hφ : IsSmoothIso D' Y φ) (hb : (orientationTheory L).Carries φ a' b)
    (θ : D.Fillings →o Y.Fillings)
    (hθ : ∀ A, (θ A).1 = hφ.isEmbeddingFamily.arcs '' (h.right.isEmbeddingFamily.arcs '' A.1))
    (c) : ((fillingFlags (orientationTheory L)).comp γ γ' β).cross K d
        ((D.allFillings a).chains K d c)
        ((fillingFlags (orientationTheory L)).stripChain K d f) =
      (Y.allFillings b).chains K d
        ((homOfSSet (nerveMap (OrderHom.uliftMap θ).monotone.functor)).mapChains K 0 c) := by
  let s : FlaggedFamily (orientationTheory L) γ.1 γ'.1 0 D.Fillings :=
    ⟨S, (orientationTheory L).one hS, fun _ => univ, fun _ => hS.isFilling_iff.2 rfl,
      monotone_const⟩
  have hA : ∀ A : D.Fillings, h.left.isEmbeddingFamily.arcs '' univ ∪
      h.right.isEmbeddingFamily.arcs '' A.1 = h.right.isEmbeddingFamily.arcs '' A.1 :=
    fun A => hS.image_arcs_union_left h A.2 univ
  let z : FlaggedFamily (orientationTheory L) γ.1 β.1 0 D.Fillings :=
    ⟨D', a', fun A => h.right.isEmbeddingFamily.arcs '' A.1, fun A => hA A ▸ h.isFilling
      (hS.isFilling_iff.2 rfl) A.2, fun _ _ => image_mono⟩
  rw [FlaggedFamily.chains_comp_stripChain (x := s) (z := z) K d ⟨hS, rfl⟩
    ⟨h, ha, fun A => (hA A).symm⟩]
  exact hφ.chains_eq_allFillings (isSmooth_orientationTheory L) hb θ hθ K d c

end SurfaceFamily.IsComposite

end StatementNotions.OpenModuli
