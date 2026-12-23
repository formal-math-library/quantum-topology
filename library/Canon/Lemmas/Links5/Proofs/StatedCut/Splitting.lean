/-
The splitting homomorphisms of the two stated skein algebras correspond.
-/
import Canon.Lemmas.Links5.Proofs.StatedCut.Edge
import Canon.Lemmas.Links5.Proofs.StatedCut.MarkedSkein
import Canon.Lemmas.Links5.Proofs.StatedCut.Representative
import Canon.Lemmas.Skein.Cut.SplittingHom
import Canon.Lemmas.Surface.EdgeGluingSection
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.ClassInvariance
import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassInvariant
import Canon.Other.Proofs.Skein.Stated.Splitting

/-!
# Splitting homomorphisms of the two stated skein algebras

A surface which is cut along one arc into one piece has a splitting homomorphism of stated skein
algebras of framed curves and one of stated skein algebras of bands.

## Main results

* `Links5.isSplittingHom_iff`, `Links5.exists_isSplittingHom_iff`: the two homomorphisms correspond.
-/

open Set Canon Skein
open Canon.Skein (TangleClass)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Links5

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {k : Fin G.numPieces}

/-- The lifts to the pieces of a gluing with one piece are the lifts to this piece. -/
theorem isCutLift_iff_mem_lifts (hk : ∀ j, j = k) {K : StatedSurfaceTangle (𝓡∂ 2) S.punctured}
    {K₁ : ∀ j, StatedSurfaceTangle (𝓡∂ 2) (G.piece j).punctured} :
    StatedTangle.IsCutLift (fun j => G.proj j) K K₁ ↔
      K₁ k ∈ IsSplittingHom.lifts (G.proj k) K := by
  refine ⟨fun ⟨h, h', h''⟩ => ⟨fun _ => h k, fun _ => h' k, fun _ _ => h'' k k⟩,
    fun ⟨h, h', h''⟩ => ⟨fun j => ?_, fun j => ?_, fun i j => ?_⟩⟩
  · obtain rfl := hk j
    exact h ()
  · obtain rfl := hk j
    exact h' ()
  · obtain rfl := hk i
    obtain rfl := hk j
    exact h'' () ()

variable {a b : Set (G.piece k).punctured}

/-- The seam of an edge gluing of the only piece is the cut. -/
theorem image_eq_offCut_compl (hk : ∀ j, j = k)
    {o₀ : Manifold.Orientation (𝓡∂ 2) (G.piece k).punctured}
    {o : Manifold.Orientation (𝓡∂ 2) S.punctured}
    (h : Surface.IsEdgeGluing o₀ o a b (G.proj k)) : G.proj k '' a = G.offCutᶜ := by
  obtain ⟨⟨x₀, hx₀, ha⟩, ⟨y₀, hy₀, hb⟩, hne, -, -, -, himg, -, -, hpr, -⟩ := h
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩ hoff
    obtain ⟨y, hy, hxy⟩ := himg.subset ⟨x, hx, rfl⟩
    obtain rfl : x = y := by simpa using G.injective_off_cut ⟨k, x⟩ ⟨k, y⟩ hxy.symm hoff
    rw [ha] at hx
    rw [hb] at hy
    exact hne (ha.trans ((connectedComponentIn_eq hx).trans
      ((connectedComponentIn_eq hy).symm.trans hb.symm)))
  · intro hw
    obtain ⟨c, hc⟩ : ∃ c, (w : S.carrier) ∈ (G.cutArc c).inner := by
      simpa [SurfaceGluing.offCut] using hw
    obtain ⟨x, y, hxy, hset⟩ := ncard_eq_two.1 (G.fibre_cut w ⟨c, hc⟩).1
    have hone : ∀ z : Σ j, (G.piece j).punctured, ∃ x, z = ⟨k, x⟩ := by
      rintro ⟨j, x⟩
      obtain rfl := hk j
      exact ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := hone x
    obtain ⟨y, rfl⟩ := hone y
    have hx : G.proj k x = w := hset.symm.subset (.inl rfl)
    have hy : G.proj k y = w := hset.symm.subset (.inr rfl)
    rcases hpr x y (hx.trans hy.symm) with rfl | ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd rfl hxy
    · exact ⟨x, h, hx⟩
    · exact ⟨y, h, hy⟩

variable {R : Type u} [CommRing R] {r : Rˣ}

/-- The splitting homomorphism of bands has the state sums of framed curves as values. -/
theorem exists_isIsotopic_sum_eq (h : G.IsCompatible T Tp π) (hk : ∀ j, j = k)
    {θ : Skein.StatedSkein (puncturedOrientation S) R r →ₐ[R]
      Skein.StatedSkein (puncturedOrientation (G.piece k)) R r}
    (hθ : Skein.IsSplittingHom a b (G.proj k) θ) (α : Canon.Skein.StatedTangle S.punctured) :
    ∃ (α' : Canon.Skein.StatedTangle S.punctured)
      (β : ∀ j, Canon.Skein.Tangle (G.piece j).punctured), α.IsIsotopic α' ∧
      G.IsPreimage α'.toTangle β ∧ ∀ x, markedSkeinEquiv S r x =
          Canon.Skein.StatedSkeinAlgebra.mk S.puncturedOrientation r α →
        markedSkeinEquiv (G.piece k) r (θ x) = ∑ s ∈ G.compatibleStates α' β,
          Canon.Skein.StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation r ⟨β k, s k⟩ := by
  obtain ⟨α', β, K, hα, hβ, hK, hW, hsum⟩ :=
    exists_representative.{u} h α fun j => puncturedOrientation (G.piece j)
  refine ⟨α', β, hα, hβ, fun x hx => ?_⟩
  obtain rfl : x = Skein.StatedSkein.mk _ R r K := (markedSkeinEquiv S r).injective
    (hx.trans ((Canon.Skein.StatedSkeinAlgebra.mk_eq_of_isIsotopic hα).trans
      (markedSkeinEquiv_mk hK).symm))
  rw [hθ.2 K ((StatedTangle.isWallTransverse_iff hθ.1.isPreconnected_image K).1
    (image_eq_offCut_compl hk hθ.1 ▸ hW))]
  let F : (∀ j, TangleClass (G.piece j).punctured) →
      Canon.Skein.StatedSkeinAlgebra (R := R) (G.piece k).puncturedOrientation r := fun x =>
    Ideal.Quotient.mk _ (MonoidAlgebra.single (x k) 1)
  have hbij : BijOn (fun K₁ : ∀ j, StatedSurfaceTangle (𝓡∂ 2) (G.piece j).punctured => K₁ k)
      {K₁ | StatedTangle.IsCutLift (fun j => G.proj j) K K₁}
      (IsSplittingHom.lifts (G.proj k) K) := by
    refine ⟨fun K₁ hK₁ => (isCutLift_iff_mem_lifts hk).1 hK₁, fun K₁ _ K₂ _ h12 => ?_,
      fun K₀ hK₀ => ⟨fun j => (hk j).symm ▸ K₀, (isCutLift_iff_mem_lifts hk).2 hK₀, rfl⟩⟩
    funext j
    obtain rfl := hk j
    exact h12
  refine Eq.trans ?_ ((finsum_mem_eq_of_bijOn
    (g := fun K₀ => markedSkeinEquiv (G.piece k) r (Skein.StatedSkein.mk _ R r K₀)) _ hbij
    fun K₁ _ => (markedSkeinEquiv_mk_eq (K₁ k)).symm).symm.trans (hsum F))
  refine ((markedSkeinEquiv (G.piece k) r).toAddEquiv.map_finsum _).trans
    (finsum_congr fun K₀ => ?_)
  exact (markedSkeinEquiv (G.piece k) r).toAddEquiv.map_finsum _

/-- **The splitting homomorphisms of the two stated skein algebras correspond.**  Let a surface be
cut into one piece.  A homomorphism of the algebras of bands is the splitting homomorphism exactly
when the surface is this piece with two boundary edges glued and the corresponding homomorphism of
the algebras of framed curves is the splitting homomorphism. -/
theorem isSplittingHom_iff (h : G.IsCompatible T Tp π) (hk : ∀ j, j = k)
    {θ : Skein.StatedSkein (puncturedOrientation S) R r →ₐ[R]
      Skein.StatedSkein (puncturedOrientation (G.piece k)) R r}
    {θ' : Canon.Skein.StatedSkeinAlgebra S.puncturedOrientation r →ₐ[R]
      Canon.Skein.StatedSkeinAlgebra (G.piece k).puncturedOrientation r}
    (hθ : ∀ x, θ' (markedSkeinEquiv S r x) = markedSkeinEquiv (G.piece k) r (θ x)) :
    Skein.IsSplittingHom a b (G.proj k) θ ↔
      Surface.IsEdgeGluing (puncturedOrientation (G.piece k)) (puncturedOrientation S) a b
        (G.proj k) ∧ G.IsSplittingHom k r θ' := by
  have key : ∀ (θ : Skein.StatedSkein (puncturedOrientation S) R r →ₐ[R]
      Skein.StatedSkein (puncturedOrientation (G.piece k)) R r)
      (θ' : Canon.Skein.StatedSkeinAlgebra S.puncturedOrientation r →ₐ[R]
        Canon.Skein.StatedSkeinAlgebra (G.piece k).puncturedOrientation r),
      (∀ x, θ' (markedSkeinEquiv S r x) = markedSkeinEquiv (G.piece k) r (θ x)) →
      Skein.IsSplittingHom a b (G.proj k) θ → G.IsSplittingHom k r θ' := by
    refine fun θ θ' hθ hs => ⟨hk, fun α β hβ => ?_⟩
    obtain ⟨α', β', hα, hβ', hsum⟩ := exists_isIsotopic_sum_eq h hk hs α
    obtain ⟨x, hx⟩ := (markedSkeinEquiv S r).surjective
      (Canon.Skein.StatedSkeinAlgebra.mk S.puncturedOrientation r α)
    rw [← hx, hθ, hsum x hx, ← SurfaceGluing.onePieceHom_classSum hk,
      ← SurfaceGluing.onePieceHom_classSum hk, h.classSum_eq_of_isIsotopic hα hβ hβ']
  refine ⟨fun hs => ⟨hs.1, key θ θ' hθ hs⟩, fun ⟨hab, hs⟩ => ?_⟩
  obtain ⟨θ₀, hθ₀, -⟩ := hab.existsUnique_isSplittingHom (R := R) (r := r)
  let θ₀' := ((markedSkeinEquiv (G.piece k) r).toAlgHom.comp θ₀).comp
    (markedSkeinEquiv S r).symm.toAlgHom
  have hθ₀' : ∀ x, θ₀' (markedSkeinEquiv S r x) = markedSkeinEquiv (G.piece k) r (θ₀ x) := fun x =>
    congrArg (fun y => markedSkeinEquiv (G.piece k) r (θ₀ y))
      ((markedSkeinEquiv S r).symm_apply_apply x)
  have he : θ' = θ₀' := SurfaceGluing.algHom_ext_of_isPreimage h.exists_isIsotopic_isPreimage
    fun α β hβ => (hs.2 α β hβ).trans ((key θ₀ θ₀' hθ₀' hθ₀).2 α β hβ).symm
  obtain rfl : θ = θ₀ := AlgHom.ext fun x => (markedSkeinEquiv (G.piece k) r).injective
    ((hθ x).symm.trans ((DFunLike.congr_fun he _).trans (hθ₀' x)))
  exact hθ₀

/-- **Splitting along one arc.**  A surface which is cut along one arc into one piece is this piece
with two boundary edges glued, and the splitting homomorphisms of the two stated skein algebras for
this gluing correspond. -/
theorem exists_isSplittingHom_iff (h : G.IsCompatible T Tp π) (hk : ∀ j, j = k)
    (hc : G.numCuts = 1) :
    ∃ a b : Set (G.piece k).punctured,
      ∀ (θ : Skein.StatedSkein (puncturedOrientation S) R r →ₐ[R]
        Skein.StatedSkein (puncturedOrientation (G.piece k)) R r)
        (θ' : Canon.Skein.StatedSkeinAlgebra S.puncturedOrientation r →ₐ[R]
          Canon.Skein.StatedSkeinAlgebra (G.piece k).puncturedOrientation r),
        (∀ x, θ' (markedSkeinEquiv S r x) = markedSkeinEquiv (G.piece k) r (θ x)) →
          (Skein.IsSplittingHom a b (G.proj k) θ ↔ G.IsSplittingHom k r θ') := by
  obtain ⟨a, b, hab⟩ := exists_isEdgeGluing h hk hc
  exact ⟨a, b, fun _ _ hθ => (isSplittingHom_iff h hk hθ).trans (and_iff_right hab)⟩

end Links5
