import Canon.Lemmas.MainEquivalence.Hecke.CellArcs
import Canon.Lemmas.MainEquivalence.Hecke.DeformedValues
import Canon.Lemmas.MainEquivalence.Hecke.LoopDeformationValues
import Canon.Lemmas.MainEquivalence.Hecke.LoopDeformations
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopTangents
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.OrbitCovectors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PointedCharts
import Canon.Lemmas.MainEquivalence.Nilpotency.Power

/-!
# Moved covectors agree along changed bundles

Let `g` be a loop in a cell over a smooth algebra and `ξ` a covector at a bundle with a frame at a
moving point.  A covector that is moved by `g` on the changed bundle has the values of `ξ` minus
the motion of the point times the value of `ξ` on the velocity of `g`.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_agrees`: for loops whose tangents do not count.
* `SatakeTheory.MainEquivalence.exists_hom_agrees_of_cell`: for loops in a cell.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsSpectral LaurentSeries Opposite
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.OneLabel (loopPointOver)
open scoped LaurentSeries PowerSeries TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)}
  {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage y)}
  {ht : IsUniformizerAt y t} {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

section Moved

variable {E : BunPoint X (hopfGroup k H)} {r : DiscFrame ht E}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) E}

/-- Moved covectors vanish on the tangents of products of an arc, a fixed loop and an arc. -/
theorem IsMoved.loopForm_add_integral {g₁ h₁ : LoopGroup k H E.algebra}
    {F : Glueing (r.offPoint.move (loopSection k H E.algebra g₁))}
    {Φ : Covector (X := bunStack X (hopfGroup k H)) F.toBun} (h : IsMoved r ξ g₁ Φ)
    {a : ArcGroup k H E.algebra} (ha : g₁ = ArcGroup.toLoopGroup k H E.algebra a * h₁)
    (v w : tangentSpace k H E.algebra⟦X⟧) :
    loopForm (discFrame F) Φ (tangentAdjoint h₁⁻¹ (integral v) + integral w) = 0 := by
  have e : tangentAdjoint g₁ (tangentAdjoint h₁⁻¹ (integral v) + integral w) =
      tangentAdjoint (ArcGroup.toLoopGroup k H E.algebra a) (integral v) +
        tangentAdjoint g₁ (integral w) := by
    rw [map_add, ← tangentAdjoint_mul_apply, ha, mul_inv_cancel_right]
  refine (h _).trans ((congrArg (loopForm r ξ) e).trans ((map_add (loopForm r ξ) _ _).trans ?_))
  rw [h.loopForm_eq_zero w, loopForm_of_mem_range r ξ ⟨a, rfl⟩ v, add_zero]

/-- Covectors moved by the product of a loop and an arc vanish on the integral tangent vectors,
conjugated by the loop. -/
theorem IsMoved.loopForm_eq_zero_of_mul {g₀ : LoopGroup k H E.algebra}
    {c : ArcGroup k H E.algebra} {F : Glueing (r.offPoint.move (loopSection k H E.algebra
      (g₀ * ArcGroup.toLoopGroup k H E.algebra c)))}
    {Φ : Covector (X := bunStack X (hopfGroup k H)) F.toBun}
    (h : IsMoved r ξ (g₀ * ArcGroup.toLoopGroup k H E.algebra c) Φ)
    (v : tangentSpace k H E.algebra⟦X⟧) : loopForm r ξ (tangentAdjoint g₀ (integral v)) = 0 := by
  have e : tangentAdjoint g₀ (integral v) =
      tangentAdjoint (g₀ * ArcGroup.toLoopGroup k H E.algebra c)
        (integral (tangentAdjoint c⁻¹ v)) := by
    have h₁ : integral (tangentAdjoint c⁻¹ v) =
        tangentAdjoint (ArcGroup.toLoopGroup k H E.algebra c⁻¹) (integral v) :=
      tangentMap_tangentAdjoint _ _ _
    rw [h₁, ← tangentAdjoint_mul_apply, map_inv, mul_inv_cancel_right]
  exact (congrArg (loopForm r ξ) e).trans (h.loopForm_eq_zero _)

end Moved

/-- Values of an additive map `f` that is moved from `f₀`. -/
theorem additive_sub_eq {K M : Type*} [CommRing K] [AddCommGroup M] {f f₀ : M →+ K} {A A' : M → M}
    {v w x w₁ w₂ : M} {a : K} (hx : f x = a * f w₁) (hw : f w = 0) (h : ∀ v, f v = f₀ (A' v))
    (hv : A' (A v) = v) (hw₂ : A' w₁ = w₂) : f (A v + w - x) = f₀ v - a * f₀ w₂ := by
  rw [map_sub, map_add, hx, hw, add_zero, h, h, hv, hw₂]

variable [CharZero k] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H)

section Agrees

variable [Algebra.Smooth k H] {P E Q : BunPoint X (hopfGroup k H)} {n : P ⟶ E} {r : DiscFrame ht E}
  {x : testScheme P.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {σ : PointSection P x}
  (hr : r.hom ≫ n.torsor.hom = discOverMap n.map ≫ σ.series hV hs hx)
  {hy : ratPointImage y ∈ V} (hst : X.left.presheaf.germ V _ hy s = t)
  (hn : testHom n.map ≫ x = toUnit _ ≫ y) {B : CommAlgCat.{u} k} {ρ' : B ⟶ Q.algebra}
  {σ' : P.algebra ⟶ Q.algebra} {g : LoopGroup k H B}
  (hg : IsChangedBy hV hs hx σ σ' ((loopGroupPresheaf k H).map ρ' g))
  {e : Q.algebra ⟶ E.algebra} (he : σ' ≫ e = n.map) {g₁ : LoopGroup k H E.algebra}
  (hg₁ : (loopGroupPresheaf k H).map (ρ' ≫ e) g = g₁)
  {F : Glueing (r.offPoint.move (loopSection k H E.algebra g₁))}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) E}
  {Φ : Covector (X := bunStack X (hopfGroup k H)) F.toBun} (hΦ : IsMoved r ξ g₁ Φ)
  (hw : ∀ δ : B ⟶ dualNumbers E.algebra, δ ≫ ofDualNumbers E.algebra = ρ' ≫ e →
    ∃ w : tangentSpace k H E.algebra⸨X⸩, LoopGroup.map k H δ.hom g =
      LoopGroup.map k H (toDualNumbers E.algebra).hom g₁ * tangentLoop w ∧
        loopForm (discFrame F) Φ w = 0)
  {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme P.algebra))
    (testHom n.map)}
  (hθ : ∀ (D : tangentVectors n.map.hom) (a : E.algebra), ξ.toFun n D = a →
    θ.toFun (toPoint n.map) D = a - D.1 (curveValue x hx s) *
      loopForm r ξ (velocity (derivationT k E.algebra) g₁))

include hG hr hst hn hg he hg₁ hΦ hw hθ

/-- **Moved covectors agree along bundles changed by a loop**, if they vanish on the tangents of the
loop. -/
theorem exists_hom_agrees : ∃ u : Q ⟶ F.toBun, u.map = e ∧
    Agrees (W := bunStack X (hopfGroup k H)) σ' u Φ θ := by
  obtain ⟨u, hu, h⟩ := exists_hom_toFun_eq hg hr hst hn he (g₀ := g₁) (by rw [← hg₁]; rfl) F
  subst hu
  refine ⟨u, rfl, fun D D' hD => ?_⟩
  obtain ⟨v, hv⟩ := exists_isDeformedBy hr hst hn hG D'
  obtain ⟨w, hw, hw'⟩ := hw (ρ' ≫ CommAlgCat.ofHom (expansionAlong u.map.hom D))
    (CommAlgCat.hom_ext (AlgHom.ext fun b => fst_expansionAlong u.map.hom D (ρ'.hom b)))
  have h₁ := (h D D' v w hD hv hw Φ).trans (loopForm_discFrame F Φ _)
  have hΦ' (v : tangentSpace k H E.algebra⸨X⸩) :
      F.loopForm Φ v = loopForm r ξ (tangentAdjoint g₁ v) :=
    (loopForm_discFrame F Φ v).symm.trans (hΦ v)
  have h' (v : tangentSpace k H E.algebra⸨X⸩) :
      tangentAdjoint g₁ (tangentAdjoint g₁⁻¹ v) = v := by
    simpa using tangentAdjoint_inv_tangentAdjoint g₁⁻¹ v
  exact (h₁.trans (additive_sub_eq (f := F.loopForm Φ) (F.loopForm_smul Φ _ _)
    ((loopForm_discFrame F Φ w).symm.trans hw') hΦ' (h' v) (h' _))).trans
      (hθ D' _ (hv.toFun_eq ξ)).symm

end Agrees

variable {P : BunPoint X (hopfGroup k H)} {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
  {r : DiscFrame ht ⟨.of k K, T⟩} {n : P ⟶ (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {B₀ : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : B₀.IsDominant l)
  {ρ : MatrixRealisation k H} {N : ℕ} {x : testScheme P.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {σ : PointSection P x}
  (hr : r.hom ≫ n.torsor.hom = discOverMap n.map ≫ σ.series hV hs hx)
  {hy : ratPointImage y ∈ V} (hst : X.left.presheaf.germ V _ hy s = t)
  (hn : testHom n.map ≫ x = toUnit _ ≫ y) {g₀ : LoopGroup k H (CommAlgCat.of k K)}
  {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme P.algebra))
    (testHom n.map)}
  (hθ : ∀ (D : tangentVectors n.map.hom) (a : K), ξ.toFun n D = a →
    θ.toFun (toPoint n.map) D = a - D.1 (curveValue x hx s) *
      loopForm r ξ (velocity (derivationT k K) g₀))

include hG hl hr hst hn hθ

/-- **Moved covectors agree along bundles changed by a loop in a cell.** -/
theorem exists_hom_agrees_of_cell {Q : BunPoint X (hopfGroup k H)} {B : CommAlgCat.{u} k}
    [Algebra.Smooth k B] (ρ' : B ⟶ Q.algebra) (σ' : P.algebra ⟶ Q.algebra) {g : LoopGroup k H B}
    (hg : OneLabel.HasLevel ρ N g)
    (hgl : Set.range (loopPointOver hg).left ⊆ ρ.schubertCell B₀ N l)
    (hQ : IsChangedBy hV hs hx σ σ' ((loopGroupPresheaf k H).map ρ' g))
    (e : Q.algebra ⟶ .of k K) (he : σ' ≫ e = n.map) {g₁ : LoopGroup k H (CommAlgCat.of k K)}
    (hg₁ : (loopGroupPresheaf k H).map (ρ' ≫ e) g = g₁) (c : ArcGroup k H (CommAlgCat.of k K))
    (hc : g₀ * ArcGroup.toLoopGroup k H _ c = g₁)
    (F : Glueing (r.offPoint.move (loopSection k H (.of k K) g₁)))
    (Φ : Covector (X := bunStack X (hopfGroup k H)) F.toBun)
    (hΦ : IsMoved (E := ⟨.of k K, T⟩) r ξ g₁ Φ) : ∃ u : Q ⟶ F.toBun, u.map = e ∧
      Agrees (W := bunStack X (hopfGroup k H)) σ' u Φ θ := by
  have : Algebra.Smooth k H := hG.1
  have : _root_.IsReduced B := isReduced_of_smooth k B
  have hv : loopForm r ξ (velocity (derivationT k K) g₁) =
      loopForm r ξ (velocity (derivationT k K) g₀) := by
    subst hc
    rw [velocity_mul, velocity_toLoopGroup, map_add]
    exact add_eq_left.2 (hΦ.loopForm_eq_zero_of_mul (E := ⟨.of k K, T⟩) _)
  refine exists_hom_agrees hG hr hst hn hQ he hg₁ hΦ (fun δ hδ => ?_) fun D a ha =>
    (hθ D a ha).trans (by rw [← hv])
  obtain ⟨C, φ, hφ, hq, a, b, h⟩ := exists_smooth_arcs hG B₀ hl hg hgl
    (PrimeSpectrum.comap (ρ' ≫ e).hom.toRingHom ⊥)
  obtain ⟨a₁, h₁, v, w, h₂, h₃⟩ := exists_map_eq_tangentLoop_of_smooth hφ hq h
    (fun κ δ => by
      rw [LanglandsTheory.map_loopTranslation, LanglandsTheory.map_loopTranslation,
        LanglandsTheory.map_loopTranslation]) hδ
  exact ⟨_, h₃.trans (by rw [← hg₁]; rfl), hΦ.loopForm_add_integral (hg₁.symm.trans h₂) v w⟩

end SatakeTheory.MainEquivalence
