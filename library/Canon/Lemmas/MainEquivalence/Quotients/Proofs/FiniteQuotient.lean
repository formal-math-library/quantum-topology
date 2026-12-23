import Canon.Lemmas.InfinityCat.Stable.IdempotentCompleteStable
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibre
import Canon.Lemmas.MainEquivalence.DegreeParts.FixedArrows
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.Multiples
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.FiniteScheme
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.GeometricPoints

/-!
# Crystals on a quotient by a finite group

Let a finite group act on `X` over `Y`, with `X` finite over `Y`, such that the geometric points of
`X` over one of `Y` are an orbit.  Maps between inverse images of crystals on `Y` that the group
fixes come from exactly one map of crystals on `Y`.

See more: Grothendieck, *Sur quelques points d'algèbre homologique*, Chapter 5.

## Main results

* `SatakeTheory.MainEquivalence.exists_pieces_geometricPoint`: pushes along a finite map at a
  geometric point.
* `SatakeTheory.MainEquivalence.existsUnique_schemeInverse_map_eq`: descent of invariant maps.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite LanglandsTheory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- Fibre products with a finite map. -/
theorem exists_isPullback_of_isFinite (p : X ⟶ Y) [IsFinite p.left]
    {B : Over (Spec (CommRingCat.of k))} (y : B ⟶ Y) :
    ∃ (Z : Over (Spec (CommRingCat.of k))) (c : Z ⟶ X) (b : Z ⟶ B),
      IsPullback c b p y ∧ IsFinite b.left := by
  let Z : Over (Spec (CommRingCat.of k)) := Over.mk (Limits.pullback.snd p.left y.left ≫ B.hom)
  let c : Z ⟶ X := Over.homMk (Limits.pullback.fst p.left y.left) (by
    show Limits.pullback.fst p.left y.left ≫ X.hom = Limits.pullback.snd p.left y.left ≫ B.hom
    rw [← Over.w p, ← Over.w y, Limits.pullback.condition_assoc])
  exact ⟨Z, c, Over.homMk (Limits.pullback.snd p.left y.left) rfl,
    IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext Limits.pullback.condition)
      (IsPullback.of_hasPullback p.left y.left),
    inferInstanceAs (IsFinite (Limits.pullback.snd p.left y.left))⟩

variable [CharZero k]

/-- Inverse images along maps that compose. -/
theorem schemeInverse_of_comp {S S' S'' : Over (Spec (CommRingCat.of k))} {f : S ⟶ S'}
    {g : S' ⟶ S''} {h : S ⟶ S''} (w : f ≫ g = h) :
    schemeInverse g ⋙ schemeInverse f = schemeInverse h :=
  (schemeInverse_comp f g).symm.trans (congrArg schemeInverse w)

/-- Inverse images along an identity. -/
theorem schemeInverse_id (S : Over (Spec (CommRingCat.of k))) : schemeInverse (𝟙 S) = 𝟭 _ :=
  (congrArg Prestack.sheafPullback ((Prestack.schemeDeRham k).map_id S)).trans
    (Prestack.sheafPullback_id _)

/-- Pushes along a finite map are kept by base change. -/
theorem isUniversalArrowTo_schemeInverse {p : X ⟶ Y} [IsFinite p.left]
    (hY : IsSeparatedFiniteType Y) {Z B : Over (Spec (CommRingCat.of k))} {c : Z ⟶ X} {b : Z ⟶ B}
    {y : B ⟶ Y} (sq : IsPullback c b p y) {M : SchemeCrystals X} {G : SchemeCrystals Y}
    {u : M ⟶ (schemeInverse p).obj G} (hu : (schemeInverse p).IsUniversalArrowTo u)
    (w : schemeInverse p ⋙ schemeInverse c = schemeInverse y ⋙ schemeInverse b) :
    (schemeInverse b).IsUniversalArrowTo (M := (schemeInverse c).obj M)
      (N := (schemeInverse y).obj G) (restrictArrow (schemeInverse c) w u) :=
  isUniversalArrowTo_restrictArrow w (isKeptUniversal_schemeDeRham sq
    (isUniversallyLeftAdjointable_schemeDeRham_of_isProper p hY) hu)

/-- Pushes along a finite map at a geometric point are sums over the points above it. -/
theorem exists_pieces_geometricPoint (p : X ⟶ Y) [IsFinite p.left] (hY : IsSeparatedFiniteType Y)
    {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Y)
    {x₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ X} (h₀ : x₀ ≫ p = y)
    {W : Type*} {a : W → (X ⟶ X)}
    (h₁ : ∀ x', x' ≫ p = y → ∃ w, x₀ ≫ a w = x') (M : SchemeCrystals X) :
    ∃ (E : Type) (S : E → (SchemeCrystals X ⥤ SchemeCrystals _))
      (hS : ∀ f, schemeInverse p ⋙ S f = schemeInverse y),
      (∀ {G : SchemeCrystals Y} {u : M ⟶ (schemeInverse p).obj G},
        (schemeInverse p).IsUniversalArrowTo u → ∀ Z, Function.Bijective
          fun (φ : (schemeInverse y).obj G ⟶ Z) f => restrictArrow (S f) (hS f) u ≫ φ) ∧
      ∃ e₀ : E, ∀ e, ∃ w, schemeInverse (a w) ⋙ S e₀ = S e := by
  obtain ⟨Z, c, b, sq, _⟩ := exists_isPullback_of_isFinite p y
  obtain ⟨n, x, hx, hx', hpi⟩ := exists_isEquivalence_pi'_schemeInverse b
  have hxc (i) : (x i ≫ c) ≫ p = y := by
    rw [Category.assoc, sq.w, ← Category.assoc, hx, Category.id_comp]
  refine ⟨Fin n, fun i => schemeInverse (x i ≫ c), fun i => schemeInverse_of_comp (hxc i),
    fun {G u} hu Z' => ?_, ?_⟩
  · exact bijective_restrictArrow_of_pieces (Equiv.refl (Fin n))
      ((schemeInverse_of_comp sq.w).trans (schemeInverse_of_comp rfl).symm)
      (isUniversalArrowTo_schemeInverse hY sq hu _)
      (fun _ _ => ⟨(Functor.pi' _).map_injective, (Functor.pi' _).map_surjective⟩)
      (fun i => (schemeInverse_of_comp (hx i)).trans (schemeInverse_id _))
      (fun i => schemeInverse_of_comp rfl) _ Z'
  · obtain ⟨i₀, hi₀⟩ := hx' (sq.lift x₀ (𝟙 _) (h₀.trans (Category.id_comp _).symm))
      (sq.lift_snd _ _ _)
    refine ⟨i₀, fun i => ?_⟩
    obtain ⟨w, hw⟩ := h₁ _ (hxc i)
    refine ⟨w, schemeInverse_of_comp ?_⟩
    rw [hi₀, sq.lift_fst, hw]

/-- **Descent of invariant maps of crystals.** Let a finite group act on `X` over `Y`, with `X`
finite over `Y`, such that the geometric points of `X` over one of `Y` are one orbit. A map between
inverse images of crystals on `Y` that the group fixes comes from exactly one map on `Y`. -/
theorem existsUnique_schemeInverse_map_eq {p : X ⟶ Y} [IsFinite p.left]
    (hY : IsSeparatedFiniteType Y) {W : Type*} [Group W] [Finite W] {a : W → (X ⟶ X)}
    (ha : ∀ v w, a v ≫ a w = a (v * w)) (hap : ∀ w, a w ≫ p = p)
    (hp : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Y),
        ∃ x, x ≫ p = y ∧ ∀ x', x' ≫ p = y → ∃ w, x ≫ a w = x')
    {M N : SchemeCrystals Y} {φ : (schemeInverse p).obj M ⟶ (schemeInverse p).obj N}
    (hφ : ((ActedObject.ofFixed (hP := fun v w => schemeInverse_of_comp (ha v w))
      (fun w => schemeInverse_of_comp (hap w)) M).onArrows
        fun w => schemeInverse_of_comp (hap w)).IsInvariant φ) :
    ∃! ψ : M ⟶ N, (schemeInverse p).map ψ = φ := by
  have : IsIdempotentComplete (SchemeCrystals Y) :=
    InfinityCat.isIdempotentComplete_of_stable.{u, u + 1} (Prestack.isStableCategory_qcoh _)
      (Prestack.isCocomplete_qcoh _)
  have : Limits.HasColimitsOfShape (Discrete Unit) (SchemeCrystals Y) := inferInstance
  have hu : ∃ (G : SchemeCrystals Y) (u : (schemeInverse p).obj M ⟶ (schemeInverse p).obj G),
      (schemeInverse p).IsUniversalArrowTo u :=
    exists_universalArrow_schemeDeRham_of_isProper p hY ((schemeInverse p).obj M)
  refine existsUnique_map_of_strata _ hu
    (fun n hn M => @isIso_nsmul_id k _ _ _ (_) n hn M)
    (κ := Σ' (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K),
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Y))
    (fun s => schemeInverse s.2.2.2.2)
    (fun f h => isIso_of_geometricPoints hY f fun K i₁ i₂ i₃ y => h ⟨K, i₁, i₂, i₃, y⟩)
    (fun s => ?_) hφ
  obtain ⟨K, _, _, _, y⟩ := s
  obtain ⟨x₀, h₀, h₁⟩ := hp K y
  exact exists_pieces_geometricPoint p hY y h₀ h₁ _

end SatakeTheory.MainEquivalence
