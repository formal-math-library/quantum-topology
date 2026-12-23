import Canon.Lemmas.MainEquivalence.TwoCharts.Proofs.AffineSupports
import Canon.Lemmas.MainEquivalence.TwoCharts.Proofs.FreeCrystal
import Canon.Lemmas.MainEquivalence.TwoCharts.Proofs.Paths

/-!
# The degrees of direct images between smooth affine schemes

Let `R` and `R'` be quotients of smooth algebras `A` and `A'` by ideals that have the same zeros in
an algebra `W` over both, and let `Y` be the functions on these zeros. Let a path of `Y` that moves
neither `A` nor `A'` lead from the identity to a map through an algebra `D`. The maps to a direct
image along `W` of a crystal on `R`, from the crystals on `R'`, are then seen on `D`. So the degrees
of the direct image are bounded by the dimension of `D`.

## Main results

* `SatakeTheory.MainEquivalence.subsingleton_hom_of_path`
* `SatakeTheory.MainEquivalence.isLE_of_path`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedCategory DerivedGeometry DerivedGeometry.Prestack
open LanglandsTheory LanglandsTheory.CrystalPoint
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open scoped Polynomial

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {A A' R R' W Y D : Type u}
  [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] [Algebra.Smooth k A'] [CommRing R]
  [Algebra k R] [Algebra.Smooth k R] [CommRing R'] [Algebra k R'] [CommRing W] [Algebra k W]
  [Algebra.Smooth k W] [CommRing Y] [Algebra k Y] [CommRing D] [Algebra k D]
  [Algebra.FiniteType k D] {d : ℕ} (x : CoordinateSystem k R (Fin d)) {z : A →ₐ[k] R}
  {z' : A' →ₐ[k] R'}
  (hz' : Function.Surjective z') {m : A →ₐ[k] W} {n : A' →ₐ[k] W} {t : W →ₐ[k] Y}
  (ht : Function.Surjective t) (hn : (RingHom.ker t).radical = ((RingHom.ker z').map n).radical)
  {q : Y →ₐ[k] D} {s : D →ₐ[k] Y} {π : Y →ₐ[k] Y[X]} (h₀ : ∀ b, (π b).eval 0 = s (q b))
  (h₁ : ∀ b, (π b).eval 1 = b) (hm₁ : ∀ a, π (t (m a)) = Polynomial.C (t (m a)))
  (hn₁ : ∀ a, π (t (n a)) = Polynomial.C (t (n a))) {g : R →ₐ[k] D} {g' : R' →ₐ[k] D}
  (hg : g.comp z = q.comp (t.comp m)) (hg' : g'.comp z' = q.comp (t.comp n))

include x hz' ht hn h₀ h₁ hm₁ hn₁ hg hg'

/-- **Maps to a direct image**: a crystal on `R'` that is bounded on `D` has no maps to the direct
image of a crystal in high degrees on `R`. -/
theorem subsingleton_hom_of_path {J : AlgSheaves (deRhamSpec k) A} {b : ℤ}
    (hJ : ∀ i < b, ChartsVanish (X := specOver (CommAlgCat.of k R))
      ((algHomPullback (deRhamSpec k) z).obj J).as.as i)
    {K : AlgSheaves (deRhamSpec k) A'} (hK : ∀ F : AlgSheaves (deRhamSpec k) A', Subsingleton
      ((algHomPullback (deRhamSpec k) n).obj F ⟶ (algHomPullback (deRhamSpec k) m).obj J) →
        Subsingleton (F ⟶ K)) {L : AlgSheaves (deRhamSpec k) R'} {c : ℤ}
    (hL : HasChartBound (schemePrestack (specOver (CommAlgCat.of k D))) c
      ((algHomPullback (deRhamSpec k) g').obj L).as.as) (hc : c + 1 < b) :
    Subsingleton (L ⟶ (algHomPullback (deRhamSpec k) z').obj K) := by
  let F {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) :=
    algHomPullback (deRhamSpec k) f
  have hF {R S T : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing T]
      [Algebra k T] (f : R →ₐ[k] S) (g : S →ₐ[k] T) (M : AlgSheaves (deRhamSpec k) R) :
      (F (g.comp f)).obj M = (F g).obj ((F f).obj M) :=
    Functor.congr_obj (algHomPullback_comp (deRhamSpec k) f g) M
  obtain ⟨P, hP, ⟨i⟩⟩ : ∃ P : AlgSheaves (deRhamSpec k) A',
    supportedOn (RingHom.ker z') P ∧ Nonempty ((F z').obj P ≅ L) := exists_supportedOn_iso hz' rfl L
  have hS₀ : Subsingleton ((F g').obj L ⟶ (F g).obj ((F z).obj J)) :=
    subsingleton_hom_pullback (R := CommAlgCat.of k R) (C := CommAlgCat.of k D) x
      (CommAlgCat.ofHom g) hL hJ hc
  have hS₁ : Subsingleton ((F g').obj ((F z').obj P) ⟶ (F g).obj ((F z).obj J)) :=
    (((F g').mapIso i).homCongr (Iso.refl _)).subsingleton
  rw [← hF, ← hF, hg, hg', hF _ q, hF _ q] at hS₁
  have hS₂ := (injective_algHomPullback_map_of_path h₀ h₁ (f := t.comp n) (f' := t.comp m) hn₁ hm₁
    P J).subsingleton
  rw [hF, hF] at hS₂
  have := hK P (bijective_algHomPullback_map_of_supportedOn ht hn (supportedOn_algHomPullback hP n)
    _).1.subsingleton
  have : Subsingleton ((F z').obj P ⟶ (F z').obj K) :=
    (bijective_algHomPullback_map_of_supportedOn hz' rfl hP K).2.subsingleton
  exact (i.homCongr (Iso.refl _)).symm.subsingleton

variable [Algebra.Smooth k A] [Algebra.Smooth k R'] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hz : Function.Surjective z) {d' e e' : ℕ} (y : CoordinateSystem k A (Fin e))
  (x' : CoordinateSystem k R' (Fin d')) (y' : CoordinateSystem k A' (Fin e')) {r : ℕ}
  (hr : ringKrullDim D ≤ r)

include hz y x' y' hr

/-- **The degrees of a direct image**: that of a crystal on the zeros of the first ideal in
nonpositive degrees lies in degrees at most `dim D + 1`, if the codimension of the second ideal is
at most that of the first one. -/
theorem isLE_of_path {J : AffineCrystals k A} (hJ : supportedOn (RingHom.ker z) J)
    (hJ₀ : ((complexCrystal k A).inv.obj J).IsLE 0) {K : AffineCrystals k A'}
    (hK : supportedOn (RingHom.ker z') K) (hK' : ∀ F : AlgSheaves (deRhamSpec k) A', Subsingleton
      ((algHomPullback (deRhamSpec k) n).obj F ⟶ (algHomPullback (deRhamSpec k) m).obj J) →
        Subsingleton (F ⟶ K))
    (hed : e' + d ≤ e + d') : ((complexCrystal k A').inv.obj K).IsLE (r + 1) := by
  refine (isLE_pullback_iff_of_supportedOn hz' rfl x' y' hK (r + 1)).2
    ((DerivedCategory.isLE_iff _ _).2 fun j hj => isZero_homology_of_freeCrystal ?_)
  have h := hasChartBound_freeCrystal_pullback x' hr g' (Iso.refl ((freeCrystal k R')⟦-j⟧))
  have h' := (isLE_pullback_iff_of_supportedOn hz rfl x y hJ 0).1 hJ₀
  exact subsingleton_hom_of_path x hz' ht hn h₀ h₁ hm₁ hn₁ hg hg' (b := e - d)
    (fun i hi => (chartsVanish_iff_isZero_homology x _ i).2
      ((DerivedCategory.isLE_iff _ _).1 h' _ (by lia))) hK' h (by lia)

end SatakeTheory.MainEquivalence

end
