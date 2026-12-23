/-
The Jones, Alexander and Q polynomials as specialisations of the HOMFLY and Kauffman polynomials:
proof.
-/
import Canon.LinkPoly.Specializations.Statements
import Canon.Lemmas.LinkPoly.ConwayDescent
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.LinkPoly.HomflyUnique
import Canon.Lemmas.LinkPoly.KauffmanExistence
import Canon.Lemmas.LinkPoly.KauffmanUnique
import Canon.Lemmas.LinkPoly.SkeinModels
import Canon.Lemmas.Khovanov.JonesStateSum
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.CircleCard

/-!
# Specialisations of the HOMFLY and Kauffman polynomials: proof
-/

open scoped Manifold

open LaurentPolynomial

namespace LinkPoly

/-- The HOMFLY polynomial, the Kauffman polynomial and the Q polynomial exist; the Jones
polynomial is the value of the HOMFLY polynomial at `(t, t ^ (1 / 2) - t ^ (-1 / 2))` and of the
Kauffman polynomial at `(-t ^ (-3 / 4), t ^ (1 / 4) + t ^ (-1 / 4))`, the Alexander polynomial in
Conway's normalisation is the value of the HOMFLY polynomial at
`(1, t ^ (1 / 2) - t ^ (-1 / 2))`, and the Q polynomial is the value of the Kauffman polynomial
at `(1, z)`.

Route: Ohtsuki's list states the four identities as known, with a reference to the textbooks and
no proof; the textbook argument is that each polynomial is characterised by its relations, and
that the value of the other polynomial satisfies them. The proof here follows that argument.
The relations are carried along the substitutions, which are ring homomorphisms
(`LinkPoly.IsHomflyPT.map`, `LinkPoly.IsKauffmanF.map`), and the Jones state sum at `x` satisfies
the HOMFLY-PT relations with `a = x⁻²`, `z = x - x⁻¹` and the relations of the Kauffman polynomial
with `a = -A ^ 3`, `z = A + A⁻¹` at `x = A⁻²` (`LinkPoly.isHomflyPT_jonesAt`,
`LinkPoly.isKauffmanF_jonesAt`); the relations of the Q polynomial are those of Kauffman's
invariant of regular isotopy at `a = 1` (`LinkPoly.IsQPolynomial.isKauffmanLambda`).
The Alexander polynomial in Conway's normalisation is the Conway polynomial at
`z = t ^ (1 / 2) - t ^ (-1 / 2)` (`LinkPoly.eval₂_symmetrizedAlexander`), and the Conway
polynomial is here the state sum of Chmutov, Khoury and Rossi over the sets of crossings whose
smoothing is one closed curve, ascending from a starting arc. On planar codes this state sum is
the value of every function with Conway's relations (`LinkPoly.eval₂_conway_eq`): the sum over
the states ascending from an arc satisfies Conway's skein relation at every crossing
(`LinkPoly.conway.stateSum_skein`), on a descending diagram read from the first arc of its last
component only the empty state is ascending (`LinkPoly.conway.stateSum_of_badSet_eq_empty`),
and every arc is the first arc of the last component for a suitable order of the components, so
the state sum from any arc is computed by the descent that gives the function of
`LinkPoly.exists_isHomflyPT` at `l = 1` (`LinkPoly.conway.stateSum_eq_homflyValue`).
Departure: the characterisation by the relations, which the source quotes, is proved here for
diagrams directly and not through the Reidemeister theorem: two functions on oriented planar
codes that satisfy the HOMFLY-PT relations, or the relations of the Kauffman polynomial, for the
same parameters with `z` regular agree on every code other than the empty one
(`LinkPoly.IsHomflyPT.eq_of_isPlanar`, `LinkPoly.IsKauffmanF.eq_of_isPlanar`,
`LinkPoly.IsKauffmanLambda.eq_of_isPlanar`). That is an induction on the number of crossings,
and among the planar codes with a given number of crossings an induction that never adds a
crossing (`Diagram.PD.IsPlanar.shadow_induction`): a planar code has a depth function on its
faces (`Diagram.PD.IsPlanar.exists_depth`), a count over the faces finds a curl, a face with two
sides or a triangle with a top corner (`Diagram.PD.IsPlanar.exists_curl_or_bigon_or_triangle`),
and moving a strand across such a triangle lowers the total depth
(`Diagram.PD.exists_depth_flipTriangle`); crossing changes, whose cost the skein relation
expresses by codes with fewer crossings, put the strands at a face with two sides or at a
triangle in layers. A code that is a diagram of a link is planar
(`Diagram.PD.IsDiagramOfSphere.isPlanar`) and has as many components as the link
(`Diagram.PD.IsDiagramOfSphere.numComponents_eq`), so it is not the empty code.
The source takes the existence of the polynomials from the literature. Here a function with
the relations of the HOMFLY polynomial is given by `LinkPoly.exists_isHomflyPT`, in a ring where
`a - a⁻¹` is a multiple `z δ` of `z`, with `δ = (l⁻¹ - l) m⁻¹`; functions with the relations of
the Kauffman polynomial and of the Q polynomial are given by `LinkPoly.exists_isKauffmanF` and
`LinkPoly.exists_isKauffmanLambda`, in a ring where `a + a⁻¹` is a multiple `z (δ + 1)` of `z`,
with `δ = (a + a⁻¹) z⁻¹ - 1`, the Q polynomial being Kauffman's invariant of regular isotopy for
`a = 1` (`LinkPoly.IsKauffmanLambda.isQPolynomial`). -/
theorem jones_alexander_q_eq_specializations_proved.{u}
    (l : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) (hl : (l : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 1))
    (x : (ℤ[T;T⁻¹])ˣ) (hx : (x : ℤ[T;T⁻¹]) = T 1) :
    (∃ P : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹], IsHomflyPT l⁻¹ (T 1) P) ∧
      (∃ F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹], IsKauffmanF l (T 1) F) ∧
      (∃ Q : Diagram.PD → ℤ[T;T⁻¹], IsQPolynomial (T 1) Q) ∧
      ∀ (P F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹]) (Q : Diagram.PD → ℤ[T;T⁻¹]),
        IsHomflyPT l⁻¹ (T 1) P → IsKauffmanF l (T 1) F → IsQPolynomial (T 1) Q →
        ∀ {n : ℕ}, 1 ≤ n →
        ∀ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
          (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L →
        ∀ {K : Type u} [CommRing K] (s m z : Kˣ),
          (m : K) = (s : K) ^ 2 - ((s⁻¹ : Kˣ) : K) ^ 2 →
          (z : K) = (s : K) + ((s⁻¹ : Kˣ) : K) →
          eval₂ (Int.castRingHom K) (s ^ 2) (jones D o) =
              eval₂ (eval₂ (Int.castRingHom K) (s ^ 4)) m (P ⟨D, o⟩) ∧
            eval₂ (Int.castRingHom K) (s ^ 2) (jones D o) =
              eval₂ (eval₂ (Int.castRingHom K) (-s⁻¹ ^ 3)) z (F ⟨D, o⟩) ∧
            eval₂ (Int.castRingHom K) (s ^ 2) (symmetrizedAlexander D o) =
              eval₂ (eval₂ (Int.castRingHom K) 1) m (P ⟨D, o⟩) ∧
            Q D = eval₂ (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) 1) x (F ⟨D, o⟩) := by
  -- the four polynomials exist: `m` and `z` are units of the rings of Laurent polynomials
  have hTT : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; exact T_zero
  have hTT' : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; exact T_zero
  refine ⟨exists_isHomflyPT l⁻¹ (T 1)
      ((((l⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) - (l : ℤ[T;T⁻¹][T;T⁻¹])) * T (-1)) ?_,
    exists_isKauffmanF l (T 1)
      (((l : ℤ[T;T⁻¹][T;T⁻¹]) + ((l⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹])) * T (-1) - 1) ?_,
    (exists_isKauffmanLambda 1 (T 1) (2 * T (-1) - 1) ?_).imp fun _ h => h.isQPolynomial,
    fun P F Q hP hF hQ n hn L D o hD K _ s m z hm hz => ?_⟩
  · rw [inv_inv, mul_left_comm, hTT, mul_one]
  · rw [sub_add_cancel, mul_left_comm, hTT, mul_one]
  · rw [sub_add_cancel, mul_left_comm, hTT', mul_one, inv_one, Units.val_one, one_add_one_eq_two]
  have hpl : D.IsPlanar := hD.isPlanar
  have hne : 0 < D.numCrossings + D.loops := by
    have h1 := hD.numComponents_eq
    have h2 := D.numComponents_eq_zero_iff
    omega
  have hmreg : IsLeftRegular (m : K) := m.isUnit.isRegular.left
  have hzreg : IsLeftRegular (z : K) := z.isUnit.isRegular.left
  have hxreg : IsLeftRegular (T 1 : ℤ[T;T⁻¹]) := (isUnit_T 1).isRegular.left
  -- the images of the variable `l` under the four substitutions
  have hl1 : Units.map (eval₂ (eval₂ (Int.castRingHom K) (s ^ 4)) m : _ →* K) l⁻¹ =
      ((s ^ 2) ^ 2)⁻¹ := by
    rw [map_inv, inv_inj]
    ext
    rw [Units.coe_map, MonoidHom.coe_coe, hl, eval₂_C, eval₂_T, zpow_one, ← pow_mul]
  have hl2 : Units.map (eval₂ (eval₂ (Int.castRingHom K) (-s⁻¹ ^ 3)) z : _ →* K) l =
      -s⁻¹ ^ 3 := by
    ext
    rw [Units.coe_map, MonoidHom.coe_coe, hl, eval₂_C, eval₂_T, zpow_one]
  have hl3 : Units.map (eval₂ (eval₂ (Int.castRingHom K) 1) m : _ →* K) l⁻¹ = 1 := by
    rw [map_inv, inv_eq_one]
    ext
    rw [Units.coe_map, MonoidHom.coe_coe, hl, eval₂_C, eval₂_T, zpow_one]
  have hl4 : Units.map (eval₂ (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) 1) x : _ →* ℤ[T;T⁻¹]) l = 1 := by
    ext
    rw [Units.coe_map, MonoidHom.coe_coe, hl, eval₂_C, eval₂_T, zpow_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the Jones polynomial and `P (t, t ^ (1 / 2) - t ^ (-1 / 2))` satisfy the same relations
    have h1 := hP.map (eval₂ (eval₂ (Int.castRingHom K) (s ^ 4)) m)
    rw [hl1, eval₂_T, zpow_one] at h1
    have h2 := isHomflyPT_jonesAt (s ^ 2)
    have h3 : ((s ^ 2 : Kˣ) : K) - (((s ^ 2)⁻¹ : Kˣ) : K) = m := by
      rw [hm, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    rw [h3] at h2
    rw [eval₂_jones]
    exact h2.eq_of_isPlanar hmreg h1 D o hpl hne
  · -- the Jones polynomial and `F (-t ^ (-3 / 4), t ^ (1 / 4) + t ^ (-1 / 4))`
    have h1 := hF.map (eval₂ (eval₂ (Int.castRingHom K) (-s⁻¹ ^ 3)) z)
    rw [hl2, eval₂_T, zpow_one] at h1
    have h2 := isKauffmanF_jonesAt (s⁻¹ : Kˣ)
    have h3 : (((s⁻¹ : Kˣ) : K)) + (((s⁻¹)⁻¹ : Kˣ) : K) = z := by
      rw [hz, inv_inv, add_comm]
    rw [h3, inv_inv] at h2
    rw [eval₂_jones]
    exact h2.eq_of_isPlanar hzreg h1 D o hpl hne
  · -- the Alexander polynomial and `P (1, t ^ (1 / 2) - t ^ (-1 / 2))`
    have h1 := hP.map (eval₂ (eval₂ (Int.castRingHom K) 1) m)
    rw [hl3, eval₂_T, zpow_one] at h1
    have h3 : ((s ^ 2 : Kˣ) : K) - (((s ^ 2)⁻¹ : Kˣ) : K) = m := by
      rw [hm, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    rw [eval₂_symmetrizedAlexander, h3]
    exact eval₂_conway_eq hmreg h1 D o hpl hne
  · -- the Q polynomial and `F (1, z)`
    have h1 := hF.map (eval₂ (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) 1) x)
    rw [hl4, eval₂_T, zpow_one, hx] at h1
    obtain ⟨Λ, hΛ, hFΛ⟩ := isKauffmanF_iff.1 h1
    have h2 := hFΛ D o
    rw [one_zpow, Units.val_one, one_mul] at h2
    exact (hQ.isKauffmanLambda.eq_of_isPlanar hxreg hΛ D hpl hne).trans h2.symm

end LinkPoly
