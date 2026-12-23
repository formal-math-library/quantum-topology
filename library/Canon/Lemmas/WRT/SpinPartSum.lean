/-
The invariant of a surgery presentation as a sum over the characteristic families of signs.
-/
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.WRT.LinkValue
import Canon.WRT.SpinRefinement

/-!
# The spin parts on a surgery presentation

The Kirby colour is the sum of its even and its odd part.  So on a surgery presentation with `m`
components the invariant of the manifold is a sum of numbers `z d` over the families `d` of `m`
signs, and the number of the characteristic sublink of a spin structure is the spin part there.

## Main statements

* `WRT.sum_parityColouredSum`: the bracket in the Kirby colour is the sum of the brackets in the two
  parts.
* `WRT.exists_isPairValue_sum`: the invariant as a sum over the families of signs.
-/

open Polynomial Metric
open scoped Manifold ContDiff

namespace LinkPoly

/-- The multi-bracket of sums of colours is the sum over the choices of one colour for every
component. -/
theorem multiBracketAt_fintypeSum {R ι : Type*} [CommRing R] [Fintype ι] (A : Rˣ) (D : Diagram.PD)
    (q : D.Component → ι → R[X]) :
    multiBracketAt A D (fun c => ∑ i, q c i) =
      ∑ j : D.Component → ι, multiBracketAt A D fun c => q c (j c) := by
  classical
  let Φ : MultilinearMap R (fun _ : D.Component => R[X]) R :=
    { toFun := multiBracketAt A D
      map_update_add' := fun p i x y => by convert multiBracketAt_update_add A D p i x y
      map_update_smul' := fun p i r x => by
        rw [smul_eq_mul]
        convert multiBracketAt_update_smul A D p i r x }
  exact Φ.map_sum q

end LinkPoly

namespace WRT

/-- The Kirby colour is the sum of its two parts. -/
theorem sum_twistedColor_filter (r : ℕ) (A : ℂˣ) (k : ℤ) :
    ∑ ε : ℤˣ, twistedColor A ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = ε) k =
      twistedColor A (Finset.range (r - 1)) k :=
  Finset.sum_fiberwise _ _ _

/-- **The bracket in the Kirby colour is the sum of the brackets in its two parts**, over all
choices of a part for every component. -/
theorem sum_parityColouredSum (r : ℕ) (A : ℂˣ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) :
    ∑ p : D.Component → ℤˣ, parityColouredSum r A D o f p =
      colouredSum A (Finset.range (r - 1)) D o f := by
  unfold colouredSum parityColouredSum
  simp only [← sum_twistedColor_filter r A]
  exact (LinkPoly.multiBracketAt_fintypeSum A D fun c ε => twistedColor A
    ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = ε) (f c - D.linking o c c)).symm

/-- The linking matrix of a diagram of a framed link has the signature of that of the link. -/
theorem signature_framedLinkingMatrix_eq {m : ℕ} {D : Diagram.PD} {o : D.Orientation}
    {f : D.Component → ℤ} {e : D.Component → Fin m}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsFramedDiagramVia D o f e L) :
    (((framedLinkingMatrix D o f).submatrix (Subtype.val : {_a : D.Component // true = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature =
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature := by
  obtain ⟨he, K, P, comp, par, hiso, hP, hm, hc, hf⟩ := h
  let ε : {_a : D.Component // true = true} ≃ Fin m :=
    (Equiv.subtypeUnivEquiv fun _ => rfl).trans (Equiv.ofBijective e he)
  have hmat : ∀ a b : {_a : D.Component // true = true},
      (framedLinkingMatrix D o f).submatrix Subtype.val Subtype.val a b =
        L.toLink.linkingMatrix L.framing (ε a) (ε b) := fun a b => by
    by_cases hab : a = b
    · subst hab
      exact (if_pos rfl).trans ((hf a).trans (if_pos rfl).symm)
    · refine (if_neg fun h => hab (Subtype.ext h)).trans
        (Eq.trans ?_ (if_neg (ε.injective.ne hab)).symm)
      rw [hm.linking_eq hP (Equiv.ofBijective e he) hc fun h => hab (Subtype.ext h),
        ← Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso]
      rfl
  simp only [Matrix.signature]
  rw [Matrix.posInertia_map_intCast_eq_of_equiv ε _ _ hmat,
    Matrix.negInertia_map_intCast_eq_of_equiv ε _ _ hmat]

/-- **The invariant as a sum over the families of signs.**  On a surgery presentation the invariant
of the manifold is `η` times a sum of numbers `z d` over the families `d` of signs on the
components.  The number `z d` is a multiple of the bracket of the link in the parts given by `d`,
and it is the spin part at every spin structure with the characteristic sublink `d`. -/
theorem exists_isPairValue_sum (r : ℕ) (A : ℂˣ) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Knot.Tube L.toLink} {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h : Kirby.IsSurgeryExterior L T M o g) :
    ∃ z : (Fin m → ℤˣ) → ℂ, IsPairValue (2 * r) A M o ∅ (eta (2 * r) A * ∑ d, z d) ∧
      (∀ d, ∃ c F : ℂ, IsParityColouredValue r A L d F ∧ z d = c * F) ∧
      ∀ {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.SpinStructureB o p₀)
        (d : Fin m → ℤˣ), IsCharacteristicSublink σ g T d → IsSpinPartValue r A σ (z d) := by
  classical
  obtain ⟨D, q, f, K, P, comp, par, e, hiso, hP, hm, hc, hf⟩ := exists_isFramedDiagramOfSphere L
  have hv : IsFramedDiagramVia D q f e L :=
    ⟨e.bijective, K, P, comp, par, hiso, hP, hm, hc, hf⟩
  refine ⟨fun d =>
    kappa (2 * r) A ^ (-((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature) *
      (eta (2 * r) A ^ m * parityColouredSum r A D q f fun c => d (e c)),
    ⟨D, q, f, fun _ => true, ⟨m, 0, L, T, e, g, h.1, hv, fun a => iff_of_true rfl ⟨e a, rfl⟩,
      ?_, ?_⟩, ?_⟩, fun d => ⟨_, _, ⟨D, q, f, e, hv, rfl⟩, (mul_assoc _ _ _).symm⟩,
    fun σ d hd => ⟨m, L, T, g, d, _, h, hd, ⟨D, q, f, e, hv, rfl⟩, rfl⟩⟩
  · obtain ⟨-, ⟨φ, hφ⟩, hg, ho⟩ := h
    exact ⟨φ, hφ, hg, ho⟩
  · rw [Skein.FramedLink.coe_empty]
    refine (Set.eq_empty_of_forall_notMem ?_).symm
    rintro _ ⟨_, ⟨i, -⟩, rfl⟩
    exact i.elim0
  · rw [← Finset.mul_sum, ← Finset.mul_sum, pairDiagramValue, signature_framedLinkingMatrix_eq hv]
    have hs : ∑ d : Fin m → ℤˣ, parityColouredSum r A D q f (fun c => d (e c)) =
        colouredSum A (Finset.range (r - 1)) D q f := by
      rw [← sum_parityColouredSum]
      exact Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl _)) _ _ fun d => rfl
    rw [hs, Fintype.card_congr ((Equiv.subtypeUnivEquiv fun _ => rfl).trans e), Fintype.card_fin,
      colouredSum, levelColours, if_pos (even_two_mul r), Nat.mul_div_cancel_left r two_pos]
    simp only [if_true]
    ring

end WRT
