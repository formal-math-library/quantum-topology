/-
The product of two classes of irreducible diagrams in the module of states.
-/
import Canon.Lemmas.MarkedSurface.StateSum.Basic
import Canon.Lemmas.MarkedSurface.Naturality

/-!
# The product of two classes of irreducible diagrams

A state sum `N` on the curve diagrams of a marked surface `(S, M)` takes a value on the union of
two irreducible diagrams in transverse position.  Suppose that every diagram can be put in
transverse position against a given one by an ambient isotopy, and that the value of `N` on such
a union does not change when the second diagram is replaced by an ambient isotopic one that is
again transverse to the first.  Then the value on the union depends only on the ambient isotopy
classes of the two diagrams, and so it is a bilinear product on the module of states, evaluated
at the two basis vectors.

## Main statements

* `MarkedSurface.IsStateSum.exists_mul_of`: the bilinear product on the module of states with
  `N (K ∪ L) = mul [K] [L]` for irreducible diagrams `K`, `L` in transverse position.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S} {N : Set S → StateModule M}

/-- A homeomorphism that fixes every point of `M` maps `M` onto itself. -/
theorem image_eq_self_of_forall_apply_eq (g : S ≃ₜ S) (hg : ∀ x ∈ M, g x = x) : g '' M = M := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [hg y hy]
  · exact fun hx => ⟨x, hx, hg x hx⟩

/-- The product of two classes of irreducible diagrams.  Let `N` be a state sum on the marked
surface `(S, M)`.  Suppose that a diagram can be moved by an ambient isotopy into transverse
position against a given diagram (`hG`), and that `N (K ∪ L) = N (K ∪ L')` for ambient isotopic
diagrams `L`, `L'` that are both transverse to the diagram `K` (`hR`).  Then there is a bilinear
map `mul` on the module of states such that `N (K ∪ L)` is the product of the basis vectors of
`K` and `L`, for all irreducible diagrams `K`, `L` in transverse position whose union is a
diagram. -/
theorem IsStateSum.exists_mul_of (hN : IsStateSum M N)
    (hG : ∀ K L : Set S, IsCurveDiagram M K → IsCurveDiagram M L →
      ∃ L' : Set S, AmbientIsotopic M L L' ∧ Transverse M K L' ∧ IsCurveDiagram M (K ∪ L'))
    (hR : ∀ K L L' : Set S, IsCurveDiagram M K → IsCurveDiagram M L → AmbientIsotopic M L L' →
      Transverse M K L → Transverse M K L' → IsCurveDiagram M (K ∪ L) →
      IsCurveDiagram M (K ∪ L') → N (K ∪ L) = N (K ∪ L')) :
    ∃ mul : StateModule M →ₗ[ℤ] StateModule M →ₗ[ℤ] StateModule M,
      ∀ K L (hK : IsIrreducible M K) (hL : IsIrreducible M L), Transverse M K L →
        IsCurveDiagram M (K ∪ L) →
        N (K ∪ L) = mul (StateModule.of M hK) (StateModule.of M hL) := by
  classical
  -- a representative of every class, and the second one in transverse position to the first
  choose rep hrep hrep_eq using fun c : IrrClass M => IrrClass.exists_eq_mk c
  choose pos hpos_iso hpos_tr hpos_dia using fun c d : IrrClass M =>
    hG (rep c) (rep d) (hrep c).1 (hrep d).1
  refine ⟨Finsupp.lift (StateModule M →ₗ[ℤ] StateModule M) ℤ (IrrClass M)
    fun c => Finsupp.lift (StateModule M) ℤ (IrrClass M) fun d => N (rep c ∪ pos c d), ?_⟩
  intro K L hK hL hKL hu
  have hmul : (Finsupp.lift (StateModule M →ₗ[ℤ] StateModule M) ℤ (IrrClass M)
      fun c => Finsupp.lift (StateModule M) ℤ (IrrClass M) fun d => N (rep c ∪ pos c d))
        (StateModule.of M hK) (StateModule.of M hL) =
      N (rep (IrrClass.mk M hK) ∪ pos (IrrClass.mk M hK) (IrrClass.mk M hL)) := by
    simp [StateModule.of]
  rw [hmul]
  have hKc : AmbientIsotopic M (rep (IrrClass.mk M hK)) K :=
    (IrrClass.mk_eq_mk_iff (hrep _) hK).mp (hrep_eq _).symm
  have hLd : AmbientIsotopic M (rep (IrrClass.mk M hL)) L :=
    (IrrClass.mk_eq_mk_iff (hrep _) hL).mp (hrep_eq _).symm
  generalize IrrClass.mk M hK = c at hKc ⊢
  generalize IrrClass.mk M hL = d at hLd ⊢
  -- move `K` back onto its representative, and `L` along with it
  obtain ⟨h, hc, h0, hM, h1⟩ := hKc
  have hgM : (h 1).symm '' M = M :=
    image_eq_self_of_forall_apply_eq _ fun x hx => by
      rw [Homeomorph.symm_apply_eq, hM 1 x hx]
  have hs : ∀ A : Set S, (h 1).symm '' (h 1 '' A) = A := fun A =>
    (h 1).toEquiv.symm_image_image A
  have hs' : ∀ A : Set S, h 1 '' ((h 1).symm '' A) = A := fun A =>
    (h 1).toEquiv.image_symm_image A
  have hK₁ : (h 1).symm '' K = rep c := by
    rw [← h1, hs]
  have hu₁ : IsCurveDiagram M (rep c ∪ (h 1).symm '' L) := by
    have := hu.image (h 1).symm
    rwa [hgM, Set.image_union, hK₁] at this
  have hL₁ : IsCurveDiagram M ((h 1).symm '' L) := by
    have := hL.1.image (h 1).symm
    rwa [hgM] at this
  have htr₁ : Transverse M (rep c) ((h 1).symm '' L) := by
    have := hKL.image (h 1).symm
    rwa [hgM, hK₁] at this
  have hiso₁ : AmbientIsotopic M (rep c ∪ (h 1).symm '' L) (K ∪ L) :=
    ⟨h, hc, h0, hM, by rw [Set.image_union, h1, hs']⟩
  have hL₁L : AmbientIsotopic M ((h 1).symm '' L) L :=
    ⟨h, hc, h0, hM, hs' L⟩
  have hL₁pos : AmbientIsotopic M ((h 1).symm '' L) (pos c d) :=
    exists_isotopy_trans hL₁L (exists_isotopy_trans (exists_isotopy_symm hLd) (hpos_iso c d))
  calc N (K ∪ L) = N (rep c ∪ (h 1).symm '' L) := (hN.isotopy _ _ hu₁ hu hiso₁).symm
    _ = N (rep c ∪ pos c d) :=
      hR _ _ _ (hrep c).1 hL₁ hL₁pos htr₁ (hpos_tr c d) hu₁ (hpos_dia c d)
