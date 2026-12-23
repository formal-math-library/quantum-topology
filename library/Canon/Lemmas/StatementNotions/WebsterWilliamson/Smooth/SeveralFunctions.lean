import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ExtensionOrder
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StrataFunctor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SupportedParts

/-!
# Sections with support in the common zeros of several functions

Let an open substack be the union of the open substacks where one of several semi-invariant
functions is invertible. A complex vanishes on it if and only if it vanishes on each of them. So the
derived sections with support in the complement are the derived sections with support in the zeros
of the functions, one after the other.

## Main results

* `WebsterWilliamson.isZero_restriction_iff`: a sheaf vanishes on the union if and only if it
  vanishes on the parts.
* `WebsterWilliamson.nonempty_closedPart_iso_foldr`: the sections with support.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The sections with support in the complement of an open substack and the direct image from it
belong to a localisation. -/
theorem exists_isLocalisation_closedPart (U : OpenPart S) :
    ∃ (τ : closedPart F R U true ⟶ 𝟭 _) (η : 𝟭 _ ⟶ extension F R U true), IsLocalisation τ η :=
  ⟨_, _, isLocalisation_directImage (extensionByZeroAdjunction F R U)
    (restrictionAdjunction F R U)⟩

/-- If a complex has no direct image from an open substack, then neither have its sections with
support in the zeros of a function. -/
theorem isZero_extension_closedPart {a : SemiInvariant S} (b : SemiInvariant S)
    {X : Plus (WeilSheaf S F R)} (hX : IsZero ((extension F R a.openPart true).obj X)) :
    IsZero ((extension F R a.openPart true).obj ((closedPart F R b.openPart true).obj X)) := by
  obtain ⟨τ, η, h⟩ := exists_isLocalisation_closedPart (F := F) (R := R) b.openPart
  obtain ⟨δ, hδ⟩ := h.1 X
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R a.openPart true
  obtain ⟨e⟩ := nonempty_extension_true_comm_iso F R a b
  exact Triangle.isZero₁_of_isZero₂₃ _ ((extension F R a.openPart true).map_distinguished _ hδ) hX
    (((extension F R b.openPart true).map_isZero hX).of_iso (e.app X))

variable {U : OpenPart S}

/-- A complex has no direct image from an open substack if and only if its cohomology vanishes
there. -/
theorem isZero_extension_true_iff (X : Plus (WeilSheaf S F R)) :
    IsZero ((extension F R U true).obj X) ↔
      ∀ n, IsZero ((restriction F R U).obj ((Plus.homologyFunctor _ n).obj X)) := by
  let adj := extensionByZeroAdjunction F R U
  let adj' := restrictionAdjunction F R U
  rw [← isZero_extension_iff adj adj']
  refine ⟨isZero_extension_of_directImage adj adj', fun h ↦ ?_⟩
  obtain ⟨-, ⟨e⟩, -, -⟩ := nonempty_openExtension_comp_iso adj adj'
  exact ((extension F R U true).map_isZero h).of_iso (e.app X).symm

/-- A sheaf vanishes on an open substack if and only if it has no sections on the charts there. -/
theorem isZero_restriction_iff_subsingleton (Y : WeilSheaf S F R) :
    IsZero ((restriction F R U).obj Y) ↔
      ∀ p : Chart S F, openSubstack F U p → Subsingleton (Y.obj.obj (.op p)) := by
  refine ⟨fun h p hp ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ (IsZero.iff_id_eq_zero _).2 ?_⟩
  · have h₁ (x : Y.obj.obj (.op p)) : x = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun f ↦ f.hom.app (.op ⟨p, hp⟩))
        ((IsZero.iff_id_eq_zero _).1 h)) x
    rw [h₁ x, h₁ y]
  · ext p x
    exact (h p.unop.1 p.unop.2).elim _ _

variable {l : List (SemiInvariant S)}
  (hl : ∀ p : Chart S F, p.point ∈ U.1 p.ring ↔ p.locusIdeal {c | c ∈ l} = ⊤)

include hl

/-- A sheaf vanishes on a union of open substacks if and only if it vanishes on each of them. -/
theorem isZero_restriction_iff (Y : WeilSheaf S F R) : IsZero ((restriction F R U).obj Y) ↔
    ∀ c ∈ l, IsZero ((restriction F R c.openPart).obj Y) := by
  simp only [isZero_restriction_iff_subsingleton]
  refine ⟨fun h c hc p hp ↦ h p ((hl p).2 ?_), fun h p hp ↦ ⟨fun x y ↦ ?_⟩⟩
  · exact Ideal.eq_top_of_isUnit_mem _ (Chart.value_mem_locusIdeal p hc) hp
  · refine section_ext Y (T := Sieve.generate fun q f ↦ ∃ c ∈ l, openSubstack F c.openPart q)
      (fun P ↦ ?_) ?_
    · obtain ⟨c, hc, hP⟩ : ∃ c ∈ l, c.value p.point ∉ P.asIdeal := by
        by_contra! h'
        refine P.2.ne_top (top_le_iff.1 (((hl p).1 hp).ge.trans (Ideal.span_le.2 ?_)))
        rintro _ ⟨c, hc, rfl⟩
        exact h' c hc
      refine ⟨p.away c, p.awayMap c, Sieve.le_generate _ _ _ ⟨c, hc, p.openSubstack_away c⟩,
        p.isEtale_awayMap c, ?_⟩
      exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (c.value p.point))
        (c.value p.point)).ge hP
    · rintro q _ ⟨r, f, g, ⟨c, hc, hr⟩, rfl⟩
      have := (h c hc r hr).elim (Y.obj.map g.op x) (Y.obj.map g.op y)
      exact (ConcreteCategory.congr_hom (Y.obj.map_comp g.op f.op) x).trans
        ((congrArg (Y.obj.map f.op) this).trans
          (ConcreteCategory.congr_hom (Y.obj.map_comp g.op f.op) y).symm)

/-- **The sections with support in the common zeros of several functions** are the sections with
support in the zeros of one function after the other. -/
theorem nonempty_closedPart_iso_foldr (X : Plus (WeilSheaf S F R)) :
    Nonempty ((closedPart F R U true).obj X ≅
      l.foldr (fun c ↦ (closedPart F R c.openPart true).obj) X) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  choose τ η h using exists_isLocalisation_closedPart (S := S) (F := F) (R := R)
  refine IsLocalisation.nonempty_foldr_iso (fun c : SemiInvariant S ↦ h c.openPart)
    (fun a b X ↦ isZero_extension_closedPart b) (h U) (fun X ↦ ?_) X
  simp only [isZero_extension_true_iff, isZero_restriction_iff hl]
  exact ⟨fun h c hc n ↦ h n c hc, fun h n c hc ↦ h c hc n⟩

end WebsterWilliamson
