/-
Comparisons of subquotients at the points of a closed subscheme.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CompositeTransfer
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientOperations
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.SubquotientIdeal

/-!
# Comparisons of subquotients at the points of a closed subscheme

A point sees a subquotient as two submodules of a free module over its ring, and products and
pullbacks as products and as the submodules seen along the composite.  A natural map of coordinates
that respects what the generic point of a closed subscheme sees and carries generators to units
identifies the restrictions of trivialised subquotients to that subscheme.

## Main definitions and results

* `GradedRingDiagram.Subquotient.IsSeenAs`, with `.pullback` and `.tensor`
* `GradedRingDiagram.Subquotient.restrictTo_restrictTo`
* `GradedRingDiagram.Subquotient.tensor_pullback_restrictTo`
* `GradedRingDiagram.Subquotient.nonempty_twist_restrictTo_iso`
-/

open CategoryTheory Matrix

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram
  _root_.AlgebraicGeometry.GradedRingDiagram.Subquotient

open KernelCalculus

variable {P Q : Type} [Preorder P] [Preorder Q] {Z : GradedRingDiagram P}
  {D : GradedRingDiagram Q} {σ κ : Type} {U : P} {C : Type} [CommRing C]

/-- At the point `θ` the sections are `num` and those set to zero are `den`. -/
def IsSeenAs (S : Z.Subquotient κ) (U : P) (θ : Z.ring U →+* C)
    (num den : Submodule C (κ → C)) : Prop :=
  Submodule.span C ((θ ∘ ·) '' (S.num U : Set (κ → Z.ring U))) = num ∧
    Submodule.span C ((θ ∘ ·) '' (S.den U : Set (κ → Z.ring U))) = den

/-- A point sees a pullback as the data seen along the composite. -/
theorem IsSeenAs.pullback (f : Map Z D) {T : D.Subquotient κ} {θ : Z.ring U →+* C}
    {num den : Submodule C (κ → C)}
    (h : T.IsSeenAs (f.base U) (θ.comp (f.app U).toRingHom) num den) :
    (T.pullbackSpan f).IsSeenAs U θ num den := by
  constructor
  · refine (span_image_span θ _).trans ((congrArg (Submodule.span C) ?_).trans h.1)
    rw [Set.image_image]
    rfl
  · refine (span_image_span θ _).trans ((congrArg (Submodule.span C) ?_).trans h.2)
    rw [Set.image_image]
    rfl

/-- A point sees a pullback of a pullback as the data seen along the composite. -/
theorem IsSeenAs.pullback_pullback {Q' : Type} [Preorder Q'] {E : GradedRingDiagram Q'}
    (f : Map Z D) (g : Map D E) {T : E.Subquotient κ} {θ : Z.ring U →+* C}
    {χ : E.ring (g.base (f.base U)) →+* C}
    (hχ : (θ.comp (f.app U).toRingHom).comp (g.app (f.base U)).toRingHom = χ)
    {num den : Submodule C (κ → C)} (h : T.IsSeenAs (g.base (f.base U)) χ num den) :
    ((T.pullbackSpan g).pullbackSpan f).IsSeenAs U θ num den := by
  subst hχ
  exact (h.pullback g).pullback f

/-- The image of a submodule of products is spanned by the products of the images. -/
theorem span_image_productSubmodule {R : Type} [CommRing R] (θ : R →+* C)
    (M : Submodule R (σ → R)) (N : Submodule R (κ → R)) :
    Submodule.span C ((θ ∘ ·) '' (productSubmodule M N : Set (σ × κ → R))) =
      productSubmodule (Submodule.span C ((θ ∘ ·) '' (M : Set (σ → R))))
        (Submodule.span C ((θ ∘ ·) '' (N : Set (κ → R)))) := by
  refine (span_image_span θ _).trans (Eq.trans ?_ (productSubmodule_span _ _).symm)
  refine congrArg (Submodule.span C) (Set.ext fun u => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨v, hv, w, hw, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, funext fun p => map_mul θ _ _⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, w, hw, rfl⟩, funext fun p => map_mul θ _ _⟩

/-- A point sees a tensor product as the product of what it sees. -/
theorem IsSeenAs.tensor {S : Z.Subquotient σ} {T : Z.Subquotient κ} {θ : Z.ring U →+* C}
    {num den : Submodule C (σ → C)} {num' den' : Submodule C (κ → C)}
    (h : S.IsSeenAs U θ num den) (h' : T.IsSeenAs U θ num' den') :
    (S.tensorSpan T).IsSeenAs U θ (productSubmodule num num')
      (productSubmodule den num' ⊔ productSubmodule num den') :=
  ⟨(span_image_productSubmodule θ _ _).trans (congrArg₂ productSubmodule h.1 h'.1),
    (span_image_sup θ _ _).trans (congrArg₂ (· ⊔ ·)
      ((span_image_productSubmodule θ _ _).trans (congrArg₂ productSubmodule h.2 h'.1))
      ((span_image_productSubmodule θ _ _).trans (congrArg₂ productSubmodule h.1 h'.2)))⟩

/-- A point sees the pullback of a product as the product of what it sees of the pullbacks. -/
theorem IsSeenAs.tensor_pullback (f : Map Z D) {S : D.Subquotient σ} {T : D.Subquotient κ}
    {θ : Z.ring U →+* C} {num den : Submodule C (σ → C)} {num' den' : Submodule C (κ → C)}
    (h : (S.pullbackSpan f).IsSeenAs U θ num den) (h' : (T.pullbackSpan f).IsSeenAs U θ num' den') :
    ((S.tensorSpan T).pullbackSpan f).IsSeenAs U θ (productSubmodule num num')
      (productSubmodule den num' ⊔ productSubmodule num den') :=
  Subquotient.pullback_tensor f S T ▸ h.tensor h'

/-- A point sees the structure sheaf as all functions. -/
theorem isSeenAs_unit (θ : Z.ring U →+* C) : (unit Z).IsSeenAs U θ ⊤ ⊥ := by
  refine ⟨top_le_iff.1 fun x _ => ?_, le_bot_iff.1 (Submodule.span_le.2 ?_)⟩
  · rw [show x = x PUnit.unit • (θ ∘ fun _ : PUnit => (1 : Z.ring U)) from
      funext fun _ => by simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Submodule.mem_top, rfl⟩)
  · rintro _ ⟨v, hv, rfl⟩
    obtain rfl := (Submodule.mem_bot _).1 hv
    exact (Submodule.mem_bot _).2 (funext fun _ => map_zero θ)

/-- A linear map carries a product into a submodule when it does so with the products. -/
theorem productSubmodule_le_comap {μ : Type} {M : Submodule C (σ → C)} {N : Submodule C (κ → C)}
    {S : Submodule C (μ → C)} {f : (σ × κ → C) →ₗ[C] (μ → C)}
    (h : ∀ a ∈ M, ∀ b ∈ N, f (fun p => a p.1 * b p.2) ∈ S) : productSubmodule M N ≤ S.comap f :=
  Submodule.span_le.2 fun _ ⟨a, ha, b, hb, e⟩ => e ▸ h a ha b hb

/-- A linear map carries a product into a submodule when, for each vector of the first factor, it
does so with the second. -/
theorem productSubmodule_le_comap_left {μ : Type} {M : Submodule C (σ → C)}
    {N : Submodule C (κ → C)} {S : Submodule C (μ → C)} {f : (σ × κ → C) →ₗ[C] (μ → C)}
    (h : ∀ a ∈ M, N ≤ S.comap (f ∘ₗ mulVec₂ a)) : productSubmodule M N ≤ S.comap f :=
  productSubmodule_le_comap fun a ha _ hb => h a ha hb

/-- A linear map carries a product into a submodule when, for each vector of the second factor, it
does so with the first. -/
theorem productSubmodule_le_comap_right {μ : Type} {M : Submodule C (σ → C)}
    {N : Submodule C (κ → C)} {S : Submodule C (μ → C)} {f : (σ × κ → C) →ₗ[C] (μ → C)}
    (h : ∀ b ∈ N, M ≤ S.comap (f ∘ₗ mulVec₂.flip b)) : productSubmodule M N ≤ S.comap f :=
  productSubmodule_le_comap fun _ ha b hb => h b hb ha

/-- Restricting again to a smaller subscheme restricts to it. -/
theorem restrictTo_restrictTo (S : Z.Subquotient κ) {I K : ∀ U, Ideal (Z.ring U)}
    {hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, Z.res h x ∈ I V}
    {hK : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ K U, Z.res h x ∈ K V} (hle : ∀ U, I U ≤ K U) :
    (S.restrictTo I hI).restrictTo K hK = S.restrictTo K hK :=
  eq_of_num_den rfl (fun _ => rfl) fun U => by
    show S.den U ⊔ I U • S.num U ⊔ K U • S.num U = S.den U ⊔ K U • S.num U
    rw [sup_assoc, ← Submodule.sup_smul, sup_eq_right.2 (hle U)]

section Composite

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {R : Type} [Preorder R]
  {X : GradedRingDiagram Q} {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {V : GradedRingDiagram R} {τ : Type} {J : ∀ U, Ideal ((X.prod Y).ring U)}
  {J' : ∀ U, Ideal ((Y.prod V).ring U)} (A : (X.prod Y).Subquotient σ)
  (B : (Y.prod V).Subquotient τ)

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- **The product of the pullbacks of two restrictions** is the restriction to the composite. -/
theorem tensor_pullback_restrictTo
    (hJ : ∀ {U U'} (h : U ≤ U'), ∀ x ∈ J U, (X.prod Y).res h x ∈ J U')
    (hJ' : ∀ {U U'} (h : U ≤ U'), ∀ x ∈ J' U, (Y.prod V).res h x ∈ J' U') :
    ((A.restrictTo J hJ).pullbackSpan (Map.proj₁₂ X Y V)).tensorSpan
        ((B.restrictTo J' hJ').pullbackSpan (Map.proj₂₃ X Y V)) =
      ((A.pullbackSpan (Map.proj₁₂ X Y V)).tensorSpan
        (B.pullbackSpan (Map.proj₂₃ X Y V))).restrictTo
          (compositeIdeal X Y V J J') fun h x hx => res_mem_compositeIdeal hJ hJ' h x hx := by
  rw [restrictTo_pullback, restrictTo_pullback]
  exact restrictTo_tensor_restrictTo _ _

end Composite

variable [Fintype σ] [Fintype κ]

/-- **A natural map of coordinates respecting what the generic point of a closed subscheme sees**
identifies the restrictions of trivialised subquotients to it, one twisted by its weight. -/
theorem nonempty_twist_restrictTo_iso (A : Z.Subquotient σ) (W : Z.Subquotient κ)
    (K : ∀ U, Ideal (Z.ring U)) (hK : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ K U, Z.res h x ∈ K V)
    (hc : ∀ U, HasComponents (K U)) (m : ℤ)
    (f : ∀ (C : Type) [CommRing C], (σ → C) →ₗ[C] (κ → C))
    (hf : ∀ (C C' : Type) [CommRing C] [CommRing C'] (g : C →+* C') (v : σ → C),
      g ∘ f C v = f C' (g ∘ v))
    (hweight : ∀ (U : P) (v : σ → Z.ring U) (k : ℤ), (∀ i, v i ∈ Z.piece U (k - A.exp i)) →
      ∀ j, f _ v j ∈ Z.piece U (k + m - W.exp j))
    (h : ∀ U, ∃ (g φ : σ → Z.ring U) (η : ℤ) (g' φ' : κ → Z.ring U) (η' : ℤ)
      (num den : Submodule (Z.ring U ⧸ K U) (σ → Z.ring U ⧸ K U))
      (num' den' : Submodule (Z.ring U ⧸ K U) (κ → Z.ring U ⧸ K U)),
      A.IsTrivialisedBy U g φ η ∧ W.IsTrivialisedBy U g' φ' η' ∧
      A.IsSeenAs U (Ideal.Quotient.mk (K U)) num den ∧
      W.IsSeenAs U (Ideal.Quotient.mk (K U)) num' den' ∧
      num ≤ num'.comap (f _) ∧ den ≤ den'.comap (f _) ∧
      IsUnit ((Ideal.Quotient.mk (K U) ∘ φ') ⬝ᵥ f _ (Ideal.Quotient.mk (K U) ∘ g))) :
    Nonempty ((Z.twist m).obj (A.restrictTo K hK).toModule ≅ (W.restrictTo K hK).toModule) := by
  refine nonempty_twist_iso_restrictTo_of_mod _ (fun U => f (Z.ring U))
    (fun h v => hf _ _ (Z.res h).toRingHom v) hweight (fun U a ha => ?_) (fun U a ha => ?_)
    fun U => ?_
  · obtain ⟨-, -, -, -, -, -, _, _, _, _, -, -, hA, hW, hnum, -, -⟩ := h U
    refine mem_sup_pi_of_mk_comp_mem ?_
    rw [hf _ _ (Ideal.Quotient.mk (K U)), hW.1]
    exact hnum (hA.1 ▸ Submodule.subset_span ⟨a, ha, rfl⟩)
  · obtain ⟨-, -, -, -, -, -, _, _, _, _, -, -, hA, hW, -, hden, -⟩ := h U
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 ha
    rw [map_add]
    refine add_mem (mem_sup_pi_of_mk_comp_mem ?_) (Submodule.mem_sup_right ?_)
    · rw [hf _ _ (Ideal.Quotient.mk (K U)), hW.2]
      exact hden (hA.2 ▸ Submodule.subset_span ⟨s, hs, rfl⟩)
    · refine Submodule.smul_induction_on ht (fun r hr x _ j _ => ?_) fun x y hx hy => ?_
      · rw [map_smul]
        exact Ideal.mul_mem_right _ _ hr
      · rw [map_add]
        exact add_mem hx hy
  · obtain ⟨g, φ, η, g', φ', η', _, _, _, _, hA, hW, -, -, -, -, hu⟩ := h U
    refine ⟨g, φ, η, g', φ', η', _, hA.isCyclicBy_restrictTo K hK (hc U), hW.isCyclicBy, bot_le,
      ?_⟩
    rw [RingHom.map_dotProduct, hf]
    exact hu

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

end
