import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.Products
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.Atlas

/-!
# Fibre products of affine schemes over a simplicial scheme

Two points of a variety agree on a closed subscheme. The same holds for an affine algebraic group
and for the simplicial scheme of the quotient of a variety by such a group. Hence the affine schemes
that are étale over this simplicial scheme have fibre products and equalisers.

## Main definitions

* `WebsterWilliamson.HasClosedEquality X`: the points of `X` agree on closed subschemes.

## Main results

* `WebsterWilliamson.hasClosedEquality_simplicialScheme`
* `WebsterWilliamson.SimplicialEtale.exists_fibreProduct`,
  `WebsterWilliamson.SimplicialEtale.exists_equaliser`
-/

open CategoryTheory Limits Opposite Simplicial TensorProduct

noncomputable section

namespace WebsterWilliamson

variable {k : Type}

section

variable [CommRing k]

/-- Two points of a space with values in an algebra agree on a closed subscheme. -/
def HasClosedEquality (X : CommAlgCat.{0} k ⥤ Type) : Prop :=
  ∀ (A : CommAlgCat.{0} k) (x y : X.obj A), ∃ I : Ideal A, ∀ (B : CommAlgCat.{0} k) (f : A →ₐ[k] B),
    X.map (CommAlgCat.ofHom f) x = X.map (CommAlgCat.ofHom f) y ↔ I ≤ RingHom.ker f

variable {X : CommAlgCat.{0} k ⥤ Type}

/-- A space has closed equalities, if its points are determined by those of spaces that have. -/
theorem HasClosedEquality.of_injective {ι : Type*} {Y : ι → CommAlgCat.{0} k ⥤ Type}
    (hY : ∀ i, HasClosedEquality (Y i)) (η : ∀ i, X ⟶ Y i)
    (hη : ∀ {A : CommAlgCat.{0} k} {x y : X.obj A},
      (∀ i, (η i).app A x = (η i).app A y) → x = y) :
    HasClosedEquality X := fun A x y ↦ by
  choose I hI using fun i ↦ hY i _ ((η i).app A x) ((η i).app A y)
  refine ⟨⨆ i, I i, fun B f ↦ ?_⟩
  rw [iSup_le_iff]
  refine ⟨fun h i ↦ (hI i B f).1 ?_, fun h ↦ hη fun i ↦ ?_⟩
  · exact congr($((η i).naturality (CommAlgCat.ofHom f)) x).symm.trans
      ((congrArg ((η i).app B) h).trans congr($((η i).naturality (CommAlgCat.ofHom f)) y))
  · exact congr($((η i).naturality (CommAlgCat.ofHom f)) x).trans
      (((hI i B f).2 (h i)).trans congr($((η i).naturality (CommAlgCat.ofHom f)) y).symm)

end

section

variable [Field k] (S : QuotientStack k) [S.IsAlgebraic]

theorem hasClosedEquality_space : HasClosedEquality S.space := fun A x y ↦ by
  obtain ⟨E, φ, hφ, h, h'⟩ := QuotientStack.exists_equalizer (S := S) (A := A) x y
  refine ⟨RingHom.ker φ.hom, fun B f ↦ ⟨fun hf a ha ↦ ?_, fun hf ↦ ?_⟩⟩
  · obtain ⟨g, hg⟩ := h' B (CommAlgCat.ofHom f) hf
    exact congr($(hg.symm) a).trans ((congrArg g ha).trans (map_zero g.hom))
  · rw [← AlgHom.liftOfSurjective_comp φ.hom hφ f hf]
    exact (QuotientStack.mapPoint_comp (S := S) _ φ.hom x).trans
      ((congrArg _ h).trans (QuotientStack.mapPoint_comp (S := S) _ φ.hom y).symm)

theorem hasClosedEquality_group : HasClosedEquality (S.group ⋙ forget GrpCat) := fun A x y ↦ by
  obtain ⟨H, -, ⟨h⟩⟩ := QuotientStack.exists_corepresentableBy_group S
  obtain ⟨u, rfl⟩ := h.homEquiv.surjective x
  obtain ⟨v, rfl⟩ := h.homEquiv.surjective y
  refine ⟨Ideal.span (Set.range fun a ↦ u.hom a - v.hom a), fun B f ↦ ?_⟩
  rw [Ideal.span_le, ← h.homEquiv_comp, ← h.homEquiv_comp, h.homEquiv.injective.eq_iff,
    Set.range_subset_iff]
  refine ⟨fun e a ↦ ?_, fun e ↦ CommAlgCat.hom_ext (AlgHom.ext fun a ↦ ?_)⟩
  · exact (map_sub f _ _).trans (sub_eq_zero.2 congr($e a))
  · exact sub_eq_zero.1 ((map_sub f _ _).symm.trans (e a))

/-- Two points of the simplicial scheme of the quotient of a variety by an affine algebraic group
agree on a closed subscheme. -/
theorem hasClosedEquality_simplicialScheme (n : SimplexCategoryᵒᵖ) :
    HasClosedEquality (S.simplicialScheme ⋙ (evaluation _ _).obj n) := by
  let Y (i : Option (Fin (n.unop.len + 1))) : CommAlgCat.{0} k ⥤ Type :=
    i.elim S.space fun _ ↦ S.group ⋙ forget GrpCat
  let η (i) : S.simplicialScheme ⋙ (evaluation _ _).obj n ⟶ Y i := match i with
    | none => { app A := ↾QuotientStack.firstVertex }
    | some j => { app A := ↾(QuotientStack.simplexEdge · j) }
  refine .of_injective (Y := Y) ?_ η fun h ↦ QuotientStack.simplex_ext (h none) fun j ↦ h (some j)
  rintro (_ | _)
  exacts [hasClosedEquality_space S, hasClosedEquality_group S]

end

namespace SimplicialEtale

variable [Field k] {X : CommAlgCat.{0} k ⥤ SSet.{0}} (p : SimplicialEtale X)

variable (hX : ∀ n, HasClosedEquality (X ⋙ (evaluation _ _).obj n))

include hX

/-- The fibre product of two affine schemes that are étale over a simplicial scheme, over a
simplicial map. -/
theorem exists_fibreProduct (q : SimplicialEtale X) (φ : q.degree ⟶ p.degree) :
    ∃ (A : CommAlgCat.{0} k) (i : p.ring →ₐ[k] A) (j : q.ring →ₐ[k] A), Algebra.FiniteType k A ∧
      IsEtalePoint (X := X ⋙ (evaluation _ _).obj (op p.degree)) (mapSimplex i p.simplex) ∧
      faceSimplex φ (mapSimplex i p.simplex) = mapSimplex j q.simplex ∧
      ∀ (B : CommAlgCat.{0} k) (f : p.ring →ₐ[k] B) (g : q.ring →ₐ[k] B),
        faceSimplex φ (mapSimplex f p.simplex) = mapSimplex g q.simplex →
          ∃ a : A →ₐ[k] B, a.comp i = f ∧ a.comp j = g := by
  have := p.finiteType
  have := q.finiteType
  let T : CommAlgCat.{0} k := .of k (p.ring ⊗[k] q.ring)
  let i : p.ring →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let j : q.ring →ₐ[k] T := Algebra.TensorProduct.includeRight
  obtain ⟨I, hI⟩ := hX (op q.degree) T (faceSimplex φ (mapSimplex i p.simplex))
    (mapSimplex j q.simplex)
  let A : CommAlgCat.{0} k := .of k (T ⧸ I)
  let π : T →ₐ[k] A := Ideal.Quotient.mkₐ k I
  have hπ : faceSimplex φ (mapSimplex (π.comp i) p.simplex) = mapSimplex (π.comp j) q.simplex := by
    rw [mapSimplex_comp, mapSimplex_comp, ← mapSimplex_faceSimplex]
    exact (hI A π).2 (Ideal.Quotient.mkₐ_ker k I).ge
  have key (B : CommAlgCat.{0} k) (f : p.ring →ₐ[k] B) (g : q.ring →ₐ[k] B)
      (h : faceSimplex φ (mapSimplex f p.simplex) = mapSimplex g q.simplex) :
      ∃ a : A →ₐ[k] B, a.comp (π.comp i) = f ∧ a.comp (π.comp j) = g := by
    let b : T →ₐ[k] B := Algebra.TensorProduct.productMap f g
    have h₁ : b.comp i = f := Algebra.TensorProduct.productMap_left ..
    have h₂ : b.comp j = g := Algebra.TensorProduct.productMap_right ..
    have hb : I ≤ RingHom.ker b := (hI B b).1 <| by
      change mapSimplex b _ = mapSimplex b _
      rw [mapSimplex_faceSimplex, ← mapSimplex_comp, ← mapSimplex_comp, h₁, h₂, h]
    have h₃ : (Ideal.Quotient.liftₐ I b hb).comp π = b := Ideal.Quotient.liftₐ_comp ..
    exact ⟨Ideal.Quotient.liftₐ I b hb, by rw [← AlgHom.comp_assoc, h₃, h₁],
      by rw [← AlgHom.comp_assoc, h₃, h₂]⟩
  have hext {B : Type} [CommRing B] [Algebra k B] {a a' : A →ₐ[k] B}
      (h : a.comp (π.comp i) = a'.comp (π.comp i)) (h' : a.comp (π.comp j) = a'.comp (π.comp j)) :
      a = a' := by
    have e : a.comp π = a'.comp π := Algebra.TensorProduct.ext h h'
    exact AlgHom.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I x
      exact congr($e x)
  refine ⟨A, π.comp i, π.comp j, ?_, fun B J hJ y f hf ↦ ?_, hπ, key⟩
  · have : Algebra.FiniteType k (p.ring ⊗[k] q.ring) :=
      .trans (inferInstance : Algebra.FiniteType k p.ring) inferInstance
    exact .of_surjective π (Ideal.Quotient.mkₐ_surjective k I)
  · let D : CommAlgCat.{0} k := .of k (B ⧸ J)
    let ρ : B →ₐ[k] D := Ideal.Quotient.mkₐ k J
    have hf : mapSimplex (B := D) f (mapSimplex (π.comp i) p.simplex) = mapSimplex ρ y := hf
    obtain ⟨f₀, ⟨h₁, h₂⟩, h₃⟩ := existsUnique_of_isEtalePoint p.isEtalePoint hJ (y := y)
      (f := f.comp (π.comp i)) ((mapSimplex_comp (C := D) _ f _).trans hf)
    obtain ⟨g₀, ⟨h₄, h₅⟩, h₆⟩ := existsUnique_of_isEtalePoint q.isEtalePoint hJ
      (y := faceSimplex φ y) (f := f.comp (π.comp j)) <| by
        rw [mapSimplex_comp (C := D), ← hπ, mapSimplex_faceSimplex, hf, mapSimplex_faceSimplex]
    obtain ⟨a, h₇, h₈⟩ := key B f₀ g₀ (by rw [h₂, h₅])
    refine ⟨a, ⟨hext ?_ ?_, (mapSimplex_comp _ a _).symm.trans ?_⟩, fun a' ⟨h, h'⟩ ↦ ?_⟩
    · rw [AlgHom.comp_assoc, h₇, h₁]
    · rw [AlgHom.comp_assoc, h₈, h₄]
    · rw [h₇, h₂]
    · have h' : mapSimplex a' (mapSimplex (π.comp i) p.simplex) = y := h'
      refine hext ?_ ?_
      · rw [h₇]
        exact h₃ _ ⟨by rw [← AlgHom.comp_assoc, h], by rw [mapSimplex_comp, h']⟩
      · rw [h₈]
        exact h₆ _ ⟨by rw [← AlgHom.comp_assoc, h],
          by rw [mapSimplex_comp, ← hπ, mapSimplex_faceSimplex, h']⟩

omit hX in
/-- The equaliser of two maps of affine schemes that are étale over a simplicial scheme. -/
theorem exists_equaliser {p q : SimplicialEtale X} {f g : p ⟶ q} (hfg : f.face = g.face) :
    ∃ (A : CommAlgCat.{0} k) (i : p.ring →ₐ[k] A), Algebra.FiniteType k A ∧
      IsEtalePoint (X := X ⋙ (evaluation _ _).obj (op p.degree)) (mapSimplex i p.simplex) ∧
      i.comp f.algHom = i.comp g.algHom ∧
      ∀ (B : CommAlgCat.{0} k) (a : p.ring →ₐ[k] B), a.comp f.algHom = a.comp g.algHom →
        ∃ b : A →ₐ[k] B, b.comp i = a := by
  have := p.finiteType
  let I : Ideal p.ring := Ideal.span (Set.range fun r ↦ f.algHom r - g.algHom r)
  let A : CommAlgCat.{0} k := .of k (p.ring ⧸ I)
  let π : p.ring →ₐ[k] A := Ideal.Quotient.mkₐ k I
  have hπ : π.comp f.algHom = π.comp g.algHom := AlgHom.ext fun r ↦
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (Ideal.subset_span ⟨r, rfl⟩)
  have key (B : CommAlgCat.{0} k) (a : p.ring →ₐ[k] B) (h : a.comp f.algHom = a.comp g.algHom) :
      ∃ b : A →ₐ[k] B, b.comp π = a := by
    have ha : I ≤ RingHom.ker a := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨r, rfl⟩
      exact (map_sub a _ _).trans (sub_eq_zero.2 congr($h r))
    exact ⟨Ideal.Quotient.liftₐ I a ha, Ideal.Quotient.liftₐ_comp ..⟩
  refine ⟨A, π, .of_surjective π (Ideal.Quotient.mkₐ_surjective k I), fun B J hJ y a ha ↦ ?_, hπ,
    key⟩
  let D : CommAlgCat.{0} k := .of k (B ⧸ J)
  let ρ : B →ₐ[k] D := Ideal.Quotient.mkₐ k J
  have ha : mapSimplex (B := D) a (mapSimplex π p.simplex) = mapSimplex ρ y := ha
  obtain ⟨a₀, ⟨h₁, h₂⟩, h₃⟩ := existsUnique_of_isEtalePoint p.isEtalePoint hJ (y := y)
    (f := a.comp π) ((mapSimplex_comp (C := D) _ a _).trans ha)
  have h₄ (u : p ⟶ q) : mapSimplex (a₀.comp u.algHom) q.simplex = faceSimplex u.face y := by
    rw [mapSimplex_comp, ← faceSimplex_simplex, mapSimplex_faceSimplex, h₂]
  have h₅ : a₀.comp f.algHom = a₀.comp g.algHom := by
    refine (existsUnique_of_isEtalePoint q.isEtalePoint hJ (y := faceSimplex f.face y)
      (f := (a.comp π).comp f.algHom) ?_).unique ⟨by rw [← AlgHom.comp_assoc, h₁], h₄ f⟩
        ⟨?_, (h₄ g).trans (by rw [hfg])⟩
    · rw [← h₁, AlgHom.comp_assoc]
      exact (mapSimplex_comp (C := D) _ _ _).trans (congrArg _ (h₄ f))
    · rw [← AlgHom.comp_assoc, h₁, AlgHom.comp_assoc, AlgHom.comp_assoc, hπ]
  obtain ⟨b, hb⟩ := key B a₀ h₅
  have hext {C : Type} [CommRing C] [Algebra k C] {b b' : A →ₐ[k] C} (h : b.comp π = b'.comp π) :
      b = b' := AlgHom.ext fun x ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I x
    exact congr($h x)
  refine ⟨b, ⟨hext (by rw [AlgHom.comp_assoc, hb, h₁]), (mapSimplex_comp _ b _).symm.trans ?_⟩,
    fun b' ⟨h, h'⟩ ↦ hext ?_⟩
  · rw [hb, h₂]
  · rw [hb]
    exact h₃ _ ⟨by rw [← AlgHom.comp_assoc, h], (mapSimplex_comp _ b' _).trans h'⟩

end SimplicialEtale

end WebsterWilliamson
