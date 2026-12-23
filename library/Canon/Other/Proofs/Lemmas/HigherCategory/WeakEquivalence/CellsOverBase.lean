import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.ExtensionOverSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.PreTrivial
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightFibrationContractible

/-!
# Weak equivalences cell by cell over a base

An inclusion into a simplicial set over `T` is a weak equivalence when over every simplex of `T`
what is new away from the boundary is the product of the simplex with a weakly invertible
inclusion: maps into a Kan complex then extend simplex by simplex of `T`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.IsWeakEquivalence

variable {B V Z : SSet.{u}}

/-- Maps into a Kan complex extend from a union of products one of whose inclusions is a weak
equivalence. -/
theorem exists_extension_unionProd [SSet.KanComplex Z] {C : B.Subcomplex}
    (hC : IsWeakEquivalence C.ι) (V' : V.Subcomplex) (f : (C.unionProd V' : SSet.{u}) ⟶ Z) :
    ∃ g : B ⊗ V ⟶ Z, (C.unionProd V').ι ≫ g = f := by
  have := rlp_monomorphisms_pre_app_of_isWeakEquivalence C.ι hC (Z := Z) inferInstance V'.ι
    (inferInstanceAs (Mono _))
  have sq : CommSq (curry (SSet.Subcomplex.unionProd.ι₁ C V' ≫ f)) V'.ι ((pre C.ι).app Z)
      (curry (SSet.Subcomplex.unionProd.ι₂ C V' ≫ f)) := ⟨by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, uncurry_natural_left, uncurry_curry,
      ← Category.assoc, ← Category.assoc, (SSet.Subcomplex.unionProd.isPushout C V').w]⟩
  refine ⟨uncurry sq.lift, (SSet.Subcomplex.unionProd.isPushout C V').hom_ext ?_ ?_⟩
  · rw [SSet.Subcomplex.unionProd.ι₁_ι_assoc, ← uncurry_natural_left, sq.fac_left, uncurry_curry]
  · rw [SSet.Subcomplex.unionProd.ι₂_ι_assoc, ← uncurry_pre_app, sq.fac_right, uncurry_curry]

/-- An inclusion is a weak equivalence if maps into Kan complexes extend along its unions of
products with every inclusion. -/
theorem of_extension_unionProd {C : B.Subcomplex}
    (h : ∀ (Z V : SSet.{u}) [SSet.KanComplex Z] (V' : V.Subcomplex)
      (f : (C.unionProd V' : SSet.{u}) ⟶ Z), ∃ g : B ⊗ V ⟶ Z, (C.unionProd V').ι ≫ g = f) :
    IsWeakEquivalence C.ι := fun Z hZ ↦ by
  refine mapπ₀_bijective_of_rlp _ ?_
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  let hP := SSet.Subcomplex.unionProd.isPushout C (∂Δ[n] : (Δ[n] : SSet.{_}).Subcomplex)
  have w : C.ι ▷ _ ≫ uncurry u = _ ◁ (∂Δ[n] : (Δ[n] : SSet.{_}).Subcomplex).ι ≫ uncurry v := by
    rw [← uncurry_pre_app, sq.w, uncurry_natural_left]
  obtain ⟨g, hg⟩ := h Z _ _ (hP.desc (uncurry u) (uncurry v) w)
  refine ⟨⟨⟨curry g, ?_, ?_⟩⟩⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← SSet.Subcomplex.unionProd.ι₁_ι, Category.assoc,
      hg, hP.inl_desc]
  · apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, ← SSet.Subcomplex.unionProd.ι₂_ι, Category.assoc,
      hg, hP.inr_desc]

/-- An inclusion is a weak equivalence if, over each simplex of a base, it adds off the boundary
only the product of the simplex with an inclusion which is a weak equivalence. -/
theorem of_cells {T : SSet.{u}} (C : B.Subcomplex) (π : B ⟶ T)
    (h : ∀ {n : ℕ} (t : T _⦋n⦌), ∃ (L : SSet.{u}) (D : L.Subcomplex) (Φ : L ⊗ Δ[n] ⟶ B),
      IsWeakEquivalence D.ι ∧ Φ ≫ π = snd _ _ ≫ SSet.yonedaEquiv.symm t ∧
      (∀ l, Function.Injective ((lift (snd L (Δ[n] : SSet.{u})) Φ).app l)) ∧
      (∀ {l} (c : L.obj l) (p : (Δ[n] : SSet.{u}).obj l), c ∈ D.obj l →
        Φ.app l (c, p) ∈ C.obj l) ∧
      (∀ {l} (c : L.obj l) (p : (Δ[n] : SSet.{u}).obj l),
        p ∉ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj l → Φ.app l (c, p) ∈ C.obj l →
        c ∈ D.obj l) ∧
      ∀ {l} (b : B.obj l) (p : (Δ[n] : SSet.{u}).obj l),
        p ∉ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj l →
        T.map (SSet.stdSimplex.objEquiv p).op t = π.app l b → ∃ c, Φ.app l (c, p) = b) :
    IsWeakEquivalence C.ι := by
  refine of_extension_unionProd fun Z V _ V' f ↦ ?_
  refine SSet.exists_extension_of_overSimplex (fst _ _ ≫ π) f fun {n} t g _ ↦ ?_
  obtain ⟨L, D, Φ, hD, hπ, hinj, hDC, hCD, hcover⟩ := h t
  let W : (Δ[n] ⊗ V : SSet.{u}).Subcomplex := SSet.Subcomplex.unionProd ∂Δ[n] V'
  let Ψ : L ⊗ (Δ[n] ⊗ V) ⟶ (Δ[n] : SSet.{u}) ⊗ (B ⊗ V) :=
    lift (snd _ _ ≫ fst _ _) (lift (_ ◁ fst _ _ ≫ Φ) (snd _ _ ≫ snd _ _))
  let A := C.unionProd V'
  let πB : B ⊗ V ⟶ T := fst _ _ ≫ π
  have hover : ∀ l q, Ψ.app l q ∈ (SSet.overSimplex πB t).obj l := fun l ⟨c, p, v⟩ ↦ by
    change (SSet.yonedaEquiv.symm t).app l p = (Φ ≫ π).app l (c, p)
    exact
    (ConcreteCategory.congr_hom (NatTrans.congr_app hπ l)
      ((c, p) : (L ⊗ (Δ[n] : SSet.{u})).obj l)).symm
  have hpart : SSet.Subcomplex.range ((D.unionProd W).ι ≫ Ψ) ≤ SSet.overPart πB A t := by
    rintro l - ⟨⟨⟨c, p, v⟩, hq⟩, rfl⟩
    refine ⟨hover l (c, p, v), ?_⟩
    rcases hq with ⟨-, ⟨-, hv⟩ | ⟨hp, -⟩⟩ | ⟨hc, -⟩
    exacts [Or.inl ⟨trivial, Or.inl ⟨trivial, hv⟩⟩, Or.inr ⟨hp, trivial⟩,
      Or.inl ⟨trivial, Or.inr ⟨hDC c p hc, trivial⟩⟩]
  obtain ⟨G, hG⟩ := exists_extension_unionProd hD W (SSet.Subcomplex.lift _ hpart ≫ g)
  have hΨ : ∀ l, Function.Injective (Ψ.app l) := by
    rintro l ⟨c, p, v⟩ ⟨c', p', v'⟩ e
    have e' : (p, (Φ.app l (c, p), v)) = (p', (Φ.app l (c', p'), v')) := e
    obtain ⟨rfl, e₁⟩ := Prod.mk.inj e'
    obtain ⟨e₂, rfl⟩ := Prod.mk.inj e₁
    have := @hinj l (c, p) (c', p) (Prod.ext rfl e₂)
    exact congrArg (fun q : (L ⊗ (Δ[n] : SSet.{u})).obj l ↦
      ((q.1, q.2, v) : (L ⊗ (Δ[n] ⊗ V)).obj l)) this
  obtain ⟨g', hA, -⟩ := SSet.exists_desc_of_cover (SSet.overPart_le πB A t) Ψ hΨ hover g G
    (fun l ⟨c, p, v⟩ hq ↦ by
      have hq' : ((c, p, v) : (L ⊗ (Δ[n] ⊗ V)).obj l) ∈ (D.unionProd W).obj l := by
        by_cases hp : p ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj l
        · exact Or.inl ⟨trivial, Or.inr ⟨hp, trivial⟩⟩
        rcases hq.2 with ⟨-, ⟨-, hv⟩ | ⟨hc, -⟩⟩ | ⟨hp', -⟩
        exacts [Or.inl ⟨trivial, Or.inl ⟨trivial, hv⟩⟩, Or.inr ⟨hCD c p hp hc, trivial⟩,
          absurd hp' hp]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG l) ⟨_, hq'⟩).symm)
    (by
      rintro l ⟨p, b, v⟩ hz
      by_cases hp : p ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj l
      · exact Or.inl ⟨hz, Or.inr ⟨hp, trivial⟩⟩
      obtain ⟨c, rfl⟩ := hcover b p hp hz
      exact Or.inr ⟨(c, p, v), rfl⟩)
  exact ⟨g', SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ hA l z.1 z.2⟩

end Canon.IsWeakEquivalence
