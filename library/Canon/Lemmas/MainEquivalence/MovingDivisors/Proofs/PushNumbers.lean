import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.DegreeBaseChange
import Canon.Lemmas.MainEquivalence.Push.AtlasNumbers
import Canon.Lemmas.MainEquivalence.Push.PrecomposedPushes
import Canon.Lemmas.MainEquivalence.Push.PushPrestack
import Canon.Lemmas.MainEquivalence.Push.PushesOverField

/-!
# The numbers of a free atlas of the bundles with a given push

Let a free atlas of the bundles for the Borel subgroup with a given push be an affine space over a
family. Over each point of the family these bundles have a universal one, and this is an affine
space. So the numbers of coordinates of the atlas and of its coproduct with itself differ by the
degree of the section times the value of the cocharacter on the sum of the positive roots.

## Main result

* `MainEquivalence.sub_eq_of_isFreeAtlas`: **the numbers of coordinates.**
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement HopfAlgebra
open BunUnipotent (IsFreeExtension)

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hρ : ∀ f, P.productHom (ρ f) = f ⊗ₜ[k] 1)
  {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _)
  (hc : c.IsCompatible c' (groupMap ρ)) {ν : Λ →+ ℤ} (hcν : c.cocharacter = groupMap
    ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction))
  (hν : ∀ α ∈ P.positiveRoots, 0 < ν α) {V V₀ : BunPoint X P.torusGroup} {t : TypePush c' V V₀}
  [IsIso t.base]

include hH hρ hc' hc hcν hν

variable {S : CommAlgCat.{u} k} [Algebra.FiniteType k S] [Nontrivial S]
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ} {m : ℕ}
  (hs : s.HasDegree m) (r : t.SectionMap s) [IsIso r.base] {E₀ : BundlesOfType X (groupMap ρ) V₀}
  {g : E₀.right.algebra ⟶ S} (hg : ∀ {E : BundlesOfType X (groupMap ρ) V} (p : t.Push c E E₀),
    g ≫ r.base ≫ E.hom.map = p.base) (hg' : E₀.hom.map ≫ g ≫ r.base = t.base)

include hs hg hg'

/-- **The numbers of coordinates of a free atlas** of the bundles with a given push: `n` over the
family, and `a` for its coproduct with itself over the atlas. -/
theorem sub_eq_of_isFreeAtlas {z : (t.pushPrestack c E₀).obj}
    (hz : IsFreeAtlas (t.pushPrestack c E₀).p z) {n : ℕ} {x : Fin n → z.1.right.algebra}
    (hx : IsFreeExtension (r.base ≫ z.1.hom.map) x) {d : BinaryCofan z z} (hd : IsColimit d) {a : ℕ}
    {y : Fin a → (t.pushPrestack c E₀).p.obj d.pt}
    (hy : IsFreeExtension ((t.pushPrestack c E₀).p.map d.inl) y) :
    (n : ℤ) - a = m * ν P.twoRho := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨q⟩ := DerivedGeometry.exists_algHom_of_isAlgClosed (k := k) (R := S)
  obtain ⟨E, m₀, e, he⟩ := E₀.exists_hom_of_algebra (g ≫ CommAlgCat.ofHom q)
  have hs' := hs.of_mapOver r.line r.comp_toFun
  obtain ⟨_, hE, w, hw⟩ : Nontrivial E.right.algebra ∧
      Function.Surjective (algebraMap k E.right.algebra) ∧
        ∃ w : Fin m → (testScheme E.right.algebra ⟶ X), (t.sec.pullback
          (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)).HasZeros w := by
    have key {A : CommAlgCat.{u} k} (h : A = .of k k) (f : V.algebra ⟶ A) : Nontrivial A ∧
        Function.Surjective (algebraMap k A) ∧ ∃ w : Fin m → (testScheme A ⟶ X),
          (t.sec.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros w := by
      subst h
      exact ⟨inferInstanceAs (Nontrivial k), fun a => ⟨a, rfl⟩, hs' k _⟩
    exact key e _
  obtain ⟨⟨Z, p₁⟩, N, v, hv, hN, hu⟩ :=
    exists_universal_push_of_surjective hH hρ hc' hc hcν hν hE hw
  let p₀ : t.Push c Z E := p₁
  have hv : IsFreeExtension p₀.base v := hv
  have hk : eqToHom e ≫ eqToHom e.symm ≫ p₀.base = p₀.base := by simp
  rw [← hN, sub_eq_iff_eq_add]
  norm_cast
  refine hz.card_eq_add (P := t.pushPrestack c E₀) (β := fun a => r.base ≫ a.1.hom.map) ?_ hx hd hy
    (CommAlgCat.ofHom q) (e := (t.pushes c E₀).elementsMk Z (p₀.precomp m₀))
    (γ := eqToHom e.symm ≫ p₀.base) ?_ (v := v) ?_ ?_
  · intro a b m
    exact (Category.assoc _ _ _).trans (congrArg (r.base ≫ ·)
      (congrArg (fun n => n.map) (StructuredArrow.w m.1)))
  · have h₁ : E₀.hom.map ≫ g = t.base ≫ inv r.base :=
      (IsIso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans hg')
    have h₂ : Epi (E₀.hom.map ≫ g) := h₁ ▸ inferInstance
    have : Epi g := epi_of_epi E₀.hom.map g
    refine (cancel_epi g).1 ((hg (p₀.precomp m₀)).trans ?_)
    rw [← reassoc_of% he]
    exact congrArg (m₀.right.map ≫ ·) hk.symm
  · exact hv.of_iso (eqToIso e) (.refl _) (hk.trans (Category.comp_id _).symm)
  · rintro ⟨A, p⟩ hA hA' ⟨φ, hφ⟩
    let p : t.Push c A E₀ := p
    have h₁ : m₀.right.map ≫ eqToHom e ≫ φ = p.base := by
      rw [reassoc_of% he, ← hg p]
      exact congrArg (g ≫ ·) hφ.symm
    obtain ⟨p', ⟨hp, hp'⟩, hpu⟩ := p.existsUnique_precomp m₀ h₁
    obtain ⟨u⟩ := hu ((t.pushes c E).elementsMk A p') hA hA'
    have h₂ (f : Z ⟶ A) : p₀.baseChange f = p' ↔ (p₀.precomp m₀).baseChange f = p := by
      have h₃ := p₀.baseChange_precomp m₀ f
      refine ⟨fun h => h₃.trans ((congrArg (·.precomp m₀) h).trans hp'),
        fun h => hpu _ ⟨?_, h₃.symm.trans h⟩⟩
      refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
      obtain ⟨a, rfl⟩ := hE a
      exact (AlgHomClass.commutes _ a).trans (AlgHomClass.commutes _ a).symm
    refine ⟨⟨⟨⟨u.default.1, (h₂ _).1 u.default.2⟩⟩, fun f => CategoryOfElements.ext _ _ _ ?_⟩⟩
    have h₃ := u.uniq ⟨f.1, (h₂ _).2 f.2⟩
    exact congrArg (fun g => g.1) h₃

end MainEquivalence

end
