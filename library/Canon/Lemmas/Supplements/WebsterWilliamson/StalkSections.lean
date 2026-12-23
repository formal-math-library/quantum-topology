import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.CartesianSheaf

/-!
# Sections that represent the stalks

Let a sheaf on the lisse-étale site of a quotient stack have, near every point `T` of a scheme,
finitely many sections that represent the stalks at all specialisations of `T`. Then the sheaf is
compatible with inverse images, and it is locally constant with finite stalks on a nonempty open
subset of every irreducible closed subset.

## Main definitions and results

* `Supplements.WebsterWilliamson.HasStalkSections K`: the condition.
* `Supplements.WebsterWilliamson.HasStalkSections.isCartesian`
* `Supplements.WebsterWilliamson.HasStalkSections.exists_isConstantOver`
-/

open CategoryTheory Limits Opposite WebsterWilliamson QuotientStack QuotientStack.LisseEtale
  QuotientStack.GeometricPoint

noncomputable section

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R]

variable (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))

/-- Near every point of a scheme, finitely many sections represent the stalks at the specialisations
of the point. -/
def HasStalkSections : Prop :=
  ∀ (p : LisseEtale S F) (T : PrimeSpectrum p.ring), ∃ (q : LisseEtale S F) (f : q ⟶ p),
    IsEtale f ∧ T ∈ Set.range (Weil.spectrumMap f) ∧ ∃ V : Submodule R (K.obj.obj (op q)),
      Finite V ∧ ∀ {P Q : GeometricPoint S F} (a : Q ⟶ P) (g : Q.scheme ⟶ q),
        T ⤳ Weil.spectrumMap (g ≫ f) Q.prime →
          Function.Bijective fun v : V ↦ germ K a (K.obj.map g.op v)

variable {K}

/-- Such a sheaf is compatible with inverse images. -/
theorem HasStalkSections.isCartesian (hK : HasStalkSections K) : IsCartesian S F R K := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  refine isCartesian_of_isIso fun {P Q} π ↦ ?_
  obtain ⟨q, f, hf, ⟨T, hT⟩, V, -, hV⟩ := hK Q.scheme Q.prime
  obtain ⟨Q₁, a, b, hab, -⟩ := Q.exists_lift (𝟙 _) hf T hT.symm
  have h₁ : Weil.spectrumMap (b ≫ f) Q₁.prime = Q.prime := by
    rw [← hab, spectrumMap_prime]
    rfl
  obtain ⟨V₁, g, hg⟩ := exists_mapGerm_eq (π.hom.app _ (mapGerm (Over.mk a) (𝟙 _)))
  have h₂ : Weil.spectrumMap ((g ≫ b) ≫ f) V₁.left.prime = Q.prime := by
    rw [← h₁, Category.assoc]
    exact congrArg (fun z : Q₁.scheme.ring →ₐ[k] F ↦
      Weil.spectrumMap (b ≫ f) ((⊥ : PrimeSpectrum F).comap z.toRingHom))
        (value_comp_eq_of_hom π hg.symm)
  refine (ConcreteCategory.isIso_iff_bijective _).2 ((Function.Bijective.of_comp_iff _
    (hV a b (h₁ ▸ specializes_rfl))).1 ?_)
  have h₃ : (π.sheafFiber.app K ∘ fun v : V ↦ germ K a (K.obj.map b.op v)) =
      fun v : V ↦ germ K V₁.hom (K.obj.map (g ≫ b).op v) := funext fun v ↦
    (sheafFiber_germ π K hg.symm _).trans
      (congrArg (germ K V₁.hom) congr($(K.obj.map_comp b.op g.op) v.1).symm)
  exact h₃ ▸ hV V₁.hom (g ≫ b) (h₂ ▸ specializes_rfl)

/-- Such a sheaf is locally constant with finite stalks on a nonempty open subset of every
irreducible closed subset of a scheme. -/
theorem HasStalkSections.exists_isConstantOver (hK : HasStalkSections K) (p : LisseEtale S F)
    {Z : Set (PrimeSpectrum p.ring)} (hZ : IsClosed Z) (hZ' : IsIrreducible Z) :
    ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ IsConstantOver (Z ∩ U) K := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨q, f, hf, hT, V, hV, hV'⟩ := hK p hZ'.genericPoint
  have hZ₁ : closure {hZ'.genericPoint} = Z := hZ'.closure_genericPoint hZ
  refine ⟨_, (Weil.isOpenMap_spectrumMap hf).isOpen_range,
    ⟨_, hZ₁.le (subset_closure (Set.mem_singleton _)), hT⟩, fun P f₀ hf₀ ⟨hP, T, hT⟩ ↦ ?_⟩
  obtain ⟨Q, a, g, hag, -⟩ := P.exists_lift f₀ hf T hT.symm
  replace hV' {P Q : GeometricPoint S F} (a : Q ⟶ P) (g : Q.scheme ⟶ q)
      (h : Weil.spectrumMap (g ≫ f) Q.prime ∈ Z) :
      Function.Bijective fun v : V ↦ germ K a (K.obj.map g.op v) :=
    hV' a g (specializes_iff_mem_closure.2 (hZ₁.ge h))
  have hg : Weil.spectrumMap (g ≫ f) Q.prime ∈ Z := by rwa [← hag, spectrumMap_prime]
  let φ : ModuleCat.of R V ⟶ K.obj.obj (op Q.scheme) :=
    ModuleCat.ofHom ((K.obj.map g.op).hom ∘ₗ V.subtype)
  have : IsIso (φ ≫ germ K a) := (ConcreteCategory.isIso_iff_bijective _).2 (hV' a g hg)
  refine ⟨.of_surjective _ (hV' a g hg).2, Q, a, inv (φ ≫ germ K a) ≫ φ, by simp,
    fun P' g' hg' ↦ ?_⟩
  rw [hag, ← Category.assoc] at hg'
  have h₁ : (φ ≫ (valueTrans g').app K : _ → _) =
      fun v ↦ germ K (𝟙 P') (K.obj.map (g' ≫ g).op v.1) :=
    funext fun v ↦ congrArg (germ K (𝟙 P')) congr($(K.obj.map_comp g.op g'.op) v.1).symm
  have : IsIso (φ ≫ (valueTrans g').app K) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (h₁ ▸ hV' (𝟙 P') (g' ≫ g) hg'.1)
  rw [Category.assoc]
  infer_instance

end Supplements.WebsterWilliamson
