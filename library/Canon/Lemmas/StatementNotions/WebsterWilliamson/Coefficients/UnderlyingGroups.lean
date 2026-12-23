import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Constructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.FiniteSections

/-!
# Constructible sheaves and restriction of scalars

Let `O` be an algebra over `A`. A projective system of sheaves of `O`-modules is constructible if
and only if it is constructible as a system of sheaves of `A`-modules. So constructibility depends
on the sheaves of abelian groups alone: a finite group of sections that represents the stalks near a
subset becomes stable under the scalars over a smaller étale neighbourhood, as there are only
finitely many sections.

## Main results

* `Supplements.WebsterWilliamson.isLocallyConstantOn_of_addSubgroup`
* `Supplements.WebsterWilliamson.isConstructible_restrictScalars_iff`
-/

open CategoryTheory Limits Opposite WebsterWilliamson WebsterWilliamson.QuotientStack
  WebsterWilliamson.QuotientStack.LisseEtale

noncomputable section

namespace Supplements.WebsterWilliamson

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {O : Type} [CommRing O]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} O)} {p : LisseEtale S F}

/-- Finitely many sections that vanish near a point vanish on one étale neighbourhood. -/
theorem exists_isEtale_forall_map_eq_zero {ι : Type*} [Finite ι] {s : ι → K.obj.obj (op p)}
    {P : PrimeSpectrum p.ring} (h : ∀ i, Weil.VanishesAt K (s i) P) :
    ∃ (q : LisseEtale S F) (f : q ⟶ p), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧ ∀ i, K.obj.map f.op (s i) = 0 := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∃ (q : LisseEtale S F) (f : q ⟶ p), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        ∀ i ∈ Finset.univ, K.obj.map f.op (s i) = 0 by simpa using h
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, by simp⟩
  | insert i I _ ih =>
    obtain ⟨q, f, hf, ⟨Q, rfl⟩, hq⟩ := ih
    obtain ⟨q', f', hf', ⟨Q', hQ'⟩, hq'⟩ := h i
    obtain ⟨r, g, g', T, hg, e, rfl, rfl⟩ := hf'.exists_pullback Q Q' hQ'.symm
    refine ⟨r, g ≫ f, hg.comp hf, ⟨T, rfl⟩, fun j hj ↦ ?_⟩
    obtain rfl | hj := Finset.mem_insert.1 hj
    · rw [e, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hq', map_zero]
    · rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hq j hj, map_zero]

/-- Let a sheaf of modules have finitely many sections over every scheme. If near every point of `Z`
its stalks are represented by a group of sections, then the sheaf is locally constant on `Z` with
finite stalks. -/
theorem isLocallyConstantOn_of_addSubgroup (hK : ∀ q : LisseEtale S F, Finite (K.obj.obj (op q)))
    {Z : Set (PrimeSpectrum p.ring)} (h : ∀ P ∈ Z, ∃ (q : LisseEtale S F) (f : q ⟶ p), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
      ∃ V : AddSubgroup (K.obj.obj (op q)), ∀ (r : LisseEtale S F) (g : r ⟶ q), IsEtale g →
        ∀ (t : K.obj.obj (op r)) (T : PrimeSpectrum r.ring),
          T.comap (g ≫ f).algHom.toRingHom ∈ Z →
            ∃! v : V, Weil.VanishesAt K (t - K.obj.map g.op v) T) :
    Weil.IsLocallyConstantOn K Z := fun P hP ↦ by
  obtain ⟨q, f, hf, ⟨Q, rfl⟩, V, hV⟩ := h P hP
  have := hK q
  choose v hv using fun s : K.obj.obj (op q) ↦
    (hV q (𝟙 q) .id s Q (by rwa [Category.id_comp])).exists
  obtain ⟨q', g, hg, ⟨Q', rfl⟩, hs⟩ := exists_isEtale_forall_map_eq_zero hv
  have hs (s : K.obj.obj (op q)) : K.obj.map g.op s = K.obj.map g.op (v s) := by
    have := hs s
    rwa [op_id, K.obj.map_id, ConcreteCategory.id_apply, map_sub, sub_eq_zero] at this
  refine ⟨q', g ≫ f, hg.comp hf, ⟨Q', rfl⟩, LinearMap.range (K.obj.map g.op).hom,
    Set.finite_range _, fun r g' hg' t T hT ↦ ?_⟩
  have key (s : K.obj.obj (op q)) :
      K.obj.map (g' ≫ g).op s = K.obj.map g'.op (K.obj.map g.op s) := by
    rw [op_comp, K.obj.map_comp, ConcreteCategory.comp_apply]
  obtain ⟨u, hu, hu'⟩ := hV r (g' ≫ g) (hg'.comp hg) t T (by rwa [Category.assoc])
  refine ⟨⟨_, u, rfl⟩, (congrArg (fun x ↦ Weil.VanishesAt K (t - x) T) (key u)).mp hu, ?_⟩
  rintro ⟨_, s, rfl⟩ hs'
  have h' : K.obj.map (g' ≫ g).op (v s) = K.obj.map g'.op (K.obj.map g.op s) :=
    (key _).trans (congrArg (K.obj.map g'.op) (hs s).symm)
  exact Subtype.ext ((hs s).trans (congrArg (K.obj.map g.op) (congrArg Subtype.val
    (hu' (v s) ((congrArg (fun x ↦ Weil.VanishesAt K (t - x) T) h').mpr hs')))))

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} (A O : Type) [CommRing A] [CommRing O] [Algebra A O]

/-- A projective system of sheaves of modules over an `A`-algebra is constructible if and only if it
is constructible as a system of sheaves of `A`-modules. -/
theorem isConstructible_restrictScalars_iff
    {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} O)} :
    Weil.IsConstructible ℓ
      (K ⋙ sheafCompose _ (ModuleCat.restrictScalars.{0} (algebraMap A O))) ↔
        Weil.IsConstructible ℓ K := by
  refine ⟨fun h m ↦ ?_, .restrictScalars A O⟩
  let G := sheafCompose (lisseEtaleTopology S F) (ModuleCat.restrictScalars.{0} (algebraMap A O))
  let adj := StatementNotions.WebsterWilliamson.sheafComposeAdjunction (lisseEtaleTopology S F)
    (ModuleCat.restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap A O))
  have : G.Additive := ⟨rfl⟩
  have : PreservesColimitsOfSize.{0, 0} G := adj.leftAdjoint_preservesColimits
  obtain ⟨h₁, h₂, h₃⟩ := h m
  refine ⟨fun p Z hZ hZ' ↦ ?_, h₂, ?_⟩
  · obtain ⟨U, hU, hZU, hK⟩ := h₁ p Z hZ hZ'
    refine ⟨U, hU, hZU, isLocallyConstantOn_of_addSubgroup (K := K.obj (op m))
      (fun q ↦ finite_obj (K := G.obj (K.obj (op m))) (h₁ q)) fun P hP ↦ ?_⟩
    obtain ⟨q, f, hf, hP, V, -, hV⟩ := hK P hP
    exact ⟨q, f, hf, hP, V.toAddSubgroup, hV⟩
  · have e : ℓ ^ m • 𝟙 (G.obj (K.obj (op (m + 1)))) = G.map (ℓ ^ m • 𝟙 _) := by
      rw [G.map_nsmul, G.map_id]
    change ∃ w : (ℓ ^ m • 𝟙 (G.obj (K.obj (op (m + 1))))) ≫
      G.map (K.map (homOfLE m.le_succ).op) = 0, Nonempty (IsColimit (CokernelCofork.ofπ _ w)) at h₃
    rw [e] at h₃
    obtain ⟨w, ⟨h₃⟩⟩ := h₃
    exact ⟨G.map_injective ((G.map_comp _ _).trans (w.trans (G.map_zero _ _).symm)),
      ⟨isColimitOfReflects G ((CokernelCofork.isColimitMapCoconeEquiv _ G).symm h₃)⟩⟩

end Supplements.WebsterWilliamson
