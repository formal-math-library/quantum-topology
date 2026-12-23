import Canon.Lemmas.LanglandsTheory.SpectralFibration.SupportTriples

/-!
# Triples moved to tuples at which more points count

Let two maps to the tuples of Hecke operations have the same algebras, and let every point that
counts at the first tuple count at the second one, at each vertex.  Then a triple over the first map
gives one over the second with the same arrow of algebras and the same point of the curve, its
operation being kept constant.

## Main definitions and results

* `LanglandsTheory.SpectralFibration.CountsAt`: the points that count at one tuple count at another.
* `LanglandsTheory.SpectralFibration.exists_triples_of_countsAt`: the triples over the second map.
-/

universe u

open LanglandsSpectral
open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction ClassicalLanglands

noncomputable section

namespace LanglandsTheory.SpectralFibration

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K C : SSet.{u + 1}}

/-- Every point that counts at the first tuple counts at the second, over the same algebra. -/
structure CountsAt (a b : (heckeTupleFunctor X).Elements) : Prop where
  /-- The algebras are equal. -/
  algebra : a.1.2 = b.1.2
  /-- If the first sees all points, so does the second. -/
  module : outputSlot a.1.1 = .module → outputSlot b.1.1 = .module
  /-- If the first sees the graphs of its tuple, the second sees all points or the graphs of a tuple
  with these points. -/
  graphs : SeesGraphs (outputSlot a.1.1) → outputSlot b.1.1 = .module ∨
    SeesGraphs (outputSlot b.1.1) ∧ ∀ i, ∃ j, HEq (a.2.down.1 i) (b.2.down.1 j)

/-- A point that counts at a part of the first tuple counts at a relabelled second one over the same
map of algebras. -/
theorem CountsAt.exists_support {a b a' b' : (heckeTupleFunctor X).Elements} (hab : CountsAt a b)
    (g : a ⟶ a') (h : b ⟶ b') (hh : IsRelabelling h.1.1) (e₁ : a'.1.2 = b'.1.2)
    (hgh : g.1.2 ≫ eqToHom e₁ = eqToHom hab.algebra ≫ h.1.2) (e : (heckePairFunctor X).Elements)
    (he : heckeSupportProperty X e)
    (hb : (NatTrans.mapElements (heckePairTuple X)).obj e = a') :
    ∃ e', heckeSupportProperty X e' ∧
      (NatTrans.mapElements (heckePairTuple X)).obj e' = b' ∧
      (pairPointFunctor X).obj e' = (pairPointFunctor X).obj e := by
  subst hb
  obtain ⟨⟨ρ', A'⟩, ⟨x', z⟩⟩ := e
  obtain ⟨⟨θ', A''⟩, ⟨y'⟩⟩ := b'
  obtain ⟨⟨ρ, A⟩, ⟨x⟩⟩ := a
  obtain ⟨⟨θ, A₀⟩, ⟨y⟩⟩ := b
  obtain ⟨hA, hm, hg⟩ := hab
  obtain rfl : A' = A'' := e₁
  obtain rfl : A = A₀ := hA
  refine ⟨⟨(θ', A'), ⟨(y', z)⟩⟩, (slotSupports_iff _ _ _).2 ?_, rfl, rfl⟩
  rcases (slotSupports_iff _ _ _).1 he with hm' | ⟨hg', hz⟩
  · exact Or.inl (hh.module (hm (eq_module_of_slotMap_module g.1.1.post
      (hm' ▸ slotMap_outputSlot g.1.1))))
  rcases eq_module_or_seesGraphs g.1.1.post (slotMap_outputSlot g.1.1) hg' with hm' | hg'
  · exact Or.inl (hh.module (hm hm'))
  rcases hg hg' with hm' | ⟨hg', hxy⟩
  · exact Or.inl (hh.module hm')
  refine Or.inr ⟨hh.graphs hg', fun t => ?_⟩
  obtain ⟨i, hi⟩ := hz t
  obtain ⟨j, hj⟩ := hxy (outputSlotLabel g.1.1 i)
  obtain ⟨l, rfl⟩ := hh.surjective j
  refine ⟨l, hi.trans (congrArg (fun y => _ ≫ _ ≫ y) ?_)⟩
  have hx : HeckeTuple.map X g.1 x = x' := congrArg ULift.down g.2
  have hy : HeckeTuple.map X h.1 y = y' := congrArg ULift.down h.2
  have hgh' : g.1.2 = h.1.2 := (Category.comp_id _).symm.trans (hgh.trans (Category.id_comp _))
  have e₁ := congrArg (fun y => (Subtype.val y i).left) hx
  have e₂ := congrArg (fun y => (Subtype.val y l).left) hy
  refine e₁.symm.trans (Eq.trans ?_ e₂)
  change ((algSpec (CommRingCat.of k)).map g.1.2.op ≫ x.1 _).left =
    ((algSpec (CommRingCat.of k)).map h.1.2.op ≫ y.1 _).left
  rw [hgh', eq_of_heq hj]
  rfl

/-- **Triples move to tuples at which more points count**: the arrow keeps its algebras and its
operation becomes that of the new point. -/
theorem exists_triples_of_countsAt (qK : K ⟶ (heckeTuples X).left)
    (qC : C ⟶ (heckeTuples X).left) (c : K ⟶ C)
    (halg : c ≫ qC ≫ (heckeTuples X).hom ≫ snd _ _ = qK ≫ (heckeTuples X).hom ≫ snd _ _)
    (hcount : ∀ v : K _⦋0⦌, CountsAt (nerveEquiv ((qK ≫ tupleChains X).app _ v))
      (nerveEquiv (((c ≫ qC) ≫ tupleChains X).app _ v))) :
    ∃ G : Triples qK ⟶ Triples qC, G ≫ triplePoint qC _ = triplePoint qK _ ≫ c ∧
      toHomotopy (G ≫ tripleArrow qC _) ≫ (heckeTuples X).hom =
        lift (fst _ _ ≫ (triplePoint qK _ ≫ c ≫ qC) ≫ (heckeTuples X).hom ≫ fst _ _)
          (tripleAlgebras qK) ∧
      G ≫ tripleEnd qC _ ≫ supportPoints X = tripleEnd qK _ ≫ supportPoints X := by
  let g := lift (fst (Triples qK) Δ[1] ≫ (triplePoint qK _ ≫ c ≫ qC) ≫
    (heckeTuples X).hom ≫ fst _ _) (tripleAlgebras qK)
  obtain ⟨r, hrs, hrg⟩ := exists_tupleArrow (triplePoint qK _ ≫ c ≫ qC) g (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc ι₀, lift_fst, ι₀_fst_assoc]
    · rw [Category.assoc, Category.assoc ι₀, lift_snd, Category.assoc, Category.assoc,
        reassoc_of% (tripleArrow_start qK)]
      simp only [Category.assoc, halg])
  have halg₁ : toHomotopy r ≫ (heckeTuples X).hom ≫ snd _ _ = tripleAlgebras qK := by
    rw [← Category.assoc, hrg, lift_snd]
  have hop : toHomotopy r ≫ (heckeTuples X).hom ≫ fst _ _ =
      fst _ _ ≫ (triplePoint qK _ ≫ c ≫ qC) ≫ (heckeTuples X).hom ≫ fst _ _ := by
    rw [← Category.assoc, hrg, lift_fst]
  obtain ⟨P, hP₁, hP₂, hP₃⟩ := exists_triples qC (triplePoint qK _ ≫ c) r
    (by rw [Category.assoc, hrs]) (tripleEnd qK _ ≫ supportPoints X) (by
      rw [Category.assoc, supportPoints_π, ← Category.assoc, tripleEnd_hom, comp_target,
        tupleChains_algebras, Category.assoc, Category.assoc, reassoc_of% halg₁]) (fun m => by
    obtain ⟨e, he, heb, hez⟩ := exists_support_app (tripleEnd qK _) m
    let β := toHomotopy (tripleArrow qK (heckeSupport X).hom)
    let β' := toHomotopy r
    have hs : nerveEquiv ((β ≫ tupleChains X).app _ ((ι₀ ≫ 𝟙 _).app _ m)) =
        nerveEquiv ((qK ≫ tupleChains X).app _ ((triplePoint qK _).app _ m)) :=
      congrArg (fun f : Triples qK ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ m))
        (tripleArrow_start qK)
    have hs' : nerveEquiv (((c ≫ qC) ≫ tupleChains X).app _ ((triplePoint qK _).app _ m)) =
        nerveEquiv ((β' ≫ tupleChains X).app _ ((ι₀ ≫ 𝟙 _).app _ m)) :=
      congrArg (fun f : Triples qK ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ m))
        ((hrs.symm.trans (comp_source _)) : triplePoint qK _ ≫ c ≫ qC = ι₀ ≫ toHomotopy r)
    have hcount' : CountsAt (nerveEquiv ((β ≫ tupleChains X).app _ ((ι₀ ≫ 𝟙 _).app _ m)))
        (nerveEquiv ((β' ≫ tupleChains X).app _ ((ι₀ ≫ 𝟙 _).app _ m))) :=
      hs ▸ hs' ▸ hcount ((triplePoint qK _).app _ m)
    obtain ⟨eo, heo⟩ := tupleMorphism_fst_of_const hop m
    obtain ⟨e₀, e₁, he₁⟩ := tupleMorphism_snd (β := β) (β' := β') halg₁.symm m
    obtain ⟨e', he', heb', hez'⟩ := hcount'.exists_support
      (tupleMorphism (vertexEdge m) β) (tupleMorphism (vertexEdge m) β')
      (heo ▸ IsRelabelling.of_eqToHom eo) e₁ he₁ e he
      (heb.trans (congrArg (fun f : Triples qK ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ m))
        (tripleEnd_hom qK)))
    refine ⟨e', he', heb'.trans ?_, hez'.trans hez⟩
    exact (congrArg (fun f : Triples qK ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ m))
      (comp_target r)).symm)
  exact ⟨P, hP₁, by rw [hP₂]; exact hrg, hP₃⟩

end LanglandsTheory.SpectralFibration
