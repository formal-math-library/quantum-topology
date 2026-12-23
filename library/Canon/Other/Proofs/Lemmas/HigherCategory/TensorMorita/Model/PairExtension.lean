import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.PairBase
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.ExternalExact

/-!
# Pairs of finite categories as a base of their Deligne product

For finite categories `A` and `B`, any functor `p : A × B ⥤ X` which is a Deligne product reaches
every object of `X` by an epimorphism, so it is an extension base, and every bilinear functor of
pairs which is right exact in each variable extends along it. A Deligne product exists.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.13.
-/

open CategoryTheory Limits

namespace Canon

universe w

variable {k : Type w} [Field k] {A B X : Type (w + 1)}
  [Category.{w} A] [Abelian A] [Linear k A] [Category.{w} B] [Abelian B] [Linear k B]
  [Category.{w} X] [Abelian X] [Linear k X] {p : A × B ⥤ X}

/-- A bilinear right exact functor of pairs extends along a Deligne product. -/
theorem IsDeligneProduct.exists_extension_pair (hp : IsDeligneProduct k (Functor.curry.obj p))
    {Y : Type (w + 1)} [Category.{w} Y] [Abelian Y] [Linear k Y] {F : A × B ⥤ Y}
    (hF : IsRightExactBilinear k (Functor.curry.obj F)) :
    ∃ G : X ⥤ Y, IsRightExactLinear k G ∧ Nonempty (p ⋙ G ≅ F) := by
  obtain ⟨G, hG, ⟨i⟩⟩ := hp.exists_iso Y _ hF
  exact ⟨G, hG, ⟨Functor.currying.fullyFaithfulInverse.preimageIso
    (NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => (i.app a).app b)
        fun g => (i.hom.app a).naturality g)
      fun f => NatTrans.ext (funext fun b => congr_app (i.hom.naturality f) b))⟩⟩

variable (k A B) in
/-- Two finite categories have a Deligne product: the modules over the algebra of a pair of
projective generators. -/
theorem exists_isDeligneProduct_pair [IsFiniteCategory k A] [IsFiniteCategory k B] :
    ∃ (Y : Type (w + 1)) (_ : Category.{w} Y) (_ : Abelian Y) (_ : Linear k Y)
      (_ : IsFiniteCategory k Y) (q : A × B ⥤ Y),
      IsDeligneProduct k (Functor.curry.obj q) ∧
        ∀ Z : Y, ∃ (x : A × B) (π : q.obj x ⟶ Z), Epi π := by
  obtain ⟨U, hU, hU'⟩ := exists_projective_generator k A
  obtain ⟨V, hV, hV'⟩ := exists_projective_generator k B
  refine ⟨FGModuleCat.{w} (PairAlgebra k U V), inferInstance, inferInstance, inferInstance,
    FiniteAlgebraModules.isFiniteCategory k _, homTensor k U V,
    isDeligneProduct_homTensor k U V hU' hV', fun Z => ?_⟩
  obtain ⟨x, π, hπ⟩ := exists_epi_homTensor (k := k) (U := U) (V := V) Z
  exact ⟨(x, V), π, hπ⟩

/-- Every object of a Deligne product of two finite categories is a quotient of a pair. -/
theorem IsDeligneProduct.exists_epi_pair [IsFiniteCategory k A] [IsFiniteCategory k B]
    (hp : IsDeligneProduct k (Functor.curry.obj p)) (Z : X) :
    ∃ (x : A × B) (π : p.obj x ⟶ Z), Epi π := by
  obtain ⟨Y, _, _, _, _, q, hq, hepi⟩ := exists_isDeligneProduct_pair k A B
  obtain ⟨T, -, hT, ⟨i⟩⟩ := hq.exists_equivalence hp
  let e := T.asEquivalence
  obtain ⟨x, π, hπ⟩ := hepi (e.inverse.obj Z)
  have : Epi (T.map π) := inferInstance
  let j : T.obj (e.inverse.obj Z) ≅ Z := e.counitIso.app Z
  let u : T.obj (q.obj x) ⟶ Z := T.map π ≫ j.hom
  have : Epi u := epi_comp (T.map π) j.hom
  exact ⟨x, i.inv.app x ≫ u, epi_comp (i.inv.app x) u⟩

/-- The pairs of two finite categories are an extension base of their Deligne product. -/
theorem IsDeligneProduct.isExtensionBase_pair [IsFiniteCategory k A] [IsFiniteCategory k B]
    (hp : IsDeligneProduct k (Functor.curry.obj p)) : IsExtensionBase k p where
  bijective Y _ _ _ G G' hG hG' := by
    refine ⟨fun η η' e => hp.natTrans_ext_pair hG hG' (congr_app e), fun θ => ?_⟩
    obtain ⟨η, hη⟩ := hp.exists_natTrans_pair hG hG' θ
    exact ⟨η, NatTrans.ext (funext hη)⟩
  presentation Z := by
    obtain ⟨y, π, hπ⟩ := hp.exists_epi_pair Z
    obtain ⟨x, q, hq⟩ := hp.exists_epi_pair (kernel π)
    refine ⟨x, y, q ≫ kernel.ι π, π, by rw [Category.assoc, kernel.condition, comp_zero], ⟨?_⟩⟩
    exact isCokernelEpiComp (Abelian.epiIsCokernelOfKernel
      (KernelFork.ofι (kernel.ι π) (kernel.condition π)) (kernelIsKernel π)) q rfl

end Canon
