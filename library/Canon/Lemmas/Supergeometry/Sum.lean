import Canon.Lemmas.Supergeometry.ConstantHom
import Canon.Lemmas.Supergeometry.Embedding
import Canon.Lemmas.Supergeometry.Join
import Canon.Lemmas.Supergeometry.Points

/-!
# Disjoint unions of supermanifolds

## Main definitions

* `Supermanifold.sum M N`: the disjoint union of two supermanifolds of the same dimension, with the
  inclusions `inl` and `inr`.
* `Supermanifold.sumDesc f g`: the morphism from it that is `f` and `g` on the summands.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

/-- The product of two superalgebras. -/
def SuperCommAlgebra.prod (A B : SuperCommAlgebra.{u}) : SuperCommAlgebra.{u} where
  carrier := A × B
  parity := AlgEquiv.prodCongr A.parity B.parity
  parity_parity a := Prod.ext (A.parity_parity a.1) (B.parity_parity a.2)
  even_comm _ _ h := Prod.ext (A.even_comm _ _ (congrArg Prod.fst h))
    (B.even_comm _ _ (congrArg Prod.snd h))
  odd_comm _ _ h := Prod.ext (A.odd_comm _ _ (congrArg Prod.fst h))
    (B.odd_comm _ _ (congrArg Prod.snd h))

/-- The homomorphism to a product with given components. -/
def SuperCommAlgebra.Hom.pair {A B C : SuperCommAlgebra.{u}} (f : Hom C A) (g : Hom C B) :
    Hom C (A.prod B) where
  toAlgHom := f.toAlgHom.prod g.toAlgHom
  map_parity a := Prod.ext (f.map_parity a) (g.map_parity a)

/-- The first component. -/
def SuperCommAlgebra.Hom.fst (A B : SuperCommAlgebra.{u}) : Hom (A.prod B) A where
  toAlgHom := AlgHom.fst ℝ A B
  map_parity _ := rfl

/-- The second component. -/
def SuperCommAlgebra.Hom.snd (A B : SuperCommAlgebra.{u}) : Hom (A.prod B) B where
  toAlgHom := AlgHom.snd ℝ A B
  map_parity _ := rfl

namespace Supermanifold

section Sum

open SuperCommAlgebra

variable (M N : Supermanifold.{u})

/-- The functions on an open set of the disjoint union. -/
abbrev sumFunctions (U : Opens (M.space ⊕ N.space)) : SuperCommAlgebra.{u} :=
  (M.functions (Opens.comap ⟨Sum.inl, continuous_inl⟩ U)).prod
    (N.functions (Opens.comap ⟨Sum.inr, continuous_inr⟩ U))

/-- Their restriction. -/
def sumRestrict {U V : Opens (M.space ⊕ N.space)} (h : U ≤ V) :
    SuperCommAlgebra.Hom (sumFunctions M N V) (sumFunctions M N U) :=
  .pair ((M.restrict fun _ hx => h hx).comp (.fst _ _))
    ((N.restrict fun _ hx => h hx).comp (.snd _ _))

/-- The disjoint union of two supermanifolds of the same dimension. -/
def sum (he : N.evenDim = M.evenDim) (ho : N.oddDim = M.oddDim) : Supermanifold.{u} where
  space := M.space ⊕ N.space
  evenDim := M.evenDim
  oddDim := M.oddDim
  functions := sumFunctions M N
  constants := Algebra.ofId ℝ _
  restrict := sumRestrict M N
  restrict_refl _ a := Prod.ext (M.restrict_refl _ a.1) (N.restrict_refl _ a.2)
  restrict_restrict _ _ a := Prod.ext (M.restrict_restrict _ _ a.1) (N.restrict_restrict _ _ a.2)
  glue U s hs := by
    obtain ⟨a, ha, ha'⟩ := existsUnique_glue (M := M)
      (U := Opens.comap ⟨Sum.inl, continuous_inl⟩ (iSup U)) (fun i _ hx => le_iSup U i hx)
      (fun x hx => let ⟨i, hi⟩ := Opens.mem_iSup.1 (show Sum.inl x ∈ iSup U from hx); ⟨i, hi⟩)
      (fun i => (s i).1) fun i j => congrArg Prod.fst (hs i j)
    obtain ⟨b, hb, hb'⟩ := existsUnique_glue (M := N)
      (U := Opens.comap ⟨Sum.inr, continuous_inr⟩ (iSup U)) (fun i _ hx => le_iSup U i hx)
      (fun x hx => let ⟨i, hi⟩ := Opens.mem_iSup.1 (show Sum.inr x ∈ iSup U from hx); ⟨i, hi⟩)
      (fun i => (s i).2) fun i j => congrArg Prod.snd (hs i j)
    exact ⟨(a, b), fun i => Prod.ext (ha i) (hb i), fun c hc => Prod.ext
      (ha' c.1 fun i => congrArg Prod.fst (hc i)) (hb' c.2 fun i => congrArg Prod.snd (hc i))⟩
  locallyTrivial := by
    rintro (x | x)
    · refine exists_chart_of_isOpenEmbedding (sumRestrict M N) (c := ⟨Sum.inl, continuous_inl⟩)
        IsOpenEmbedding.inl (fun U => .fst _ _) (fun U hU => ?_) (fun _ _ => rfl) rfl rfl x
      have := N.subsingleton_functions
        (U := Opens.comap ⟨Sum.inr, continuous_inr⟩ U) fun y hy => by simpa using hU hy
      exact ⟨fun a b h => Prod.ext h (Subsingleton.elim _ _), fun a => ⟨(a, 0), rfl⟩⟩
    · refine exists_chart_of_isOpenEmbedding (sumRestrict M N) (c := ⟨Sum.inr, continuous_inr⟩)
        IsOpenEmbedding.inr (fun U => .snd _ _) (fun U hU => ?_) (fun _ _ => rfl) he ho x
      have := M.subsingleton_functions
        (U := Opens.comap ⟨Sum.inl, continuous_inl⟩ U) fun y hy => by simpa using hU hy
      exact ⟨fun a b h => Prod.ext (Subsingleton.elim _ _) h, fun a => ⟨(0, a), rfl⟩⟩

variable {M N} {he : N.evenDim = M.evenDim} {ho : N.oddDim = M.oddDim} {T : Supermanifold.{u}}

/-- The inclusion of the first summand. -/
def inl : Hom M (M.sum N he ho) where
  toContinuousMap := ⟨Sum.inl, continuous_inl⟩
  pullback _ := .fst _ _
  pullback_restrict _ _ := rfl

/-- The inclusion of the second summand. -/
def inr : Hom N (M.sum N he ho) where
  toContinuousMap := ⟨Sum.inr, continuous_inr⟩
  pullback _ := .snd _ _
  pullback_restrict _ _ := rfl

/-- The morphism from the disjoint union that is `f` on the first summand and `g` on the second. -/
def sumDesc (f : Hom M T) (g : Hom N T) : Hom (M.sum N he ho) T where
  toContinuousMap := ⟨Sum.elim f g,
    f.toContinuousMap.continuous.sumElim g.toContinuousMap.continuous⟩
  pullback V := .pair (f.pullback V) (g.pullback V)
  pullback_restrict h a := Prod.ext (f.pullback_restrict h a) (g.pullback_restrict h a)

theorem sumDesc_comp_inl (f : Hom M T) (g : Hom N T) :
    (sumDesc f g : Hom (M.sum N he ho) T).comp inl = f :=
  rfl

theorem sumDesc_comp_inr (f : Hom M T) (g : Hom N T) :
    (sumDesc f g : Hom (M.sum N he ho) T).comp inr = g :=
  rfl

/-- Morphisms from the disjoint union are determined by their restrictions to the summands. -/
theorem sum_hom_ext {f g : Hom (M.sum N he ho) T} (h : f.comp inl = g.comp inl)
    (h' : f.comp inr = g.comp inr) : f = g := by
  refine Hom.ext_of_pullback (ContinuousMap.ext ?_) fun V a => Prod.ext ?_ ?_
  · rintro (x | x)
    · exact congrArg (fun k : Hom M T => k x) h
    · exact congrArg (fun k : Hom N T => k x) h'
  · exact Hom.pullback_congr h V a
  · exact Hom.pullback_congr h' V a

/-- Two embeddings with disjoint closed images embed the disjoint union. -/
theorem isEmbedding_sumDesc {f : Hom M T} {g : Hom N T} (hf : f.IsEmbedding) (hg : g.IsEmbedding)
    (hf' : IsClosed (range f)) (hg' : IsClosed (range g)) (h : Disjoint (range f) (range g)) :
    (sumDesc f g : Hom (M.sum N he ho) T).IsEmbedding := by
  refine ⟨(IsClosedEmbedding.sumElim ⟨hf.1, hf'⟩ ⟨hg.1, hg'⟩ (hf.1.injective.sumElim hg.1.injective
    fun x y e => disjoint_left.1 h ⟨x, rfl⟩ ⟨y, e.symm⟩)).isEmbedding, ?_⟩
  rintro V b (x | x) hx
  · obtain ⟨W, hW, a, hxW, ha⟩ := hf.2 _ b.1 x hx
    let W' : Opens T.space := W ⊓ ⟨_, hg'.isOpen_compl⟩
    have := N.subsingleton_functions (U := Opens.comap g.toContinuousMap W')
      fun y hy => hy.2 ⟨y, rfl⟩
    refine ⟨W', ?_, T.restrict inf_le_left a, ⟨hxW, disjoint_left.1 h ⟨x, rfl⟩⟩,
      Prod.ext ?_ (this.elim _ _)⟩
    · rintro (y | y) hy
      exacts [hW hy.1, (hy.2 ⟨y, rfl⟩).elim]
    · exact (f.pullback_restrict _ a).trans ((congrArg (M.restrict _) ha).trans
        (M.restrict_restrict _ _ _))
  · obtain ⟨W, hW, a, hxW, ha⟩ := hg.2 _ b.2 x hx
    let W' : Opens T.space := W ⊓ ⟨_, hf'.isOpen_compl⟩
    have := M.subsingleton_functions (U := Opens.comap f.toContinuousMap W')
      fun y hy => hy.2 ⟨y, rfl⟩
    refine ⟨W', ?_, T.restrict inf_le_left a, ⟨hxW, disjoint_right.1 h ⟨x, rfl⟩⟩,
      Prod.ext (this.elim _ _) ?_⟩
    · rintro (y | y) hy
      exacts [(hy.2 ⟨y, rfl⟩).elim, hW hy.1]
    · exact (g.pullback_restrict _ a).trans ((congrArg (N.restrict _) ha).trans
        (N.restrict_restrict _ _ _))

end Sum

end Supermanifold

end
