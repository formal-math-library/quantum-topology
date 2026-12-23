import Canon.Lemmas.Supergeometry.DisjointUnion
import Canon.Supergeometry.EuclideanFieldTheory.Family

/-!
# Disjoint unions of families of odd lines

## Main definitions

* `Supermanifold.OddFamily.disjointUnion Y`: the disjoint union of families `Y i` of super Euclidean
  manifolds of dimension `0|1` over the same supermanifold, with the inclusions
  `Supermanifold.OddFamily.disjointUnionIncl i`.
* `Supermanifold.OddFamily.disjointUnionDesc f`: the isometry from it that is `f i` on `Y i`.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (OddIsometry)

variable {A M N S S' : Supermanifold.{u}}

namespace OddChart

variable {a : Hom A M} (ha : a.IsOpenEmbeddingOn ⊤) {p : Hom M S}

include ha

/-- A chart on an open subset is one on the supermanifold. -/
theorem exists_pullback_eq (d : OddChart A) :
    ∃ c : OddChart M, (c.domain : Set M.space) ⊆ range a ∧ c.pullback a = d := by
  obtain ⟨D, η⟩ := d
  obtain ⟨U, hU, rfl⟩ : ∃ U : Opens M.space, (U : Set M.space) ⊆ range a ∧
      Opens.comap a.toContinuousMap U = D :=
    ⟨⟨a '' D, ha.isOpenEmbedding.isOpenMap _ D.2⟩, image_subset_range _ _,
      Opens.ext (preimage_image_eq _ ha.isOpenEmbedding.injective)⟩
  obtain ⟨b, hb⟩ := (ha.bijective_pullback hU).2 η.1
  refine ⟨⟨U, b, (ha.bijective_pullback hU).1 ?_⟩, hU, Sigma.ext rfl (heq_of_eq (Subtype.ext hb))⟩
  refine ((a.pullback U).map_parity b).trans (Eq.trans ?_ (map_neg (a.pullback U).toAlgHom b).symm)
  exact (congrArg (A.functions _).parity hb).trans (η.2.trans (congrArg Neg.neg hb.symm))

theorem isOpenEmbedding_of_pullback {c : OddChart M} (hc : (c.domain : Set M.space) ⊆ range a)
    (h : (c.pullback a).IsOpenEmbedding (p.comp a)) : c.IsOpenEmbedding p := by
  refine ⟨?_, fun T f η hf => ?_⟩
  · let e := ha.isOpenEmbedding.isEmbedding.homeomorphOfSubsetRange hc
    have he : (fun y : c.domain => p y.1) = (fun x : (c.pullback a).domain => (p.comp a) x.1) ∘
        e.symm := funext fun y => congrArg (fun y : c.domain => p y.1) (e.apply_symm_apply y).symm
    exact he ▸ h.1.comp e.symm.isOpenEmbedding
  · obtain ⟨g, ⟨hg, hgf, hgη⟩, hu⟩ := h.2 T f η fun t => by
      obtain ⟨y, hy, hyt⟩ := hf t
      obtain ⟨x, rfl⟩ := hc hy
      exact ⟨x, hy, hyt⟩
    refine ⟨a.comp g, ⟨hg, hgf, hgη⟩, fun k hk => ?_⟩
    obtain ⟨l, rfl, -⟩ := ha.existsUnique k fun t => hc (hk.1 t)
    exact congrArg a.comp (hu l hk)

theorem isometricAt_of_pullback {c c' : OddChart M} {x : A.space}
    (h : (c.pullback a).IsometricAt (p.comp a) (c'.pullback a) x) : c.IsometricAt p c' (a x) := by
  obtain ⟨V, g, W, hW, hW', hV, hx, e⟩ := h
  obtain ⟨U, hU, rfl⟩ : ∃ U : Opens M.space, (U : Set M.space) ⊆ range a ∧
      Opens.comap a.toContinuousMap U = W :=
    ⟨⟨a '' W, ha.isOpenEmbedding.isOpenMap _ W.2⟩, image_subset_range _ _,
      Opens.ext (preimage_image_eq _ ha.isOpenEmbedding.injective)⟩
  have hU' {O : Opens M.space} (h : Opens.comap a.toContinuousMap U ≤
      Opens.comap a.toContinuousMap O) : U ≤ O := fun y hy => by
    obtain ⟨x, rfl⟩ := hU hy
    exact h hy
  have k (b : S.functions V) : A.restrict hV ((p.comp a).pullback V b) =
      a.pullback U (M.restrict (hU' hV) (p.pullback V b)) :=
    (a.pullback_restrict (hU' hV) (p.pullback V b)).symm
  refine ⟨V, g, U, hU' hW, hU' hW', hU' hV, hx, (ha.bijective_pullback hU).1 ?_⟩
  refine (a.pullback_restrict _ _).trans (e.trans ?_)
  refine Eq.trans ?_ (map_add (a.pullback U).toAlgHom _ _).symm
  refine congrArg₂ (· + ·) (k _) (Eq.trans ?_ (map_mul (a.pullback U).toAlgHom _ _).symm)
  exact congrArg₂ (· * ·) (k _) (a.pullback_restrict _ _).symm

end OddChart

namespace OddFamily

section OfParts

variable {ι : Type*} (Y : ι → OddFamily S) (p : Hom M S) (a : ∀ i, Hom (Y i).total M)
  (ha : ∀ i, (a i).IsOpenEmbeddingOn ⊤) (hp : ∀ i, p.comp (a i) = (Y i).proj)
  (hb : Function.Bijective fun x : Σ i, (Y i).total.space => a x.1 x.2)

/-- A supermanifold that is the disjoint union of open subsets that are families, as a family. -/
def ofParts : OddFamily S where
  total := M
  proj := p
  atlas := {c | ∃ i, (c.domain : Set _) ⊆ range (a i) ∧ c.pullback (a i) ∈ (Y i).atlas}
  isOpenEmbedding := by
    rintro c ⟨i, hi, hc⟩
    exact OddChart.isOpenEmbedding_of_pullback (ha i) hi
      ((hp i).symm ▸ (Y i).isOpenEmbedding _ hc)
  exists_chart y := by
    obtain ⟨⟨i, x⟩, rfl⟩ := hb.2 y
    obtain ⟨d, hd, hx⟩ := (Y i).exists_chart x
    obtain ⟨c, hc, rfl⟩ := OddChart.exists_pullback_eq (ha i) d
    exact ⟨c, ⟨i, hc, hd⟩, hx⟩
  isometricAt := by
    rintro c ⟨i, hi, hc⟩ c' ⟨j, hj, hc'⟩ y hy hy'
    obtain ⟨x, rfl⟩ := hi hy
    obtain ⟨x', hx'⟩ := hj hy'
    obtain rfl : j = i := congrArg Sigma.fst (@hb.1 ⟨j, x'⟩ ⟨i, x⟩ hx')
    exact OddChart.isometricAt_of_pullback (ha j)
      ((hp j).symm ▸ (Y j).isometricAt _ hc _ hc' x hy hy')

variable {Y p a ha hp hb} {Z : OddFamily S'} {f : Hom S S'}

/-- The inclusion of a part. -/
def ofPartsIncl (i : ι) : Isometry (.id S) (Y i) (ofParts Y p a ha hp hb) where
  map := a i
  proj_comp := hp i
  isometricAt := by
    rintro c' hc' c ⟨j, hj, hc⟩ x hx hx'
    obtain ⟨x', e⟩ := hj hx'
    obtain rfl : j = i := congrArg Sigma.fst (@hb.1 ⟨j, x'⟩ ⟨i, x⟩ e)
    exact (Y j).isometricAt _ hc' _ hc x hx hx'

/-- A morphism from the whole that is an isometry on each part is an isometry. -/
def ofPartsDesc (g : Hom M Z.total) (e : ∀ i, Isometry f (Y i) Z)
    (h : ∀ i, g.comp (a i) = (e i).map) (hg : Z.proj.comp g = f.comp p) :
    Isometry f (ofParts Y p a ha hp hb) Z where
  map := g
  proj_comp := hg
  isometricAt := by
    rintro c' ⟨i, hi, hc'⟩ c hc y hy hy'
    obtain ⟨x, rfl⟩ := hi hy
    have hx : (e i).map x = g (a i x) := congrArg (fun k : Hom _ Z.total => k x) (h i).symm
    have k := (e i).isometricAt _ hc' _ hc x hy (hx ▸ hy')
    rw [← h i, ← hp i] at k
    exact OddChart.isometricAt_of_pullback (ha i) k

end OfParts

variable {ι : Type} [Countable ι] (Y : ι → OddFamily S) {p q : ℕ}
  (hp : ∀ i, (Y i).total.evenDim = p) (hq : ∀ i, (Y i).total.oddDim = q)

/-- The inclusion of a total space in the disjoint union. -/
def toUnion (i : ι) :
    Hom (Y i).total (Supermanifold.disjointUnion (fun i => (Y i).total) hp hq) :=
  Supermanifold.disjointUnionIncl (M := fun i => (Y i).total) i

/-- The disjoint union of families over the same supermanifold. -/
def disjointUnion : OddFamily S :=
  ofParts Y (Supermanifold.disjointUnionDesc (hp := hp) (hq := hq) fun i => (Y i).proj)
    (toUnion Y hp hq) (isOpenEmbeddingOn_disjointUnionIncl (M := fun i => (Y i).total))
    (fun _ => rfl) Function.bijective_id

variable {Y hp hq} {Z : OddFamily S'} {f : Hom S S'}

/-- The inclusion of a summand. -/
def disjointUnionIncl (i : ι) : Isometry (.id S) (Y i) (disjointUnion Y hp hq) :=
  ofPartsIncl i

/-- The isometry from the disjoint union that is `e i` on the summand `Y i`. -/
def disjointUnionDesc (e : ∀ i, Isometry f (Y i) Z) : Isometry f (disjointUnion Y hp hq) Z :=
  ofPartsDesc (Supermanifold.disjointUnionDesc (hp := hp) (hq := hq) fun i => (e i).map) e
    (fun _ => rfl) (disjointUnion_hom_ext (M := fun i => (Y i).total) (hp := hp) (hq := hq)
      fun i => by exact (e i).proj_comp)

end OddFamily

end Supermanifold

end
