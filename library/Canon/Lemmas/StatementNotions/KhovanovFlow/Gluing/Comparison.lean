/-
Comparing two spaces that are built from cells.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Cells
import Canon.Lemmas.StatementNotions.KhovanovFlow.StableCone

/-!
# The comparison theorem

Let two compact Hausdorff spaces be built from finitely many cells with the same index set, and let
a pointed map send every cell to the cell with the same index and to cells of lower levels.  If the
maps of the quotients of the cells by their boundaries are homotopy equivalences, then the two
spaces are stably homotopy equivalent.

## Main results

* `StatementNotions.KhovanovFlow.IsCellular.stablyEquivalent`: the comparison theorem.
-/

universe v u

open Set Topology CategoryTheory ContinuousMap
open Topology.FormalSuspension

namespace StatementNotions.KhovanovFlow

/-- In a cofibre sequence, if the base point of the first space is cofibred, then so is that of the
middle space. -/
theorem cofibred_pt_of_isCofibreSequence {P Q : PointedTopCat.{u}} {R : PointedTopCat.{v}}
    {i : C(P.right, Q.right)} {c : C(Q.right, R.right)} (h : IsCofibreSequence i c)
    (hP : Cofibred ({P.pt} : Set P.right)) : Cofibred ({Q.pt} : Set Q.right) := by
  refine h.cofibred.trans ?_ (singleton_subset_iff.2 ⟨P.pt, h.map_pt⟩)
  have h1 := hP.image_homeomorph h.isEmbedding.toHomeomorph
  rw [image_singleton] at h1
  convert h1 using 1
  ext y
  rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, ← h.map_pt]
  exact ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩

/-- In a cofibre sequence, the base point of the last space is cofibred. -/
theorem cofibred_pt_of_isCofibreSequence' {P Q R : PointedTopCat.{u}} {i : C(P.right, Q.right)}
    {c : C(Q.right, R.right)} (h : IsCofibreSequence i c) : Cofibred ({R.pt} : Set R.right) := by
  have h1 := h.cofibred.image_of_isCollapse Subset.rfl h.isCollapse
  convert h1 using 1
  ext y
  constructor
  · rintro rfl
    exact ⟨Q.pt, ⟨P.pt, h.map_pt⟩, h.collapse_pt⟩
  · rintro ⟨z, hz, rfl⟩
    exact (h.isCollapse.eq_of_mem hz ⟨P.pt, h.map_pt⟩).trans h.collapse_pt

variable {ι : Type*} {K K' : ι → Type*} [∀ x, TopologicalSpace (K x)] [∀ x, TopologicalSpace (K' x)]

/-- The part of a pointed space that is built from the cells in `S`, as a pointed space. -/
def partSpace (X : PointedTopCat.{u}) (q : ∀ x, K x → X.right) (S : Set ι) : PointedTopCat.{u} :=
  .of (part X.pt q S) ⟨X.pt, pt_mem_part X.pt q S⟩

instance (X : PointedTopCat.{u}) [T2Space X.right] (q : ∀ x, K x → X.right) (S : Set ι) :
    T2Space (partSpace X q S).right :=
  inferInstanceAs (T2Space (part X.pt q S))

omit [∀ x, TopologicalSpace (K x)] in
/-- The part without cells is a point. -/
theorem subsingleton_partSpace (X : PointedTopCat.{u}) (q : ∀ x, K x → X.right) :
    Subsingleton (partSpace X q ∅).right := by
  refine ⟨fun y z => Subtype.ext ?_⟩
  have h : ∀ w ∈ part X.pt q ∅, w = X.pt := fun w hw => by
    simpa [mem_part_iff] using hw
  exact (h _ y.2).trans (h _ z.2).symm

/-- The restriction of a pointed map to parts. -/
def partMap {X X' : PointedTopCat.{u}} {q : ∀ x, K x → X.right} {q' : ∀ x, K' x → X'.right}
    (f : X ⟶ X') {S : Set ι} (h : MapsTo f.right.hom (part X.pt q S) (part X'.pt q' S)) :
    partSpace X q S ⟶ partSpace X' q' S :=
  Under.homMk (TopCat.ofHom ⟨h.restrict, f.right.hom.continuous.restrict h⟩) (by
    ext ⟨⟩
    exact Subtype.ext (PointedTopCat.hom_pt f))

/-- The inclusion of parts. -/
def partIncl (X : PointedTopCat.{u}) (q : ∀ x, K x → X.right) {S S' : Set ι} (h : S ⊆ S') :
    partSpace X q S ⟶ partSpace X q S' :=
  Under.homMk (TopCat.ofHom (ContinuousMap.inclusion (part_mono X.pt q h))) (by
    ext ⟨⟩
    rfl)

variable {g : ι → ℕ} {B : ∀ x, Set (K x)} {B' : ∀ x, Set (K' x)} {X X' : PointedTopCat.{u}}
  {q : ∀ x, K x → X.right} {q' : ∀ x, K' x → X'.right}

/-- The parts built from finitely many compact cells are compact. -/
theorem IsCellular.compactSpace_partSpace [∀ x, CompactSpace (K x)] (hX : IsCellular g B X.pt q)
    {S : Set ι} (hS : S.Finite) : CompactSpace (partSpace X q S).right :=
  isCompact_iff_compactSpace.1 (hX.isCompact_part hS)

/-- The part built from all cells is the whole space. -/
theorem IsCellular.stablyEquivalent_partSpace_univ (hX : IsCellular g B X.pt q) (d : ℤ) :
    StablyEquivalent ⟨partSpace X q univ, d⟩ ⟨X, d⟩ :=
  stablyEquivalent_of_basedHomotopyEquiv rfl (nonempty_basedHomotopyEquiv_of_homeomorph
    ((Homeomorph.setCongr hX.part_univ).trans (Homeomorph.Set.univ _)) rfl)

/-- **Attaching one cell on both sides.**  If the restriction of a pointed map to the parts built
from `S` has a stably contractible mapping cone, and the map is given by a homotopy equivalence of
the quotients on one further cell, then the same holds for the parts with the further cell. -/
theorem stablyContractible_cone_partMap_insert [T2Space X.right] [T2Space X'.right]
    [∀ x, CompactSpace (K x)] [∀ x, CompactSpace (K' x)]
    (hX : IsCellular g B X.pt q) (hX' : IsCellular g B' X'.pt q') (f : X ⟶ X')
    {S : Set ι} (hfin : S.Finite) (hS : ∀ y ∈ S, ∀ z, g z < g y → z ∈ S) {x : ι} (hx : x ∉ S)
    (hxS : ∀ z, g z < g x → z ∈ S) (hB : Cofibred (B x)) (hB' : Cofibred (B' x))
    {P P' : PointedTopCat.{u}} [T2Space P.right] [T2Space P'.right] {c : K x → P.right}
    {c' : K' x → P'.right} (hc : IsCellQuotient (B x) P.pt c) (hc' : IsCellQuotient (B' x) P'.pt c')
    (e : BasedHomotopyEquiv P.pt P'.pt)
    (h0 : ∀ a, e.toFun.1 (c a) = P'.pt → f.right.hom (q x a) ∈ part X'.pt q' S)
    (h1 : ∀ a, ∀ b ∉ B' x, e.toFun.1 (c a) = c' b → f.right.hom (q x a) = q' x b)
    (hfS : MapsTo f.right.hom (part X.pt q S) (part X'.pt q' S))
    (hfS' : MapsTo f.right.hom (part X.pt q (insert x S)) (part X'.pt q' (insert x S)))
    (hpt : Cofibred ({(partSpace X q S).pt} : Set (partSpace X q S).right))
    (hf : StablyContractible (cone (partMap f hfS))) :
    Cofibred ({(partSpace X q (insert x S)).pt} : Set (partSpace X q (insert x S)).right) ∧
      StablyContractible (cone (partMap f hfS')) := by
  have hP := hX.compactSpace_partSpace hfin
  have hQ := hX.compactSpace_partSpace (hfin.insert x)
  have hP' := hX'.compactSpace_partSpace hfin
  have hQ' := hX'.compactSpace_partSpace (hfin.insert x)
  obtain ⟨k, hk, hk0, hseq⟩ := hX.exists_isCofibreSequence hfin hS hx hxS hB hc
  obtain ⟨k', hk', hk0', hseq'⟩ := hX'.exists_isCofibreSequence hfin hS hx hxS hB' hc'
  let l : partSpace X q (insert x S) ⟶ P := Under.homMk (TopCat.ofHom k) (by
    ext ⟨⟩
    exact hk0 _ (pt_mem_part X.pt q S))
  let l' : partSpace X' q' (insert x S) ⟶ P' := Under.homMk (TopCat.ofHom k') (by
    ext ⟨⟩
    exact hk0' _ (pt_mem_part X'.pt q' S))
  let m : P ⟶ P' := Under.homMk (TopCat.ofHom e.toFun.1) (by
    ext ⟨⟩
    exact e.toFun.2)
  have hl : IsCofibreSequence (partIncl X q (subset_insert x S)).right.hom l.right.hom :=
    ⟨hseq.isEmbedding, hseq.map_pt, hseq.cofibred, hseq.isCollapse, hseq.collapse_pt,
      hseq.isClosed_pt⟩
  have hl' : IsCofibreSequence (partIncl X' q' (subset_insert x S)).right.hom l'.right.hom :=
    ⟨hseq'.isEmbedding, hseq'.map_pt, hseq'.cofibred, hseq'.isCollapse, hseq'.collapse_pt,
      hseq'.isClosed_pt⟩
  let n : P' ⟶ P := Under.homMk (TopCat.ofHom e.invFun.1) (by
    ext ⟨⟩
    exact e.invFun.2)
  have hm : IsIso (StableMap.of (E := ⟨P, 0⟩) (F := ⟨P', 0⟩) 0 0 rfl m) :=
    isIso_of_homotopic (g := n) e.left_inv e.right_inv
  have h2 : partIncl X q (subset_insert x S) ≫ partMap f hfS' =
      partMap f hfS ≫ partIncl X' q' (subset_insert x S) := by
    ext y
    rfl
  have h3 : l ≫ m = partMap f hfS' ≫ l' := by
    ext ⟨y, hy⟩
    change e.toFun.1 (k ⟨y, hy⟩) = k' ⟨f.right.hom y, hfS' hy⟩
    have hy' := hy
    rw [part_insert] at hy'
    rcases hy' with hyS | ⟨a, rfl⟩
    · rw [hk0 _ hyS, hk0' _ (hfS hyS)]
      exact e.toFun.2
    · rw [hk]
      by_cases ha : e.toFun.1 (c a) = P'.pt
      · rw [ha, hk0' _ (h0 a ha)]
      · obtain ⟨b, hb⟩ := hc'.exists_eq _ ha
        have hbB : b ∉ B' x := fun hbB => ha (hb.symm.trans ((hc'.eq_iff b).2 hbB))
        rw [← hb, ← hk']
        exact congrArg k' (Subtype.ext (h1 a b hbB hb.symm).symm)
  have hR : CompactSpace P.right :=
    hl.isCollapse.1.surjective.compactSpace l.right.hom.continuous
  have hR' : CompactSpace P'.right :=
    hl'.isCollapse.1.surjective.compactSpace l'.right.hom.continuous
  exact ⟨cofibred_pt_of_isCofibreSequence hl hpt,
    stablyContractible_cone_of_isCofibreSequence hl hl' (cofibred_pt_of_isCofibreSequence' hl)
      (partMap f hfS) (partMap f hfS') m h2 h3 hf⟩

/-- **The comparison theorem.**  Let two compact Hausdorff spaces `X` and `X'` be built from
finitely many compact cells `K x` and `K' x`, attached along cofibred boundaries.  For every `x`
let `e x` be a homotopy equivalence of the quotients of `K x` and `K' x` by their boundaries.  If a
pointed map `f : X → X'` is given by `e x` on the cell `x`, up to cells of lower levels, then `X`
and `X'` are stably homotopy equivalent. -/
theorem IsCellular.stablyEquivalent [Finite ι] [T2Space X.right] [T2Space X'.right]
    [∀ x, CompactSpace (K x)] [∀ x, CompactSpace (K' x)]
    (hX : IsCellular g B X.pt q) (hX' : IsCellular g B' X'.pt q') (hB : ∀ x, Cofibred (B x))
    (hB' : ∀ x, Cofibred (B' x)) {P P' : ι → PointedTopCat.{u}} [∀ x, T2Space (P x).right]
    [∀ x, T2Space (P' x).right] {c : ∀ x, K x → (P x).right} {c' : ∀ x, K' x → (P' x).right}
    (hc : ∀ x, IsCellQuotient (B x) (P x).pt (c x))
    (hc' : ∀ x, IsCellQuotient (B' x) (P' x).pt (c' x))
    (e : ∀ x, BasedHomotopyEquiv (P x).pt (P' x).pt) (f : X ⟶ X')
    (h0 : ∀ x a, (e x).toFun.1 (c x a) = (P' x).pt →
      f.right.hom (q x a) ∈ part X'.pt q' {y | g y < g x})
    (h1 : ∀ x a, ∀ b ∉ B' x, (e x).toFun.1 (c x a) = c' x b → f.right.hom (q x a) = q' x b)
    (d : ℤ) : StablyEquivalent ⟨X, d⟩ ⟨X', d⟩ := by
  classical
  have := Fintype.ofFinite ι
  -- the map sends parts to parts
  have hmaps : ∀ S : Set ι, (∀ y ∈ S, ∀ z, g z < g y → z ∈ S) →
      MapsTo f.right.hom (part X.pt q S) (part X'.pt q' S) := by
    intro S hS p hp
    rcases mem_part_iff.1 hp with rfl | ⟨x, hx, a, rfl⟩
    · rw [PointedTopCat.hom_pt]
      exact pt_mem_part _ _ _
    · by_cases ha : (e x).toFun.1 (c x a) = (P' x).pt
      · exact part_mono _ _ (fun y hy => hS x hx y hy) (h0 x a ha)
      · obtain ⟨b, hb⟩ := (hc' x).exists_eq _ ha
        have hbB : b ∉ B' x := fun hbB => ha (hb.symm.trans (((hc' x).eq_iff b).2 hbB))
        rw [h1 x a b hbB hb.symm]
        exact mem_part hx b
  -- attach the cells one after the other
  have key : ∀ (s : Finset ι) (S : Set ι) (_ : S = s) (hS : ∀ y ∈ S, ∀ z, g z < g y → z ∈ S),
      Cofibred ({(partSpace X q S).pt} : Set (partSpace X q S).right) ∧
        StablyContractible (cone (partMap f (hmaps S hS))) := by
    intro s
    induction s using Finset.induction_on_max_value g with
    | empty =>
      intro S hSs hS
      obtain rfl : S = ∅ := by rw [hSs, Finset.coe_empty]
      have h2 := subsingleton_partSpace X q
      have h3 := subsingleton_partSpace X' q'
      refine ⟨?_, ?_⟩
      · convert cofibred_univ
        exact eq_univ_of_forall fun y => Subsingleton.elim y _
      · have h4 : Subsingleton (cone (partMap f (hmaps ∅ hS))).right := by
          refine subsingleton_of_forall_eq (cone (partMap f (hmaps ∅ hS))).pt fun z => ?_
          induction z using MappingCone.ind with
          | hcell p =>
            rw [← Prod.mk.eta (p := p), Subsingleton.elim p.1 (partSpace X q ∅).pt]
            exact MappingCone.cell_pt p.2
          | hincl y => exact congrArg _ (Subsingleton.elim y _)
        exact stablyEquivalent_of_subsingleton _ _ 0 0
    | insert x s hx hmax ih =>
      intro S hSs hS
      obtain rfl : S = insert x (s : Set ι) := by rw [hSs, Finset.coe_insert]
      have hs1 : ∀ y ∈ (s : Set ι), ∀ z, g z < g y → z ∈ (s : Set ι) := by
        intro y hy z hz
        rcases hS y (Or.inr hy) z hz with rfl | h3
        · exact absurd (hmax y hy) (not_le.2 hz)
        · exact h3
      have hs2 : ∀ z, g z < g x → z ∈ (s : Set ι) := by
        intro z hz
        rcases hS x (Or.inl rfl) z hz with rfl | h3
        · exact absurd hz (lt_irrefl _)
        · exact h3
      obtain ⟨h2, h3⟩ := ih s rfl hs1
      exact stablyContractible_cone_partMap_insert hX hX' f s.finite_toSet hs1 hx hs2 (hB x)
        (hB' x) (hc x) (hc' x) (e x) (fun a ha => part_mono _ _ hs2 (h0 x a ha)) (h1 x)
        (hmaps s hs1) (hmaps _ hS) h2 h3
  obtain ⟨h2, h3⟩ := key Finset.univ univ Finset.coe_univ.symm fun _ _ z _ => mem_univ z
  have h4 := hX.compactSpace_partSpace finite_univ
  have h5 := hX'.compactSpace_partSpace finite_univ
  exact (hX.stablyEquivalent_partSpace_univ d).symm.trans
    ((h3.stablyEquivalent h2 d).trans (hX'.stablyEquivalent_partSpace_univ d))

end StatementNotions.KhovanovFlow
