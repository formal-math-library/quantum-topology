import Canon.Lemmas.FurtherTheory.StolzTeichner.Pushout
import Canon.Lemmas.Supergeometry.OpenUnion

/-!
# Supermanifolds glued from two open pieces

Two supermanifolds of the same dimension with isomorphic open subsets are glued to one in which they
are open and intersect in this subset.

## Main results

* `Supermanifold.exists_isUnion`
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

variable {A B W M N P : Supermanifold.{u}} {X : Type u} [TopologicalSpace X]

/-- A space with functions is trivial near the points of an open subset that is a supermanifold. -/
theorem exists_chart_of_isOpenEmbedding {F : Opens X → SuperCommAlgebra.{u}}
    (r : ∀ {U V : Opens X}, U ≤ V → SuperCommAlgebra.Hom (F V) (F U)) {c : C(P.space, X)}
    (hc : IsOpenEmbedding c)
    (φ : ∀ U, SuperCommAlgebra.Hom (F U) (P.functions (Opens.comap c U)))
    (hφ : ∀ U : Opens X, (U : Set X) ⊆ range c → Function.Bijective (φ U))
    (hφ' : ∀ {U V : Opens X} (h : U ≤ V) a,
      φ U (r h a) = P.restrict (OrderHomClass.mono (Opens.comap c) h) (φ V a))
    {p q : ℕ} (hp : P.evenDim = p) (hq : P.oddDim = q) (x : P.space) :
    ∃ (U : Opens X) (W : Opens (EuclideanSpace ℝ (Fin p))) (e : U ≃ₜ W), c x ∈ U ∧
      ∃ ψ : ∀ V : Opens (EuclideanSpace ℝ (Fin p)), V ≤ W →
          (F (chartPreimage e V) ≃+* grassmannFunctions p q V),
        (∀ V (h : V ≤ W) k, ψ V h (r le_top (Algebra.ofId ℝ _ k)) = algebraMap ℝ _ k) ∧
        (∀ V (h : V ≤ W) a, (ψ V h ((F _).parity a)).1 = grassmannParity (ψ V h a).1) ∧
        ∀ V V' (h : V ≤ V') (h' : V' ≤ W) a (x : V),
          (ψ V (h.trans h') (r (chartPreimage_mono e h) a)).1 x = (ψ V' h' a).1 ⟨x.1, h x.2⟩ := by
  subst hp hq
  obtain ⟨U, W, e, hx, ψ, hk, hψ, hψ'⟩ := P.locallyTrivial x
  let U' : Opens X := ⟨c '' U, hc.isOpenMap _ U.2⟩
  let e' : U' ≃ₜ W := (hc.isEmbedding.homeomorphImage (U : Set P.space)).symm.trans e
  have hU (V) : (chartPreimage e' V : Set X) = c '' (chartPreimage e V) := by
    have h (y : U) : e' ⟨c y, y, y.2, rfl⟩ = e y := congrArg e
      ((hc.isEmbedding.homeomorphImage (U : Set P.space)).symm_apply_apply y)
    ext y
    constructor
    · rintro ⟨⟨_, y, hy, rfl⟩, hyV, rfl⟩
      exact ⟨y, ⟨⟨y, hy⟩, (congrArg (fun w : W => w.1 ∈ V) (h ⟨y, hy⟩)).mp hyV, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨⟨c y, y, y.2, rfl⟩, (congrArg (fun w : W => w.1 ∈ V) (h y)).mpr hy, rfl⟩
  have hV (V) : Opens.comap c (chartPreimage e' V) = chartPreimage e V :=
    Opens.ext ((congrArg (c ⁻¹' ·) (hU V)).trans (preimage_image_eq _ hc.injective))
  let χ (V) (h : V ≤ W) : F (chartPreimage e' V) ≃+* grassmannFunctions P.evenDim P.oddDim V :=
    ((AlgEquiv.ofBijective (φ _).toAlgHom
      (hφ _ ((hU V).subset.trans (image_subset_range _ _)))).trans
        (FurtherNotions.Superfamily.functionsEquiv P (hV V))).toRingEquiv.trans (ψ V h)
  refine ⟨U', W, e', ⟨x, hx, rfl⟩, χ, fun V h k => ?_, fun V h a => ?_, fun V V' h h' a x => ?_⟩
  · refine (congrArg (ψ V h) ?_).trans (hk V h k)
    exact (((P.restrict (hV V).ge).toAlgHom.comp ((φ _).toAlgHom.comp ((r le_top).toAlgHom.comp
      (Algebra.ofId ℝ _)))).commutes k).trans (((P.restrict _).toAlgHom.comp P.constants).commutes
        k).symm
  · refine (congrArg (fun b => (ψ V h b).1) ?_).trans (hψ V h _)
    exact ((P.restrict (hV V).ge).comp (φ _)).map_parity a
  · refine (congrArg (fun b => (ψ V _ b).1 x) ?_).trans (hψ' V V' h h' _ x)
    exact (congrArg (P.restrict _) (hφ' _ a)).trans
      ((P.restrict_restrict _ _ _).trans (P.restrict_restrict _ _ _).symm)

section Join

variable {X : Type u} [TopologicalSpace X] {a : C(A.space, X)} {b : C(B.space, X)}
  {k : C(W.space, X)} {i : Hom W A} {j : Hom W B} (hi : ∀ w, a (i w) = k w)
  (hj : ∀ w, b (j w) = k w)

theorem comap_le_comap (hi : ∀ w, a (i w) = k w) (U : Opens X) :
    Opens.comap k U ≤ Opens.comap i.toContinuousMap (Opens.comap a U) :=
  fun w hw => (congrArg (· ∈ U) (hi w)).mpr hw

/-- The pullback of functions to the intersection. -/
def toCommon (hi : ∀ w, a (i w) = k w) (U : Opens X) : SuperCommAlgebra.Hom
    (A.functions (Opens.comap a U)) (W.functions (Opens.comap k U)) :=
  i.pullTo (comap_le_comap hi U)

theorem toCommon_restrict {U V : Opens X} (h : U ≤ V) (f : A.functions (Opens.comap a V)) :
    toCommon hi U (A.restrict (OrderHomClass.mono (Opens.comap a) h) f) =
      W.restrict (OrderHomClass.mono (Opens.comap k) h) (toCommon hi V f) :=
  congrArg (fun r : SuperCommAlgebra.Hom _ _ => r f)
    ((i.pullTo_comp_restrict _ _).trans (i.restrict_comp_pullTo _ _).symm)

/-- The pairs of functions that agree on the intersection. -/
def joinAlgebra (U : Opens X) :
    Subalgebra ℝ (A.functions (Opens.comap a U) × B.functions (Opens.comap b U)) :=
  AlgHom.equalizer ((toCommon hi U).toAlgHom.comp (AlgHom.fst ℝ _ _))
    ((toCommon hj U).toAlgHom.comp (AlgHom.snd ℝ _ _))

attribute [local instance 1100] Subalgebra.algebra'

/-- The superalgebra of the pairs of functions that agree on the intersection. -/
def joinFunctions (U : Opens X) : SuperCommAlgebra.{u} where
  carrier := joinAlgebra hi hj U
  parity := AlgEquiv.ofBijective
    { toFun := fun f => ⟨((A.functions _).parity f.1.1, (B.functions _).parity f.1.2),
        ((toCommon hi U).map_parity _).trans ((congrArg (W.functions _).parity f.2).trans
          ((toCommon hj U).map_parity _).symm)⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
      map_mul' := fun _ _ => Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))
      map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      commutes' := fun r => Subtype.ext (Prod.ext ((A.functions _).parity.commutes r)
        ((B.functions _).parity.commutes r)) }
    (Function.Involutive.bijective fun f => Subtype.ext
      (Prod.ext ((A.functions _).parity_parity f.1.1) ((B.functions _).parity_parity f.1.2)))
  parity_parity f := Subtype.ext
    (Prod.ext ((A.functions _).parity_parity f.1.1) ((B.functions _).parity_parity f.1.2))
  even_comm f g h := Subtype.ext (Prod.ext
    ((A.functions _).even_comm f.1.1 g.1.1 (congrArg (fun f => f.1.1) h))
    ((B.functions _).even_comm f.1.2 g.1.2 (congrArg (fun f => f.1.2) h)))
  odd_comm f g h := Subtype.ext (Prod.ext
    ((A.functions _).odd_comm f.1.1 g.1.1 (congrArg (fun f => f.1.1) h))
    ((B.functions _).odd_comm f.1.2 g.1.2 (congrArg (fun f => f.1.2) h)))

/-- The restriction of pairs of functions. -/
def joinRestrict {U V : Opens X} (h : U ≤ V) :
    SuperCommAlgebra.Hom (joinFunctions hi hj V) (joinFunctions hi hj U) where
  toAlgHom :=
    { toFun := fun f => ⟨(A.restrict (OrderHomClass.mono (Opens.comap a) h) f.1.1,
        B.restrict (OrderHomClass.mono (Opens.comap b) h) f.1.2), (toCommon_restrict hi h _).trans
          ((congrArg (W.restrict _) f.2).trans (toCommon_restrict hj h _).symm)⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
      map_mul' := fun _ _ => Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))
      map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      commutes' := fun r => Subtype.ext (Prod.ext (AlgHom.commutes _ r) (AlgHom.commutes _ r)) }
  map_parity f := Subtype.ext
    (Prod.ext ((A.restrict _).map_parity f.1.1) ((B.restrict _).map_parity f.1.2))

theorem joinGlue {ι : Type u} (U : ι → Opens X) (s : ∀ n, joinFunctions hi hj (U n))
    (hs : ∀ m n, joinRestrict hi hj (inf_le_left : U m ⊓ U n ≤ U m) (s m) =
      joinRestrict hi hj (inf_le_right : U m ⊓ U n ≤ U n) (s n)) :
    ∃! f : joinFunctions hi hj (iSup U), ∀ n, joinRestrict hi hj (le_iSup U n) f = s n := by
  have key : ∀ {P : Supermanifold.{u}} (p : C(P.space, X))
      (t : ∀ n, P.functions (Opens.comap p (U n))),
      (∀ m n, P.restrict (OrderHomClass.mono (Opens.comap p) inf_le_left) (t m) =
        P.restrict (OrderHomClass.mono (Opens.comap p) (inf_le_right : U m ⊓ U n ≤ U n)) (t n)) →
      ∃! f : P.functions (Opens.comap p (iSup U)),
        ∀ n, P.restrict (OrderHomClass.mono (Opens.comap p) (le_iSup U n)) f = t n :=
    fun p t ht => existsUnique_glue (fun n => OrderHomClass.mono (Opens.comap p) (le_iSup U n))
      (fun x hx => (Opens.mem_iSup.1 hx : ∃ n, p x ∈ U n)) t ht
  obtain ⟨f, hf, hf'⟩ := key a (fun n => (s n).1.1) fun m n => congrArg (fun f => f.1.1) (hs m n)
  obtain ⟨g, hg, hg'⟩ := key b (fun n => (s n).1.2) fun m n => congrArg (fun f => f.1.2) (hs m n)
  refine ⟨⟨(f, g), ?_⟩, fun n => Subtype.ext (Prod.ext (hf n) (hg n)), fun f' hf'' =>
    Subtype.ext (Prod.ext (hf' _ fun n => congrArg (fun f => f.1.1) (hf'' n))
      (hg' _ fun n => congrArg (fun f => f.1.2) (hf'' n)))⟩
  refine (key k (fun n => toCommon hi (U n) (s n).1.1) fun m n => ?_).unique (fun n => ?_)
    fun n => ?_
  · exact (toCommon_restrict hi inf_le_left _).symm.trans
      ((congrArg (toCommon hi _) (congrArg (fun f => f.1.1) (hs m n))).trans
        (toCommon_restrict hi inf_le_right _))
  · exact (toCommon_restrict hi (le_iSup U n) f).symm.trans (congrArg (toCommon hi (U n)) (hf n))
  · exact (toCommon_restrict hj (le_iSup U n) g).symm.trans
      ((congrArg (toCommon hj (U n)) (hg n)).trans (s n).2.symm)

theorem bijective_toCommon (h : i.IsOpenEmbeddingOn ⊤) {U : Opens X}
    (hU : (Opens.comap a U : Set A.space) ⊆ range i) : Function.Bijective (toCommon hi U) :=
  (FurtherNotions.Superfamily.functionsEquiv W (le_antisymm
    (fun w hw => (congrArg (· ∈ U) (hi w)).mp hw) (comap_le_comap hi U))).bijective.comp
      (h.bijective_pullback hU)

/-- The first function of a pair. -/
def joinLeft (U : Opens X) :
    SuperCommAlgebra.Hom (joinFunctions hi hj U) (A.functions (Opens.comap a U)) where
  toAlgHom := (AlgHom.fst ℝ _ _).comp (joinAlgebra hi hj U).val
  map_parity _ := rfl

/-- The second function of a pair. -/
def joinRight (U : Opens X) :
    SuperCommAlgebra.Hom (joinFunctions hi hj U) (B.functions (Opens.comap b U)) where
  toAlgHom := (AlgHom.snd ℝ _ _).comp (joinAlgebra hi hj U).val
  map_parity _ := rfl

theorem bijective_joinLeft (h : j.IsOpenEmbeddingOn ⊤) {U : Opens X}
    (hU : (Opens.comap b U : Set B.space) ⊆ range j) : Function.Bijective (joinLeft hi hj U) := by
  have hb := bijective_toCommon hj h hU
  refine ⟨fun f g e => Subtype.ext (Prod.ext e (hb.1 (f.2.symm.trans
    ((congrArg (toCommon hi U) e).trans g.2)))), fun f => ?_⟩
  obtain ⟨g, hg⟩ := hb.2 (toCommon hi U f)
  exact ⟨⟨(f, g), hg.symm⟩, rfl⟩

theorem bijective_joinRight (h : i.IsOpenEmbeddingOn ⊤) {U : Opens X}
    (hU : (Opens.comap a U : Set A.space) ⊆ range i) : Function.Bijective (joinRight hi hj U) := by
  have ha := bijective_toCommon hi h hU
  refine ⟨fun f g e => Subtype.ext (Prod.ext (ha.1 (f.2.trans
    ((congrArg (toCommon hj U) e).trans g.2.symm))) e), fun g => ?_⟩
  obtain ⟨f, hf⟩ := ha.2 (toCommon hj U g)
  exact ⟨⟨(f, g), hf⟩, rfl⟩

end Join

/-- Two supermanifolds that have the same dimension near all their points and isomorphic open
subsets lie as open subsets in a supermanifold in which they intersect in this subset, if its points
form a closed subset of the product. -/
theorem exists_isUnion {i : Hom W A} {j : Hom W B} (hi : i.IsOpenEmbeddingOn ⊤)
    (hj : j.IsOpenEmbeddingOn ⊤) (h : IsClosed (range fun w => (i w, j w))) {p q : ℕ}
    (hA : ∀ x : A.space, ∃ (P : Supermanifold.{u}) (g : Hom P A), P.evenDim = p ∧ P.oddDim = q ∧
      g.IsOpenEmbeddingOn ⊤ ∧ x ∈ range g)
    (hB : ∀ x : B.space, ∃ (P : Supermanifold.{u}) (g : Hom P B), P.evenDim = p ∧ P.oddDim = q ∧
      g.IsOpenEmbeddingOn ⊤ ∧ x ∈ range g) :
    ∃ (M : Supermanifold.{u}) (a : Hom A M) (b : Hom B M), IsUnion a b i j := by
  obtain ⟨X, _, a, b, _, _, ha, hb, hcov, hab⟩ :=
    FurtherTheory.exists_pushout hi.isOpenEmbedding hj.isOpenEmbedding h
  let a' : C(A.space, X) := ⟨a, ha.continuous⟩
  let b' : C(B.space, X) := ⟨b, hb.continuous⟩
  let k : C(W.space, X) := a'.comp i.toContinuousMap
  have hi' : ∀ w, a' (i w) = k w := fun w => rfl
  have hj' : ∀ w, b' (j w) = k w := fun w => ((hab _ _).2 ⟨w, rfl, rfl⟩).symm
  have hl : ∀ Q : Opens X, (Q : Set X) ⊆ range a → Function.Bijective (joinLeft hi' hj' Q) :=
    fun Q hQ => bijective_joinLeft hi' hj' hj fun y hy => by
      obtain ⟨x, hx⟩ := hQ hy
      obtain ⟨w, -, rfl⟩ := (hab x y).1 hx
      exact ⟨w, rfl⟩
  have hr : ∀ Q : Opens X, (Q : Set X) ⊆ range b → Function.Bijective (joinRight hi' hj' Q) :=
    fun Q hQ => bijective_joinRight hi' hj' hi fun x hx => by
      obtain ⟨y, hy⟩ := hQ hx
      obtain ⟨w, rfl, -⟩ := (hab x y).1 hy.symm
      exact ⟨w, rfl⟩
  have key {N P : Supermanifold.{u}} (c : C(N.space, X)) (φ : ∀ U : Opens X,
      SuperCommAlgebra.Hom (joinFunctions hi' hj' U) (N.functions (Opens.comap c U)))
      (hφ : ∀ {U V : Opens X} (h : U ≤ V) f, φ U (joinRestrict hi' hj' h f) =
        N.restrict (OrderHomClass.mono (Opens.comap c) h) (φ V f)) (hc : IsOpenEmbedding c)
      (hb : ∀ U : Opens X, (U : Set X) ⊆ range c → Function.Bijective (φ U)) {g : Hom P N}
      (hg : g.IsOpenEmbeddingOn ⊤) (hp : P.evenDim = p) (hq : P.oddDim = q) (x : P.space) :=
    exists_chart_of_isOpenEmbedding (joinRestrict hi' hj') (c := c.comp g.toContinuousMap)
      (hc.comp hg.isOpenEmbedding) (fun U => (g.pullback (Opens.comap c U)).comp (φ U))
      (fun U hU => (hg.bijective_pullback fun y hy => by
        obtain ⟨z, hz⟩ := hU hy
        exact ⟨z, hc.injective hz⟩).comp (hb U (hU.trans (range_comp_subset_range g c))))
      (fun h f => (congrArg (g.pullback _) (hφ h f)).trans (g.pullback_restrict _ _)) hp hq x
  let M : Supermanifold.{u} :=
    { space := X
      functions := joinFunctions hi' hj'
      constants := Algebra.ofId ℝ _
      restrict := joinRestrict hi' hj'
      restrict_refl := fun _ f =>
        Subtype.ext (Prod.ext (A.restrict_refl _ f.1.1) (B.restrict_refl _ f.1.2))
      restrict_restrict := fun _ _ f =>
        Subtype.ext (Prod.ext (A.restrict_restrict _ _ f.1.1) (B.restrict_restrict _ _ f.1.2))
      glue := joinGlue hi' hj'
      evenDim := p
      oddDim := q
      locallyTrivial := fun x => by
        rcases hcov.ge (mem_univ x) with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · obtain ⟨P, g, hp, hq, hg, x, rfl⟩ := hA x
          exact key _ (joinLeft hi' hj') (fun _ _ => rfl) ha hl hg hp hq x
        · obtain ⟨P, g, hp, hq, hg, x, rfl⟩ := hB x
          exact key _ (joinRight hi' hj') (fun _ _ => rfl) hb hr hg hp hq x }
  let f : Hom A M :=
    { toContinuousMap := a'
      pullback := joinLeft hi' hj'
      pullback_restrict := fun _ _ => rfl }
  let g : Hom B M :=
    { toContinuousMap := b'
      pullback := joinRight hi' hj'
      pullback_restrict := fun _ _ => rfl }
  refine ⟨M, f, g, ⟨Hom.ext_of_pullback (ContinuousMap.ext fun w => (hj' w).symm) fun V s =>
    (W.restrict_refl _ _).symm.trans s.2, Hom.isOpenEmbeddingOn_of_bijective ha hl,
      Hom.isOpenEmbeddingOn_of_bijective hb hr, hi, hcov, ?_⟩⟩
  · rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨w, rfl, -⟩ := (hab x y).1 hy.symm
    exact ⟨w, rfl⟩

end Supermanifold

end
