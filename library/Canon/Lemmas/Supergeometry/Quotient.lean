import Canon.Lemmas.Supergeometry.OpenSub
import Canon.Lemmas.Supergeometry.Points

/-!
# Quotients of supermanifolds by discrete groups

Let a group act on a supermanifold so that its action on the points is free and properly
discontinuous.  The invariant functions make the quotient of the points a supermanifold of the same
dimension.

## Main definitions

* `Supermanifold.Covering P G X`: such an action of `G` on `P`, with the quotient `X` of its points.
* `Supermanifold.Covering.quotient`: the quotient as a supermanifold.
* `Supermanifold.Covering.toQuotient`: the projection to it.
* `Supermanifold.Covering.desc`: invariant morphisms as morphisms from the quotient.

## Main results

* `Supermanifold.Covering.existsUnique_lift`: morphisms to the quotient come locally from morphisms
  to the covering.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

/-- Functions on open sets that cover `U` and agree on the intersections are the restrictions of a
unique function on `U`. -/
theorem existsUnique_glue {M : Supermanifold.{u}} {ι : Type u} {U : Opens M.space}
    {W : ι → Opens M.space} (hW : ∀ i, W i ≤ U) (hU : ∀ x ∈ U, ∃ i, x ∈ W i)
    (s : ∀ i, M.functions (W i))
    (hs : ∀ i j, M.restrict (inf_le_left : W i ⊓ W j ≤ W i) (s i) =
      M.restrict (inf_le_right : W i ⊓ W j ≤ W j) (s j)) :
    ∃! a : M.functions U, ∀ i, M.restrict (hW i) a = s i := by
  obtain rfl : U = iSup W :=
    le_antisymm (fun x hx => Opens.mem_iSup.2 (hU x hx)) (iSup_le hW)
  exact M.glue W s hs

theorem Hom.pullback_congr {M N : Supermanifold.{u}} {f g : Hom M N} (h : f = g) (V : Opens N.space)
    (a : N.functions V) : f.pullback V a =
      M.restrict (h ▸ le_rfl : Opens.comap f.toContinuousMap V ≤ Opens.comap g.toContinuousMap V)
        (g.pullback V a) := by
  subst h
  exact (M.restrict_refl _ _).symm

/-- A translation by an integer that moves a point of an interval of length one to a point of this
interval is trivial. -/
theorem eq_zero_of_abs_sub_lt {a b : ℝ} {n : ℤ} (h : |b - a| < 1 / 2) (h' : |b + n - a| < 1 / 2) :
    n = 0 := by
  rw [abs_lt] at h h'
  have h₁ : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
  have h₂ : (n : ℝ) < (1 : ℤ) := by push_cast; linarith
  have := Int.cast_lt.1 h₁
  have := Int.cast_lt.1 h₂
  omega

/-- A free and properly discontinuous action of the group `G` on a supermanifold, with the quotient
`X` of its points. -/
structure Covering (P : Supermanifold.{u}) (G : Type u) [Group G] (X : Type u)
    [TopologicalSpace X] where
  /-- The projection of the points. -/
  proj : C(P.space, X)
  isOpenQuotientMap_proj : IsOpenQuotientMap proj
  /-- The action. -/
  act : G → Hom P P
  act_one : act 1 = .id P
  act_mul : ∀ g h, act (g * h) = (act g).comp (act h)
  proj_eq_iff : ∀ x y, proj x = proj y ↔ ∃ g, act g x = y
  exists_small : ∀ x, ∃ U : Opens P.space, x ∈ U ∧ ∀ y ∈ U, ∀ g, act g y ∈ U → g = 1

namespace Covering

variable {P : Supermanifold.{u}} {G : Type u} [Group G] {X : Type u} [TopologicalSpace X]
  (c : Covering P G X)

theorem isOpenMap_proj : IsOpenMap c.proj := c.isOpenQuotientMap_proj.isOpenMap

theorem surjective_proj : Function.Surjective c.proj := c.isOpenQuotientMap_proj.surjective

theorem isQuotientMap_proj : Topology.IsQuotientMap c.proj := c.isOpenQuotientMap_proj.isQuotientMap

/-- The points over an open set of the quotient. -/
def over (A : Opens X) : Opens P.space := Opens.comap c.proj A

theorem over_mono {A B : Opens X} (h : A ≤ B) : c.over A ≤ c.over B := fun _ hx => h hx

theorem proj_act (g : G) (x : P.space) : c.proj (c.act g x) = c.proj x :=
  ((c.proj_eq_iff _ _).2 ⟨g, rfl⟩).symm

theorem over_le (g : G) (A : Opens X) :
    c.over A ≤ Opens.comap (c.act g).toContinuousMap (c.over A) :=
  fun x hx => (congrArg (· ∈ A) (c.proj_act g x)).mpr hx

/-- The pullback along an element of the group. -/
def move (g : G) (A : Opens X) :
    SuperCommAlgebra.Hom (P.functions (c.over A)) (P.functions (c.over A)) :=
  (P.restrict (c.over_le g A)).comp ((c.act g).pullback (c.over A))

theorem restrict_move {A B : Opens X} (h : A ≤ B) (g : G) (a : P.functions (c.over B)) :
    P.restrict (c.over_mono h) (c.move g B a) = c.move g A (P.restrict (c.over_mono h) a) := by
  change P.restrict _ (P.restrict _ ((c.act g).pullback _ a)) =
    P.restrict _ ((c.act g).pullback _ (P.restrict _ a))
  rw [(c.act g).pullback_restrict, P.restrict_restrict, P.restrict_restrict]

/-- The invariant functions. -/
def invariants (A : Opens X) : Subalgebra ℝ (P.functions (c.over A)) where
  carrier := {a | ∀ g, c.move g A a = a}
  mul_mem' ha hb g := by rw [map_mul, ha, hb]
  add_mem' ha hb g := by rw [map_add, ha, hb]
  algebraMap_mem' r g := AlgHom.commutes _ r

/-- The superalgebra of invariant functions. -/
def functions (A : Opens X) : SuperCommAlgebra.{u} where
  carrier := c.invariants A
  parity := AlgEquiv.ofBijective
    { toFun := fun a => ⟨(P.functions _).parity a.1, fun g => by
        rw [(c.move g A).map_parity, a.2]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun r => Subtype.ext ((P.functions _).parity.commutes r) }
    (Function.Involutive.bijective fun a => Subtype.ext ((P.functions _).parity_parity a.1))
  parity_parity a := Subtype.ext ((P.functions _).parity_parity a.1)
  even_comm a b h := Subtype.ext ((P.functions _).even_comm a.1 b.1 (congrArg Subtype.val h))
  odd_comm a b h := Subtype.ext ((P.functions _).odd_comm a.1 b.1 (congrArg Subtype.val h))

/-- The restriction of invariant functions. -/
def restrict {A B : Opens X} (h : A ≤ B) :
    SuperCommAlgebra.Hom (c.functions B) (c.functions A) where
  toAlgHom :=
    { toFun := fun a => ⟨P.restrict (c.over_mono h) a.1, fun g => by rw [← c.restrict_move h, a.2]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun r => Subtype.ext (AlgHom.commutes _ r) }
  map_parity a := Subtype.ext ((P.restrict _).map_parity a.1)

theorem glue {ι : Type u} (U : ι → Opens X) (s : ∀ i, c.functions (U i))
    (hs : ∀ i j, c.restrict (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      c.restrict (inf_le_right : U i ⊓ U j ≤ U j) (s j)) :
    ∃! a : c.functions (iSup U), ∀ i, c.restrict (le_iSup U i) a = s i := by
  obtain ⟨a, ha, hu⟩ := existsUnique_glue (U := c.over (iSup U))
    (W := fun i => c.over (U i)) (fun i => c.over_mono (le_iSup U i))
    (fun x hx => (Opens.mem_iSup.1 hx : ∃ i, c.proj x ∈ U i)) (fun i => (s i).1)
    fun i j => congrArg Subtype.val (hs i j)
  exact ⟨⟨a, fun g => hu _ fun i => by rw [c.restrict_move (le_iSup U i), ha, (s i).2]⟩,
    fun i => Subtype.ext (ha i),
    fun b hb => Subtype.ext (hu b.1 fun i => congrArg Subtype.val (hb i))⟩

/-- An open set is disjoint from its images under the group. -/
def IsSmall (B : Opens P.space) : Prop :=
  ∀ x ∈ B, ∀ g, c.act g x ∈ B → g = 1

variable {c} in
theorem IsSmall.mono {B B' : Opens P.space} (h : c.IsSmall B) (h' : B' ≤ B) : c.IsSmall B' :=
  fun x hx g hg => h x (h' hx) g (h' hg)

theorem act_act (g h : G) (x : P.space) : c.act g (c.act h x) = c.act (g * h) x :=
  congrArg (fun f : Hom P P => f x) (c.act_mul g h).symm

/-- The restriction of invariant functions to an open set. -/
def toSmall {A : Opens X} {B : Opens P.space} (h : B ≤ c.over A) :
    SuperCommAlgebra.Hom (c.functions A) (P.functions B) where
  toAlgHom := (P.restrict h).toAlgHom.comp (c.invariants A).val
  map_parity a := (P.restrict h).map_parity a.1

variable {A : Opens X} {B : Opens P.space}

theorem restrict_eq_pullback (h : B ≤ c.over A) (a : c.functions A) (g : G)
    (h' : Opens.comap (c.act g).toContinuousMap B ≤ c.over A) :
    P.restrict h' a.1 = (c.act g).pullback B (c.toSmall h a) := by
  refine Eq.trans ?_ ((c.act g).pullback_restrict h a.1).symm
  conv_lhs => rw [← a.2 g]
  exact P.restrict_restrict _ _ _

/-- Functions on a small open set are restrictions of unique invariant functions. -/
theorem bijective_toSmall (hB : c.IsSmall B) (h : B ≤ c.over A)
    (hA : ∀ x ∈ c.over A, ∃ g, c.act g x ∈ B) : Function.Bijective (c.toSmall h) := by
  let W : G → Opens P.space := fun g => Opens.comap (c.act g).toContinuousMap B
  have hW : ∀ g, W g ≤ c.over A := fun g x hx => (congrArg (· ∈ A) (c.proj_act g x)).mp (h hx)
  constructor
  · intro a b hab
    obtain ⟨e, -, hu⟩ := existsUnique_glue hW hA (fun g => P.restrict (hW g) a.1)
      fun i j => by rw [P.restrict_restrict, P.restrict_restrict]
    refine Subtype.ext ((hu _ fun _ => rfl).trans (hu _ fun g => ?_).symm)
    rw [c.restrict_eq_pullback h b g, c.restrict_eq_pullback h a g]
    exact congrArg _ hab.symm
  · intro b
    obtain ⟨a, ha, hu⟩ := existsUnique_glue hW hA (fun g => (c.act g).pullback B b)
      fun g g' => by
        by_cases e : g = g'
        · subst e
          rfl
        · obtain ⟨_, -, hu⟩ := existsUnique_glue (M := P)
            (ι := PEmpty.{u + 1}) (U := W g ⊓ W g') (W := fun i => i.elim) (fun i => i.elim)
            (fun x hx => by
              refine absurd (hB _ hx.1 (g' * g⁻¹) ?_) fun h => e (mul_inv_eq_one.1 h).symm
              rw [c.act_act, inv_mul_cancel_right]
              exact hx.2) (fun i => i.elim) fun i => i.elim
          exact (hu _ fun i => i.elim).trans (hu _ fun i => i.elim).symm
    refine ⟨⟨a, fun k => hu _ fun g => ?_⟩, ?_⟩
    · have e : W g ≤ Opens.comap (c.act k).toContinuousMap (W (g * k⁻¹)) := fun x hx => by
        change c.act (g * k⁻¹) (c.act k x) ∈ B
        rw [c.act_act, inv_mul_cancel_right]
        exact hx
      refine Eq.trans (b := P.restrict e ((c.act k).pullback _ (P.restrict (hW (g * k⁻¹)) a))) ?_ ?_
      · rw [(c.act k).pullback_restrict, P.restrict_restrict]
        exact P.restrict_restrict _ _ _
      · rw [ha]
        exact (Hom.pullback_congr (f := c.act g) (g := (c.act (g * k⁻¹)).comp (c.act k))
          (by rw [← c.act_mul, inv_mul_cancel_right]) B b).symm
    · have e : B ≤ W 1 := fun x hx => by
        change c.act 1 x ∈ B
        rw [c.act_one]
        exact hx
      refine (P.restrict_restrict e (hW 1) a).symm.trans ?_
      rw [ha, Hom.pullback_congr c.act_one, P.restrict_restrict]
      exact P.restrict_refl _ _

/-- The image of an open set in the quotient. -/
def image (B : Opens P.space) : Opens X := ⟨c.proj '' B, c.isOpenMap_proj _ B.2⟩

theorem proj_mem_image_iff {x : P.space} : c.proj x ∈ c.image B ↔ ∃ g, c.act g x ∈ B := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨g, rfl⟩ := (c.proj_eq_iff _ _).1 h.symm
    exact ⟨g, hy⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, hg, c.proj_act g x⟩

/-- The projection embeds a small open set. -/
theorem isOpenEmbedding_proj (hB : c.IsSmall B) :
    Topology.IsOpenEmbedding fun x : B => c.proj x.1 :=
  .of_continuous_injective_isOpenMap (c.proj.continuous.comp continuous_subtype_val)
    (fun x y hxy => by
      obtain ⟨g, hg⟩ := (c.proj_eq_iff _ _).1 hxy
      obtain rfl := hB _ x.2 g (hg ▸ y.2)
      rw [c.act_one] at hg
      exact Subtype.ext hg) (c.isOpenMap_proj.comp B.2.isOpenMap_subtype_val)

section Trivialization

variable (y : P.space) (hB : c.IsSmall B)

/-- The point of the quotient with given coordinates in the chart at `y`. -/
def ofCoords (B : Opens P.space) (w : P.chartCoords y B) : X :=
  c.proj ((P.chartMap y).symm ⟨w.1, P.chartCoords_le y B w.2⟩).1

include hB in
theorem isOpenEmbedding_ofCoords : Topology.IsOpenEmbedding (c.ofCoords y B) := by
  have h (w : P.chartCoords y B) : ((P.chartMap y).symm ⟨w.1, P.chartCoords_le y B w.2⟩).1 ∈ B :=
    P.chartPreimage_chartCoords_le y B ⟨_, by simp, rfl⟩
  refine (c.isOpenEmbedding_proj hB).comp (g := fun x : B => c.proj x.1)
    (f := fun w => ⟨((P.chartMap y).symm ⟨w.1, P.chartCoords_le y B w.2⟩).1, h w⟩) ?_
  refine .of_comp _ B.2.isOpenEmbedding_subtypeVal ?_
  exact (P.chartDomain y).2.isOpenEmbedding_subtypeVal.comp
    ((P.chartMap y).symm.isOpenEmbedding.comp
      (Opens.isOpenEmbedding_of_le (P.chartCoords_le y B)))

/-- The coordinates of the points of the quotient near the image of `y`. -/
def chart : (⟨range (c.ofCoords y B), (c.isOpenEmbedding_ofCoords y hB).isOpen_range⟩ : Opens X) ≃ₜ
    P.chartCoords y B :=
  (c.isOpenEmbedding_ofCoords y hB).toIsEmbedding.toHomeomorph.symm

theorem mem_chartPreimage_chart {V : Opens (EuclideanSpace ℝ (Fin P.evenDim))}
    (hV : V ≤ P.chartCoords y B) {x : P.space} : c.proj x ∈ chartPreimage (c.chart y hB) V ↔
      ∃ g, c.act g x ∈ chartPreimage (P.chartMap y) V := by
  have hs (w) : c.chart y hB ⟨c.ofCoords y B w, w, rfl⟩ = w :=
    (c.isOpenEmbedding_ofCoords y hB).toIsEmbedding.toHomeomorph.symm_apply_apply w
  constructor
  · rintro ⟨⟨_, w, rfl⟩, hw, h⟩
    obtain ⟨g, hg⟩ := (c.proj_eq_iff _ _).1 h.symm
    rw [mem_preimage, hs] at hw
    exact ⟨g, hg ▸ ⟨_, by simpa using hw, rfl⟩⟩
  · rintro ⟨g, z, hz, e⟩
    refine ⟨⟨_, ⟨(P.chartMap y z).1, hV hz⟩, rfl⟩, ?_, ?_⟩
    · rw [mem_preimage, hs]
      exact hz
    · exact (congrArg (fun z : P.chartDomain y => c.proj z.1)
        ((P.chartMap y).symm_apply_apply z)).trans ((congrArg c.proj e).trans (c.proj_act g x))

theorem chartPreimage_le_over {V : Opens (EuclideanSpace ℝ (Fin P.evenDim))}
    (hV : V ≤ P.chartCoords y B) :
    chartPreimage (P.chartMap y) V ≤ c.over (chartPreimage (c.chart y hB) V) := fun x hx =>
  (c.mem_chartPreimage_chart y hB hV).2 ⟨1, by rwa [c.act_one]⟩

end Trivialization

/-- The quotient as a supermanifold. -/
def quotient [T2Space X] : Supermanifold.{u} where
  space := X
  functions := c.functions
  constants := Algebra.ofId ℝ _
  restrict := c.restrict
  restrict_refl _ a := Subtype.ext (P.restrict_refl _ a.1)
  restrict_restrict _ _ a := Subtype.ext (P.restrict_restrict _ _ a.1)
  glue := c.glue
  t2Space := ‹T2Space X›
  secondCountable := c.isQuotientMap_proj.secondCountableTopology c.isOpenMap_proj
  evenDim := P.evenDim
  oddDim := P.oddDim
  locallyTrivial x := by
    obtain ⟨y, rfl⟩ := c.surjective_proj x
    obtain ⟨B, hy, hB⟩ := c.exists_small y
    let φ (V : Opens (EuclideanSpace ℝ (Fin P.evenDim))) (hV : V ≤ P.chartCoords y B) :
        c.functions (chartPreimage (c.chart y hB) V) ≃ₐ[ℝ]
          grassmannFunctions P.evenDim P.oddDim V :=
      (AlgEquiv.ofBijective (c.toSmall (c.chartPreimage_le_over y hB hV)).toAlgHom
        (c.bijective_toSmall (IsSmall.mono hB ((chartPreimage_mono _ hV).trans
          (P.chartPreimage_chartCoords_le y B))) _ fun _ =>
            (c.mem_chartPreimage_chart y hB hV).1)).trans
        (P.chartTriv y V (hV.trans (P.chartCoords_le y B)))
    refine ⟨_, _, c.chart y hB, ?_, fun V hV => φ V hV, fun V hV r => ?_, fun V hV a => ?_,
      fun V V' h hV a x => ?_⟩
    · exact ⟨P.chartPoint y (P.mem_chartDomain y) hy,
        congrArg (fun z : P.chartDomain y => c.proj z.1) ((P.chartMap y).symm_apply_apply _)⟩
    · exact ((φ V hV).toAlgHom.comp
        ((c.restrict le_top).toAlgHom.comp (Algebra.ofId ℝ _))).commutes r
    · exact (congrArg (fun b => (P.chartTriv y V _ b).1) ((c.toSmall _).map_parity a)).trans
        (P.chartTriv_parity _ _ _ _)
    · refine (congrArg (fun b => (P.chartTriv y V _ b).1 x) ?_).trans
        (P.chartTriv_restrict y V V' h (hV.trans (P.chartCoords_le y B)) _ x)
      exact (P.restrict_restrict _ _ a.1).trans (P.restrict_restrict _ _ a.1).symm

theorem image_mono {B B' : Opens P.space} (h : B ≤ B') : c.image B ≤ c.image B' :=
  Set.image_mono h

theorem le_over_image : B ≤ c.over (c.image B) := fun x hx => ⟨x, hx, rfl⟩

/-- Functions on a small open set and invariant functions on its image. -/
def smallEquiv (hB : c.IsSmall B) : c.functions (c.image B) ≃ₐ[ℝ] P.functions B :=
  AlgEquiv.ofBijective (c.toSmall c.le_over_image).toAlgHom
    (c.bijective_toSmall hB _ fun _ => c.proj_mem_image_iff.1)

/-- The invariant function with a given restriction to a small open set. -/
def fromSmall (hB : c.IsSmall B) :
    SuperCommAlgebra.Hom (P.functions B) (c.functions (c.image B)) where
  toAlgHom := ((c.smallEquiv hB).symm : _ →ₐ[ℝ] _)
  map_parity a := (c.smallEquiv hB).symm_apply_eq.2
    (((c.toSmall c.le_over_image).map_parity _).trans
      (congrArg _ ((c.smallEquiv hB).apply_symm_apply a))).symm

theorem fromSmall_eq_iff (hB : c.IsSmall B) {a : P.functions B} {b : c.functions (c.image B)} :
    c.fromSmall hB a = b ↔ a = P.restrict c.le_over_image b.1 :=
  (c.smallEquiv hB).symm_apply_eq

theorem restrict_fromSmall {B' : Opens P.space} (hB : c.IsSmall B) (h : B' ≤ B)
    (a : P.functions B) :
    c.restrict (c.image_mono h) (c.fromSmall hB a) = c.fromSmall (hB.mono h) (P.restrict h a) := by
  refine ((c.fromSmall_eq_iff _).2 ?_).symm
  conv_lhs => rw [(c.fromSmall_eq_iff hB (a := a)).1 rfl]
  exact (P.restrict_restrict _ _ _).trans (P.restrict_restrict _ _ _).symm

variable [T2Space X]

/-- The projection to the quotient. -/
def toQuotient : Hom P c.quotient where
  toContinuousMap := c.proj
  pullback A :=
    { toAlgHom := (c.invariants A).val
      map_parity := fun _ => rfl }
  pullback_restrict _ _ := rfl

theorem toQuotient_comp_act (g : G) : c.toQuotient.comp (c.act g) = c.toQuotient :=
  Hom.ext_of_pullback (ContinuousMap.ext (c.proj_act g)) fun A a => by
    refine Eq.trans ?_ (congrArg (P.restrict _) (a.2 g))
    exact ((P.restrict_restrict _ _ _).trans (P.restrict_refl _ _)).symm

variable {N : Supermanifold.{u}}

/-- The pullback of functions along a lift of a morphism to the quotient. -/
theorem pullback_lift (hB : c.IsSmall B) {f : Hom N P} (hf : ∀ t, f t ∈ B) {V : Opens P.space}
    (a : P.functions V) : f.pullback V a = N.restrict
      (fun t ht => ⟨f t, ⟨ht, hf t⟩, rfl⟩ : Opens.comap f.toContinuousMap V ≤
        Opens.comap (c.toQuotient.comp f).toContinuousMap (c.image (V ⊓ B)))
      ((c.toQuotient.comp f).pullback (c.image (V ⊓ B))
        (c.fromSmall (hB.mono inf_le_right) (P.restrict inf_le_left a))) := by
  have h := (c.fromSmall_eq_iff (hB.mono (inf_le_right : V ⊓ B ≤ B))
    (a := P.restrict inf_le_left a)).1 rfl
  have e : Opens.comap f.toContinuousMap V ≤ Opens.comap f.toContinuousMap (V ⊓ B) :=
    fun t ht => ⟨ht, hf t⟩
  calc f.pullback V a = N.restrict e (f.pullback (V ⊓ B) (P.restrict inf_le_left a)) := by
        rw [f.pullback_restrict, N.restrict_restrict, N.restrict_refl]
    _ = _ := by
        conv_lhs => rw [h]
        exact (congrArg (N.restrict e) (f.pullback_restrict _ _)).trans (N.restrict_restrict _ _ _)

/-- A morphism to the quotient with values in the image of a small open set comes from exactly one
morphism to this open set. -/
theorem existsUnique_lift (hB : c.IsSmall B) (h : Hom N c.quotient) (hN : ∀ t, h t ∈ c.image B) :
    ∃! f : Hom N P, (∀ t, f t ∈ B) ∧ c.toQuotient.comp f = h := by
  have he := c.isOpenEmbedding_proj hB
  choose f₀ hf₀ hfh using hN
  let f : C(N.space, P.space) := ⟨f₀, continuous_subtype_val.comp
    (he.isInducing.continuous_iff.2 (h.toContinuousMap.continuous.congr fun t => (hfh t).symm) :
      Continuous fun t => (⟨f₀ t, hf₀ t⟩ : B))⟩
  have hV : ∀ V : Opens P.space,
      Opens.comap f V ≤ Opens.comap h.toContinuousMap (c.image (V ⊓ B)) :=
    fun V t ht => ⟨f t, ⟨ht, hf₀ t⟩, hfh t⟩
  have hs : ∀ V, c.IsSmall (V ⊓ B) := fun V => hB.mono inf_le_right
  refine ⟨{
    toContinuousMap := f
    pullback := fun V => (N.restrict (hV V)).comp ((h.pullback _).comp
      ((c.fromSmall (hs V)).comp (P.restrict inf_le_left)))
    pullback_restrict := fun {V V'} hVV' a => ?_ }, ⟨hf₀, ?_⟩, fun g ⟨hg, hgh⟩ => ?_⟩
  · have e : P.restrict (inf_le_left : V ⊓ B ≤ V) (P.restrict hVV' a) =
        P.restrict (inf_le_inf_right B hVV') (P.restrict (inf_le_left : V' ⊓ B ≤ V') a) :=
      (P.restrict_restrict _ _ _).trans (P.restrict_restrict _ _ _).symm
    refine (congrArg (fun b => N.restrict (hV V) (h.pullback _ (c.fromSmall (hs V) b))) e).trans ?_
    rw [← c.restrict_fromSmall (hs V')]
    refine (congrArg _ (h.pullback_restrict (c.image_mono (inf_le_inf_right B hVV')) _)).trans ?_
    exact (N.restrict_restrict _ _ _).trans (N.restrict_restrict _ _ _).symm
  · refine Hom.ext_of_pullback (ContinuousMap.ext hfh) fun A a => ?_
    have hA : c.image (c.over A ⊓ B) ≤ A := by rintro _ ⟨x, hx, rfl⟩; exact hx.1
    have e : c.fromSmall (hs (c.over A)) (P.restrict inf_le_left a.1) = c.restrict hA a :=
      (c.fromSmall_eq_iff _).2 (P.restrict_restrict _ _ _).symm
    refine (congrArg (fun b => N.restrict _ (h.pullback _ b)) e).trans ?_
    exact (congrArg (N.restrict _) (h.pullback_restrict hA a)).trans (N.restrict_restrict _ _ _)
  · subst hgh
    refine Hom.ext_of_pullback (ContinuousMap.ext fun t => ?_) fun V a => ?_
    · exact congrArg Subtype.val (he.injective (a₁ := ⟨g t, hg t⟩) (a₂ := ⟨f t, hf₀ t⟩)
        (hfh t).symm)
    · exact (c.pullback_lift hB hg a).trans (N.restrict_restrict _ _ _).symm

section Descent

variable (f : Hom P N) (hf : ∀ g, f.comp (c.act g) = f)

omit [T2Space X] in
include hf in
theorem factorsThrough : Function.FactorsThrough f.toContinuousMap c.proj := fun x y h => by
  obtain ⟨g, rfl⟩ := (c.proj_eq_iff _ _).1 h
  exact congrArg (fun f : Hom P N => f x) (hf g).symm

/-- A morphism that is invariant under the group as a morphism from the quotient. -/
def desc : Hom c.quotient N :=
  let d : C(X, N.space) := c.isQuotientMap_proj.lift f.toContinuousMap (c.factorsThrough f hf)
  have hd (x : P.space) : d (c.proj x) = f x :=
    DFunLike.congr_fun (c.isQuotientMap_proj.lift_comp f.toContinuousMap (c.factorsThrough f hf)) x
  have hV (V : Opens N.space) : c.over (Opens.comap d V) ≤ Opens.comap f.toContinuousMap V :=
    fun x hx => (congrArg (· ∈ V) (hd x)).mp hx
  { toContinuousMap := d
    pullback := fun V =>
      { toAlgHom := ((P.restrict (hV V)).comp (f.pullback V)).toAlgHom.codRestrict
          (c.invariants _) fun a g => by
            refine (congrArg (P.restrict _) ((c.act g).pullback_restrict _ _)).trans ?_
            refine (P.restrict_restrict _ _ _).trans ?_
            exact (congrArg (P.restrict _) (Hom.pullback_congr (hf g) V a)).trans
              (P.restrict_restrict _ _ _)
        map_parity := fun a => Subtype.ext
          (((P.restrict (hV V)).comp (f.pullback V)).map_parity a) }
    pullback_restrict := fun h a => Subtype.ext ((congrArg _ (f.pullback_restrict h a)).trans
      ((P.restrict_restrict _ _ _).trans (P.restrict_restrict _ _ _).symm)) }

theorem desc_comp : (c.desc f hf).comp c.toQuotient = f :=
  Hom.ext_of_pullback (c.isQuotientMap_proj.lift_comp f.toContinuousMap (c.factorsThrough f hf))
    fun _ _ => rfl

end Descent

/-- Morphisms from the quotient are determined by their composites with the projection. -/
theorem hom_ext {f f' : Hom c.quotient N} (h : f.comp c.toQuotient = f'.comp c.toQuotient) :
    f = f' := by
  refine Hom.ext_of_pullback (ContinuousMap.ext fun x => ?_) fun V a => Subtype.ext ?_
  · obtain ⟨y, rfl⟩ := c.surjective_proj x
    exact congrArg (fun f : Hom P N => f y) h
  · exact Hom.pullback_congr h V a

/-- A function that is invariant under the group as a function on the quotient. -/
theorem exists_onGlobal_eq {a : P.functions ⊤} (h : ∀ g, (c.act g).onGlobal a = a) :
    ∃ b, c.toQuotient.onGlobal b = a := by
  refine ⟨⟨P.restrict le_top a, fun g => ?_⟩,
    (P.restrict_restrict _ _ a).trans (P.restrict_refl _ a)⟩
  refine (congrArg (P.restrict _) ((c.act g).pullback_restrict le_top a)).trans ?_
  refine (P.restrict_restrict _ _ _).trans (Eq.trans ?_ (congrArg (P.restrict le_top) (h g)))
  exact (P.restrict_restrict _ _ _).symm

theorem onGlobal_injective : Function.Injective c.toQuotient.onGlobal := fun _ _ h =>
  Subtype.ext ((P.restrict_refl _ _).symm.trans (h.trans (P.restrict_refl _ _)))

/-- Functions on the quotient are equal near the image of a point if their pullbacks are equal near
the point. -/
theorem exists_restrict_eq {A A' : Opens X} {a : c.quotient.functions A}
    {b : c.quotient.functions A'} {W : Opens P.space} (h : W ≤ c.over A) (h' : W ≤ c.over A')
    (e : P.restrict h (c.toQuotient.pullback A a) = P.restrict h' (c.toQuotient.pullback A' b))
    {x : P.space} (hx : x ∈ W) : ∃ (V : Opens X) (k : V ≤ A) (k' : V ≤ A'), c.proj x ∈ V ∧
      c.quotient.restrict k a = c.quotient.restrict k' b := by
  obtain ⟨B, hxB, hB⟩ := c.exists_small x
  have hW : c.image (W ⊓ B) ≤ A := by rintro _ ⟨y, hy, rfl⟩; exact h hy.1
  have hW' : c.image (W ⊓ B) ≤ A' := by rintro _ ⟨y, hy, rfl⟩; exact h' hy.1
  refine ⟨_, hW, hW', ⟨x, ⟨hx, hxB⟩, rfl⟩, (c.bijective_toSmall
    (IsSmall.mono hB inf_le_right) c.le_over_image fun _ => c.proj_mem_image_iff.1).injective ?_⟩
  have h₁ := (P.restrict_restrict (inf_le_left : W ⊓ B ≤ W) h _).symm.trans
    ((congrArg (P.restrict _) e).trans (P.restrict_restrict _ h' _))
  exact (P.restrict_restrict _ _ _).trans (h₁.trans (P.restrict_restrict _ _ _).symm)

end Covering

end Supermanifold

end
