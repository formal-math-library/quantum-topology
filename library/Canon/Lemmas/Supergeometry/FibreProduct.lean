import Canon.Lemmas.Supergeometry.Join

/-!
# Fibre products of supermanifolds

Two morphisms to a supermanifold have a fibre product if they have one near each pair of points with
the same image.

## Main definitions

* `Supermanifold.IsProductOn f p U a b`: the morphisms `a` and `b` are the projections of the part
  of the fibre product of `f` and `p` over the open set `U` of its points.
* `Supermanifold.ProductAtlas f p m q`: such parts of dimension `m|q` near all points.

## Main results

* `Supermanifold.ProductAtlas.isProductOn_glued`: they are glued to the fibre product.
-/

open TopologicalSpace Set Topology Filter

noncomputable section

universe u

namespace Supermanifold

variable {A B S D M N T : Supermanifold.{u}} {f : Hom A S} {p : Hom B S}

/-- Morphisms are equal if they are equal on the members of an open cover. -/
theorem Hom.ext_of_cover {ι : Type u} {O : ι → Opens M.space} (hO : ∀ x, ∃ i, x ∈ O i)
    {g g' : Hom M N} (h : ∀ i, g.comp (M.incl (O i)) = g'.comp (M.incl (O i))) : g = g' :=
  (existsUnique_hom_of_cover hO (fun i => g'.comp (M.incl (O i))) fun i j => by
    rw [Hom.comp_assoc, Hom.comp_assoc, incl_comp_inclusion, incl_comp_inclusion]).unique h
      fun _ => rfl

theorem Hom.pullTo_restrict (g : Hom M N) {V V' : Opens N.space} {W : Opens M.space}
    (h : W ≤ Opens.comap g.toContinuousMap V) (h' : V ≤ V') (a : N.functions V') :
    g.pullTo h (N.restrict h' a) = g.pullTo (fun _ hx => h' (h hx)) a :=
  congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a) (g.pullTo_comp_restrict h h')

theorem le_subImage_top (U : Opens M.space) : U ≤ subImage (⊤ : Opens U) :=
  fun x hx => ⟨⟨x, hx⟩, trivial, rfl⟩

/-- The pullback of a function along a morphism that is defined on an open subset. -/
theorem Hom.pullTo_restrict_pullTo {U : Opens M.space} {g : Hom (M.sub U) N} {V : Opens N.space}
    (hg : ⊤ ≤ Opens.comap g.toContinuousMap V) (k : Hom T M) {W : Opens T.space}
    (h : W ≤ Opens.comap k.toContinuousMap U) (a : N.functions V) :
    k.pullTo h (M.restrict (le_subImage_top U) (g.pullTo hg a)) =
      T.restrict (le_subImage_top W) ((g.comp ((k.comp (T.incl W)).lift fun t => h t.2)).pullTo
        (W := ⊤) (fun _ _ => hg trivial) a) := by
  let l := (k.comp (T.incl W)).lift (U := U) fun t => h t.2
  have e₁ := congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a)
    (g.pullTo_comp_pullTo l hg (W' := ⊤) fun _ _ => trivial)
  have e₂ := l.pullback_sub (V := ⊤) (W := ⊤) (g.pullTo hg a) fun _ _ => trivial
  have e₃ := congrArg (fun r : SuperCommAlgebra.Hom _ _ => r (g.pullTo hg a)) (Hom.pullTo_congr
    (incl_comp_lift (k.comp (T.incl W)) (U := U) fun t => h t.2) (V := subImage ⊤) (W := ⊤)
      (fun t _ => ⟨l t, trivial, rfl⟩) fun t _ => le_subImage_top U (h t.2))
  refine Eq.trans ?_ (congrArg (T.restrict (le_subImage_top W)) (e₁.symm.trans (e₂.trans e₃))).symm
  refine (k.pullTo_restrict h _ _).trans (Eq.symm ?_)
  exact (T.restrict_restrict _ _ _).trans (T.restrict_restrict _ _ _)

/-- The points of the fibre product of two morphisms. -/
abbrev FibrePoints (f : Hom A S) (p : Hom B S) : Type u :=
  {x : A.space × B.space // f x.1 = p x.2}

/-- The map of points that belongs to two morphisms with equal composites. -/
def toPoints {a : Hom T A} {b : Hom T B} (h : f.comp a = p.comp b) : C(T.space, FibrePoints f p) :=
  ⟨fun t => ⟨(a t, b t), congrArg (fun k : Hom T S => k t) h⟩,
    (a.toContinuousMap.continuous.prodMk b.toContinuousMap.continuous).subtype_mk _⟩

/-- The supermanifold `D` with the morphisms `a` and `b` is the part of the fibre product of `f` and
`p` over the open set `U` of its points. -/
structure IsProductOn (f : Hom A S) (p : Hom B S) (U : Opens (FibrePoints f p)) (a : Hom D A)
    (b : Hom D B) : Prop where
  comm : f.comp a = p.comp b
  isOpenEmbedding : IsOpenEmbedding (toPoints comm)
  range_toPoints : range (toPoints comm) = U
  existsUnique : ∀ (T : Supermanifold.{u}) (a' : Hom T A) (b' : Hom T B)
    (h : f.comp a' = p.comp b'), (∀ t, toPoints h t ∈ U) →
      ∃! g : Hom T D, a.comp g = a' ∧ b.comp g = b'

namespace IsProductOn

variable {a : Hom D A} {b : Hom D B}

theorem ext {U : Opens (FibrePoints f p)} (h : IsProductOn f p U a b) {g g' : Hom T D}
    (e : a.comp g = a.comp g') (e' : b.comp g = b.comp g') : g = g' :=
  (h.existsUnique T (a.comp g') (b.comp g') (congrArg (Hom.comp · g') h.comm) fun t =>
    h.range_toPoints.subset ⟨g' t, rfl⟩).unique ⟨e, e'⟩ ⟨rfl, rfl⟩

/-- The points of the fibre product over a point correspond to the points of the second factor over
its image. -/
theorem existsUnique_point (h : IsProductOn f p ⊤ a b) (s : A.space) (y : B.space) (e : p y = f s) :
    ∃! x, a x = s ∧ b x = y := by
  obtain ⟨x, hx⟩ := h.range_toPoints.superset (mem_univ ⟨(s, y), e.symm⟩)
  refine ⟨x, ⟨congrArg (fun z => z.1.1) hx, congrArg (fun z => z.1.2) hx⟩, fun x' hx' => ?_⟩
  exact h.isOpenEmbedding.injective ((Subtype.ext (Prod.ext hx'.1 hx'.2)).trans hx.symm)

theorem tendsto_nhds_iff {ι : Type*} (h : IsProductOn f p ⊤ a b) {l : Filter ι} {u : ι → D.space}
    {x : D.space} : Tendsto u l (𝓝 x) ↔ Tendsto (a ∘ u) l (𝓝 (a x)) ∧ Tendsto (b ∘ u) l (𝓝 (b x)) :=
  h.isOpenEmbedding.isInducing.tendsto_nhds_iff.trans <|
    tendsto_subtype_rng.trans (Prod.tendsto_iff _ _)

/-- The pullback of a proper morphism is proper. -/
theorem isProperMap (h : IsProductOn f p ⊤ a b) (hp : IsProperMap p) : IsProperMap a := by
  refine isProperMap_iff_ultrafilter.2 ⟨a.toContinuousMap.continuous, fun U s hU => ?_⟩
  have hb : Tendsto (p ∘ b) U (𝓝 (f s)) :=
    ((f.toContinuousMap.continuous.tendsto s).comp hU).congr fun x =>
      congrArg (fun k : Hom D S => k x) h.comm
  obtain ⟨y, hy, hUy⟩ := hp.ultrafilter_le_nhds_of_tendsto (𝒰 := U.map b) (tendsto_map' hb)
  obtain ⟨x, ⟨rfl, rfl⟩, -⟩ := h.existsUnique_point s y hy
  exact ⟨x, rfl, h.tendsto_nhds_iff.2 ⟨hU, hUy⟩⟩

/-- The pullback of an open embedding is an open embedding. -/
theorem isOpenEmbedding_left (h : IsProductOn f p ⊤ a b) {C : Opens B.space}
    (hC : IsOpenEmbedding fun y : C => p y.1) :
    IsOpenEmbedding fun d : Opens.comap b.toContinuousMap C => a d.1 := by
  have he (x : D.space) : f (a x) = p (b x) := congrArg (fun k : Hom D S => k x) h.comm
  let j (d : Opens.comap b.toContinuousMap C) : C := ⟨b d.1, d.2⟩
  refine ⟨⟨isInducing_iff_nhds.2 fun d => le_antisymm
    ((a.toContinuousMap.continuous.comp continuous_subtype_val).tendsto d).le_comap ?_,
      fun d d' e => ?_⟩, ?_⟩
  · refine tendsto_id'.1 (tendsto_subtype_rng.2 (h.tendsto_nhds_iff.2 ⟨tendsto_comap, ?_⟩))
    refine tendsto_subtype_rng.1 ((hC.tendsto_nhds_iff (f := j) (y := j d)).2 ?_)
    have k := (f.toContinuousMap.continuous.tendsto (a d.1)).comp
      (tendsto_comap (f := fun d : Opens.comap b.toContinuousMap C => a d.1))
    rw [he] at k
    exact k.congr fun d => he d.1
  · have k : j d = j d' := hC.injective ((he d.1).symm.trans ((congrArg f e).trans (he d'.1)))
    exact Subtype.ext (h.isOpenEmbedding.injective
      (Subtype.ext (Prod.ext e (congrArg Subtype.val k))))
  · convert! hC.isOpen_range.preimage f.toContinuousMap.continuous
    refine Subset.antisymm (range_subset_iff.2 fun d => ⟨j d, (he d.1).symm⟩) ?_
    rintro s ⟨y, hy⟩
    obtain ⟨x, ⟨hx, hxy⟩, -⟩ := h.existsUnique_point s y.1 hy
    exact ⟨⟨x, (hxy ▸ y.2 : b x ∈ C)⟩, hx⟩

end IsProductOn

variable (f p) in
/-- Fibre products of dimension `m|q` near each point. -/
structure ProductAtlas (m q : ℕ) where
  /-- The fibre products. -/
  piece : FibrePoints f p → Supermanifold.{u}
  /-- The projections to the first factor. -/
  fst : ∀ x, Hom (piece x) A
  /-- The projections to the second factor. -/
  snd : ∀ x, Hom (piece x) B
  /-- The open sets of points. -/
  opens : FibrePoints f p → Opens (FibrePoints f p)
  isProductOn : ∀ x, IsProductOn f p (opens x) (fst x) (snd x)
  mem_opens : ∀ x, x ∈ opens x
  evenDim : ∀ x, (piece x).evenDim = m
  oddDim : ∀ x, (piece x).oddDim = q

namespace ProductAtlas

variable {m q : ℕ} (P : ProductAtlas f p m q)

/-- The points of a piece. -/
def point (x : FibrePoints f p) : C((P.piece x).space, FibrePoints f p) :=
  toPoints (P.isProductOn x).comm

/-- The functions on an open set of points: functions on all pieces with the same pullbacks to every
supermanifold with morphisms to two of them that are the same pair of morphisms. -/
def algebra (V : Opens (FibrePoints f p)) :
    Subalgebra ℝ (∀ x, (P.piece x).functions (Opens.comap (P.point x) V)) where
  carrier := {s | ∀ x y (T : Supermanifold.{u}) (g : Hom T (P.piece x)) (g' : Hom T (P.piece y)),
    (P.fst x).comp g = (P.fst y).comp g' → (P.snd x).comp g = (P.snd y).comp g' →
      ∀ (W : Opens T.space) (h : W ≤ Opens.comap g.toContinuousMap (Opens.comap (P.point x) V))
        (h' : W ≤ Opens.comap g'.toContinuousMap (Opens.comap (P.point y) V)),
          g.pullTo h (s x) = g'.pullTo h' (s y)}
  mul_mem' hs ht x y T g g' e e' W h h' := (map_mul (g.pullTo h).toAlgHom _ _).trans
    ((congrArg₂ (· * ·) (hs x y T g g' e e' W h h') (ht x y T g g' e e' W h h')).trans
      (map_mul (g'.pullTo h').toAlgHom _ _).symm)
  add_mem' hs ht x y T g g' e e' W h h' := (map_add (g.pullTo h).toAlgHom _ _).trans
    ((congrArg₂ (· + ·) (hs x y T g g' e e' W h h') (ht x y T g g' e e' W h h')).trans
      (map_add (g'.pullTo h').toAlgHom _ _).symm)
  algebraMap_mem' c _ _ _ g g' _ _ _ h h' :=
    ((g.pullTo h).toAlgHom.commutes c).trans ((g'.pullTo h').toAlgHom.commutes c).symm

/-- The superalgebra of functions on an open set of points. -/
def functions (V : Opens (FibrePoints f p)) : SuperCommAlgebra.{u} where
  carrier := P.algebra V
  parity := AlgEquiv.ofBijective
    { toFun := fun s => ⟨fun x => ((P.piece x).functions _).parity (s.1 x),
        fun x y T g g' e e' W h h' => ((g.pullTo h).map_parity _).trans
          ((congrArg (T.functions W).parity (s.2 x y T g g' e e' W h h')).trans
            ((g'.pullTo h').map_parity _).symm)⟩
      map_one' := Subtype.ext (funext fun _ => map_one _)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul _ _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      commutes' := fun r => Subtype.ext (funext fun x =>
        ((P.piece x).functions _).parity.commutes r) }
    (Function.Involutive.bijective fun _ =>
      Subtype.ext (funext fun x => ((P.piece x).functions _).parity_parity _))
  parity_parity _ := Subtype.ext (funext fun x => ((P.piece x).functions _).parity_parity _)
  even_comm _ _ h := Subtype.ext (funext fun x =>
    ((P.piece x).functions _).even_comm _ _ (congrFun (congrArg Subtype.val h) x))
  odd_comm _ _ h := Subtype.ext (funext fun x =>
    ((P.piece x).functions _).odd_comm _ _ (congrFun (congrArg Subtype.val h) x))

/-- The restriction of functions. -/
def restrict {U V : Opens (FibrePoints f p)} (h : U ≤ V) :
    SuperCommAlgebra.Hom (P.functions V) (P.functions U) where
  toAlgHom :=
    { toFun := fun s => ⟨fun x => (P.piece x).restrict (fun _ hx => h hx) (s.1 x),
        fun x y T g g' e e' W _ _ => (g.pullTo_restrict _ _ _).trans
          ((s.2 x y T g g' e e' W _ _).trans (g'.pullTo_restrict _ _ _).symm)⟩
      map_one' := Subtype.ext (funext fun _ => map_one _)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul _ _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      commutes' := fun c => Subtype.ext (funext fun x =>
        ((P.piece x).restrict _).toAlgHom.commutes c) }
  map_parity _ := Subtype.ext (funext fun x => ((P.piece x).restrict _).map_parity _)

theorem point_eq {x y : FibrePoints f p} {g : Hom T (P.piece x)} {g' : Hom T (P.piece y)}
    (h : (P.fst x).comp g = (P.fst y).comp g') (h' : (P.snd x).comp g = (P.snd y).comp g')
    (t : T.space) : P.point x (g t) = P.point y (g' t) :=
  Subtype.ext
    (Prod.ext (congrArg (fun k : Hom T A => k t) h) (congrArg (fun k : Hom T B => k t) h'))

theorem glue {κ : Type u} (U : κ → Opens (FibrePoints f p)) (s : ∀ k, P.functions (U k))
    (hs : ∀ k l, P.restrict (inf_le_left : U k ⊓ U l ≤ U k) (s k) =
      P.restrict (inf_le_right : U k ⊓ U l ≤ U l) (s l)) :
    ∃! a : P.functions (iSup U), ∀ k, P.restrict (le_iSup U k) a = s k := by
  choose a ha hu using fun x => existsUnique_glue (M := P.piece x)
    (U := Opens.comap (P.point x) (iSup U)) (W := fun k => Opens.comap (P.point x) (U k))
    (fun k _ hx => le_iSup U k hx) (fun d hd => (Opens.mem_iSup.1 hd : ∃ k, P.point x d ∈ U k))
    (fun k => (s k).1 x) fun k l => congrFun (congrArg Subtype.val (hs k l)) x
  refine ⟨⟨a, fun x y T g g' e e' W h h' => eq_of_locally_eq fun t ht => ?_⟩,
    fun k => Subtype.ext (funext fun x => ha x k), fun b hb =>
      Subtype.ext (funext fun x => hu x _ fun k => congrFun (congrArg Subtype.val (hb k)) x)⟩
  obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (h ht)
  let Q : Opens T.space := W ⊓ Opens.comap g.toContinuousMap (Opens.comap (P.point x) (U k))
  have hQ : Q ≤ Opens.comap g'.toContinuousMap (Opens.comap (P.point y) (U k)) := fun t' ht' =>
    (P.point_eq e e' t' ▸ ht'.2 : P.point y (g' t') ∈ U k)
  have key {x} (g : Hom T (P.piece x))
      (h : W ≤ Opens.comap g.toContinuousMap (Opens.comap (P.point x) (iSup U)))
      (h' : Q ≤ Opens.comap g.toContinuousMap (Opens.comap (P.point x) (U k))) :
      T.restrict (inf_le_left : Q ≤ W) (g.pullTo h (a x)) = g.pullTo h' ((s k).1 x) :=
    (T.restrict_restrict _ _ _).trans ((g.pullTo_restrict h' _ _).symm.trans
      (congrArg (g.pullTo h') (ha x k)))
  exact ⟨Q, inf_le_left, ⟨ht, hk⟩, (key g h inf_le_right).trans
    (((s k).2 x y T g g' e e' Q inf_le_right hQ).trans (key g' h' hQ).symm)⟩

/-- The functions on an open set of points that is covered by a piece are those on the piece. -/
theorem bijective_apply {x : FibrePoints f p} {V : Opens (FibrePoints f p)} (hV : V ≤ P.opens x) :
    Function.Bijective fun s : P.functions V => s.1 x := by
  let W y : Opens (P.piece y).space := Opens.comap (P.point y) V
  let i y := (P.piece y).incl (W y)
  have hu y := (P.isProductOn x).existsUnique _ ((P.fst y).comp (i y)) ((P.snd y).comp (i y))
    (congrArg (Hom.comp · (i y)) (P.isProductOn y).comm) fun t => hV t.2
  choose G hG using fun y => (hu y).exists
  have hGV y : ⊤ ≤ Opens.comap (G y).toContinuousMap (W x) := fun t _ =>
    (P.point_eq (hG y).1 (hG y).2 t ▸ t.2 : P.point x (G y t) ∈ V)
  let F y (c : (P.piece x).functions (W x)) : (P.piece y).functions (W y) :=
    (P.piece y).restrict (le_subImage_top _) ((G y).pullTo (hGV y) c)
  have hi y (b : (P.piece y).functions (W y)) :
      (P.piece y).restrict (le_subImage_top _) ((i y).pullTo (W := ⊤) (fun t _ => t.2) b) = b :=
    ((P.piece y).restrict_restrict _ _ _).trans (((P.piece y).restrict_restrict _ _ _).trans
      ((P.piece y).restrict_refl _ _))
  have hF y (s : P.functions V) : F y (s.1 x) = s.1 y :=
    (congrArg ((P.piece y).restrict (le_subImage_top _)) (s.2 x y _ (G y) (i y) (hG y).1 (hG y).2 ⊤
      (hGV y) fun t _ => t.2)).trans (hi y _)
  refine ⟨fun s s' e => Subtype.ext (funext fun y => (hF y s).symm.trans ((congrArg (F y) e).trans
    (hF y s'))), fun c => ⟨⟨fun y => F y c, fun y z T g g' e e' Q h h' => ?_⟩, ?_⟩⟩
  · have lift {y} {g : Hom T (P.piece y)} (h : ∀ t : Q, g t.1 ∈ W y) :
        (P.fst x).comp ((G y).comp ((g.comp (T.incl Q)).lift h)) =
            ((P.fst y).comp g).comp (T.incl Q) ∧
          (P.snd x).comp ((G y).comp ((g.comp (T.incl Q)).lift h)) =
            ((P.snd y).comp g).comp (T.incl Q) :=
      have hl := incl_comp_lift (g.comp (T.incl Q)) h
      ⟨(congrArg (Hom.comp · _) (hG y).1).trans (congrArg (P.fst y).comp hl),
        (congrArg (Hom.comp · _) (hG y).2).trans (congrArg (P.snd y).comp hl)⟩
    have k := lift fun t => h t.2
    have k' := lift fun t => h' t.2
    refine (Hom.pullTo_restrict_pullTo (hGV y) g h c).trans
      (Eq.trans ?_ (Hom.pullTo_restrict_pullTo (hGV z) g' h' c).symm)
    exact congrArg (fun r : SuperCommAlgebra.Hom _ _ => T.restrict (le_subImage_top Q) (r c))
      (Hom.pullTo_congr ((P.isProductOn x).ext
        (k.1.trans ((congrArg (Hom.comp · (T.incl Q)) e).trans k'.1.symm))
        (k.2.trans ((congrArg (Hom.comp · (T.incl Q)) e').trans k'.2.symm))) _ _)
  · exact (congrArg (fun r : SuperCommAlgebra.Hom _ _ =>
      (P.piece x).restrict (le_subImage_top _) (r c)) (Hom.pullTo_congr
        ((hu x).unique (hG x) ⟨rfl, rfl⟩) (hGV x) fun t _ => t.2)).trans (hi x c)

/-- The function on a piece. -/
def component (x : FibrePoints f p) (V : Opens (FibrePoints f p)) :
    SuperCommAlgebra.Hom (P.functions V) ((P.piece x).functions (Opens.comap (P.point x) V)) where
  toFun s := s.1 x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_parity _ := rfl

theorem exists_point_eq (x : FibrePoints f p) : ∃ d, P.point x d = x :=
  (P.isProductOn x).range_toPoints.superset (P.mem_opens x)

theorem bijective_component {x : FibrePoints f p} {V : Opens (FibrePoints f p)}
    (hV : (V : Set (FibrePoints f p)) ⊆ range (P.point x)) :
    Function.Bijective (P.component x V) :=
  P.bijective_apply (hV.trans (P.isProductOn x).range_toPoints.subset)

/-- The fibre product. -/
def glued : Supermanifold.{u} where
  space := FibrePoints f p
  secondCountable := Subtype.secondCountableTopology _
  evenDim := m
  oddDim := q
  functions := P.functions
  constants := Algebra.ofId ℝ _
  restrict := P.restrict
  restrict_refl _ _ := Subtype.ext (funext fun x => (P.piece x).restrict_refl _ _)
  restrict_restrict _ _ _ := Subtype.ext (funext fun x => (P.piece x).restrict_restrict _ _ _)
  glue := P.glue
  locallyTrivial x := by
    obtain ⟨d, hd⟩ := P.exists_point_eq x
    obtain ⟨U, W, e, h⟩ := exists_chart_of_isOpenEmbedding P.restrict
      (P.isProductOn x).isOpenEmbedding (P.component x) (fun V hV => P.bijective_component hV)
      (fun _ _ => rfl) (P.evenDim x) (P.oddDim x) d
    exact ⟨U, W, e, hd ▸ h⟩

/-- The inclusion of a piece. -/
def ofPiece (x : FibrePoints f p) : Hom (P.piece x) P.glued where
  toContinuousMap := P.point x
  pullback := P.component x
  pullback_restrict _ _ := rfl

theorem isOpenEmbeddingOn_ofPiece (x : FibrePoints f p) : (P.ofPiece x).IsOpenEmbeddingOn ⊤ :=
  Hom.isOpenEmbeddingOn_of_bijective (P.isProductOn x).isOpenEmbedding fun _ hV =>
    P.bijective_component hV

/-- A morphism from the fibre product that is given on the pieces. -/
def desc (φ : C(FibrePoints f p, N.space)) (k : ∀ x, Hom (P.piece x) N)
    (hφ : ∀ x d, φ (P.point x d) = k x d) (hk : ∀ x y (T : Supermanifold.{u})
      (g : Hom T (P.piece x)) (g' : Hom T (P.piece y)), (P.fst x).comp g = (P.fst y).comp g' →
        (P.snd x).comp g = (P.snd y).comp g' → (k x).comp g = (k y).comp g') : Hom P.glued N :=
  let K V x : SuperCommAlgebra.Hom (N.functions V)
      ((P.piece x).functions (Opens.comap (P.point x) (Opens.comap φ V))) :=
    (k x).pullTo fun d hd => (hφ x d ▸ hd : k x d ∈ V)
  { toContinuousMap := φ
    pullback := fun V =>
      { toFun := fun a => ⟨fun x => K V x a, fun x y T g g' e e' W h h' =>
          congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a) (((k x).pullTo_comp_pullTo g _ h).trans
            ((Hom.pullTo_congr (hk x y T g g' e e') _ _).trans
              ((k y).pullTo_comp_pullTo g' _ h').symm))⟩
        map_one' := Subtype.ext (funext fun x => map_one (K V x).toAlgHom)
        map_mul' := fun _ _ => Subtype.ext (funext fun x => map_mul (K V x).toAlgHom _ _)
        map_zero' := Subtype.ext (funext fun x => map_zero (K V x).toAlgHom)
        map_add' := fun _ _ => Subtype.ext (funext fun x => map_add (K V x).toAlgHom _ _)
        commutes' := fun c => Subtype.ext (funext fun x => (K V x).toAlgHom.commutes c)
        map_parity := fun a => Subtype.ext (funext fun x => (K V x).map_parity a) }
    pullback_restrict := fun h a => Subtype.ext (funext fun x =>
      ((k x).pullTo_restrict _ h a).trans ((P.piece x).restrict_restrict _ _ _).symm) }

theorem desc_comp {φ : C(FibrePoints f p, N.space)} {k : ∀ x, Hom (P.piece x) N} {hφ hk}
    (x : FibrePoints f p) : (P.desc φ k hφ hk).comp (P.ofPiece x) = k x :=
  Hom.ext_of_pullback (ContinuousMap.ext (hφ x)) fun _ _ => rfl

theorem hom_ext {k k' : Hom P.glued N} (h : ∀ x, k.comp (P.ofPiece x) = k'.comp (P.ofPiece x)) :
    k = k' :=
  Hom.ext_of_pullback (ContinuousMap.ext fun x => by
    obtain ⟨d, hd⟩ := P.exists_point_eq x
    exact hd ▸ congrArg (fun k : Hom (P.piece x) N => k d) (h x))
    fun V a => Subtype.ext (funext fun x => Hom.pullback_congr (h x) V a)

/-- The projection to the first factor. -/
def left : Hom P.glued A :=
  P.desc ⟨fun x => x.1.1, continuous_fst.comp continuous_subtype_val⟩ P.fst (fun _ _ => rfl)
    fun _ _ _ _ _ e _ => e

/-- The projection to the second factor. -/
def right : Hom P.glued B :=
  P.desc ⟨fun x => x.1.2, continuous_snd.comp continuous_subtype_val⟩ P.snd (fun _ _ => rfl)
    fun _ _ _ _ _ _ e => e

theorem left_comp_ofPiece (x : FibrePoints f p) : P.left.comp (P.ofPiece x) = P.fst x :=
  P.desc_comp x

theorem right_comp_ofPiece (x : FibrePoints f p) : P.right.comp (P.ofPiece x) = P.snd x :=
  P.desc_comp x

theorem ext_left_right {g g' : Hom T P.glued} (h : P.left.comp g = P.left.comp g')
    (h' : P.right.comp g = P.right.comp g') : g = g' := by
  have e : ∀ t, g t = g' t := fun t => Subtype.ext
    (Prod.ext (congrArg (fun k : Hom T A => k t) h) (congrArg (fun k : Hom T B => k t) h'))
  refine Hom.ext_of_cover
    (O := fun x : FibrePoints f p => Opens.comap g.toContinuousMap (P.opens x))
    (fun t => ⟨g t, P.mem_opens _⟩) fun x => ?_
  let i := T.incl (Opens.comap g.toContinuousMap (P.opens x))
  have hr := (P.isProductOn x).range_toPoints
  obtain ⟨k, hk, -⟩ := (P.isOpenEmbeddingOn_ofPiece x).existsUnique (g.comp i) fun s =>
    hr.superset s.2
  obtain ⟨k', hk', -⟩ := (P.isOpenEmbeddingOn_ofPiece x).existsUnique (g'.comp i) fun s =>
    hr.superset (e s.1 ▸ s.2 : g' s.1 ∈ P.opens x)
  obtain rfl : k = k' := (P.isProductOn x).ext
    ((congrArg (Hom.comp · k) (P.left_comp_ofPiece x)).symm.trans ((congrArg P.left.comp hk).trans
      ((congrArg (Hom.comp · i) h).trans ((congrArg P.left.comp hk').symm.trans
        (congrArg (Hom.comp · k') (P.left_comp_ofPiece x))))))
    ((congrArg (Hom.comp · k) (P.right_comp_ofPiece x)).symm.trans
      ((congrArg P.right.comp hk).trans ((congrArg (Hom.comp · i) h').trans
        ((congrArg P.right.comp hk').symm.trans
          (congrArg (Hom.comp · k') (P.right_comp_ofPiece x))))))
  exact hk.symm.trans hk'

/-- The glued supermanifold is the fibre product. -/
theorem isProductOn_glued : IsProductOn f p ⊤ P.left P.right := by
  have comm : f.comp P.left = p.comp P.right := P.hom_ext fun x =>
    (congrArg f.comp (P.left_comp_ofPiece x)).trans
      ((P.isProductOn x).comm.trans (congrArg p.comp (P.right_comp_ofPiece x)).symm)
  refine ⟨comm, .id, range_id, fun T a b h _ => ?_⟩
  let Q t : Opens T.space := Opens.comap (toPoints h) (P.opens (toPoints h t))
  choose k hk using fun t => ((P.isProductOn (toPoints h t)).existsUnique _ (a.comp (T.incl (Q t)))
    (b.comp (T.incl (Q t))) (congrArg (Hom.comp · (T.incl (Q t))) h) fun s => s.2).exists
  have hl t : P.left.comp ((P.ofPiece (toPoints h t)).comp (k t)) = a.comp (T.incl (Q t)) :=
    (congrArg (Hom.comp · (k t)) (P.left_comp_ofPiece _)).trans (hk t).1
  have hr t : P.right.comp ((P.ofPiece (toPoints h t)).comp (k t)) = b.comp (T.incl (Q t)) :=
    (congrArg (Hom.comp · (k t)) (P.right_comp_ofPiece _)).trans (hk t).2
  have hQ : ∀ t, ∃ s, t ∈ Q s := fun t => ⟨t, P.mem_opens _⟩
  have hi s t : (T.incl (Q s)).comp (T.inclusion (inf_le_left : Q s ⊓ Q t ≤ Q s)) =
      (T.incl (Q t)).comp (T.inclusion inf_le_right) :=
    (incl_comp_inclusion _).trans (incl_comp_inclusion _).symm
  obtain ⟨g, hg, -⟩ := existsUnique_hom_of_cover hQ
    (fun t => (P.ofPiece (toPoints h t)).comp (k t)) fun s t => P.ext_left_right
      ((congrArg (Hom.comp · (T.inclusion inf_le_left)) (hl s)).trans
        ((congrArg a.comp (hi s t)).trans
          (congrArg (Hom.comp · (T.inclusion inf_le_right)) (hl t)).symm))
      ((congrArg (Hom.comp · (T.inclusion inf_le_left)) (hr s)).trans
        ((congrArg b.comp (hi s t)).trans
          (congrArg (Hom.comp · (T.inclusion inf_le_right)) (hr t)).symm))
  have hgl : P.left.comp g = a :=
    Hom.ext_of_cover hQ fun t => (congrArg P.left.comp (hg t)).trans (hl t)
  have hgr : P.right.comp g = b :=
    Hom.ext_of_cover hQ fun t => (congrArg P.right.comp (hg t)).trans (hr t)
  exact ⟨g, ⟨hgl, hgr⟩, fun g' hg' =>
    P.ext_left_right (hg'.1.trans hgl.symm) (hg'.2.trans hgr.symm)⟩

end ProductAtlas

end Supermanifold

end
