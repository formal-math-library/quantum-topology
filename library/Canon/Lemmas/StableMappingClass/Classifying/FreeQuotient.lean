import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.StableMappingClass.Classifying.Nerve

/-!
# Quotients of contractible simplicial sets by free actions

A quotient of a trivially fibrant simplicial set by a free action of a trivially fibrant
simplicial group is trivially fibrant.  A quotient of a trivially fibrant simplicial set by a
free action of a discrete group `G` maps to `BG` by a trivial fibration, naturally up to homotopy
in equivariant maps.  Only the torsor property of the first action is used.

## Main results

* `StableMappingClass.Classifying.trivialFibrations_of_torsor`: bundles with contractible fibre.
* `StableMappingClass.Classifying.exists_classifyingMap`: the trivial fibration to `BG`.
* `StableMappingClass.Classifying.FreeQuotient.nonempty_homotopy_natural`: naturality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat (vertexOf vertexOf_app vertexOf_map)

noncomputable section

namespace StableMappingClass.Classifying

variable {E Q A : SSet.{u}}

/-- A surjection whose fibres are torsors of a trivially fibrant simplicial set is a trivial
fibration. -/
theorem trivialFibrations_of_torsor (p : E ⟶ Q) (hp : ∀ d, Function.Surjective (p.app d))
    (α : E ⊗ A ⟶ E) (hα : ∀ d x a, p.app d (α.app d (x, a)) = p.app d x)
    (huniq : ∀ d x y, p.app d x = p.app d y → ∃! a, α.app d (x, a) = y)
    (hA : SSet.trivialFibrations (toUnit A)) : SSet.trivialFibrations p := by
  unfold SSet.trivialFibrations
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨x, hx⟩ := hp _ (SSet.yonedaEquiv g)
  have hxg : SSet.yonedaEquiv.symm x ≫ p = g := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
  have hfib : ∀ d (z : (∂Δ[n] : SSet.{u}).obj d),
      p.app d ((∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x).app d z) = p.app d (f.app d z) := fun d z => by
    have h := congrArg (fun φ => φ.app d z) sq.w
    rw [← hxg] at h
    exact h.symm
  have ha : ∀ d z, α.app d ((∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x).app d z,
      (huniq d _ _ (hfib d z)).choose) = f.app d z := fun d z =>
    (huniq d _ _ (hfib d z)).choose_spec.1
  let a : (∂Δ[n] : SSet.{u}) ⟶ A :=
    { app := fun d => ↾fun z => (huniq d _ _ (hfib d z)).choose
      naturality := fun d d' θ => by
        ext z
        refine ((huniq d' _ _ (hfib d' _)).choose_spec.2 _ ?_).symm
        have h : α.app d' (E.map θ ((∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x).app d z),
            A.map θ (huniq d _ _ (hfib d z)).choose) = E.map θ (f.app d z) :=
          (NatTrans.naturality_apply α θ _).trans (congrArg (E.map θ) (ha d z))
        refine Eq.trans ?_ (h.trans (NatTrans.naturality_apply f θ z).symm)
        exact congrArg (fun w => α.app d' (w, A.map θ (huniq d _ _ (hfib d z)).choose))
          (NatTrans.naturality_apply (∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x) θ z) }
  obtain ⟨b, hb⟩ := (SSet.trivialFibrations_toUnit_iff_boundary A).1 hA n a
  refine ⟨⟨{ l := lift (SSet.yonedaEquiv.symm x) b ≫ α, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext d z
    refine Eq.trans ?_ (ha d z)
    exact congrArg (fun w => α.app d (_, w)) (congrArg (fun φ => φ.app d z) hb)
  · ext d z
    exact (hα d _ _).trans (congrArg (fun φ => φ.app d z) hxg)

/-- The target of a trivial fibration from a trivially fibrant simplicial set is trivially
fibrant. -/
theorem trivialFibrations_toUnit_of_trivialFibrations {p : E ⟶ Q}
    (hp : SSet.trivialFibrations p) (hE : SSet.trivialFibrations (toUnit E)) :
    SSet.trivialFibrations (toUnit Q) := by
  rw [SSet.trivialFibrations_toUnit_iff_boundary]
  intro n s
  have := hp (⊥ : (∂Δ[n] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to E) (⊥ : (∂Δ[n] : SSet.{u}).Subcomplex).ι p s :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨d, hd⟩ := (SSet.trivialFibrations_toUnit_iff_boundary E).1 hE n sq.lift
  exact ⟨d ≫ p, by rw [← Category.assoc, hd, sq.fac_right]⟩

/-- The only vertex of a vertex is itself. -/
theorem vertexOf_zero {X : SSet.{u}} (x : X _⦋0⦌) (i : Fin 1) : vertexOf x i = x := by
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [SimplexCategory.const_eq_id, op_id, X.map_id]
  rfl

section Bar

variable {X : SSet.{u}} {G : Type u} [Group G]

/-- The map to `BG` given by labels of vertices. -/
def labelMap (c : X _⦋0⦌ → G) : X ⟶ barSSet G where
  app d := ↾fun x => ⟨fun i j => (c (vertexOf x i))⁻¹ * c (vertexOf x j),
    fun _ _ _ => by group⟩
  naturality d d' θ := by
    ext x
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    show (c (vertexOf (X.map θ x) i))⁻¹ * c (vertexOf (X.map θ x) j) =
      (c (vertexOf x (θ.unop.toOrderHom i)))⁻¹ * c (vertexOf x (θ.unop.toOrderHom j))
    rw [vertexOf_map, vertexOf_map]

/-- The gauge of a vertex of a cylinder: one on the end `0`, `h` on the end `1`. -/
def gaugeAt (h : X _⦋0⦌ → G) {d : SimplexCategoryᵒᵖ} (x : (X ⊗ Δ[1] : SSet.{u}).obj d)
    (i : Fin (d.unop.len + 1)) : G :=
  if (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 0 then 1 else h (vertexOf x.1 i)

/-- The cylinder between a map to `BG` and its gauge transform by `h`. -/
def gaugeCylinder (f : X ⟶ barSSet G) (h : X _⦋0⦌ → G) : X ⊗ Δ[1] ⟶ barSSet G where
  app d := ↾fun x => ⟨fun i j => (gaugeAt h x i)⁻¹ * (f.app d x.1).1 i j * gaugeAt h x j,
    fun i j l => by
      show (gaugeAt h x i)⁻¹ * (f.app d x.1).1 i j * gaugeAt h x j *
        ((gaugeAt h x j)⁻¹ * (f.app d x.1).1 j l * gaugeAt h x l) =
          (gaugeAt h x i)⁻¹ * (f.app d x.1).1 i l * gaugeAt h x l
      rw [← (f.app d x.1).2 i j l]; group⟩
  naturality d d' θ := by
    ext x
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    have hg : ∀ i, gaugeAt h ((X ⊗ Δ[1] : SSet.{u}).map θ x) i =
        gaugeAt h x (θ.unop.toOrderHom i) := fun i => by
      change (if (SSet.stdSimplex.objEquiv x.2).toOrderHom (θ.unop.toOrderHom i) = 0 then 1
        else h (vertexOf (X.map θ x.1) i)) = _
      rw [vertexOf_map]
      rfl
    show (gaugeAt h ((X ⊗ Δ[1] : SSet.{u}).map θ x) i)⁻¹ * (f.app d' (X.map θ x.1)).1 i j *
      gaugeAt h ((X ⊗ Δ[1] : SSet.{u}).map θ x) j = _
    rw [hg, hg, NatTrans.naturality_apply f θ x.1]
    rfl

/-- Gauge equivalent maps to `BG` are homotopic. -/
theorem nonempty_homotopy_of_gauge (f f' : X ⟶ barSSet G) (h : X _⦋0⦌ → G)
    (hff' : ∀ d x i j, (f'.app d x).1 i j =
      (h (vertexOf x i))⁻¹ * (f.app d x).1 i j * h (vertexOf x j)) :
    Nonempty (SSet.Homotopy f f') := by
  have h₀ : SSet.ι₀ ≫ gaugeCylinder f h = f := by
    ext d x
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    have e : ∀ i, gaugeAt h (SSet.ι₀.app d x) i = 1 := fun i => if_pos rfl
    change (gaugeAt h (SSet.ι₀.app d x) i)⁻¹ * (f.app d x).1 i j *
      gaugeAt h (SSet.ι₀.app d x) j = (f.app d x).1 i j
    rw [e, e, inv_one, one_mul, mul_one]
  have h₁ : SSet.ι₁ ≫ gaugeCylinder f h = f' := by
    ext d x
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    have e : ∀ i, gaugeAt h (SSet.ι₁.app d x) i = h (vertexOf x i) := fun i =>
      if_neg (fun h0 => absurd h0 (by decide : ¬ (1 : Fin 2) = 0))
    change (gaugeAt h (SSet.ι₁.app d x) i)⁻¹ * (f.app d x).1 i j *
      gaugeAt h (SSet.ι₁.app d x) j = (f'.app d x).1 i j
    rw [e, e, hff']
  exact ⟨{ h := gaugeCylinder f h, h₀ := h₀, h₁ := h₁, rel := by ext d x; exact x.1.2.elim }⟩

end Bar

variable (G : Type u) [Group G] (E Q)

/-- A surjection `q : E ⟶ Q` that is the quotient by a free action of the group `G` on `E`. -/
structure FreeQuotient where
  /-- The quotient map. -/
  proj : E ⟶ Q
  /-- The action of an element. -/
  act : G → (E ⟶ E)
  /-- The action of one. -/
  act_one : act 1 = 𝟙 E
  /-- The action of a product, the right factor first. -/
  act_mul : ∀ a b, act (a * b) = act b ≫ act a
  /-- The action on vertices is free. -/
  free : ∀ a x, (act a).app (op ⦋0⦌) x = x → a = 1
  /-- The quotient map is surjective. -/
  surjective : ∀ d, Function.Surjective (proj.app d)
  /-- The fibres are the orbits. -/
  orbit : ∀ d x y, proj.app d x = proj.app d y ↔ ∃ a, (act a).app d x = y

variable {G E Q}

namespace FreeQuotient

variable (P : FreeQuotient E Q G)

/-- A product acts as the two factors in turn. -/
theorem act_mul_apply (a b : G) {d : SimplexCategoryᵒᵖ} (x : E.obj d) :
    (P.act (a * b)).app d x = (P.act a).app d ((P.act b).app d x) := by
  rw [P.act_mul]
  rfl

/-- The action is free in every degree. -/
theorem free_apply {a : G} {d : SimplexCategoryᵒᵖ} {x : E.obj d} (h : (P.act a).app d x = x) :
    a = 1 :=
  P.free a (vertexOf x 0) (by rw [← vertexOf_app, h])

/-- Elements moving a simplex to the same simplex are equal. -/
theorem act_injective {a b : G} {d : SimplexCategoryᵒᵖ} {x : E.obj d}
    (h : (P.act a).app d x = (P.act b).app d x) : a = b := by
  have : (P.act (b⁻¹ * a)).app d x = x := by
    rw [P.act_mul_apply, h, ← P.act_mul_apply, inv_mul_cancel, P.act_one]
    rfl
  exact (inv_mul_eq_one.1 (P.free_apply this)).symm

/-- A labelling of the vertices that commutes with the action. -/
def IsLabel {H : Type u} [Group H] (φ : G →* H) (c : E _⦋0⦌ → H) : Prop :=
  ∀ a x, c ((P.act a).app _ x) = φ a * c x

/-- An equivariant labelling exists. -/
theorem exists_isLabel : ∃ c, P.IsLabel (MonoidHom.id G) c := by
  choose s hs using P.surjective (op ⦋0⦌)
  have h : ∀ x, ∃ a, (P.act a).app _ (s (P.proj.app _ x)) = x := fun x =>
    (P.orbit _ _ _).1 (hs _)
  refine ⟨fun x => (h x).choose, fun a x => ?_⟩
  refine P.act_injective (x := s (P.proj.app _ ((P.act a).app _ x))) ?_
  rw [(h ((P.act a).app _ x)).choose_spec, MonoidHom.id_apply, P.act_mul_apply,
    show P.proj.app _ ((P.act a).app _ x) = P.proj.app _ x from
      ((P.orbit _ _ _).2 ⟨a, rfl⟩).symm]
  rw [(h x).choose_spec]

/-- The labels of simplices in one orbit give the same simplex of `BH`. -/
theorem labelMap_eq {H : Type u} [Group H] {φ : G →* H} {c : E _⦋0⦌ → H} (hc : P.IsLabel φ c)
    {d : SimplexCategoryᵒᵖ} {x y : E.obj d} (h : P.proj.app d x = P.proj.app d y) :
    (labelMap c).app d x = (labelMap c).app d y := by
  obtain ⟨a, rfl⟩ := (P.orbit d x y).1 h
  refine Subtype.ext (funext fun i => funext fun j => ?_)
  show _ = (c (vertexOf ((P.act a).app d x) i))⁻¹ * c (vertexOf ((P.act a).app d x) j)
  rw [vertexOf_app, vertexOf_app, hc, hc]
  show (c (vertexOf x i))⁻¹ * c (vertexOf x j) = _
  group

/-- An equivariant labelling descends to the quotient. -/
theorem exists_descend {H : Type u} [Group H] {φ : G →* H} {c : E _⦋0⦌ → H}
    (hc : P.IsLabel φ c) : ∃ f : Q ⟶ barSSet H, P.proj ≫ f = labelMap c := by
  choose s hs using P.surjective
  refine ⟨{ app := fun d => ↾fun m => (labelMap c).app d (s d m)
            naturality := fun d d' θ => ?_ }, ?_⟩
  · ext m
    refine (P.labelMap_eq hc ?_).trans (NatTrans.naturality_apply (labelMap c) θ (s d m))
    rw [hs, NatTrans.naturality_apply P.proj θ, hs]
    rfl
  · ext d x
    exact P.labelMap_eq hc (hs d _)

/-- `f` classifies the quotient: it is given by the labels of an equivariant labelling. -/
def IsClassifying (f : Q ⟶ barSSet G) : Prop :=
  ∃ c, P.IsLabel (MonoidHom.id G) c ∧ P.proj ≫ f = labelMap c

/-- A classifying map exists. -/
theorem exists_isClassifying : ∃ f, P.IsClassifying f := by
  obtain ⟨c, hc⟩ := P.exists_isLabel
  obtain ⟨f, hf⟩ := P.exists_descend hc
  exact ⟨f, c, hc, hf⟩

/-- **A classifying map of the quotient of a trivially fibrant simplicial set by a free action is
a trivial fibration.** -/
theorem trivialFibrations_of_isClassifying (hE : SSet.trivialFibrations (toUnit E))
    {f : Q ⟶ barSSet G} (hf : P.IsClassifying f) : SSet.trivialFibrations f := by
  obtain ⟨c, hc, hfc⟩ := hf
  have hfc' : ∀ d x i j, (f.app d (P.proj.app d x)).1 i j =
      (c (vertexOf x i))⁻¹ * c (vertexOf x j) := fun d x i j =>
    congrArg (fun φ => (φ.app d x).1 i j) hfc
  unfold SSet.trivialFibrations
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {m g} sq => ?_⟩
  let h : Fin (n + 1) → G := fun i => (SSet.yonedaEquiv g).1 0 i
  let top : ∀ {d}, (∂Δ[n] : SSet.{u}).obj d → Fin (d.unop.len + 1) → Fin (n + 1) :=
    fun z => (SSet.stdSimplex.objEquiv z.1).toOrderHom
  have hg : ∀ d (z : (∂Δ[n] : SSet.{u}).obj d) i j,
      (f.app d (m.app d z)).1 i j = (h (top z i))⁻¹ * h (top z j) := fun d z i j => by
    have e : f.app d (m.app d z) = g.app d z.1 := congrArg (fun φ => φ.app d z) sq.w
    have e' : g.app d z.1 =
        (barSSet G).map (SSet.stdSimplex.objEquiv z.1).op (SSet.yonedaEquiv g) := by
      conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g]
      rfl
    rw [e, e']
    show (SSet.yonedaEquiv g).1 (top z i) (top z j) = _
    rw [eq_inv_mul_iff_mul_eq]
    exact (SSet.yonedaEquiv g).2 _ _ _
  have hex : ∀ d (z : (∂Δ[n] : SSet.{u}).obj d),
      ∃! x, P.proj.app d x = m.app d z ∧ c (vertexOf x 0) = h (top z 0) := fun d z => by
    obtain ⟨x, hx⟩ := P.surjective d (m.app d z)
    refine ⟨(P.act (h (top z 0) * (c (vertexOf x 0))⁻¹)).app d x, ⟨?_, ?_⟩, ?_⟩
    · exact ((P.orbit _ _ _).2 ⟨_, rfl⟩).symm.trans hx
    · rw [vertexOf_app, hc, MonoidHom.id_apply, inv_mul_cancel_right]
    · rintro y ⟨hy, hy0⟩
      obtain ⟨a, rfl⟩ := (P.orbit _ _ _).1 (hx.trans hy.symm)
      rw [vertexOf_app, hc, MonoidHom.id_apply, ← eq_mul_inv_iff_mul_eq] at hy0
      rw [hy0]
  have hlab : ∀ d (z : (∂Δ[n] : SSet.{u}).obj d) j,
      c (vertexOf (hex d z).choose j) = h (top z j) := fun d z j => by
    obtain ⟨hp, h0⟩ := (hex d z).choose_spec.1
    have e := (hfc' d (hex d z).choose 0 j).symm
    rw [hp, hg, h0] at e
    exact mul_left_cancel e
  let s : (∂Δ[n] : SSet.{u}) ⟶ E :=
    { app := fun d => ↾fun z => (hex d z).choose
      naturality := fun d d' θ => by
        ext z
        refine ((hex d' _).choose_spec.2 (E.map θ (hex d z).choose) ⟨?_, ?_⟩).symm
        · refine (NatTrans.naturality_apply P.proj θ _).trans ?_
          rw [(hex d z).choose_spec.1.1]
          exact (NatTrans.naturality_apply m θ z).symm
        · rw [vertexOf_map, hlab]
          rfl }
  obtain ⟨y, hy⟩ := (SSet.trivialFibrations_toUnit_iff_boundary E).1 hE n s
  refine ⟨⟨{ l := y ≫ P.proj, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext d z
    exact (congrArg (fun φ => P.proj.app d (φ.app d z)) hy).trans (hex d z).choose_spec.1.1
  · rw [Category.assoc, hfc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    cases n with
    | zero =>
      rw [show i = j from Subsingleton.elim (α := Fin 1) i j]
      exact (BarSimplex.self _ _).trans (BarSimplex.self _ _).symm
    | succ n =>
      have hv : ∀ i : Fin (n + 2), c (vertexOf (SSet.yonedaEquiv y) i) = h i := fun i => by
        have hmem : SSet.stdSimplex.obj₀Equiv.symm i ∈
            (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
          simp [SSet.boundary_obj_eq_univ]
        let z : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := ⟨_, hmem⟩
        have e : vertexOf (SSet.yonedaEquiv y) i = (hex _ z).choose := by
          refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌) z) hy)
          show E.map _ (SSet.yonedaEquiv y) = y.app _ (SSet.stdSimplex.obj₀Equiv.symm i)
          conv_rhs => rw [← SSet.yonedaEquiv.symm_apply_apply y]
          rfl
        rw [e, ← vertexOf_zero (hex _ z).choose 0, hlab]
        rfl
      show (c (vertexOf (SSet.yonedaEquiv y) i))⁻¹ * c (vertexOf (SSet.yonedaEquiv y) j) = _
      rw [hv, hv, inv_mul_eq_iff_eq_mul]
      exact ((SSet.yonedaEquiv g).2 0 i j).symm

/-- **The quotient has a trivial fibration to `BG` that classifies it.** -/
theorem exists_classifyingMap (hE : SSet.trivialFibrations (toUnit E)) :
    ∃ f, P.IsClassifying f ∧ SSet.trivialFibrations f := by
  obtain ⟨f, hf⟩ := P.exists_isClassifying
  exact ⟨f, hf, P.trivialFibrations_of_isClassifying hE hf⟩

/-- **Naturality:** an equivariant map of quotient data commutes with the classifying maps up to
homotopy. -/
theorem nonempty_homotopy_natural {E' Q' : SSet.{u}} {H : Type u} [Group H]
    (P' : FreeQuotient E' Q' H) (φ : G →* H) (u : E ⟶ E') (v : Q ⟶ Q')
    (huv : P.proj ≫ v = u ≫ P'.proj)
    (hu : ∀ a x, u.app _ ((P.act a).app (op ⦋0⦌) x) = (P'.act (φ a)).app _ (u.app _ x))
    {f : Q ⟶ barSSet G} (hf : P.IsClassifying f) {f' : Q' ⟶ barSSet H}
    (hf' : P'.IsClassifying f') : Nonempty (SSet.Homotopy (f ≫ barMap φ) (v ≫ f')) := by
  obtain ⟨c, hc, hfc⟩ := hf
  obtain ⟨c', hc', hfc'⟩ := hf'
  choose s hs using P.surjective (op ⦋0⦌)
  let g : Q _⦋0⦌ → H := fun m => (φ (c (s m)))⁻¹ * c' (u.app _ (s m))
  refine nonempty_homotopy_of_gauge (f ≫ barMap φ) (v ≫ f') g ?_
  intro d m i j
  obtain ⟨x, rfl⟩ := P.surjective d m
  have hgv : ∀ i, g (vertexOf (P.proj.app d x) i) =
      (φ (c (vertexOf x i)))⁻¹ * c' (u.app _ (vertexOf x i)) := fun i => by
    obtain ⟨a, ha⟩ := (P.orbit _ _ _).1
      ((hs (vertexOf (P.proj.app d x) i)).trans (vertexOf_app P.proj x i))
    rw [← ha, hu, hc', hc, MonoidHom.id_apply, map_mul]
    show (φ (c (s _)))⁻¹ * c' (u.app _ (s _)) = _
    rw [MonoidHom.id_apply]
    group
  have e : v.app d (P.proj.app d x) = P'.proj.app d (u.app d x) :=
    congrArg (fun ψ => ψ.app d x) huv
  show (f'.app d (v.app d (P.proj.app d x))).1 i j =
    (g (vertexOf (P.proj.app d x) i))⁻¹ * φ ((f.app d (P.proj.app d x)).1 i j) *
      g (vertexOf (P.proj.app d x) j)
  rw [e, congrArg (fun ψ => (ψ.app d x).1 i j) hfc |> fun h : (f.app d (P.proj.app d x)).1 i j =
    (c (vertexOf x i))⁻¹ * c (vertexOf x j) => h,
    congrArg (fun ψ => (ψ.app d (u.app d x)).1 i j) hfc' |>
      fun h : (f'.app d (P'.proj.app d (u.app d x))).1 i j =
        (c' (vertexOf (u.app d x) i))⁻¹ * c' (vertexOf (u.app d x) j) => h,
    hgv, hgv, vertexOf_app, vertexOf_app, map_mul, map_inv]
  group

end FreeQuotient

end StableMappingClass.Classifying
