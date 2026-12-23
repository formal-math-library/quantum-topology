import Canon.AlgebraicTopology.Quasicategory.Stable
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

noncomputable section

namespace NervePushout

open CategoryTheory
open Limits Simplicial
open SSet MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Opposite SimplicialCategory

/-- `Y` is subterminal: each simplicial set admits at most one map to it. -/
def Subterminal (Y : SSet.{u}) : Prop := ∀ ⦃Z : SSet.{u}⦄ (s t : Z ⟶ Y), s = t

/-- The point `Δ[0]` is subterminal, being terminal. -/
theorem sub_point : Subterminal (Δ[0] : SSet.{u}) := by
  intro Z s t
  exact stdSimplex.isTerminalObj₀.hom_ext s t

/-- If `T` is subterminal and has a vertex, then `T ⟶ 𝟙_` is a trivial fibration. -/
theorem triv {T : SSet.{u}} (hT : Subterminal T)
    (pt : Δ[0] ⟶ T) : trivialFibrations (toUnit T) := by
  intro _ B _ _
  refine ⟨fun {_ _} _ => ⟨⟨?_⟩⟩⟩
  exact ⟨stdSimplex.isTerminalObj₀.from B ≫ pt, hT _ _, toUnit_unique _ _⟩

/-- Edge-separation of `Q`: two maps into `Q` that agree on all `1`-simplices are equal. -/
def ESep (Q : SSet.{u}) : Prop :=
  ∀ ⦃A : SSet.{u}⦄ (f g : A ⟶ Q), (∀ e : A _⦋1⦌, f.app _ e = g.app _ e) → f = g

/-- For edge-separation it is enough that each simplex be determined by its edges. -/
theorem esep_of_simplex {R : SSet.{u}}
    (hR : ∀ (m : ℕ) (a b : R _⦋m⦌),
      (∀ θ : ⦋1⦌ ⟶ ⦋m⦌, R.map θ.op a = R.map θ.op b) → a = b) : ESep R := by
  intro A f g hfg
  refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine hR n _ _ fun θ => ?_
  exact (NatTrans.naturality_apply f θ.op s).symm.trans
    ((hfg _).trans (NatTrans.naturality_apply g θ.op s))

/-- Nerves are edge-separated, because they satisfy the strict Segal condition. -/
theorem esep_nerve (C : Type u) [SmallCategory C] : ESep (nerve C) := by
  refine esep_of_simplex fun m a b hab => ?_
  have seg := Nerve.strictSegal C
  apply seg.spineInjective
  apply SSet.Path.ext
  · funext v
    -- a vertex is a face of the degenerate edge on it
    have collapse : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋m⦌ v =
        SimplexCategory.const ⦋0⦌ ⦋m⦌ v := by
      ext j; fin_cases j; rfl
    change (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ v).op a
      = (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ v).op b
    rw [← collapse, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hab]
  · funext v
    exact hab _

/-- Edge-separation passes to pullbacks. -/
theorem esep_pullback {A B S : SSet.{u}} (a : A ⟶ S) (b : B ⟶ S)
    (hA : ESep A) (hB : ESep B) : ESep (pullback a b) := by
  intro W s t hst
  apply pullback.hom_ext
  · exact hA _ _ fun e => congrArg ((pullback.fst a b).app _) (hst e)
  · exact hB _ _ fun e => congrArg ((pullback.snd a b).app _) (hst e)

/-- Edge-separation passes to binary products. -/
theorem esep_tensor {X Y : SSet.{u}} (hX : ESep X) (hY : ESep Y) : ESep (X ⊗ Y) := by
  intro A s t hst
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact hX _ _ fun e => congrArg ((fst X Y).app _) (hst e)
  · exact hY _ _ fun e => congrArg ((snd X Y).app _) (hst e)

/-- The point `Δ[0]` is edge-separated. -/
theorem esep_point : ESep (Δ[0] : SSet.{u}) := fun _ s t _ => sub_point s t

/-- The nondegenerate edge of `Δ[1]`, corresponding to the identity map. -/
abbrev ι₁ :
    (Δ[1] : SSet.{u}) _⦋1⦌ :=
  yonedaEquiv (𝟙 Δ[1])

/-- The map `Δ[1] ⟶ A` classifying an edge `s` takes `ι₁` to `s`. -/
theorem yonedaEquiv_symm_app_ι₁ {A : SSet.{u}} (s : A _⦋1⦌) :
    (yonedaEquiv.symm s).app _ ι₁ = s := by
  calc (yonedaEquiv.symm s).app _ ι₁ = yonedaEquiv (yonedaEquiv.symm s) := by
        rw [← yonedaEquiv_comp, Category.id_comp]
    _ = s := Equiv.apply_symm_apply _ _

/-- Data exhibiting `P` as an exponential of `R` by `T`: bijections
`(W ⟶ P) ≃ (T ⊗ W ⟶ R)`, natural in `W`. -/
structure ExpData (P T R : SSet.{u}) where
  /-- The bijection between maps and their transposes. -/
  Φ {W : SSet.{u}} : (W ⟶ P) ≃ (T ⊗ W ⟶ R)
  /-- Transposing commutes with precomposition. -/
  nat {V W : SSet.{u}} (a : V ⟶ W) (b : W ⟶ P) :
    Φ (a ≫ b) = T ◁ a ≫ Φ b

/-- The value of the transpose of `m` at an edge `(t, w)` depends only on `t` and on the edge
`m w` of `P`. -/
theorem ExpData.Φ_app₁ {P T R : SSet.{u}} (D : ExpData P T R)
    {W : SSet.{u}} (m : W ⟶ P) (t : T _⦋1⦌) (w : W _⦋1⦌) :
    (D.Φ m).app _ ((t, w) : (T ⊗ W) _⦋1⦌) =
      (D.Φ (yonedaEquiv.symm (m.app _ w))).app _ ((t, ι₁) : (T ⊗ Δ[1]) _⦋1⦌) := by
  have hmw : yonedaEquiv.symm (m.app _ w) = yonedaEquiv.symm w ≫ m := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hmw, D.nat]
  change _ = (D.Φ m).app _ ((t, (yonedaEquiv.symm w).app _ ι₁) : (T ⊗ W) _⦋1⦌)
  rw [yonedaEquiv_symm_app_ι₁]

/-- Edge-separation passes from `Q` to any exponential of `Q`. -/
theorem ExpData.esep {Y K Q : SSet.{u}} (E : ExpData Y K Q) (hQ : ESep Q) : ESep Y := by
  intro A f g hfg
  apply E.Φ.injective
  apply hQ
  rintro ⟨k, a⟩
  refine (E.Φ_app₁ f k a).trans (Eq.trans ?_ (E.Φ_app₁ g k a).symm)
  rw [hfg a]

/-- The internal hom `ihom T R`, with currying, is an exponential. -/
def expIhom (T R : SSet.{u}) : ExpData ((ihom T).obj R) T R where
  Φ := Equiv.mk uncurry curry curry_uncurry uncurry_curry
  nat a b := uncurry_natural_left a b

/-- The simplicial hom `sHom T R` is an exponential. -/
def expSHom (T R : SSet.{u}) : ExpData (sHom T R) T R where
  Φ {W} :=
    (Functor.functorHomEquiv T R W).trans (Functor.homObjEquiv T R W)
  nat _ _ := rfl

/-- Edge-separation of `R` gives that of `ihom T R`. -/
theorem esep_ihom (T : SSet.{u}) {R : SSet.{u}} (hR : ESep R) :
    ESep ((ihom T).obj R) :=
  (expIhom T R).esep hR

/-- Edge-separation of `R` gives that of `sHom T R`. -/
theorem esep_sHom (T : SSet.{u}) {R : SSet.{u}} (hR : ESep R) :
    ESep (sHom T R) :=
  (expSHom T R).esep hR

/-- The map `R^{Δ¹} ⟶ R` evaluating at the vertex `i` of `Δ¹`. -/
abbrev evv (R : SSet.{u}) (i : Fin 2) : (ihom Δ[1]).obj R ⟶ R :=
  lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
    (ihom.ev Δ[1]).app R

/-- Restricting `uncurry G` to a constant vertex `i` of `Δ¹` gives `G` followed by evaluation
at `i`. -/
theorem uncurry_app_const {W R : SSet.{u}} (G : W ⟶ (ihom Δ[1]).obj R)
    (i : Fin 2) {k : SimplexCategoryᵒᵖ} (w : W.obj k) :
    (uncurry G).app _
      (((const (stdSimplex.obj₀Equiv.symm i) : W ⟶ Δ[1]).app _ w, w) : (Δ[1] ⊗ W).obj k) =
        (G ≫ evv R i).app _ w := by
  rw [uncurry_eq]
  rfl

/-- The pullback that defines `homSpace R a b`, written out. -/
abbrev HS (R : SSet.{u}) (a b : R _⦋0⦌) : SSet.{u} :=
  pullback (lift (evv R 0) (evv R 1))
    (lift (const (X := Δ[0]) a) (const b))

/-- Each edge of `Δ¹` either is constant or runs from `0` to `1`. -/
theorem edge_cases (e : (Δ[1] : SSet.{u}) _⦋1⦌) :
    e 0 = e 1 ∨ (e 0 = 0 ∧ e 1 = 1) := by
  have hle := stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 from Fin.zero_le 1)
  have key : ∀ i j : Fin 2, i ≤ j → i = j ∨ (i = 0 ∧ j = 1) := by decide
  exact key _ _ hle

/-- On vertices, the constant map at `t` takes the value `t`. -/
theorem const_app_zero' {S T : SSet.{u}} (t : T _⦋0⦌) (s : S _⦋0⦌) :
    (const t : S ⟶ T).app _ s = t := by
  change T.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t = t
  rw [SimplexCategory.const_eq_id, op_id]
  rw [Functor.map_id_apply]

/-- Let `R` be edge-separated. If there is at most one edge from `a` to `b`, then the mapping
space from `a` to `b` is subterminal. -/
theorem sub_homSpace {R : SSet.{u}} (hR : ESep R) (a b : R _⦋0⦌)
    (huniq : ∀ p q : R.Edge a b, p = q) : Subterminal (homSpace R a b) := by
  change Subterminal (HS R a b)
  intro Z s t
  -- the endpoints of the family of edges given by a map into the mapping space
  have ends (r : Z ⟶ HS R a b) :
      (r ≫ pullback.fst _ _) ≫ evv R 0 = const a ∧ (r ≫ pullback.fst _ _) ≫ evv R 1 = const b := by
    have hsq := pullback.condition (f := lift (evv R 0) (evv R 1))
      (g := lift (const (X := Δ[0]) a) (const b))
    have hsrc := congrArg (fun q => r ≫ q ≫ CartesianMonoidalCategory.fst R R) hsq
    have htgt := congrArg (fun q => r ≫ q ≫ CartesianMonoidalCategory.snd R R) hsq
    simp only [comp_const, lift_fst, lift_snd, Category.assoc] at hsrc htgt
    exact ⟨hsrc, htgt⟩
  apply pullback.hom_ext
  on_goal 2 => exact sub_point _ _
  apply uncurry_injective
  apply hR
  rintro ⟨k, z⟩
  obtain hflat | ⟨hk₀, hk₁⟩ := edge_cases k
  · -- over a constant edge of `Δ¹` both maps are computed by evaluation at a vertex
    have hkc : k = (const (stdSimplex.obj₀Equiv.symm (k 0)) : Z ⟶ Δ[1]).app _ z := by
      apply SSet.stdSimplex.ext
      intro i; fin_cases i
      · rfl
      · exact hflat.symm
    rw [hkc, uncurry_app_const, uncurry_app_const]
    generalize k 0 = v
    fin_cases v
    · exact congrArg (fun q => q.app _ z) ((ends s).1.trans (ends t).1.symm)
    · exact congrArg (fun q => q.app _ z) ((ends s).2.trans (ends t).2.symm)
  · -- over the edge `0 ⟶ 1` both values are edges from `a` to `b`
    have face (r : Z ⟶ HS R a b) (i : Fin 2) (hi : k i = i) (d : Fin 2)
        (hd : (SimplexCategory.δ d : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
        (x : R _⦋0⦌) (hx : (r ≫ pullback.fst _ _) ≫ evv R i = const x) :
        R.δ d ((uncurry (r ≫ pullback.fst _ _)).app _ ((k, z) : (Δ[1] ⊗ Z) _⦋1⦌)) = x := by
      have hv : (Δ[1] : SSet.{u}).map (SimplexCategory.δ d).op k =
          (const (stdSimplex.obj₀Equiv.symm i) : Z ⟶ Δ[1]).app _ (Z.δ d z) := by
        apply SSet.stdSimplex.ext
        intro j; fin_cases j
        show k ((SimplexCategory.δ d).toOrderHom 0) = i
        rw [hd]; exact hi
      refine (NatTrans.naturality_apply (uncurry (r ≫ pullback.fst _ _))
        (SimplexCategory.δ d : ⦋0⦌ ⟶ ⦋1⦌).op ((k, z) : (Δ[1] ⊗ Z) _⦋1⦌)).symm.trans ?_
      change (uncurry (r ≫ pullback.fst _ _)).app _
        ((Δ[1] : SSet.{u}).map (SimplexCategory.δ d).op k, Z.δ d z) = x
      rw [hv, uncurry_app_const, hx, const_app_zero']
    have src (r : Z ⟶ HS R a b) :
        R.δ 1 ((uncurry (r ≫ pullback.fst _ _)).app _ ((k, z) : (Δ[1] ⊗ Z) _⦋1⦌)) = a :=
      face r 0 hk₀ 1 (by ext j; fin_cases j; rfl) a (ends r).1
    have tgt (r : Z ⟶ HS R a b) :
        R.δ 0 ((uncurry (r ≫ pullback.fst _ _)).app _ ((k, z) : (Δ[1] ⊗ Z) _⦋1⦌)) = b :=
      face r 1 hk₁ 0 (by ext j; fin_cases j; rfl) b (ends r).2
    exact congrArg Edge.edge (huniq (Edge.mk _ (src s) (tgt s)) (Edge.mk _ (src t) (tgt t)))

/-- An edge from `a` to `b`, regarded as a point of the mapping space `homSpace R a b`. -/
def homSpacePoint {R : SSet.{u}} {a b : R _⦋0⦌} (g : R.Edge a b) :
    Δ[0] ⟶ homSpace R a b := by
  change Δ[0] ⟶ HS R a b
  refine pullback.lift
    (curry (CartesianMonoidalCategory.fst Δ[1] Δ[0] ≫ yonedaEquiv.symm g.edge)) (𝟙 _) ?_
  have endpoint (i : Fin 2) (x : R _⦋0⦌) (hx : R.δ (1 - i) g.edge = x) :
      curry (CartesianMonoidalCategory.fst Δ[1] Δ[0] ≫ yonedaEquiv.symm g.edge) ≫ evv R i =
        const x := by
    apply yonedaEquiv.injective
    conv_rhs => rw [← Category.id_comp (const x), yonedaEquiv_comp, const_app_zero']
    rw [← Category.id_comp (curry _ ≫ evv R i), yonedaEquiv_comp,
      ← uncurry_app_const, uncurry_curry]
    change (yonedaEquiv.symm g.edge).app _
      ((const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]).app _ (yonedaEquiv (𝟙 Δ[0]))) = x
    rw [const_app_zero', ← hx]
    fin_cases i <;>
      exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => R.map θ.op g.edge) (by ext j; fin_cases j; rfl)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [lift_fst, Category.id_comp, Category.assoc]
    exact endpoint 0 a g.src_eq
  · simp only [lift_snd, Category.id_comp, Category.assoc]
    exact endpoint 1 b g.tgt_eq

/-- In an edge-separated simplicial set, a vertex `a` is initial as soon as there is exactly one
edge from `a` to each vertex. -/
theorem isHomInitial_of_esep {R : SSet.{u}} (hR : ESep R) (a : R _⦋0⦌)
    (huniq : ∀ b, ∀ p q : R.Edge a b, p = q)
    (hex : ∀ b, Nonempty (R.Edge a b)) : IsHomInitial R a := by
  intro b
  exact triv (sub_homSpace hR a b (huniq b)) (homSpacePoint (hex b).some)

/-- In an edge-separated simplicial set, a vertex `a` is terminal as soon as there is exactly one
edge to `a` from each vertex. -/
theorem isHomTerminal_of_esep {R : SSet.{u}} (hR : ESep R) (a : R _⦋0⦌)
    (huniq : ∀ b, ∀ p q : R.Edge b a, p = q)
    (hex : ∀ b, Nonempty (R.Edge b a)) : IsHomTerminal R a := by
  intro b
  exact triv (sub_homSpace hR b a (huniq b)) (homSpacePoint (hex b).some)

/-- A vertex of the nerve of `D` is a zero vertex if the corresponding object of `D` is zero. -/
theorem isZeroVertex_nerve {D : Type u} [SmallCategory D] (d : (nerve D) _⦋0⦌)
    (hd : IsZero (nerveEquiv d)) : IsZeroVertex (nerve D) d := by
  refine ⟨isHomInitial_of_esep (esep_nerve D) d ?_ ?_,
    isHomTerminal_of_esep (esep_nerve D) d ?_ ?_⟩
  · exact fun _ _ _ => nerve.homEquiv.injective (hd.eq_of_src _ _)
  · exact fun _ => ⟨nerve.homEquiv.symm (hd.to_ _)⟩
  · exact fun _ _ _ => nerve.homEquiv.injective (hd.eq_of_tgt _ _)
  · exact fun _ => ⟨nerve.homEquiv.symm (hd.from_ _)⟩

/-- If `S` is edge-separated, so is the space of cocones under any diagram in `S`. -/
theorem esep_coconeSpace {T S : SSet.{u}} (d : T ⟶ S) (hS : ESep S) :
    ESep (coconeSpace d) :=
  esep_pullback _ _
    (esep_ihom T (esep_sHom Δ[1] hS)) hS

/-- Let `S` be edge-separated, for instance a nerve. A cocone `a` is a colimit cocone if the
cocone space has exactly one edge from `a` to each cocone. -/
theorem isColimitCocone_of_esep {T S : SSet.{u}} {d : T ⟶ S} (hS : ESep S)
    (a : (coconeSpace d) _⦋0⦌)
    (huniq : ∀ b, ∀ p q : (coconeSpace d).Edge a b, p = q)
    (hex : ∀ b, Nonempty ((coconeSpace d).Edge a b)) :
    IsColimitCocone a :=
  isHomInitial_of_esep (esep_coconeSpace d hS) a huniq hex

variable {C : Type u}
variable [SmallCategory C]

/-- The map `S ⟶ nerve C` induced by a functor `G` from the homotopy category of `S` to `C`.
It is the unique extension of the map of `2`-truncations `homToNerveMk G`, which exists since
nerves are `2`-coskeletal. -/
def nerveLift {S : SSet.{u}}
    (G : ((truncation 2).obj S).HomotopyCategory ⥤ C) : S ⟶ nerve C :=
  (nerve C).liftOfIsRightKanExtension
    (𝟙 ((SimplexCategory.Truncated.inclusion 2).op ⋙ nerve C)) S
    (Truncated.HomotopyCategory.homToNerveMk G)

open SimplexCategory.Truncated in
/-- On vertices, `nerveLift G` is given by the action of `G` on objects. -/
theorem nerveLift_app_zero {S : SSet.{u}}
    (G : ((truncation 2).obj S).HomotopyCategory ⥤ C) (s : S _⦋0⦌) :
    (nerveLift G).app _ s =
      nerveEquiv.symm (G.obj (Truncated.HomotopyCategory.mk s)) := by
  have hfac := (nerve C).liftOfIsRightKanExtension_fac_app
    (𝟙 ((SimplexCategory.Truncated.inclusion 2).op ⋙ nerve C)) S
    (Truncated.HomotopyCategory.homToNerveMk G) (op ⦋0⦌₂)
  have hs := congrArg (fun ψ => ψ s) (congrArg ConcreteCategory.hom hfac)
  simp only [NatTrans.id_app] at hs
  exact hs.trans rfl

open SimplexCategory.Truncated in
/-- On edges, `nerveLift G` records the action of `G` on morphisms. -/
theorem nerveLift_app_one {T : SSet.{u}}
    (G : ((truncation 2).obj T).HomotopyCategory ⥤ C) (e : T _⦋1⦌) :
    (nerveLift G).app _ e =
      ComposableArrows.mk₁ (G.map
        (Truncated.HomotopyCategory.homMk
          (Truncated.Edge.mk' (X := (truncation 2).obj T) e))) := by
  have hfac := (nerve C).liftOfIsRightKanExtension_fac_app
    (𝟙 ((SimplexCategory.Truncated.inclusion 2).op ⋙ nerve C)) T
    (Truncated.HomotopyCategory.homToNerveMk G) (op ⦋1⦌₂)
  have he := congrArg (fun ψ => ψ e) (congrArg ConcreteCategory.hom hfac)
  simp only [NatTrans.id_app] at he
  exact he.trans rfl

/-- The object of the walking span attached to each vertex of `Λ[2, 0]`; the vertex `0` is sent
to `zero`. -/
def spanObj : Fin 3 → WalkingSpan :=
  ![WalkingSpan.zero,
    WalkingSpan.left, WalkingSpan.right]

/-- The relation "there is an edge from `i` to `j` in `Λ[2, 0]`". -/
def SpanAllowed (i j : Fin 3) : Prop :=
  i = j ∨ i = 0

/-- An edge `i ⟶ j` of `Λ[2, 0]`, read as a morphism of the walking span. -/
def spanHom (i j : Fin 3) (hij : SpanAllowed i j) :
    spanObj i ⟶ spanObj j := by
  by_cases heq : i = j
  · exact eqToHom (congrArg spanObj heq)
  · obtain rfl : i = 0 := hij.resolve_left heq
    revert j
    exact Fin.cases (fun _ _ => 𝟙 _)
      (Fin.cases (fun _ _ => WalkingSpan.Hom.fst)
        (Fin.cases (fun _ _ => WalkingSpan.Hom.snd) fun k => k.elim0))

/-- Parallel morphisms of `Fin 2 × WalkingSpan` coincide. -/
scoped instance subsingleton_hom_two (p q : Fin 2 × WalkingSpan) :
    Subsingleton (p ⟶ q) where
  allEq _ _ := by
    exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The shape `Δ¹ × (Λ[2, 0] × Δ⁰)` on which the legs of a cocone under a span are defined. -/
abbrev LegShape : SSet.{u} :=
  Δ[1] ⊗ (Λ[2, 0] : SSet.{u}) ⊗ Δ[0]

/-- The vertex of `Λ[2, 0]` underlying a vertex of `LegShape`. -/
def hornCoord (p : LegShape.{u} _⦋0⦌) : Fin 3 :=
  stdSimplex.obj₀Equiv p.2.1.1

/-- The object of `Fin 2 × WalkingSpan` underlying a vertex of `LegShape`. -/
def legCoord (p : LegShape.{u} _⦋0⦌) :
    Fin 2 × WalkingSpan :=
  ⟨stdSimplex.obj₀Equiv p.1, spanObj (hornCoord p)⟩

/-- Along an edge of `LegShape` the `Δ¹`-coordinate does not decrease, and the horn coordinates
are joined by an edge of `Λ[2, 0]`. -/
theorem allowed_of_simplex (e : LegShape.{u} _⦋1⦌) :
    stdSimplex.obj₀Equiv (LegShape.δ 1 e).1 ≤
        stdSimplex.obj₀Equiv (LegShape.δ 0 e).1 ∧
      SpanAllowed (hornCoord (LegShape.δ 1 e))
        (hornCoord (LegShape.δ 0 e)) := by
  obtain ⟨a, ⟨k, hmem⟩, t⟩ := e
  have hle : a 0 ≤ a 1 := stdSimplex.monotone_apply a (Fin.zero_le 1)
  refine ⟨hle, ?_⟩
  have hmono : k 0 ≤ k 1 := stdSimplex.monotone_apply k (Fin.zero_le 1)
  rw [mem_horn_iff] at hmem
  show k 0 = k 1 ∨ k 0 = 0
  generalize e0 : k 0 = k0 at *
  generalize e1 : k 1 = k1 at *
  -- the only pair left to exclude is `1 ⟶ 2`, the face missing from the horn
  fin_cases k0 <;> fin_cases k1 <;> simp at hmono ⊢
  exact hmem (Set.eq_univ_of_forall fun i => by
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl ⟨0, e0⟩
    · exact Or.inl ⟨1, e1⟩)

/-- An edge of `LegShape`, read as a morphism of `Fin 2 × WalkingSpan`. -/
def legHom {p q : LegShape.{u} _⦋0⦌} (k : Edge p q) :
    legCoord p ⟶ legCoord q := by
  have hk := allowed_of_simplex k.edge
  rw [k.src_eq, k.tgt_eq] at hk
  exact (homOfLE hk.1, spanHom _ _ hk.2)

/-- A functor `Fin 2 × WalkingSpan ⥤ C`, that is, a span (at `0`) mapping to a second one (at `1`,
the apex in the case of a cocone), gives a map `Δ¹ × Λ[2, 0] ⟶ N C`. -/
def legsMap (G : Fin 2 × WalkingSpan ⥤ C) :
    LegShape.{u} ⟶ nerve C :=
  nerveLift (Truncated.HomotopyCategory.lift (fun p => G.obj (legCoord p))
    (fun k => G.map (legHom (Edge.ofTruncated (X := LegShape) k)))
    (fun _ => (congrArg G.map (Subsingleton.elim _ _)).trans (G.map_id _))
    (fun _ => (G.map_comp _ _).symm.trans (congrArg G.map (Subsingleton.elim _ _))))

variable {x₀ x₁ x₂ : C} {g₁ : x₀ ⟶ x₁} {g₂ : x₀ ⟶ x₂}

/-- A pushout cocone as a functor `Fin 2 × WalkingSpan ⥤ C`: the span sits over `0` and the
constant diagram at the apex over `1`. -/
def coconeFunctor (c : PushoutCocone g₁ g₂) :
    Fin 2 × WalkingSpan ⥤ C :=
  Functor.uncurry.obj (ComposableArrows.mk₁ c.ι)

/-- The legs of a pushout cocone, as a vertex of `Fun(Λ[2, 0], Fun(Δ¹, N C))`. -/
def coconeLegsVertex (c : PushoutCocone g₁ g₂) :
    ((ihom (Λ[2, 0] : SSet.{u})).obj
      (sHom Δ[1] (nerve C))) _⦋0⦌ :=
  yonedaEquiv <| curry <|
    (Functor.functorHomEquiv Δ[1] (nerve C) _).symm <|
      (Functor.homObjEquiv Δ[1] (nerve C) _).symm <| legsMap (coconeFunctor c)

/-- A morphism of `C`, viewed as an edge of `nerve C`. -/
abbrev edgeOf {i j : C} (m : i ⟶ j) :
    (nerve C).Edge (nerveEquiv.symm i) (nerveEquiv.symm j) :=
  nerve.edgeMk m

/-- Evaluating at a vertex of `Δ¹` corresponds, after transposition, to restriction along that
vertex. -/
theorem expSHom_evVertex {R W : SSet.{u}} (m : W ⟶ sHom Δ[1] R) (i : Fin 2) :
    (expSHom Δ[0] R).Φ (m ≫ R.evVertex i) =
      (const (stdSimplex.obj₀Equiv.symm i) ▷ W) ≫ (expSHom Δ[1] R).Φ m := by
  ext n ⟨t, w⟩
  rfl

/-- The canonical map `R ⟶ Fun(Δ⁰, R)` transposes to the second projection. -/
theorem expSHom_toEHom (R : SSet.{u}) :
    (expSHom Δ[0] R).Φ R.toEHomStdSimplexZero = snd _ _ := by
  simp only [toEHomStdSimplexZero, expSHom, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The transposition for `ihom T` is natural in the target. -/
theorem uncurry_comp_map {T W R R' : SSet.{u}}
    (m : W ⟶ (ihom T).obj R) (r : R ⟶ R') :
    (expIhom T R').Φ (m ≫ (ihom T).map r) = (expIhom T R).Φ m ≫ r := by
  exact uncurry_natural_right m r

/-- Transposing `coconeLegsVertex c` twice recovers `legsMap (coconeFunctor c)`. -/
theorem expSHom_coconeLegs (c : PushoutCocone g₁ g₂) :
    (expSHom Δ[1] (nerve C)).Φ
        ((expIhom _ _).Φ (SSet.yonedaEquiv.symm (coconeLegsVertex c))) =
      legsMap (coconeFunctor c) := by
  simp only [Equiv.symm_apply_apply, coconeLegsVertex]
  change (expSHom Δ[1] (nerve C)).Φ (uncurry (curry _)) = _
  rw [uncurry_curry]
  exact Equiv.apply_symm_apply (expSHom Δ[1] (nerve C)).Φ _

/-- On edges, `legsMap G` is given by the action of `G` on the corresponding morphisms. -/
theorem legsMap_app_one (G : Fin 2 × WalkingSpan ⥤ C) (e : LegShape.{u} _⦋1⦌) :
    (legsMap G).app _ e =
      ComposableArrows.mk₁ (G.map (legHom (Edge.mk' e))) := by
  rw [legsMap, nerveLift_app_one]
  refine congrArg _ ?_
  exact Category.id_comp _

/-- Since `Fin 2 × WalkingSpan` is thin, the edge of `nerve C` that `G` attaches to a morphism
depends only on its endpoints. -/
theorem mk₁_map_eq (G : Fin 2 × WalkingSpan ⥤ C)
    {a b : Fin 2 × WalkingSpan} (m n : a ⟶ b) :
    ComposableArrows.mk₁ (G.map m) = ComposableArrows.mk₁ (G.map n) :=
  congrArg (fun k : a ⟶ b => ComposableArrows.mk₁ (G.map k)) (Subsingleton.elim m n)

/-- Restricting the legs of a cocone to the vertex `0` of `Δ¹` gives back the span. -/
theorem legsMap_restrict_zero (c : PushoutCocone g₁ g₂) :
    lift
        (const (stdSimplex.obj₀Equiv.symm 0) :
          (Λ[2, 0] : SSet.{u}) ⟶ Δ[1])
        (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)) ≫ legsMap (coconeFunctor c) =
      hornSpan.{u} (edgeOf g₁) (edgeOf g₂) := by
  have hleft : horn₂₀.ι₀₁ ≫ hornSpan.{u} (edgeOf g₁) (edgeOf g₂) =
      SSet.yonedaEquiv.symm (edgeOf g₁).edge := horn₂₀.isPushout.inl_desc _ _ _
  have hright : horn₂₀.ι₀₂ ≫ hornSpan.{u} (edgeOf g₁) (edgeOf g₂) =
      SSet.yonedaEquiv.symm (edgeOf g₂).edge := horn₂₀.isPushout.inr_desc _ _ _
  apply horn₂₀.isPushout.hom_ext
  · rw [hleft, eq_comm, Equiv.symm_apply_eq, SSet.yonedaEquiv_comp, NatTrans.comp_app,
      ConcreteCategory.comp_apply, legsMap_app_one]
    refine Eq.trans ?_ (mk₁_map_eq (coconeFunctor c)
      (a := ((0 : Fin 2), WalkingSpan.zero)) (b := (0, WalkingSpan.left))
      (𝟙 _, WalkingSpan.Hom.fst) _)
    exact (congrArg ComposableArrows.mk₁ (Category.id_comp g₁)).symm
  · rw [hright, eq_comm, Equiv.symm_apply_eq, SSet.yonedaEquiv_comp, NatTrans.comp_app,
      ConcreteCategory.comp_apply, legsMap_app_one]
    refine Eq.trans ?_ (mk₁_map_eq (coconeFunctor c)
      (a := ((0 : Fin 2), WalkingSpan.zero)) (b := (0, WalkingSpan.right))
      (𝟙 _, WalkingSpan.Hom.snd) _)
    exact (congrArg ComposableArrows.mk₁ (Category.id_comp g₂)).symm

/-- A constant vertex of `Δ¹` whiskered with `W` factors as the projection to `W` followed by the
inclusion of `W` at that vertex. -/
theorem whisker_const_eq {W : SSet.{u}} (i : Fin 2) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ W =
      snd _ _ ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 W) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [whiskerRight_fst, comp_const, Category.assoc, lift_fst, comp_const]
  · rw [whiskerRight_snd, Category.assoc]
    rw [lift_snd, Category.comp_id]

/-- Projecting `Λ[2, 0] × Δ⁰` to `Λ[2, 0]` and including back changes nothing. -/
theorem fst_lift_eq :
    fst (Λ[2, 0] : SSet.{u}) Δ[0] ≫
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
  · refine stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Over the coordinate `1`, the cocone functor sends every morphism to the identity of the
apex. -/
theorem coconeFunctor_map_of_fst_one (c : PushoutCocone g₁ g₂)
    {a b : Fin 2 × WalkingSpan} (ha : a.1 = 1) (hb : b.1 = 1) (m : a ⟶ b) :
    ComposableArrows.mk₁ ((coconeFunctor c).map m) =
      ComposableArrows.mk₁ (𝟙 c.pt) := by
  rcases a with ⟨i, v⟩
  rcases b with ⟨j, w⟩
  change i = 1 at ha
  change j = 1 at hb
  subst ha
  subst hb
  refine congrArg ComposableArrows.mk₁ (Category.id_comp _)

/-- The map `Δ⁰ ⟶ nerve C` picking out `z` takes the edge of `Δ⁰` to the identity of `z`. -/
theorem yonedaEquiv_symm_nerve_app (z : C) (e : (Δ[0] : SSet.{u}) _⦋1⦌) :
    (SSet.yonedaEquiv.symm (nerveEquiv.symm z : (nerve C) _⦋0⦌) :
        (Δ[0] : SSet.{u}) ⟶ nerve C).app _ e =
      (ComposableArrows.mk₁ (𝟙 z) : (nerve C) _⦋1⦌) := by
  have degenerate : stdSimplex.objEquiv e = SimplexCategory.σ 0 := by
    ext i
    refine congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  change (nerve C).map (stdSimplex.objEquiv e).op (nerveEquiv.symm z) = _
  rw [degenerate]
  exact nerve.σ₀_mk₀_eq z

/-- The legs and the apex of a pushout cocone are compatible, so they define a point of the
pullback `coconeSpace`: at `0` the legs are the span, at `1` they are constant at the apex. -/
theorem coconeLegs_condition (c : PushoutCocone g₁ g₂) :
    SSet.yonedaEquiv.symm (coconeLegsVertex c) ≫
        lift
          ((ihom (Λ[2, 0] : SSet.{u})).map
            ((nerve C).evVertex 0))
          ((ihom (Λ[2, 0] : SSet.{u})).map
            ((nerve C).evVertex 1)) =
      SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt) ≫
        lift
          (const (diagramVertex
            (hornSpan.{u} (edgeOf g₁) (edgeOf g₂) ≫ (nerve C).toEHomStdSimplexZero)))
          (curry
            (snd _ (nerve C) ≫ (nerve C).toEHomStdSimplexZero)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  -- the span, at the vertex `0`
  · have atPoint :
        (const (diagramVertex
          (hornSpan.{u} (edgeOf g₁) (edgeOf g₂) ≫ (nerve C).toEHomStdSimplexZero)) :
            (Δ[0] : SSet.{u}) ⟶ _) =
          SSet.yonedaEquiv.symm (diagramVertex
            (hornSpan.{u} (edgeOf g₁) (edgeOf g₂) ≫ (nerve C).toEHomStdSimplexZero)) :=
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
    simp only [lift_fst, Category.assoc]
    apply (expIhom _ _).Φ.injective
    apply (expSHom _ _).Φ.injective
    rw [uncurry_comp_map, expSHom_evVertex, expSHom_coconeLegs c, comp_const, atPoint,
      diagramVertex, Equiv.symm_apply_apply]
    change _ = (expSHom _ _).Φ (uncurry (curry _))
    rw [uncurry_curry, ← Category.assoc, (expSHom _ _).nat, expSHom_toEHom,
      whiskerLeft_snd, whisker_const_eq, Category.assoc,
      ← legsMap_restrict_zero c, ← Category.assoc (fst _ _), comp_lift,
      comp_const, fst_lift_eq]
  -- the apex, at the vertex `1`
  · simp only [lift_snd, Category.assoc]
    apply (expIhom _ _).Φ.injective
    apply (expSHom _ _).Φ.injective
    rw [uncurry_comp_map, expSHom_evVertex, expSHom_coconeLegs c]
    change _ = (expSHom _ _).Φ (uncurry (_ ≫ curry _))
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc,
      whiskerLeft_snd, (expSHom _ _).nat, expSHom_toEHom,
      whiskerLeft_snd]
    apply esep_nerve C
    intro e
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
      legsMap_app_one, coconeFunctor_map_of_fst_one c rfl rfl,
      NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
      ConcreteCategory.comp_apply, yonedaEquiv_symm_nerve_app]

/-- A pushout cocone `c` of `C` as a vertex of `SSet.coconeSpace (hornSpan g₁ g₂)` in `nerve C`:
its legs are `coconeLegsVertex c` and its apex is `c.pt`. -/
def coconeVertex (c : PushoutCocone g₁ g₂) :
    (coconeSpace
      (hornSpan.{u} (edgeOf g₁) (edgeOf g₂))) _⦋0⦌ :=
  SSet.yonedaEquiv <|
    pullback.lift (SSet.yonedaEquiv.symm (coconeLegsVertex c))
      (SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt)) (coconeLegs_condition c)

end NervePushout
