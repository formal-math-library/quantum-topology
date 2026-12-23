import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

namespace Canon.Models.GrothPoset

open CategoryTheory MonoidalCategory Simplicial Opposite SSet

/-- Two chains in a thin category with the same vertices are equal. -/
theorem composableArrows_ext {D : Type} [Category.{0} D] [Quiver.IsThin D] {n : ℕ}
    (F G : ComposableArrows D n) (h : ∀ k, F.obj k = G.obj k) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The vertex `k` of the simplex `f : Δ[m] ⟶ N(D)` is the image of the vertex `k` of `Δ[m]`. -/
theorem yonedaEquiv_obj {D : Type} [Category.{0} D] {m : ℕ} (f : Δ[m] ⟶ nerve D)
    (k : Fin (m + 1)) :
    (yonedaEquiv f).obj k = (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)).obj 0 := by
  conv_rhs => rw [← yonedaEquiv.symm_apply_apply f]
  rfl

/-- Two `(n + 2)`-simplices of the nerve of a thin category that agree on a horn are equal. -/
theorem hom_ext_of_horn {D : Type} [Category.{0} D] [Quiver.IsThin D] {n : ℕ}
    {i : Fin (n + 3)} (f g : Δ[n + 2] ⟶ nerve D) (h : Λ[n + 2, i].ι ≫ f = Λ[n + 2, i].ι ≫ g) :
    f = g := by
  apply yonedaEquiv.injective
  refine composableArrows_ext _ _ fun k => ?_
  rw [yonedaEquiv_obj, yonedaEquiv_obj]
  have hk : stdSimplex.obj₀Equiv.symm k ∈ (horn.{0} (n + 2) i).obj (op ⦋0⦌) := by
    rw [horn_obj_zero]; trivial
  have := congrArg (fun φ => (φ.app (op ⦋0⦌) ⟨_, hk⟩ : ComposableArrows D 0).obj 0) h
  exact this

/-- The nerve of a functor into a thin category is an inner fibration. -/
theorem innerFibration_nerveMap {C D : Type} [Category.{0} C] [Category.{0} D]
    [Quiver.IsThin D] (F : C ⥤ D) : InnerFibration (nerveMap F) :=
  ⟨fun _ _ _ ⟨_, h0, hn⟩ => ⟨fun {σ τ} sq => by
    obtain ⟨ρ, hρ⟩ := Quasicategory.hornFilling' σ h0 hn
    have hr : ρ ≫ nerveMap F = τ :=
      hom_ext_of_horn _ _ (by rw [← Category.assoc, ← hρ, sq.w])
    exact ⟨⟨⟨ρ, hρ.symm, hr⟩⟩⟩⟩⟩

/-- The vertex `k` of the image of an `m`-simplex `x` is the image of the vertex `k` of `x`. -/
theorem app_obj {X : SSet.{0}} {C : Type} [Category.{0} C] (σ : X ⟶ nerve C) {m : ℕ}
    (x : X _⦋m⦌) (k : Fin (m + 1)) :
    (σ.app (op ⦋m⦌) x).obj k =
      (σ.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op x)).obj 0 := by
  have := ConcreteCategory.congr_hom (σ.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op) x
  simp only [ConcreteCategory.comp_apply] at this
  rw [this]
  rfl

/-- The vertex `k` of a simplex of a horn is the constant simplex at its `k`-th vertex. -/
theorem horn_map_const {n : ℕ} {i : Fin (n + 3)} {m : ℕ} (x : (Λ[n + 2, i] : SSet.{0}) _⦋m⦌)
    (k : Fin (m + 1)) :
    (Λ[n + 2, i] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op x =
      horn.const n i (x.1 k) (op ⦋0⦌) :=
  Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)

/-- A left horn `Λ[n + 2, 0] → N(C)` of a thin category, over an `(n + 2)`-simplex of `N(D)`,
fills over it when its first edge `v₀ → v₁` is coCartesian in the 1-categorical sense for `F`
(every `v₀ → z` with `F v₁ → F z` gives `v₁ → z`). -/
theorem hasLift_leftHorn {C D : Type} [Category.{0} C] [Quiver.IsThin C] [Category.{0} D]
    [Quiver.IsThin D] (F : C ⥤ D) {n : ℕ} {σ : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve C}
    {τ : Δ[n + 2] ⟶ nerve D} (sq : CommSq σ Λ[n + 2, 0].ι (nerveMap F) τ)
    (hc : ∀ z : C,
      Nonempty ((σ.app (op ⦋0⦌) (horn.const n 0 0 (op ⦋0⦌))).obj 0 ⟶ z) →
      Nonempty (F.obj ((σ.app (op ⦋0⦌) (horn.const n 0 1 (op ⦋0⦌))).obj 0) ⟶ F.obj z) →
      Nonempty ((σ.app (op ⦋0⦌) (horn.const n 0 1 (op ⦋0⦌))).obj 0 ⟶ z)) :
    sq.HasLift := by
  let v : Fin (n + 3) → C := fun k => (σ.app (op ⦋0⦌) (horn.const n 0 k (op ⦋0⦌))).obj 0
  have hvert : ∀ {m : ℕ} (x : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌) (k : Fin (m + 1)),
      (σ.app (op ⦋m⦌) x).obj k = v (x.1 k) := fun x k => by
    rw [app_obj, horn_map_const]
  have hdown : ∀ k, (yonedaEquiv τ).obj k = F.obj (v k) := fun k => by
    rw [yonedaEquiv_obj]
    have := congrArg (fun φ => (φ.app (op ⦋0⦌) (horn.const n 0 k (op ⦋0⦌)) :
      ComposableArrows D 0).obj 0) sq.w
    exact this.symm
  have hedge : ∀ k l : Fin (n + 3), k ≤ l →
      (({(0 : Fin (n + 3)), k, l} : Finset (Fin (n + 3))).card ≤ n + 2) →
      Nonempty (v k ⟶ v l) := fun k l hkl H => by
    let y := σ.app (op ⦋1⦌) (horn.edge (n + 2) 0 k l hkl H)
    have h0 : y.obj 0 = v k := hvert _ 0
    have h1 : y.obj 1 = v l := hvert _ 1
    exact ⟨eqToHom h0.symm ≫ y.map' 0 1 ≫ eqToHom h1⟩
  have hle : ∀ k l : Fin (n + 3), k ≤ l → Nonempty (v k ⟶ v l) := by
    intro k l hkl
    rcases n with _ | n
    · by_cases h12 : k = 1 ∧ l = 2
      · obtain ⟨rfl, rfl⟩ := h12
        have e01 := hedge 0 1 (by decide) (by decide)
        have e02 := hedge 0 2 (by decide) (by decide)
        have f12 : Nonempty (F.obj (v 1) ⟶ F.obj (v 2)) :=
          ⟨eqToHom (hdown 1).symm ≫ (yonedaEquiv τ).map' 1 2 ≫ eqToHom (hdown 2)⟩
        exact hc _ e02 f12
      · apply hedge k l hkl
        fin_cases k <;> fin_cases l <;> simp_all
    · exact hedge k l hkl (Finset.card_le_three.trans (by omega))
  let ρc : ComposableArrows C (n + 2) :=
    { obj := v
      map {k l} f := (hle k l (leOfHom f)).some
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  refine ⟨⟨{ l := yonedaEquiv.symm ρc, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext m x
    induction m using Opposite.rec with | op m => ?_
    induction m using SimplexCategory.rec with | _ m => ?_
    all_goals (rename_i k; erw [hvert x k]; rfl)
  · apply SSet.yonedaEquiv.injective
    refine composableArrows_ext (D := D) _ _ fun k => ?_
    rw [hdown]
    rfl

/-- The projection of the cospan `a → c ← b` (the category of elements of the functor
`[1] → Cat` sending `0` to the discrete `{a, b}` and `1` to the point `{c}`) onto `[1]`:
`a, b ↦ 0`, `c ↦ 1`. -/
def cylinderProj : Limits.WalkingCospan ⥤ Fin 2 where
  obj X := Option.casesOn X 1 fun _ => 0
  map {X Y} f := homOfLE (by
    cases f with
    | id => exact le_rfl
    | term => exact Fin.zero_le _)

/-- The projection `N(a → c ← b) → N(0 < 1)` is an inner fibration. -/
theorem innerFibration_cylinderProj : InnerFibration (nerveMap cylinderProj) :=
  innerFibration_nerveMap _

/-- The fibre over `0` has two objects, the fibre over `1` one: the functor `[1] → Cat` is not
constant. -/
theorem cylinderProj_fibres :
    (∀ X, cylinderProj.obj X = 0 ↔ X ≠ none) ∧ (∀ X, cylinderProj.obj X = 1 ↔ X = none) := by
  refine ⟨fun X => ?_, fun X => ?_⟩ <;> cases X <;> simp [cylinderProj]

/-- Every arrow `e : x → y` of the cospan is coCartesian for `cylinderProj` in the 1-categorical
sense: an arrow `x → z` whose image factors through `F(e)` factors through `e`. This is the
reason the nerve of `cylinderProj` is a coCartesian fibration. -/
theorem cylinderProj_cocartesian {x y z : Limits.WalkingCospan} (e : x ⟶ y) (f : x ⟶ z)
    (h : cylinderProj.obj y ⟶ cylinderProj.obj z) : Nonempty (y ⟶ z) := by
  cases e with
  | id => exact ⟨f⟩
  | term =>
    cases z with
    | none => exact ⟨𝟙 _⟩
    | some k =>
      have hle := leOfHom h
      simp [cylinderProj] at hle

/-- The first edge of a left horn in `N(C)` gives an arrow `v₀ → v₁` between its vertices. -/
theorem nonempty_hom_horn_zero_one {C : Type} [Category.{0} C] {n : ℕ}
    (σ : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve C) :
    Nonempty ((σ.app (op ⦋0⦌) (horn.const n 0 0 (op ⦋0⦌))).obj 0 ⟶
      (σ.app (op ⦋0⦌) (horn.const n 0 1 (op ⦋0⦌))).obj 0) := by
  let x := horn.edge.{0} (n + 2) 0 0 1 (Fin.zero_le _) (by
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
    exact Finset.card_le_two.trans (by omega))
  have h0 := app_obj σ x 0
  have h1 := app_obj σ x 1
  rw [horn_map_const] at h0 h1
  exact ⟨eqToHom h0.symm ≫ (σ.app (op ⦋1⦌) x).map' 0 1 ≫ eqToHom h1⟩

/-- Every edge of `N(a → c ← b)` is coCartesian for the projection to `N(0 < 1)`, in the
horn-lifting spelling of a coCartesian edge: every left horn `Λ[n + 2, 0]` over an
`(n + 2)`-simplex of `N(0 < 1)` fills over it. -/
theorem hasLift_cylinderProj {n : ℕ} {σ : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve Limits.WalkingCospan}
    {τ : Δ[n + 2] ⟶ nerve (Fin 2)} (sq : CommSq σ Λ[n + 2, 0].ι (nerveMap cylinderProj) τ) :
    sq.HasLift :=
  hasLift_leftHorn cylinderProj sq fun _ ⟨f⟩ ⟨g⟩ =>
    cylinderProj_cocartesian (nonempty_hom_horn_zero_one σ).some f g

/-- Every edge `g` of `N(0 < 1)` lifts to an edge of `N(a → c ← b)` from any vertex over its
source: the identity over a degenerate edge, the arrow `a → c` (or `b → c`) over `0 → 1`. -/
theorem exists_lift_cylinderProj (x : (nerve Limits.WalkingCospan) _⦋0⦌)
    (g : (nerve (Fin 2)) _⦋1⦌) (h : (nerve (Fin 2)).δ 1 g = (nerveMap cylinderProj).app _ x) :
    ∃ f : (nerve Limits.WalkingCospan) _⦋1⦌, (nerve Limits.WalkingCospan).δ 1 f = x ∧
      (nerveMap cylinderProj).app _ f = g := by
  have h0 : g.obj 0 = cylinderProj.obj (x.obj 0) := congrArg (fun y => y.obj 0) h
  have hm : g.obj 0 ≤ g.obj 1 := g.monotone (Fin.zero_le 1)
  by_cases hg : g.obj 1 = g.obj 0
  · refine ⟨ComposableArrows.mk₁ (𝟙 (x.obj 0)), ComposableArrows.ext₀ rfl,
      composableArrows_ext _ _ fun k => ?_⟩
    fin_cases k
    · exact h0.symm
    · exact (hg.trans h0).symm
  · cases hx : x.obj 0 with
    | none =>
      rw [hx] at h0
      have h1 : g.obj 0 = 1 := h0
      rw [h1] at hm
      exact absurd ((le_antisymm (Fin.le_last _) hm).trans h1.symm) hg
    | some j =>
      refine ⟨ComposableArrows.mk₁ (eqToHom hx ≫ Limits.WidePullbackShape.Hom.term j),
        ComposableArrows.ext₀ rfl, composableArrows_ext _ _ fun k => ?_⟩
      have h0' := h0
      rw [hx] at h0'
      fin_cases k
      · exact h0.symm
      · change (1 : Fin 2) = g.obj 1
        have : g.obj 0 = 0 := h0'
        omega

/-- Two maps into the nerve of a thin category that agree on the vertices of every simplex are
equal. -/
theorem nerve_hom_ext {X : SSet.{0}} {D : Type} [Category.{0} D] [Quiver.IsThin D]
    (f g : X ⟶ nerve D) (h : ∀ n (x : X.obj n) k, (f.app n x).obj k = (g.app n x).obj k) :
    f = g :=
  NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    composableArrows_ext _ _ (h n x))

/-- The simplex `⦋0⦌` has one vertex. -/
theorem fin_zero_len_eq (a b : Fin ((⦋0⦌ : SimplexCategory).len + 1)) : a = b :=
  Subsingleton.elim (α := Fin 1) a b

/-- The objects of the cospan `a → c ← b` over `i : Fin 2`: `{a, b}` over `0`, `{c}` over `1`. -/
def fibProp (i : Fin 2) : ObjectProperty Limits.WalkingCospan :=
  fun X => cylinderProj.obj X = i

/-- The full subcategory of the cospan over `i` is thin. -/
theorem isThin_fibProp (i : Fin 2) : Quiver.IsThin (fibProp i).FullSubcategory :=
  fun _ _ => ⟨fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

attribute [local instance] isThin_fibProp

/-- The fibre `N(a → c ← b) ×_{N(0 < 1)} {x}` of the projection over a vertex `x`. -/
noncomputable abbrev cylFiber (x : (nerve (Fin 2)) _⦋0⦌) : SSet.{0} :=
  Limits.pullback (nerveMap cylinderProj) (const (X := Δ[0]) x)

/-- Every vertex of a simplex of the fibre over `x` lies over `x`. -/
theorem cylFiber_obj {x : (nerve (Fin 2)) _⦋0⦌} {n : SimplexCategoryᵒᵖ} (p : (cylFiber x).obj n)
    (k : Fin (n.unop.len + 1)) :
    cylinderProj.obj (((Limits.pullback.fst _ _ : cylFiber x ⟶ _).app n p).obj k) = x.obj 0 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Limits.pullback.condition (f := nerveMap cylinderProj) (g := const (X := Δ[0]) x)) n) p
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  exact (congrArg (fun y : ComposableArrows (Fin 2) _ => y.obj k) h).trans
    (congrArg x.obj (fin_zero_len_eq _ _))

/-- The fibre over `x` maps to the nerve of the full subcategory of the cospan over `x`. -/
noncomputable def fiberToSub (x : (nerve (Fin 2)) _⦋0⦌) :
    cylFiber x ⟶ nerve (fibProp (x.obj 0)).FullSubcategory where
  app n := TypeCat.ofHom fun p =>
    (fibProp (x.obj 0)).lift ((Limits.pullback.fst _ _ : cylFiber x ⟶ _).app n p)
      (cylFiber_obj p)
  naturality m n g := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine composableArrows_ext (D := (fibProp (x.obj 0)).FullSubcategory) _ _
      fun k => ObjectProperty.FullSubcategory.ext ?_
    exact congrArg (fun y : ComposableArrows _ _ => y.obj k)
      (ConcreteCategory.congr_hom ((Limits.pullback.fst _ _ : cylFiber x ⟶ _).naturality g) p)

/-- The nerve of the full subcategory over `x` lies over the vertex `x`. -/
theorem subToFiber_condition (x : (nerve (Fin 2)) _⦋0⦌) :
    nerveMap (fibProp (x.obj 0)).ι ≫ nerveMap cylinderProj =
      stdSimplex.isTerminalObj₀.from _ ≫ const (X := Δ[0]) x :=
  nerve_hom_ext _ _ fun _ y k => (y.obj k).property.trans
    (congrArg x.obj (fin_zero_len_eq _ _))

/-- The nerve of the full subcategory over `x` includes into the fibre over `x`. -/
noncomputable def subToFiber (x : (nerve (Fin 2)) _⦋0⦌) :
    nerve (fibProp (x.obj 0)).FullSubcategory ⟶ cylFiber x :=
  Limits.pullback.lift (nerveMap (fibProp (x.obj 0)).ι) (stdSimplex.isTerminalObj₀.from _)
    (subToFiber_condition x)

/-- The inclusion of the nerve of the full subcategory, followed by `fiberToSub`, is the
identity. -/
theorem subToFiber_fiberToSub (x : (nerve (Fin 2)) _⦋0⦌) :
    subToFiber x ≫ fiberToSub x = 𝟙 _ := by
  refine nerve_hom_ext _ _ fun n y k => ObjectProperty.FullSubcategory.ext ?_
  have h := Limits.pullback.lift_fst (nerveMap (fibProp (x.obj 0)).ι)
    (stdSimplex.isTerminalObj₀.from _) (subToFiber_condition x)
  exact congrArg (fun y : ComposableArrows _ _ => y.obj k)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h n) y)

/-- `fiberToSub` followed by the inclusion is the identity of the fibre. -/
theorem fiberToSub_subToFiber (x : (nerve (Fin 2)) _⦋0⦌) :
    fiberToSub x ≫ subToFiber x = 𝟙 _ := by
  refine Limits.pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, subToFiber, Limits.pullback.lift_fst, Category.id_comp]
  exact nerve_hom_ext _ _ fun _ _ _ => rfl

/-- Every object of the cospan has an arrow to `c`. -/
theorem nonempty_hom_one (X : Limits.WalkingCospan) :
    Nonempty (X ⟶ Limits.WalkingCospan.one) := by
  cases X with
  | none => exact ⟨𝟙 _⟩
  | some k => exact ⟨Limits.WidePullbackShape.Hom.term k⟩

/-- The transport to the fibre over `j`: every object goes to `c` if `j = 1`, and stays if
`j = 0`. -/
def push (j : Fin 2) (X : Limits.WalkingCospan) : Limits.WalkingCospan :=
  if j = 1 then Limits.WalkingCospan.one else X

/-- The transport to the fibre over `1` sends every object to `c`. -/
theorem push_one (X : Limits.WalkingCospan) : push 1 X = Limits.WalkingCospan.one :=
  if_pos rfl

/-- `push j` carries arrows to arrows. -/
theorem nonempty_push_hom (j : Fin 2) {X Y : Limits.WalkingCospan} (f : X ⟶ Y) :
    Nonempty (push j X ⟶ push j Y) := by
  unfold push
  split_ifs
  · exact ⟨𝟙 _⟩
  · exact ⟨f⟩

/-- Every object has an arrow to its transport. -/
theorem nonempty_hom_push (j : Fin 2) (X : Limits.WalkingCospan) : Nonempty (X ⟶ push j X) := by
  unfold push
  split_ifs
  · exact nonempty_hom_one X
  · exact ⟨𝟙 _⟩

/-- `push j` lands over `j` on the objects over any `i ≤ j`. -/
theorem cylinderProj_push {i j : Fin 2} (h : i ≤ j) {X : Limits.WalkingCospan}
    (hX : cylinderProj.obj X = i) : cylinderProj.obj (push j X) = j := by
  unfold push
  split_ifs with hj
  · exact hj.symm
  · have : j = 0 := by omega
    subst this
    exact hX.trans (le_antisymm h (Fin.zero_le _))

/-- `push j` as an endofunctor of the cospan. -/
noncomputable def pushCospan (j : Fin 2) : Limits.WalkingCospan ⥤ Limits.WalkingCospan where
  obj := push j
  map f := (nonempty_push_hom j f).some
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The transport `M(i) → M(j)` for `i ≤ j` between the full subcategories over `i` and `j`:
`a, b ↦ c` for `0 < 1`, the identity for `i = j`. -/
noncomputable def pushFunctor {i j : Fin 2} (h : i ≤ j) :
    (fibProp i).FullSubcategory ⥤ (fibProp j).FullSubcategory :=
  (fibProp j).lift ((fibProp i).ι ⋙ pushCospan j) fun X => cylinderProj_push h X.property

/-- The value at `(X, t)` of the homotopy from the inclusion to the transport to `j`: `X` at
`t = 0`, `push j X` at `t = 1`. -/
def homotopyObj (j : Fin 2) (X : Limits.WalkingCospan) (t : Fin 2) : Limits.WalkingCospan :=
  if t = 0 then X else push j X

/-- `homotopyObj j` carries pairs of arrows to arrows. -/
theorem nonempty_homotopyObj_hom (j : Fin 2) {X Y : Limits.WalkingCospan} (f : X ⟶ Y)
    {t t' : Fin 2} (h : t ≤ t') : Nonempty (homotopyObj j X t ⟶ homotopyObj j Y t') := by
  unfold homotopyObj
  split_ifs with h0 h1 h1
  · exact ⟨f⟩
  · exact ⟨f ≫ (nonempty_hom_push j Y).some⟩
  · exact absurd (h1 ▸ h) (by omega)
  · exact nonempty_push_hom j f

/-- The homotopy `X × Δ¹ → N(a → c ← b)` from `F : X → N(a → c ← b)` to `push j ∘ F`. -/
noncomputable def homotopy {X : SSet.{0}} (j : Fin 2) (F : X ⟶ nerve Limits.WalkingCospan) :
    X ⊗ Δ[1] ⟶ nerve Limits.WalkingCospan where
  app n := TypeCat.ofHom fun p =>
    { obj k := homotopyObj j ((F.app n p.1).obj k) ((stdSimplex.objEquiv p.2).toOrderHom k)
      map h := (nonempty_homotopyObj_hom j ((F.app n p.1).map h)
        ((stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom h))).some
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  naturality m n g := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine composableArrows_ext _ _ fun k => ?_
    have h := congrArg (fun y : ComposableArrows _ _ => y.obj k)
      (ConcreteCategory.congr_hom (F.naturality g) p.1)
    simp only [ConcreteCategory.comp_apply] at h
    exact congrArg (fun X => homotopyObj j X _) h

/-- An edge `s : i → j` of `N(0 < 1)` goes up: `i ≤ j`. -/
theorem edge_le (s : (nerve (Fin 2)) _⦋1⦌) :
    ((nerve (Fin 2)).δ 1 s).obj 0 ≤ ((nerve (Fin 2)).δ 0 s).obj 0 :=
  s.monotone (Fin.zero_le 1)

/-- The transport along an edge `s : i → j` of `N(0 < 1)`, from the fibre over `i` to the fibre
over `j`: through the full subcategories, the nerve of `pushFunctor`. -/
noncomputable def transport (s : (nerve (Fin 2)) _⦋1⦌) :
    cylFiber ((nerve (Fin 2)).δ 1 s) ⟶ cylFiber ((nerve (Fin 2)).δ 0 s) :=
  fiberToSub _ ≫ nerveMap (pushFunctor (edge_le s)) ≫ subToFiber _

/-- Through the identifications of the fibres with the full subcategories, the transport is the
nerve of `pushFunctor`. -/
theorem subToFiber_transport_fiberToSub (s : (nerve (Fin 2)) _⦋1⦌) :
    subToFiber _ ≫ transport s ≫ fiberToSub _ = nerveMap (pushFunctor (edge_le s)) := by
  rw [transport]
  simp only [Category.assoc]
  rw [subToFiber_fiberToSub, Category.comp_id, ← Category.assoc, subToFiber_fiberToSub,
    Category.id_comp]

/-- The transport homotopy along an edge `s : i → j` of `N(0 < 1)`: `(X, 0) ↦ X` and
`(X, 1) ↦ push j X` on the fibre over `i`. -/
noncomputable def transportHomotopy (s : (nerve (Fin 2)) _⦋1⦌) :
    cylFiber ((nerve (Fin 2)).δ 1 s) ⊗ Δ[1] ⟶ nerve Limits.WalkingCospan :=
  homotopy (s.obj 1) (Limits.pullback.fst _ _)

/-- The transport homotopy along `s` lies over `s`. -/
theorem transportHomotopy_over (s : (nerve (Fin 2)) _⦋1⦌) :
    transportHomotopy s ≫ nerveMap cylinderProj =
      CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm s := by
  refine nerve_hom_ext _ _ fun n p k => ?_
  induction n using Opposite.rec with | op n => ?_
  have hσ := cylFiber_obj p.1 k
  have hs : s.obj 0 ≤ s.obj 1 := s.monotone (Fin.zero_le 1)
  change cylinderProj.obj (homotopyObj (s.obj 1) _ ((stdSimplex.objEquiv p.2).toOrderHom k)) =
    s.obj ((stdSimplex.objEquiv p.2).toOrderHom k)
  generalize (stdSimplex.objEquiv p.2).toOrderHom k = t
  unfold homotopyObj push
  split_ifs with h1 h2
  · rw [h1]
    exact hσ
  · have ht : t = 1 := Fin.eq_one_of_ne_zero t h1
    rw [ht, h2]
    rfl
  · have ht : t = 1 := Fin.eq_one_of_ne_zero t h1
    rw [ht]
    refine hσ.trans ?_
    change s.obj 0 = s.obj 1
    omega

/-- The transport homotopy along `s` starts at the inclusion of the fibre. -/
theorem transportHomotopy_zero (s : (nerve (Fin 2)) _⦋1⦌) :
    ι₀ ≫ transportHomotopy s = Limits.pullback.fst _ _ :=
  nerve_hom_ext _ _ fun _ _ _ => by
    change homotopyObj (s.obj 1) _ 0 = _
    exact if_pos rfl

/-- The transport homotopy along `s` ends at the transport. -/
theorem transportHomotopy_one (s : (nerve (Fin 2)) _⦋1⦌) :
    ι₁ ≫ transportHomotopy s = transport s ≫ Limits.pullback.fst _ _ := by
  rw [transport, Category.assoc, Category.assoc, subToFiber, Limits.pullback.lift_fst]
  refine nerve_hom_ext _ _ fun _ _ _ => ?_
  change homotopyObj (s.obj 1) _ 1 = _
  exact if_neg (by decide)

/-- The transport followed by the inclusion of the fibre is `push j` on the full subcategory. -/
theorem transport_fst (s : (nerve (Fin 2)) _⦋1⦌) :
    transport s ≫ Limits.pullback.fst _ _ =
      fiberToSub _ ≫ nerveMap (pushFunctor (edge_le s)) ≫ nerveMap (fibProp _).ι := by
  rw [transport, Category.assoc, Category.assoc, subToFiber, Limits.pullback.lift_fst]

/-- The monotone map `[2] → [1]`, `0 ↦ 0`, `1, 2 ↦ 1`. -/
def threeProjFun (i : Fin 3) : Fin 2 := ⟨min i.1 1, by omega⟩

/-- The projection of `0 < 1 < 2` onto `0 < 1`: `0 ↦ 0`, `1, 2 ↦ 1`. Its fibre over `0` is a
point, its fibre over `1` is `1 < 2`. -/
def threeProj : Fin 3 ⥤ Fin 2 :=
  (show Monotone threeProjFun from fun a b h => by
    change min a.1 1 ≤ min b.1 1
    exact min_le_min_right 1 h).functor

namespace Three

/-- The objects of `0 < 1 < 2` over `i : Fin 2`: `{0}` over `0`, `{1, 2}` over `1`. -/
def fibProp (i : Fin 2) : ObjectProperty (Fin 3) :=
  fun X => threeProj.obj X = i

/-- The full subcategory of `0 < 1 < 2` over `i` is thin. -/
theorem isThin_fibProp (i : Fin 2) : Quiver.IsThin (fibProp i).FullSubcategory :=
  fun _ _ => ⟨fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

attribute [local instance] isThin_fibProp

/-- The fibre `N(0 < 1 < 2) ×_{N(0 < 1)} {x}` of the projection over a vertex `x`. -/
noncomputable abbrev cylFiber (x : (nerve (Fin 2)) _⦋0⦌) : SSet.{0} :=
  Limits.pullback (nerveMap threeProj) (const (X := Δ[0]) x)

/-- Every vertex of a simplex of the fibre over `x` lies over `x`. -/
theorem cylFiber_obj {x : (nerve (Fin 2)) _⦋0⦌} {n : SimplexCategoryᵒᵖ} (p : (cylFiber x).obj n)
    (k : Fin (n.unop.len + 1)) :
    threeProj.obj (((Limits.pullback.fst _ _ : cylFiber x ⟶ _).app n p).obj k) = x.obj 0 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Limits.pullback.condition (f := nerveMap threeProj) (g := const (X := Δ[0]) x)) n) p
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  exact (congrArg (fun y : ComposableArrows (Fin 2) _ => y.obj k) h).trans
    (congrArg x.obj (fin_zero_len_eq _ _))

/-- The fibre over `x` maps to the nerve of the full subcategory over `x`. -/
noncomputable def fiberToSub (x : (nerve (Fin 2)) _⦋0⦌) :
    cylFiber x ⟶ nerve (fibProp (x.obj 0)).FullSubcategory where
  app n := TypeCat.ofHom fun p =>
    (fibProp (x.obj 0)).lift ((Limits.pullback.fst _ _ : cylFiber x ⟶ _).app n p)
      (cylFiber_obj p)
  naturality m n g := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine composableArrows_ext (D := (fibProp (x.obj 0)).FullSubcategory) _ _
      fun k => ObjectProperty.FullSubcategory.ext ?_
    exact congrArg (fun y : ComposableArrows _ _ => y.obj k)
      (ConcreteCategory.congr_hom ((Limits.pullback.fst _ _ : cylFiber x ⟶ _).naturality g) p)

/-- The nerve of the full subcategory over `x` lies over the vertex `x`. -/
theorem subToFiber_condition (x : (nerve (Fin 2)) _⦋0⦌) :
    nerveMap (fibProp (x.obj 0)).ι ≫ nerveMap threeProj =
      stdSimplex.isTerminalObj₀.from _ ≫ const (X := Δ[0]) x :=
  nerve_hom_ext _ _ fun _ y k => (y.obj k).property.trans
    (congrArg x.obj (fin_zero_len_eq _ _))

/-- The nerve of the full subcategory over `x` includes into the fibre over `x`. -/
noncomputable def subToFiber (x : (nerve (Fin 2)) _⦋0⦌) :
    nerve (fibProp (x.obj 0)).FullSubcategory ⟶ cylFiber x :=
  Limits.pullback.lift (nerveMap (fibProp (x.obj 0)).ι) (stdSimplex.isTerminalObj₀.from _)
    (subToFiber_condition x)

/-- The inclusion of the nerve of the full subcategory, followed by `fiberToSub`, is the
identity. -/
theorem subToFiber_fiberToSub (x : (nerve (Fin 2)) _⦋0⦌) :
    subToFiber x ≫ fiberToSub x = 𝟙 _ := by
  refine nerve_hom_ext _ _ fun n y k => ObjectProperty.FullSubcategory.ext ?_
  have h := Limits.pullback.lift_fst (nerveMap (fibProp (x.obj 0)).ι)
    (stdSimplex.isTerminalObj₀.from _) (subToFiber_condition x)
  exact congrArg (fun y : ComposableArrows _ _ => y.obj k)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h n) y)

/-- `fiberToSub` followed by the inclusion is the identity of the fibre. -/
theorem fiberToSub_subToFiber (x : (nerve (Fin 2)) _⦋0⦌) :
    fiberToSub x ≫ subToFiber x = 𝟙 _ := by
  refine Limits.pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, subToFiber, Limits.pullback.lift_fst, Category.id_comp]
  exact nerve_hom_ext _ _ fun _ _ _ => rfl

/-- The transport to the fibre over `j`: `0 ↦ 1` if `j = 1`, every other object fixed. -/
def push (j : Fin 2) (X : Fin 3) : Fin 3 :=
  if j = 1 ∧ X = 0 then 1 else X

/-- `push j` is monotone. -/
theorem push_le : ∀ (j : Fin 2) (X Y : Fin 3), X ≤ Y → push j X ≤ push j Y := by
  decide

/-- `push j` lands over `j` on the objects over any `i ≤ j`. -/
theorem threeProj_push :
    ∀ (i j : Fin 2) (X : Fin 3), i ≤ j → threeProjFun X = i → threeProjFun (push j X) = j := by
  decide

/-- The arrow `X → push j X` is coCartesian in the 1-categorical sense, for `X` over `i ≤ j`. -/
theorem push_cocartesian : ∀ (j : Fin 2) (X Z : Fin 3), threeProjFun X ≤ j → X ≤ Z →
    threeProjFun (push j X) ≤ threeProjFun Z → push j X ≤ Z := by
  decide

/-- `push j` as a monotone endofunctor of `0 < 1 < 2`. -/
def pushThree (j : Fin 2) : Fin 3 ⥤ Fin 3 :=
  (show Monotone (push j) from fun X Y h => push_le j X Y h).functor

/-- The transport `M(i) → M(j)` for `i ≤ j` between the full subcategories over `i` and `j`:
`0 ↦ 1` for `0 < 1`, the identity for `i = j`. -/
def pushFunctor {i j : Fin 2} (h : i ≤ j) :
    (fibProp i).FullSubcategory ⥤ (fibProp j).FullSubcategory :=
  (fibProp j).lift ((fibProp i).ι ⋙ pushThree j) fun X => threeProj_push i j X.obj h X.property

/-- The value at `(X, t)` of the homotopy from the inclusion to the transport to `j`: `X` at
`t = 0`, `push j X` at `t = 1`. -/
def homotopyObj (j : Fin 2) (X : Fin 3) (t : Fin 2) : Fin 3 :=
  if t = 0 then X else push j X

/-- `homotopyObj j` is monotone in both variables. -/
theorem homotopyObj_le : ∀ (j : Fin 2) (X Y : Fin 3) (t t' : Fin 2), X ≤ Y → t ≤ t' →
    homotopyObj j X t ≤ homotopyObj j Y t' := by
  decide

/-- The homotopy lies over the edge `i → j`. -/
theorem threeProj_homotopyObj : ∀ (a b : Fin 2) (X : Fin 3), a ≤ b → threeProjFun X = a →
    threeProjFun (homotopyObj b X 0) = a ∧ threeProjFun (homotopyObj b X 1) = b := by
  decide

/-- The homotopy `X × Δ¹ → N(0 < 1 < 2)` from `F : X → N(0 < 1 < 2)` to `push j ∘ F`. -/
noncomputable def homotopy {X : SSet.{0}} (j : Fin 2) (F : X ⟶ nerve (Fin 3)) :
    X ⊗ Δ[1] ⟶ nerve (Fin 3) where
  app n := TypeCat.ofHom fun p =>
    (show Monotone fun k => homotopyObj j ((F.app n p.1).obj k)
        ((stdSimplex.objEquiv p.2).toOrderHom k) from fun _ _ h =>
      homotopyObj_le j _ _ _ _ ((F.app n p.1).monotone h)
        ((stdSimplex.objEquiv p.2).toOrderHom.monotone h)).functor
  naturality m n g := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine composableArrows_ext _ _ fun k => ?_
    have h := congrArg (fun y : ComposableArrows _ _ => y.obj k)
      (ConcreteCategory.congr_hom (F.naturality g) p.1)
    simp only [ConcreteCategory.comp_apply] at h
    exact congrArg (fun X => homotopyObj j X _) h

/-- The transport along an edge `s : i → j` of `N(0 < 1)`, from the fibre over `i` to the fibre
over `j`: through the full subcategories, the nerve of `pushFunctor`. -/
noncomputable def transport (s : (nerve (Fin 2)) _⦋1⦌) :
    cylFiber ((nerve (Fin 2)).δ 1 s) ⟶ cylFiber ((nerve (Fin 2)).δ 0 s) :=
  fiberToSub _ ≫ nerveMap (pushFunctor (edge_le s)) ≫ subToFiber _

/-- Through the identifications of the fibres with the full subcategories, the transport is the
nerve of `pushFunctor`. -/
theorem subToFiber_transport_fiberToSub (s : (nerve (Fin 2)) _⦋1⦌) :
    subToFiber _ ≫ transport s ≫ fiberToSub _ = nerveMap (pushFunctor (edge_le s)) := by
  rw [transport]
  simp only [Category.assoc]
  rw [subToFiber_fiberToSub, Category.comp_id, ← Category.assoc, subToFiber_fiberToSub,
    Category.id_comp]

/-- The transport homotopy along an edge `s : i → j` of `N(0 < 1)`: `(X, 0) ↦ X` and
`(X, 1) ↦ push j X` on the fibre over `i`. -/
noncomputable def transportHomotopy (s : (nerve (Fin 2)) _⦋1⦌) :
    cylFiber ((nerve (Fin 2)).δ 1 s) ⊗ Δ[1] ⟶ nerve (Fin 3) :=
  homotopy (s.obj 1) (Limits.pullback.fst _ _)

/-- The transport homotopy along `s` lies over `s`. -/
theorem transportHomotopy_over (s : (nerve (Fin 2)) _⦋1⦌) :
    transportHomotopy s ≫ nerveMap threeProj =
      CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm s := by
  refine nerve_hom_ext _ _ fun n p k => ?_
  induction n using Opposite.rec with | op n => ?_
  have hσ := cylFiber_obj p.1 k
  have hs : s.obj 0 ≤ s.obj 1 := s.monotone (Fin.zero_le 1)
  change threeProjFun (homotopyObj (s.obj 1) _ ((stdSimplex.objEquiv p.2).toOrderHom k)) =
    s.obj ((stdSimplex.objEquiv p.2).toOrderHom k)
  generalize (stdSimplex.objEquiv p.2).toOrderHom k = t
  have key := threeProj_homotopyObj (s.obj 0) (s.obj 1) _ hs hσ
  fin_cases t
  · exact key.1
  · exact key.2

/-- The transport homotopy along `s` starts at the inclusion of the fibre. -/
theorem transportHomotopy_zero (s : (nerve (Fin 2)) _⦋1⦌) :
    ι₀ ≫ transportHomotopy s = Limits.pullback.fst _ _ :=
  nerve_hom_ext _ _ fun _ _ _ => by
    change homotopyObj (s.obj 1) _ 0 = _
    exact if_pos rfl

/-- The transport homotopy along `s` ends at the transport. -/
theorem transportHomotopy_one (s : (nerve (Fin 2)) _⦋1⦌) :
    ι₁ ≫ transportHomotopy s = transport s ≫ Limits.pullback.fst _ _ := by
  rw [transport, Category.assoc, Category.assoc, subToFiber, Limits.pullback.lift_fst]
  refine nerve_hom_ext _ _ fun _ _ _ => ?_
  change homotopyObj (s.obj 1) _ 1 = _
  exact if_neg (by decide)

end Three

end Canon.Models.GrothPoset
