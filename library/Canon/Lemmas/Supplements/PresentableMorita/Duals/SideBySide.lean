import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SegalFamily

/-!
# Two-morphisms side by side

In a simplicial infinity-category with the Segal condition the simplices are given by their first
edge and their last face, in families.  The 2-morphisms, which are the morphisms of level `1`,
compose in two directions: one after the other, if the target of the first is the source of the
second, and side by side, if they meet at an end.  The first composite is given by a 2-simplex of
level `1` and the second one by a morphism of level `2`.

## Main definitions

* `Supplements.IsBeside x y α β γ`: the 2-morphism `γ` consists of `α` and `β` side by side.
* `Supplements.IsFollowed p q α β γ`: the 2-morphism `γ` is `α` followed by `β`.

## Main results

* `Supplements.IsSegalFamily.exists_extension`: families of simplices extend.
* `Supplements.IsSegalFamily.exists_edge`: morphisms of simplices with given first edge, last
  face and ends.
* `Supplements.IsSegalFamily.exists_isBeside`: 2-morphisms with a common end lie side by side.
* `Supplements.IsBeside.interchange`: the interchange law.
* `Supplements.IsBeside.exists_assoc`: three 2-morphisms side by side.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-! ### Structure maps on simplices -/

/-- The composite of two structure maps, on simplices. -/
theorem app_map_map {a b c : SimplexCategory} {f : a ⟶ b} {g : b ⟶ c} {t : a ⟶ c} (h : f ≫ g = t)
    {m : SimplexCategoryᵒᵖ} (x : (Φ.obj (op c)).obj m) :
    (Φ.map f.op).app m ((Φ.map g.op).app m x) = (Φ.map t.op).app m x := by
  have e : Φ.map g.op ≫ Φ.map f.op = Φ.map t.op := by rw [← Φ.map_comp, ← op_comp, h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) x

/-- Two pairs of structure maps with the same composite agree on simplices. -/
theorem app_map_map_eq {a b b' c : SimplexCategory} {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'}
    {g' : b' ⟶ c} (h : f ≫ g = f' ≫ g') {m : SimplexCategoryᵒᵖ} (x : (Φ.obj (op c)).obj m) :
    (Φ.map f.op).app m ((Φ.map g.op).app m x) = (Φ.map f'.op).app m ((Φ.map g'.op).app m x) :=
  (app_map_map h x).trans (app_map_map rfl x).symm

/-- Two structure maps whose composite is the identity, on simplices. -/
theorem app_map_map_eq_self {a b : SimplexCategory} {f : a ⟶ b} {g : b ⟶ a} (h : f ≫ g = 𝟙 a)
    {m : SimplexCategoryᵒᵖ} (x : (Φ.obj (op a)).obj m) :
    (Φ.map f.op).app m ((Φ.map g.op).app m x) = x := by
  refine (app_map_map h x).trans ?_
  rw [op_id, Φ.map_id]
  rfl

/-! ### Families of simplices -/

/-- The first edge of the simplices. -/
abbrev firstEdge (Φ : SimplicialObject SSet.{u}) (k : ℕ) : Φ _⦋k + 2⦌ ⟶ Φ _⦋1⦌ :=
  Φ.map (SimplexCategory.mkOfLe (n := k + 2) 0 1 (Fin.zero_le _)).op

/-- The first edge of a triangle is its last face. -/
theorem firstEdge_zero : firstEdge Φ 0 = Φ.δ 2 :=
  congrArg (fun t => Φ.map (Quiver.Hom.op t)) (by decide)

/-- Families of simplices with given first edge and last face extend from every simplicial subset of
the parameters. -/
theorem IsSegalFamily.exists_extension (hΦ : IsSegalFamily Φ) {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    {k : ℕ} (f : K ⟶ Φ _⦋k + 2⦌) (a : L ⟶ Φ _⦋1⦌) (b : L ⟶ Φ _⦋k + 1⦌)
    (hab : a ≫ Φ.δ 0 = b ≫ Φ.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op)
    (ha : f ≫ firstEdge Φ k = i ≫ a) (hb : f ≫ Φ.δ 0 = i ≫ b) :
    ∃ w : L ⟶ Φ _⦋k + 2⦌, i ≫ w = f ∧ w ≫ firstEdge Φ k = a ∧ w ≫ Φ.δ 0 = b := by
  have := hΦ.rlp_lift k i inferInstance
  have sq : CommSq f i (pullback.lift _ _ (firstEdge_lastFace Φ k)) (pullback.lift a b hab) := ⟨by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ha, Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, hb, Category.assoc, pullback.lift_snd]⟩
  refine ⟨sq.lift, sq.fac_left, ?_, ?_⟩
  · have := sq.fac_right =≫ pullback.fst _ _
    rwa [Category.assoc, pullback.lift_fst, pullback.lift_fst] at this
  · have := sq.fac_right =≫ pullback.snd _ _
    rwa [Category.assoc, pullback.lift_snd, pullback.lift_snd] at this

/-- Simplices of simplices with given first edge, last face and boundary exist. -/
theorem IsSegalFamily.exists_simplex (hΦ : IsSegalFamily Φ) {k m : ℕ}
    (f : (∂Δ[m + 1] : SSet.{u}) ⟶ Φ _⦋k + 2⦌) (a : Φ _⦋1⦌ _⦋m + 1⦌) (b : Φ _⦋k + 1⦌ _⦋m + 1⦌)
    (hab : (Φ.δ 0).app _ a = (Φ.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op).app _ b)
    (ha : ∀ i, (Φ _⦋1⦌).δ i a =
      (firstEdge Φ k).app _ (SSet.yonedaEquiv (SSet.boundary.ι i ≫ f)))
    (hb : ∀ i, (Φ _⦋k + 1⦌).δ i b = (Φ.δ 0).app _ (SSet.yonedaEquiv (SSet.boundary.ι i ≫ f))) :
    ∃ w : Φ _⦋k + 2⦌ _⦋m + 1⦌,
      (∀ i, (Φ _⦋k + 2⦌).δ i w = SSet.yonedaEquiv (SSet.boundary.ι i ≫ f)) ∧
        (firstEdge Φ k).app _ w = a ∧ (Φ.δ 0).app _ w = b := by
  obtain ⟨w, hw, hwa, hwb⟩ := hΦ.exists_extension ∂Δ[m + 1].ι f (SSet.yonedaEquiv.symm a)
    (SSet.yonedaEquiv.symm b) (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hab])
    ((boundary_ι_comp_eq_iff _ _).2 fun i => by
      rw [Equiv.apply_symm_apply, ha, ← Category.assoc, SSet.yonedaEquiv_comp (_ ≫ _)]).symm
    ((boundary_ι_comp_eq_iff _ _).2 fun i => by
      rw [Equiv.apply_symm_apply, hb, ← Category.assoc, SSet.yonedaEquiv_comp (_ ≫ _)]).symm
  exact ⟨SSet.yonedaEquiv w, (boundary_ι_comp_eq_iff _ _).1 hw,
    by rw [← SSet.yonedaEquiv_comp, hwa, Equiv.apply_symm_apply],
    by rw [← SSet.yonedaEquiv_comp, hwb, Equiv.apply_symm_apply]⟩

/-- **Morphisms of simplices** with given first edge, last face and ends exist. -/
theorem IsSegalFamily.exists_edge (hΦ : IsSegalFamily Φ) {k : ℕ} (x y : Φ _⦋k + 2⦌ _⦋0⦌)
    (a : Φ _⦋1⦌ _⦋1⦌) (b : Φ _⦋k + 1⦌ _⦋1⦌)
    (hab : (Φ.δ 0).app _ a = (Φ.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op).app _ b)
    (ha₁ : (Φ _⦋1⦌).δ 1 a = (firstEdge Φ k).app _ x)
    (ha₀ : (Φ _⦋1⦌).δ 0 a = (firstEdge Φ k).app _ y)
    (hb₁ : (Φ _⦋k + 1⦌).δ 1 b = (Φ.δ 0).app _ x) (hb₀ : (Φ _⦋k + 1⦌).δ 0 b = (Φ.δ 0).app _ y) :
    ∃ w : Φ _⦋k + 2⦌ _⦋1⦌, (Φ _⦋k + 2⦌).δ 1 w = x ∧ (Φ _⦋k + 2⦌).δ 0 w = y ∧
      (firstEdge Φ k).app _ w = a ∧ (Φ.δ 0).app _ w = b := by
  obtain ⟨f, hf⟩ := SSet.boundary.exists_desc₁ ![SSet.yonedaEquiv.symm y, SSet.yonedaEquiv.symm x]
  have h₀ : SSet.yonedaEquiv (SSet.boundary.ι 0 ≫ f) = y :=
    (congrArg SSet.yonedaEquiv (hf 0)).trans (Equiv.apply_symm_apply _ _)
  have h₁ : SSet.yonedaEquiv (SSet.boundary.ι 1 ≫ f) = x :=
    (congrArg SSet.yonedaEquiv (hf 1)).trans (Equiv.apply_symm_apply _ _)
  obtain ⟨w, hw, hwa, hwb⟩ := hΦ.exists_simplex f a b hab
    (Fin.forall_fin_two.2 ⟨by rw [h₀, ha₀], by rw [h₁, ha₁]⟩)
    (Fin.forall_fin_two.2 ⟨by rw [h₀, hb₀], by rw [h₁, hb₁]⟩)
  exact ⟨w, (hw 1).trans h₁, (hw 0).trans h₀, hwa, hwb⟩

/-! ### The two composites of 2-morphisms -/

/-- The 2-morphism `γ` consists of `α` and `β` side by side, from the triangle `x` to the triangle
`y`. -/
def IsBeside (x y : Φ _⦋2⦌ _⦋0⦌) (α β γ : Φ _⦋1⦌ _⦋1⦌) : Prop :=
  ∃ E : Φ _⦋2⦌ _⦋1⦌, (Φ _⦋2⦌).δ 1 E = x ∧ (Φ _⦋2⦌).δ 0 E = y ∧
    (Φ.δ 2).app _ E = α ∧ (Φ.δ 0).app _ E = β ∧ (Φ.δ 1).app _ E = γ

/-- The 2-morphism `γ` is `α` followed by `β`, with the composites `p` and `q` at the ends. -/
def IsFollowed (p q : Φ _⦋0⦌ _⦋2⦌) (α β γ : Φ _⦋1⦌ _⦋1⦌) : Prop :=
  ∃ t : Φ _⦋1⦌ _⦋2⦌, (Φ.δ 1).app _ t = p ∧ (Φ.δ 0).app _ t = q ∧
    (Φ _⦋1⦌).δ 2 t = α ∧ (Φ _⦋1⦌).δ 0 t = β ∧ (Φ _⦋1⦌).δ 1 t = γ

variable {x y z : Φ _⦋2⦌ _⦋0⦌} {p q r : Φ _⦋0⦌ _⦋2⦌} {α α' α'' β β' β'' γ γ' γ'' : Φ _⦋1⦌ _⦋1⦌}

/-- The sources of 2-morphisms side by side. -/
theorem IsBeside.source (h : IsBeside x y α β γ) : (Φ _⦋1⦌).δ 1 α = (Φ.δ 2).app _ x ∧
    (Φ _⦋1⦌).δ 1 β = (Φ.δ 0).app _ x ∧ (Φ _⦋1⦌).δ 1 γ = (Φ.δ 1).app _ x := by
  obtain ⟨E, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨(SSet.δ_naturality_apply _ _ _).symm, (SSet.δ_naturality_apply _ _ _).symm,
    (SSet.δ_naturality_apply _ _ _).symm⟩

/-- The targets of 2-morphisms side by side. -/
theorem IsBeside.target (h : IsBeside x y α β γ) : (Φ _⦋1⦌).δ 0 α = (Φ.δ 2).app _ y ∧
    (Φ _⦋1⦌).δ 0 β = (Φ.δ 0).app _ y ∧ (Φ _⦋1⦌).δ 0 γ = (Φ.δ 1).app _ y := by
  obtain ⟨E, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨(SSet.δ_naturality_apply _ _ _).symm, (SSet.δ_naturality_apply _ _ _).symm,
    (SSet.δ_naturality_apply _ _ _).symm⟩

/-- The ends of 2-morphisms side by side. -/
theorem IsBeside.ends (h : IsBeside x y α β γ) : (Φ.δ 0).app _ α = (Φ.δ 1).app _ β ∧
    (Φ.δ 1).app _ γ = (Φ.δ 1).app _ α ∧ (Φ.δ 0).app _ γ = (Φ.δ 0).app _ β := by
  obtain ⟨E, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨app_map_map_eq (by decide) E, app_map_map_eq (by decide) E, app_map_map_eq (by decide) E⟩

/-- The ends of successive 2-morphisms. -/
theorem IsFollowed.ends (h : IsFollowed p q α β γ) :
    ((Φ.δ 1).app _ α = (Φ _⦋0⦌).δ 2 p ∧ (Φ.δ 0).app _ α = (Φ _⦋0⦌).δ 2 q) ∧
      (Φ.δ 1).app _ β = (Φ _⦋0⦌).δ 0 p ∧ (Φ.δ 0).app _ β = (Φ _⦋0⦌).δ 0 q := by
  obtain ⟨t, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨⟨SSet.δ_naturality_apply _ _ _, SSet.δ_naturality_apply _ _ _⟩,
    SSet.δ_naturality_apply _ _ _, SSet.δ_naturality_apply _ _ _⟩

/-- 2-morphisms with a common end lie side by side. -/
theorem IsSegalFamily.exists_isBeside (hΦ : IsSegalFamily Φ)
    (h : (Φ.δ 0).app _ α = (Φ.δ 1).app _ β) (h₁ : (Φ _⦋1⦌).δ 1 α = (Φ.δ 2).app _ x)
    (h₀ : (Φ _⦋1⦌).δ 0 α = (Φ.δ 2).app _ y) (h₁' : (Φ _⦋1⦌).δ 1 β = (Φ.δ 0).app _ x)
    (h₀' : (Φ _⦋1⦌).δ 0 β = (Φ.δ 0).app _ y) : ∃ γ, IsBeside x y α β γ := by
  obtain ⟨E, hx, hy, ha, hb⟩ := hΦ.exists_edge x y α β
    (by rw [← SimplexCategory.δ_one_eq_const]; exact h) (by rw [firstEdge_zero]; exact h₁)
    (by rw [firstEdge_zero]; exact h₀) h₁' h₀'
  rw [firstEdge_zero] at ha
  exact ⟨_, E, hx, hy, ha, hb, rfl⟩

/-- **Interchange**: successive 2-morphisms side by side. -/
theorem IsBeside.interchange (hΦ : IsSegalFamily Φ) (h₂ : IsBeside x y α β γ)
    (h₀ : IsBeside y z α' β' γ') (h₁ : IsBeside x z α'' β'' γ'') (ha : IsFollowed p q α α' α'')
    (hb : IsFollowed q r β β' β'') : IsFollowed p r γ γ' γ'' := by
  obtain ⟨E₂, rfl, rfl, rfl, rfl, rfl⟩ := h₂
  obtain ⟨E₀, e₁, rfl, rfl, rfl, rfl⟩ := h₀
  obtain ⟨E₁, e₂, e₃, rfl, rfl, rfl⟩ := h₁
  obtain ⟨a, rfl, rfl, a₂, a₀, a₁⟩ := ha
  obtain ⟨b, hb, rfl, b₂, b₀, b₁⟩ := hb
  obtain ⟨f, hf⟩ := SSet.boundary.exists_desc (n := 0)
    ![SSet.yonedaEquiv.symm E₀, SSet.yonedaEquiv.symm E₁, SSet.yonedaEquiv.symm E₂] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;> simp [e₁, e₂, e₃] at hjk ⊢)
  have h (i) : SSet.yonedaEquiv (SSet.boundary.ι i ≫ f) = ![E₀, E₁, E₂] i := by
    rw [hf]
    fin_cases i <;> exact Equiv.apply_symm_apply _ _
  obtain ⟨w, hw, hwa, hwb⟩ := hΦ.exists_simplex f a b (by
    rw [← SimplexCategory.δ_one_eq_const]
    exact hb.symm) (fun i => by
    rw [h, firstEdge_zero]
    fin_cases i <;> assumption) (fun i => by
    rw [h]
    fin_cases i <;> assumption)
  rw [firstEdge_zero] at hwa
  have hd (i) : (Φ _⦋1⦌).δ i ((Φ.δ 1).app _ w) = (Φ.δ 1).app _ (![E₀, E₁, E₂] i) := by
    rw [← SSet.δ_naturality_apply, hw, h]
  exact ⟨(Φ.δ 1).app _ w, (app_map_map_eq (by decide) w).trans (congrArg ((Φ.δ 1).app _) hwa),
    (app_map_map_eq (by decide) w).trans (congrArg ((Φ.δ 0).app _) hwb), hd 2, hd 0, hd 1⟩

/-- Three 2-morphisms side by side. -/
theorem IsBeside.exists_assoc (hΦ : IsSegalFamily Φ) {x y : Φ _⦋3⦌ _⦋0⦌}
    (h : IsBeside ((Φ.δ 0).app _ x) ((Φ.δ 0).app _ y) β β' γ)
    (hm : (Φ.δ 0).app _ α = (Φ.δ 1).app _ β)
    (h₁ : (Φ _⦋1⦌).δ 1 α = (Φ.δ 2).app _ ((Φ.δ 3).app _ x))
    (h₀ : (Φ _⦋1⦌).δ 0 α = (Φ.δ 2).app _ ((Φ.δ 3).app _ y)) :
    ∃ l m, IsBeside ((Φ.δ 3).app _ x) ((Φ.δ 3).app _ y) α β l ∧
      IsBeside ((Φ.δ 1).app _ x) ((Φ.δ 1).app _ y) l β' m ∧
      IsBeside ((Φ.δ 2).app _ x) ((Φ.δ 2).app _ y) α γ m := by
  obtain ⟨E, hx, hy, rfl, rfl, rfl⟩ := h
  obtain ⟨w, rfl, rfl, rfl, rfl⟩ := hΦ.exists_edge x y α E
    (hm.trans (app_map_map (by decide) E)) (h₁.trans (app_map_map (by decide) x))
    (h₀.trans (app_map_map (by decide) y)) hx hy
  refine ⟨_, _, ⟨(Φ.δ 3).app _ w, ?_, ?_, app_map_map (by decide) w,
    app_map_map_eq (by decide) w, rfl⟩, ⟨(Φ.δ 1).app _ w, ?_, ?_, app_map_map_eq (by decide) w,
      app_map_map_eq (by decide) w, rfl⟩, ⟨(Φ.δ 2).app _ w, ?_, ?_, app_map_map (by decide) w,
        app_map_map_eq (by decide) w, app_map_map_eq (by decide) w⟩⟩
  all_goals exact (SSet.δ_naturality_apply _ _ _).symm

/-! ### Identities -/

/-- A 2-morphism with an identity after it. -/
theorem isBeside_σ_one (α : Φ _⦋1⦌ _⦋1⦌) :
    IsBeside ((Φ.σ 1).app _ ((Φ _⦋1⦌).δ 1 α)) ((Φ.σ 1).app _ ((Φ _⦋1⦌).δ 0 α)) α
      ((Φ.σ 0).app _ ((Φ.δ 0).app _ α)) α :=
  ⟨(Φ.σ 1).app _ α, (SSet.δ_naturality_apply _ _ _).symm, (SSet.δ_naturality_apply _ _ _).symm,
    app_map_map_eq_self (by decide) α, app_map_map_eq (by decide) α,
    app_map_map_eq_self (by decide) α⟩

/-- A 2-morphism with an identity before it. -/
theorem isBeside_σ_zero (α : Φ _⦋1⦌ _⦋1⦌) :
    IsBeside ((Φ.σ 0).app _ ((Φ _⦋1⦌).δ 1 α)) ((Φ.σ 0).app _ ((Φ _⦋1⦌).δ 0 α))
      ((Φ.σ 0).app _ ((Φ.δ 1).app _ α)) α α :=
  ⟨(Φ.σ 0).app _ α, (SSet.δ_naturality_apply _ _ _).symm, (SSet.δ_naturality_apply _ _ _).symm,
    app_map_map_eq (by decide) α, app_map_map_eq_self (by decide) α,
    app_map_map_eq_self (by decide) α⟩

/-- Identities side by side. -/
theorem isBeside_id (x : Φ _⦋2⦌ _⦋0⦌) : IsBeside x x ((Φ _⦋1⦌).σ 0 ((Φ.δ 2).app _ x))
    ((Φ _⦋1⦌).σ 0 ((Φ.δ 0).app _ x)) ((Φ _⦋1⦌).σ 0 ((Φ.δ 1).app _ x)) :=
  ⟨(Φ _⦋2⦌).σ 0 x, SSet.δ_comp_σ_succ_apply (0 : Fin 1) x, SSet.δ_comp_σ_self_apply (0 : Fin 1) x,
    SSet.σ_naturality_apply _ _ _, SSet.σ_naturality_apply _ _ _, SSet.σ_naturality_apply _ _ _⟩

/-- A 2-morphism after an identity. -/
theorem isFollowed_σ_zero (α : Φ _⦋1⦌ _⦋1⦌) :
    IsFollowed ((Φ _⦋0⦌).σ 0 ((Φ.δ 1).app _ α)) ((Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ α))
      ((Φ _⦋1⦌).σ 0 ((Φ _⦋1⦌).δ 1 α)) α α :=
  ⟨(Φ _⦋1⦌).σ 0 α, SSet.σ_naturality_apply _ _ _, SSet.σ_naturality_apply _ _ _,
    SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) α,
    SSet.δ_comp_σ_self_apply (0 : Fin 2) α, SSet.δ_comp_σ_succ_apply (0 : Fin 2) α⟩

/-- A 2-morphism before an identity. -/
theorem isFollowed_σ_one (α : Φ _⦋1⦌ _⦋1⦌) :
    IsFollowed ((Φ _⦋0⦌).σ 1 ((Φ.δ 1).app _ α)) ((Φ _⦋0⦌).σ 1 ((Φ.δ 0).app _ α)) α
      ((Φ _⦋1⦌).σ 0 ((Φ _⦋1⦌).δ 0 α)) α :=
  ⟨(Φ _⦋1⦌).σ 1 α, SSet.σ_naturality_apply _ _ _, SSet.σ_naturality_apply _ _ _,
    SSet.δ_comp_σ_succ_apply (1 : Fin 2) α,
    SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (Fin.zero_le _) α,
    SSet.δ_comp_σ_self_apply (1 : Fin 2) α⟩

/-- The composite of identities. -/
theorem isFollowed_id (x : Φ _⦋1⦌ _⦋0⦌) : IsFollowed
    ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 ((Φ.δ 1).app _ x)))
    ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ x))) ((Φ _⦋1⦌).σ 0 x) ((Φ _⦋1⦌).σ 0 x)
      ((Φ _⦋1⦌).σ 0 x) := by
  have h := isFollowed_σ_zero ((Φ _⦋1⦌).σ 0 x)
  rwa [SSet.σ_naturality_apply, SSet.σ_naturality_apply,
    show (Φ _⦋1⦌).δ 1 ((Φ _⦋1⦌).σ 0 x) = x from SSet.δ_comp_σ_succ_apply (0 : Fin 1) x] at h

/-- A composite of 2-morphisms is one of edges. -/
theorem IsFollowed.nonempty_compStruct {a b c : Φ _⦋1⦌ _⦋0⦌} {α : SSet.Edge a b} {β : SSet.Edge b c}
    {γ : SSet.Edge a c} (h : IsFollowed p q α.edge β.edge γ.edge) :
    Nonempty (SSet.Edge.CompStruct α β γ) := by
  obtain ⟨t, -, -, h₂, h₀, h₁⟩ := h
  exact ⟨SSet.Edge.CompStruct.mk t h₂ h₀ h₁⟩

end Supplements

end
